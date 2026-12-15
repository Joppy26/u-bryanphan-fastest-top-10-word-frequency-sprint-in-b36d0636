// Fastest top-10 word frequency in Node.
// One pass over the input bytes. Words of up to 3 letters count in a flat
// array indexed by their base-26 value. Words of 4 to 11 letters pack into
// one exact integer key (base-26 value plus a per-length offset, so lengths
// never collide) and count in a small open-addressing table over typed
// arrays, keyed by that integer. Longer words hash their bytes into the
// same table and are told apart by a full byte comparison, so no two
// different words ever share a count. The best ten are then picked by
// scanning the counters once, comparing tied candidates against the
// current tenth word before decoding them.
const fs = require('node:fs');

// OFF[len] is the first key of that length: 26 + 26^2 + ... up to len - 1.
const OFF = [0, 0, 26, 702, 18278, 475254, 12356630, 321272406,
  8353082582, 217180147158, 5646683826138, 146813779479510];
const POW26 = [1, 26, 676, 17576, 456976, 11881376, 308915776, 8031810176,
  208827064576, 5429503678976, 141167095653376];

function decode(k) {
  let len = 1;
  while (len < 11 && k >= OFF[len + 1]) len++;
  let v = k - OFF[len];
  const chars = new Array(len);
  for (let p = len - 1; p >= 0; p--) {
    chars[p] = String.fromCharCode(97 + (v % 26));
    v = Math.floor(v / 26);
  }
  return chars.join('');
}

// Sign of (word packed in key k) minus (word w), in byte order, without
// decoding k: pull its letters out most-significant first, which usually
// settles the comparison on the first letter.
function compareKey(k, w) {
  let len = 1;
  while (len < 11 && k >= OFF[len + 1]) len++;
  const v = k - OFF[len];
  const m = len < w.length ? len : w.length;
  for (let p = 0; p < m; p++) {
    const d = Math.floor(v / POW26[len - 1 - p]) % 26 - (w.charCodeAt(p) - 97);
    if (d) return d;
  }
  return len - w.length;
}

// The sprint itself: read once, count in place, keep only the best ten.
function solve() {
  const inDir = process.env.MAKEFUN_INPUT_DIR || '/input';
  const outDir = process.env.MAKEFUN_OUTPUT_DIR || '/output';
  const name = fs.readdirSync(inDir)[0];
  const inPath = inDir + '/' + name;

  // Read the whole file into a buffer with a zero sentinel byte after it,
  // so the scan loops need no end-of-buffer check: 0 is not a letter.
  const n = fs.statSync(inPath).size;
  const buf = Buffer.allocUnsafe(n + 1);
  buf[n] = 0;
  const fd = fs.openSync(inPath, 'r');
  let off = 0;
  while (off < n) {
    const r = fs.readSync(fd, buf, off, n - off, off);
    if (!r) break;
    off += r;
  }
  fs.closeSync(fd);

  const small = new Int32Array(18278); // every word of 1 to 3 letters
  let cap = 8192;
  let bits = 13;
  while (cap < 65536 && cap * 4 < n) { cap *= 2; bits++; }
  let mask = cap - 1;
  let shift = 32 - bits;
  let tKey = new Float64Array(cap); // packed key, or -length for long words
  let tCnt = new Int32Array(cap);
  let tStart = null; // byte offset of long words, allocated only if any
  let used = 0;

  function grow() {
    const oKey = tKey, oCnt = tCnt, oStart = tStart, oCap = cap;
    cap *= 2; mask = cap - 1; shift--;
    tKey = new Float64Array(cap);
    tCnt = new Int32Array(cap);
    tStart = oStart ? new Int32Array(cap) : null;
    for (let s = 0; s < oCap; s++) {
      if (!oCnt[s]) continue;
      const k = oKey[s];
      let h;
      if (k > 0) {
        h = Math.imul(k | 0, 2654435761);
      } else {
        const len = -k, start = oStart[s];
        h = len;
        for (let p = start; p < start + len; p++) h = Math.imul(h ^ buf[p], 16777651);
      }
      let idx = h >>> shift;
      while (tCnt[idx]) idx = (idx + 1) & mask;
      tKey[idx] = k;
      tCnt[idx] = oCnt[s];
      if (tStart && k < 0) tStart[idx] = oStart[s];
    }
  }

  // Single scan. Input bytes are a-z or whitespace (space, tab, LF, CR),
  // all below 97, so one comparison tells letters from separators. The
  // packed key is accumulated for at most 11 letters; a longer word just
  // runs to its end and hashes its bytes below.
  let i = 0;
  for (;;) {
    while (buf[i] < 97) i++;
    if (i >= n) break;
    const start = i;
    let key = 0;
    const lim = i + 11 < n ? i + 11 : n;
    while (i < lim) {
      const c = buf[i];
      if (c < 97) break;
      key = key * 26 + (c - 97);
      i++;
    }
    if (i - start === 11 && buf[i] >= 97) {
      i++;
      while (buf[i] >= 97) i++;
    }
    const len = i - start;
    if (len <= 3) {
      small[key + OFF[len]]++;
      continue;
    }
    let k, h;
    if (len <= 11) {
      k = key + OFF[len];
      h = Math.imul(k | 0, 2654435761);
    } else {
      k = -len;
      h = len;
      for (let p = start; p < i; p++) h = Math.imul(h ^ buf[p], 16777651);
    }
    let idx = h >>> shift;
    for (;;) {
      const cnt = tCnt[idx];
      if (!cnt) {
        tKey[idx] = k;
        tCnt[idx] = 1;
        if (len > 11) {
          if (!tStart) tStart = new Int32Array(cap);
          tStart[idx] = start;
        }
        if (++used * 4 > cap * 3) grow();
        break;
      }
      if (tKey[idx] === k) {
        if (len <= 11) { tCnt[idx] = cnt + 1; break; }
        // Same length and hash slot: only a full byte comparison, from the
        // end where shared-prefix families differ, proves it is this word.
        const s0 = tStart[idx];
        let eq = true;
        for (let p = len - 1; p >= 0; p--) {
          if (buf[s0 + p] !== buf[start + p]) { eq = false; break; }
        }
        if (eq) { tCnt[idx] = cnt + 1; break; }
      }
      idx = (idx + 1) & mask;
    }
  }

  // Pick the best ten: count descending, then word ascending. Insertion
  // into a fixed ten-slot list; most counters are rejected by the count
  // check against the current tenth place alone.
  const topW = new Array(10);
  const topC = new Int32Array(10);
  let topN = 0;
  function insert(w, c) {
    let j = topN < 10 ? topN : 9;
    while (j > 0 && (c > topC[j - 1] || (c === topC[j - 1] && w < topW[j - 1]))) {
      if (j < 10) { topW[j] = topW[j - 1]; topC[j] = topC[j - 1]; }
      j--;
    }
    topW[j] = w;
    topC[j] = c;
    if (topN < 10) topN++;
  }
  function considerKey(k, c) {
    if (topN === 10) {
      if (c < topC[9]) return;
      if (c === topC[9] && compareKey(k, topW[9]) >= 0) return;
    }
    insert(decode(k), c);
  }

  for (let idx = 0; idx < 18278; idx++) {
    const c = small[idx];
    if (c) considerKey(idx, c);
  }
  for (let s = 0; s < cap; s++) {
    const c = tCnt[s];
    if (!c || (topN === 10 && c < topC[9])) continue;
    const k = tKey[s];
    if (k > 0) {
      considerKey(k, c);
    } else if (topN === 10 && c === topC[9]) {
      // Tied long word: compare its bytes with the tenth word in place,
      // and only materialise the string if it actually takes the place.
      const len = -k, s0 = tStart[s], worst = topW[9];
      const m = len < worst.length ? len : worst.length;
      let cmp = 0;
      for (let p = 0; p < m; p++) {
        cmp = buf[s0 + p] - worst.charCodeAt(p);
        if (cmp) break;
      }
      if (!cmp) cmp = len - worst.length;
      if (cmp < 0) insert(buf.toString('latin1', s0, s0 + len), c);
    } else {
      insert(buf.toString('latin1', tStart[s], tStart[s] - k), c);
    }
  }

  let out = '';
  for (let k = 0; k < topN; k++) out += topW[k] + ' ' + topC[k] + '\n';
  const outName = name.endsWith('.in') ? name.slice(0, -3) + '.out' : name + '.out';
  fs.writeFileSync(outDir + '/' + outName, out);
}

solve();
