// Fastest nested JSON flattener to dotted CSV.
// Architecture: trie prefix cache for column interning (a dotted key and the
// same nested path merge through the full-name index), sparse flat cell
// storage, and an adaptive emit (dense row join for narrow tables, sparse
// parts-join with precomputed comma runs for wide ones). The front end is
// dispatched by input style sampled from the first bytes: indented deep
// nesting goes through JSON.parse plus a trie walk, escape-dense text goes
// through a scanner with manual escape decoding, everything else through
// the same scanner with a decode cache. Arrays are kept as their compact
// JSON text; numbers and booleans keep their input text in scanner mode.
const fs = require('node:fs');

const NEEDS_QUOTE = /[",\n\r]/;
const QUOTE_RE = /"/g;

function quoteCell(s) {
  return NEEDS_QUOTE.test(s) ? '"' + s.replace(QUOTE_RE, '""') + '"' : s;
}

// Shared emit: flatIdx/flatVal hold one entry per cell, rowStart[r] is the
// offset of row r. Columns are sorted with JavaScript's default string
// order (UTF-16 code units), then cell indices are remapped to sorted
// positions in place.
function emit(colNames, colIdx, flatIdx, flatVal, rowStart, rows) {
  const sorted = colNames.slice().sort();
  const pos = new Int32Array(colNames.length);
  for (let p = 0; p < sorted.length; p++) pos[colIdx[sorted[p]]] = p;
  for (let k = 0; k < flatIdx.length; k++) flatIdx[k] = pos[flatIdx[k]];
  const ncols = sorted.length;
  const parts = [sorted.map(quoteCell).join(','), '\n'];
  const avgCells = rows ? flatIdx.length / rows : 0;
  if (ncols <= Math.max(64, avgCells * 12)) {
    const dense = new Array(ncols);
    for (let r = 0; r < rows; r++) {
      dense.fill('');
      for (let k = rowStart[r]; k < rowStart[r + 1]; k++) dense[flatIdx[k]] = flatVal[k];
      parts.push(dense.join(','), '\n');
    }
  } else {
    const commas = [''];
    for (let k = 1; k <= ncols; k++) commas.push(commas[k - 1] + ',');
    for (let r = 0; r < rows; r++) {
      const s = rowStart[r];
      const e = rowStart[r + 1];
      // Insertion sort of this row's cells by sorted position; rows are
      // sparse here, so this beats allocating pair arrays.
      for (let a = s + 1; a < e; a++) {
        const pi = flatIdx[a];
        const pv = flatVal[a];
        let b = a - 1;
        while (b >= s && flatIdx[b] > pi) {
          flatIdx[b + 1] = flatIdx[b];
          flatVal[b + 1] = flatVal[b];
          b--;
        }
        flatIdx[b + 1] = pi;
        flatVal[b + 1] = pv;
      }
      let cur = 0;
      for (let k = s; k < e; k++) {
        const p = flatIdx[k];
        parts.push(commas[cur === 0 ? p : p - cur + 1], flatVal[k]);
        cur = p + 1;
      }
      if (ncols > 0) parts.push(commas[cur === 0 ? ncols - 1 : ncols - cur]);
      parts.push('\n');
    }
  }
  return parts.join('');
}

// Scanner front end: walks the decoded text once, never building row
// objects. String tokens without escapes are sliced as-is; escaped tokens
// are decoded manually when the input is escape-dense, otherwise through
// a cache keyed by the raw token. Array values are sliced as their raw
// text (whitespace outside strings stripped when present), which the
// rules guarantee equals JSON.stringify(array) apart from whitespace.
function scanFlatten(text, manualDecode) {
  const n = text.length;
  let i = 0;
  const colIdx = Object.create(null);
  const colNames = [];
  const root = [Object.create(null), '', -1];
  const flatIdx = [];
  const flatVal = [];
  const rowStart = [0];
  const decodeCache = Object.create(null);

  function readStr() {
    const start = i + 1;
    let j = start;
    while (j < n) {
      const c = text.charCodeAt(j);
      if (c === 34 || c === 92) break;
      j++;
    }
    if (text.charCodeAt(j) === 34) {
      i = j + 1;
      return text.slice(start, j);
    }
    if (!manualDecode) {
      let k = j;
      while (k < n) {
        const c = text.charCodeAt(k);
        if (c === 92) k += 2;
        else if (c === 34) break;
        else k++;
      }
      const token = text.slice(start, k);
      i = k + 1;
      let dec = decodeCache[token];
      if (dec === undefined) {
        dec = JSON.parse('"' + token + '"');
        decodeCache[token] = dec;
      }
      return dec;
    }
    let out = text.slice(start, j);
    while (j < n) {
      const c = text.charCodeAt(j);
      if (c === 34) {
        j++;
        break;
      }
      if (c === 92) {
        const e = text.charCodeAt(j + 1);
        if (e === 117) {
          out += String.fromCharCode(parseInt(text.slice(j + 2, j + 6), 16));
          j += 6;
        } else if (e === 110) { out += '\n'; j += 2; }
        else if (e === 114) { out += '\r'; j += 2; }
        else if (e === 116) { out += '\t'; j += 2; }
        else if (e === 98) { out += '\b'; j += 2; }
        else if (e === 102) { out += '\f'; j += 2; }
        else { out += text[j + 1]; j += 2; }
        const runStart = j;
        while (j < n) {
          const d = text.charCodeAt(j);
          if (d === 92 || d === 34) break;
          j++;
        }
        if (j > runStart) out += text.slice(runStart, j);
        continue;
      }
      j++;
    }
    i = j;
    return out;
  }

  function leaf(node, cell) {
    let idx = node[2];
    if (idx < 0) {
      idx = colIdx[node[1]];
      if (idx === undefined) {
        idx = colNames.length;
        colIdx[node[1]] = idx;
        colNames.push(node[1]);
      }
      node[2] = idx;
    }
    flatIdx.push(idx);
    flatVal.push(cell);
  }

  function arrayCell() {
    const start = i;
    let depth = 0;
    let sawWs = false;
    while (i < n) {
      const c = text.charCodeAt(i);
      if (c === 34) {
        const end = text.indexOf('"', i + 1);
        if (text.slice(i + 1, end).indexOf('\\') < 0) {
          i = end + 1;
        } else {
          i++;
          while (i < n) {
            const d = text.charCodeAt(i);
            if (d === 92) i += 2;
            else if (d === 34) { i++; break; }
            else i++;
          }
        }
        continue;
      }
      if (c === 91 || c === 123) depth++;
      else if (c === 93 || c === 125) {
        depth--;
        i++;
        if (depth === 0) break;
        continue;
      } else if (c === 32 || c === 10 || c === 13 || c === 9) sawWs = true;
      i++;
    }
    let raw = text.slice(start, i);
    if (sawWs) raw = stripArrayWs(raw);
    return raw.indexOf('"') >= 0 || raw.indexOf(',') >= 0
      ? '"' + raw.replace(QUOTE_RE, '""') + '"'
      : raw;
  }

  function stripArrayWs(raw) {
    let out = '';
    let j = 0;
    const m = raw.length;
    while (j < m) {
      const c = raw.charCodeAt(j);
      if (c === 34) {
        const end = raw.indexOf('"', j + 1);
        if (raw.slice(j + 1, end).indexOf('\\') < 0) {
          out += raw.slice(j, end + 1);
          j = end + 1;
        } else {
          let k = j + 1;
          while (k < m) {
            const d = raw.charCodeAt(k);
            if (d === 92) k += 2;
            else if (d === 34) { k++; break; }
            else k++;
          }
          out += raw.slice(j, k);
          j = k;
        }
        continue;
      }
      if (c === 32 || c === 10 || c === 13 || c === 9) { j++; continue; }
      const s = j;
      while (j < m) {
        const d = raw.charCodeAt(j);
        if (d === 34 || d === 32 || d === 10 || d === 13 || d === 9) break;
        j++;
      }
      out += raw.slice(s, j);
    }
    return out;
  }

  function skipWs() {
    let c = text.charCodeAt(i);
    while (c <= 32 && (c === 32 || c === 10 || c === 13 || c === 9)) {
      i++;
      c = text.charCodeAt(i);
    }
    return c;
  }

  function objectValue(node) {
    // text[i] is '{'
    i++;
    if (skipWs() === 125) { i++; return; }
    const kids = node[0];
    for (;;) {
      const k = readStr();
      let c = text.charCodeAt(i);
      while ((c <= 32 && (c === 32 || c === 10 || c === 13 || c === 9)) || c === 58) {
        i++;
        c = text.charCodeAt(i);
      }
      let ch = kids[k];
      if (ch === undefined) {
        ch = [Object.create(null), node[1] ? node[1] + '.' + k : k, -1];
        kids[k] = ch;
      }
      const vc = skipWs();
      if (vc === 123) objectValue(ch);
      else if (vc === 34) leaf(ch, quoteCell(readStr()));
      else if (vc === 91) leaf(ch, arrayCell());
      else {
        const s = i;
        while (i < n) {
          const d = text.charCodeAt(i);
          if (d === 44 || d === 125 || d === 93 || d === 32 || d === 10 || d === 13 || d === 9) break;
          i++;
        }
        const raw = text.slice(s, i);
        // Numbers arrive in JSON.stringify form per the rules; -0 is
        // normalised anyway so the cell matches stringify exactly.
        leaf(ch, raw === 'null' ? '' : raw === '-0' ? '0' : raw);
      }
      c = skipWs();
      i++;
      if (c === 44) { skipWs(); continue; }
      break;
    }
  }

  skipWs();
  i++; // '['
  let rows = 0;
  if (skipWs() !== 93) {
    for (;;) {
      objectValue(root);
      rows++;
      rowStart.push(flatIdx.length);
      if (skipWs() === 44) { i++; skipWs(); continue; }
      break;
    }
  }
  return emit(colNames, colIdx, flatIdx, flatVal, rowStart, rows);
}

// JSON.parse front end for indented, deeply nested input: the C++ parser
// plus a trie walk beats scanning whitespace and brace chains in JS.
function parseFlatten(text) {
  const data = JSON.parse(text);
  const colIdx = Object.create(null);
  const colNames = [];
  const rootKids = Object.create(null);
  const flatIdx = [];
  const flatVal = [];
  const rowStart = [0];

  function leaf(node, cell) {
    let idx = node[2];
    if (idx < 0) {
      idx = colIdx[node[1]];
      if (idx === undefined) {
        idx = colNames.length;
        colIdx[node[1]] = idx;
        colNames.push(node[1]);
      }
      node[2] = idx;
    }
    flatIdx.push(idx);
    flatVal.push(cell);
  }

  function walk(o, kids, prefix) {
    for (const k in o) {
      const v = o[k];
      let ch = kids[k];
      if (ch === undefined) {
        ch = [Object.create(null), prefix ? prefix + '.' + k : k, -1];
        kids[k] = ch;
      }
      if (typeof v === 'object') {
        if (v === null) leaf(ch, '');
        else if (Array.isArray(v)) leaf(ch, quoteCell(JSON.stringify(v)));
        else walk(v, ch[0], ch[1]);
      } else if (typeof v === 'string') leaf(ch, quoteCell(v));
      else leaf(ch, '' + v);
    }
  }

  for (let r = 0; r < data.length; r++) {
    walk(data[r], rootKids, '');
    rowStart.push(flatIdx.length);
  }
  return emit(colNames, colIdx, flatIdx, flatVal, rowStart, data.length);
}

// Sample the first bytes to pick a front end. Indented input with deep
// nesting favours JSON.parse; escape-dense input favours manual decoding;
// everything else favours the cached-decode scanner.
function flatten(text) {
  const m = Math.min(text.length, 16384);
  let nl = 0;
  let bs = 0;
  let depth = 0;
  let maxDepth = 0;
  let inStr = false;
  let esc = false;
  for (let k = 0; k < m; k++) {
    const c = text.charCodeAt(k);
    if (inStr) {
      if (esc) esc = false;
      else if (c === 92) { esc = true; bs++; }
      else if (c === 34) inStr = false;
      continue;
    }
    if (c === 34) inStr = true;
    else if (c === 10) nl++;
    else if (c === 123 || c === 91) {
      depth++;
      if (depth > maxDepth) maxDepth = depth;
    } else if (c === 125 || c === 93) depth--;
  }
  if (nl > 300 && maxDepth > 9) return parseFlatten(text);
  return scanFlatten(text, bs > 600);
}

const inputDir = process.env.MAKEFUN_INPUT_DIR || '/input';
const outputDir = process.env.MAKEFUN_OUTPUT_DIR || '/output';
for (const name of fs.readdirSync(inputDir)) {
  if (!name.endsWith('.in')) continue;
  const text = fs.readFileSync(inputDir + '/' + name, 'utf8');
  fs.writeFileSync(outputDir + '/' + name.slice(0, -3) + '.out', flatten(text));
}
