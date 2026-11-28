// png-squeeze entry — FINAL (step 2).
// Squeezes each screenshot losslessly by trying every exact representation the contest's
// decoder accepts and keeping the smallest file per image:
//   * colour-type reduction: palette (type 3, transparent entries first so tRNS stays short)
//     when the image holds at most 256 colours; grey (0) / grey+alpha (4) when every pixel
//     is grey; RGB (2) instead of RGBA (6) when fully opaque; and a tRNS colour key when a
//     single fully transparent value is the only transparency in the image;
//   * palette orders: by pixel count and by luminance;
//   * filter strategies per form: every fixed filter, a per-row minimum-signed-sum choice
//     and a per-row fewest-distinct-byte-pairs choice — each screened by an actual zlib
//     level-6 deflate of the filtered data, weighed with its PLTE/tRNS chunk bytes;
//   * the best screened candidates are then re-deflated at level 9 under several
//     memLevel/strategy settings and the smallest finished PNG wins. The fixed-Paeth
//     full-RGBA encoding (the house baseline's own recipe) is always among the final
//     candidates, so no image can come out worse than that recipe.
// All choices are a fixed function of the pixels (no clock, no randomness), so two runs
// write identical bytes. Node built-ins only.
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';
import { constants, deflateSync, inflateSync } from 'node:zlib';

const INPUT_DIR = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const OUTPUT_DIR = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';

// --- CRC-32 (PNG) -----------------------------------------------------------
const CRC_TABLE = (() => {
  const t = new Int32Array(256);
  for (let n = 0; n < 256; n++) {
    let c = n;
    for (let k = 0; k < 8; k++) c = c & 1 ? 0xedb88320 ^ (c >>> 1) : c >>> 1;
    t[n] = c;
  }
  return t;
})();
function crc32(bytes, start, end) {
  let c = -1;
  for (let i = start; i < end; i++) c = CRC_TABLE[(c ^ bytes[i]) & 0xff] ^ (c >>> 8);
  return (c ^ -1) >>> 0;
}

// --- PNG writing ------------------------------------------------------------
function pngFile(chunks) {
  let size = 8;
  for (const [, data] of chunks) size += 12 + data.length;
  const out = new Uint8Array(size);
  const view = new DataView(out.buffer);
  out.set([137, 80, 78, 71, 13, 10, 26, 10], 0);
  let at = 8;
  for (const [type, data] of chunks) {
    view.setUint32(at, data.length);
    for (let i = 0; i < 4; i++) out[at + 4 + i] = type.charCodeAt(i);
    out.set(data, at + 8);
    view.setUint32(at + 8 + data.length, crc32(out, at + 4, at + 8 + data.length));
    at += 12 + data.length;
  }
  return out;
}
function ihdr(width, height, colourType) {
  const d = new Uint8Array(13);
  const v = new DataView(d.buffer);
  v.setUint32(0, width);
  v.setUint32(4, height);
  d[8] = 8; // bit depth
  d[9] = colourType;
  return d;
}

// --- PNG decoding (8-bit, non-interlaced, colour types 0/2/3/4/6) -----------
function paeth(a, b, c) {
  const p = a + b - c;
  const pa = Math.abs(p - a);
  const pb = Math.abs(p - b);
  const pc = Math.abs(p - c);
  if (pa <= pb && pa <= pc) return a;
  return pb <= pc ? b : c;
}
function decodePng(bytes) {
  const view = new DataView(bytes.buffer, bytes.byteOffset, bytes.byteLength);
  let at = 8;
  let width = 0, height = 0, colourType = 6, palette = null, trns = null;
  const idat = [];
  while (at < bytes.length) {
    const len = view.getUint32(at);
    const type = String.fromCharCode(bytes[at + 4], bytes[at + 5], bytes[at + 6], bytes[at + 7]);
    const data = bytes.subarray(at + 8, at + 8 + len);
    if (type === 'IHDR') {
      width = view.getUint32(at + 8);
      height = view.getUint32(at + 12);
      colourType = data[9];
    } else if (type === 'PLTE') palette = data;
    else if (type === 'tRNS') trns = data;
    else if (type === 'IDAT') idat.push(data);
    at += 12 + len;
  }
  let total = 0;
  for (const part of idat) total += part.length;
  const zdata = new Uint8Array(total);
  let off = 0;
  for (const part of idat) { zdata.set(part, off); off += part.length; }
  const raw = inflateSync(zdata);
  const channels = { 0: 1, 2: 3, 3: 1, 4: 2, 6: 4 }[colourType];
  const stride = width * channels;
  const samples = new Uint8Array(stride * height);
  for (let y = 0; y < height; y++) {
    const f = raw[y * (stride + 1)];
    const rowAt = y * (stride + 1) + 1;
    const outAt = y * stride;
    const upAt = (y - 1) * stride;
    for (let i = 0; i < stride; i++) {
      const v = raw[rowAt + i];
      const a = i >= channels ? samples[outAt + i - channels] : 0;
      const b = y > 0 ? samples[upAt + i] : 0;
      const c = y > 0 && i >= channels ? samples[upAt + i - channels] : 0;
      let r;
      if (f === 0) r = v;
      else if (f === 1) r = v + a;
      else if (f === 2) r = v + b;
      else if (f === 3) r = v + ((a + b) >> 1);
      else r = v + paeth(a, b, c);
      samples[outAt + i] = r & 0xff;
    }
  }
  const rgba = new Uint8Array(width * height * 4);
  for (let i = 0, s = 0, d = 0; i < width * height; i++, d += 4) {
    if (colourType === 6) { rgba.set(samples.subarray(s, s + 4), d); s += 4; }
    else if (colourType === 2) {
      rgba[d] = samples[s]; rgba[d + 1] = samples[s + 1]; rgba[d + 2] = samples[s + 2];
      const keyed = trns && samples[s] === ((trns[0] << 8) | trns[1]) && samples[s + 1] === ((trns[2] << 8) | trns[3]) && samples[s + 2] === ((trns[4] << 8) | trns[5]);
      rgba[d + 3] = keyed ? 0 : 255;
      s += 3;
    } else if (colourType === 0) {
      const g = samples[s];
      rgba[d] = g; rgba[d + 1] = g; rgba[d + 2] = g;
      rgba[d + 3] = trns && g === ((trns[0] << 8) | trns[1]) ? 0 : 255;
      s += 1;
    } else if (colourType === 4) {
      const g = samples[s];
      rgba[d] = g; rgba[d + 1] = g; rgba[d + 2] = g; rgba[d + 3] = samples[s + 1];
      s += 2;
    } else {
      const idx = samples[s];
      rgba[d] = palette[idx * 3]; rgba[d + 1] = palette[idx * 3 + 1]; rgba[d + 2] = palette[idx * 3 + 2];
      rgba[d + 3] = trns && idx < trns.length ? trns[idx] : 255;
      s += 1;
    }
  }
  return { rgba, width, height };
}

// --- Filtering ---------------------------------------------------------------
function filterRowInto(type, cur, prev, bpp, out) {
  const n = cur.length;
  if (type === 0) { out.set(cur); return; }
  for (let i = 0; i < n; i++) {
    const a = i >= bpp ? cur[i - bpp] : 0;
    const b = prev === null ? 0 : prev[i];
    const c = prev !== null && i >= bpp ? prev[i - bpp] : 0;
    let pred;
    if (type === 1) pred = a;
    else if (type === 2) pred = b;
    else if (type === 3) pred = (a + b) >> 1;
    else pred = paeth(a, b, c);
    out[i] = (cur[i] - pred) & 0xff;
  }
}
function signedAbsSum(row) {
  let s = 0;
  for (let i = 0; i < row.length; i++) { const v = row[i]; s += v < 128 ? v : 256 - v; }
  return s;
}
const pairSeen = new Uint32Array(65536);
let pairStamp = 0;
function distinctPairs(row) {
  pairStamp++;
  let n = 0;
  for (let i = 1; i < row.length; i++) {
    const p = (row[i - 1] << 8) | row[i];
    if (pairSeen[p] !== pairStamp) { pairSeen[p] = pairStamp; n++; }
  }
  return n;
}
// Filter `samples` by `choice`: a fixed filter type for every row, or 'minsum' / 'pairs'
// for a per-row choice by that heuristic (the lower filter type wins a tie).
function filterData(samples, width, height, bpp, choice) {
  const stride = width * bpp;
  const raw = new Uint8Array(height * (stride + 1));
  if (typeof choice === 'number') {
    for (let y = 0; y < height; y++) {
      const cur = samples.subarray(y * stride, (y + 1) * stride);
      const prev = y === 0 ? null : samples.subarray((y - 1) * stride, y * stride);
      const at = y * (stride + 1);
      raw[at] = choice;
      filterRowInto(choice, cur, prev, bpp, raw.subarray(at + 1, at + 1 + stride));
    }
    return raw;
  }
  const trials = Array.from({ length: 5 }, () => new Uint8Array(stride));
  for (let y = 0; y < height; y++) {
    const cur = samples.subarray(y * stride, (y + 1) * stride);
    const prev = y === 0 ? null : samples.subarray((y - 1) * stride, y * stride);
    let bestType = 0, bestCost = Infinity;
    for (let t = 0; t < 5; t++) {
      filterRowInto(t, cur, prev, bpp, trials[t]);
      const cost = choice === 'minsum' ? signedAbsSum(trials[t]) : distinctPairs(trials[t]);
      if (cost < bestCost) { bestCost = cost; bestType = t; }
    }
    const at = y * (stride + 1);
    raw[at] = bestType;
    raw.set(trials[bestType], at + 1);
  }
  return raw;
}

// --- Image analysis and exact alternative forms ------------------------------
// Returns { opaque, grey, colours } where colours is a list of {r,g,b,a,count} when the
// image holds at most 256 distinct RGBA values, else null.
function analyse(rgba) {
  let opaque = true, grey = true;
  const counts = new Map();
  let many = false;
  for (let d = 0; d < rgba.length; d += 4) {
    const r = rgba[d], g = rgba[d + 1], b = rgba[d + 2], a = rgba[d + 3];
    if (a !== 255) opaque = false;
    if (r !== g || r !== b) grey = false;
    if (!many) {
      const key = ((r << 24) | (g << 16) | (b << 8) | a) >>> 0;
      const k = counts.get(key);
      if (k === undefined) {
        if (counts.size === 256) many = true;
        else counts.set(key, 1);
      } else counts.set(key, k + 1);
    }
  }
  const colours = many ? null : [...counts.entries()].map(([key, count]) => ({
    r: (key >>> 24) & 0xff, g: (key >>> 16) & 0xff, b: (key >>> 8) & 0xff, a: key & 0xff, count,
  }));
  return { opaque, grey, colours };
}
// The single fully transparent sample value usable as a tRNS key, or -1: every non-opaque
// pixel has alpha 0 and that exact value, and no opaque pixel holds the value.
function transparentKey(rgba, grey) {
  let key = -1;
  for (let d = 0; d < rgba.length; d += 4) {
    const a = rgba[d + 3];
    if (a === 255) continue;
    if (a !== 0) return -1;
    const v = grey ? rgba[d] : (rgba[d] << 16) | (rgba[d + 1] << 8) | rgba[d + 2];
    if (key === -1) key = v;
    else if (key !== v) return -1;
  }
  if (key === -1) return -1;
  for (let d = 0; d < rgba.length; d += 4) {
    if (rgba[d + 3] !== 255) continue;
    const v = grey ? rgba[d] : (rgba[d] << 16) | (rgba[d + 1] << 8) | rgba[d + 2];
    if (v === key) return -1;
  }
  return key;
}
function channelSamples(rgba, colourType) {
  const n = rgba.length >>> 2;
  if (colourType === 6) return rgba;
  const ch = colourType === 0 ? 1 : colourType === 4 ? 2 : 3;
  const out = new Uint8Array(n * ch);
  for (let i = 0, d = 0, s = 0; i < n; i++, d += 4, s += ch) {
    if (colourType === 0) out[s] = rgba[d];
    else if (colourType === 4) { out[s] = rgba[d]; out[s + 1] = rgba[d + 3]; }
    else { out[s] = rgba[d]; out[s + 1] = rgba[d + 1]; out[s + 2] = rgba[d + 2]; }
  }
  return out;
}
// Palette form for one ordering: transparent entries first (by alpha) so tRNS covers only
// the leading entries; the rest by count or by luminance.
function paletteForm(rgba, colours, order) {
  const lum = (c) => 299 * c.r + 587 * c.g + 114 * c.b;
  const entries = [...colours].sort((x, y) => {
    const tx = x.a === 255 ? 1 : 0, ty = y.a === 255 ? 1 : 0;
    if (tx !== ty) return tx - ty;
    if (tx === 0 && x.a !== y.a) return x.a - y.a;
    if (order === 'luminance') return lum(x) - lum(y) || x.count - y.count;
    return y.count - x.count || lum(x) - lum(y);
  });
  const index = new Map(entries.map((c, i) => [((c.r << 24) | (c.g << 16) | (c.b << 8) | c.a) >>> 0, i]));
  const plte = new Uint8Array(entries.length * 3);
  let transparent = 0;
  entries.forEach((c, i) => {
    plte[i * 3] = c.r; plte[i * 3 + 1] = c.g; plte[i * 3 + 2] = c.b;
    if (c.a !== 255) transparent = i + 1;
  });
  const trns = transparent === 0 ? null : Uint8Array.from(entries.slice(0, transparent), (c) => c.a);
  const indices = new Uint8Array(rgba.length >>> 2);
  for (let i = 0, d = 0; i < indices.length; i++, d += 4) {
    indices[i] = index.get(((rgba[d] << 24) | (rgba[d + 1] << 16) | (rgba[d + 2] << 8) | rgba[d + 3]) >>> 0);
  }
  return { colourType: 3, bpp: 1, samples: indices, plte, trns };
}
// Every exact form worth trying for this image.
function formsOf(rgba) {
  const { opaque, grey, colours } = analyse(rgba);
  const forms = [];
  if (colours !== null) {
    const byCount = paletteForm(rgba, colours, 'count');
    byCount.choices = [0, 'minsum'];
    forms.push(byCount);
    const byLum = paletteForm(rgba, colours, 'luminance');
    byLum.choices = [0, 'minsum'];
    forms.push(byLum);
    if (!grey) return forms;
  }
  const key = opaque ? -1 : transparentKey(rgba, grey);
  let ct, trns = null;
  if (grey) {
    ct = opaque || key !== -1 ? 0 : 4;
    if (key !== -1) trns = Uint8Array.of(0, key);
  } else {
    ct = opaque || key !== -1 ? 2 : 6;
    if (key !== -1) trns = Uint8Array.of(0, (key >>> 16) & 0xff, 0, (key >>> 8) & 0xff, 0, key & 0xff);
  }
  const form = {
    colourType: ct,
    bpp: { 0: 1, 2: 3, 4: 2, 6: 4 }[ct],
    samples: channelSamples(rgba, ct),
    plte: null,
    trns,
    // Wide forms (3-4 bytes a pixel) screen the fixed filters and min-sum; the pairs
    // heuristic is only worth its extra passes on narrow forms (1-2 bytes a pixel).
    choices: ct <= 4 && ({ 0: 1, 2: 3, 4: 2, 6: 4 })[ct] <= 2
      ? [0, 1, 2, 4, 'minsum', 'pairs']
      : [0, 1, 2, 4, 'minsum'],
  };
  forms.push(form);
  return forms;
}

// --- Squeeze one image ---------------------------------------------------------
const SCREEN_OPTS = { level: 6 };
const FINAL_OPTS = [
  { level: 9 },
  { level: 9, memLevel: 9 },
  { level: 9, strategy: constants.Z_FILTERED },
];
function buildPng(width, height, form, idat) {
  const chunks = [['IHDR', ihdr(width, height, form.colourType)]];
  if (form.plte !== null) chunks.push(['PLTE', form.plte]);
  if (form.trns !== null) chunks.push(['tRNS', form.trns]);
  chunks.push(['IDAT', new Uint8Array(idat.buffer, idat.byteOffset, idat.length)]);
  chunks.push(['IEND', new Uint8Array(0)]);
  return pngFile(chunks);
}
function squeeze(rgba, width, height) {
  // Screen every (form, filter choice) with one level-6 deflate, weighed as finished-file
  // bytes (the constant 57 bytes of signature/IHDR/IDAT/IEND framing plus PLTE/tRNS).
  const screened = [];
  let baselineCand = null;
  for (const form of formsOf(rgba)) {
    const overhead = 57 + (form.plte ? 12 + form.plte.length : 0) + (form.trns ? 12 + form.trns.length : 0);
    for (const choice of form.choices) {
      const raw = filterData(form.samples, width, height, form.bpp, choice);
      const bytes = deflateSync(raw, SCREEN_OPTS).length + overhead;
      screened.push({ form, raw, bytes });
      if (form.colourType === 6 && choice === 4) baselineCand = { form, raw };
    }
  }
  // Safety net: the baseline recipe itself (RGBA, fixed Paeth) when the channel form was
  // a reduced one and so was never built above.
  if (baselineCand === null) {
    const form = { colourType: 6, bpp: 4, samples: rgba, plte: null, trns: null };
    baselineCand = { form, raw: filterData(rgba, width, height, 4, 4) };
  }
  screened.sort((a, b) => a.bytes - b.bytes);
  const finalists = screened.slice(0, 2);
  if (!finalists.some((c) => c.raw === baselineCand.raw)) finalists.push(baselineCand);
  let best = null;
  for (const cand of finalists) {
    for (const opts of FINAL_OPTS) {
      const file = buildPng(width, height, cand.form, deflateSync(cand.raw, opts));
      if (best === null || file.length < best.length) best = file;
    }
  }
  return best;
}

// --- Main --------------------------------------------------------------------
for (const id of readdirSync(INPUT_DIR).sort()) {
  const { rgba, width, height } = decodePng(new Uint8Array(readFileSync(join(INPUT_DIR, id, 'image.png'))));
  mkdirSync(join(OUTPUT_DIR, id), { recursive: true });
  writeFileSync(join(OUTPUT_DIR, id, 'image.png'), squeeze(rgba, width, height));
}
