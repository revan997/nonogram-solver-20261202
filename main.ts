
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const U = 0, F = 1, E = 2;

function newBudget(max) { return { used: 0, max }; }
function charge(b, n) { b.used += n; return b.used <= b.max; }

function readPuzzle(text) {
  const lines = text.trim().split('\n');
  const [width, height] = lines[0].split(' ').map(Number);
  const clue = (l) => (l.trim() === '0' ? [] : l.trim().split(' ').map(Number));
  return {
    width, height,
    rows: lines.slice(1, 1 + height).map(clue),
    cols: lines.slice(1 + height, 1 + height + width).map(clue),
  };
}

function lineClue(cells) {
  const out = [];
  let r = 0;
  for (const c of cells) {
    if (c === F) r++;
    else if (r > 0) { out.push(r); r = 0; }
  }
  if (r > 0) out.push(r);
  return out;
}

function verify(puz, grid) {
  const { width: W, height: H } = puz;
  const same = (a, b) => a.length === b.length && a.every((v, i) => v === b[i]);
  for (let y = 0; y < H; y++) if (!same(lineClue(grid.subarray(y * W, (y + 1) * W)), puz.rows[y])) return false;
  for (let x = 0; x < W; x++) {
    const col = [];
    for (let y = 0; y < H; y++) col.push(grid[y * W + x]);
    if (!same(lineClue(col), puz.cols[x])) return false;
  }
  return true;
}

function gridText(puz, grid) {
  const rows = [];
  for (let y = 0; y < puz.height; y++) {
    let s = '';
    for (let x = 0; x < puz.width; x++) s += grid[y * puz.width + x] === F ? '#' : '.';
    rows.push(s);
  }
  return rows.join('\n') + '\n';
}

function solveLine(line, clue, out) {
  const n = line.length;
  const k = clue.length;
  const preE = new Int32Array(n + 1);
  const preF = new Int32Array(n + 1);
  for (let i = 0; i < n; i++) {
    preE[i + 1] = preE[i] + (line[i] === E ? 1 : 0);
    preF[i + 1] = preF[i] + (line[i] === F ? 1 : 0);
  }
  const noE = (a, b) => preE[b] - preE[a] === 0;
  const noF = (a, b) => preF[b] - preF[a] === 0;
  const W = n + 1;
  const fwd = new Uint8Array((k + 1) * W);
  for (let i = 0; i <= n; i++) fwd[i] = noF(0, i) ? 1 : 0;
  for (let j = 1; j <= k; j++) {
    const len = clue[j - 1];
    for (let i = 1; i <= n; i++) {
      let ok = fwd[j * W + i - 1] === 1 && line[i - 1] !== F;
      const s = i - len;
      if (!ok && s >= 0 && noE(s, i)) {
        ok = j === 1 ? fwd[s] === 1 : s >= 1 && line[s - 1] !== F && fwd[(j - 1) * W + s - 1] === 1;
      }
      fwd[j * W + i] = ok ? 1 : 0;
    }
  }
  if (fwd[k * W + n] !== 1) return false;
  const W2 = n + 2;
  const bwd = new Uint8Array((k + 1) * W2);
  for (let i = 0; i <= n; i++) bwd[k * W2 + i] = noF(i, n) ? 1 : 0;
  for (let j = k - 1; j >= 0; j--) {
    const len = clue[j];
    for (let i = n - 1; i >= 0; i--) {
      let ok = line[i] !== F && bwd[j * W2 + i + 1] === 1;
      const e = i + len;
      if (!ok && e <= n && noE(i, e)) {
        ok = j === k - 1 ? bwd[k * W2 + e] === 1 : e < n && line[e] !== F && bwd[(j + 1) * W2 + e + 1] === 1;
      }
      bwd[j * W2 + i] = ok ? 1 : 0;
    }
  }
  const fillMark = new Int32Array(n + 1);
  for (let j = 0; j < k; j++) {
    const len = clue[j];
    for (let s = 0; s + len <= n; s++) {
      if (!noE(s, s + len)) continue;
      const left = j === 0 ? fwd[s] === 1 : s >= 1 && line[s - 1] !== F && fwd[j * W + s - 1] === 1;
      if (!left) continue;
      const e = s + len;
      const right = j === k - 1 ? bwd[k * W2 + e] === 1 : e < n && line[e] !== F && bwd[(j + 1) * W2 + e + 1] === 1;
      if (!right) continue;
      fillMark[s]++;
      fillMark[e]--;
    }
  }
  let run = 0;
  for (let c = 0; c < n; c++) {
    run += fillMark[c];
    const canF = run > 0;
    let canE = false;
    if (line[c] !== F) {
      for (let j = 0; j <= k; j++) {
        if (fwd[j * W + c] === 1 && bwd[j * W2 + c + 1] === 1) { canE = true; break; }
      }
    }
    if (!canF && !canE) return false;
    out[c] = canF && canE ? U : canF ? F : E;
  }
  return true;
}

function propagate(puz, grid, bud, rD = null, cD = null) {
  const { width: W, height: H } = puz;
  const rowDirty = rD ?? new Uint8Array(H).fill(1);
  const colDirty = cD ?? new Uint8Array(W).fill(1);
  const rb = new Int8Array(W), ro = new Int8Array(W);
  const cb = new Int8Array(H), co = new Int8Array(H);
  for (let more = true; more;) {
    more = false;
    for (let y = 0; y < H; y++) {
      if (!rowDirty[y]) continue;
      rowDirty[y] = 0;
      let unk = 0;
      for (let x = 0; x < W; x++) { rb[x] = grid[y * W + x]; if (rb[x] === U) unk++; }
      if (!unk) continue;
      if (!charge(bud, 1)) return 'budget';
      if (!solveLine(rb, puz.rows[y], ro)) return 'contradiction';
      for (let x = 0; x < W; x++) {
        if (ro[x] !== rb[x]) { grid[y * W + x] = ro[x]; colDirty[x] = 1; more = true; }
      }
    }
    for (let x = 0; x < W; x++) {
      if (!colDirty[x]) continue;
      colDirty[x] = 0;
      let unk = 0;
      for (let y = 0; y < H; y++) { cb[y] = grid[y * W + x]; if (cb[y] === U) unk++; }
      if (!unk) continue;
      if (!charge(bud, 1)) return 'budget';
      if (!solveLine(cb, puz.cols[x], co)) return 'contradiction';
      for (let y = 0; y < H; y++) {
        if (co[y] !== cb[y]) { grid[y * W + x] = co[y]; rowDirty[y] = 1; more = true; }
      }
    }
  }
  for (let i = 0; i < grid.length; i++) if (grid[i] === U) return 'stuck';
  return verify(puz, grid) ? 'solved' : 'contradiction';
}

function trial(puz, grid, cell, value, bud) {
  const g = grid.slice();
  g[cell] = value;
  const { width: W, height: H } = puz;
  const rD = new Uint8Array(H), cD = new Uint8Array(W);
  rD[(cell / W) | 0] = 1;
  cD[cell % W] = 1;
  return { status: propagate(puz, g, bud, rD, cD), grid: g };
}

function probe(puz, grid, bud) {
  let st = propagate(puz, grid, bud);
  if (st !== 'stuck') return st;
  for (let moved = true; moved;) {
    moved = false;
    for (let cell = 0; cell < grid.length; cell++) {
      if (grid[cell] !== U) continue;
      if (bud.used > bud.max) return 'budget';
      const a = trial(puz, grid, cell, F, bud);
      if (a.status === 'solved') { grid.set(a.grid); return 'solved'; }
      if (a.status === 'budget') return 'budget';
      const b = trial(puz, grid, cell, E, bud);
      if (b.status === 'solved') { grid.set(b.grid); return 'solved'; }
      if (b.status === 'budget') return 'budget';
      if (a.status === 'contradiction' && b.status === 'contradiction') return 'contradiction';
      let changed = false;
      if (a.status === 'contradiction') { grid.set(b.grid); changed = true; }
      else if (b.status === 'contradiction') { grid.set(a.grid); changed = true; }
      else {
        for (let i = 0; i < grid.length; i++) {
          if (grid[i] === U && a.grid[i] !== U && a.grid[i] === b.grid[i]) { grid[i] = a.grid[i]; changed = true; }
        }
        if (changed) {
          st = propagate(puz, grid, bud);
          if (st !== 'stuck') return st;
        }
      }
      if (changed) moved = true;
    }
  }
  return 'stuck';
}

function branchCell(puz, grid) {
  const { width: W, height: H } = puz;
  let best = -1, bestN = Infinity;
  for (let y = 0; y < H; y++) {
    let n = 0, first = -1;
    for (let x = 0; x < W; x++) if (grid[y * W + x] === U) { n++; if (first < 0) first = y * W + x; }
    if (n > 0 && n < bestN) { bestN = n; best = first; }
  }
  for (let x = 0; x < W; x++) {
    let n = 0, first = -1;
    for (let y = 0; y < H; y++) if (grid[y * W + x] === U) { n++; if (first < 0) first = y * W + x; }
    if (n > 0 && n < bestN) { bestN = n; best = first; }
  }
  return best;
}

function search(puz, grid, bud, depth = 0) {
  const st = depth <= 1 ? probe(puz, grid, bud) : propagate(puz, grid, bud);
  if (st !== 'stuck') return st;
  const cell = branchCell(puz, grid);
  if (cell < 0) return 'contradiction';
  for (const v of [F, E]) {
    const g = grid.slice();
    g[cell] = v;
    const r = search(puz, g, bud, depth + 1);
    if (r === 'solved') { grid.set(g); return 'solved'; }
    if (r === 'budget') return 'budget';
  }
  return 'contradiction';
}

const _lm = { fwd: null, bwd: null, o: null, pp: null, zp: null, diff: null, n: 0, k: 0 };
function lineMarginals(line, clue, prior, out) {
  const n = line.length, k = clue.length;
  if (!_lm.fwd || _lm.n < n || _lm.k < k) {
    _lm.n = Math.max(_lm.n, n); _lm.k = Math.max(_lm.k, k);
    _lm.fwd = new Float64Array((_lm.k + 1) * (_lm.n + 1));
    _lm.bwd = new Float64Array((_lm.k + 1) * (_lm.n + 2));
    _lm.o = new Float64Array(_lm.n);
    _lm.pp = new Float64Array(_lm.n + 1);
    _lm.zp = new Int32Array(_lm.n + 1);
    _lm.diff = new Float64Array(_lm.n + 1);
  }
  const { fwd, bwd, o, pp, zp, diff } = _lm;

  fwd.fill(0);
  bwd.fill(0);
  let logs = 0, cnt = 0;
  for (let i = 0; i < n; i++) {
    if (line[i] === U) {
      const q = Math.min(0.999999, Math.max(0.000001, prior[i]));
      logs += Math.log(q / (1 - q)); cnt++;
    }
  }
  const g = cnt ? Math.exp(logs / cnt) : 1;
  for (let i = 0; i < n; i++) {
    if (line[i] === E) o[i] = 0;
    else if (line[i] === F) o[i] = 1;
    else { const q = Math.min(0.999999, Math.max(0.000001, prior[i])); o[i] = (q / (1 - q)) / g; }
  }
  pp[0] = 1; zp[0] = 0;
  for (let i = 0; i < n; i++) {
    pp[i + 1] = pp[i] * (o[i] > 0 ? o[i] : 1);
    zp[i + 1] = zp[i] + (o[i] === 0 ? 1 : 0);
  }
  const blockProd = (s, e) => (zp[e] - zp[s] > 0 ? 0 : pp[e] / pp[s]);
  const canEmpty = (i) => line[i] !== F;

  const W = n + 1;
  fwd[0] = 1;
  for (let i = 1; i <= n; i++) fwd[i] = canEmpty(i - 1) ? fwd[i - 1] : 0;
  for (let j = 1; j <= k; j++) {
    const len = clue[j - 1];
    for (let i = 1; i <= n; i++) {
      let v = canEmpty(i - 1) ? fwd[j * W + i - 1] : 0;
      const s = i - len;
      if (s >= 0) {
        const bp = blockProd(s, i);
        if (bp > 0) {
          const left = j === 1 ? fwd[s] : s >= 1 && canEmpty(s - 1) ? fwd[(j - 1) * W + s - 1] : 0;
          v += left * bp;
        }
      }
      fwd[j * W + i] = v;
    }
  }
  const Z = fwd[k * W + n];
  if (!(Z > 0)) return false;

  const W2 = n + 2;
  for (let i = 0; i <= n; i++) bwd[k * W2 + i] = 1;
  for (let i = n - 1; i >= 0; i--) bwd[k * W2 + i] = canEmpty(i) ? bwd[k * W2 + i + 1] : 0;
  for (let j = k - 1; j >= 0; j--) {
    const len = clue[j];
    for (let i = n - 1; i >= 0; i--) {
      let v = canEmpty(i) ? bwd[j * W2 + i + 1] : 0;
      const e = i + len;
      if (e <= n) {
        const bp = blockProd(i, e);
        if (bp > 0) {
          const right = j === k - 1 ? bwd[k * W2 + e] : e < n && canEmpty(e) ? bwd[(j + 1) * W2 + e + 1] : 0;
          v += right * bp;
        }
      }
      bwd[j * W2 + i] = v;
    }
  }

  for (let i = 0; i <= n; i++) diff[i] = 0;
  for (let j = 0; j < k; j++) {
    const len = clue[j];
    for (let s = 0; s + len <= n; s++) {
      const bp = blockProd(s, s + len);
      if (bp === 0) continue;
      const left = j === 0 ? fwd[s] : s >= 1 && canEmpty(s - 1) ? fwd[j * W + s - 1] : 0;
      if (left === 0) continue;
      const e = s + len;
      const right = j === k - 1 ? bwd[k * W2 + e] : e < n && canEmpty(e) ? bwd[(j + 1) * W2 + e + 1] : 0;
      if (right === 0) continue;
      const w = left * bp * right;
      diff[s] += w;
      diff[e] -= w;
    }
  }
  let run = 0;
  for (let c = 0; c < n; c++) {
    run += diff[c];
    if (line[c] === F) out[c] = 1;
    else if (line[c] === E) out[c] = 0;
    else {
      let m = run / Z;
      if (!(m >= 0)) m = 0;
      if (m > 1) m = 1;
      out[c] = Math.min(0.999999, Math.max(0.000001, m));
    }
  }
  return true;
}

const SIG = (x) => 1 / (1 + Math.exp(-x));

function bpSweep(puz, grid, lr, lc, mR, mC, bud, lambda = 0.5) {
  const { width: W, height: H } = puz;
  const line = new Int8Array(Math.max(W, H));
  const prior = new Float64Array(Math.max(W, H));
  const out = new Float64Array(Math.max(W, H));
  let maxD = 0;
  for (let y = 0; y < H; y++) {
    for (let x = 0; x < W; x++) { line[x] = grid[y * W + x]; prior[x] = SIG(lc[y * W + x]); }
    if (!charge(bud, 2)) return { ok: 'budget', maxD: 0 };
    if (!lineMarginals(line.subarray(0, W), puz.rows[y], prior, out)) return { ok: 'infeasible', maxD: 0 };
    for (let x = 0; x < W; x++) {
      const i = y * W + x;
      mR[i] = out[x];
      if (grid[i] === U) {
        const mo = out[x] / (1 - out[x]);
        const nl = Math.log(mo) - lc[i];
        const d = Math.abs(nl - lr[i]);
        if (d > maxD) maxD = d;
        lr[i] = (1 - lambda) * lr[i] + lambda * nl;
      }
    }
  }
  for (let x = 0; x < W; x++) {
    for (let y = 0; y < H; y++) { line[y] = grid[y * W + x]; prior[y] = SIG(lr[y * W + x]); }
    if (!charge(bud, 2)) return { ok: 'budget', maxD: 0 };
    if (!lineMarginals(line.subarray(0, H), puz.cols[x], prior, out)) return { ok: 'infeasible', maxD: 0 };
    for (let y = 0; y < H; y++) {
      const i = y * W + x;
      mC[i] = out[y];
      if (grid[i] === U) {
        const mo = out[y] / (1 - out[y]);
        const nl = Math.log(mo) - lr[i];
        const d = Math.abs(nl - lc[i]);
        if (d > maxD) maxD = d;
        lc[i] = (1 - lambda) * lc[i] + lambda * nl;
      }
    }
  }
  return { ok: 'ok', maxD };
}

function bpConverge(puz, grid, lr, lc, mR, mC, bud, maxIter = 50, lambda = 0.5) {
  const { width: W, height: H } = puz;
  const N = W * H;
  let filled = 0;
  for (const c of puz.rows) for (const b of c) filled += b;
  const dens = Math.min(0.9, Math.max(0.1, filled / N));
  const logDens = Math.log(dens / (1 - dens));
  const prevBelief = new Float64Array(N);
  for (let i = 0; i < N; i++) prevBelief[i] = SIG(lr[i] + lc[i] + logDens);
  for (let it = 0; it < maxIter; it++) {
    const r = bpSweep(puz, grid, lr, lc, mR, mC, bud, lambda);
    if (r.ok !== 'ok') return r.ok;

    let maxD = 0;
    for (let i = 0; i < N; i++) {
      if (grid[i] !== U) continue;
      const b = SIG(lr[i] + lc[i] + logDens);
      const d = Math.abs(b - prevBelief[i]);
      if (d > maxD) maxD = d;
      prevBelief[i] = b;
    }
    if (maxD < 0.002) return 'ok';
  }
  return 'ok';
}

function dfsGuided(puz, grid, bud, order, val, depth = 0) {
  const st = propagate(puz, grid, bud);
  if (st !== 'stuck') return st;
  let cell = -1;
  for (let i = depth; i < order.length; i++) {
    if (grid[order[i]] === U) { cell = order[i]; break; }
  }
  if (cell < 0) return 'contradiction';
  const first = val[cell] === 1 ? F : E;
  for (const v of [first, first === F ? E : F]) {
    const g = grid.slice();
    g[cell] = v;
    const r = dfsGuided(puz, g, bud, order, val, depth + 1);
    if (r === 'solved') { grid.set(g); return 'solved'; }
    if (r === 'budget') return 'budget';
  }
  return 'contradiction';
}

function bpSolve(puz, grid, bud, opts = {}) {
  const { width: W, height: H } = puz;
  const N = W * H;
  let filled = 0;
  for (const c of puz.rows) for (const b of c) filled += b;
  const dens = Math.min(0.9, Math.max(0.1, filled / N));
  const logDens = Math.log(dens / (1 - dens));
  const lambda = opts.lambda ?? 0.5;
  const thresh = opts.thresh ?? 0.999;
  const lr = new Float64Array(N);
  const lc = new Float64Array(N);
  const mR = new Float64Array(N), mC = new Float64Array(N);
  const belief = (i) => SIG(lr[i] + lc[i] + logDens);

  const frames = [];
  let backtracks = 0;
  let gaveUp = false;
  const unkCount = () => { let n = 0; for (let i = 0; i < N; i++) if (grid[i] === U) n++; return n; };
  const applyCells = (cellsArr, vals) => {
    for (let t = 0; t < cellsArr.length; t++) {
      const c = cellsArr[t];
      grid[c] = vals[t];
      lr[c] = vals[t] === F ? 30 : -30;
      lc[c] = vals[t] === F ? 30 : -30;
    }
  };

  for (let round = 0; round < 600; round++) {
    const st = propagate(puz, grid, bud);
    if (st === 'solved') return 'solved';
    if (st === 'budget') return 'budget';
    if (st === 'contradiction') {
      if (!backtrack()) return gaveUp ? 'giveup' : 'contradiction';
      continue;
    }

    if (unkCount() <= 40) {
      const cv = bpConverge(puz, grid, lr, lc, mR, mC, bud, 30, lambda);
      if (cv === 'budget') return 'budget';
      if (cv === 'infeasible') {
        if (!backtrack()) return gaveUp ? 'giveup' : 'contradiction';
        continue;
      }
      const order = [];
      const val = new Int8Array(N);
      for (let i = 0; i < N; i++) {
        if (grid[i] === U) {
          order.push(i);
          val[i] = belief(i) > 0.5 ? 1 : 2;
        }
      }
      order.sort((a, b) => Math.abs(belief(b) - 0.5) - Math.abs(belief(a) - 0.5));
      const r = dfsGuided(puz, grid, bud, order, val);
      if (r === 'solved') return 'solved';
      if (r === 'budget') return 'budget';
      if (!backtrack()) return gaveUp ? 'giveup' : 'contradiction';
      continue;
    }
    const cv = bpConverge(puz, grid, lr, lc, mR, mC, bud, 40, lambda);
    if (cv === 'budget') return 'budget';
    if (cv === 'infeasible') {
      if (!backtrack()) return gaveUp ? 'giveup' : 'contradiction';
      continue;
    }
    const cands = [];
    let bestCell = -1, bestD = -1, bestVal = F;
    for (let i = 0; i < N; i++) {
      if (grid[i] !== U) continue;
      const a = mR[i], b = mC[i];
      const d = Math.abs(belief(i) - 0.5);
      if (d > bestD) { bestD = d; bestCell = i; bestVal = belief(i) > 0.5 ? F : E; }
      if (a > thresh && b > thresh) cands.push({ cell: i, val: F, d: Math.min(a, b) });
      else if (a < 1 - thresh && b < 1 - thresh) cands.push({ cell: i, val: E, d: Math.min(1 - a, 1 - b) });
    }
    if (bestCell < 0) return 'stuck';
    cands.sort((x, y) => y.d - x.d);

    const batch = cands;
    if (batch.length > 0) {
      const cellsArr = batch.map((c) => c.cell);
      const vals = batch.map((c) => c.val);
      frames.push({
        grid: grid.slice(), lr: lr.slice(), lc: lc.slice(),
        alts: [
          [cellsArr, vals],
          [[cellsArr[0]], [vals[0]]],
          [[cellsArr[0]], [vals[0] === F ? E : F]],
        ],
        altIdx: 0,
      });
      applyCells(cellsArr, vals);
    } else {

      frames.push({
        grid: grid.slice(), lr: lr.slice(), lc: lc.slice(),
        alts: [
          [[bestCell], [bestVal]],
          [[bestCell], [bestVal === F ? E : F]],
        ],
        altIdx: 0,
      });
      applyCells([bestCell], [bestVal]);
    }
    if (frames.length > 4000) return 'stuck';
  }
  return 'stuck';

  function backtrack() {
    if (++backtracks > 60) { gaveUp = true; return false; }
    while (frames.length > 0) {
      const fr = frames[frames.length - 1];
      fr.altIdx++;
      if (fr.altIdx >= fr.alts.length) { frames.pop(); continue; }
      grid.set(fr.grid);
      lr.set(fr.lr);
      lc.set(fr.lc);
      const [cellsArr, vals] = fr.alts[fr.altIdx];
      applyCells(cellsArr, vals);
      return true;
    }
    return false;
  }
}

const BP_PARAMS = [
  { lambda: 0.5, batchMax: 20, thresh: 0.999 },
  { lambda: 0.3, batchMax: 10, thresh: 0.999 },
  { lambda: 0.7, batchMax: 50, thresh: 0.99 },
  { lambda: 0.5, batchMax: 1, thresh: 0.999 },
];

function solvePuzzle(puz, bud) {
  const area = puz.width * puz.height;

  if (area <= 2600) {
    const grid = new Int8Array(area);
    const st = search(puz, grid, bud);
    return { grid, solved: st === 'solved' };
  }

  for (const params of BP_PARAMS) {
    const grid = new Int8Array(area);
    const st0 = propagate(puz, grid, bud);
    if (st0 === 'solved') return { grid, solved: true };
    if (st0 === 'budget') return { grid, solved: false };
    if (st0 === 'contradiction') continue;
    const st = bpSolve(puz, grid, bud, params);
    if (st === 'solved') return { grid, solved: true };
    if (st === 'budget') return { grid, solved: false };

  }

  const grid = new Int8Array(area);
  const st2 = search(puz, grid, bud);
  return { grid, solved: st2 === 'solved' };
}

const TOTAL_WORK = 1800000;

function main() {
  const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
  const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
  const ids = readdirSync(I).sort();
  const jobs = ids.map((id) => {
    const puz = readPuzzle(readFileSync(join(I, id, 'puzzle.txt'), 'utf8'));
    return { id, puz, area: puz.width * puz.height };
  });
  jobs.sort((a, b) => a.area - b.area);

  let usedTotal = 0;
  for (let i = 0; i < jobs.length; i++) {
    const { id, puz } = jobs[i];
    const left = jobs.length - i;

    const share = Math.max(1000, Math.floor((TOTAL_WORK - usedTotal) / left));
    const bud = newBudget(share);
    const { grid } = solvePuzzle(puz, bud);
    usedTotal += bud.used;

    mkdirSync(join(O, id), { recursive: true });
    writeFileSync(join(O, id, 'solution.txt'), gridText(puz, grid));
  }
}

function bpDfs(puz, grid, bud, sweepsPerNode = 5) {
  const { width: W, height: H } = puz;
  const N = W * H;
  let filled = 0;
  for (const c of puz.rows) for (const b of c) filled += b;
  const dens = Math.min(0.9, Math.max(0.1, filled / N));
  const logDens = Math.log(dens / (1 - dens));
  const lr = new Float64Array(N);
  const lc = new Float64Array(N);
  const mR = new Float64Array(N), mC = new Float64Array(N);
  const belief = (i) => SIG(lr[i] + lc[i] + logDens);

  function dfs(g, lrS, lcS) {
    const st = propagate(puz, g, bud);
    if (st !== 'stuck') return st;

    for (let s = 0; s < sweepsPerNode; s++) {
      const r = bpSweep(puz, g, lrS, lcS, mR, mC, bud, 0.5);
      if (r.ok === 'budget') return 'budget';
      if (r.ok === 'infeasible') return 'contradiction';
    }
    let best = -1, bestD = -1, bestVal = F;
    for (let i = 0; i < N; i++) {
      if (g[i] !== U) continue;
      const d = Math.abs(belief(i) - 0.5);
      if (d > bestD) { bestD = d; best = i; bestVal = belief(i) > 0.5 ? F : E; }
    }
    if (best < 0) return 'contradiction';
    for (const v of [bestVal, bestVal === F ? E : F]) {
      const g2 = g.slice();
      const lr2 = lrS.slice(), lc2 = lcS.slice();
      g2[best] = v;
      lr2[best] = v === F ? 30 : -30;
      lc2[best] = v === F ? 30 : -30;
      const r = dfs(g2, lr2, lc2);
      if (r === 'solved') { g.set(g2); return 'solved'; }
      if (r === 'budget') return 'budget';
    }
    return 'contradiction';
  }
  return dfs(grid, lr, lc);
}

export { solveLine, lineMarginals, propagate, probe, search, bpSolve, bpDfs, solvePuzzle, readPuzzle, verify, gridText, main };
import { pathToFileURL } from 'node:url';
if (process.argv[1] && import.meta.url === pathToFileURL(process.argv[1]).href) main();
