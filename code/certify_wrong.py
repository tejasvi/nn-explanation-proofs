"""Search for certificates that a program is WRONG (untrusted: floating point twin of the Lean engine, same enclosures as certify5).

* box_beats(n, t, levels): a tree of boxes over [-1,1]^d. On some leaves the claim `Pr.beats` ("for every machine evaluation some
  output is strictly larger than the one the program names") certainly holds; the search stops when their volume reaches the
  highest level it aims at (default levels 1.01% and 10.01%). Best-first: boxes are split in order of the sampled disagreement
  they hold; the verdict on a box follows the kernel's `clR` on `Pr.beats` step by step (`beat_ok`), with certify5's margins.
* value_box(n, t, eps): one small box on which |program - clip(network)| > eps certainly (the kernel's `clB` on `Pr.exceeds`).
* fin_wrong(n, t): the inputs of a finite domain on which the network's answer certainly differs from the program's.
* row_verdicts(n, t, rows): for exact points, tiny boxes on which `clB` certainly accepts agreement (`Pr.labels`) or
  disagreement (`Pr.beats`), or `Pr.within` / `Pr.exceeds` for one clipped output.
Nothing here is believed; Lean decides every verdict again in exact integers.
"""
import os, sys, time
from fractions import Fraction as Fr
import numpy as np, torch
sys.path.insert(0, os.environ.get('PR_CODE5', '/opt/study/code5'))
from certify5 import Net, Enc, ex, sides, sub, D64
from translate import evtree
torch.set_num_threads(int(os.environ.get('PR_THREADS', '8')))
S0 = 1 << 40
LEVELS = (Fr(101, 10000), Fr(1001, 10000))   # proven wrong: more than 1%; clearly wrong: more than 10%


# ---- verdicts on boxes ----------------------------------------------------------------------------------------------------
def leaf_beats(k, y, B, m, strict):
    """the kernel on `beatClaim d k m`: clR (strict = False) or stripsK (strict = True). The claim is an `ite` for j = m-1 down to
    0 (j != k): y_k - y_j certainly < 0 ends with yes, certainly >= 0 goes on; clR allows one undecided step (it then continues
    with stripsK), stripsK allows none; reaching the end (`0 < 0`) is no."""
    ok = torch.zeros(B, dtype=torch.bool); alive = torch.ones(B, dtype=torch.bool); seen = torch.full((B,), bool(strict), dtype=torch.bool)
    for j in reversed(range(m)):
        if j == k: continue
        ge, lt = sides(Enc(y.A[:, k] - y.A[:, j], y.R[:, k] + y.R[:, j]))
        ok |= alive & lt
        und = alive & ~ge & ~lt
        alive = alive & ~lt & ~(und & seen)
        seen = seen | und
    return ok


def beat_ok(t, y, env, B, d, m, strict=False):
    """True where the kernel's verdict on `Pr.beats` is `ok` or strips without any strip (share 0)"""
    if B == 0: return torch.zeros(0, dtype=torch.bool)
    if t[0] == 'ret':
        k = t[1]
        if isinstance(k, list) or not float(k).is_integer() or not (0 <= int(k) < m): return torch.zeros(B, dtype=torch.bool)
        return leaf_beats(int(k), y, B, m, strict)
    q = ex(('sub', t[2], t[1]), env, B, d); yes, no = sides(q); out = torch.zeros(B, dtype=torch.bool); mid = ~(yes | no)
    for msk, u in ((yes, t[3]), (no, t[4])):
        if msk.any(): out[msk] = beat_ok(u, sub(y, msk), [sub(e, msk) for e in env], int(msk.sum()), d, m, strict)
    if mid.any() and not strict:   # clR: both branches by stripsK; stripsK itself gives no at an undecided condition
        Y = sub(y, mid); E = [sub(e, mid) for e in env]; b = int(mid.sum())
        out[mid] = beat_ok(t[3], Y, E, b, d, m, True) & beat_ok(t[4], Y, E, b, d, m, True)
    return out


def clip_ex(lo, hi, d): return ('max', Fr(lo), ('min', Fr(hi), ('var', d)))


def exceed_ok(t, y, env, B, d, lo, hi, eps):
    """clB on `Pr.exceeds`: yes where e - clip > eps or clip - e > eps certainly (the program's conditions as in clB)"""
    if B == 0: return torch.zeros(0, dtype=torch.bool)
    if t[0] == 'ret':
        c = clip_ex(lo, hi, d); E = env + [Enc(y.A[:, 0], y.R[:, 0])]
        q1 = ex(('sub', Fr(eps), ('sub', t[1], c)), E, B, d); q2 = ex(('sub', ('sub', c, t[1]), Fr(eps)), E, B, d)
        return sides(q1)[1] | sides(q2)[0]
    q = ex(('sub', t[2], t[1]), env, B, d); yes, no = sides(q); out = torch.zeros(B, dtype=torch.bool); mid = ~(yes | no)
    for msk, u in ((yes, t[3]), (no, t[4])):
        if msk.any(): out[msk] = exceed_ok(u, sub(y, msk), [sub(e, msk) for e in env], int(msk.sum()), d, lo, hi, eps)
    if mid.any():
        Y = sub(y, mid); E = [sub(e, mid) for e in env]; b = int(mid.sum())
        out[mid] = exceed_ok(t[3], Y, E, b, d, lo, hi, eps) & exceed_ok(t[4], Y, E, b, d, lo, hi, eps)
    return out


def beats_clb(t, y, env, B, d, m):
    """clB on `Pr.beats` (used for single points): some other output certainly above the program's"""
    if B == 0: return torch.zeros(0, dtype=torch.bool)
    if t[0] == 'ret':
        k = t[1]
        if isinstance(k, list) or not float(k).is_integer() or not (0 <= int(k) < m): return torch.zeros(B, dtype=torch.bool)
        k = int(k); ok = torch.zeros(B, dtype=torch.bool)
        for j in range(m):
            if j != k: ok |= sides(Enc(y.A[:, k] - y.A[:, j], y.R[:, k] + y.R[:, j]))[1]
        return ok
    q = ex(('sub', t[2], t[1]), env, B, d); yes, no = sides(q); out = torch.zeros(B, dtype=torch.bool); mid = ~(yes | no)
    for msk, u in ((yes, t[3]), (no, t[4])):
        if msk.any(): out[msk] = beats_clb(u, sub(y, msk), [sub(e, msk) for e in env], int(msk.sum()), d, m)
    if mid.any():
        Y = sub(y, mid); E = [sub(e, mid) for e in env]; b = int(mid.sum())
        out[mid] = beats_clb(t[3], Y, E, b, d, m) & beats_clb(t[4], Y, E, b, d, m)
    return out


def within_ok(t, y, env, B, d, lo, hi, eps):
    """clB on `Pr.within`: |e - clip| <= eps certainly"""
    if B == 0: return torch.zeros(0, dtype=torch.bool)
    if t[0] == 'ret':
        c = clip_ex(lo, hi, d); E = env + [Enc(y.A[:, 0], y.R[:, 0])]
        q1 = ex(('sub', Fr(eps), ('sub', t[1], c)), E, B, d); q2 = ex(('sub', Fr(eps), ('sub', c, t[1])), E, B, d)
        return sides(q1)[0] & sides(q2)[0]
    q = ex(('sub', t[2], t[1]), env, B, d); yes, no = sides(q); out = torch.zeros(B, dtype=torch.bool); mid = ~(yes | no)
    for msk, u in ((yes, t[3]), (no, t[4])):
        if msk.any(): out[msk] = within_ok(u, sub(y, msk), [sub(e, msk) for e in env], int(msk.sum()), d, lo, hi, eps)
    if mid.any():
        Y = sub(y, mid); E = [sub(e, mid) for e in env]; b = int(mid.sum())
        out[mid] = within_ok(t[3], Y, E, b, d, lo, hi, eps) & within_ok(t[4], Y, E, b, d, lo, hi, eps)
    return out


def labels_ok(t, y, env, B, d, m):
    """clB on `Pr.labels`: every other output certainly below the program's (the program's conditions as in clB)"""
    if B == 0: return torch.zeros(0, dtype=torch.bool)
    if t[0] == 'ret':
        k = t[1]
        if isinstance(k, list) or not float(k).is_integer() or not (0 <= int(k) < m): return torch.zeros(B, dtype=torch.bool)
        k = int(k); ok = torch.ones(B, dtype=torch.bool)
        for j in range(m):
            if j != k: ok &= sides(Enc(y.A[:, k] - y.A[:, j], y.R[:, k] + y.R[:, j]))[0]
        return ok
    q = ex(('sub', t[2], t[1]), env, B, d); yes, no = sides(q); out = torch.zeros(B, dtype=torch.bool); mid = ~(yes | no)
    for msk, u in ((yes, t[3]), (no, t[4])):
        if msk.any(): out[msk] = labels_ok(u, sub(y, msk), [sub(e, msk) for e in env], int(msk.sum()), d, m)
    if mid.any():
        Y = sub(y, mid); E = [sub(e, mid) for e in env]; b = int(mid.sum())
        out[mid] = labels_ok(t[3], Y, E, b, d, m) & labels_ok(t[4], Y, E, b, d, m)
    return out


def boxes_eval(net, C, H, fn, chunk=20000):
    """apply fn(y, env, B) to the network enclosures of boxes (centres C, half-widths H)"""
    d = C.shape[1]; out = []
    for s in range(0, len(C), chunk):
        c, h = C[s:s + chunk], H[s:s + chunk]; x, y = net.forward(c, h); env = [Enc(x.A[:, i], x.R[:, i]) for i in range(d)]; out.append(fn(y, env, len(c)))
    return torch.cat(out) if out else torch.zeros(0, dtype=torch.bool)


# ---- exact real evaluation (guides only) --------------------------------------------------------------------------------
def net_out(n, X):
    Y = X
    for k, (w, v) in enumerate(zip(n['W'], n['b'])):
        Y = Y @ w.astype(np.float64).T + v.astype(np.float64)
        if k < len(n['W']) - 1: Y = np.maximum(Y, 0)
    return Y


def prog_out(t, X): return np.asarray(evtree(t, [X[:, j] for j in range(X.shape[1])], len(X)), float)


# ---- classes on a box -------------------------------------------------------------------------------------------------------
def box_beats(n, t, levels=LEVELS, max_leaves=1500000, max_sec=900, log=None, aim=None, LONG=0.7, seed=7):
    """returns dict(share (exact Fraction of the volume certified), level (highest level reached or None), nodes, leaves, ...)"""
    net = Net(n); d = len(n['domain']); m = n['sizes'][-1]; t0 = time.time(); levels = sorted(Fr(l) for l in levels)
    rng = np.random.default_rng(seed); G = rng.uniform(-1, 1, (200000, d)); pg = float((net_out(n, G).argmax(1) != np.rint(prog_out(t, G))).mean())
    if aim is None: aim = next((l for l in reversed(levels) if pg >= 1.03 * float(l)), levels[0])
    Us = torch.quasirandom.SobolEngine(d, scramble=True, seed=seed).draw(16 * d).to(D64) * 2 - 1
    Ub = torch.quasirandom.SobolEngine(d, scramble=True, seed=seed + 1).draw(2048).to(D64) * 2 - 1   # big boxes: a small disagreement must show
    Wt = [torch.tensor(w.astype(np.float64)) for w in n['W']]; bt = [torch.tensor(v.astype(np.float64)) for v in n['b']]

    def est(C, H, dep):
        """sampled share of real disagreement in each box: only a guide (2048 points down to depth 8, then 16 d)"""
        e = torch.zeros(len(C), dtype=D64); big = dep <= 8
        for msk, U, step in ((big, Ub, 200), (~big, Us, 20000)):
            ids = torch.nonzero(msk)[:, 0]; K = len(U)
            for s in range(0, len(ids), step):
                i = ids[s:s + step]; X = (C[i][:, None] + U * H[i][:, None]).reshape(-1, d); Y = X
                for k, (w, v) in enumerate(zip(Wt, bt)):
                    Y = Y @ w.T + v
                    if k < len(Wt) - 1: Y = Y.clamp(min=0)
                P = torch.tensor(np.rint(prog_out(t, X.numpy()))).long(); e[i] = (Y.argmax(1) != P).double().reshape(len(i), K).mean(1)
        return e

    def ok(C, H): return boxes_eval(net, C, H, lambda y, env, B: beat_ok(t, y, env, B, d, m))
    C = torch.zeros(1, d, dtype=D64); H = torch.ones(1, d, dtype=D64); dep = torch.zeros(1, dtype=torch.long); ref = torch.zeros(1, dtype=torch.long)
    f0 = ok(C, H); nodes = [None]; cert = Fr(0); closed = 0; reached = None; best_time = {}; why = ''
    if bool(f0[0]):
        nodes[0] = ('leaf', 0, 0.0); cert = Fr(1)
        return dict(ok=True, share=cert, level=max(levels), aim=aim, sampled=pg, nodes=nodes, leaves=1, depth=0, sec=round(time.time() - t0, 1), why='', level_sec={})
    E = est(C, H, dep)
    while True:
        for l in levels:
            if cert >= l and l not in best_time: best_time[l] = round(time.time() - t0, 1)
        if cert >= aim: break
        live = E > 0
        if not bool(live.any()): why = 'no box with sampled disagreement left'; break
        if closed + len(C) > max_leaves: why = 'too many boxes'; break
        if time.time() - t0 > max_sec: why = 'time'; break
        if int(dep.max()) >= 60: why = 'depth'; break
        pri = torch.where(live, E * 2.0 ** (-dep.to(D64)), torch.zeros_like(E)); o = torch.argsort(-pri); cs = torch.cumsum(pri[o], 0)
        kk = int((cs < 0.5 * float(cs[-1])).sum()) + 1; idx = o[:max(1, min(kk, 4000))]; idx = idx[pri[idx] > 0]
        c, h = C[idx], H[idx]; q = len(idx); best = None
        for a in range(d):
            h2 = h.clone(); h2[:, a] /= 2; cl = c.clone(); cl[:, a] -= h2[:, a]; cr = c.clone(); cr[:, a] += h2[:, a]
            fa = ok(torch.cat([cl, cr]), torch.cat([h2, h2])); ea = est(torch.cat([cl, cr]), torch.cat([h2, h2]), torch.cat([dep[idx] + 1, dep[idx] + 1]))
            s = -4.0 * (fa[:q].double() + fa[q:].double()) - (ea[:q] - ea[q:]).abs() - LONG * h[:, a] / h.max(1)[0]
            cand = [s, torch.full((q,), a), cl, cr, h2, fa[:q], fa[q:], ea[:q], ea[q:]]
            if best is None: best = cand
            else:
                u = s < best[0]
                for j, v in enumerate(cand): best[j][u] = v[u]
        base = len(nodes); r = ref[idx].tolist(); axs = best[1].tolist()
        for i in range(q): nodes[r[i]] = (axs[i], base + 2 * i, base + 2 * i + 1); nodes += [None, None]
        keep = torch.ones(len(C), dtype=torch.bool); keep[idx] = False; nr = torch.arange(q) * 2 + base
        Cn = torch.cat([best[2], best[3]]); Hn = torch.cat([best[4], best[4]]); Fn = torch.cat([best[5], best[6]]); En = torch.cat([best[7], best[8]]); Dn = torch.cat([dep[idx] + 1, dep[idx] + 1]); Rn = torch.cat([nr, nr + 1])
        # finished leaves: certified ones, and given-up ones without sampled disagreement
        for qq, dd in zip(Rn[Fn].tolist(), Dn[Fn].tolist()): nodes[qq] = ('leaf', 0, 0.0); cert += Fr(1, 2 ** dd)
        stay = ~Fn; closed += int(Fn.sum())
        C = torch.cat([C[keep], Cn[stay]]); H = torch.cat([H[keep], Hn[stay]]); E = torch.cat([E[keep], En[stay]]); dep = torch.cat([dep[keep], Dn[stay]]); ref = torch.cat([ref[keep], Rn[stay]])
        if log: log(f'leaves {closed + len(C)} open {len(C)} certified {float(cert):.5%} aim {float(aim):.2%} {time.time() - t0:.0f}s')
    for qq in ref.tolist(): nodes[qq] = ('leaf', 0, 1.0)
    # two given-up halves count as much as their given-up parent: merge them (fewer boxes for the kernel, same count)
    for i in range(len(nodes) - 1, -1, -1):
        x = nodes[i]
        if x[0] != 'leaf' and nodes[x[1]][0] == 'leaf' and nodes[x[2]][0] == 'leaf' and nodes[x[1]][2] > 0 and nodes[x[2]][2] > 0: nodes[i] = ('leaf', 0, 1.0)
    reached = max((l for l in levels if cert >= l), default=None); nl, dep_all = reach(nodes)
    return dict(ok=reached is not None, share=cert, level=reached, aim=aim, sampled=pg, nodes=nodes, leaves=nl, leaves_searched=sum(1 for x in nodes if x[0] == 'leaf'),
                depth=dep_all, sec=round(time.time() - t0, 1), why=why if reached is None else '', level_sec={str(k): v for k, v in best_time.items()})


def reach(nodes):
    """(leaves, depth) of the tree below the root"""
    st = [(0, 0)]; nl = 0; dm = 0
    while st:
        i, dd = st.pop(); x = nodes[i]
        if x[0] == 'leaf': nl += 1; dm = max(dm, dd)
        else: st += [(x[1], dd + 1), (x[2], dd + 1)]
    return nl, dm


# ---- one clipped output ------------------------------------------------------------------------------------------------------
def worst_points(n, t, N=200000, seed=1, top=12):
    """points where |program - clip(network)| is largest (sampling and a short climb, as in the stage-one search)"""
    d = len(n['domain']); lo, hi = n['clamp']; rng = np.random.default_rng(seed)
    X = rng.uniform(-1, 1, (N, d)); g = np.array(np.meshgrid(*[[-1, 0, 1]] * d)).reshape(d, -1).T.astype(float); X[:len(g)] = g

    def err(X): return np.abs(prog_out(t, X) - np.clip(net_out(n, X)[:, 0], lo, hi))
    e = err(X)
    for r in range(5):
        top_i = np.argsort(-e)[:200]; Z = np.clip(X[top_i].repeat(100, 0) + rng.normal(0, 0.05 * 0.35 ** r, (20000, d)), -1, 1); X = np.r_[X, Z]; e = np.r_[e, err(Z)]
    o = np.argsort(-e); keep = []
    for i in o[:20000]:
        if all(np.abs(X[i] - X[j]).max() > 0.02 for j in keep): keep.append(i)
        if len(keep) == top: break
    return [(X[i], float(e[i])) for i in keep]


def value_box(n, t, eps, seed=1):
    """one box (integer centre and half-width at scale 2^40) on which |program - clip(network)| > eps certainly, or None"""
    net = Net(n); d = len(n['domain']); lo, hi = n['clamp']; pts = worst_points(n, t, seed=seed); tried = []
    for x, e in pts:
        if e <= float(eps) * (1 + 1e-9): break
        ks = list(range(2, 41)); hw = [1 << (40 - k) for k in ks]
        cq = [[int(max(-(S0 - w), min(S0 - w, round(v * S0)))) for v in x] for w in hw]
        C = torch.tensor([[q / S0 for q in c] for c in cq], dtype=D64); Hh = torch.tensor([[w / S0] * d for w in hw], dtype=D64)
        okv = boxes_eval(net, C, Hh, lambda y, env, B: exceed_ok(t, y, env, B, d, Fr(lo).limit_denominator(10 ** 9), Fr(hi).limit_denominator(10 ** 9), Fr(eps)))
        tried.append(e)
        for i in range(len(ks)):
            if bool(okv[i]): return dict(ok=True, centre=cq[i], half=hw[i], err=e, point=[float(v) for v in x])
    return dict(ok=False, best_err=pts[0][1] if pts else 0.0, tried=tried)


# ---- finite domains --------------------------------------------------------------------------------------------------------
def fin_wrong(n, t, tol=1e-3):
    """indices (into netlib.inputs order) of the inputs where the network certainly differs from the program, with a margin"""
    from netlib import inputs
    T, X = inputs(n); y = net_out(n, X); m = n['sizes'][-1]; P = np.asarray(evtree(t, [T[:, j] for j in range(T.shape[1])], len(T)))
    marg = tol * (1 + np.abs(y).max())
    if n['kind'] == 'argmax':
        P = P.reshape(len(T)); val = (P >= 0) & (P < m) & (np.rint(P) == P); Pi = np.where(val, np.rint(P), 0).astype(int)
        yk = y[np.arange(len(T)), Pi]; yo = y.copy(); yo[np.arange(len(T)), Pi] = -np.inf; bad = val & (yo.max(1) - yk > marg)
    else:
        Pb = P.reshape(len(T), -1); val = (Pb.shape[1] == m) & np.all((Pb == 0) | (Pb == 1), 1)
        bad = val & np.any(((Pb == 1) & (y < -marg)) | ((Pb == 0) & (y > marg)), 1) if Pb.shape[1] == m else np.zeros(len(T), bool)
    sampled_bad = int((np.argmax(y, 1) != P.reshape(len(T))).sum()) if n['kind'] == 'argmax' else int(np.any(Pb != (y > 0), 1).sum()) if Pb.shape[1] == m else len(T)
    if n['kind'] == 'argmax': yo2 = y.copy(); yo2[np.arange(len(T)), Pi] = -np.inf; right = val & (yk - yo2.max(1) > marg)
    else: right = val & np.all(((Pb == 1) & (y > marg)) | ((Pb == 0) & (y < -marg)), 1) if Pb.shape[1] == m else np.zeros(len(T), bool)
    return dict(idx=[int(i) for i in np.flatnonzero(bad)], right=[int(i) for i in np.flatnonzero(right)[:5]], total=len(T), wrong_float=sampled_bad, invalid=int((~val).sum()))


# ---- given points ------------------------------------------------------------------------------------------------------------
def exact_rows(R):
    """rows as lists of Fractions (float64 entries are taken exactly)"""
    out = []
    for r in R:
        out.append([v if isinstance(v, Fr) else Fr(v) if not isinstance(v, (float, np.floating)) else Fr(float(v)) for v in r])
    return out


def row_box(row):
    """tiny box (centre, half-width 1 at scale 2^40) containing the exact point, or None if the point is outside [-1, 1]^d"""
    c = []
    for v in row:
        if abs(v) > 1: return None
        q = max(-(S0 - 1), min(S0 - 1, round(v * S0)))
        if abs(v * S0 - q) > 1: return None
        c.append(int(q))
    return c


def row_verdicts(n, t, rows, value_eps=None):
    """for each exact row: 'A' (agreement certainly proved by clB), 'B' (disagreement), or 'U'; with the tiny boxes"""
    net = Net(n); d = len(n['domain']); m = n['sizes'][-1]; val = n['kind'] == 'value'; boxes = [row_box(r) for r in rows]
    have = [i for i, b in enumerate(boxes) if b is not None]; res = ['U'] * len(rows)
    if not have: return res, boxes
    C = torch.tensor([[q / S0 for q in boxes[i]] for i in have], dtype=D64); Hh = torch.full((len(have), d), 1 / S0, dtype=D64)
    if val:
        lo, hi = (Fr(v).limit_denominator(10 ** 9) for v in n['clamp']); eps = Fr(value_eps)
        a = boxes_eval(net, C, Hh, lambda y, env, B: within_ok(t, y, env, B, d, lo, hi, eps)); b = boxes_eval(net, C, Hh, lambda y, env, B: exceed_ok(t, y, env, B, d, lo, hi, eps))
    else:
        a = boxes_eval(net, C, Hh, lambda y, env, B: labels_ok(t, y, env, B, d, m)); b = boxes_eval(net, C, Hh, lambda y, env, B: beats_clb(t, y, env, B, d, m))
    for j, i in enumerate(have): res[i] = 'A' if bool(a[j]) else 'B' if bool(b[j]) else 'U'
    return res, boxes
