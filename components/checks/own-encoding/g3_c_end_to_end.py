"""Check G3c: the general route end to end on a tiny instance (enc:reduction).

Normal form (built directly): tasks bot (domain {0}) and w, u, x, y, z
(domain {0,1}); tie ranks iota(w,u,x,y,z,bot) = (0,..,5), D_iota = 3, one
value digit, D = 4; weak comparisons w<=u, w<=x, u<=x, x<=y, y<=z, read as
arcs on keys; U = {u}; one constraint c on {u, x} with random 0/1 values on
the three order types; test pairs (bot, u) and (u, x).
Parameters: Delta_s = 1, h = 1, t_0 = 1, c = 0, k_* = 2.

Pipeline, following the proof of enc:reduction:
 * exterior branches: the strip rounds of enc:def-strip with every allowed
   choice (here one forward round, on w), then every set V_h^b (|V_h^b| <=
   n/P_h = n) with allowed keys; final arc set G_0 = {u->x, x->y, y->z},
   M_0 = 3, so rows have ceil(M_0/k_*) = 2 positions;
 * order records of level 0 (tab:enc-record) with (D1)-(D3), (D6); at level
   0 a certificate exists exactly when the claimed pair is a position (D5),
   which we use as the domain of owners, lists and witnesses; error bits by
   enc:def-error ((Z1)-(Z4)); retained arcs;
 * per record r and class F: W_F(r) = sum over the assignments with keys in
   I^b satisfying the retained arcs of r, with F(f(a), T*) = F computed on
   the copy graph Gamma(b, r) (anchors, permanent and hosted ports, copy,
   item and dummy edges, pins), of varpi(a) A(a_u). By enc:count this is the
   tree part of the final terms of r, summed over fields, trees and tree
   codes with every grade kept (exact; the tree part's local system is the
   subject of F3c and G3a);
 * transcripts and prefix codes are summed exactly: a requested position
   contributes z_p (enc:transcript with every grade kept, checked by G2c);
 * LOCAL side (G3): for every record, the number of completions of the
   prepared arrays (all values enumerated, as in G3b; must be 1); the terms
   (M, (Y_s)) are counted through the cells: row cells choose Y_s, request
   links make the union of the Y_s, position cells hold a transcript
   exactly at M cup union Y_s (check (T)), each with factor z_p; additive
   quantities give (K2), the mark count and the case; outer data are kept
   as in the paragraph on the local system;
 * DIRECT side: the valid final (and trial) terms of enc:def-terms counted
   from the definition (requested positions inside the support of z);
 * (1) final unsigned counts agree case by case; (2) trial counts agree
   case by case and the rounded trial sum equals C(S) for every set of rows
   evaluated; (3) with the rows chosen by enc:rows from the local trial
   counts, sum_b sum_F 2^F (round(sum sigma 2^eps N) mod 2^{H'_b+1}) equals
   Z_A(I_1), for random A with values below 2^{mu'}.
Mutations: (M1) the class modulus 2^{H_b+1} in place of 2^{H'_b+1}; (M2)
position cells hold a transcript only when marked (requests ignored). Each
must break (3).
Run: python3 -I g3_c_end_to_end.py
"""
import itertools
import math
import os
import random
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from g3_b_arrays import segment_count  # noqa: E402

TASKS = ["w", "u", "x", "y", "z", "bot"]
IOTA = {"w": 0, "u": 1, "x": 2, "y": 3, "z": 4, "bot": 5}
DOM = {"w": (0, 1), "u": (0, 1), "x": (0, 1), "y": (0, 1), "z": (0, 1), "bot": (0, 0)}
DI, DVAL = 3, 1
D = DI + DVAL
ARCS = [("w", "u"), ("w", "x"), ("u", "x"), ("x", "y"), ("y", "z")]
TESTS = [("bot", "u"), ("u", "x")]  # (bot,u) for U = {u}; (u,x) for c
DELTA, H, T0, KSTAR = 1, 1, 1, 2
IDX = {v: i for i, v in enumerate(TASKS)}


def key(v, val):
    return val * (1 << DI) + IOTA[v]


def bits(k):
    return [(k >> (D - i)) & 1 for i in range(1, D + 1)]


def first_diff(k1, k2):
    b1, b2 = bits(k1), bits(k2)
    for i in range(D):
        if b1[i] != b2[i]:
            return i + 1, b1[i]
    return None


def assignments():
    vs = [v for v in TASKS]
    for vals in itertools.product(*[range(DOM[v][0], DOM[v][1] + 1) for v in vs]):
        yield dict(zip(vs, vals))


def otype(a, b):
    return 0 if a < b else (1 if a == b else 2)


def Z_direct(fc, A):
    tot = 0
    for a in assignments():
        if all(key(s, a[s]) < key(t, a[t]) for s, t in ARCS):
            tot += fc[otype(a["u"], a["x"])] * A[a["u"]]
    return tot


# ------------------------------------------------------------------ strip

def allowed(v, I):
    lo, hi = I[v]
    return [key(v, val) for val in range(DOM[v][0], DOM[v][1] + 1) if lo <= key(v, val) <= hi]


def strip_branches():
    """All strip branches: (choices, final intervals, final arc set)."""
    out = []
    I0 = {v: (key(v, DOM[v][0]), key(v, DOM[v][1])) for v in TASKS}

    def rec(phase, I, E, choices):
        if phase == "fwd":
            deg = {v: sum(1 for s, t in E if s == v) for v in TASKS}
        else:
            deg = {v: sum(1 for s, t in E if t == v) for v in TASKS}
        X = [v for v in TASKS if deg[v] > DELTA]
        if not X:
            if phase == "fwd":
                rec("bwd", I, E, choices)
            else:
                out.append((tuple(choices), dict(I), list(E)))
            return
        for vs in X:
            for ks in allowed(vs, I):
                I2 = dict(I)
                I2[vs] = (ks, ks)
                if phase == "fwd":
                    nb = [t for s, t in E if s == vs]
                    for u2 in X:
                        if u2 != vs:
                            I2[u2] = (I2[u2][0], min(I2[u2][1], ks - 1))
                    for t in nb:
                        I2[t] = (max(I2[t][0], ks + 1), I2[t][1])
                    E2 = [(s, t) for s, t in E if not (s in X and t in nb)]
                else:
                    nb = [s for s, t in E if t == vs]
                    for u2 in X:
                        if u2 != vs:
                            I2[u2] = (max(I2[u2][0], ks + 1), I2[u2][1])
                    for t in nb:
                        I2[t] = (I2[t][0], min(I2[t][1], ks - 1))
                    E2 = [(s, t) for s, t in E if not (s in nb and t in X)]
                if all(allowed(v, I2) for v in TASKS):
                    rec(phase, I2, E2, choices + [(vs, ks)])

    rec("fwd", I0, list(ARCS), [])
    return out


def exterior_branches():
    n = len(TASKS)
    P_h = T0  # P_1 = t_0
    for choices, I, E in strip_branches():
        for k in range(0, n // P_h + 1):
            for Vh in itertools.combinations(TASKS, k):
                for keys in itertools.product(*[allowed(v, I) for v in Vh]):
                    I2 = dict(I)
                    for v, kk in zip(Vh, keys):
                        I2[v] = (kk, kk)
                    yield (choices, Vh, keys), I2, E, dict(zip(Vh, keys))


# ------------------------------------------------------------- records

def undirected_dist(E):
    adj = {v: set() for v in TASKS}
    for s, t in E:
        adj[s].add(t)
        adj[t].add(s)
    INF = 10 ** 9
    d = {s: {t: INF for t in TASKS} for s in TASKS}
    for s in TASKS:
        d[s][s] = 0
        fr = [s]
        while fr:
            nf = []
            for x in fr:
                for y in adj[x]:
                    if d[s][y] == INF:
                        d[s][y] = d[s][x] + 1
                        nf.append(y)
            fr = nf
    return d


def records(E, Vh):
    """Order records of level 0 passing (D1)-(D3), (D5) at level 0, (D6)."""
    d = undirected_dist(E)
    Es = set(E)
    ball = lambda v, r: [x for x in TASKS if d[v][x] <= r]  # noqa: E731
    per = {}
    for t in TASKS:
        opts = []
        owns = [None] + [s for s in ball(t, 1) if (s, t) in Es]
        lists = [()] + [(v,) for v in ball(t, 1) if (t, v) in Es]  # at most t_0 = 1 entry
        tw = [(None, None)] + [(th, wi) for th in ball(t, 2) for wi in ball(t, 1) if (t, wi) in Es]
        for sel in (0, 1):
            for o in owns:
                for li in lists:
                    for th, wi in tw:
                        if sel == 1 and (li or th is not None):  # (D2), (D3)
                            continue
                        if wi is not None and wi in li:  # (D3) witness not listed
                            continue
                        opts.append((sel, o, li, th, wi))
        per[t] = opts
    out = []
    for combo in itertools.product(*[per[t] for t in TASKS]):
        r = dict(zip(TASKS, combo))
        own = {t: r[t][1] for t in TASKS}
        sel = {t: r[t][0] for t in TASKS}
        ok = True
        cnt = {}
        for v, o in own.items():
            if o is not None:
                if sel[o] != 1:
                    ok = False  # (D1) owner selected
                cnt[o] = cnt.get(o, 0) + 1
        for t in TASKS:
            if sel[t] == 1 and cnt.get(t, 0) <= T0:
                ok = False  # (D1) quota
            th, wi = r[t][3], r[t][4]
            if wi is not None and own[wi] != th:
                ok = False  # (D3)
        if not ok:
            continue
        if tuple(sorted(t for t in TASKS if sel[t] == 1)) != tuple(sorted(Vh)):
            continue  # (D6)
        out.append(r)
    return out


def error_word(r, E, kb):
    sel = {t: r[t][0] for t in TASKS}
    own = {t: r[t][1] for t in TASKS}
    lst = {t: r[t][2] for t in TASKS}
    thr = {t: r[t][3] for t in TASKS}
    wit = {t: r[t][4] for t in TASKS}
    z = []
    for (u0, v0) in E:
        u, v, i, bit = u0, v0, 0, 0
        while True:
            if i == H:  # (Z4)
                if not (kb[u] < kb[v]):
                    bit = 1
                break
            if sel[u] == 1 and own[v] is None:  # (Z1)
                bit = 1
                break
            if sel[u] == 0 and v not in lst[u]:  # (Z2)
                if thr[u] is None or own[v] is None:
                    bit = 1
                    break
                if own[v] == thr[u] and not (IDX[wit[u]] <= IDX[v]):
                    bit = 1
                    break
            # (Z3) holds at level 0: every claim on (u,v) has origin (u,v) = position
            if sel[u] == 1:
                if own[v] is not None and own[v] != u:
                    u, v, i = u, own[v], i + 1
                    continue
                break
            if v in lst[u]:
                break
            if thr[u] is not None and own[v] is not None and thr[u] != own[v]:
                u, v, i = thr[u], own[v], i + 1
                continue
            break
        z.append(bit)
    return tuple(z)


def retained(r):
    arcs = []
    for t in TASKS:
        sel, o, li, th, wi = r[t]
        if o is not None:
            arcs.append((("own", t, 0), o, t))
        for k, v in enumerate(li):
            arcs.append((("list", t, k), t, v))
            if r[v][1] is not None:
                arcs.append((("guard", t, k), r[v][1], t))
        if th is not None:
            arcs.append((("thr", t, 0), t, th))
    return sorted(arcs)


def array_completions(r, E):
    """Completions of the prepared arrays (h = 1, c = 0: second segments at all tasks)."""
    d = undirected_dist(E)
    n = len(TASKS)
    dm = [[d[TASKS[i]][TASKS[j]] for j in range(n)] for i in range(n)]
    V = [set(range(n)), {IDX[t] for t in TASKS if r[t][0] == 1}]
    own = [{IDX[t]: IDX[r[t][1]] for t in TASKS if r[t][1] is not None}]
    sel = [{IDX[t]: r[t][0] for t in TASKS}]
    thr = [{IDX[t]: IDX[r[t][3]] for t in TASKS if r[t][3] is not None}]
    rec = (V, own, sel, thr)
    tot = 1
    for v in range(n):
        for side in ("hd", "tl"):
            c, _ = segment_count(side, v, 0, H, rec, dm)
            tot *= c
    return tot


# -------------------------------------------------- copy graph and F

def F_value(r, a, Ib):
    """F(f(a), T*) on Gamma(b, r) and pin-consistency."""
    verts, mass = [], []
    anchor, ports = {}, {v: [] for v in TASKS}
    items = [(("test", i), s, t) for i, (s, t) in enumerate(TESTS)] + retained(r)
    for v in TASKS:
        anchor[v] = len(verts)
        verts.append(("anchor", v))
    port_of = {}
    for it in items:
        for z in (it[1], it[2]):
            port_of[(it[0], z)] = len(verts)
            verts.append(("port", it[0], z))
    edges = []  # (a, b, weight)
    for v in TASKS:
        perm_p = [port_of[(it[0], v)] for it in items if it[0][0] == "test" and v in (it[1], it[2])]
        host_p = [port_of[(it[0], v)] for it in items if it[0][0] != "test" and v in (it[1], it[2])]
        path = perm_p + [anchor[v]] + host_p
        for p, q in zip(path, path[1:]):
            edges.append((p, q, D + 1))
    pins = {i: [] for i in range(len(verts))}
    for it in items:
        s, t = it[1], it[2]
        ks, kt = key(s, a[s]), key(t, a[t])
        j, b = first_diff(ks, kt)
        edges.append((port_of[(it[0], s)], port_of[(it[0], t)], j))
        pins[port_of[(it[0], s)]].append((j, b))
        pins[port_of[(it[0], t)]].append((j, 1 - b))
    for v, w in zip(TASKS, TASKS[1:]):
        edges.append((anchor[v], anchor[w], 0))
    for v in TASKS:
        kv = key(v, a[v])
        lo, hi = Ib[v]
        for bound, bitval in ((lo, 1), (hi, 0)):
            fd = first_diff(bound, kv)
            bb = bits(bound)
            if fd is None:
                pins[anchor[v]] += [(i + 1, bb[i]) for i in range(D)]
            else:
                j = fd[0]
                pins[anchor[v]] += [(i + 1, bb[i]) for i in range(j - 1)] + [(j, bitval)]
        kb = bits(kv)
        pins[anchor[v]] += [(i, kb[i - 1]) for i in range(DVAL + 1, D + 1)]
    nV = len(verts)
    F, consistent = 0, True
    for j in range(1, D + 1):
        parent = list(range(nV))

        def find(x):
            while parent[x] != x:
                parent[x] = parent[parent[x]]
                x = parent[x]
            return x

        for p, q, wgt in edges:
            if wgt > j:
                parent[find(p)] = find(q)
        comp_bits = {}
        for x in range(nV):
            for (jj, bb) in pins[x]:
                if jj == j:
                    comp_bits.setdefault(find(x), set()).add(bb)
        roots = {find(x) for x in range(nV)}
        for rt in roots:
            bs = comp_bits.get(rt, set())
            if len(bs) == 0:
                F += 1
            elif len(bs) == 2:
                consistent = False
    return F, consistent


def W_by_F(r, Ib, fc, A):
    arcs = retained(r)
    out = {}
    for a in assignments():
        if not all(Ib[v][0] <= key(v, a[v]) <= Ib[v][1] for v in TASKS):
            continue
        if not all(key(s, a[s]) < key(t, a[t]) for _, s, t in arcs):
            continue
        F, cons = F_value(r, a, Ib)
        assert cons, "an assignment gives pin-inconsistent fields"
        out[F] = out.get(F, 0) + fc[otype(a["u"], a["x"])] * A[a["u"]]
    return out


# ------------------------------------------------ term counts by case

def local_counts(z, rows, Ymax, marks_exact=None, mut2=False):
    """LOCAL side: counts of (M, (Y_s)) by case (sigma, eps), through cells.

    Row cells choose Y_s subset of s; request links give Q = union Y_s;
    position cells hold a transcript exactly at Req = M cup Q (check (T)),
    each contributing z_p (exact transcript sum); (K2): sum |Y_s| <= Ymax.
    marks_exact = None: |M| < k_* and sign (-1)^{|M|} (final terms);
    marks_exact = k: |M| = k and sign +1 (trial terms)."""
    M0 = len(z)
    dp = {(0, 0, 0): 1}  # (Q bitmask, sum |Y|, sum (|Y|-1)_+) -> count
    for s in rows:
        s = sorted(s)
        nd = {}
        for (Q, sy, se), c in dp.items():
            for k in range(len(s) + 1):
                for Y in itertools.combinations(s, k):
                    q2 = Q
                    for p in Y:
                        q2 |= 1 << p
                    st = (q2, sy + k, se + max(k - 1, 0))
                    nd[st] = nd.get(st, 0) + c
        dp = nd
    out = {}
    msets = []
    for k in range(M0 + 1):
        if (marks_exact is None and k < KSTAR) or (marks_exact == k):
            msets += list(itertools.combinations(range(M0), k))
    for (Q, sy, se), c in dp.items():
        if sy > Ymax:
            continue  # not kept: (K2)
        for M in msets:
            req = Q
            for p in M:
                req |= 1 << p
            present = req if not mut2 else sum(1 << p for p in M)
            fac = 1
            for p in range(M0):
                if (present >> p) & 1:
                    fac *= z[p]
            if fac == 0:
                continue
            sgn = (-1) ** ((len(M) if marks_exact is None else 0) + sy)
            out[(sgn, se)] = out.get((sgn, se), 0) + c * fac
    return out


def direct_counts(z, rows, Ymax, marks_exact=None):
    """DIRECT side (enc:def-terms): requested positions inside supp z."""
    supp = [p for p in range(len(z)) if z[p] == 1]
    dp = {(0, 0): 1}
    for s in rows:
        ss = [p for p in s if p in supp]
        nd = {}
        for (sy, se), c in dp.items():
            for k in range(len(ss) + 1):
                m = math.comb(len(ss), k)
                st = (sy + k, se + max(k - 1, 0))
                nd[st] = nd.get(st, 0) + c * m
        dp = nd
    out = {}
    for (sy, se), c in dp.items():
        if sy > Ymax:
            continue
        for k in range(len(supp) + 1):
            if (marks_exact is None and k < KSTAR) or marks_exact == k:
                sgn = (-1) ** ((k if marks_exact is None else 0) + sy)
                out[(sgn, se)] = out.get((sgn, se), 0) + c * math.comb(len(supp), k)
    return out


def rounded(counts_weighted, mod):
    v = sum(sg * (2 ** e) * N for (sg, e), N in counts_weighted.items())
    return v % mod  # exact integer here (codes summed per grade), rounding trivial


# ---------------------------------------------------------------- run

def run(seed, mut=None, nA=3):
    rng = random.Random(seed)
    fc = [rng.randint(0, 1) for _ in range(3)]
    fc[rng.randrange(3)] = 1
    mu = 12
    Hrec = 5  # bounds the trial counts and the assignment counts of this instance
    stats = {"branches": 0, "nonempty": 0, "rows": 0, "trial_sets": 0, "fail": 0}
    As = [[rng.randrange(2 ** mu), rng.randrange(2 ** mu)] for _ in range(nA)]
    totals = [0] * nA
    for bid, Ib, E, kb in exterior_branches():
        stats["branches"] += 1
        R = records(E, bid[1])
        if not R:
            continue
        stats["nonempty"] += 1
        M0 = len(E)
        Z = [error_word(r, E, kb) for r in R]
        for r in R:
            if array_completions(r, E) != 1:
                stats["fail"] += 1
        Hb = Hrec + KSTAR * math.ceil(math.log2(M0 + 1))
        nu = 3 * (Hb + 2) if M0 >= KSTAR else 0
        L = math.ceil(M0 / KSTAR)
        # ---- rows from the local trial counts (enc:rows, enc:trial-sum)
        S = []
        loads = [0] * M0
        cands = list(itertools.product([(p, b) for p in range(M0) for b in (0, 1)], repeat=L))

        def C_direct(rows):
            return sum(math.comb(sum(zz), KSTAR) for zz in Z
                       if all(sum(zz[p] for p in s) % 2 == 0 for s in rows))

        for step in range(nu):
            best = None
            for lst in cands:
                cnt = {}
                for p, b in lst:
                    cnt[p] = cnt.get(p, 0) + b
                row = frozenset(p for p, c in cnt.items() if c % 2 == 1)
                rows2 = S + [row]
                Ytr = Hb + len(rows2)
                loc = {}
                for zz in Z:
                    for cs, N in local_counts(zz, rows2, Ytr, marks_exact=KSTAR).items():
                        loc[cs] = loc.get(cs, 0) + N
                    dct = direct_counts(zz, rows2, Ytr, marks_exact=KSTAR)
                    if dct != {k: v for k, v in local_counts(zz, rows2, Ytr, marks_exact=KSTAR).items() if v}:
                        stats["fail"] += 1
                Cval = rounded(loc, 2 ** (Hb + 1))
                stats["trial_sets"] += 1
                if Cval != C_direct(rows2):
                    stats["fail"] += 1
                ld = list(loads)
                for p in row:
                    ld[p] += 1
                phi = (4 / 3) ** len(rows2) * Cval / 2 ** Hb + sum(2 ** x for x in ld) / (
                    M0 * (1 + 2 / KSTAR) ** len(rows2))
                if best is None or phi < best[0]:
                    best = (phi, row, ld)
            S.append(best[1])
            loads = best[2]
        stats["rows"] += len(S)
        # (a) of enc:rows: every surviving record has |z| < k_*
        for zz in Z:
            if all(sum(zz[p] for p in s) % 2 == 0 for s in S):
                assert sum(zz) < KSTAR, "rows leave a word of weight >= k_*"
        # ---- final terms by class and case
        for ai, A in enumerate(As):
            muA = mu
            Hp = Hb + muA
            Ymax = Hp + nu
            perF = {}
            for r, zz in zip(R, Z):
                W = W_by_F(r, Ib, fc, A)
                loc = local_counts(zz, S, Ymax, mut2=(mut == "M2"))
                dct = direct_counts(zz, S, Ymax)
                if mut != "M2" and {k: v for k, v in loc.items() if v} != dct:
                    stats["fail"] += 1
                for F, w in W.items():
                    acc = perF.setdefault(F, {})
                    for cs, N in loc.items():
                        acc[cs] = acc.get(cs, 0) + w * N
            mod = 2 ** ((Hb if mut == "M1" else Hp) + 1)
            for F, acc in perF.items():
                totals[ai] += 2 ** F * rounded(acc, mod)
    ok3 = all(totals[i] == Z_direct(fc, As[i]) for i in range(nA))
    return stats, ok3


if __name__ == "__main__":
    allok = True
    for seed in (1, 2, 3):
        st, ok3 = run(seed)
        print("G3c seed", seed, st, "identity (3):", ok3)
        allok &= ok3 and st["fail"] == 0 and st["rows"] > 0
    assert allok, "G3c FAILED"
    for mut in ("M1", "M2"):
        detected = False
        for seed in (1, 2, 3):
            st, ok3 = run(seed, mut=mut)
            if not ok3:
                detected = True
                break
        print("  mutation %s detected:" % mut, detected)
        assert detected, "mutation %s not detected" % mut
    print("G3c: all checks passed; mutations M1 and M2 detected")
