#!/usr/bin/env python3
r"""Brute-force checks for separation from a set in sec:directed of paper/main.tex
(): thm:directed (v) with a set W, cor:directed-counts (i) with sets W
and T, cor:directed-multiway-cuts and thm:arc-sets (iv) with the reliability sentence after it.

It reuses the helpers of directed_subgraphs.py (same folder): the exhaustive partition function of
an instance with integer domains, comparisons and further constraints, exact interpolation over
the rationals, and random instances I of Ring CSP with Boolean variables, t random simple graphs
G_i and a random directed graph H (loops and a parallel arc allowed, variables shared by several
vertices).

Part A (thm:directed (v) with a set W).  The instance of the proof is built literally: that of
thm:components, top_H, alpha_v, beta_v, the variables top_W (domain {q}) and iota (domain {1}),
the pins pi_v = top_W for v in W and pi_v = iota for v in T, the clauses not x_v for v in W cap T,
and T replaced by T \ W.  Its partition functions at q = 2, ..., n_H + 2 are interpolated to q = 1
and in y_1, ..., y_t, and compared with P_Pi computed directly; W and T are random and may
overlap.

Part B (cor:directed-counts (i) with sets).  The instance of the proof (x_v, x'_v, complement
clauses, x_v or x_v for v in W cup T, costs as exponents of z) through part A's construction,
against a direct count of the sets Y by size and cost.

Part C (cor:directed-multiway-cuts).  (C1) The reduction: for random directed graphs on at most
five vertices with loops and p >= 2 terminals, and every set Y disjoint from T, the disjoint union
of the 2 ceil(log p) copies of H - Y has the property of thm:directed (v) for W' and T' exactly if
no terminal reaches another in H - Y.  (C2) The literal instance on H' (H with at most three
vertices, p = 2, and a few cases with p = 3), through part A's construction, against a direct count
of the directed multiway cuts by size and cost.

Part D (thm:arc-sets (iv)).  (D1) For random multigraphs with loops and parallel arcs, the
subdivided H' preserves the property: for every arc set A, no vertex of T is reachable from W in
(V, A) exactly if the same holds in D_phi.  (D2) The literal instance on H' with arc weights
rho_e at x_e = 1 and 1 - rho_e at x_e = 0 gives the probability that no vertex of T is reachable
from W, computed directly; this is the reliability sentence after thm:arc-sets.

Part E: mutations that must be detected (only one vertex of W pinned; read at q = 2), on targeted
cases: H with four or five vertices, a variable of its own for every vertex, W = {0, 1}, T = {2}
and the arc from 1 to 2, so that the unpinned vertex 1 of the first mutation reaches T.  Each
mutation must be detected in at least 90% of the cases; the first is detected in every case, since
it counts the set {1, 2}.

Run: python3 -I checks/directed_separation.py   (about a minute; prints PASS or FAIL at the end)
"""
import os
import random
import sys
from collections import defaultdict
from fractions import Fraction

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from directed_subgraphs import (ONE, Spec, grid, interp_at, interp_coeffs, padd,  # noqa: E402
                                partition_function, random_spec, reachable, same, components)


def separated(U, arcs, W, T):
    A = [(a, b) for (a, b) in arcs if a in U and b in U]
    R = set()
    for w in W:
        if w in U:
            R |= reachable(U, A, w)
    return not (R & set(T))


def direct(spec, W, T):
    nH, arcs, xh = spec.H
    res = defaultdict(dict)
    for bits in range(1 << spec.nx):
        phi = [bits >> i & 1 for i in range(spec.nx)]
        w = spec.weight(phi)
        if not w:
            continue
        U = {v for v in range(nH) if phi[xh[v]] == 1}
        if not separated(U, arcs, W, T):
            continue
        ks = tuple(components({v for v in range(n1) if phi[xg[v]] == 1}, edges)
                   for (n1, edges, xg) in spec.Gs)
        res[ks] = padd(res[ks], w)
    return {k: v for k, v in res.items() if v}


def instance(spec, qs, q, W, T, extra_clauses, mutate=None):
    """Partition function of the instance of thm:directed (v) with the set W (W cap T empty)."""
    dom, comps, further = [], [], []

    def var(d):
        dom.append(list(d))
        return len(dom) - 1

    X = [var([0, 1]) for _ in range(spec.nx)]
    Xbar = [var([0, 1]) for _ in range(spec.nx)]
    bot = var([0])
    for (scope, f) in spec.further:
        further.append(([X[x] for x in scope] + [bot], (lambda f: lambda vals: f(vals[:-1]))(f)))
    for i in range(spec.nx):
        further.append(([X[i], Xbar[i]], lambda vals: ONE if vals[0] != vals[1] else {}))
    for (l1, l2) in list(spec.clauses) + list(extra_clauses):
        neg1 = Xbar[l1[0]] if l1[1] else X[l1[0]]
        lit2 = X[l2[0]] if l2[1] else Xbar[l2[0]]
        comps.append((neg1, lit2, False))
    for (n1, edges, xg), q1 in zip(spec.Gs, qs):
        top1 = var([q1 + 1])
        sm, sp = [], []
        for _ in range(n1):
            sm.append(var(range(0, q1 + 1)))
            sp.append(var(range(1, q1 + 2)))
        for v in range(n1):
            def fv(vals):
                xv, b, t, a, c = vals
                if xv == b:
                    return ONE if (a == b and c == t) else {}
                return ONE if a == c else {}
            further.append(([X[xg[v]], bot, top1, sm[v], sp[v]], fv))
        for (u, v) in edges:
            comps.append((sm[u], sp[v], False))
            comps.append((sm[v], sp[u], False))
    nH, arcs, xh = spec.H
    topH = var([q + 1])
    topW, iota = var([q]), var([1])
    pinned_W = list(W) if mutate != "one-pin" else list(W)[:1]
    pins = {v: topW for v in pinned_W}
    for v in T:
        pins[v] = iota
    al, be = [], []
    for _ in range(nH):
        al.append(var(range(1, q + 2)))
        be.append(var(range(0, q + 1)))
    for (u, v) in arcs:
        comps.append((be[u], al[v], False))
    for v in range(nH):
        if v in pins:
            def fv(vals):
                xv, b, tH, a, bb, pi = vals
                if b < xv:
                    return ONE if a == bb == pi else {}
                return ONE if (a == tH and bb == b) else {}
            further.append(([X[xh[v]], bot, topH, al[v], be[v], pins[v]], fv))
        else:
            def fv(vals):
                xv, b, tH, a, bb = vals
                if b < xv:
                    return ONE if a == bb else {}
                return ONE if (a == tH and bb == b) else {}
            further.append(([X[xh[v]], bot, topH, al[v], be[v]], fv))
    return partition_function(dom, comps, further)


def via_proof(spec, W, T, mutate=None):
    nH, arcs, xh = spec.H
    extra = [((xh[v], False), (xh[v], False)) for v in W if v in T]   # not x_v or not x_v
    T2 = [v for v in T if v not in W]
    sizes = [g[0] for g in spec.Gs]
    x0 = 2 if mutate == "shift" else 1
    vals = {}
    for qs in grid(sizes):
        xs = list(range(2, nH + 3))
        ys = [instance(spec, qs, q, W, T2, extra, mutate) for q in xs]
        vals[qs] = interp_at(xs, ys, x0)
    table = {qs: {(): v} for qs, v in vals.items()}
    for i in reversed(range(len(sizes))):
        new = defaultdict(dict)
        for pre in sorted({qs[:i] for qs in table}):
            xs = list(range(1, sizes[i] + 2))
            keys = set()
            for x in xs:
                keys |= set(table[pre + (x,)])
            for key in keys:
                ys = [table[pre + (x,)].get(key, {}) for x in xs]
                for k, c in enumerate(interp_coeffs(xs, ys)):
                    if c:
                        new[pre][(k,) + key] = c
        table = new
    return {k: v for k, v in table.get((), {}).items() if v}


def check_a(rng, t, mutate=None):
    spec = random_spec(rng, t)
    nH = spec.H[0]
    W = [v for v in range(nH) if rng.random() < 0.5]
    T = [v for v in range(nH) if rng.random() < 0.4]
    return same(direct(spec, W, T), via_proof(spec, W, T, mutate))


def complement_clauses(n):
    cl = []
    for v in range(n):
        cl.append(((v, True), (n + v, True)))
        cl.append(((v, False), (n + v, False)))
    return cl


def check_b(rng):
    n = rng.randint(2, 4)
    arcs = [(u, v) for u in range(n) for v in range(n) if rng.random() < 0.4]
    vs = list(range(n))
    rng.shuffle(vs)
    a = rng.randint(1, n - 1)
    b = rng.randint(1, n - a)
    W, T = vs[:a], vs[a:a + b]
    kappa = [rng.randint(0, 2) for _ in range(n)]
    K = sum(kappa) + 1
    clauses = complement_clauses(n) + [((v, True), (v, True)) for v in W + T]
    further = [([n + v], (lambda v: lambda vals: {K + kappa[v]: Fraction(1)} if vals[0] else ONE)(v))
               for v in range(n)]
    spec = Spec(2 * n, clauses, further, [], (n, arcs, list(range(n))))
    got = via_proof(spec, W, T).get((), {})
    want = {}
    for bits in range(1 << n):
        Y = {v for v in range(n) if bits >> v & 1}
        if Y & set(W + T):
            continue
        if separated(set(range(n)) - Y, arcs, W, T):
            want = padd(want, {K * len(Y) + sum(kappa[v] for v in Y): Fraction(1)})
    return got == want


def copies(n, arcs, T):
    """H' of the proof of cor:directed-multiway-cuts: (nH', arcs', W', T', copy-of map)."""
    p = len(T)
    d = max(1, (p - 1).bit_length())                  # ceil(log2 p) for p >= 2
    arcs2, W2, T2, orig = [], [], [], []
    for b in range(d):
        for c in (0, 1):
            off = len(orig)
            orig += list(range(n))
            arcs2 += [(off + u, off + v) for (u, v) in arcs]
            for i, t in enumerate(T):
                (W2 if (i >> b & 1) == c else T2).append(off + t)
    return len(orig), arcs2, W2, T2, orig


def multiway(U, arcs, T):
    A = [(a, b) for (a, b) in arcs if a in U and b in U]
    return all(not (reachable(U, A, s) & (set(T) - {s})) for s in T)


def check_c1(rng):
    n = rng.randint(2, 5)
    arcs = [(u, v) for u in range(n) for v in range(n) if rng.random() < 0.35]
    p = rng.randint(2, n)
    T = rng.sample(range(n), p)
    n2, arcs2, W2, T2, orig = copies(n, arcs, T)
    for bits in range(1 << n):
        Y = {v for v in range(n) if bits >> v & 1}
        if Y & set(T):
            continue
        U = set(range(n)) - Y
        U2 = {i for i in range(n2) if orig[i] in U}
        if separated(U2, arcs2, W2, T2) != multiway(U, arcs, T):
            return False
    return True


def check_c2(rng, p=2):
    n = rng.randint(p, 3)
    arcs = [(u, v) for u in range(n) for v in range(n) if rng.random() < 0.45]
    T = rng.sample(range(n), p)
    kappa = [rng.randint(0, 2) for _ in range(n)]
    K = sum(kappa) + 1
    n2, arcs2, W2, T2, orig = copies(n, arcs, T)
    clauses = complement_clauses(n) + [((t, True), (t, True)) for t in T]
    further = [([n + v], (lambda v: lambda vals: {K + kappa[v]: Fraction(1)} if vals[0] else ONE)(v))
               for v in range(n)]
    spec = Spec(2 * n, clauses, further, [], (n2, arcs2, orig))
    got = via_proof(spec, W2, T2).get((), {})
    want = {}
    for bits in range(1 << n):
        Y = {v for v in range(n) if bits >> v & 1}
        if Y & set(T):
            continue
        if multiway(set(range(n)) - Y, arcs, T):
            want = padd(want, {K * len(Y) + sum(kappa[v] for v in Y): Fraction(1)})
    return got == want


def subdivide(n, E):
    arcs = []
    for i, (u, v) in enumerate(E):
        arcs += [(u, n + i), (n + i, v)]
    return arcs


def check_d1(rng):
    n = rng.randint(1, 4)
    m = rng.randint(0, 6)
    E = [(rng.randrange(n), rng.randrange(n)) for _ in range(m)]
    W = [v for v in range(n) if rng.random() < 0.5]
    T = [v for v in range(n) if rng.random() < 0.5]
    arcs2 = subdivide(n, E)
    for bits in range(1 << m):
        A = [E[i] for i in range(m) if bits >> i & 1]
        U2 = set(range(n)) | {n + i for i in range(m) if bits >> i & 1}
        if separated(set(range(n)), A, W, T) != separated(U2, arcs2, W, T):
            return False
    return True


def check_d2(rng):
    n = rng.randint(1, 2)
    m = rng.randint(0, 2)
    E = [(rng.randrange(n), rng.randrange(n)) for _ in range(m)]
    W = [v for v in range(n) if rng.random() < 0.6]
    T = [v for v in range(n) if rng.random() < 0.6]
    rho = [Fraction(rng.randint(1, 4), 5) for _ in range(m)]
    nx = n + m                                          # x_v for v in V(H), x_e for the arcs
    clauses = [((v, True), (v, True)) for v in range(n)]
    further = [([n + i], (lambda r: lambda vals: {0: r} if vals[0] else {0: 1 - r})(rho[i]))
               for i in range(m)]
    spec = Spec(nx, clauses, further, [], (n + m, subdivide(n, E), list(range(n + m))))
    got = via_proof(spec, W, T).get((), {})
    want = Fraction(0)
    for bits in range(1 << m):
        A = [E[i] for i in range(m) if bits >> i & 1]
        pr = Fraction(1)
        for i in range(m):
            pr *= rho[i] if bits >> i & 1 else 1 - rho[i]
        if separated(set(range(n)), A, W, T):
            want += pr
    return got == ({0: want} if want else {})


def check_e(rng, mutate):
    nH = rng.randint(4, 5)
    arcs = sorted({(u, v) for u in range(nH) for v in range(nH) if rng.random() < 0.3} | {(1, 2)})
    spec = Spec(nH, [], [], [], (nH, arcs, list(range(nH))))
    W, T = [0, 1], [2]
    return same(direct(spec, W, T), via_proof(spec, W, T, mutate))


def main():
    rng = random.Random(int(sys.argv[1]) if len(sys.argv) > 1 else 20261228)
    failures = []

    def report(name, results, expect=True):
        results = [r for r in results if r is not None]
        bad = sum(1 for x in results if x != expect)
        print(f"{name}: {len(results)} cases, {bad} {'failures' if expect else 'undetected'}",
              flush=True)
        if (bad > 0) if expect else (bad > 0.1 * len(results)):
            failures.append(name)

    for t, trials in ((0, 600), (1, 400), (2, 100)):
        report(f"A thm:directed (v) with a set W, t={t}", [check_a(rng, t) for _ in range(trials)])
    report("B cor:directed-counts (i) with sets W, T", [check_b(rng) for _ in range(300)])
    report("C1 cor:directed-multiway-cuts, reduction", [check_c1(rng) for _ in range(2000)])
    report("C2 cor:directed-multiway-cuts, literal instance, p=2", [check_c2(rng) for _ in range(100)])
    report("C2 cor:directed-multiway-cuts, literal instance, p=3",
           [check_c2(rng, 3) for _ in range(4)])
    report("D1 thm:arc-sets (iv), subdivision", [check_d1(rng) for _ in range(2000)])
    report("D2 thm:arc-sets (iv), reliability with arc probabilities",
           [check_d2(rng) for _ in range(40)])
    report("E mutation: one vertex of W pinned", [check_e(rng, "one-pin") for _ in range(100)],
           expect=False)
    report("E mutation: read at q=2", [check_e(rng, "shift") for _ in range(100)],
           expect=False)
    report("E control: no mutation", [check_e(rng, None) for _ in range(50)])
    print("PASS" if not failures else "FAIL: " + "; ".join(failures))
    return 0 if not failures else 1


if __name__ == "__main__":
    sys.exit(main())
