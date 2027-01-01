#!/usr/bin/env python3
r"""Brute-force check for cor:all-multicuts (paper/main.tex): the edge sets F of a graph G with loops and parallel edges, edge costs in {0, 1, 2}, p pairs D
and p' terminals T = (t_1, ..., t_p'), counted by |F|, kappa(F) and the number c of components of
(V, E \ F), among those that separate every pair of D and the terminals pairwise.

Part A (the literal instance of the proof).  Variables: a label a_v in {0, ..., q-1} and a colour
sigma_v in {1, ..., y} per vertex, a Boolean x_e per edge and bottom in {0}.  Per edge e = uv the
constraint with value 1 if bottom < x_e, a_u = a_v and sigma_u = sigma_v; 0 if bottom < x_e and
(a_u != a_v or sigma_u != sigma_v); and w z^kappa_e if x_e = 0.  Pair constraints 1[a_u != a_u'],
comparisons a_{t_i} < a_{t_{i+1}}.  The partition function is computed by enumerating all
assignments, for q in {1, ..., n+1}, y in {1, ..., n+1}, w in {1, ..., m+1}, as a polynomial in z;
then the coefficients of z^h are interpolated in w, y and q, and p'! times the coefficient of
q^c y^c w^s z^h is compared with the direct count.  Small cases (n <= 3, m <= 4).

Part B (the same identity at the level of components, larger cases, n <= 5, m <= 7): for every kept
set A = E \ F the label count N_A(q) over the components of (V, A) is computed directly for
q in {1, ..., n+1}, and the q^{c(A)} coefficient of the sum over A with given |F|, kappa(F), c(A),
times p'!, is compared with the direct count.  Also checks that each N_A has degree at most c(A).

Part C (consequences): with T empty the least h with a nonzero sum over s and c is the least cost of
a multicut and the sum is the number of multicuts of that cost (cor:multicuts, now with zero costs and
loops); with D empty and p' >= 2 the sum over c is the count of cor:edge-multiway-cuts.

--mutate: the factor p'! dropped; the comparisons replaced by pair constraints between consecutive
terminals only; the colours dropped (y = 1, coefficient of q^c only).  Each must be detected.

Run: python3 -I checks/all_multicuts.py [--mutate]   (a few seconds; prints ALL PASS or ALL MUTATIONS DETECTED)
"""
import itertools
import math
import random
import sys
from fractions import Fraction

MUTATE = "--mutate" in sys.argv
MUT = set()


def comps(n, edges):
    p = list(range(n))

    def f(x):
        while p[x] != x:
            p[x] = p[p[x]]
            x = p[x]
        return x

    for u, v in edges:
        p[f(u)] = f(v)
    return [f(x) for x in range(n)]


def poly_mul_x_minus(poly, r):
    out = [Fraction(0)] * (len(poly) + 1)
    for i, c in enumerate(poly):
        out[i + 1] += c
        out[i] -= r * c
    return out


def lagrange(xs, vs):
    """Coefficients of the polynomial of degree < len(xs) through (xs[i], vs[i])."""
    d = len(xs)
    coef = [Fraction(0)] * d
    for i in range(d):
        num = [Fraction(1)]
        den = Fraction(1)
        for j in range(d):
            if j != i:
                num = poly_mul_x_minus(num, xs[j])
                den *= xs[i] - xs[j]
        for t in range(d):
            coef[t] += Fraction(vs[i]) * num[t] / den
    return coef


def random_instance(nmax, mmax):
    n = random.randint(1, nmax)
    m = random.randint(0, mmax)
    E = [(random.randrange(n), random.randrange(n)) for _ in range(m)]
    cost = [random.randint(0, 2) for _ in E]
    mode = random.randrange(4)
    D, T = [], []
    if n >= 2 and mode in (0, 2):
        D = [tuple(random.sample(range(n), 2)) for _ in range(random.randint(1, 3))]
    if mode in (1, 2):
        T = random.sample(range(n), random.randint(1, n))
    return n, E, cost, D, T


def direct(n, E, cost, D, T):
    out = {}
    for mask in range(1 << len(E)):
        A = [E[i] for i in range(len(E)) if mask >> i & 1]
        c = comps(n, A)
        if all(c[u] != c[w] for u, w in D) and len({c[t] for t in T}) == len(T):
            F = [i for i in range(len(E)) if not mask >> i & 1]
            key = (len(F), sum(cost[i] for i in F), len(set(c)))
            out[key] = out.get(key, 0) + 1
    return out


def lead(T):
    return 1 if "factorial" in MUT else math.factorial(len(T))


def chain_ok(a, T):
    if "chain" in MUT:
        return all(a[T[i]] != a[T[i + 1]] for i in range(len(T) - 1))
    return all(a[T[i]] < a[T[i + 1]] for i in range(len(T) - 1))


def literal_Z(n, E, cost, D, T, q, y, w):
    """Partition function of the literal instance, as a dict z-exponent -> value."""
    Z = {}
    for xs in itertools.product((0, 1), repeat=len(E)):
        weight_w = 1
        zexp = 0
        for i, x in enumerate(xs):
            if x == 0:
                weight_w *= w
                zexp += cost[i]
        kept = [E[i] for i in range(len(E)) if xs[i] == 1]
        cnt = 0
        for a in itertools.product(range(q), repeat=n):
            if any(a[u] != a[v] for u, v in kept):
                continue
            if any(a[u] == a[v] for u, v in D):
                continue
            if not chain_ok(a, T):
                continue
            for s in itertools.product(range(1, y + 1), repeat=n):
                if all(s[u] == s[v] for u, v in kept):
                    cnt += 1
        if cnt:
            Z[zexp] = Z.get(zexp, 0) + weight_w * cnt
    return Z


def part_a(cases):
    bad = 0
    for _ in range(cases):
        n, E, cost, D, T = random_instance(3, 4)
        m = len(E)
        qs = list(range(1, n + 2))
        ys = list(range(1, n + 2)) if "colours" not in MUT else [1]
        ws = list(range(1, m + 2))
        vals = {}
        for q in qs:
            for y in ys:
                for w in ws:
                    for h, v in literal_Z(n, E, cost, D, T, q, y, w).items():
                        vals.setdefault(h, {})[(q, y, w)] = v
        got = {}
        for h, table in vals.items():
            # interpolate in w, then y, then q
            byqy = {}
            for q in qs:
                for y in ys:
                    cw = lagrange(ws, [table.get((q, y, w), 0) for w in ws])
                    for s, cs in enumerate(cw):
                        byqy.setdefault(s, {})[(q, y)] = cs
            for s, t2 in byqy.items():
                for q in qs:
                    cy = lagrange(ys, [t2[(q, y)] for y in ys]) if len(ys) > 1 else [t2[(q, 1)]]
                    for cc in range(len(cy)):
                        t2.setdefault(("y", cc), {})[q] = cy[cc]
                for cc in range(n + 1):
                    if ("y", cc) not in t2:
                        continue
                    cq = lagrange(qs, [t2[("y", cc)][q] for q in qs])
                    if "colours" in MUT:
                        # without colours read the coefficient of q^c for every c
                        for c in range(len(cq)):
                            val = cq[c] * lead(T)
                            if val:
                                got[(s, h, c)] = val
                    else:
                        val = cq[cc] * lead(T) if cc < len(cq) else 0
                        if val:
                            got[(s, h, cc)] = val
        if got != direct(n, E, cost, D, T):
            bad += 1
    return bad


def label_count(n, A, D, T, q):
    c = comps(n, A)
    reps = sorted(set(c))
    cnt = 0
    for lab in itertools.product(range(q), repeat=len(reps)):
        a = [lab[reps.index(c[v])] for v in range(n)]
        if any(a[u] == a[w] for u, w in D):
            continue
        if not chain_ok(a, T):
            continue
        cnt += 1
    return cnt, len(reps)


def part_b(cases):
    bad = 0
    for _ in range(cases):
        n, E, cost, D, T = random_instance(5, 7)
        qs = list(range(1, n + 2))
        sums = {}
        for mask in range(1 << len(E)):
            A = [E[i] for i in range(len(E)) if mask >> i & 1]
            row = [label_count(n, A, D, T, q) for q in qs]
            c = row[0][1]
            coeffs = lagrange(qs, [r[0] for r in row])
            if any(coeffs[d] != 0 for d in range(c + 1, len(coeffs))):
                bad += 1
                break
            F = [i for i in range(len(E)) if not mask >> i & 1]
            key = (len(F), sum(cost[i] for i in F), c)
            prev = sums.get(key, [0] * len(qs))
            sums[key] = [prev[i] + row[i][0] for i in range(len(qs))]
        got = {}
        for key, v in sums.items():
            val = lagrange(qs, v)[key[2]] * lead(T)
            if val:
                got[key] = val
        if got != direct(n, E, cost, D, T):
            bad += 1
    return bad


def part_c(cases):
    bad = 0
    for _ in range(cases):
        n, E, cost, D, _ = random_instance(5, 7)
        cnt = direct(n, E, cost, D, [])
        byh = {}
        for (s, h, c), v in cnt.items():
            byh[h] = byh.get(h, 0) + v
        # all multicuts by brute force
        mc = {}
        for mask in range(1 << len(E)):
            A = [E[i] for i in range(len(E)) if mask >> i & 1]
            cc = comps(n, A)
            if all(cc[u] != cc[w] for u, w in D):
                h = sum(cost[i] for i in range(len(E)) if not mask >> i & 1)
                mc[h] = mc.get(h, 0) + 1
        if (min(byh) if byh else None) != (min(mc) if mc else None):
            bad += 1
        elif byh and byh[min(byh)] != mc[min(mc)]:
            bad += 1
        if n >= 2:
            T = random.sample(range(n), random.randint(2, n))
            cnt = direct(n, E, cost, [], T)
            ew = {}
            for mask in range(1 << len(E)):
                A = [E[i] for i in range(len(E)) if mask >> i & 1]
                cc = comps(n, A)
                if len({cc[t] for t in T}) == len(T):
                    F = [i for i in range(len(E)) if not mask >> i & 1]
                    key = (len(F), sum(cost[i] for i in F))
                    ew[key] = ew.get(key, 0) + 1
            summed = {}
            for (s, h, c), v in cnt.items():
                summed[(s, h)] = summed.get((s, h), 0) + v
            if summed != ew:
                bad += 1
    return bad


if __name__ == "__main__":
    random.seed(20261228)
    if not MUTATE:
        ba = part_a(150)
        print(f"Part A (literal instance, interpolation in w, y, q): 150 cases, {ba} failures")
        bb = part_b(200)
        print(f"Part B (component level, degree bound): 200 cases, {bb} failures")
        bc = part_c(200)
        print(f"Part C (cor:multicuts with zero costs, cor:edge-multiway-cuts): 200 cases, {bc} failures")
        ok = ba == bb == bc == 0
        print("ALL PASS" if ok else "FAIL")
        sys.exit(0 if ok else 1)
    else:
        allok = True
        for mut, part in (("factorial", part_b), ("chain", part_b), ("colours", part_a)):
            MUT.clear()
            MUT.add(mut)
            random.seed(20261228)
            b = part(40 if part is part_a else 200)
            print(f"mutation {mut}: {b} failures ({'detected' if b else 'NOT DETECTED'})")
            allok &= b > 0
        print("ALL MUTATIONS DETECTED" if allok else "FAIL")
        sys.exit(0 if allok else 1)
