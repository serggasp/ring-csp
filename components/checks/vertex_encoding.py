#!/usr/bin/env python3
"""Brute-force check of lem:vertex-encoding and of the cost device in the proof of
cor:connected-partitions (paper/main.tex).

Run with:  python3 -I checks/vertex_encoding.py   (from components/)

Part A (lem:vertex-encoding). Random small instances I: Boolean variables X, random
constraints on at most 3 variables with rational values, random clauses, t in {1,2}
simple graphs whose vertices carry variables of X (repetitions allowed), a set V with
pairwise distinct variables x_v, theta in {0,1}, costs kappa_v and a family F of subsets
of V (empty sets and repeats allowed). The script computes
  Phi(s,h,a) = sum of prod_c f_c(phi) over phi with |U_phi|=s, kappa(U_phi)=h,
               k_i(phi)=a_i, U_phi meeting every F in the family
directly, and through the construction of the proof: I' (variables x'_F, the constraint
with values -1/1, the clauses not x'_F or not x_u (theta=1), not x'_F or x_u (theta=0)),
the constraints j*j'^kappa_v of lem:size-cost, the component polynomial of I'[j,j'] by
enumeration of all assignments, and interpolation in j and j'. Both must agree exactly.

Part B (cor:connected-partitions). For random simple graphs and r in {2,3}, the number of
ordered partitions (V_1..V_r) into nonempty connected parts of sizes s_1..s_r equals
Phi(n, sum_i (n+1)^(i-1) s_i, r) for the instance of the proof (one constraint per vertex
with value 1 iff exactly one x_{v,i} = 1, r disjoint copies of G, V = V(G) x [r], cost
(n+1)^(i-1) of (v,i)).

Mutations (each must produce a mismatch): M1 value +1 instead of -1 on x'_F; M2 clause with
the wrong sign of x_u; M3 cost 1 in place of (n+1)^(i-1) in Part B.
"""
import itertools
import random
import sys
from fractions import Fraction


def components(vertices, edges, sel):
    """Number of components of the subgraph induced by the selected vertices."""
    parent = {v: v for v in vertices if sel[v]}

    def find(a):
        while parent[a] != a:
            parent[a] = parent[parent[a]]
            a = parent[a]
        return a

    for u, w in edges:
        if sel[u] and sel[w]:
            ru, rw = find(u), find(w)
            if ru != rw:
                parent[ru] = rw
    return len({find(v) for v in parent})


def random_graph(nv, p, rng):
    verts = list(range(nv))
    edges = [(u, w) for u in verts for w in verts if u < w and rng.random() < p]
    return verts, edges


def poly_add(acc, key, val):
    if val:
        acc[key] = acc.get(key, 0) + val


def interpolate_1d(xs, ys):
    """Coefficients of the polynomial of degree < len(xs) through (xs, ys), exactly."""
    n = len(xs)
    coeffs = [Fraction(0)] * n
    for i in range(n):
        # Lagrange basis polynomial for xs[i]
        basis = [Fraction(1)]
        denom = Fraction(1)
        for j in range(n):
            if j == i:
                continue
            basis = [Fraction(0)] + basis  # multiply by x
            for k in range(len(basis) - 1):
                basis[k] -= xs[j] * basis[k + 1]
            denom *= xs[i] - xs[j]
        for k in range(n):
            coeffs[k] += ys[i] * basis[k] / denom
    return coeffs


def part_a(trials, rng, mutation=None):
    mismatches = 0
    for _ in range(trials):
        nx = rng.randint(2, 5)
        X = list(range(nx))
        theta = rng.randint(0, 1)
        nV = rng.randint(1, nx)
        Vvars = rng.sample(X, nV)  # x_v for v in V = range(nV), pairwise distinct
        kappa = [rng.randint(0, 3) for _ in range(nV)]
        fam = []
        for _ in range(rng.randint(0, 3)):
            fam.append([v for v in range(nV) if rng.random() < 0.5])
        cons = []
        for _ in range(rng.randint(0, 3)):
            sc = rng.sample(X, rng.randint(1, min(3, nx)))
            table = {a: Fraction(rng.randint(-2, 3), rng.randint(1, 3))
                     for a in itertools.product((0, 1), repeat=len(sc))}
            cons.append((sc, table))
        clauses = []
        for _ in range(rng.randint(0, 2)):
            clauses.append(((rng.choice(X), rng.randint(0, 1)), (rng.choice(X), rng.randint(0, 1))))
        t = rng.randint(1, 2)
        graphs = []
        for _ in range(t):
            verts, edges = random_graph(rng.randint(1, 4), 0.5, rng)
            var_of = {v: rng.choice(X) for v in verts}
            graphs.append((verts, edges, var_of))

        def weight(phi):
            w = Fraction(1)
            for sc, table in cons:
                w *= table[tuple(phi[x] for x in sc)]
            for (x1, b1), (x2, b2) in clauses:
                if not (phi[x1] == b1 or phi[x2] == b2):
                    return Fraction(0)
            return w

        def ks(phi):
            return tuple(components(g[0], g[1], {v: phi[g[2][v]] for v in g[0]}) for g in graphs)

        # direct Phi
        direct = {}
        for phi in itertools.product((0, 1), repeat=nx):
            U = [v for v in range(nV) if phi[Vvars[v]] == theta]
            if not all(any(u in U for u in F) for F in fam):
                continue
            key = (len(U), sum(kappa[v] for v in U), ks(phi))
            poly_add(direct, key, weight(phi))

        # through the proof: I' and lem:size-cost, interpolation in j and j'
        N = nV
        H = sum(kappa)
        nf = len(fam)
        grid = {}
        for j in range(1, N + 2):
            for jp in range(1, H + 2):
                P = {}  # component polynomial: key a -> value
                for phi in itertools.product((0, 1), repeat=nx):
                    w0 = weight(phi)
                    if w0 == 0:
                        continue
                    for xp in itertools.product((0, 1), repeat=nf):
                        w = w0
                        ok = True
                        for fi, F in enumerate(fam):
                            if xp[fi] == 1:
                                w *= (1 if mutation == 'M1' else -1)
                                for u in F:
                                    lit_true = (phi[Vvars[u]] == 0) if theta == 1 else (phi[Vvars[u]] == 1)
                                    if mutation == 'M2':
                                        lit_true = not lit_true
                                    if not lit_true:  # clause not x'_F or lit fails
                                        ok = False
                        if not ok:
                            continue
                        for v in range(nV):
                            if phi[Vvars[v]] == theta:
                                w *= j * jp ** kappa[v]
                        poly_add(P, ks(phi), w)
                grid[(j, jp)] = P
        keys = set()
        for P in grid.values():
            keys |= set(P)
        via = {}
        xs_j = [Fraction(j) for j in range(1, N + 2)]
        xs_jp = [Fraction(jp) for jp in range(1, H + 2)]
        for a in keys:
            # first interpolate in j' for each j, then in j
            by_j = []
            for j in range(1, N + 2):
                by_j.append(interpolate_1d(xs_jp, [Fraction(grid[(j, jp)].get(a, 0)) for jp in range(1, H + 2)]))
            for h in range(H + 1):
                cs = interpolate_1d(xs_j, [by_j[i][h] for i in range(N + 1)])
                for s in range(N + 1):
                    poly_add(via, (s, h, a), cs[s])
        if {k: v for k, v in direct.items() if v} != {k: v for k, v in via.items() if v}:
            mismatches += 1
    return mismatches


def part_b(trials, rng, mutation=None):
    mismatches = 0
    for _ in range(trials):
        n = rng.randint(2, 5)
        r = rng.randint(2, 3)
        verts, edges = random_graph(n, 0.6, rng)
        base = 1 if mutation == 'M3' else n + 1
        # direct counts by (s_1..s_r)
        direct = {}
        for lab in itertools.product(range(r), repeat=n):
            parts = [[v for v in verts if lab[v] == i] for i in range(r)]
            if any(not p for p in parts):
                continue
            if all(components(verts, edges, {v: lab[v] == i for v in verts}) == 1 for i in range(r)):
                key = tuple(len(p) for p in parts)
                direct[key] = direct.get(key, 0) + 1
        # Phi of the instance: variables x_{v,i}; constraint per vertex; r copies of G
        Phi = {}
        for x in itertools.product((0, 1), repeat=n * r):
            w = 1
            for v in verts:
                if sum(x[v * r + i] for i in range(r)) != 1:
                    w = 0
                    break
            if not w:
                continue
            U = [(v, i) for v in verts for i in range(r) if x[v * r + i] == 1]
            k = sum(components(verts, edges, {v: x[v * r + i] == 1 for v in verts}) for i in range(r))
            h = sum(base ** i for (v, i) in U)
            key = (len(U), h, k)
            Phi[key] = Phi.get(key, 0) + w
        for sizes in itertools.product(range(1, n + 1), repeat=r):
            if sum(sizes) != n:
                continue
            h = sum(base ** i * sizes[i] for i in range(r))
            if Phi.get((n, h, r), 0) != direct.get(sizes, 0):
                mismatches += 1
                break
    return mismatches


def main():
    rng = random.Random(20261228)
    a = part_a(150, rng)
    print(f"Part A (lem:vertex-encoding): 150 instances, {a} mismatches")
    b = part_b(150, rng)
    print(f"Part B (cor:connected-partitions cost device): 150 graphs, {b} mismatches")
    ok = a == 0 and b == 0
    for m, fn in (('M1', part_a), ('M2', part_a), ('M3', part_b)):
        mm = fn(60, random.Random(7), mutation=m)
        print(f"mutation {m}: {mm} mismatches (must be > 0)")
        ok = ok and mm > 0
    print("PASS" if ok else "FAIL")
    sys.exit(0 if ok else 1)


if __name__ == '__main__':
    main()
