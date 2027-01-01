"""Exhaustive checks on small instances for sec:orders and the Steiner forests.

Checked statements (LaTeX labels of main.tex):
  lem:surjections            binomial inversion for order-invariant weights
  thm:order-csp, cor:fas     orders counted by the cost of backward arcs
  cor:dfvs                   the encoding with a bottom value
  cor:partitions             (i) partitions by cost, (ii) terminals, (iii) pairs,
                             (iv) blocks that induce connected subgraphs
  cor:oct                    vertex costs, independent and connected transversals
  connected FVS              connected feedback vertex sets by size and cost (the
                             paragraph after cor:connected-separators)
  prop:several-graphs        the literal instance with two colour systems
  thm:steiner-forest         the diagonal of the two component counts
  cor:steiner-forest-edges   subdivision with the pairs {v,v}
  cor:connected-sets         the signed sum for a family of sets to meet

Each check compares a quantity computed through the reduction of the proof
(by enumerating the assignments of the constructed instance) with a brute
force over the objects of the statement. Running time: a few seconds.
Usage: python3 checks/orders_partitions.py
"""
import itertools
import random
from fractions import Fraction
from math import comb, factorial
from collections import Counter

random.seed(20261225)


def order_pattern(vals):
    """The order type of a tuple of integers (ties allowed)."""
    return tuple(sorted(set(vals)).index(v) for v in vals)


def components(vertices, edges):
    parent = {v: v for v in vertices}

    def find(x):
        while parent[x] != x:
            parent[x] = parent[parent[x]]
            x = parent[x]
        return x

    for u, v in edges:
        if u in parent and v in parent:
            parent[find(u)] = find(v)
    return len({find(v) for v in vertices}), find


def poly_add(p, q, c=1):
    for d, x in q.items():
        p[d] = p.get(d, 0) + c * x
    return p


def clean(p):
    return {d: x for d, x in p.items() if x != 0}


# --- lem:surjections ------------------------------------------------------
def check_surjections():
    for _ in range(60):
        n = random.randint(1, 4)
        cons = []
        for _ in range(random.randint(0, 4)):
            scope = tuple(random.sample(range(n), random.randint(1, min(3, n))))
            table = {}
            cons.append((scope, table))
        # comparisons (order-invariant, 0/1)
        comps = [(random.randrange(n), random.randrange(n), random.choice(['<', '<=']))
                 for _ in range(random.randint(0, 2))]

        def weight(a):
            w = 1
            for scope, table in cons:
                pat = order_pattern([a[x] for x in scope])
                if pat not in table:
                    table[pat] = random.randint(-3, 3)
                w *= table[pat]
            for u, v, op in comps:
                if not (a[u] < a[v] if op == '<' else a[u] <= a[v]):
                    return 0
            return w

        def Z(q):
            return sum(weight(a) for a in itertools.product(range(q), repeat=n))

        Zq = [Z(q) for q in range(n + 1)]
        for j in range(n + 1):
            direct = sum(weight(a) for a in itertools.product(range(j), repeat=n)
                         if len(set(a)) == j)
            inv = sum((-1) ** (j - i) * comb(j, i) * Zq[i] for i in range(j + 1))
            assert direct == inv, (n, j, direct, inv)
        # the forward identity for q > n
        q = n + 2
        Zj = [sum(weight(a) for a in itertools.product(range(j), repeat=n)
                  if len(set(a)) == j) for j in range(n + 1)]
        assert Z(q) == sum(comb(q, j) * Zj[j] for j in range(n + 1))
    print("lem:surjections: inversion OK")


# --- cor:fas via thm:order-csp --------------------------------------------
def check_fas():
    for _ in range(60):
        n = random.randint(1, 5)
        arcs = {}
        for u in range(n):
            for v in range(n):
                if random.random() < 0.35:
                    arcs[(u, v)] = random.randint(0, 3)  # loops allowed
        prec = [(random.randrange(n), random.randrange(n)) for _ in range(random.randint(0, 2))]
        prec = [(u, v) for u, v in prec if u != v]

        def cost_poly(q):
            P = {}
            for a in itertools.product(range(q), repeat=n):
                if any(not a[u] < a[v] for u, v in prec):
                    continue
                c = sum(w for (u, v), w in arcs.items() if a[u] >= a[v])
                P[c] = P.get(c, 0) + 1
            return P

        Pq = [cost_poly(q) for q in range(n + 1)]
        via = {}
        for i in range(n + 1):
            poly_add(via, Pq[i], (-1) ** (n - i) * comb(n, i))
        via = clean(via)
        brute = Counter()
        for perm in itertools.permutations(range(n)):
            pos = {v: k for k, v in enumerate(perm)}
            if any(pos[u] > pos[v] for u, v in prec):
                continue
            brute[sum(w for (u, v), w in arcs.items() if pos[u] >= pos[v])] += 1
        assert via == dict(brute), (n, arcs, prec, via, brute)
        # minimum = minimum feedback arc set weight (no precedences)
        if not prec:
            best = None
            items = list(arcs.items())
            for mask in range(1 << len(items)):
                rest = [e for i, (e, w) in enumerate(items) if not mask >> i & 1]
                if any(u == v for u, v in rest):
                    continue
                # acyclic?
                indeg = {v: 0 for v in range(n)}
                for u, v in rest:
                    indeg[v] += 1
                queue = [v for v in range(n) if indeg[v] == 0]
                seen = 0
                while queue:
                    x = queue.pop()
                    seen += 1
                    for u, v in rest:
                        if u == x:
                            indeg[v] -= 1
                            if indeg[v] == 0:
                                queue.append(v)
                if seen == n:
                    c = sum(w for i, (e, w) in enumerate(items) if mask >> i & 1)
                    best = c if best is None else min(best, c)
            assert best == min(via), (best, via)
    print("cor:fas: orders by backward cost OK")


# --- cor:dfvs ---------------------------------------------------------------
def acyclic(n, arcs, removed):
    keep = [v for v in range(n) if v not in removed]
    ks = set(keep)
    rest = [(u, v) for u, v in arcs if u in ks and v in ks]
    if any(u == v for u, v in rest):
        return False
    indeg = {v: 0 for v in keep}
    for u, v in rest:
        indeg[v] += 1
    queue = [v for v in keep if indeg[v] == 0]
    seen = 0
    while queue:
        x = queue.pop()
        seen += 1
        for u, v in rest:
            if u == x:
                indeg[v] -= 1
                if indeg[v] == 0:
                    queue.append(v)
    return seen == len(keep)


def check_dfvs():
    for _ in range(50):
        n = random.randint(1, 5)
        arcs = [(u, v) for u in range(n) for v in range(n) if random.random() < 0.35]
        kappa = [random.randint(0, 3) for _ in range(n)]
        P = {}
        for a in itertools.product(range(n + 1), repeat=n):
            if all(a[u] == 0 or a[v] == 0 or a[u] < a[v] for u, v in arcs):
                c = sum(kappa[v] for v in range(n) if a[v] == 0)
                P[c] = P.get(c, 0) + 1
        best = min(sum(kappa[v] for v in Y)
                   for k in range(n + 1) for Y in itertools.combinations(range(n), k)
                   if acyclic(n, arcs, set(Y)))
        assert min(P) == best, (n, arcs, kappa)
        # the witness of the proof: 0 on Y, else the number of vertices of a
        # longest directed path of D - Y that ends in v
        for k in range(n + 1):
            for Y in itertools.combinations(range(n), k):
                if not acyclic(n, arcs, set(Y)):
                    continue
                rest = [v for v in range(n) if v not in Y]
                longest = {}

                def lp(v):
                    if v not in longest:
                        longest[v] = 1 + max([lp(u) for u, w in arcs
                                              if w == v and u in rest and u != v] or [0])
                    return longest[v]
                a = [0 if v in Y else lp(v) for v in range(n)]
                assert all(1 <= a[v] <= n for v in rest)
                assert all(a[u] == 0 or a[v] == 0 or a[u] < a[v] for u, v in arcs)
    print("cor:dfvs: encoding and witness OK")


# --- cor:partitions ---------------------------------------------------------
def set_partitions(elements):
    if not elements:
        yield []
        return
    first, rest = elements[0], elements[1:]
    for p in set_partitions(rest):
        for i in range(len(p)):
            yield p[:i] + [[first] + p[i]] + p[i + 1:]
        yield [[first]] + p


def check_partitions():
    for _ in range(40):
        n = random.randint(1, 5)
        E = [(u, v) for u in range(n) for v in range(u + 1, n) if random.random() < 0.5]
        kn = {e: random.randint(0, 3) for e in E}
        ke = {e: random.randint(0, 3) for e in E}

        def cost_lab(a):
            return sum(kn[(u, v)] if a[u] != a[v] else ke[(u, v)] for u, v in E)

        def cost_part(p):
            blk = {v: i for i, b in enumerate(p) for v in b}
            return cost_lab(blk)

        parts = list(set_partitions(list(range(n))))
        # (i) by number of blocks and cost
        for j in range(1, n + 1):
            via = {}
            for i in range(j + 1):
                Pi = {}
                for a in itertools.product(range(i), repeat=n):
                    c = cost_lab(a)
                    Pi[c] = Pi.get(c, 0) + 1
                poly_add(via, Pi, (-1) ** (j - i) * comb(j, i))
            via = clean(via)
            assert all(x % factorial(j) == 0 for x in via.values())
            via = {c: x // factorial(j) for c, x in via.items()}
            brute = Counter(cost_part(p) for p in parts if len(p) == j)
            assert via == dict(brute), (n, j)
        # (ii) terminals, comparisons a_{u_i} < a_{u_{i+1}}
        p_t = random.randint(1, n)
        terms = random.sample(range(n), p_t)
        via = min(cost_lab(a) for a in itertools.product(range(n), repeat=n)
                  if all(a[terms[i]] < a[terms[i + 1]] for i in range(p_t - 1)))
        brute = min(cost_part(p) for p in parts
                    if len({next(i for i, b in enumerate(p) if t in b) for t in terms}) == p_t)
        assert via == brute
        # Multiway Cut (kappa^= = 0) equals the least cost of a separating edge set
        best = None
        for mask in range(1 << len(E)):
            rest = [e for i, e in enumerate(E) if not mask >> i & 1]
            _, f = components(range(n), rest)
            if len({f(t) for t in terms}) == p_t:
                c = sum(kn[e] for i, e in enumerate(E) if mask >> i & 1)
                best = c if best is None else min(best, c)
        via0 = min(sum(kn[(u, v)] for u, v in E if a[u] != a[v])
                   for a in itertools.product(range(n), repeat=n)
                   if all(a[terms[i]] < a[terms[i + 1]] for i in range(p_t - 1)))
        assert via0 == best
        # (iii) pairs
        pairs = [tuple(random.sample(range(n), 2)) for _ in range(random.randint(0, 2))] if n >= 2 else []
        via = min(cost_lab(a) for a in itertools.product(range(n), repeat=n)
                  if all(a[u] != a[v] for u, v in pairs))
        brute = min(cost_part(p) for p in parts
                    if all(not any(u in b and v in b for b in p) for u, v in pairs))
        assert via == brute
    print("cor:partitions: (i), (ii), (iii) and Multiway Cut OK")


# --- prop:several-graphs and thm:steiner-forest ----------------------------
def check_steiner_forest():
    # literal instance of prop:several-graphs with t = 2, tiny graphs
    for _ in range(25):
        n = random.randint(1, 3)
        E = [(u, v) for u in range(n) for v in range(u + 1, n) if random.random() < 0.6]
        D = [tuple(sorted((random.randrange(n), random.randrange(n)))) for _ in range(random.randint(0, 2))]
        T = {x for d in D for x in d}
        ED = sorted(set(E) | {d for d in D if d[0] != d[1]})
        kappa = [random.randint(0, 2) for _ in range(n)]
        jj = random.randint(1, 3)
        for q1 in (1, 2):
            for q2 in (1, 2):
                # literal: x_v, and per graph i colour pair (s-, s+)
                lit = 0
                pairs1 = [(a, b) for a in range(q1 + 1) for b in range(1, q1 + 2)]
                pairs2 = [(a, b) for a in range(q2 + 1) for b in range(1, q2 + 2)]
                for x in itertools.product((0, 1), repeat=n):
                    w = 1
                    for v in range(n):
                        w *= jj ** kappa[v] if x[v] else (0 if v in T else 1)
                    if w == 0:
                        continue
                    for c1 in itertools.product(pairs1, repeat=n):
                        ok = True
                        for v in range(n):
                            sm, sp = c1[v]
                            if x[v] and sm != sp:
                                ok = False
                            if not x[v] and not (sm == 0 and sp == q1 + 1):
                                ok = False
                        if not ok or any(not (c1[u][0] <= c1[v][1] and c1[v][0] <= c1[u][1]) for u, v in E):
                            continue
                        for c2 in itertools.product(pairs2, repeat=n):
                            ok = True
                            for v in range(n):
                                sm, sp = c2[v]
                                if x[v] and sm != sp:
                                    ok = False
                                if not x[v] and not (sm == 0 and sp == q2 + 1):
                                    ok = False
                            if not ok or any(not (c2[u][0] <= c2[v][1] and c2[v][0] <= c2[u][1]) for u, v in ED):
                                continue
                            lit += w
                closed = 0
                for x in itertools.product((0, 1), repeat=n):
                    U = [v for v in range(n) if x[v]]
                    if not T <= set(U):
                        continue
                    k1, _ = components(U, E)
                    k2, _ = components(U, ED)
                    closed += jj ** sum(kappa[v] for v in U) * q1 ** k1 * q2 ** k2
                assert lit == closed, (n, E, D, q1, q2, lit, closed)
    # diagonal extraction against brute force, larger graphs
    for _ in range(150):
        n = random.randint(1, 7)
        E = [(u, v) for u in range(n) for v in range(u + 1, n) if random.random() < 0.4]
        D = [tuple(sorted((random.randrange(n), random.randrange(n)))) for _ in range(random.randint(0, 3))]
        T = {x for d in D for x in d}
        ED = sorted(set(E) | {d for d in D if d[0] != d[1]})
        kappa = [random.randint(0, 3) for _ in range(n)]
        diag, brute = Counter(), Counter()
        for mask in range(1 << n):
            U = [v for v in range(n) if mask >> v & 1]
            c = sum(kappa[v] for v in U)
            if T <= set(U):
                k1, _ = components(U, E)
                k2, _ = components(U, ED)
                assert k2 <= k1
                if k1 == k2:
                    diag[c] += 1
            _, f = components(U, E)
            if all(a in U and b in U and f(a) == f(b) for a, b in D):
                brute[c] += 1
        assert diag == brute
    print("prop:several-graphs (literal, t=2) and thm:steiner-forest: OK")


def check_steiner_forest_edges():
    for _ in range(80):
        n = random.randint(1, 4)
        E = [(random.randrange(n), random.randrange(n)) for _ in range(random.randint(0, 5))]
        kappa = [random.randint(0, 3) for _ in E]
        D = [(random.randrange(n), random.randrange(n)) for _ in range(random.randint(0, 3))]
        brute = Counter()
        for mask in range(1 << len(E)):
            A = [E[i] for i in range(len(E)) if mask >> i & 1]
            _, f = components(range(n), A)
            if all(f(a) == f(b) for a, b in D):
                brute[sum(kappa[i] for i in range(len(E)) if mask >> i & 1)] += 1
        # subdivided graph: vertices 0..n-1 and n+i for edge i
        Vp = list(range(n + len(E)))
        Ep = sorted({tuple(sorted((n + i, x))) for i, (u, v) in enumerate(E) for x in (u, v)})
        Dp = list(D) + [(v, v) for v in range(n)]
        Tp = {x for d in Dp for x in d}
        cost = [0] * n + kappa
        via = Counter()
        for mask in range(1 << len(Vp)):
            U = [v for v in Vp if mask >> v & 1]
            if not Tp <= set(U):
                continue
            _, f = components(U, Ep)
            if all(f(a) == f(b) for a, b in Dp):
                via[sum(cost[v] for v in U)] += 1
        assert via == brute, (n, E, D)
    print("cor:steiner-forest-edges: subdivision OK")


def check_family_signed_sum():
    for _ in range(80):
        n = random.randint(1, 6)
        E = [(u, v) for u in range(n) for v in range(u + 1, n) if random.random() < 0.45]
        fam = [random.sample(range(n), random.randint(1, n)) for _ in range(random.randint(0, 3))]
        kappa = [random.randint(0, 2) for _ in range(n)]
        via, brute = Counter(), Counter()
        for mask in range(1 << n):
            U = [v for v in range(n) if mask >> v & 1]
            if not U:
                continue
            k, _ = components(U, E)
            if k != 1:
                continue
            key = (len(U), sum(kappa[v] for v in U))
            # signed sum over x'_F allowed by the clauses (x'_F = 1 only if F misses U)
            s = 1
            for F in fam:
                s *= 1 + (-1 if not set(F) & set(U) else 0)
            via[key] += s
            if all(set(F) & set(U) for F in fam):
                brute[key] += 1
        assert clean(dict(via)) == dict(brute)
    print("cor:connected-sets: signed sum for a family OK")


# --- cor:partitions (iv): blocks that induce connected subgraphs -------------
def interpolate_coeff(values, deg):
    """values[p-1] = P(p) for p = 1..len(values); return the coefficients of P."""
    pts = list(range(1, len(values) + 1))
    coeffs = [Fraction(0)] * len(pts)
    for i, xi in enumerate(pts):
        # Lagrange basis polynomial for xi
        basis = [Fraction(1)]
        denom = Fraction(1)
        for k, xk in enumerate(pts):
            if k == i:
                continue
            basis = [Fraction(0)] + basis  # multiply by p
            for t in range(len(basis) - 1):
                basis[t] -= xk * basis[t + 1]
            denom *= xi - xk
        for t in range(len(basis)):
            coeffs[t] += values[i] * basis[t] / denom
    return coeffs[deg]


def check_connected_blocks():
    # the literal instance with labels and colours, against the closed form
    for _ in range(30):
        n = random.randint(1, 3)
        E = [(u, v) for u in range(n) for v in range(u + 1, n) if random.random() < 0.6]
        kn = {e: random.randint(0, 2) for e in E}
        ke = {e: random.randint(0, 2) for e in E}
        for q in range(0, n + 1):
            for pcol in range(1, n + 2):
                lit, closed = Counter(), Counter()
                for a in itertools.product(range(q), repeat=n):
                    c = sum(kn[(u, v)] if a[u] != a[v] else ke[(u, v)] for u, v in E)
                    for sg in itertools.product(range(1, pcol + 1), repeat=n):
                        if all(a[u] != a[v] or sg[u] == sg[v] for u, v in E):
                            lit[c] += 1
                    k, _ = components(range(n), [(u, v) for u, v in E if a[u] == a[v]])
                    closed[c] += pcol ** k
                assert lit == closed, (n, E, q, pcol)
    # inversion over q and interpolation in p, against brute force
    for _ in range(60):
        n = random.randint(1, 6)
        E = [(u, v) for u in range(n) for v in range(u + 1, n) if random.random() < 0.45]
        kn = {e: random.randint(0, 2) for e in E}
        ke = {e: random.randint(0, 2) for e in E}

        def Zgrid(q, pcol):
            out = Counter()
            for a in itertools.product(range(q), repeat=n):
                c = sum(kn[(u, v)] if a[u] != a[v] else ke[(u, v)] for u, v in E)
                k, _ = components(range(n), [(u, v) for u, v in E if a[u] == a[v]])
                out[c] += pcol ** k
            return out

        grids = {(q, pc): Zgrid(q, pc) for q in range(n + 1) for pc in range(1, n + 2)}
        parts = list(set_partitions(list(range(n))))
        for j in range(1, n + 1):
            costs = set()
            Zj = {}
            for pc in range(1, n + 2):
                acc = Counter()
                for i in range(j + 1):
                    for c, x in grids[(i, pc)].items():
                        acc[c] += (-1) ** (j - i) * comb(j, i) * x
                Zj[pc] = acc
                costs |= set(acc)
            via = {}
            for c in costs:
                coef = interpolate_coeff([Zj[pc][c] for pc in range(1, n + 2)], j)
                assert coef.denominator == 1 and coef % factorial(j) == 0
                if coef:
                    via[c] = int(coef) // factorial(j)
            brute = Counter()
            for prt in parts:
                if len(prt) != j:
                    continue
                if all(components(b, E)[0] == 1 for b in prt):
                    blk = {v: i for i, b in enumerate(prt) for v in b}
                    brute[sum(kn[(u, v)] if blk[u] != blk[v] else ke[(u, v)] for u, v in E)] += 1
            assert via == dict(brute), (n, E, j, via, brute)
    print("cor:partitions (iv): connected blocks OK")


# --- cor:oct: costs, independent and connected transversals ---------------
def bipartite(vertices, edges):
    vs = list(vertices)
    for col in itertools.product((0, 1), repeat=len(vs)):
        c = dict(zip(vs, col))
        if all(c[u] != c[v] for u, v in edges if u in c and v in c):
            return True
    return not vs


def check_oct():
    for _ in range(40):
        n = random.randint(1, 4)
        E = [(u, v) for u in range(n) for v in range(u + 1, n) if random.random() < 0.6]
        kappa = [random.randint(0, 2) for _ in range(n)]
        for indep in (False, True):
            # literal instance: x_v, x0_v, x1_v, x'_v; key (|U|, kappa(U), k(G-U), k(G[U]))
            lit = Counter()
            for x in itertools.product((0, 1), repeat=n):
                U = [v for v in range(n) if x[v] == 0]
                if indep and any(x[u] == 0 and x[v] == 0 for u, v in E):
                    continue
                rest = [v for v in range(n) if x[v] == 1]
                for c0 in itertools.product((0, 1), repeat=n):
                    for c1 in itertools.product((0, 1), repeat=n):
                        ok = True
                        for v in range(n):
                            if x[v] == 0 and (c0[v] or c1[v]):
                                ok = False
                            if x[v] == 1 and c0[v] + c1[v] != 1:
                                ok = False
                        if not ok:
                            continue
                        if any((c0[u] and c0[v]) or (c1[u] and c1[v]) for u, v in E):
                            continue
                        # x'_v = 1 exactly if x_v = 0 (the only nonzero values)
                        k1, _ = components(rest, E)
                        k2, _ = components(U, E)
                        lit[(len(U), sum(kappa[v] for v in U), k1, k2)] += 1
            closed = Counter()
            for mask in range(1 << n):
                U = [v for v in range(n) if mask >> v & 1]
                if indep and any(u in U and v in U for u, v in E):
                    continue
                rest = [v for v in range(n) if v not in U]
                if not bipartite(rest, E):
                    continue
                k1, _ = components(rest, E)
                k2, _ = components(U, E)
                closed[(len(U), sum(kappa[v] for v in U), k1, k2)] += 2 ** k1
            assert lit == closed, (n, E, indep)
            # evaluation at y_1 = 1/2: all transversals, and coefficient of y_2 for connected
            allc, conn = Counter(), Counter()
            for (s_, h, k1, k2), x in lit.items():
                allc[(s_, h)] += Fraction(x, 2 ** k1)
                if k2 == 1:
                    conn[(s_, h)] += Fraction(x, 2 ** k1)
            ball, bconn = Counter(), Counter()
            for mask in range(1 << n):
                U = [v for v in range(n) if mask >> v & 1]
                if indep and any(u in U and v in U for u, v in E):
                    continue
                if bipartite([v for v in range(n) if v not in U], E):
                    ball[(len(U), sum(kappa[v] for v in U))] += 1
                    if U and components(U, E)[0] == 1:
                        bconn[(len(U), sum(kappa[v] for v in U))] += 1
            assert clean(dict(allc)) == dict(ball)
            assert clean(dict(conn)) == dict(bconn)
    print("cor:oct: costs, independent and connected transversals OK")


# --- connected feedback vertex sets (paragraph after cor:connected-separators) --
def is_forest(vertices, edges):
    vs = set(vertices)
    inside = [(u, v) for u, v in edges if u in vs and v in vs]
    k, _ = components(vertices, edges)
    return k == len(vs) - len(inside)


def interpolate_multi(f, degs):
    """Coefficients of a polynomial in len(degs) variables of the given
    degrees from its values f(p) at the grid points p in [deg+1]^..."""
    grid = list(itertools.product(*[range(1, d + 2) for d in degs]))
    vals = {p: Fraction(f(p)) for p in grid}
    # interpolate one variable at a time
    for axis, d in enumerate(degs):
        new = {}
        others = sorted({p[:axis] + p[axis + 1:] for p in vals})
        for o in others:
            seq = [vals[o[:axis] + (x,) + o[axis:]] for x in range(1, d + 2)]
            for e in range(d + 1):
                new[o[:axis] + (e,) + o[axis:]] = interpolate_coeff(seq, e)
        vals = new
    return vals


def check_connected_fvs():
    for trial in range(25):
        n = random.randint(1, 4)
        E = [(u, v) for u in range(n) for v in range(u + 1, n) if random.random() < 0.6]
        m = len(E)
        kappa = [random.randint(0, 2) for _ in range(n)]
        # literal instance on x_v, x'_v: key (exp j, exp j_2, exp j_4, k_1, k_2)
        lit = Counter()
        for x in itertools.product((0, 1), repeat=n):
            for xp in itertools.product((0, 1), repeat=n):
                a = b = c = 0
                ok = True
                for v in range(n):
                    if x[v] == 0 and xp[v] == 1:
                        a += 1
                        c += kappa[v]
                    elif not (x[v] == 1 and xp[v] == 0):
                        ok = False
                if not ok:
                    continue
                b = sum(1 for u, v in E if x[u] == 1 and x[v] == 1)
                k1, _ = components([v for v in range(n) if x[v] == 1], E)
                k2, _ = components([v for v in range(n) if xp[v] == 1], E)
                lit[(a, b, c, k1, k2)] += 1
        closed = Counter()
        for mask in range(1 << n):
            U = [v for v in range(n) if mask >> v & 1]
            rest = [v for v in range(n) if v not in U]
            e = sum(1 for u, v in E if u in rest and v in rest)
            closed[(len(U), e, sum(kappa[v] for v in U),
                    components(rest, E)[0], components(U, E)[0])] += 1
        assert lit == closed, (n, E)
        # numeric interpolation in j, j_2, j_4 (the y-exponents stay symbolic)
        degs = (n, m, sum(kappa))
        coeff = Counter()
        for k1 in range(n + 1):
            for k2 in range(n + 1):
                def f(p, k1=k1, k2=k2):
                    j, j2, j4 = p
                    return sum(cnt * j ** a * j2 ** b * j4 ** c
                               for (a, b, c, l1, l2), cnt in lit.items()
                               if (l1, l2) == (k1, k2))
                if not any((l1, l2) == (k1, k2) for (_, _, _, l1, l2) in lit):
                    continue
                for (a, b, c), val in interpolate_multi(f, degs).items():
                    if val:
                        coeff[(a, b, c, k1, k2)] += val
        assert clean(dict(coeff)) == dict(lit)
        # extraction: sum over e of the coefficients of j^s j_2^e j_4^h y_1^{n-s-e} y_2
        got = Counter()
        for (s_, e, h, k1, k2), val in coeff.items():
            if k2 == 1 and k1 == n - s_ - e:
                got[(s_, h)] += val
        want = Counter()
        for mask in range(1, 1 << n):
            U = [v for v in range(n) if mask >> v & 1]
            rest = [v for v in range(n) if v not in U]
            if is_forest(rest, E) and components(U, E)[0] == 1:
                want[(len(U), sum(kappa[v] for v in U))] += 1
        assert clean(dict(got)) == dict(want), (n, E, kappa)
    print("connected feedback vertex sets (after cor:connected-separators): literal instance, interpolation and extraction OK")


if __name__ == "__main__":
    check_surjections()
    check_fas()
    check_dfvs()
    check_partitions()
    check_connected_blocks()
    check_oct()
    check_connected_fvs()
    check_steiner_forest()
    check_steiner_forest_edges()
    check_family_signed_sum()
    print("ALL PASS")
