"""Exhaustive checks on small instances.

Checked statements (LaTeX labels of main.tex):
  cor:partitions (iv)        connected blocks that separate the pairs of D:
                             the literal instance with labels, colours and
                             pair constraints, then inversion over the number
                             of labels and interpolation in the number of
                             colours, against a brute force over partitions
  cor:multicuts              the least cost of a multicut and the number of
                             multicuts of least cost (positive costs) from the
                             numbers N_h, against a brute force over all edge
                             sets; also N_h = number of multicuts F of cost h
                             in which every edge of F joins two components of
                             (V, E minus F), for costs in {0,...}
  thm:steiner-forest         second bound: D replaced by the pairs D' of a
                             spanning forest of (V, D), the diagonal of the two
                             component counts, against a brute force
  cor:steiner-forest-edges   the subdivided graph with D' and the pairs {v,v}

Mutations (run with --mutate), each detected separately: pair constraints
dropped in (iv); zero costs allowed in cor:multicuts; D' = first pair
of D only. Each must make the checks named in the code fail.
Usage: python3 -I checks/multicuts_forests.py [--mutate]
"""
import itertools
import random
import sys
from fractions import Fraction
from math import comb, factorial
from collections import Counter

random.seed(20261228)
MUTATE = '--mutate' in sys.argv
MUT = set()  # the mutation in force: 'pairs', 'zero' or 'forest'


def components(vertices, edges):
    vertices = list(vertices)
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


def set_partitions(elements):
    if not elements:
        yield []
        return
    first, rest = elements[0], elements[1:]
    for p in set_partitions(rest):
        for i in range(len(p)):
            yield p[:i] + [[first] + p[i]] + p[i + 1:]
        yield [[first]] + p


def interpolate_coeff(values, deg):
    """values[p-1] = P(p) for p = 1..len(values); return coefficient of p^deg."""
    pts = list(range(1, len(values) + 1))
    coeffs = [Fraction(0)] * len(pts)
    for i, xi in enumerate(pts):
        basis = [Fraction(1)]
        denom = Fraction(1)
        for k, xk in enumerate(pts):
            if k == i:
                continue
            basis = [Fraction(0)] + basis
            for t in range(len(basis) - 1):
                basis[t] -= xk * basis[t + 1]
            denom *= xi - xk
        for t in range(len(basis)):
            coeffs[t] += values[i] * basis[t] / denom
    return coeffs[deg]


def random_graph(n, prob):
    return [(u, v) for u in range(n) for v in range(u + 1, n) if random.random() < prob]


def random_pairs(n, k):
    if n < 2:
        return []
    return [tuple(random.sample(range(n), 2)) for _ in range(k)]


# --- cor:partitions (iv) with pairs --------------------------------------
def pairs_ok(a, D):
    if 'pairs' in MUT:
        return True
    return all(a[u] != a[v] for u, v in D)


def connected_pairs_counts(n, E, kn, ke, D):
    """The numbers of (iv), via the proof: for every j, a Counter cost -> count."""
    def cost(a):
        return sum(kn[(u, v)] if a[u] != a[v] else ke[(u, v)] for u, v in E)

    def grid(q, s):
        out = Counter()
        for a in itertools.product(range(q), repeat=n):
            if not pairs_ok(a, D):
                continue
            k, _ = components(range(n), [(u, v) for u, v in E if a[u] == a[v]])
            out[cost(a)] += s ** k
        return out

    grids = {(q, s): grid(q, s) for q in range(n + 1) for s in range(1, n + 2)}
    res = {}
    for j in range(1, n + 1):
        Zj, costs = {}, set()
        for s in range(1, n + 2):
            acc = Counter()
            for i in range(j + 1):
                for c, x in grids[(i, s)].items():
                    acc[c] += (-1) ** (j - i) * comb(j, i) * x
            Zj[s] = acc
            costs |= set(acc)
        out = Counter()
        for c in costs:
            coef = interpolate_coeff([Zj[s][c] for s in range(1, n + 2)], j)
            assert coef.denominator == 1 and coef % factorial(j) == 0
            if coef:
                out[c] = int(coef) // factorial(j)
        res[j] = out
    return res


def check_literal_colour_instance():
    """The colour instance with pair constraints equals sum s^{k(G_a)} * products."""
    cases = 0
    for _ in range(30):
        n = random.randint(1, 3)
        E = random_graph(n, 0.6)
        D = random_pairs(n, random.randint(0, 2))
        kn = {e: random.randint(0, 2) for e in E}
        ke = {e: random.randint(0, 2) for e in E}
        for q in range(n + 1):
            for s in range(1, n + 2):
                lit, closed = Counter(), Counter()
                for a in itertools.product(range(q), repeat=n):
                    c = sum(kn[e] if a[e[0]] != a[e[1]] else ke[e] for e in E)
                    pc = all(a[u] != a[v] for u, v in D)
                    for sg in itertools.product(range(1, s + 1), repeat=n):
                        if pc and all(a[u] != a[v] or sg[u] == sg[v] for u, v in E):
                            lit[c] += 1
                    if pc:
                        k, _ = components(range(n), [(u, v) for u, v in E if a[u] == a[v]])
                        closed[c] += s ** k
                assert lit == closed, (n, E, D, q, s)
                cases += 1
    return cases


def check_partitions_iv():
    cases = 0
    for _ in range(70):
        n = random.randint(1, 6)
        E = random_graph(n, 0.45)
        D = random_pairs(n, random.randint(0, 3))
        kn = {e: random.randint(0, 2) for e in E}
        ke = {e: random.randint(0, 2) for e in E}
        via = connected_pairs_counts(n, E, kn, ke, D)
        for j in range(1, n + 1):
            brute = Counter()
            for prt in set_partitions(list(range(n))):
                if len(prt) != j:
                    continue
                blk = {v: i for i, b in enumerate(prt) for v in b}
                if any(blk[u] == blk[v] for u, v in D):
                    continue
                if all(components(b, E)[0] == 1 for b in prt):
                    brute[sum(kn[e] if blk[e[0]] != blk[e[1]] else ke[e] for e in E)] += 1
            if dict(via[j]) != dict(brute):
                return False, cases
            cases += 1
    return True, cases


# --- cor:multicuts -----------------------------------------------------------
def check_multicuts():
    cases = 0
    for _ in range(120):
        n = random.randint(1, 6)
        E = random_graph(n, 0.5)
        D = random_pairs(n, random.randint(0, 3))
        positive = random.random() < 0.75
        lo = 1 if (positive and 'zero' not in MUT) else 0
        kap = {e: random.randint(lo, 3) for e in E}
        kn = dict(kap)
        ke = {e: 0 for e in E}
        via = connected_pairs_counts(n, E, kn, ke, D)
        N = Counter()
        for j in via:
            N.update(via[j])
        N = {h: x for h, x in N.items() if x}
        # brute force over all edge sets
        multicuts = []
        good = Counter()  # multicuts with F = F_{P_F}
        for mask in range(1 << len(E)):
            F = [E[i] for i in range(len(E)) if mask >> i & 1]
            rest = [e for e in E if e not in F]
            _, f = components(range(n), rest)
            if all(f(u) != f(v) for u, v in D):
                c = sum(kap[e] for e in F)
                multicuts.append(c)
                if all(f(u) != f(v) for u, v in F):
                    good[c] += 1
        if N != dict(good):
            return False, cases
        if not multicuts:
            assert not N
            continue
        best = min(multicuts)
        if positive:
            if min(N) != best or N[min(N)] != multicuts.count(best):
                return False, cases
        cases += 1
    return True, cases


# --- thm:steiner-forest, second bound with a spanning forest of the pairs -----
def spanning_forest(n, D):
    if 'forest' in MUT:
        return [d for d in D[:1] if d[0] != d[1]]
    out = []
    parent = list(range(n))

    def find(x):
        while parent[x] != x:
            x = parent[x]
        return x
    for u, v in D:
        if u != v and find(u) != find(v):
            parent[find(u)] = find(v)
            out.append((u, v))
    return out


def check_steiner_forest_spanning():
    cases = 0
    for _ in range(200):
        n = random.randint(1, 7)
        E = random_graph(n, 0.4)
        D = [tuple(sorted((random.randrange(n), random.randrange(n))))
             for _ in range(random.randint(0, 5))]
        T = {x for d in D for x in d}
        Dp = spanning_forest(n, D)
        assert len(Dp) <= max(n - 1, 0)
        ED = sorted(set(E) | {tuple(sorted(d)) for d in Dp})
        assert len(E) + len(ED) <= 2 * len(E) + max(n - 1, 0)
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
        if diag != brute:
            return False, cases
        cases += 1
    return True, cases


def check_steiner_forest_edges_spanning():
    cases = 0
    for _ in range(80):
        n = random.randint(1, 4)
        E = [(random.randrange(n), random.randrange(n)) for _ in range(random.randint(0, 5))]
        kappa = [random.randint(0, 3) for _ in E]
        D = [(random.randrange(n), random.randrange(n)) for _ in range(random.randint(0, 4))]
        brute = Counter()
        for mask in range(1 << len(E)):
            A = [E[i] for i in range(len(E)) if mask >> i & 1]
            _, f = components(range(n), A)
            if all(f(a) == f(b) for a, b in D):
                brute[sum(kappa[i] for i in range(len(E)) if mask >> i & 1)] += 1
        Vp = list(range(n + len(E)))
        Ep = sorted({tuple(sorted((n + i, x))) for i, (u, v) in enumerate(E) for x in (u, v)})
        assert len(Ep) <= 2 * len(E)
        Dall = list(D) + [(v, v) for v in range(n)]
        Tp = {x for d in Dall for x in d}
        Dp = spanning_forest(len(Vp), Dall)
        EDp = sorted(set(Ep) | {tuple(sorted(d)) for d in Dp})
        cost = [0] * n + kappa
        via = Counter()
        for mask in range(1 << len(Vp)):
            U = [v for v in Vp if mask >> v & 1]
            if not Tp <= set(U):
                continue
            k1, _ = components(U, Ep)
            k2, _ = components(U, EDp)
            if k1 == k2:
                via[sum(cost[v] for v in U)] += 1
        if via != brute:
            return False, cases
        cases += 1
    return True, cases


CHECKS = [("cor:partitions (iv) with pairs: inversion and interpolation", check_partitions_iv),
          ("cor:multicuts: least cost and number of minimum multicuts", check_multicuts),
          ("thm:steiner-forest: spanning forest of the pairs", check_steiner_forest_spanning),
          ("cor:steiner-forest-edges: subdivision with the spanning forest", check_steiner_forest_edges_spanning)]

if __name__ == "__main__":
    if not MUTATE:
        c = check_literal_colour_instance()
        print(f"cor:partitions (iv) with pairs: literal colour instance OK ({c} cases)")
        for name, fn in CHECKS:
            ok, c = fn()
            assert ok, name
            print(f"{name}: OK ({c} cases)")
        print("ALL PASS")
    else:
        targets = {"pairs": [0, 1], "zero": [1], "forest": [2, 3]}
        for mut, idx in targets.items():
            MUT.clear()
            MUT.add(mut)
            for i in idx:
                random.seed(20261228)
                ok, _ = CHECKS[i][1]()
                print(f"mutation {mut}: {CHECKS[i][0]}: {'NOT DETECTED' if ok else 'detected'}")
                assert not ok
        print("ALL MUTATIONS DETECTED")
