r"""Brute-force checks for cor:directed-colourings (acyclic colourings for every k and partitions
into strongly connected sets, sec:directed).

For random directed graphs H with n vertices (loops and parallel arcs allowed), the instances of
the proof are built literally: integer variables chi_v (domain {0,...,k-1}), a_v (domain
{1,...,q}) and, in part (ii), gamma_v (domain {1,...,p}); one constraint per class of parallel arcs
(a loop gives a constraint on chi_v, a_v and gamma_v alone), with the values of the proof:
  (i)  f = 0 if chi_u = chi_v and a_u >= a_v, else 1;
  (ii) g = 0 if chi_u = chi_v and (a_u > a_v or gamma_u != gamma_v), else 1.
Partition functions are evaluated by exhaustive search (part A: over all chi and, for each chi,
over all a, resp. all pairs (a, gamma), with the literal constraint product; part B, for larger n:
the same product, but for fixed chi the sum over (a, gamma) is taken as the product of the sums over
a and over gamma, each over the literal constraints at a common colour and memoised; part A shows
that these split sums agree with the joint sums on the cases it runs).  Part A: n <= 3, joint sums
for (i) and, for n <= 2, for (ii).  Part B: n in {4, 5}.  Then, as
in the proof:
  (i)  Z(k,q) for k, q in [n+1]; interpolation in q, value at q = -1 times (-1)^n gives A(k), the
       number of acyclic k-colourings, for k in [n+1]; interpolation in k gives the polynomial,
       compared at k = 1..n+3 with direct counts (k = n+2, n+3 are outside the grid);
  (ii) Z(k,q,p) for k, q, p in [n+1]; interpolation in q and p, value at q = -1, coefficient of p^i
       times (-1)^i is N_i(k); its degree in k is at most i, and its coefficient of k^i is compared
       with the number of partitions of V(H) into i sets that each induce a strongly connected
       subgraph (counted directly over all set partitions).
Also checked: the order invariance of f and g (all assignments of small integers with the same
order type give the same value).

Mutations (--mutate) that must be detected: (M1) in (i) a_u > a_v in place of a_u >= a_v; (M2) in
(ii) no gamma (the condition gamma_u != gamma_v dropped); (M3) in (ii) the sign (-1)^i omitted;
(M4) in (ii) the coefficient of k^i read from the count at q = +1 in place of q = -1.

Run: python3 -I checks/dichromatic.py [--mutate]   (prints ALL PASS / ALL MUTATIONS DETECTED)
"""
import itertools
import random
import sys
from fractions import Fraction


# ---------------------------------------------------------------- polynomials (lists of Fractions)


def interpolate(xs, ys):
    """Coefficients (low to high) of the polynomial of degree < len(xs) through the points."""
    n = len(xs)
    coeffs = [Fraction(0)] * n
    for i in range(n):
        basis = [Fraction(1)]
        denom = Fraction(1)
        for j in range(n):
            if j == i:
                continue
            basis = [Fraction(0)] + basis
            for t in range(len(basis) - 1):
                basis[t] -= xs[j] * basis[t + 1]
            denom *= xs[i] - xs[j]
        for t in range(n):
            coeffs[t] += Fraction(ys[i]) * basis[t] / denom
    return coeffs


def evaluate(coeffs, x):
    return sum(c * Fraction(x) ** t for t, c in enumerate(coeffs))


# ---------------------------------------------------------------- digraphs


def random_digraph(rng, n):
    arcs = []
    for u in range(n):
        for v in range(n):
            if u == v:
                if rng.random() < 0.12:
                    arcs.append((u, u))
            elif rng.random() < 0.45:
                arcs.append((u, v))
                if rng.random() < 0.2:
                    arcs.append((u, v))  # a parallel arc
    rng.shuffle(arcs)
    return arcs


def classes(arcs):
    """One representative per class of parallel arcs (the proof's constraints)."""
    return sorted(set(arcs))


def reach(n, arcs, s):
    seen = {s}
    stack = [s]
    while stack:
        u = stack.pop()
        for (a, b) in arcs:
            if a == u and b not in seen:
                seen.add(b)
                stack.append(b)
    return seen


def induced(arcs, U):
    return [(u, v) for (u, v) in arcs if u in U and v in U]


def acyclic(n, arcs, U):
    A = induced(arcs, U)
    if any(u == v for (u, v) in A):
        return False
    # Kahn
    indeg = {v: 0 for v in U}
    for (u, v) in A:
        indeg[v] += 1
    queue = [v for v in U if indeg[v] == 0]
    seen = 0
    while queue:
        u = queue.pop()
        seen += 1
        for (a, b) in A:
            if a == u:
                indeg[b] -= 1
                if indeg[b] == 0:
                    queue.append(b)
    return seen == len(U)


def strongly_connected(n, arcs, U):
    U = set(U)
    if not U:
        return False
    A = induced(arcs, U)
    s = min(U)
    if reach(n, A, s) != U:
        return False
    rev = [(v, u) for (u, v) in A]
    return reach(n, rev, s) == U


def set_partitions(elems):
    if not elems:
        yield []
        return
    first, rest = elems[0], elems[1:]
    for p in set_partitions(rest):
        for i in range(len(p)):
            yield p[:i] + [[first] + p[i]] + p[i + 1:]
        yield [[first]] + p


def direct_acyclic_colourings(n, arcs, k):
    total = 0
    for chi in itertools.product(range(k), repeat=n):
        if all(acyclic(n, arcs, {v for v in range(n) if chi[v] == c}) for c in range(k)):
            total += 1
    return total


def direct_strong_partitions(n, arcs):
    counts = [0] * (n + 1)
    for p in set_partitions(list(range(n))):
        if all(strongly_connected(n, arcs, B) for B in p):
            counts[len(p)] += 1
    return counts


# ---------------------------------------------------------------- constraint functions of the proof


def f_i(cu, cv, au, av, mut):
    if mut == "M1":
        return 0 if (cu == cv and au > av) else 1
    return 0 if (cu == cv and au >= av) else 1


def f_ii(cu, cv, au, av, gu, gv, mut):
    if mut == "M2":
        return 0 if (cu == cv and au > av) else 1
    return 0 if (cu == cv and (au > av or gu != gv)) else 1


def order_type(vals):
    return tuple((vals[i] < vals[j], vals[i] == vals[j]) for i in range(len(vals))
                 for j in range(len(vals)))


def check_order_invariance():
    seen4, seen6 = {}, {}
    for vals in itertools.product(range(3), repeat=4):
        ot = order_type(vals)
        val = f_i(*vals, None)
        if seen4.setdefault(ot, val) != val:
            return False
    for vals in itertools.product(range(3), repeat=6):
        ot = order_type(vals)
        val = f_ii(*vals, None)
        if seen6.setdefault(ot, val) != val:
            return False
    return True


# ---------------------------------------------------------------- partition functions


def Z_i(n, cls, k, q, mut):
    total = 0
    for chi in itertools.product(range(k), repeat=n):
        for a in itertools.product(range(1, q + 1), repeat=n):
            prod = 1
            for (u, v) in cls:
                prod *= f_i(chi[u], chi[v], a[u], a[v], mut)
                if not prod:
                    break
            total += prod
    return total


def Z_ii_joint(n, cls, k, q, p, mut):
    total = 0
    for chi in itertools.product(range(k), repeat=n):
        for a in itertools.product(range(1, q + 1), repeat=n):
            for g in itertools.product(range(1, p + 1), repeat=n):
                prod = 1
                for (u, v) in cls:
                    prod *= f_ii(chi[u], chi[v], a[u], a[v], g[u], g[v], mut)
                    if not prod:
                        break
                total += prod
    return total


_memo = {}


def _count(kind, mono, n, size, mut):
    key = (kind, mono, n, size, mut)
    if key not in _memo:
        c = 0
        for x in itertools.product(range(1, size + 1), repeat=n):
            if kind == "a":
                c += all(f_ii(0, 0, x[u], x[v], 0, 0, mut) for (u, v) in mono)
            elif kind == "g":
                c += all(f_ii(0, 0, 0, 0, x[u], x[v], mut) for (u, v) in mono)
            else:  # the a-part of f_i
                c += all(f_i(0, 0, x[u], x[v], mut) for (u, v) in mono)
        _memo[key] = c
    return _memo[key]


def Z_ii_split(n, cls, k, q, p, mut):
    """Same sum; for fixed chi, the a-sum and gamma-sum of the literal product, taken separately
    (valid because the product is the product of an a-part and a gamma-part, see part A)."""
    total = 0
    for chi in itertools.product(range(k), repeat=n):
        mono = tuple((u, v) for (u, v) in cls if chi[u] == chi[v])
        sg = p ** n if mut == "M2" else _count("g", mono, n, p, mut)
        total += _count("a", mono, n, q, mut) * sg
    return total


def Z_i_split(n, cls, k, q, mut):
    """Z_i with the a-sum for fixed chi memoised (the literal product of f_i at a common colour)."""
    total = 0
    for chi in itertools.product(range(k), repeat=n):
        mono = tuple((u, v) for (u, v) in cls if chi[u] == chi[v])
        total += _count("i", mono, n, q, mut)
    return total


# ---------------------------------------------------------------- the readings of the proof


def part_i(n, arcs, Z, mut=None):
    cls = classes(arcs)
    grid = list(range(1, n + 2))
    A = []
    for k in grid:
        zq = [Z(n, cls, k, q, mut) for q in grid]
        poly_q = interpolate(grid, zq)
        A.append((-1) ** n * evaluate(poly_q, -1))
    poly_k = interpolate(grid, A)
    ok = True
    for k in range(1, n + 4):
        if evaluate(poly_k, k) != direct_acyclic_colourings(n, arcs, k):
            ok = False
    return ok


def part_ii(n, arcs, Z, mut=None):
    cls = classes(arcs)
    grid = list(range(1, n + 2))
    qread = 1 if mut == "M4" else -1
    N = [[None] * len(grid) for _ in range(n + 1)]  # N[i][k-1]
    for kk, k in enumerate(grid):
        # Z(k, q, p) on the grid; interpolate in q for each p, read at qread, then in p
        at_q = []
        for p in grid:
            zq = [Z(n, cls, k, q, p, mut) for q in grid]
            at_q.append(evaluate(interpolate(grid, zq), qread))
        poly_p = interpolate(grid, at_q)
        for i in range(n + 1):
            sign = 1 if mut == "M3" else (-1) ** i
            N[i][kk] = sign * poly_p[i]
    direct = direct_strong_partitions(n, arcs)
    ok = True
    for i in range(n + 1):
        poly_k = interpolate(grid, N[i])
        if any(c != 0 for c in poly_k[i + 1:]):
            ok = False  # degree claim
        lead = poly_k[i] if i < len(poly_k) else Fraction(0)
        if lead != direct[i]:
            ok = False
    return ok


def run(mut, rng, cases_a, cases_b):
    fails = 0
    tests = 0
    # Part A: n <= 3; literal joint sums for (i) with n <= 3 and for (ii) with n <= 2, and the
    # split sums agree with the joint sums (n <= 3)
    for _ in range(cases_a):
        n = rng.randint(1, 3)
        arcs = random_digraph(rng, n)
        cls = classes(arcs)
        if mut in (None, "M1"):
            tests += 1
            fails += not part_i(n, arcs, Z_i, mut)
        if mut in (None, "M2", "M3", "M4"):
            tests += 1
            fails += not part_ii(n, arcs, Z_ii_joint if n <= 2 else Z_ii_split, mut)
        if mut is None:
            for (k, q, p) in [(1, 2, 2), (2, 2, 3), (n + 1, n + 1, n + 1)]:
                tests += 2
                fails += Z_ii_joint(n, cls, k, q, p, None) != Z_ii_split(n, cls, k, q, p, None)
                fails += Z_i(n, cls, k, q, None) != Z_i_split(n, cls, k, q, None)
    # Part B: n in {4, 5}, split sums
    for _ in range(cases_b):
        n = rng.choice([4, 4, 5])
        arcs = random_digraph(rng, n)
        if mut in (None, "M1"):
            tests += 1
            fails += not part_i(n, arcs, Z_i_split, mut)
        if mut in (None, "M2", "M3", "M4"):
            tests += 1
            fails += not part_ii(n, arcs, Z_ii_split, mut)
    return tests, fails


def main():
    rng = random.Random(20261228)
    if "--mutate" in sys.argv:
        allok = True
        for mut in ["M1", "M2", "M3", "M4"]:
            tests, fails = run(mut, rng, 25, 4)
            print(f"mutation {mut}: {fails} of {tests} cases detected")
            allok &= fails > 0
        print("ALL MUTATIONS DETECTED" if allok else "FAIL: a mutation was not detected")
        sys.exit(0 if allok else 1)
    ok_inv = check_order_invariance()
    print("order invariance of f and g:", "ok" if ok_inv else "FAIL")
    tests, fails = run(None, rng, 120, 30)
    print(f"{tests} tests, {fails} failures")
    allok = ok_inv and fails == 0
    print("ALL PASS" if allok else "FAIL")
    sys.exit(0 if allok else 1)


if __name__ == "__main__":
    main()
