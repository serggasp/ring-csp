r"""Brute-force checks for lem:reciprocity, lem:differences, cor:dfvs, thm:strong-sets,
cor:rooted-sets and thm:arc-sets (the reciprocity subsection of sec:orders).

Part A checks lem:reciprocity: \bar\Omega_D(-1) (Omega-bar, strictly increasing maps) and
Omega_D(-1) (weakly increasing maps), obtained by interpolation from counts of maps, against
acyclicity and the strong components, for all digraphs with loops on at most 3 vertices and random
ones on 4 and 5 vertices.

Part B builds the instances of the proofs literally (variables, domains, comparisons and further
order-invariant constraints), evaluates their partition functions by exhaustive search (skipping
only assignments at which a comparison fails or a constraint has value 0), interpolates exactly over
Q[z] with lem:differences, and compares with direct counts over vertex or arc sets.  Random digraphs
with loops and parallel arcs and costs in {0,1,2}; terminals forced into the sets of thm:strong-sets
and cor:rooted-sets; the optimum of cor:dfvs from the single instance with in-value 1.  Fixed
digraphs: two disjoint 2-cycles joined by one arc, alone and extended to 5 vertices, a directed
4-cycle with a chord, and two directed triangles sharing a vertex.

Part C checks, on further random digraphs with 4 and 5 vertices, the same interpolations on the
polynomials G of thm:strong-sets and of thm:arc-sets computed from their combinatorial definitions
(the literal instances equal these polynomials by Part B).

Part D: mutations that must be detected.
Run: python3 checks/reciprocity.py   (about two minutes)
"""
import itertools
import random
import sys
from collections import defaultdict
from fractions import Fraction

# ---------------------------------------------------------------- polynomials in z: dict exp -> coeff


def padd(a, b):
    r = defaultdict(int, a)
    for k, v in b.items():
        r[k] += v
    return {k: v for k, v in r.items() if v}


def pmul(a, b):
    r = defaultdict(int)
    for i, x in a.items():
        for j, y in b.items():
            r[i + j] += x * y
    return {k: v for k, v in r.items() if v}


def pscale(a, c):
    return {k: v * c for k, v in a.items() if v * c}


ONE = {0: 1}


def mono(e):
    return {e: 1}


# ---------------------------------------------------------------- literal partition function


def partition_function(domains, comparisons, further):
    """domains: list of lists of integers; comparisons: (i, j, strict) for a_i < a_j or a_i <= a_j;
    further: (scope, f) with f(tuple of values) a polynomial in z, or None for the value 0."""
    n = len(domains)
    attached = defaultdict(list)
    for (i, j, s) in comparisons:
        attached[max(i, j)].append(("c", i, j, s))
    for (scope, f) in further:
        attached[max(scope)].append(("f", scope, f))
    val = [None] * n

    def rec(k, acc):
        if k == n:
            return acc
        total = {}
        for x in domains[k]:
            val[k] = x
            a = acc
            ok = True
            for c in attached[k]:
                if c[0] == "c":
                    _, i, j, s = c
                    if not (val[i] < val[j] if s else val[i] <= val[j]):
                        ok = False
                        break
                else:
                    _, scope, f = c
                    w = f(tuple(val[t] for t in scope))
                    if not w:
                        ok = False
                        break
                    a = pmul(a, w)
            if ok:
                total = padd(total, rec(k + 1, a))
        return total

    return rec(0, ONE)


# ---------------------------------------------------------------- interpolation


def differences_at(x0, d, values):
    """lem:differences: F(x0 - 1) = sum_{i=0}^{d} (-1)^i binom(d+1, i+1) F(x0 + i), deg F <= d.
    values[i] = F(x0 + i), polynomials in z (or plain numbers wrapped as {0: c})."""
    from math import comb
    res = {}
    for i in range(d + 1):
        res = padd(res, pscale(values[i], (-1) ** i * comb(d + 1, i + 1)))
    return res


def linear_coefficient(xs, ys):
    """Coefficient of p^1 of the polynomial through (xs, ys), by Lagrange interpolation."""
    res = defaultdict(Fraction)
    for i, xi in enumerate(xs):
        others = [xj for j, xj in enumerate(xs) if j != i]
        den = Fraction(1)
        for xj in others:
            den *= xi - xj
        e = Fraction(0)
        for skip in range(len(others)):
            prod = Fraction(1)
            for t, xj in enumerate(others):
                if t != skip:
                    prod *= -xj
            e += prod
        for k, v in ys[i].items():
            res[k] += e / den * v
    return {k: v for k, v in res.items() if v}


# ---------------------------------------------------------------- graph tests


def reach(U, arcs, s):
    seen, stack = {s}, [s]
    while stack:
        u = stack.pop()
        for (a, b) in arcs:
            if a == u and b in U and b not in seen:
                seen.add(b)
                stack.append(b)
    return seen


def induced(U, arcs):
    return [(a, b) for (a, b) in arcs if a in U and b in U]


def is_acyclic(U, arcs):
    A = induced(U, arcs)
    rest = set(U)
    while rest:
        src = [v for v in rest if not any(b == v and a in rest for (a, b) in A)]
        if not src:
            return False
        rest -= set(src)
    return True


def strong_components(U, arcs):
    A = induced(U, arcs)
    comps, done = [], set()
    for v in sorted(U):
        if v in done:
            continue
        fw = reach(U, A, v)
        bw = reach(U, [(b, a) for (a, b) in A], v)
        c = fw & bw
        comps.append(c)
        done |= c
    return comps


def weak_count(U, arcs):
    A = induced(U, arcs)
    und = A + [(b, a) for (a, b) in A]
    seen, k = set(), 0
    for v in U:
        if v not in seen:
            k += 1
            seen |= reach(U, und, v)
    return k


def is_strong(U, arcs):
    return bool(U) and len(strong_components(U, arcs)) == 1


def all_arcs_on_cycles(U, arcs):
    A = induced(U, arcs)
    return all(a in reach(U, A, b) for (a, b) in A)


def subsets(V):
    V = list(V)
    for bits in range(1 << len(V)):
        yield {V[i] for i in range(len(V)) if bits >> i & 1}


def count_maps(U, arcs, q, strict):
    U = sorted(U)
    A = induced(set(U), arcs)
    c = 0
    for vals in itertools.product(range(1, q + 1), repeat=len(U)):
        a = dict(zip(U, vals))
        if all((a[x] < a[y]) if strict else (a[x] <= a[y]) for (x, y) in A):
            c += 1
    return c


def random_digraph(rng, n, p, parallel=True):
    arcs = [(u, v) for u in range(n) for v in range(n) if rng.random() < p]
    if parallel and arcs and rng.random() < 0.5:
        arcs.append(rng.choice(arcs))
    rng.shuffle(arcs)
    return arcs


# ---------------------------------------------------------------- Part A: lem:reciprocity


def check_lemma(n, arcs):
    U = set(range(n))
    s_vals = [{0: count_maps(U, arcs, q, True)} for q in range(n + 1)]
    o_vals = [{0: count_maps(U, arcs, q, False)} for q in range(n + 1)]
    s = differences_at(0, n, s_vals).get(0, 0)  # \bar\Omega_D(-1)
    o = differences_at(0, n, o_vals).get(0, 0)  # Omega_D(-1)
    s_true = (-1) ** n if is_acyclic(U, arcs) else 0
    comps = strong_components(U, arcs)
    where = {v: i for i, c in enumerate(comps) for v in c}
    joins = any(where[a] != where[b] for (a, b) in arcs)
    o_true = 0 if joins else (-1) ** len(comps)
    # the two descriptions of the second case agree
    assert joins == (not all_arcs_on_cycles(U, arcs))
    return s == s_true and o == o_true


# ---------------------------------------------------------------- cor:dfvs (acyclic induced subgraphs)


def dfvs_instance(n, arcs, kappa, q, K, in_value=None, mutate=None):
    BOT, TOP = 0, 1
    A = lambda v: 2 + 2 * v
    B = lambda v: 3 + 2 * v
    domains = [[0], [q + 1]] + [list(range(1, q + 2)), list(range(0, q + 1))] * n
    further = []
    for v in range(n):
        def g(t, v=v):
            bot, top, al, be = t
            if al == be:
                return mono(K) if in_value is None else in_value
            if al == top and be == bot:
                return mono(kappa[v])
            return None
        further.append(((BOT, TOP, A(v), B(v)), g))
    strict = mutate != "weak-arcs"
    comparisons = [(B(u), A(v), strict) for (u, v) in arcs]
    return partition_function(domains, comparisons, further)


def check_dfvs(n, arcs, kappa, mutate=None):
    K = sum(kappa) + 1
    vals = [dfvs_instance(n, arcs, kappa, q, K, mutate=mutate) for q in range(n + 1)]
    if mutate == "q=-2":
        # F(-2) from F(0..n) by Lagrange, should NOT match
        got = lagrange_value(list(range(n + 1)), vals, -2)
    else:
        got = differences_at(0, n, vals)
    truth = defaultdict(int)
    for U in subsets(range(n)):
        if is_acyclic(U, arcs):
            truth[K * len(U) + sum(kappa[v] for v in range(n) if v not in U)] += (-1) ** len(U)
    ok = got == dict(truth)
    # optimum from the single instance I_n with in-value 1
    Zn = dfvs_instance(n, arcs, kappa, n, K, in_value=ONE)
    opt = min(Zn)
    best = min(sum(kappa[v] for v in range(n) if v not in U) for U in subsets(range(n)) if is_acyclic(U, arcs))
    return ok and opt == best and all(c > 0 for c in Zn.values())


def lagrange_value(xs, ys, x0):
    res = defaultdict(Fraction)
    for i, xi in enumerate(xs):
        L = Fraction(1)
        for j, xj in enumerate(xs):
            if j != i:
                L *= Fraction(x0 - xj, xi - xj)
        for k, v in ys[i].items():
            res[k] += L * v
    return {k: v for k, v in res.items() if v}


# ---------------------------------------------------------------- thm:strong-sets


def strong_instance(n, arcs, kappa, T, q, p, K, mutate=None):
    BOT, TQ, TP = 0, 1, 2
    # variables ordered vertex by vertex, so that the search prunes early
    A = lambda v: 3 + 4 * v
    B = lambda v: 4 + 4 * v
    SM = lambda v: 5 + 4 * v
    SP = lambda v: 6 + 4 * v
    domains = [[0], [q + 1], [p + 1]]
    for v in range(n):
        domains += [list(range(1, q + 2)), list(range(0, q + 1)), list(range(0, p + 1)), list(range(1, p + 2))]
    further = []
    for v in range(n):
        def g(t, v=v):
            bot, tq, tp, al, be, sm, sp = t
            if al == be and sm == sp:
                return mono(K + kappa[v])
            if v not in T and al == tq and be == bot and sm == bot and sp == tp:
                return ONE
            return None
        further.append(((BOT, TQ, TP, A(v), B(v), SM(v), SP(v)), g))
    comparisons = []
    for (u, v) in arcs:
        if mutate != "no-value-comparison":
            comparisons.append((B(u), A(v), False))
        comparisons += [(SM(u), SP(v), False), (SM(v), SP(u), False)]
    return partition_function(domains, comparisons, further)


def G_combinatorial(n, arcs, kappa, T, q, p, K):
    tot = {}
    for U in subsets(range(n)):
        if not T <= U:
            continue
        c = count_maps(U, arcs, q, False) * p ** weak_count(U, arcs)
        if c:
            tot = padd(tot, {K * len(U) + sum(kappa[v] for v in U): c})
    return tot


def strong_truth(n, arcs, kappa, T, K):
    t1, t2 = defaultdict(int), defaultdict(int)
    for U in subsets(range(n)):
        if not T <= U:
            continue
        e = K * len(U) + sum(kappa[v] for v in U)
        if is_strong(U, arcs):
            t1[e] += 1
        if all_arcs_on_cycles(U, arcs):
            t2[e] += 1
    return dict(t1), dict(t2)


def strong_readout(n, Gvals):
    """Gvals[p][q] for p, q in 0..n; returns (-[p^1] G(p,-1), G(-1,-1))."""
    at = [differences_at(0, n, Gvals[p]) for p in range(n + 1)]
    lin = linear_coefficient(list(range(n + 1)), at)
    return {k: -v for k, v in lin.items()}, differences_at(0, n, at)


def check_strong(n, arcs, kappa, T, literal=True, mutate=None):
    K = sum(kappa) + 1
    if literal:
        Gv = [[strong_instance(n, arcs, kappa, T, q, p, K, mutate) for q in range(n + 1)] for p in range(n + 1)]
    else:
        Gv = [[G_combinatorial(n, arcs, kappa, T, q, p, K) for q in range(n + 1)] for p in range(n + 1)]
    got1, got2 = strong_readout(n, Gv)
    t1, t2 = strong_truth(n, arcs, kappa, T, K)
    return got1 == t1 and got2 == t2


# ---------------------------------------------------------------- cor:rooted-sets


def rooted_instance(n, arcs, kappa, r, T, t, K):
    BOT, TOP, TH = 0, 1, 2
    A = lambda v: 3 + 2 * v
    B = lambda v: 4 + 2 * v
    domains = [[0], [t + 1], [t]] + [list(range(1, t + 2)), list(range(0, t + 1))] * n
    further = []
    for v in range(n):
        if v == r:
            further.append(((TH, A(v), B(v)),
                            lambda x: mono(K + kappa[r]) if x[0] == x[1] == x[2] else None))
        else:
            def g(x, v=v):
                bot, top, al, be = x
                if al == be:
                    return mono(K + kappa[v])
                if v not in T and al == top and be == bot:
                    return ONE
                return None
            further.append(((BOT, TOP, A(v), B(v)), g))
    comparisons = [(B(u), A(v), False) for (u, v) in arcs]
    return partition_function(domains, comparisons, further)


def check_rooted(n, arcs, kappa, r, T, mutate=None):
    K = sum(kappa) + 1
    vals = [rooted_instance(n, arcs, kappa, r, T, t, K) for t in range(1, n + 1)]
    if mutate == "t=1":
        got = vals[0]
    else:
        got = differences_at(1, n - 1, vals)
    truth = defaultdict(int)
    for U in subsets(range(n)):
        if r in U and T <= U and reach(U, induced(U, arcs), r) == U:
            truth[K * len(U) + sum(kappa[v] for v in U)] += 1
    return got == dict(truth)


# ---------------------------------------------------------------- thm:arc-sets


def arc_sets(arcs):
    m = len(arcs)
    for bits in range(1 << m):
        yield [e for e in range(m) if bits >> e & 1]


def arc_acyclic_instance(n, arcs, cost, q, K):
    further = []
    for e, (u, v) in enumerate(arcs):
        w = mono(K + cost[e])
        if u == v:
            further.append(((u,), lambda t: ONE))         # 1 + w_e [a_u < a_u] = 1
        else:
            further.append(((u, v), lambda t, w=w: padd(ONE, w) if t[0] < t[1] else ONE))
    return partition_function([list(range(1, q + 1))] * n, [], further)


def arc_strong_instance(n, arcs, cost, q, p, K):
    further = []
    for e, (u, v) in enumerate(arcs):
        w = mono(K + cost[e])
        scope = tuple(dict.fromkeys((2 * u, 2 * v, 2 * u + 1, 2 * v + 1)))
        def f(t, w=w, scope=scope, u=u, v=v):
            val = dict(zip(scope, t))
            return padd(ONE, w) if (val[2 * u] <= val[2 * v] and val[2 * u + 1] == val[2 * v + 1]) else ONE
        further.append((scope, f))
    domains = [list(range(1, q + 1)), list(range(1, p + 1))] * n   # a_v at 2v, c_v at 2v+1
    return partition_function(domains, [], further)


def arc_rooted_instance(n, arcs, cost, r, t, K):
    TH = n
    further = [((r, TH), lambda x: ONE if x[0] == x[1] else None)]
    for e, (u, v) in enumerate(arcs):
        w = mono(K + cost[e])
        scope = tuple(dict.fromkeys((u, v)))
        def f(x, w=w, scope=scope, u=u, v=v):
            val = dict(zip(scope, x))
            return padd(ONE, w) if val[u] <= val[v] else ONE
        further.append((scope, f))
    return partition_function([list(range(1, t + 1))] * n + [[t]], [], further)


def arc_poly_combinatorial(n, arcs, cost, K, kind, q, p=None, r=None):
    tot = {}
    V = set(range(n))
    for S in arc_sets(arcs):
        A = [arcs[e] for e in S]
        if kind == "acyclic":
            c = count_maps(V, A, q, True)
        elif kind == "strong":
            c = count_maps(V, A, q, False) * p ** weak_count(V, A)
        if c:
            tot = padd(tot, {K * len(S) + sum(cost[e] for e in S): c})
    return tot


def check_arcs(n, arcs, cost, kind, literal=True, r=0, mutate=None):
    K = sum(cost) + 1
    V = set(range(n))
    truth = defaultdict(int)
    for S in arc_sets(arcs):
        A = [arcs[e] for e in S]
        good = {"acyclic": lambda: is_acyclic(V, A), "strong": lambda: is_strong(V, A),
                "rooted": lambda: reach(V, A, r) == V}[kind]()
        if good:
            truth[K * len(S) + sum(cost[e] for e in S)] += 1
    truth = dict(truth)
    if kind == "acyclic":
        vals = [{}] + [arc_acyclic_instance(n, arcs, cost, q, K) if literal
                       else arc_poly_combinatorial(n, arcs, cost, K, "acyclic", q) for q in range(1, n + 1)]
        got = pscale(differences_at(0, n, vals), (-1) ** n)
    elif kind == "strong":
        Gv = [[({} if p == 0 or q == 0 else
                arc_strong_instance(n, arcs, cost, q, p, K) if literal
                else arc_poly_combinatorial(n, arcs, cost, K, "strong", q, p)) for q in range(n + 1)]
              for p in range(n + 1)]
        got, _ = strong_readout(n, Gv)
    else:
        vals = [arc_rooted_instance(n, arcs, cost, r, t, K) for t in range(1, n + 1)]
        got = vals[0] if mutate == "t=1" else differences_at(1, n - 1, vals)
    return got == truth


# ---------------------------------------------------------------- driver


def main():
    rng = random.Random(20261228)
    failures = []

    def report(name, results, expect=True):
        bad = sum(1 for x in results if x != expect)
        print(f"{name}: {len(results)} cases, {bad} {'failures' if expect else 'undetected'}", flush=True)
        if bad if expect else bad == len(results):
            failures.append(name)

    # Part A
    res = []
    for n in range(1, 4):
        pairs = [(u, v) for u in range(n) for v in range(n)]
        for bits in range(1 << len(pairs)):
            res.append(check_lemma(n, [pairs[i] for i in range(len(pairs)) if bits >> i & 1]))
    for _ in range(60):
        n = rng.choice([4, 5])
        res.append(check_lemma(n, random_digraph(rng, n, rng.choice([0.15, 0.3, 0.5]), False)))
    report("A lem:reciprocity, all digraphs on <= 3 vertices and 60 on 4-5", res)

    rc = lambda n: [rng.randint(0, 2) for _ in range(n)]
    two_cycles = [(0, 1), (1, 0), (2, 3), (3, 2), (1, 2)]
    four_cycle = [(0, 1), (1, 2), (2, 3), (3, 0), (0, 2)]

    # Part B: literal instances
    res = []
    for _ in range(60):
        n = rng.randint(1, 5)
        arcs = random_digraph(rng, n, rng.choice([0.2, 0.35, 0.5, 0.7]))[:9]
        res.append(check_dfvs(n, arcs, rc(n)))
    res.append(check_dfvs(4, two_cycles, [1, 0, 2, 1]))
    res.append(check_dfvs(4, four_cycle, [0, 1, 1, 2]))
    report("B cor:dfvs, counts by size and cost and the optimum from one instance", res)

    res = []
    for _ in range(40):
        n = rng.randint(1, 3)
        arcs = random_digraph(rng, n, rng.choice([0.2, 0.35, 0.5, 0.7]))[:9]
        T = {v for v in range(n) if rng.random() < 0.3}
        res.append(check_strong(n, arcs, rc(n), T))
    for _ in range(6):
        arcs = random_digraph(rng, 4, rng.choice([0.3, 0.5]))[:8]
        res.append(check_strong(4, arcs, rc(4), {v for v in range(4) if rng.random() < 0.2}))
    res.append(check_strong(4, two_cycles, [1, 0, 2, 1], set()))
    res.append(check_strong(4, two_cycles, [0, 1, 0, 1], {0, 3}))
    res.append(check_strong(5, two_cycles + [(3, 4), (4, 2)], [1, 0, 2, 1, 0], set()))
    res.append(check_strong(5, two_cycles + [(4, 4), (2, 4)], [1, 0, 2, 1, 2], {1}))
    report("B thm:strong-sets, with terminals, on 1-5 vertices", res)

    res = []
    for _ in range(60):
        n = rng.randint(1, 5)
        arcs = random_digraph(rng, n, rng.choice([0.2, 0.35, 0.5, 0.7]))[:9]
        r = rng.randrange(n)
        T = {v for v in range(n) if rng.random() < 0.3}
        res.append(check_rooted(n, arcs, rc(n), r, T))
    res.append(check_rooted(4, two_cycles, [1, 0, 2, 1], 0, {3}))
    report("B cor:rooted-sets, with terminals", res)

    for kind, nmax, trials in (("acyclic", 4, 50), ("strong", 3, 30), ("rooted", 4, 50)):
        res = []
        for _ in range(trials):
            n = rng.randint(1, nmax)
            arcs = random_digraph(rng, n, rng.choice([0.2, 0.35, 0.5, 0.7]))[:8]
            res.append(check_arcs(n, arcs, rc(len(arcs)), kind, r=rng.randrange(n)))
        res.append(check_arcs(4, two_cycles, [1, 0, 2, 1, 1], kind))
        res.append(check_arcs(4, four_cycle, [0, 1, 1, 2, 0], kind, r=2))
        if kind == "strong":
            for _ in range(4):
                arcs = random_digraph(rng, 4, 0.5)[:7]
                res.append(check_arcs(4, arcs, rc(len(arcs)), kind))
            res.append(check_arcs(5, [(0, 1), (1, 2), (2, 0), (2, 3), (3, 4), (4, 2)], [1, 0, 1, 2, 0, 1], kind))
        report(f"B thm:arc-sets, {kind}", res)

    # Part C: interpolation on the polynomials of the proofs, 4-5 vertices
    res = [check_strong(4, two_cycles, [1, 0, 2, 1], set(), literal=False),
           check_strong(5, two_cycles + [(3, 4), (4, 2)], [1, 0, 2, 1, 0], set(), literal=False),
           check_strong(5, two_cycles + [(4, 4), (2, 4)], [1, 0, 2, 1, 2], {1}, literal=False)]
    for _ in range(12):
        n = rng.choice([4, 5])
        arcs = random_digraph(rng, n, rng.choice([0.25, 0.4, 0.6]))[:10]
        T = {v for v in range(n) if rng.random() < 0.2}
        res.append(check_strong(n, arcs, rc(n), T, literal=False))
    report("C thm:strong-sets on 4-5 vertices", res)
    res = [check_arcs(4, two_cycles, [1, 0, 2, 1, 1], "strong", literal=False),
           check_arcs(4, four_cycle + [(2, 0), (1, 0)], [0, 1, 1, 2, 0, 1, 2], "strong", literal=False),
           check_arcs(5, [(0, 1), (1, 2), (2, 0), (2, 3), (3, 4), (4, 2), (0, 0)], [1, 0, 1, 2, 0, 1, 1],
                      "strong", literal=False)]
    for _ in range(8):
        n = rng.choice([4, 5])
        arcs = random_digraph(rng, n, 0.5)[:8]
        res.append(check_arcs(n, arcs, rc(len(arcs)), "strong", literal=False))
    res.append(check_arcs(5, [(0, 1), (1, 2), (2, 3), (3, 4), (4, 0), (0, 2)], [1] * 6, "acyclic", literal=False))
    report("C thm:arc-sets, strong on 4-5 vertices (and one acyclic on 5)", res)

    # Part D: mutations
    small = [(n, random_digraph(rng, n, 0.5)[:8]) for n in (3, 4, 4, 5) for _ in range(3)]
    report("D mutation: cor:dfvs read at q=-2", [check_dfvs(n, a, rc(n), "q=-2") for n, a in small], False)
    report("D mutation: cor:dfvs with weak arc comparisons",
           [check_dfvs(n, a, rc(n), "weak-arcs") for n, a in small] + [check_dfvs(4, two_cycles, [1, 1, 1, 1], "weak-arcs")], False)
    # (Dropping one of the two colour comparisons of an arc is NOT a valid mutation: at q = -1 only
    # sets whose arcs all lie on cycles survive, and there weakly increasing colours are constant on
    # the weak components, so the counts do not change.)
    report("D mutation: thm:strong-sets without the value comparisons",
           [check_strong(3, [(0, 1), (1, 2)], [0, 1, 0], set(), mutate="no-value-comparison"),
            check_strong(3, [(0, 1), (1, 0), (2, 1)], [1, 1, 0], set(), mutate="no-value-comparison")], False)
    report("D mutation: cor:rooted-sets read at t=1",
           [check_rooted(n, a, rc(n), 0, set(), "t=1") for n, a in small], False)
    report("D mutation: thm:arc-sets rooted read at t=1",
           [check_arcs(n, a, rc(len(a)), "rooted", mutate="t=1") for n, a in small[:6]], False)

    if failures:
        print("FAIL:", failures)
        sys.exit(1)
    print("PASS")


if __name__ == "__main__":
    main()
