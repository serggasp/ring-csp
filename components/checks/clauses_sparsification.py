#!/usr/bin/env python3
"""Check of thm:components-clauses, lem:sparsification and the corollaries of sec:connected-clauses.

Run with:  python3 -I checks/clauses_sparsification.py   (from components/)

Parts (each prints a line with its number of cases and failures):

  1. lem:sparsification as used in the proof of thm:components-clauses.  The branching rule of
     the OpenAI ETH preprint, App. A.1 (thresholds theta_j = M^j, smallest width c first, then
     the largest shared literal set H, children (A.2) F_A = G & H and
     F_B = G & P_1 & ... & P_z & (not l for l in H), normalisation as in App. A) is run on random
     k-CNFs with k in {3,4}, at most 7 variables and fixed M in {2,3}.  Checked: every assignment
     satisfies the input exactly if it satisfies one leaf and never satisfies two leaves; every
     leaf is a k-CNF; every variable occurs in at most B = 2 sum_{j<k} M^j disjunctions of a leaf
     (App. A.3).
  2. The additivity of the proof: for random instances (Boolean variables X, a random graph G on
     some of them, random clauses C_vee, random rational constraints on at most 3 variables, and
     random 0/1 constraints on at most k variables as C_k), the component polynomial P_I(y),
     by brute force, equals the sum over the leaves of P_{I_l}(y), where I_l is built as in the
     proof (canonical CNF of C_k, disjunctions of at most two literals as clauses, the others as
     constraints); also L_l <= L + B N.
  3. cor:connected-local: the reduction (constraints on the variables x_v of R with value
     [U cap R in A], component polynomial through the leaves, coefficient of y, sizes and costs)
     against direct enumeration of the connected sets that respect every pair.
  4. cor:connected-H-free: the pairs (R, proper subsets of R) built from H in
     {K_{1,3}, P_4, C_3, C_4, K_3 + K_1} against direct tests for induced subgraphs and subgraphs.
  5. cor:sigma-rho-dense: the instance of the proof (threshold bits z_{v,j}, the disjunctions
     z_{v,j} or not x_w for |A| = j, the constraints g_v with the telescoping values), summed
     jointly over all variables, against direct enumeration by (|U|, kappa(U), sum d^D_U(v)).
  6. Chen-Jiang-Zhu Thm 4.1 as stated in the text after cor:sigma-rho-dense: the pointwise
     identity a_0(x) - a_1(x) = [H(x) = 1] on the (sigma,rho) formula of their Cor. 7.2 (base
     CNF: forward disjunctions and prohibition clauses; predicates P_{v,j}).
  7. Parameter inequalities of the proof of thm:components-clauses: for k in {3,...,6}, the
     choice of s (exponent e = k-1, for P_I and for P_Pi) and many values of
     ell with lambda = ceil(log(2 ell)) and lambda^{2k+2} <= ell: s >= x/2, log(2s) <= lambda,
     (s lambda)^{k-1} <= sqrt(ell), the leaf term against psi_k, hat-tau <= psi_k;
     and ell(S^2) <= 2 ell(S), lambda(S^2) <= lambda(S)+1, log(S+2) >= ell(S)/2,
     S'/sqrt(ell(S')) <= sqrt(2) S/sqrt(ell(S)) for S' <= S (all in integer arithmetic).
  8. Mutations that must fail: children without the unit disjunctions (not disjoint), and g_v
     with the values gamma(a) in place of the differences.
"""

import itertools
import math
import random
import sys
from fractions import Fraction

random.seed(20261228)
FAIL = 0


def report(name, cases, fails):
    global FAIL
    FAIL += fails
    print(f"{name}: {cases} cases, {fails} failures")


# ---------------------------------------------------------------- k-CNFs and the branching rule
# A literal is (variable, sign) with sign 1 for x and 0 for not x; a disjunction is a frozenset.

def lit_true(lit, a):
    v, sg = lit
    return a[v] == sg


def sat(cnf, a):
    return all(any(lit_true(l, a) for l in d) for d in cnf)


def normalise(cnf):
    out = set()
    for d in cnf:
        vs = [v for v, _ in d]
        if len(set(vs)) < len(vs):  # tautological (repeated literals are merged by frozenset)
            continue
        out.add(frozenset(d))
    out = sorted(out, key=lambda d: (len(d), sorted(d)))
    keep = []
    for d in out:
        if not any(e < d for e in out):  # remove disjunctions containing another
            keep.append(d)
    return frozenset(keep)


def branch(cnf, M, k):
    """Return None at a leaf, else (F_A, F_B) by the rule of App. A.1."""
    for c in range(2, k + 1):
        wc = [d for d in cnf if len(d) == c]
        if not wc:
            continue
        best = None
        for hsize in range(c - 1, 0, -1):
            cands = set()
            for d in wc:
                for H in itertools.combinations(sorted(d), hsize):
                    cands.add(frozenset(H))
            for H in sorted(cands, key=lambda h: sorted(h)):
                deg = sum(1 for d in wc if H <= d)
                if deg >= M ** (c - hsize):
                    best = H
                    break
            if best is not None:
                break
        if best is None:
            continue
        H = best
        sel = [d for d in wc if H <= d]
        G = [d for d in cnf if d not in sel]
        FA = normalise(G + [H])
        FB = normalise(G + [d - H for d in sel] + [frozenset([(v, 1 - sg)]) for v, sg in H])
        return FA, FB
    return None


def leaves(cnf, M, k, mutate_units=False):
    stack = [normalise(cnf)]
    out = []
    while stack:
        f = stack.pop()
        b = branch(f, M, k)
        if b is None:
            out.append(f)
            continue
        FA, FB = b
        if mutate_units:
            # drop the unit disjunctions of F_B: children no longer disjoint
            FB = normalise([d for d in FB if len(d) > 1] + [])
        stack.append(FB)
        stack.append(FA)
        if len(out) + len(stack) > 20000:
            raise RuntimeError("tree too large")
    return out


def random_kcnf(N, k, m):
    cnf = []
    for _ in range(m):
        w = k if random.random() < 0.7 else random.randint(1, k)
        vs = random.sample(range(N), min(w, N))
        cnf.append(frozenset((v, random.randint(0, 1)) for v in vs))
    return cnf


def part1():
    cases = fails = 0
    nleaves = []
    for _ in range(1500):
        k = random.choice([3, 4])
        N = random.randint(3, 7)
        M = random.choice([2, 3])
        F = random_kcnf(N, k, random.randint(1, 6 * N))
        Ls = leaves(F, M, k)
        nleaves.append(len(Ls))
        B = 2 * sum(M ** j for j in range(k))
        ok = True
        for a in itertools.product((0, 1), repeat=N):
            cnt = sum(sat(L, a) for L in Ls)
            if cnt != (1 if sat(F, a) else 0):
                ok = False
        for L in Ls:
            if any(len(d) > k for d in L):
                ok = False
            for v in range(N):
                if sum(1 for d in L if any(u == v for u, _ in d)) > B:
                    ok = False
        cases += 1
        fails += not ok
    print(f"  leaves per tree: mean {sum(nleaves) / len(nleaves):.1f}, max {max(nleaves)}, "
          f"trees with at least 2 leaves: {sum(x >= 2 for x in nleaves)}")
    report("1 lem:sparsification (partition, width, occurrences)", cases, fails)


# ---------------------------------------------------------------- instances and component polynomials

def components(vertices, edges):
    vs = list(vertices)
    parent = {v: v for v in vs}

    def find(v):
        while parent[v] != v:
            parent[v] = parent[parent[v]]
            v = parent[v]
        return v

    for u, w in edges:
        if u in parent and w in parent:
            parent[find(u)] = find(w)
    return len({find(v) for v in vs})


def comp_poly(Nvars, graph_vars, gedges, constraints):
    """constraints: list of (scope tuple, function dict assignment-tuple -> Fraction).
    Returns dict exponent of y -> Fraction (component polynomial by brute force)."""
    P = {}
    for a in itertools.product((0, 1), repeat=Nvars):
        w = Fraction(1)
        for sc, f in constraints:
            w *= f[tuple(a[x] for x in sc)]
            if w == 0:
                break
        if w == 0:
            continue
        sel = [v for v, x in enumerate(graph_vars) if a[x] == 1]
        kk = components(sel, [(u, v) for u, v in gedges if a[graph_vars[u]] and a[graph_vars[v]]])
        P[kk] = P.get(kk, 0) + w
    return {e: c for e, c in P.items() if c != 0}


def canonical_cnf(sc, f):
    out = []
    for b, val in f.items():
        if val == 0:
            out.append(frozenset((x, 1 - bx) for x, bx in zip(sc, b)))
    return out


def disjunction_constraint(d):
    sc = tuple(sorted(v for v, _ in d))
    f = {}
    for a in itertools.product((0, 1), repeat=len(sc)):
        asg = dict(zip(sc, a))
        f[a] = Fraction(1 if any(asg[v] == sg for v, sg in d) else 0)
    return sc, f


def leaf_instance(base, leaf):
    """base: constraints outside C_k. Returns the constraints of I_l, the number of clauses
    and the total width added outside the clauses."""
    cons = list(base)
    nclauses = 0
    added = 0
    for d in leaf:
        if len(d) == 0:
            return None, 0, 0
        cons.append(disjunction_constraint(d))
        if len(d) <= 2:
            nclauses += 1
        else:
            added += len(d)
    return cons, nclauses, added


def random_function(arity, rational=True, zero_one=False):
    f = {}
    for a in itertools.product((0, 1), repeat=arity):
        if zero_one:
            f[a] = Fraction(random.choice([0, 1, 1, 1]))
        else:
            f[a] = Fraction(random.randint(-3, 3), random.randint(1, 3))
    return f


def sparsified_poly(Nvars, graph_vars, gedges, base, Ck, k, M):
    F = []
    for sc, f in Ck:
        F += canonical_cnf(sc, f)
    if any(len(d) == 0 for d in F):
        return {}, 0
    tot = {}
    Ls = leaves(F, M, k)
    B = 2 * sum(M ** j for j in range(k))
    maxadd = 0
    for L in Ls:
        cons, _, added = leaf_instance(base, L)
        if cons is None:
            continue
        maxadd = max(maxadd, added)
        assert added <= B * Nvars
        for e, c in comp_poly(Nvars, graph_vars, gedges, cons).items():
            tot[e] = tot.get(e, 0) + c
    return {e: c for e, c in tot.items() if c != 0}, maxadd


def part2():
    cases = fails = 0
    for _ in range(120):
        k = random.choice([3, 4])
        M = random.choice([2, 3])
        N = random.randint(3, 7)
        nv = random.randint(1, N)
        graph_vars = random.sample(range(N), nv) + random.choices(range(N), k=random.randint(0, 2))
        gedges = [(u, v) for u in range(len(graph_vars)) for v in range(u + 1, len(graph_vars))
                  if random.random() < 0.5]
        base = []
        for _ in range(random.randint(0, 3)):  # clauses of C_vee
            vs = random.sample(range(N), random.randint(1, 2))
            base.append(disjunction_constraint(frozenset((v, random.randint(0, 1)) for v in vs)))
        for _ in range(random.randint(0, 3)):  # rational constraints on at most 3 variables
            vs = tuple(random.sample(range(N), random.randint(1, 3)))
            base.append((vs, random_function(len(vs))))
        Ck = []
        for _ in range(random.randint(1, 5 * N)):
            vs = tuple(random.sample(range(N), random.choice([min(k, N)] * 3 + [random.randint(1, min(k, N))])))
            Ck.append((vs, random_function(len(vs), zero_one=True)))
        direct = comp_poly(N, graph_vars, gedges, base + Ck)
        via, _ = sparsified_poly(N, graph_vars, gedges, base, Ck, k, M)
        cases += 1
        fails += direct != via
    report("2 thm:components-clauses (P_I = sum of P_{I_l}, L_l <= L + B N)", cases, fails)


# ---------------------------------------------------------------- corollaries

def random_graph(n, p):
    return [(u, v) for u in range(n) for v in range(u + 1, n) if random.random() < p]


def connected(U, edges):
    return len(U) > 0 and components(U, [(u, v) for u, v in edges if u in U and v in U]) == 1


def counts_by_size_cost(n, edges, kappa, base_constraints, extra_vars=0):
    """Coefficient of y of the component polynomial of an instance whose first n variables are
    the x_v, refined by (|U|, kappa(U)) (as lem:size-cost does by interpolation)."""
    Nvars = n + extra_vars
    out = {}
    for a in itertools.product((0, 1), repeat=Nvars):
        w = Fraction(1)
        for sc, f in base_constraints:
            w *= f[tuple(a[x] for x in sc)]
            if w == 0:
                break
        if w == 0:
            continue
        U = [v for v in range(n) if a[v]]
        if not U:
            continue
        if components(U, [(u, v) for u, v in edges if a[u] and a[v]]) != 1:
            continue
        key = (len(U), sum(kappa[v] for v in U))
        out[key] = out.get(key, 0) + w
    return {k: c for k, c in out.items() if c != 0}


def respects(U, pairs):
    Us = set(U)
    return all(frozenset(Us & R) in A for R, A in pairs)


def pair_constraint(R, A):
    sc = tuple(sorted(R))
    f = {}
    for a in itertools.product((0, 1), repeat=len(sc)):
        f[a] = Fraction(1 if frozenset(v for v, b in zip(sc, a) if b) in A else 0)
    return sc, f


def via_leaves_by_size_cost(n, edges, kappa, pairs, k, M):
    Ck = [pair_constraint(R, A) for R, A in pairs]
    F = []
    for sc, f in Ck:
        F += canonical_cnf(sc, f)
    out = {}
    if any(len(d) == 0 for d in F):
        return out
    for L in leaves(F, M, k):
        cons, _, _ = leaf_instance([], L)
        if cons is None:
            continue
        for key, c in counts_by_size_cost(n, edges, kappa, cons).items():
            out[key] = out.get(key, 0) + c
    return {k_: c for k_, c in out.items() if c != 0}


def part3():
    cases = fails = 0
    for _ in range(120):
        n = random.randint(2, 7)
        k = random.choice([2, 3])
        edges = random_graph(n, random.choice([0.3, 0.5, 0.8]))
        kappa = [random.randint(0, 3) for _ in range(n)]
        pairs = []
        for _ in range(random.randint(0, 3 * n)):
            R = frozenset(random.sample(range(n), random.randint(0, min(k, n))))
            subsets = [frozenset(c) for r in range(len(R) + 1) for c in itertools.combinations(sorted(R), r)]
            if random.random() < 0.5:  # meet R
                A = frozenset(s for s in subsets if s) if R else frozenset(subsets)
            else:
                A = frozenset(s for s in subsets if random.random() < 0.7)
            pairs.append((R, A))
        direct = {}
        for r in range(1, n + 1):
            for U in itertools.combinations(range(n), r):
                if connected(U, edges) and respects(U, pairs):
                    key = (r, sum(kappa[v] for v in U))
                    direct[key] = direct.get(key, 0) + 1
        via = via_leaves_by_size_cost(n, edges, kappa, pairs, max(k, 2), 2)
        cases += 1
        fails += direct != via
    report("3 cor:connected-local", cases, fails)


def has_copy(Hn, Hedges, Gsub_vertices, Gedges, induced):
    Es = {frozenset(e) for e in Gedges}
    He = {frozenset(e) for e in Hedges}
    for R in itertools.combinations(Gsub_vertices, Hn):
        for perm in itertools.permutations(R):
            ok = all(frozenset((perm[u], perm[v])) in Es for u, v in Hedges)
            if ok and induced:
                ok = all((frozenset((perm[u], perm[v])) in Es) == (frozenset((u, v)) in He)
                         for u in range(Hn) for v in range(u + 1, Hn))
            if ok:
                return True
    return False


HS = {
    "K13": (4, [(0, 1), (0, 2), (0, 3)]),
    "P4": (4, [(0, 1), (1, 2), (2, 3)]),
    "C3": (3, [(0, 1), (1, 2), (0, 2)]),
    "C4": (4, [(0, 1), (1, 2), (2, 3), (3, 0)]),
    "K3+K1": (4, [(0, 1), (1, 2), (0, 2)]),
}


def part4():
    cases = fails = 0
    for _ in range(60):
        n = random.randint(3, 7)
        edges = random_graph(n, random.choice([0.4, 0.6, 0.8]))
        kappa = [random.randint(0, 2) for _ in range(n)]
        names = random.sample(sorted(HS), random.randint(1, 2))
        fam = [HS[x] for x in names]
        p = max(h[0] for h in fam)
        for induced in (True, False):
            pairs = []
            for Hn, Hedges in fam:
                for R in itertools.combinations(range(n), Hn):
                    if has_copy(Hn, Hedges, R, edges, induced):
                        Rs = frozenset(R)
                        A = frozenset(frozenset(c) for r in range(Hn) for c in itertools.combinations(R, r))
                        pairs.append((Rs, A))
            direct = {}
            for r in range(1, n + 1):
                for U in itertools.combinations(range(n), r):
                    if connected(U, edges) and not any(has_copy(Hn, He, U, edges, induced) for Hn, He in fam):
                        key = (r, sum(kappa[v] for v in U))
                        direct[key] = direct.get(key, 0) + 1
            reduced = {}
            for r in range(1, n + 1):
                for U in itertools.combinations(range(n), r):
                    if connected(U, edges) and respects(U, pairs):
                        key = (r, sum(kappa[v] for v in U))
                        reduced[key] = reduced.get(key, 0) + 1
            ok = direct == reduced
            if ok and n <= 6 and random.random() < 0.3:
                ok = via_leaves_by_size_cost(n, edges, kappa, pairs, p, 2) == direct
            cases += 1
            fails += not ok
    report("4 cor:connected-H-free (induced and subgraph)", cases, fails)


def sigma_rho_instance(n, edges, D, sig, rho, telescoping=True):
    """Variables: x_v = v, z_{v,j} = n + v*D + (j-1). Values as polynomials in j2: dict exp->int.
    Returns list of (scope, f) with f values dicts {exponent of j2: coefficient}."""
    nbrs = [[u for u in range(n) if (min(u, v), max(u, v)) in set(edges) or (u, v) in set(edges)] for v in range(n)]
    Es = {frozenset(e) for e in edges}
    nbrs = [[u for u in range(n) if frozenset((u, v)) in Es] for v in range(n)]
    cons = []
    z = lambda v, j: n + v * D + (j - 1)
    for v in range(n):
        for j in range(1, D + 1):
            for A in itertools.combinations(nbrs[v], j):
                sc = (z(v, j),) + A
                f = {}
                for a in itertools.product((0, 1), repeat=len(sc)):
                    val = 1 if (a[0] == 1 or any(b == 0 for b in a[1:])) else 0
                    f[a] = {0: val} if val else {}
                cons.append((sc, f))
        def gamma(b, a):
            if a == D + 1:
                return {}
            if b == 1:
                return {a: 1} if a in sig[v] else {}
            return {0: 1} if a in rho[v] else {}
        sc = (v,) + tuple(z(v, j) for j in range(1, D + 1))
        f = {}
        for a in itertools.product((0, 1), repeat=len(sc)):
            b, bits = a[0], a[1:]
            val = {}
            for t in range(D + 1):
                if bits == tuple([1] * t + [0] * (D - t)):
                    g1, g2 = gamma(b, t), gamma(b, t + 1)
                    val = dict(g1)
                    if telescoping:
                        for e, c in g2.items():
                            val[e] = val.get(e, 0) - c
                    val = {e: c for e, c in val.items() if c}
            f[a] = val
        cons.append((sc, f))
    return cons


def polymul(p, q):
    r = {}
    for e1, c1 in p.items():
        for e2, c2 in q.items():
            r[e1 + e2] = r.get(e1 + e2, 0) + c1 * c2
    return {e: c for e, c in r.items() if c}


def part5(telescoping=True, trials=40):
    cases = fails = 0
    for _ in range(trials):
        D = random.choice([1, 2, 3])
        n = random.randint(2, 4 if D == 3 else 5)
        edges = random_graph(n, random.choice([0.5, 0.8, 1.0]))
        kappa = [random.randint(0, 2) for _ in range(n)]
        sig = [set(x for x in range(D + 1) if random.random() < 0.6) for _ in range(n)]
        rho = [set(x for x in range(D + 1) if random.random() < 0.7) for _ in range(n)]
        cons = sigma_rho_instance(n, edges, D, sig, rho, telescoping)
        Es = {frozenset(e) for e in edges}
        Nv = n * (D + 1)
        via = {}
        for a in itertools.product((0, 1), repeat=Nv):
            U = [v for v in range(n) if a[v]]
            if not U or components(U, [(u, v) for u, v in edges if a[u] and a[v]]) != 1:
                continue
            w = {0: 1}
            for sc, f in cons:
                w = polymul(w, f[tuple(a[x] for x in sc)])
                if not w:
                    break
            for e, c in w.items():
                key = (len(U), sum(kappa[v] for v in U), e)
                via[key] = via.get(key, 0) + c
        via = {k_: c for k_, c in via.items() if c}
        direct = {}
        for r in range(1, n + 1):
            for U in itertools.combinations(range(n), r):
                if not connected(U, edges):
                    continue
                Us = set(U)
                dD = [min(sum(1 for u in Us if frozenset((u, v)) in Es), D) for v in range(n)]
                if all((dD[v] in sig[v]) if v in Us else (dD[v] in rho[v]) for v in range(n)):
                    key = (r, sum(kappa[v] for v in U), sum(dD[v] for v in U))
                    direct[key] = direct.get(key, 0) + 1
        cases += 1
        fails += via != direct
    return cases, fails


def part6():
    """CJZ Thm 4.1 pointwise identity on the formula of their Cor. 7.2."""
    cases = fails = 0
    for _ in range(25):
        D = random.choice([1, 2])
        n = random.randint(2, 3)
        edges = random_graph(n, 0.7)
        Es = {frozenset(e) for e in edges}
        nbrs = [[u for u in range(n) if frozenset((u, v)) in Es] for v in range(n)]
        sig = [set(x for x in range(D + 1) if random.random() < 0.6) for _ in range(n)]
        rho = [set(x for x in range(D + 1) if random.random() < 0.7) for _ in range(n)]
        y = lambda v, j: n + v * D + (j - 1)
        Nd = n * (D + 1)
        Bcnf = []  # base CNF: forward disjunctions and prohibition clauses
        preds = []  # list of term lists; a term is a list of literals
        for v in range(n):
            for j in range(1, D + 1):
                for A in itertools.combinations(nbrs[v], j):
                    Bcnf.append([(y(v, j), 1)] + [(w, 0) for w in A])
                terms = [[(y(v, j), 0)]] + [[(w, 1) for w in A] for A in itertools.combinations(nbrs[v], j)]
                preds.append(terms)
            for s_ in range(D + 1):
                if s_ == 0:
                    T = [(y(v, 1), 0)]
                elif s_ < D:
                    T = [(y(v, s_), 1), (y(v, s_ + 1), 0)]
                else:
                    T = [(y(v, D), 1)]
                neg = [(x, 1 - sg) for x, sg in T]
                if s_ not in sig[v]:
                    Bcnf.append([(v, 0)] + neg)
                if s_ not in rho[v]:
                    Bcnf.append([(v, 1)] + neg)
        h = len(preds)

        def holds_term(T, a):
            return all(a[x] == sg for x, sg in T)

        def Hx(a):
            return all(any(a[x] == sg for x, sg in c) for c in Bcnf) and \
                all(any(holds_term(T, a) for T in P) for P in preds)

        def count_ext(a, beta):
            cnt = 0
            for zs in itertools.product((0, 1), repeat=h - 1):
                zz = (0,) + zs + (beta,)
                if not all(any(a[x] == sg for x, sg in c) for c in Bcnf):
                    continue
                ok = True
                for j in range(1, h + 1):
                    for T in preds[j - 1]:
                        tbar = any(a[x] != sg for x, sg in T)  # the disjunction T-bar
                        if not (tbar or (not zz[j - 1]) or zz[j]):
                            ok = False
                        if not (tbar or zz[j - 1] or (not zz[j])):
                            ok = False
                    if not ok:
                        break
                cnt += ok
            return cnt

        ok = True
        for a in itertools.product((0, 1), repeat=Nd):
            if count_ext(a, 0) - count_ext(a, 1) != (1 if Hx(a) else 0):
                ok = False
                break
        cases += 1
        fails += not ok
    report("6 CJZ Thm 4.1 pointwise identity on the Cor. 7.2 formula", cases, fails)


def part7():
    """Parameter inequalities of the proof of thm:components-clauses, in integer arithmetic.

    For k in {3,...,6}, e = k-1 (the proof uses this choice for P_I and P_Pi; the
    former second choice e = k+1, for the function psi^+_k of R7-h, is gone) and values of ell
    with lambda = ceil(log(2 ell)) and lambda^{2k+2} <= ell, let s be the largest integer with
    s^{2k} lambda^{2e} <= ell and x = ell^{1/(2k)} / lambda^{e/k}.
    Checked: s >= 1 and s >= x/2; log(2s) <= lambda; (s lambda)^{k-1} <= sqrt(ell) (the bound
    on B_sigma / c_k); (s lambda)^{k-1}/sqrt(ell) <= lambda^{1-1/k}/ell^{1/(2k)} (leaf term
    against psi_k); lambda^2/sqrt(ell) <= lambda^{e/k}/ell^{1/(2k)} (hat-tau <= psi_k).
    Then, for the functions
    ell(S), lambda(S): ell(S^2) <= 2 ell(S), lambda(S^2) <= lambda(S)+1, log(S+2) >= ell(S)/2,
    and S'/sqrt(ell(S')) <= sqrt(2) S/sqrt(ell(S)) for S' <= S.
    """
    cases = fails = 0
    for k in range(3, 7):
        ells = sorted(set([2 ** e for e in range(2, 420)]
                          + [random.randint(4, 2 ** 400) for _ in range(3000)]))
        for e in (k - 1,):
            for ell in ells:
                lam = (2 * ell - 1).bit_length()  # ceil(log2(2 ell))
                if lam ** (2 * k + 2) > ell:
                    continue
                lo, hi = 0, 1
                while hi ** (2 * k) * lam ** (2 * e) <= ell:
                    hi *= 2
                while hi - lo > 1:  # largest s with s^{2k} lam^{2e} <= ell
                    mid = (lo + hi) // 2
                    if mid ** (2 * k) * lam ** (2 * e) <= ell:
                        lo = mid
                    else:
                        hi = mid
                s = lo
                ok = s >= 1
                ok &= (2 * s) ** (2 * k) * lam ** (2 * e) >= ell          # s >= x/2
                ok &= 2 * s <= 2 ** lam                                    # log(2s) <= lambda
                ok &= (s * lam) ** (2 * (k - 1)) <= ell                    # B_sigma <= c_k sqrt(ell)
                # raise to the power 2k: leaf term against psi_k
                ok &= (s * lam) ** (2 * k * (k - 1)) * ell <= lam ** (2 * (k - 1)) * ell ** k
                ok &= lam ** (4 * k) * ell <= lam ** (2 * e) * ell ** k   # hat-tau <= psi
                cases += 1
                fails += not ok
    L = lambda S: (S + 1).bit_length()          # ceil(log2(S+2))
    Lam = lambda S: (2 * L(S) - 1).bit_length()  # ceil(log2(2 ell(S)))
    for S in list(range(1, 5000)) + [random.randint(1, 10 ** 30) for _ in range(5000)]:
        ok = L(S * S) <= 2 * L(S) and Lam(S * S) <= Lam(S) + 1 and 2 * math.log2(S + 2) >= L(S)
        cases += 1
        fails += not ok
    best = (1, L(1))  # the S' <= S maximising S'^2 / ell(S')
    for S in range(1, 200000):
        if S * S * best[1] > best[0] ** 2 * L(S):
            best = (S, L(S))
        ok = best[0] ** 2 * L(S) <= 2 * S * S * best[1]
        cases += 1
        fails += not ok
    report("7 parameter inequalities", cases, fails)


def part8():
    # (a) children without the unit disjunctions: partition must fail somewhere
    bad = 0
    for _ in range(200):
        k = 3
        N = random.randint(3, 6)
        F = random_kcnf(N, k, random.randint(4, 4 * N))
        try:
            Ls = leaves(F, 2, k, mutate_units=True)
        except RuntimeError:
            continue
        for a in itertools.product((0, 1), repeat=N):
            if sum(sat(L, a) for L in Ls) != (1 if sat(F, a) else 0):
                bad += 1
                break
    # (b) g_v without telescoping
    c, f = part5(telescoping=False, trials=30)
    ok = bad > 0 and f > 0
    print(f"8 mutations: no units -> {bad} instances fail; no telescoping -> {f} of {c} fail")
    report("8 mutations detected", 1, 0 if ok else 1)


if __name__ == "__main__":
    part1()
    part2()
    part3()
    part4()
    c, f = part5(trials=120)
    report("5 cor:sigma-rho-dense (threshold bits, telescoping g_v)", c, f)
    part6()
    part7()
    part8()
    print("ALL PASS" if FAIL == 0 else f"FAILURES: {FAIL}")
    sys.exit(0 if FAIL == 0 else 1)
