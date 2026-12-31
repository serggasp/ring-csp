r"""Brute-force checks for thm:directed and cor:directed-counts (selected directed subgraphs,
sec:orders).

Part A (thm:directed) builds, for a random instance I of Ring CSP with Boolean variables (random
clauses, random further constraints with rational values, zeros and negative values included,
constraints shared between vertices), t = 0, 1 or 2 random simple graphs G_i and a random directed
graph H (loops and a parallel arc allowed, the same variable possibly shared by several vertices),
the instances of the proof literally: the variables of I and their negations, bot, the colour
variables of every G_i, top_H, alpha_v, beta_v and the further variables of each part, with the
constraints and comparisons of the proof.  The S padding variables with domain {0} lie in no
constraint and are left out.  Partition functions are evaluated by exhaustive search, interpolated
exactly over the rationals on the grid of the proof, and compared with P_Pi computed directly over
the assignments of I, for all five properties (in part (v) also with s in T).

Part B (cor:directed-counts) applies the same construction to the instances of the proof of the
corollary (vertex costs recorded as exponents of z; the corollary interpolates in j_1, j_4 instead,
which gives the same coefficients) and compares with direct counts of vertex cuts, connected and
independent directed feedback vertex sets and acyclic k-colourings.

Part C: mutations that must be detected (evaluation points moved by one; strict comparisons replaced
by weak ones in part (i)).

Run: python3 checks/directed_subgraphs.py   (about two minutes; prints PASS or FAIL at the end)
"""
import random
import sys
from collections import defaultdict
from fractions import Fraction

# ---------------------------------------------------------------- polynomials in z: dict exp -> coeff


def padd(a, b):
    r = defaultdict(Fraction, a)
    for k, v in b.items():
        r[k] += v
    return {k: v for k, v in r.items() if v}


def pmul(a, b):
    r = defaultdict(Fraction)
    for i, x in a.items():
        for j, y in b.items():
            r[i + j] += x * y
    return {k: v for k, v in r.items() if v}


ONE = {0: Fraction(1)}


def partition_function(domains, comparisons, further):
    """domains: list of lists of integers; comparisons: (i, j, strict) for a_i < a_j or a_i <= a_j;
    further: (scope, f) with f(tuple of values) a polynomial in z, or {} for the value 0."""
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


# ---------------------------------------------------------------- interpolation over Q[z]


def interp_coeffs(xs, ys):
    """Coefficients (list of polynomials in z, index = power) of the polynomial of degree
    < len(xs) through the points (xs[i], ys[i])."""
    d = len(xs)
    coeffs = [defaultdict(Fraction) for _ in range(d)]
    for i, xi in enumerate(xs):
        basis, den = [Fraction(1)], Fraction(1)
        for j, xj in enumerate(xs):
            if j == i:
                continue
            den *= xi - xj
            new = [Fraction(0)] * (len(basis) + 1)
            for k, b in enumerate(basis):
                new[k + 1] += b
                new[k] -= xj * b
            basis = new
        for k, b in enumerate(basis):
            if b:
                for e, v in ys[i].items():
                    coeffs[k][e] += b / den * v
    return [{e: v for e, v in c.items() if v} for c in coeffs]


def interp_at(xs, ys, x0):
    res = {}
    for k, c in enumerate(interp_coeffs(xs, ys)):
        res = padd(res, {e: v * Fraction(x0) ** k for e, v in c.items()})
    return res


# ---------------------------------------------------------------- graph tests


def reachable(U, arcs, s):
    seen, stack = {s}, [s]
    while stack:
        u = stack.pop()
        for (a, b) in arcs:
            if a == u and a in U and b in U and b not in seen:
                seen.add(b)
                stack.append(b)
    return seen


def is_acyclic(U, arcs):
    A = [(a, b) for (a, b) in arcs if a in U and b in U]
    rest = set(U)
    while rest:
        src = [v for v in rest if not any(b == v and a in rest for (a, b) in A)]
        if not src:
            return False
        rest -= set(src)
    return True


def components(U, edges):
    und = [(a, b) for (a, b) in edges] + [(b, a) for (a, b) in edges]
    seen, k = set(), 0
    for v in U:
        if v not in seen:
            k += 1
            seen |= reachable(U, und, v)
    return k


# ---------------------------------------------------------------- the instance I and the graphs


class Spec:
    """nx Boolean variables 0..nx-1; clauses: list of ((var, sign), (var, sign)), sign True for a
    positive literal; further: list of (scope, f), f from a tuple of 0/1 values to a polynomial in z
    ({} for 0); Gs: list of (n_i, edges, xg) with xg[v] the variable of vertex v; H: (nH, arcs, xh)."""

    def __init__(self, nx, clauses, further, Gs, H):
        self.nx, self.clauses, self.further, self.Gs, self.H = nx, clauses, further, Gs, H

    def weight(self, phi):
        for (l1, l2) in self.clauses:
            if not ((phi[l1[0]] == 1) == l1[1] or (phi[l2[0]] == 1) == l2[1]):
                return {}
        w = ONE
        for (scope, f) in self.further:
            v = f(tuple(phi[x] for x in scope))
            if not v:
                return {}
            w = pmul(w, v)
        return w


def has_property(prop, U, arcs, r, s, T):
    A = [(a, b) for (a, b) in arcs if a in U and b in U]
    if prop == "acyclic":
        return is_acyclic(U, arcs)
    if prop == "cyclic":
        return all(a in reachable(U, A, b) for (a, b) in A)
    if prop == "strong":
        return bool(U) and all(reachable(U, A, v) == U for v in U)
    if prop == "rooted":
        return r in U and reachable(U, A, r) == U
    if prop == "separated":
        R = reachable(U, A, s) if s in U else set()
        return not (R & set(T))
    raise ValueError(prop)


def direct(spec, prop, r=None, s=None, T=()):
    """P_Pi as a dict: tuple (k_1, ..., k_t) -> polynomial in z."""
    nH, arcs, xh = spec.H
    res = defaultdict(dict)
    for bits in range(1 << spec.nx):
        phi = [bits >> i & 1 for i in range(spec.nx)]
        w = spec.weight(phi)
        if not w:
            continue
        U = {v for v in range(nH) if phi[xh[v]] == 1}
        if not has_property(prop, U, arcs, r, s, T):
            continue
        ks = tuple(components({v for v in range(n1) if phi[xg[v]] == 1}, edges)
                   for (n1, edges, xg) in spec.Gs)
        res[ks] = padd(res[ks], w)
    return {k: v for k, v in res.items() if v}


def instance(spec, prop, qs, p, q, r=None, s=None, T=(), extra_clause=None, mutate=None):
    """Partition function of the instance of the proof of thm:directed."""
    dom, comps, further = [], [], []

    def var(d):
        dom.append(list(d))
        return len(dom) - 1

    X = [var([0, 1]) for _ in range(spec.nx)]
    Xbar = [var([0, 1]) for _ in range(spec.nx)]
    bot = var([0])
    for (scope, f) in spec.further:                      # (i) of thm:components
        further.append(([X[x] for x in scope] + [bot], (lambda f: lambda vals: f(vals[:-1]))(f)))
    for i in range(spec.nx):                             # (ii) negations
        further.append(([X[i], Xbar[i]], lambda vals: ONE if vals[0] != vals[1] else {}))
    for (l1, l2) in list(spec.clauses) + ([extra_clause] if extra_clause else []):   # (iii)
        neg1 = Xbar[l1[0]] if l1[1] else X[l1[0]]
        lit2 = X[l2[0]] if l2[1] else Xbar[l2[0]]
        comps.append((neg1, lit2, False))
    for (n1, edges, xg), q1 in zip(spec.Gs, qs):         # prop:several-graphs, (iv) and (v)
        top1 = var([q1 + 1])
        sm, sp = [], []
        for _ in range(n1):                              # each vertex's pair consecutively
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
    # the common part; the variables of a vertex are consecutive, so that the exhaustive search
    # meets the constraint of the vertex as soon as they are assigned
    topH = var([q + 1])
    cyc = prop in ("cyclic", "strong")
    if cyc:
        topp = var([p + 1])
    pins = {}
    if prop == "rooted":
        pins[r] = var([q])
    elif prop == "separated":
        tops, iota = var([q]), var([1])
        pins[s] = tops
        for v in T:
            pins[v] = iota
    al, be, smH, spH = [], [], [], []
    for _ in range(nH):
        al.append(var(range(1, q + 2)))
        be.append(var(range(0, q + 1)))
        if cyc:
            smH.append(var(range(0, p + 1)))
            spH.append(var(range(1, p + 2)))
    strict = prop == "acyclic" and mutate != "weak"
    for (u, v) in arcs:
        comps.append((be[u], al[v], strict))
    if cyc:
        for v in range(nH):
            def fv(vals):
                xv, b, tH, tp, a, bb, c, d = vals
                if b < xv:
                    return ONE if (a == bb and c == d) else {}
                return ONE if (a == tH and bb == b and c == b and d == tp) else {}
            further.append(([X[xh[v]], bot, topH, topp, al[v], be[v], smH[v], spH[v]], fv))
        for (u, v) in arcs:
            comps.append((smH[u], spH[v], False))
            comps.append((smH[v], spH[u], False))
        return partition_function(dom, comps, further)
    if prop == "acyclic":
        for v in range(nH):
            def fv(vals):
                xv, b, tH, a, bb = vals
                if b < xv:
                    return {0: Fraction(-1)} if a == bb else {}
                return ONE if (a == tH and bb == b) else {}
            further.append(([X[xh[v]], bot, topH, al[v], be[v]], fv))
        return partition_function(dom, comps, further)
    for v in range(nH):
        if v in pins:
            if prop == "rooted":
                def fv(vals):
                    xv, b, tH, a, bb, pi = vals
                    return ONE if (b < xv and a == bb == pi) else {}
            else:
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


def grid(sizes):
    pts = [()]
    for n1 in sizes:
        pts = [pt + (q1,) for pt in pts for q1 in range(1, n1 + 2)]
    return pts


def via_proof(spec, prop, r=None, s=None, T=(), mutate=None):
    """P_Pi as a dict (k_1, ..., k_t) -> polynomial in z, from the instances of the proof."""
    nH = spec.H[0]
    sh = 1 if mutate == "shift" else 0
    sizes = [g[0] for g in spec.Gs]
    vals = {}
    for qs in grid(sizes):
        if prop == "acyclic":
            xs = list(range(0, nH + 1))
            ys = [instance(spec, prop, qs, None, q, mutate=mutate) for q in xs]
            vals[qs] = interp_at(xs, ys, -1 - sh)
        elif prop in ("cyclic", "strong"):
            ps = list(range(0, nH + 1))
            at_p = [interp_at(ps, [instance(spec, prop, qs, p, q) for q in ps], -1 - sh)
                    for p in ps]
            if prop == "cyclic":
                vals[qs] = interp_at(ps, at_p, -1)
            else:
                c = interp_coeffs(ps, at_p)
                vals[qs] = {e: -v for e, v in c[1].items()} if len(c) > 1 else {}
        elif prop == "rooted":
            xs = list(range(1, nH + 1))
            ys = [instance(spec, prop, qs, None, q, r=r) for q in xs]
            vals[qs] = interp_at(xs, ys, 0 + sh)
        else:
            cl = ((spec.H[2][s], False), (spec.H[2][s], False)) if s in T else None
            T2 = [v for v in T if v != s]
            xs = list(range(2, nH + 3))
            ys = [instance(spec, prop, qs, None, q, s=s, T=T2, extra_clause=cl) for q in xs]
            vals[qs] = interp_at(xs, ys, 1 + sh)
    # interpolate in y_1, ..., y_t, one variable at a time
    table = {qs: {(): v} for qs, v in vals.items()}        # qs -> {exponent tuple so far: poly}
    for i in reversed(range(len(sizes))):
        new = defaultdict(dict)
        prefixes = sorted({qs[:i] for qs in table})
        for pre in prefixes:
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


def same(a, b):
    keys = set(a) | set(b)
    return all({e: v for e, v in a.get(k, {}).items() if v} == {e: v for e, v in b.get(k, {}).items() if v}
               for k in keys)


# ---------------------------------------------------------------- random instances


def random_spec(rng, t):
    nx = rng.randint(1, 4)
    clauses = [((rng.randrange(nx), rng.random() < 0.5), (rng.randrange(nx), rng.random() < 0.5))
               for _ in range(rng.randint(0, 2))]
    further = []
    for _ in range(rng.randint(0, 2)):
        scope = rng.sample(range(nx), rng.randint(1, min(2, nx)))
        table = {}
        for bits in range(1 << len(scope)):
            c = Fraction(rng.choice([0, 1, 1, 2, -1, 3]), rng.choice([1, 1, 2]))
            table[tuple(bits >> i & 1 for i in range(len(scope)))] = {0: c} if c else {}
        further.append((scope, (lambda tb: lambda vals: tb[vals])(table)))
    Gs = []
    for _ in range(t):
        n1 = rng.randint(1, 2) if t == 1 else 1 + (rng.random() < 0.3)
        edges = [(0, 1)] if n1 == 2 and rng.random() < 0.7 else []
        Gs.append((n1, edges, [rng.randrange(nx) for _ in range(n1)]))
    nH = rng.randint(1, 4) if t < 2 else rng.randint(1, 3)
    arcs = [(u, v) for u in range(nH) for v in range(nH) if rng.random() < 0.45]
    if arcs and rng.random() < 0.3:
        arcs.append(rng.choice(arcs))
    xh = [rng.randrange(nx) for _ in range(nH)]
    return Spec(nx, clauses, further, Gs, (nH, arcs, xh))


def check_theorem(rng, prop, t, mutate=None):
    spec = random_spec(rng, t)
    nH = spec.H[0]
    r, s = rng.randrange(nH), rng.randrange(nH)
    T = [v for v in range(nH) if rng.random() < 0.4]
    return same(direct(spec, prop, r, s, T), via_proof(spec, prop, r, s, T, mutate))


# ---------------------------------------------------------------- cor:directed-counts


def cost(K, kappa):
    return {K + kappa: Fraction(1)}


def complement_clauses(n):
    cl = []
    for v in range(n):
        cl.append(((v, True), (n + v, True)))
        cl.append(((v, False), (n + v, False)))
    return cl


def check_cor_cuts(rng, mutate=None):
    n = rng.randint(2, 4)
    arcs = [(u, v) for u in range(n) for v in range(n) if u != v and rng.random() < 0.4]
    s, s2 = rng.sample(range(n), 2)
    kappa = [rng.randint(0, 2) for _ in range(n)]
    K = sum(kappa) + 1
    clauses = complement_clauses(n) + [((s, True), (s, True)), ((s2, True), (s2, True))]
    further = [([n + v], (lambda v: lambda vals: cost(K, kappa[v]) if vals[0] else ONE)(v))
               for v in range(n)]
    spec = Spec(2 * n, clauses, further, [], (n, arcs, list(range(n))))
    got = via_proof(spec, "separated", s=s, T=[s2], mutate=mutate).get((), {})
    want = {}
    for bits in range(1 << n):
        Y = {v for v in range(n) if bits >> v & 1}
        if s in Y or s2 in Y:
            continue
        U = set(range(n)) - Y
        if s2 not in reachable(U, arcs, s):
            want = padd(want, {K * len(Y) + sum(kappa[v] for v in Y): Fraction(1)})
    return got == want


def check_cor_dfvs(rng, kind, mutate=None):
    n = rng.randint(1, 3)
    arcs = [(u, v) for u in range(n) for v in range(n) if rng.random() < 0.4]
    kappa = [rng.randint(0, 2) for _ in range(n)]
    K = sum(kappa) + 1
    edges = sorted({(min(a, b), max(a, b)) for (a, b) in arcs if a != b})
    clauses = complement_clauses(n)
    Gs = []
    if kind == "connected":
        Gs = [(n, edges, [n + v for v in range(n)])]
    else:
        clauses += [((n + u, False), (n + v, False)) for (u, v) in edges]
    further = [([n + v], (lambda v: lambda vals: cost(K, kappa[v]) if vals[0] else ONE)(v))
               for v in range(n)]
    spec = Spec(2 * n, clauses, further, Gs, (n, arcs, list(range(n))))
    res = via_proof(spec, "acyclic", mutate=mutate)
    got = res.get((1,), {}) if kind == "connected" else res.get((), {})
    want = {}
    for bits in range(1 << n):
        Y = {v for v in range(n) if bits >> v & 1}
        if not is_acyclic(set(range(n)) - Y, arcs):
            continue
        if kind == "connected" and components(Y, edges) != 1:
            continue
        if kind == "independent" and any(u in Y and v in Y for (u, v) in edges):
            continue
        want = padd(want, {K * len(Y) + sum(kappa[v] for v in Y): Fraction(1)})
    return got == want


def check_cor_colourings(rng, mutate=None):
    n = rng.randint(1, 3)
    k = rng.randint(1, 2)
    arcs = [(u, v) for u in range(n) for v in range(n) if rng.random() < 0.45]
    arcsH = [(i * n + a, i * n + b) for i in range(k) for (a, b) in arcs]
    further = [([i * n + v for i in range(k)], lambda vals: ONE if sum(vals) == 1 else {})
               for v in range(n)]
    spec = Spec(k * n, [], further, [], (k * n, arcsH, list(range(k * n))))
    got = via_proof(spec, "acyclic", mutate=mutate).get((), {})
    count = 0
    for code in range(k ** n):
        chi = [(code // k ** v) % k for v in range(n)]
        if all(is_acyclic({v for v in range(n) if chi[v] == i}, arcs) for i in range(k)):
            count += 1
    return got == ({0: Fraction(count)} if count else {})


# ---------------------------------------------------------------- main


def main():
    rng = random.Random(int(sys.argv[1]) if len(sys.argv) > 1 else 20261228)
    failures = []

    def report(name, results, expect=True):
        bad = sum(1 for x in results if x != expect)
        print(f"{name}: {len(results)} cases, {bad} {'failures' if expect else 'undetected'}",
              flush=True)
        if (bad > 0) if expect else (bad == len(results)):
            failures.append(name)

    for prop in ("acyclic", "cyclic", "strong", "rooted", "separated"):
        for t, trials in ((0, 100), (1, 100), (2, 30)):
            report(f"A thm:directed ({prop}), t={t}",
                   [check_theorem(rng, prop, t) for _ in range(trials)])
    report("B cor:directed-counts (i), vertex cuts", [check_cor_cuts(rng) for _ in range(60)])
    report("B cor:directed-counts (ii), connected DFVS",
           [check_cor_dfvs(rng, "connected") for _ in range(60)])
    report("B cor:directed-counts (ii), independent DFVS",
           [check_cor_dfvs(rng, "independent") for _ in range(60)])
    report("B cor:directed-counts (iii), acyclic colourings",
           [check_cor_colourings(rng) for _ in range(60)])
    # Part C: mutations; a mutation is detected if some case fails
    report("C mutation: part (i) evaluated at q=-2",
           [check_theorem(rng, "acyclic", 1, "shift") for _ in range(30)], expect=False)
    report("C mutation: part (i) with weak comparisons",
           [check_cor_dfvs(rng, "independent", "weak") for _ in range(30)], expect=False)
    report("C mutation: part (v) evaluated at q=2", [check_cor_cuts(rng, "shift") for _ in range(30)],
           expect=False)
    report("C mutation: part (iii) evaluated at q=-2",
           [check_theorem(rng, "strong", 0, "shift") for _ in range(30)], expect=False)
    print("PASS" if not failures else "FAIL: " + "; ".join(failures))
    return 0 if not failures else 1


if __name__ == "__main__":
    sys.exit(main())
