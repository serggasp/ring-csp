#!/usr/bin/env python3
r"""Brute-force checks for cor:directed-width (thm:directed with wide constraints, sec:wide of
paper/main.tex).

The instances of the proof of cor:directed-width are those of the proof of thm:directed, with the
changes of the proof of cor:components-width: the constraints outside C_vee keep their scopes and
values and become wide constraints (no variable bot); the variables of X_vee (the variables of the
vertices of G_1, ..., G_t and of H and the variables of the clauses), their negations (for the
clause variables only), bot, the tops, the colour variables of every G_i and the variables
alpha_v, beta_v, gamma^-_v, gamma^+_v and the further variables of each part are the integer
variables; the other variables are auxiliary.  The padding variables with domain {0} are left out.

Random instances: 2 to 4 Boolean variables, random clauses, t = 0, 1 or 2 random simple graphs
G_i and a random directed graph H (loops allowed, the same variable possibly shared by several
vertices), and wide constraints with rational values (zeros and negative values included): some
on variables of X_vee only, an auxiliary variable z with domain {0, 1, 2} fixed to x_a + x_b by
one wide constraint and read by a second one (so it lies in two wide constraints and is
determined), and a Boolean variable outside X_vee in exactly one wide constraint.

For each instance and each property (i) to (v) of thm:directed (in (v) with a set W, W and T
possibly meeting), checked:
  A1  classification: every order constraint has only integer variables in its scope; every wide
      constraint has, besides auxiliary variables, only integer variables with domain {0, 1};
  A2  every order constraint other than a comparison is order-invariant on its domains
      (def:order-invariant: its value depends only on the order type), with values in
      {-1, 0, 1}, on at most 8 variables;
  A3  the auxiliary variables are determined (def:wide), by enumeration of X_vee;
  A4  sizes: n_0 <= 2|X_vee| + 2n + 4n_H + t + 4 integer variables, at most |X_vee| + n + n_H
      order constraints that are not comparisons, at most |C_vee| + n_H + 2m + 3m_H comparisons,
      integer domains inside {0, ..., n_0};
  A5  the partition functions, interpolated exactly on the grid of the proof of thm:directed,
      give P_Pi computed directly over all assignments (auxiliary variables included).
The step "Values 0 and 1" of the proof of thm:tandon-width, which moves the values -1 of the
order constraints into wide constraints, is tested by order_weights.py (negative values
included).

Part B: mutations that must be detected (negation constraints of the clause variables dropped;
part (i) evaluated at q = -2; a vertex variable of H moved outside X_vee, which A1 must reject;
the defining constraint of z dropped, which A3 must reject).

Run: python3 -I checks/directed_width.py   (from components/; prints PASS or FAIL)
"""
import itertools
import os
import random
import sys
from collections import defaultdict
from fractions import Fraction

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from directed_subgraphs import (ONE, components, grid, has_property, interp_at,  # noqa: E402
                                interp_coeffs, padd, partition_function,
                                reachable, same)


def const(c):
    c = Fraction(c)
    return {0: c} if c else {}


class WSpec:
    """Variables 0..nv-1 with domains doms[i]; Boolean ones have domain [0, 1].  clauses: list of
    ((var, sign), (var, sign)) on Boolean variables; wide: list of (scope, f) with f from a tuple
    of values to a Fraction; Gs: list of (n_i, edges, xg); H: (nH, arcs, xh)."""

    def __init__(self, doms, clauses, wide, Gs, H):
        self.doms, self.clauses, self.wide, self.Gs, self.H = doms, clauses, wide, Gs, H

    def xvee(self, extra=()):
        S = set()
        for (n1, edges, xg) in self.Gs:
            S |= set(xg)
        S |= set(self.H[2])
        for (l1, l2) in list(self.clauses) + list(extra):
            S |= {l1[0], l2[0]}
        return S

    def weight(self, phi):
        for (l1, l2) in self.clauses:
            if not ((phi[l1[0]] == 1) == l1[1] or (phi[l2[0]] == 1) == l2[1]):
                return Fraction(0)
        w = Fraction(1)
        for (scope, f) in self.wide:
            w *= f(tuple(phi[x] for x in scope))
            if not w:
                return w
        return w


def sep_holds(U, arcs, W, T):
    A = [(a, b) for (a, b) in arcs if a in U and b in U]
    R = set()
    for w in W:
        if w in U:
            R |= reachable(U, A, w)
    return not (R & set(T))


def direct(spec, prop, r, W, T):
    nH, arcs, xh = spec.H
    res = defaultdict(dict)
    for phi in itertools.product(*spec.doms):
        w = spec.weight(phi)
        if not w:
            continue
        U = {v for v in range(nH) if phi[xh[v]] == 1}
        ok = sep_holds(U, arcs, W, T) if prop == "separated" else has_property(prop, U, arcs, r, None, ())
        if not ok:
            continue
        ks = tuple(components({v for v in range(n1) if phi[xg[v]] == 1}, edges)
                   for (n1, edges, xg) in spec.Gs)
        res[ks] = padd(res[ks], const(w))
    return {k: v for k, v in res.items() if v}


def build(spec, prop, qs, p, q, r=None, W=(), T=(), mutate=None):
    """The instance of the proof of cor:directed-width: (doms, integer flags, comparisons, order
    constraints, wide constraints, xvee).  Constraint functions return polynomials in z."""
    dom, is_int, comps, order, wide = [], [], [], [], []

    def var(d, integer=True):
        dom.append(list(d))
        is_int.append(integer)
        return len(dom) - 1

    extra = []
    if prop == "separated":
        xh = spec.H[2]
        extra = [((xh[v], False), (xh[v], False)) for v in W if v in T]
    Xv = spec.xvee(extra)
    if mutate == "vertex-aux":
        Xv = Xv - {spec.H[2][0]}
    clause_vars = {l[0] for cl in list(spec.clauses) + extra for l in cl}
    X = [var(spec.doms[i], i in Xv) for i in range(len(spec.doms))]
    Xbar = {i: var([0, 1]) for i in sorted(clause_vars)}
    bot = var([0])
    for (scope, f) in spec.wide:                         # wide constraints, no bot
        wide.append(([X[x] for x in scope], (lambda f: lambda vals: const(f(vals)))(f)))
    if mutate != "no-negation":
        for i in sorted(clause_vars):
            order.append(([X[i], Xbar[i]], lambda vals: ONE if vals[0] != vals[1] else {}))
    for (l1, l2) in list(spec.clauses) + extra:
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
            order.append(([X[xg[v]], bot, top1, sm[v], sp[v]], fv))
        for (u, v) in edges:
            comps.append((sm[u], sp[v], False))
            comps.append((sm[v], sp[u], False))
    nH, arcs, xh = spec.H
    topH = var([q + 1])
    cyc = prop in ("cyclic", "strong")
    if cyc:
        topp = var([p + 1])
    pins = {}
    if prop == "rooted":
        pins[r] = var([q])
    elif prop == "separated":
        topW, iota = var([q]), var([1])
        for v in W:
            pins[v] = topW
        for v in T:
            if v not in W:
                pins[v] = iota
    al, be, smH, spH = [], [], [], []
    for _ in range(nH):
        al.append(var(range(1, q + 2)))
        be.append(var(range(0, q + 1)))
        if cyc:
            smH.append(var(range(0, p + 1)))
            spH.append(var(range(1, p + 2)))
    for (u, v) in arcs:
        comps.append((be[u], al[v], prop == "acyclic"))
    if cyc:
        for v in range(nH):
            def fv(vals):
                xv, b, tH, tp, a, bb, c, d = vals
                if b < xv:
                    return ONE if (a == bb and c == d) else {}
                return ONE if (a == tH and bb == b and c == b and d == tp) else {}
            order.append(([X[xh[v]], bot, topH, topp, al[v], be[v], smH[v], spH[v]], fv))
        for (u, v) in arcs:
            comps.append((smH[u], spH[v], False))
            comps.append((smH[v], spH[u], False))
    elif prop == "acyclic":
        for v in range(nH):
            def fv(vals):
                xv, b, tH, a, bb = vals
                if b < xv:
                    return {0: Fraction(-1)} if a == bb else {}
                return ONE if (a == tH and bb == b) else {}
            order.append(([X[xh[v]], bot, topH, al[v], be[v]], fv))
    else:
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
                order.append(([X[xh[v]], bot, topH, al[v], be[v], pins[v]], fv))
            else:
                def fv(vals):
                    xv, b, tH, a, bb = vals
                    if b < xv:
                        return ONE if a == bb else {}
                    return ONE if (a == tH and bb == b) else {}
                order.append(([X[xh[v]], bot, topH, al[v], be[v]], fv))
    return dom, is_int, comps, order, wide, Xv, len(spec.clauses) + len(extra)


def order_type(vals):
    return tuple((vals[i] < vals[j]) for i in range(len(vals)) for j in range(len(vals)))


def structural(spec, inst):
    """A1 to A4 for one built instance; returns True if all hold."""
    dom, is_int, comps, order, wide, Xv, ncl = inst
    ok = True
    for (scope, f) in order:                                         # A1, A2
        ok &= all(is_int[x] for x in scope) and len(scope) <= 8
        seen = {}
        for vals in itertools.product(*[dom[x] for x in scope]):
            v = f(vals)
            c = v.get(0, Fraction(0)) if v else Fraction(0)
            ok &= c in (-1, 0, 1)
            o = order_type(vals)
            if o in seen and seen[o] != c:
                return False
            seen[o] = c
    for (i, j, s) in comps:
        ok &= is_int[i] and is_int[j]
    for (scope, f) in wide:
        ok &= all((not is_int[x]) or dom[x] == [0, 1] for x in scope)
    ok &= determined(dom, is_int, wide)                               # A3
    n = sum(g[0] for g in spec.Gs)
    m = sum(len(g[1]) for g in spec.Gs)
    nH, arcs = spec.H[0], spec.H[1]
    n0 = sum(is_int)                                                  # A4
    ok &= n0 <= 2 * len(Xv) + 2 * n + 4 * nH + len(spec.Gs) + 4
    ok &= len(order) <= len(Xv) + n + nH
    ok &= len(comps) <= ncl + 2 * m + 3 * len(arcs)
    ok &= ncl <= len(spec.clauses) + nH
    ok &= all(max(dom[x]) <= n0 for x in range(len(dom)) if is_int[x])
    return ok


def determined(dom, is_int, wide):
    """def:wide: for every assignment of the integer variables in wide constraints, the
    extensions at which every wide constraint is nonzero agree on every auxiliary variable that
    lies in at least two wide constraints."""
    ints = sorted({x for (scope, f) in wide for x in scope if is_int[x]})
    auxs = sorted({x for (scope, f) in wide for x in scope if not is_int[x]})
    count = defaultdict(int)
    for (scope, f) in wide:
        for x in set(scope):
            count[x] += 1
    shared = [x for x in auxs if count[x] >= 2]
    for a in itertools.product(*[dom[x] for x in ints]):
        val = dict(zip(ints, a))
        restr = set()
        for b in itertools.product(*[dom[x] for x in auxs]):
            val.update(zip(auxs, b))
            if all(f(tuple(val[x] for x in scope)) for (scope, f) in wide):
                restr.add(tuple(val[x] for x in shared))
        if len(restr) > 1:
            return False
    return True


def Z(inst):
    dom, is_int, comps, order, wide = inst[:5]
    return partition_function(dom, comps, order + wide)


def via_proof(spec, prop, r, W, T, mutate=None, struct=None):
    nH = spec.H[0]
    sh = 1 if mutate == "shift" else 0
    sizes = [g[0] for g in spec.Gs]
    vals = {}

    def z(qs, p, q, **kw):
        inst = build(spec, prop, qs, p, q, mutate=mutate, **kw)
        if struct is not None:
            struct.append(structural(spec, inst))
        return Z(inst)

    for qs in grid(sizes):
        if prop == "acyclic":
            xs = list(range(0, nH + 1))
            vals[qs] = interp_at(xs, [z(qs, None, q) for q in xs], -1 - sh)
        elif prop in ("cyclic", "strong"):
            ps = list(range(0, nH + 1))
            at_p = [interp_at(ps, [z(qs, p, q) for q in ps], -1) for p in ps]
            if prop == "cyclic":
                vals[qs] = interp_at(ps, at_p, -1)
            else:
                c = interp_coeffs(ps, at_p)
                vals[qs] = {e: -v for e, v in c[1].items()} if len(c) > 1 else {}
        elif prop == "rooted":
            xs = list(range(1, nH + 1))
            vals[qs] = interp_at(xs, [z(qs, None, q, r=r) for q in xs], 0)
        else:
            xs = list(range(2, nH + 3))
            vals[qs] = interp_at(xs, [z(qs, None, q, W=W, T=T) for q in xs], 1)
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


def rational(rng):
    return Fraction(rng.choice([0, 1, 1, 2, -1, 3, -2]), rng.choice([1, 1, 2, 3]))


def random_table(rng, doms):
    tb = {vals: rational(rng) for vals in itertools.product(*doms)}
    return lambda vals: tb[vals]


def random_spec(rng, t, mutate=None):
    nb = rng.randint(2, 4)
    doms = [[0, 1] for _ in range(nb)]
    clauses = [((rng.randrange(nb), rng.random() < 0.5), (rng.randrange(nb), rng.random() < 0.5))
               for _ in range(rng.randint(0, 2))]
    Gs = []
    for _ in range(t):
        n1 = rng.randint(1, 2) if t == 1 else 1 + (rng.random() < 0.3)
        edges = [(0, 1)] if n1 == 2 and rng.random() < 0.7 else []
        Gs.append((n1, edges, [rng.randrange(nb) for _ in range(n1)]))
    nH = rng.randint(1, 3) if t < 2 else rng.randint(1, 2)
    arcs = [(u, v) for u in range(nH) for v in range(nH) if rng.random() < 0.45]
    xh = [rng.randrange(nb) for _ in range(nH)]
    spec = WSpec(doms, clauses, [], Gs, (nH, arcs, xh))
    Xv = sorted(spec.xvee())
    wide = []
    for _ in range(rng.randint(0, 2)):                 # wide constraints on X_vee
        scope = rng.sample(Xv, rng.randint(1, min(3, len(Xv))))
        wide.append((scope, random_table(rng, [[0, 1]] * len(scope))))
    if rng.random() < 0.7:                             # z = x_a + x_b, read by a second constraint
        zv = len(doms)
        doms.append([0, 1, 2])
        a, b = rng.choice(Xv), rng.choice(Xv)
        if mutate != "undetermined":
            wide.append(([zv, a, b], lambda vals: Fraction(1) if vals[0] == vals[1] + vals[2] else Fraction(0)))
        c = rng.choice(Xv)
        wide.append(([zv, c], random_table(rng, [[0, 1, 2], [0, 1]])))
        if mutate == "undetermined":
            wide.append(([zv], lambda vals: Fraction(1)))
    elif mutate == "undetermined":
        zv = len(doms)
        doms.append([0, 1, 2])
        wide.append(([zv, rng.choice(Xv)], lambda vals: Fraction(1)))
        wide.append(([zv], lambda vals: Fraction(1)))
    if rng.random() < 0.6:                             # a Boolean outside X_vee, one constraint
        wv = len(doms)
        doms.append([0, 1])
        wide.append(([wv, rng.choice(Xv)], random_table(rng, [[0, 1], [0, 1]])))
    spec.wide = wide
    return spec


def check(rng, prop, t, mutate=None):
    spec = random_spec(rng, t, mutate if mutate == "undetermined" else None)
    nH = spec.H[0]
    r = rng.randrange(nH)
    W = [v for v in range(nH) if rng.random() < 0.4]
    T = [v for v in range(nH) if rng.random() < 0.4]
    struct = []
    got = via_proof(spec, prop, r, W, T, mutate, struct)
    return all(struct) and same(direct(spec, prop, r, W, T), got)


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
        for t, trials in ((0, 40), (1, 40), (2, 12)):
            report(f"A cor:directed-width ({prop}), t={t}",
                   [check(rng, prop, t) for _ in range(trials)])
    report("B mutation: negations of clause variables dropped",
           [check(rng, "rooted", 1, "no-negation") for _ in range(30)], expect=False)
    report("B mutation: part (i) evaluated at q=-2",
           [check(rng, "acyclic", 1, "shift") for _ in range(20)], expect=False)
    report("B mutation: a vertex variable of H outside X_vee",
           [check(rng, "acyclic", 0, "vertex-aux") for _ in range(20)], expect=False)
    report("B mutation: z not determined",
           [check(rng, "acyclic", 0, "undetermined") for _ in range(20)], expect=False)
    print("PASS" if not failures else "FAIL: " + "; ".join(failures))
    return 0 if not failures else 1


if __name__ == "__main__":
    sys.exit(main())
