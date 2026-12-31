#!/usr/bin/env python3
r"""Brute-force checks for cor:modes (mode selections with conditional precedences, sec:directed of
paper/main.tex).

Part A (the chain variables).  For every k <= 7 and every assignment of x_1, ..., x_k with at most
one 1, the clauses x_j -> y_j, y_{j-1} -> y_j, y_1 -> x_1, y_k and the constraints
y_j -> (y_{j-1} or x_j) of the proof have exactly one solution y if some x_j = 1, and none
otherwise.

Part B (the corollary).  Random instances: 1 to 4 events with 1 to 3 modes each (N <= 6 pairs),
0 or 1 bits, random precedences (loops and opposite pairs included), up to two restrictions with
rational values (zeros and negative values included) on at most two of the indicators and bits, up
to one clause, and costs in {0, 1, 2} recorded as exponents of z.  The instance of the proof
(variables x_{e,mu}, bits, chain variables y_{e,j}, its clauses and constraints, the directed
graph H on the pairs) is passed to the literal instances of the proof of thm:directed (i) built by
directed_subgraphs.py (same folder): their partition functions F(q) for q = 0, ..., N are
interpolated to q = -1 for (a), and the binomial inversion
E_n = sum_i (-1)^(n-i) binom(n, i) F(i) gives (b) as (-1)^n E_n.  Both are compared, as
polynomials in z, with direct sums over the selections: (a) over the selections with a compatible
linear order, (b) weighted by the number of compatible linear orders (all permutations of E
tested).  It also asserts E_j = 0 for n < j <= N.

Part C: mutations that must be detected ((b) read as (-1)^n E_{n-1}; the chain constraint
y_j -> (y_{j-1} or x_j) dropped).

Run: python3 -I checks/modes.py   (about a minute; prints PASS or FAIL at the end)
"""
import itertools
import os
import random
import sys
from fractions import Fraction
from math import comb

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from directed_subgraphs import ONE, Spec, instance, interp_at, padd  # noqa: E402


def part_a():
    cases = bad = 0
    for k in range(1, 8):
        for i in range(0, k + 1):                       # i = 0: all x zero; else x_i = 1
            x = [1 if j + 1 == i else 0 for j in range(k)]
            sols = 0
            for y in itertools.product((0, 1), repeat=k):
                ok = all(not x[j] or y[j] for j in range(k))
                ok = ok and all(not y[j - 1] or y[j] for j in range(1, k))
                ok = ok and (not y[0] or x[0]) and y[k - 1] == 1
                ok = ok and all(not y[j] or y[j - 1] or x[j] for j in range(1, k))
                sols += ok
            cases += 1
            if sols != (1 if i else 0):
                bad += 1
    return cases, bad


def random_instance(rng):
    while True:
        n = rng.randint(1, 4)
        modes = [rng.randint(1, 3) for _ in range(n)]
        if sum(modes) <= 6:
            break
    pairs = [(e, mu) for e in range(n) for mu in range(modes[e])]
    N = len(pairs)
    b = rng.randint(0, 1)
    prec = {(p1, p2) for p1 in range(N) for p2 in range(N) if rng.random() < 0.3}
    restr = []
    for _ in range(rng.randint(0, 2)):
        scope = rng.sample(range(N + b), rng.randint(1, min(2, N + b)))   # indicators, then bits
        table = {}
        for bits in itertools.product((0, 1), repeat=len(scope)):
            c = Fraction(rng.choice([0, 1, 1, 2, -1, 3]), rng.choice([1, 2]))
            table[bits] = c
        restr.append((scope, table))
    clauses = []
    if rng.random() < 0.4:
        clauses.append(((rng.randrange(N + b), rng.random() < 0.5),
                        (rng.randrange(N + b), rng.random() < 0.5)))
    kappa = [rng.randint(0, 2) for _ in range(N)]
    return n, modes, pairs, b, sorted(prec), restr, clauses, kappa


def build_spec(inst, mutate=None):
    n, modes, pairs, b, prec, restr, clauses0, kappa = inst
    N = len(pairs)
    # variables: x_0..x_{N-1}, bits N..N+b-1, chain y N+b..N+b+N-1 (y of pair index)
    clauses = list(clauses0)
    further = []
    for e in range(n):
        idx = [i for i, (e2, _) in enumerate(pairs) if e2 == e]
        ys = [N + b + i for i in idx]
        for i1, i2 in itertools.combinations(idx, 2):
            clauses.append(((i1, False), (i2, False)))
        for j, i in enumerate(idx):
            clauses.append(((i, False), (ys[j], True)))
            if j >= 1:
                clauses.append(((ys[j - 1], False), (ys[j], True)))
                if mutate != "chain":
                    further.append(([ys[j - 1], ys[j], i],
                                    lambda v: {} if (v[1] == 1 and v[0] == 0 and v[2] == 0) else ONE))
        clauses.append(((ys[0], False), (idx[0], True)))
        clauses.append(((ys[-1], True), (ys[-1], True)))
    for (scope, table) in restr:
        further.append((list(scope), (lambda tb: lambda v: {0: tb[v]} if tb[v] else {})(table)))
    for i in range(N):
        further.append(([i], (lambda c: lambda v: {c: Fraction(1)} if v[0] else ONE)(kappa[i])))
    return Spec(2 * N + b, clauses, further, [], (N, list(prec), list(range(N))))


def direct(inst):
    n, modes, pairs, b, prec, restr, clauses, kappa = inst
    N = len(pairs)
    a_sum, b_sum = {}, {}
    for sel in itertools.product(*[range(k) for k in modes]):
        for bits in itertools.product((0, 1), repeat=b):
            ind = [1 if sel[e] == mu else 0 for (e, mu) in pairs] + list(bits)
            if any(not ((ind[l1[0]] == 1) == l1[1] or (ind[l2[0]] == 1) == l2[1])
                   for (l1, l2) in clauses):
                continue
            w = Fraction(1)
            for (scope, table) in restr:
                w *= table[tuple(ind[x] for x in scope)]
            if w == 0:
                continue
            cost = sum(kappa[i] for i in range(N) if ind[i])
            active = [(pairs[p1][0], pairs[p2][0]) for (p1, p2) in prec if ind[p1] and ind[p2]]
            orders = sum(1 for perm in itertools.permutations(range(n))
                         if all(perm.index(e1) < perm.index(e2) for (e1, e2) in active))
            if orders:
                a_sum = padd(a_sum, {cost: w})
                b_sum = padd(b_sum, {cost: w * orders})
    return a_sum, b_sum


def via_proof(inst, mutate=None):
    n, N = inst[0], len(inst[2])
    spec = build_spec(inst, mutate)
    xs = list(range(0, N + 1))
    F = [instance(spec, "acyclic", (), None, q) for q in xs]
    a_val = interp_at(xs, F, -1)
    E = []
    for j in range(N + 1):
        acc = {}
        for i in range(j + 1):
            c = Fraction((-1) ** (j - i) * comb(j, i))
            acc = padd(acc, {e: c * v for e, v in F[i].items()})
        E.append(acc)
    zero_tail = all(not E[j] for j in range(n + 1, N + 1))
    jn = n - 1 if mutate == "index" else n
    sign = (-1) ** n
    b_val = {e: sign * v for e, v in E[jn].items() if v}
    return a_val, b_val, zero_tail


def check(rng, mutate=None):
    inst = random_instance(rng)
    a_want, b_want = direct(inst)
    a_got, b_got, zero_tail = via_proof(inst, mutate)
    clean = lambda d: {e: v for e, v in d.items() if v}
    return clean(a_got) == clean(a_want) and clean(b_got) == clean(b_want) and zero_tail


def main():
    rng = random.Random(int(sys.argv[1]) if len(sys.argv) > 1 else 20261228)
    failures = []
    cases, bad = part_a()
    print(f"A chain variables: {cases} cases, {bad} failures", flush=True)
    if bad:
        failures.append("A")
    res = [check(rng) for _ in range(300)]
    print(f"B cor:modes (a) and (b): {len(res)} cases, {res.count(False)} failures", flush=True)
    if False in res:
        failures.append("B")
    for name, mut in (("(b) read at E_{n-1}", "index"), ("chain constraint dropped", "chain")):
        res = [check(rng, mut) for _ in range(100)]
        print(f"C mutation {name}: {len(res)} cases, detected on {res.count(False)}", flush=True)
        if False not in res:
            failures.append("C " + name)
    print("PASS" if not failures else "FAIL: " + "; ".join(failures))
    return 0 if not failures else 1


if __name__ == "__main__":
    sys.exit(main())
