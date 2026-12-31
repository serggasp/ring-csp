#!/usr/bin/env python3
"""Check of rem:comparison-circuits in main.tex (comparison circuits of any arity).

Written for the paper.  A circuit constraint c on variables with integer domains is given by
rationals q0, q1 and a Boolean circuit whose inputs are outcomes 1[a(x) < a(x')] for x, x' in
S_c and whose gates compute given functions of at most two earlier inputs or gates;
f_c(a) = q_o for the output o.  The reduction of the proof adds a variable bot with domain {0},
a variable b in {0,1} per distinct input and b_g per gate, and order constraints:
  input  on {x, x', b, bot}: 1 iff (bot < b) == (x < x'),
  gate   on {b_g, bot, inputs}: 1 iff 1[bot < b_g] == func(1[bot < b'] for the inputs b'),
  output on {b_o, bot}: q1 if bot < b_o, else q0,
and deletes c; inputs that no gate reads and that are not the output are dropped first.

What is tested (a pass is evidence at these sizes, not a proof):
  C1  Z of the instance with circuit constraints (and random comparisons and binary
      order-invariant constraints) equals Z of the reduced instance, exactly (fractions);
  C2  every new constraint is order-invariant: on all assignments of its scope from the
      domains used, its value depends only on the order type;
  C3  every new constraint has at most four variables; the new variables and constraints of a
      circuit constraint number at most 3 g_c + 2 each (bot counted once in all).
Mutations, each of which must be detected by C1 on some instance:
  M1  the input constraint reads x <= x' instead of x < x';
  M2  the gate constraint compares with the negated function;
  M3  the output constraint swaps q0 and q1.
"""
import itertools
import random
import sys
import time
from fractions import Fraction

FUNCS = [lambda u, v, t=t: (t >> (2 * u + v)) & 1 for t in range(16)]


def order_type(vals):
    return tuple((a < b) for a in vals for b in vals)


def rand_instance(rng):
    n = rng.randint(1, 4)
    doms = []
    for _ in range(n):
        lo = rng.randint(0, 2)
        hi = rng.randint(lo, lo + 2)
        doms.append(list(range(lo, hi + 1)))
    cons = []  # (scope, function on tuple of values)
    for _ in range(rng.randint(0, 2)):
        x, y = rng.randrange(n), rng.randrange(n)
        strict = rng.random() < 0.5
        cons.append(((x, y), (lambda a, b, s=strict: Fraction(int(a < b) if s else int(a <= b)))))
    circuits = []
    for _ in range(rng.randint(1, 2)):
        k = rng.randint(1, min(n, 4))
        scope = rng.sample(range(n), k)
        pairs = [(rng.choice(scope), rng.choice(scope)) for _ in range(rng.randint(1, 4))]
        g = rng.randint(0, 4)
        gates = []
        for j in range(g):
            nodes = len(pairs) + j
            gates.append((rng.randrange(16), rng.randrange(nodes), rng.randrange(nodes)))
        out = len(pairs) + g - 1 if g else rng.randrange(len(pairs))
        q0 = Fraction(rng.randint(-3, 3), rng.randint(1, 3))
        q1 = Fraction(rng.randint(-3, 3), rng.randint(1, 3))
        circuits.append((pairs, gates, out, q0, q1))
    return n, doms, cons, circuits


def eval_circuit(circ, a):
    pairs, gates, out, q0, q1 = circ
    vals = [int(a[x] < a[y]) for x, y in pairs]
    for t, i, j in gates:
        vals.append(FUNCS[t](vals[i], vals[j]))
    return q1 if vals[out] else q0


def z_direct(n, doms, cons, circuits):
    total = Fraction(0)
    for a in itertools.product(*doms):
        p = Fraction(1)
        for sc, f in cons:
            p *= f(*(a[i] for i in sc))
        for circ in circuits:
            p *= eval_circuit(circ, a)
        total += p
    return total


def reduce_instance(n, doms, cons, circuits, mut=None):
    doms = list(doms)
    bot = len(doms)
    doms.append([0])
    newcons = list(cons)
    added = []  # (scope, func) of new constraints, for C2 and C3
    per_circuit = []
    for pairs, gates, out, q0, q1 in circuits:
        nv0, nc0 = len(doms), len(newcons)
        node_var = []
        distinct = {}
        used = {out} | {i for _, i, _ in gates} | {j for _, _, j in gates}
        for idx, (x, y) in enumerate(pairs):
            if idx not in used:  # inputs that no gate reads and that are not the output
                node_var.append(None)
                continue
            if (x, y) not in distinct:
                b = len(doms)
                doms.append([0, 1])
                distinct[(x, y)] = b
                if mut == 'M1':
                    f = lambda vx, vy, vb, vbot: Fraction(int((vbot < vb) == (vx <= vy)))
                else:
                    f = lambda vx, vy, vb, vbot: Fraction(int((vbot < vb) == (vx < vy)))
                c = ((x, y, b, bot), f)
                newcons.append(c)
                added.append(c)
            node_var.append(distinct[(x, y)])
        for t, i, j in gates:
            bg = len(doms)
            doms.append([0, 1])
            neg = 1 if mut == 'M2' else 0
            f = (lambda vg, vbot, vi, vj, t=t, neg=neg:
                 Fraction(int(int(vbot < vg) == (FUNCS[t](int(vbot < vi), int(vbot < vj)) ^ neg))))
            c = ((bg, bot, node_var[i], node_var[j]), f)
            newcons.append(c)
            added.append(c)
            node_var.append(bg)
        bo = node_var[out]
        if mut == 'M3':
            q0, q1 = q1, q0
        c = ((bo, bot), (lambda vb, vbot, q0=q0, q1=q1: q1 if vbot < vb else q0))
        newcons.append(c)
        added.append(c)
        g = len(gates)
        per_circuit.append((len(doms) - nv0, len(newcons) - nc0, g))
    return doms, newcons, added, per_circuit


def z_generic(doms, cons):
    total = Fraction(0)
    for a in itertools.product(*doms):
        p = Fraction(1)
        for sc, f in cons:
            p *= f(*(a[i] for i in sc))
            if p == 0:
                break
        total += p
    return total


def order_invariant(sc, f, doms):
    seen = {}
    for vals in itertools.product(*(doms[i] for i in sc)):
        ot = order_type(vals)
        v = f(*vals)
        if seen.setdefault(ot, v) != v:
            return False
    return True


def main():
    t0 = time.time()
    rng = random.Random(20261228)
    cases = 400
    fails = 0
    for _ in range(cases):
        n, doms, cons, circuits = rand_instance(rng)
        zd = z_direct(n, doms, cons, circuits)
        rdoms, rcons, added, per = reduce_instance(n, doms, cons, circuits)
        if z_generic(rdoms, rcons) != zd:
            fails += 1
            print('C1 FAIL', n, doms)
        for sc, f in added:
            if len(set(sc)) > 4 or not order_invariant(sc, f, rdoms):
                fails += 1
                print('C2/C3 FAIL', sc)
        for nv, nc, g in per:
            if nv > 3 * g + 2 or nc > 3 * g + 2:
                fails += 1
                print('C3 FAIL', nv, nc, g)
    print(f'C1-C3: {cases} instances, {fails} failures')
    detected = {}
    for mut in ('M1', 'M2', 'M3'):
        rng = random.Random(7)
        hit = 0
        for _ in range(200):
            n, doms, cons, circuits = rand_instance(rng)
            zd = z_direct(n, doms, cons, circuits)
            rdoms, rcons, _, _ = reduce_instance(n, doms, cons, circuits, mut)
            if z_generic(rdoms, rcons) != zd:
                hit += 1
        detected[mut] = hit
    print('mutations detected (instances of 200):', detected)
    ok = fails == 0 and all(v > 0 for v in detected.values())
    print(f"[result] {'PASS' if ok else 'FAIL'} in {time.time() - t0:.1f} s")
    sys.exit(0 if ok else 1)


if __name__ == '__main__':
    main()
