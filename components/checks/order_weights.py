#!/usr/bin/env python3
"""Checks of the step "Values 0 and 1" in the proof of thm:tandon-width in main.tex.

The step moves the values of the order constraints into wide constraints, so that the order
part of the instance takes only the values 0 and 1 and the proof needs no weights inside the
construction of Tandon (arXiv:2612.36006, https://arxiv.org/abs/2612.36006).  Written for the
paper.

Instances (as in def:wide): integer variables with intervals of integers as domains, some of
them with domain {0,1}; auxiliary variables with domains {0,...,d-1}; order constraints that are
comparisons x <= y or x < y, and further order-invariant constraints on at most B_0 integer
variables, with rational values (zeros and negative values included) given per order type;
wide constraints on auxiliary variables and on integer variables with domain {0,1}, with
rational values.  Two assignments of a scope have the same order type if they agree on every
relation a(x) < a(x') (def:order-invariant).  The instances are not put in the normal form of
the proof first: order constraints with empty scope, wide constraints of width 0 and instances
with no wide constraint (L = 0) occur.  This makes them more general tests of the algebra of
the step; the bounds of A3 are checked on them as they are.

The transformation T (paper): add an integer variable bot with domain {0}; for every further
order constraint c and every order type o of the assignments in Dom(S_c), with value f_c(o),
add an integer variable b_{c,o} with domain {0,1}, the order constraint on S_c, b_{c,o}, bot
with value 1 if [bot < b_{c,o}] = [S_c has type o] and 0 otherwise, and the wide constraint on
b_{c,o} with value 1 at 0 and f_c(o) at 1; then delete c.

What is tested (exhaustive on each instance; a pass is evidence at these sizes, not a proof):
  A0  the backtracking evaluator of Z equals the plain sum over all assignments (instances with
      at most 4000 assignments), before and after T;
  A1  Z(T(I)) = Z(I), exactly (fractions);
  A2  every new order constraint is order-invariant on its domain and takes only the values 0
      and 1; comparisons are kept;
  A3  sizes: with t the number of order types of B_0 variables, t <= 3^(B_0^2); n_0 grows by
      at most t r + 1, r becomes at most t r, L grows by at most t r, the largest width of a
      wide constraint is at most max(B, 1), and the new order constraints have at most B_0 + 2
      variables;
  A4  mu (rem:not-determined) does not grow, and determined auxiliary variables stay
      determined (definition in def:wide);
  A5  at every assignment of the integer variables of T(I) at which all new order constraints
      are 1, exactly one b_{c,o} is 1 for every c, the one of the type of S_c, and the new wide
      constraints of c multiply to the value of c;
  A6  the congruence in "The count" of the proof of thm:tandon-width, with the order part
      0/1 and no factor q_0: for primes pi, the sum over the assignments of the integer
      variables of T(I) at which every order constraint is 1 of (sum over the auxiliary
      variables of prod_c q_c f_c) mod pi, where q_c is the common denominator of the wide
      constraint c, is q Z(I) mod pi for q = prod_c q_c; Chinese remaindering over enough
      primes gives Z(I).
Mutations, each of which must be detected (M1-M4 by A1, M5 by A6, M6 by A4):
  M1  value 0 instead of 1 at b_{c,o} = 0;
  M2  one-way forcing: value 1 also if b_{c,o} = 0 and S_c has type o;
  M3  the last order type of every constraint left out;
  M4  coarser types (only a(x) < a(x') for x before x' in the scope, so ties merge with >);
  M5  the new wide constraints enter A6 with their numerators only (denominators dropped from
      q and from the values);
  M6  the new wide constraints of c share a fresh auxiliary variable w_c with domain {0,1,2}:
      the constraint of b_{c,o} becomes one on b_{c,o} and w_c with the old value, times -1 at
      w_c = 2 for the first type o.  Summing over w_c gives 1 + 1 - 1 = 1 times the old
      product, so Z is unchanged and A1 cannot see it, but w_c is in two wide constraints with
      three values, so mu grows; A4 must detect it (the script also reports how often A1
      does, which must be never).

Run:  python3 -I checks/order_weights.py   (about 15 seconds).
Prints a final line "[result] PASS ..." or "[result] FAIL ...".
"""
import itertools
import math
import random
import sys
import time
from fractions import Fraction

SEED = 20261226
N_INSTANCES = 1500
FAILS = []


def fail(msg):
    FAILS.append(msg)
    if len(FAILS) <= 10:
        print("  FAIL:", msg)


def otype(vals):
    """Order type of a tuple of integers: the signs of all pairwise differences."""
    k = len(vals)
    return tuple((vals[i] > vals[j]) - (vals[i] < vals[j]) for i in range(k) for j in range(i + 1, k))


def otype_coarse(vals):
    """Mutation M4: only [a(x_i) < a(x_j)] for i < j, so equality and > are merged."""
    k = len(vals)
    return tuple(int(vals[i] < vals[j]) for i in range(k) for j in range(i + 1, k))


def fubini(k):
    """Number of weak orders (order types) of k variables."""
    a = [1]
    for n in range(1, k + 1):
        a.append(sum(math.comb(n, i) * a[n - i] for i in range(1, n + 1)))
    return a[k]


class Instance:
    def __init__(self):
        self.ints = {}      # name -> list of values (an interval of integers)
        self.aux = {}       # name -> list of values {0..d-1}
        self.comps = []     # (x, y, strict)
        self.orders = []    # (scope, function on the tuple of values) for the further constraints
        self.order_tables = []  # (scope, {type: value}) for the original further constraints
        self.wides = []     # (scope, {tuple of values: Fraction})
        self.new_wide = []  # indices of the wide constraints added by T

    def dom(self, x):
        return self.ints[x] if x in self.ints else self.aux[x]

    def copy(self):
        J = Instance()
        J.ints = dict(self.ints)
        J.aux = dict(self.aux)
        J.comps = list(self.comps)
        J.orders = list(self.orders)
        J.order_tables = list(self.order_tables)
        J.wides = list(self.wides)
        J.new_wide = list(self.new_wide)
        return J

    def width(self, scope):
        return sum(math.log2(len(self.dom(x))) for x in scope)

    def total_width(self):
        return sum(self.width(s) for s, _ in self.wides)

    def largest_width(self):
        return max((self.width(s) for s, _ in self.wides), default=0.0)


def order_value(inst, assign):
    """Product of all order constraints at an assignment of the integer variables."""
    p = 1
    for x, y, strict in inst.comps:
        if not (assign[x] < assign[y] if strict else assign[x] <= assign[y]):
            return 0
    for scope, f in inst.orders:
        v = f(tuple(assign[x] for x in scope))
        if v == 0:
            return 0
        p *= v
    return p


def wide_value(inst, assign, which=None):
    p = Fraction(1)
    for i, (scope, tab) in enumerate(inst.wides):
        if which is not None and i not in which:
            continue
        p *= tab[tuple(assign[x] for x in scope)]
        if p == 0:
            return p
    return p


def int_assignments(inst):
    names = sorted(inst.ints)
    for vals in itertools.product(*(inst.ints[x] for x in names)):
        yield dict(zip(names, vals))


def aux_assignments(inst):
    names = sorted(inst.aux)
    for vals in itertools.product(*(inst.aux[x] for x in names)):
        yield dict(zip(names, vals))


def Z_plain(inst):
    """Plain sum over all assignments of all variables."""
    names = sorted(inst.ints) + sorted(inst.aux)
    total = Fraction(0)
    for vals in itertools.product(*(inst.dom(x) for x in names)):
        a = dict(zip(names, vals))
        total += order_value(inst, a) * wide_value(inst, a)
    return total


def Z_fast(inst):
    """Sum over the integer assignments with nonzero order part, then over the auxiliary ones.

    Integer variables are assigned one at a time; an order constraint is evaluated as soon as
    its scope is assigned, and a branch with value 0 is cut.  Exact."""
    names = sorted(inst.ints)
    pos = {x: i for i, x in enumerate(names)}
    at = [[] for _ in names]
    const = 1
    for x, y, strict in inst.comps:
        at[max(pos[x], pos[y])].append(('c', x, y, strict))
    for scope, f in inst.orders:
        if scope:
            at[max(pos[x] for x in scope)].append(('o', scope, f))
        else:
            const *= f(())
    auxs = list(aux_assignments(inst))
    total = Fraction(0)
    assign = {}

    def rec(i, p):
        nonlocal total
        if i == len(names):
            s = Fraction(0)
            for e in auxs:
                assign.update(e)
                s += wide_value(inst, assign)
            total += p * s
            return
        x = names[i]
        for v in inst.ints[x]:
            assign[x] = v
            q = p
            for item in at[i]:
                if item[0] == 'c':
                    _, a, b, strict = item
                    ok = assign[a] < assign[b] if strict else assign[a] <= assign[b]
                    q = q if ok else 0
                else:
                    q = q * item[2](tuple(assign[z] for z in item[1]))
                if q == 0:
                    break
            if q != 0:
                rec(i + 1, q)
        del assign[x]

    if const != 0:
        rec(0, const)
    return total


def mu_of(inst):
    """log2 of the largest number, over the integer assignments, of distinct restrictions to the
    auxiliary variables in at least two wide constraints of the extensions at which every wide
    constraint is nonzero (rem:not-determined); also returns that number."""
    occ = {}
    for scope, _ in inst.wides:
        for x in scope:
            if x in inst.aux:
                occ[x] = occ.get(x, 0) + 1
    X2 = sorted(x for x, k in occ.items() if k >= 2)
    auxs = list(aux_assignments(inst))
    best = 0
    for a in int_assignments(inst):
        rs = set()
        for e in auxs:
            full = dict(a)
            full.update(e)
            if all(tab[tuple(full[x] for x in s)] != 0 for s, tab in inst.wides):
                rs.add(tuple(full[x] for x in X2))
        best = max(best, len(rs))
    return (math.log2(best) if best > 1 else 0.0), best


def rand_frac(rng, zero=0.2):
    if rng.random() < zero:
        return Fraction(0)
    return Fraction(rng.choice([-3, -2, -1, 1, 2, 3, 4, 5]), rng.randint(1, 4))


def make_order_function(table, typer=otype):
    return lambda vals: table[typer(vals)]


def random_instance(rng):
    I = Instance()
    B0 = rng.choice([1, 2, 2, 3])
    n_wide_int = rng.randint(1, 3)
    for i in range(n_wide_int):
        lo = rng.randint(0, 2)
        hi = lo + rng.randint(0, 2)
        I.ints[f"x{i}"] = list(range(lo, hi + 1))
    for i in range(rng.randint(0, 2)):
        I.ints[f"u{i}"] = [0, 1]
    for i in range(rng.randint(0, 2)):
        I.aux[f"z{i}"] = list(range(rng.randint(1, 3)))
    ints = sorted(I.ints)
    for _ in range(rng.randint(0, 2)):
        x, y = rng.sample(ints, 2) if len(ints) >= 2 else (ints[0], ints[0])
        I.comps.append((x, y, rng.random() < 0.5))
    for _ in range(rng.randint(0, 2)):
        k = rng.randint(0, min(B0, len(ints)))
        scope = tuple(rng.sample(ints, k))
        types = {otype(v) for v in itertools.product(*(I.ints[x] for x in scope))}
        table = {o: rand_frac(rng) for o in sorted(types)}
        I.order_tables.append((scope, table))
        I.orders.append((scope, make_order_function(table)))
    bools = [x for x in ints if I.ints[x] == [0, 1]]
    pool = bools + sorted(I.aux)
    for _ in range(rng.randint(0, 3)):
        if not pool:
            break
        k = rng.randint(1, min(3, len(pool)))
        scope = tuple(rng.sample(pool, k))
        tab = {v: rand_frac(rng) for v in itertools.product(*(I.dom(x) for x in scope))}
        I.wides.append((scope, tab))
    return I, B0


def transform(I, mutation=None):
    """The step "Values 0 and 1"; mutation in {None, 'M1', 'M2', 'M3', 'M4', 'M6'}."""
    J = I.copy()
    J.ints['bot'] = [0]
    J.orders = []
    J.order_tables = []
    typer = otype_coarse if mutation == 'M4' else otype
    for ci, (scope, table) in enumerate(I.order_tables):
        dom = list(itertools.product(*(I.ints[x] for x in scope)))
        vals = {}
        for a in dom:
            vals.setdefault(typer(a), table[otype(a)])
        types = sorted(vals)
        if mutation == 'M3' and len(types) > 1:
            types = types[:-1]
        wc = f"w{ci}"
        if mutation == 'M6':
            J.aux[wc] = [0, 1, 2]
        for oi, o in enumerate(types):
            b = f"b{ci}_{oi}"
            J.ints[b] = [0, 1]

            def g(v, o=o):
                *s, bv, bt = v
                ind = bt < bv
                typ = typer(tuple(s)) == o
                if mutation == 'M2':
                    return 1 if (not ind) or typ else 0
                return 1 if ind == typ else 0

            J.orders.append((scope + (b, 'bot'), g))
            v0 = Fraction(0) if mutation == 'M1' else Fraction(1)
            J.new_wide.append(len(J.wides))
            if mutation == 'M6':
                J.wides.append(((b, wc), {(bv, zv): (v0 if bv == 0 else vals[o])
                                          * (-1 if (oi == 0 and zv == 2) else 1)
                                          for bv in (0, 1) for zv in (0, 1, 2)}))
            else:
                J.wides.append(((b,), {(0,): v0, (1,): vals[o]}))
    return J


def primes_from(start, count):
    out, p = [], start
    while len(out) < count:
        if all(p % d for d in range(2, int(p ** 0.5) + 1)):
            out.append(p)
        p += 1
    return out


def recover_by_residues(J, numerators_only=False):
    """A6: Chinese remaindering of the residues of q Z, with q the product of the common
    denominators of the wide constraints, and the order part 0/1."""
    qs = []
    ints_tabs = []
    for i, (scope, tab) in enumerate(J.wides):
        if numerators_only and i in J.new_wide:
            qc = 1
            itab = {k: v.numerator for k, v in tab.items()}
        else:
            qc = 1
            for v in tab.values():
                qc = qc * v.denominator // math.gcd(qc, v.denominator)
            itab = {k: int(v * qc) for k, v in tab.items()}
        qs.append(qc)
        ints_tabs.append((scope, itab))
    q = math.prod(qs)
    bound = 1
    for _, itab in ints_tabs:
        bound *= max(1, max(abs(v) for v in itab.values()))
    nassign = math.prod(len(J.dom(x)) for x in list(J.ints) + list(J.aux))
    bound = 2 * bound * nassign + 1
    auxs = list(aux_assignments(J))
    # the 0/1 order part
    good = []
    for a in int_assignments(J):
        w = order_value(J, a)
        if w not in (0, 1):
            return None, q, "order part not 0/1"
        if w == 1:
            good.append(a)
    M, residue = 1, 0
    for pi in primes_from(1009, 200):
        if M > bound:
            break
        R = 0
        for a in good:
            s = 0
            for e in auxs:
                full = dict(a)
                full.update(e)
                p = 1
                for scope, itab in ints_tabs:
                    p = p * itab[tuple(full[x] for x in scope)] % pi
                s = (s + p) % pi
            R = (R + s) % pi
        # combine residue mod M with R mod pi
        inv = pow(M, -1, pi)
        k = ((R - residue) * inv) % pi
        residue, M = residue + M * k, M * pi
    if residue > M // 2:
        residue -= M
    return Fraction(residue, q), q, None


def check_instance(I, B0, stats, mutation=None):
    """Returns True if all checks hold (for a mutation, False means detected)."""
    ok = True
    J = transform(I, mutation)
    zI = Z_fast(I)
    zJ = Z_fast(J)
    if mutation == 'M6':
        # A1 must not see it (Z unchanged); A4 must
        if zI != zJ:
            stats['M6 by A1'] += 1
        muI, cI = mu_of(I)
        muJ, cJ = mu_of(J)
        return not (muJ > muI + 1e-12 or (cI <= 1 and cJ > 1))
    if mutation in (None, 'M1', 'M2', 'M3', 'M4'):
        if zI != zJ:
            if mutation is None:
                fail(f"A1 Z changed: {zI} -> {zJ}")
            ok = False
    if mutation is not None and mutation != 'M5':
        return ok
    # A0
    size_I = math.prod(len(I.dom(x)) for x in list(I.ints) + list(I.aux))
    size_J = math.prod(len(J.dom(x)) for x in list(J.ints) + list(J.aux))
    if mutation is None and size_J <= 4000:
        stats['A0'] += 1
        if Z_plain(I) != zI or Z_plain(J) != zJ:
            fail("A0 evaluator differs from the plain sum")
            ok = False
    if mutation is None:
        stats['A1'] += 1
        # A2
        for scope, f in J.orders:
            seen = {}
            for v in itertools.product(*(J.ints[x] for x in scope)):
                val = f(v)
                if val not in (0, 1):
                    fail("A2 new order constraint not 0/1")
                    ok = False
                o = otype(v)
                if seen.setdefault(o, val) != val:
                    fail("A2 new order constraint not order-invariant")
                    ok = False
            stats['A2'] += 1
        if J.comps != I.comps:
            fail("A2 comparisons changed")
            ok = False
        # A3
        t = fubini(B0)
        r = len(I.order_tables)
        if t > 3 ** (B0 * B0):
            fail("A3 t > 3^(B0^2)")
            ok = False
        n0, n0J = len(I.ints), len(J.ints)
        rJ = len(J.orders)
        L, LJ = I.total_width(), J.total_width()
        B, BJ = I.largest_width(), J.largest_width()
        if not (n0J <= n0 + t * r + 1 and rJ <= t * r and LJ <= L + t * r + 1e-9
                and BJ <= max(B, 1.0) + 1e-9
                and all(len(s) <= B0 + 2 for s, _ in J.orders)):
            fail(f"A3 sizes: n0 {n0}->{n0J}, r {r}->{rJ}, L {L}->{LJ}, B {B}->{BJ}, t {t}")
            ok = False
        stats['A3'] += 1
        # A4
        muI, cI = mu_of(I)
        muJ, cJ = mu_of(J)
        if muJ > muI + 1e-12 or (cI <= 1 and cJ > 1):
            fail(f"A4 mu grew: {muI} -> {muJ}")
            ok = False
        stats['A4'] += 1
        stats['determined'] += (cI <= 1)
        # A5
        newb = {}
        for ci, (scope, table) in enumerate(I.order_tables):
            newb[ci] = [(J.wides[i][0][0], i) for i in J.new_wide
                        if J.wides[i][0][0].startswith(f"b{ci}_")]
        for a in int_assignments(J):
            if any(f(tuple(a[x] for x in s)) != 1 for s, f in J.orders):
                continue
            stats['A5'] += 1
            for ci, (scope, table) in enumerate(I.order_tables):
                ones = [b for b, _ in newb[ci] if a[b] == 1]
                if len(ones) != 1:
                    fail("A5 not exactly one b_{c,o} = 1")
                    ok = False
                    continue
                prod = Fraction(1)
                for b, i in newb[ci]:
                    prod *= J.wides[i][1][(a[b],)]
                if prod != table[otype(tuple(a[x] for x in scope))]:
                    fail("A5 the new wide constraints do not multiply to f_c")
                    ok = False
    # A6
    if size_J <= 20000:
        val, q, err = recover_by_residues(J, numerators_only=(mutation == 'M5'))
        if err or val != zI:
            if mutation is None:
                fail(f"A6 residues give {val} instead of {zI} ({err})")
            ok = False
        if mutation is None:
            stats['A6'] += 1
    elif mutation == 'M5':
        return True
    if mutation is None:
        stats['nonzero'] += (zI != 0)
        stats['weighted'] += any(any(v not in (0, 1) for v in tab.values())
                                 for _, tab in I.order_tables)
    return ok


def main():
    t0 = time.time()
    rng = random.Random(SEED)
    stats = {k: 0 for k in ['A0', 'A1', 'A2', 'A3', 'A4', 'A5', 'A6', 'nonzero', 'weighted',
                            'determined']}
    insts = []
    while len(insts) < N_INSTANCES:
        I, B0 = random_instance(rng)
        J = transform(I)
        if math.prod(len(J.dom(x)) for x in list(J.ints) + list(J.aux)) > 20000:
            continue
        insts.append((I, B0))
    print(f"[A] {len(insts)} random instances (B_0 in 1..3, up to 5 integer and 2 auxiliary "
          f"variables, up to 2 comparisons, 2 further order constraints, 3 wide constraints)")
    for I, B0 in insts:
        check_instance(I, B0, stats)
    for k in ['A0', 'A1', 'A2', 'A3', 'A4', 'A5', 'A6']:
        print(f"  {k}: {stats[k]} cases checked")
    print(f"  instances with Z != 0: {stats['nonzero']}; with an order constraint of a value "
          f"other than 0 and 1: {stats['weighted']}; with determined auxiliary variables: "
          f"{stats['determined']}")
    print("[M] mutations")
    names = {'M1': 'value 0 at b = 0', 'M2': 'one-way forcing', 'M3': 'one order type left out',
             'M4': 'ties merged with >', 'M5': 'denominators of the new wide constraints dropped',
             'M6': 'a shared auxiliary variable for the new wide constraints of c (by A4)'}
    for m in ['M1', 'M2', 'M3', 'M4', 'M5', 'M6']:
        mstats = {'M6 by A1': 0}
        detected = sum(1 for I, B0 in insts if not check_instance(I, B0, mstats, m))
        extra = f"; Z changed on {mstats['M6 by A1']}" if m == 'M6' else ""
        print(f"  {m} {names[m]}: detected on {detected} instances{extra}")
        if detected == 0:
            fail(f"mutation {m} not detected")
        if m == 'M6' and mstats['M6 by A1'] != 0:
            fail("M6 changed Z, so it does not isolate A4")
    ok = not FAILS
    print(f"[result] {'PASS' if ok else 'FAIL'} in {time.time() - t0:.1f} s"
          + ("" if ok else f" ({len(FAILS)} failures)"))
    sys.exit(0 if ok else 1)


if __name__ == "__main__":
    main()
