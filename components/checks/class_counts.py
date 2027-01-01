#!/usr/bin/env python3
# It tests cor:class-counts in paper/main.tex: Part D the circuit of its
# proof through thm:components (column compression by full and half adders, a multiplexer tree);
# Parts A and C the prefix-sum route through cor:components-width, named after the proof as an
# alternative; Part B an earlier adder-circuit variant (a balanced tree of ripple-carry adders).
# Letters used below: Theorem W = thm:tandon-width, Corollary K = cor:components-width,
# Corollary D = cor:sigma-rho, Corollary M = cor:class-counts; 'width constraints' are the
# wide constraints, 'further variables' the auxiliary variables, 'block counters' the prefix-sum counters;
# Lambda_i is the set written \mathcal A_i in the paper.
"""Check of Corollary M (cor:class-counts).

Run with:  python3 -I class_counts.py

Part A. For random simple graphs with n <= 7 vertices, random partitions of the vertices into
classes V_1..V_t (empty classes allowed), random k (often larger than the class sizes),
random Lambda_i subsets of {0,...,k+1} and random costs kappa_v in {0,...,n}, the script

  1. builds the instance of Section 6b exactly as written: a Boolean x_v per vertex with the
     vertex constraint (value j1*j3^kappa_v at x_v = 1, 1 at x_v = 0); an empty class with
     0 not in Lambda_i makes all numbers 0, and an empty class with 0 in Lambda_i is dropped;
     for every nonempty class V_i with n_i vertices in a fixed (random) order: k_i = min{k, n_i},
     b_i = ceil(log(k_i+2)), t_i = ceil(n_i/b_i) blocks of at most b_i consecutive vertices,
     counters z_{i,1..t_i} with domain {0,...,k_i+1}, block constraints
     [z_{i,j} = min{k_i+1, z_{i,j-1} + sum of the block}] with z_{i,0} = 0, and the final
     constraint [z_{i,t_i} in Lambda_i];
  2. computes the component polynomial P(y) = sum over all assignments phi of
     y^{k(phi)} prod_c f_c(phi), k(phi) the number of components of G[{v : x_v = 1}], with j1
     and j3 kept as formal indeterminates (equivalent to interpolating in them), by brute force:
     the counters are summed class by class (the counters of different classes lie in
     disjoint constraints), and, when the joint domain has at most 20,000 assignments, also
     jointly over all variables without factorising;
  3. compares the coefficient of y (and the whole of P(y)) with a direct enumeration of the
     sets U by (|U|, kappa(U)) (and by the number of components);
  4. checks mu = 0: for every assignment of the x_v and every class, exactly one counter
     assignment makes all block constraints nonzero, at most one makes all constraints of the
     class nonzero, and there z_{i,t_i} = min{|U cap V_i|, k+1};
  5. checks the width claims of Section 6b: block width <= 3 b_i, the constraints of V_i have
     total width <= 6 n_i + 3 + log(k_i+2) <= 7 n_i + 4, total width <= n + sum_i (7 n_i + 4)
     <= 12 n, and largest width <= 3 ceil(log2(n+1)) (the note's claim; violations are
     counted and reported, not treated as a failure of the script) and <= 3 ceil(log2(n+2))
     (the corrected bound); and the variant k_i = min{k, n_i - 1}, which must give the same
     counts and satisfy largest width <= 3 ceil(log2(n+1));
  6. runs mutations that must fail (change the counts on some instance).

Part B. The claim that thm:components alone gives Corollary M for every k: the
class counts are written with Boolean variables only, by a balanced tree of ripple-carry
adders (full adders: constraints on at most 5 Boolean variables) and a multiplexer tree for
[min{c, k+1} in Lambda_i] (constraints on at most 4 Boolean variables), with O(n_i) auxiliary
variables per class. The sum over the auxiliary variables is computed exactly by variable
elimination (no use of determinism), and the coefficient of y is compared with the direct
enumeration. A mutation (drop the final carry of every adder) must fail.

Part C. Widths only, on larger instances (n up to 400, k up to 10^6): the claims of Part A.5,
and for Part B the arity bound 5 and the number of auxiliary variables per vertex.

Part D. The circuit of the proof of cor:class-counts: for every class, full
adders (constraints on 5 Boolean variables) while a weight has three bits and a half adder (4)
when two remain, weights in increasing order; the multiplexers o_{l,p} (constraints on 2 or 4
Boolean variables) with constant leaves g_i(c) = 1[min{c, k+1} in Lambda_i]; and a last
constraint on the root. It checks, for every class: the number of adders is
sum_{w>=1} floor(n_i/2^w) < n_i, floor(n_i/2^w) bits reach weight w, one bit is left at every
weight w < beta_i = floor(log2 n_i)+1, there are 2^beta_i - 1 <= 2n_i - 1 multiplexers, and the
class has width at most 13n_i - 3; for every assignment of the class's x_v, exactly one gate
assignment gives every adder and multiplexer the value 1, and the sum over the gate variables
is 1[min{|U cap V_i|, k+1} in Lambda_i] (variable elimination). For the whole instance: at most
5n variables, total width at most 14n, S <= 20n, and the coefficient of y equals the direct
enumeration. Four mutations (carry as OR, no half adder, a swapped multiplexer leaf, the cap k
in place of k+1) must be detected. Counts and widths alone for classes of up to 4095 vertices.
"""

import itertools
import math
import random
import sys
import time
from collections import defaultdict

EPS = 1e-9


def clog2(x):
    """ceil(log2 x) for an integer x >= 1, exactly."""
    return (x - 1).bit_length()


def random_graph(n, rng):
    p = rng.choice([0.15, 0.3, 0.5, 0.7, 0.9])
    edges = [(u, v) for u in range(n) for v in range(u + 1, n) if rng.random() < p]
    nbrs = [[] for _ in range(n)]
    for u, v in edges:
        nbrs[u].append(v)
        nbrs[v].append(u)
    return edges, nbrs


def n_components(nbrs, U):
    seen = set()
    k = 0
    for s in U:
        if s in seen:
            continue
        k += 1
        stack = [s]
        seen.add(s)
        while stack:
            a = stack.pop()
            for b in nbrs[a]:
                if b in U and b not in seen:
                    seen.add(b)
                    stack.append(b)
    return k


def random_instance(rng, n=None):
    if n is None:
        n = rng.randint(1, 7)
    edges, nbrs = random_graph(n, rng)
    t = rng.randint(1, n + 1) if rng.random() < 0.3 else rng.randint(1, max(1, (n + 1) // 2))
    # (the first choice often leaves classes empty)
    cls = [[] for _ in range(t)]
    for v in range(n):
        cls[rng.randrange(t)].append(v)
    for c in cls:
        rng.shuffle(c)  # "in a fixed order": any fixed order
    r = rng.random()
    if r < 0.15:
        k = 0
    elif r < 0.55:
        k = rng.randint(1, 3)
    elif r < 0.8:
        k = rng.randint(4, 8)
    else:
        k = rng.randint(9, 20)  # larger than every class
    Lams = []
    for _ in range(t):
        q = rng.random()
        full = list(range(k + 2))
        if q < 0.15:
            L = set(full)
        elif q < 0.18:
            L = set()
        elif q < 0.38:
            L = {rng.randint(0, k + 1)}
        else:
            L = {a for a in full if rng.random() < 0.7}
        Lams.append(L)
    kappa = [rng.randint(0, n) for _ in range(n)]
    return dict(n=n, edges=edges, nbrs=nbrs, cls=cls, k=k, Lams=Lams, kappa=kappa)


# ---------------------------------------------------------------------------------------------
# Part A: the instance of Section 6b, with mutations.
# ---------------------------------------------------------------------------------------------

def build_blocks(inst, mutation=None):
    """Return (zero, classes) where zero is True if the note's first sentence makes all numbers
    0, and classes is a list of (i, members, k_i, b_i, blocks, cap, dom, Lambda_i)."""
    k = inst["k"]
    zero = False
    classes = []
    for i, members in enumerate(inst["cls"]):
        L = inst["Lams"][i]
        ni = len(members)
        if ni == 0:
            if 0 not in L:
                zero = True
            continue  # dropped
        ki = min(k, ni)
        if mutation == "ki_minus_2":
            ki = max(0, min(k, ni - 2))
        if mutation == "variant_ni_minus_1":  # correct variant, must not change counts
            ki = min(k, ni - 1)
        bi = clog2(ki + 2)
        ti = -(-ni // bi)
        blocks = [members[j * bi:(j + 1) * bi] for j in range(ti)]
        cap = ki + 1
        dom = ki + 2
        if mutation == "cap_ki":
            cap = ki
        if mutation == "no_cap":  # count exactly and test the exact count against Lambda_i
            cap = ni
            dom = ni + 1
            bi = clog2(ni + 1)  # blocks sized for the larger domain (keeps the brute force small)
            ti = -(-ni // bi)
            blocks = [members[j * bi:(j + 1) * bi] for j in range(ti)]
        classes.append((i, members, ki, bi, blocks, cap, dom, L))
    return zero, classes


def block_ok(zprev, znew, xs, cap, mutation=None):
    s = sum(xs)
    if mutation == "drop_last_in_block" and len(xs) >= 2:
        s = sum(xs[:-1])
    return znew == min(cap, zprev + s)


def class_sum(cdata, x, mutation=None, stats=None):
    """Brute-force sum over the counters of one class of the product of its block constraints
    and its final constraint, at the assignment x of the vertex variables."""
    i, members, ki, bi, blocks, cap, dom, L = cdata
    ti = len(blocks)
    z0 = 1 if mutation == "z0_one" else 0
    total = 0
    n_blocks_ok = 0
    n_all_ok = 0
    zt_seen = []
    for zs in itertools.product(range(dom), repeat=ti):
        ok = True
        prev = z0
        for j in range(ti):
            if not block_ok(prev, zs[j], [x[u] for u in blocks[j]], cap, mutation):
                ok = False
                break
            prev = zs[j]
        if not ok:
            continue
        n_blocks_ok += 1
        zt_seen.append(zs[-1])
        if zs[-1] in L:
            n_all_ok += 1
            total += 1
    if stats is not None:
        stats["n_blocks_ok"] = n_blocks_ok
        stats["n_all_ok"] = n_all_ok
        stats["zt"] = zt_seen
    return total


def component_polynomial(inst, mutation=None, check_mu=False, failures=None):
    """P(y) as a dict (kU, a, c) -> coefficient of y^kU j1^a j3^c; counters summed class by
    class."""
    n, nbrs, kappa, k = inst["n"], inst["nbrs"], inst["kappa"], inst["k"]
    zero, classes = build_blocks(inst, mutation)
    P = defaultdict(int)
    if zero:
        return P
    cache = {}
    for xbits in range(1 << n):
        x = [(xbits >> v) & 1 for v in range(n)]
        prod = 1
        for cd in classes:
            # the counters of a class see only x restricted to the class, so every local view
            # is summed (and, with check_mu, checked) once
            key = (cd[0],) + tuple(x[u] for u in cd[1])
            if key not in cache:
                if check_mu:
                    st = {}
                    cache[key] = class_sum(cd, x, mutation, st)
                    if st["n_blocks_ok"] != 1 or st["n_all_ok"] > 1:
                        failures.append(("mu", cd[0], xbits, st["n_blocks_ok"], st["n_all_ok"]))
                    cnt = sum(x[u] for u in cd[1])
                    if not st["zt"] or st["zt"][0] != min(cnt, k + 1):
                        failures.append(("z=min", cd[0], xbits, st["zt"], min(cnt, k + 1)))
                else:
                    cache[key] = class_sum(cd, x, mutation)
            val = cache[key]
            if val == 0:
                prod = 0
                break
            prod *= val
        if prod == 0:
            continue
        U = {v for v in range(n) if x[v]}
        P[(n_components(nbrs, U), len(U), sum(kappa[v] for v in U))] += prod
    return P


def joint_size(inst):
    zero, classes = build_blocks(inst)
    size = 1 << inst["n"]
    for cd in classes:
        size *= cd[6] ** len(cd[4])
    return size


def component_polynomial_joint(inst):
    """P(y) by brute force over all assignments of all variables jointly, no factorisation."""
    n, nbrs, kappa = inst["n"], inst["nbrs"], inst["kappa"]
    zero, classes = build_blocks(inst)
    P = defaultdict(int)
    if zero:
        return P
    cvars = []  # (class index in list, position)
    for ci, cd in enumerate(classes):
        for j in range(len(cd[4])):
            cvars.append((ci, j))
    doms = [range(classes[ci][6]) for (ci, j) in cvars]
    for xbits in range(1 << n):
        x = [(xbits >> v) & 1 for v in range(n)]
        U = {v for v in range(n) if x[v]}
        kU = n_components(nbrs, U)
        a = len(U)
        c = sum(kappa[v] for v in U)
        for zs in itertools.product(*doms):
            z = {}
            for (ci, j), val in zip(cvars, zs):
                z[(ci, j)] = val
            prod = 1
            for ci, cd in enumerate(classes):
                _, members, ki, bi, blocks, cap, dom, L = cd
                prev = 0
                for j, blk in enumerate(blocks):
                    if z[(ci, j)] != min(cap, prev + sum(x[u] for u in blk)):
                        prod = 0
                        break
                    prev = z[(ci, j)]
                if prod == 0:
                    break
                if z[(ci, len(blocks) - 1)] not in L:
                    prod = 0
                    break
            if prod:
                P[(kU, a, c)] += prod
    return P


def direct(inst):
    """Direct enumeration: dict (kU, a, c) -> number of sets U (any number of components)
    meeting the class conditions."""
    n, nbrs, kappa, k = inst["n"], inst["nbrs"], inst["kappa"], inst["k"]
    D = defaultdict(int)
    for xbits in range(1 << n):
        U = {v for v in range(n) if (xbits >> v) & 1}
        ok = all(min(len(U & set(c)), k + 1) in inst["Lams"][i] for i, c in enumerate(inst["cls"]))
        if ok:
            D[(n_components(nbrs, U), len(U), sum(kappa[v] for v in U))] += 1
    return D


def ycoef(P):
    return {(a, c): v for (kU, a, c), v in P.items() if kU == 1 and v != 0}


def clean(P):
    return {key: v for key, v in P.items() if v != 0}


def widths(inst, mutation=None):
    """Width claims of Section 6b. Returns (total, largest, per_class list, block_ok flag)."""
    n = inst["n"]
    zero, classes = build_blocks(inst, mutation)
    total = n  # vertex constraints, width 1 each
    largest = 1.0
    per_class = []
    blocks_ok = True
    for cd in classes:
        i, members, ki, bi, blocks, cap, dom, L = cd
        w_z = math.log2(dom)
        tot = 0.0
        for j, blk in enumerate(blocks):
            w = len(blk) + (w_z if j == 0 else 2 * w_z)
            if w > 3 * bi + EPS:
                blocks_ok = False
            tot += w
            largest = max(largest, w)
        tot += w_z  # final constraint
        largest = max(largest, w_z)
        per_class.append((len(members), ki, tot))
        total += tot
    return total, largest, per_class, blocks_ok


# ---------------------------------------------------------------------------------------------
# Part B: Boolean adder circuits (thm:components route), summed by variable elimination.
# ---------------------------------------------------------------------------------------------

class Circuit:
    def __init__(self):
        self.n_aux = 0
        self.factors = []  # (vars tuple, function of the tuple of values -> 0/1)

    def new(self):
        self.n_aux += 1
        return ("a", self.n_aux)


def full_add(circ, ins):
    """ins: list of 1 to 3 variables (not constants). Returns (s, cout or None)."""
    if len(ins) == 1:
        return ins[0], None
    s = circ.new()
    co = circ.new()
    m = len(ins)

    def f(vals, m=m):
        xs = vals[:m]
        return 1 if (vals[m] == sum(xs) % 2 and vals[m + 1] == (1 if sum(xs) >= 2 else 0)) else 0

    circ.factors.append((tuple(ins) + (s, co), f))
    return s, co


def add_numbers(circ, A, B, mutation=None):
    """Ripple-carry addition of two LSB-first numbers of variables (None = constant 0)."""
    res = []
    carry = None
    for p in range(max(len(A), len(B))):
        a = A[p] if p < len(A) else None
        b = B[p] if p < len(B) else None
        ins = [v for v in (a, b, carry) if v is not None]
        if not ins:
            res.append(None)
            carry = None
            continue
        s, carry = full_add(circ, ins)
        res.append(s)
    if carry is not None and mutation != "drop_final_carry":
        res.append(carry)
    return res


def class_circuit(members, k, Lam, mutation=None):
    """Boolean circuit for [min{|U cap V_i|, k+1} in Lambda_i] on the variables ("x", u)."""
    circ = Circuit()
    nums = [[("x", u)] for u in members]
    while len(nums) > 1:
        nxt = []
        for j in range(0, len(nums) - 1, 2):
            nxt.append(add_numbers(circ, nums[j], nums[j + 1], mutation))
        if len(nums) % 2:
            nxt.append(nums[-1])
        nums = nxt
    bits = nums[0]
    Bn = len(bits)
    ni = len(members)

    def g(c):
        return 1 if (c <= ni and min(c, k + 1) in Lam) else 0

    # multiplexer tree: level 0 selects on bit 0 between constants
    level = []
    for j in range(1 << (Bn - 1)):
        lo, hi = g(2 * j), g(2 * j + 1)
        o = circ.new()
        c0 = bits[0]
        if c0 is None:
            circ.factors.append(((o,), lambda vals, lo=lo: 1 if vals[0] == lo else 0))
        else:
            circ.factors.append(((o, c0), lambda vals, lo=lo, hi=hi: 1 if vals[0] == (hi if vals[1] else lo) else 0))
        level.append(o)
    for l in range(1, Bn):
        nxt = []
        for j in range(0, len(level), 2):
            lo, hi = level[j], level[j + 1]
            c = bits[l]
            if c is None:
                nxt.append(lo)
                continue
            o = circ.new()
            circ.factors.append(((o, c, lo, hi), lambda vals: 1 if vals[0] == (vals[3] if vals[1] else vals[2]) else 0))
            nxt.append(o)
        level = nxt
    root = level[0]
    circ.factors.append(((root,), lambda vals: 1 if vals[0] == 1 else 0))
    return circ


def eliminate(factors, keep):
    """Exact sum over all variables not in keep of the product of the factors (Boolean
    variables), by greedy variable elimination. Factors are (vars, table dict). Returns a
    table over a tuple of kept variables."""
    facs = [(tuple(vs), dict(tab)) for vs, tab in factors]
    allv = set()
    for vs, _ in facs:
        allv.update(vs)
    elim = [v for v in allv if v not in keep]
    while elim:
        best = None
        for v in elim:
            sc = set()
            for vs, _ in facs:
                if v in vs:
                    sc.update(vs)
            if best is None or len(sc) < best[0]:
                best = (len(sc), v, sc)
        _, v, sc = best
        elim.remove(v)
        inv = [f for f in facs if v in f[0]]
        facs = [f for f in facs if v not in f[0]]
        newvars = tuple(sorted(sc - {v}, key=str))
        tab = {}
        for vals in itertools.product((0, 1), repeat=len(newvars)):
            asg = dict(zip(newvars, vals))
            tot = 0
            for b in (0, 1):
                asg[v] = b
                p = 1
                for vs, t in inv:
                    p *= t[tuple(asg[w] for w in vs)]
                    if p == 0:
                        break
                tot += p
            tab[vals] = tot
        facs.append((newvars, tab))
    return facs


def circuit_weight_table(members, k, Lam, mutation=None):
    """W(x|V_i) for all assignments of the class's vertex variables, by exact elimination."""
    circ = class_circuit(members, k, Lam, mutation)
    factors = []
    max_arity = 0
    for vs, f in circ.factors:
        max_arity = max(max_arity, len(vs))
        tab = {vals: f(vals) for vals in itertools.product((0, 1), repeat=len(vs))}
        factors.append((vs, tab))
    keep = {("x", u) for u in members}
    facs = eliminate(factors, keep)
    W = {}
    for xs in itertools.product((0, 1), repeat=len(members)):
        asg = {("x", u): b for u, b in zip(members, xs)}
        p = 1
        for vs, t in facs:
            p *= t[tuple(asg[w] for w in vs)]
        W[xs] = p
    return W, circ.n_aux, max_arity


def circuit_ycoef(inst, mutation=None):
    n, nbrs, kappa, k = inst["n"], inst["nbrs"], inst["kappa"], inst["k"]
    tables = []
    aux_total = 0
    max_ar = 1
    for i, members in enumerate(inst["cls"]):
        L = inst["Lams"][i]
        if not members:
            if 0 not in L:
                return {}, 0, 1
            continue
        W, na, ar = circuit_weight_table(members, k, L, mutation)
        tables.append((members, W))
        aux_total += na
        max_ar = max(max_ar, ar)
    Y = defaultdict(int)
    for xbits in range(1 << n):
        x = [(xbits >> v) & 1 for v in range(n)]
        p = 1
        for members, W in tables:
            p *= W[tuple(x[u] for u in members)]
            if p == 0:
                break
        if p == 0:
            continue
        U = {v for v in range(n) if x[v]}
        if U and n_components(nbrs, U) == 1:
            Y[(len(U), sum(kappa[v] for v in U))] += p
    return dict(Y), aux_total, max_ar


# ---------------------------------------------------------------------------------------------
# Part D: the circuit of the proof of cor:class-counts in main.tex (column compression by full
# and half adders, weights in increasing order; a multiplexer tree; a last constraint on its
# root), summed by variable elimination, with the counts and widths that the proof states.
# ---------------------------------------------------------------------------------------------

def class_circuit_columns(members, k, Lam, mutation=None):
    """The circuit of the proof for one class. Returns (circ, stats)."""
    circ = Circuit()
    ni = len(members)
    beta = ni.bit_length()  # floor(log2 ni) + 1
    cols = defaultdict(list)
    cols[0] = [("x", u) for u in members]
    ever = defaultdict(int)
    ever[0] = ni
    n_adders = 0
    w = 0
    while w in cols and cols[w]:
        col = cols[w]
        while len(col) >= 3:
            a, b, c = col.pop(), col.pop(), col.pop()
            sv, cv = circ.new(), circ.new()
            if mutation == "carry_or":
                f = lambda t: 1 if (t[3] == (t[0] + t[1] + t[2]) % 2 and t[4] == (1 if t[0] + t[1] + t[2] >= 1 else 0)) else 0
            else:
                f = lambda t: 1 if t[0] + t[1] + t[2] == t[3] + 2 * t[4] else 0
            circ.factors.append(((a, b, c, sv, cv), f))
            col.append(sv)
            cols[w + 1].append(cv)
            ever[w + 1] += 1
            n_adders += 1
        if len(col) == 2 and mutation != "no_half_adder":
            a, b = col.pop(), col.pop()
            sv, cv = circ.new(), circ.new()
            circ.factors.append(((a, b, sv, cv), lambda t: 1 if t[0] + t[1] == t[2] + 2 * t[3] else 0))
            col.append(sv)
            cols[w + 1].append(cv)
            ever[w + 1] += 1
            n_adders += 1
        w += 1
    one_bit_each = all(len(cols[w]) == 1 for w in range(beta)) and all(not cols[w] for w in cols if w >= beta)
    ever_ok = all(ever[w] == ni // (1 << w) for w in range(beta + 2))
    bits = [cols[w][0] if cols[w] else None for w in range(beta)]
    cap = k if mutation == "cap_k" else k + 1

    def g(c):
        return 1 if min(c, cap) in Lam else 0

    n_mux = 0
    level = []
    for p in range(1 << (beta - 1)):
        o = circ.new()
        lo, hi = g(2 * p), g(2 * p + 1)
        if mutation == "mux_swap" and p == 0:
            lo, hi = hi, lo
        circ.factors.append(((bits[0], o), lambda t, lo=lo, hi=hi: 1 if t[1] == (hi if t[0] else lo) else 0))
        level.append(o)
        n_mux += 1
    for l in range(2, beta + 1):
        nxt = []
        for p in range(1 << (beta - l)):
            o = circ.new()
            circ.factors.append(((bits[l - 1], level[2 * p], level[2 * p + 1], o),
                                 lambda t: 1 if t[3] == (t[2] if t[0] else t[1]) else 0))
            nxt.append(o)
            n_mux += 1
        level = nxt
    assert len(level) == 1
    circ.factors.append(((level[0],), lambda t: 1 if t[0] == 1 else 0))
    stats = dict(ni=ni, beta=beta, adders=n_adders, mux=n_mux, gate_vars=circ.n_aux,
                 constraints=len(circ.factors), width=sum(len(vs) for vs, f in circ.factors),
                 arity=max(len(vs) for vs, f in circ.factors), one_bit_each=one_bit_each,
                 ever_ok=ever_ok)
    return circ, stats


def stats_ok(st):
    ni, beta = st["ni"], st["beta"]
    exp_adders = sum(ni // (1 << w) for w in range(1, beta + 1))
    return (st["adders"] == exp_adders and st["adders"] < ni
            and st["mux"] == (1 << beta) - 1 and st["mux"] <= 2 * ni - 1
            and st["gate_vars"] == 2 * st["adders"] + st["mux"]
            and st["constraints"] == st["adders"] + st["mux"] + 1
            and st["width"] <= 5 * st["adders"] + 4 * st["mux"] + 1
            and st["width"] <= 13 * ni - 3
            and st["arity"] <= 5 and st["one_bit_each"] and st["ever_ok"])


def columns_tables(members, k, Lam, mutation=None):
    """For the class: (W, G, stats) where W[xs] is the sum over the gate variables of the
    product of all constraints of the class, and G[xs] the same without the last constraint
    (the number of gate assignments at which all adders and multiplexers have value 1)."""
    circ, st = class_circuit_columns(members, k, Lam, mutation)
    keep = {("x", u) for u in members}

    def table_sum(factors):
        facs = [(vs, {vals: f(vals) for vals in itertools.product((0, 1), repeat=len(vs))})
                for vs, f in factors]
        facs = eliminate(facs, keep)
        out = {}
        for xs in itertools.product((0, 1), repeat=len(members)):
            asg = {("x", u): b for u, b in zip(members, xs)}
            p = 1
            for vs, t in facs:
                p *= t[tuple(asg[w] for w in vs)]
            out[xs] = p
        return out

    W = table_sum(circ.factors)
    G = table_sum(circ.factors[:-1])
    return W, G, st


def columns_ycoef(inst, mutation=None):
    n, nbrs, kappa, k = inst["n"], inst["nbrs"], inst["kappa"], inst["k"]
    tables = []
    total_vars, total_width = n, n
    class_fail = False
    for i, members in enumerate(inst["cls"]):
        L = inst["Lams"][i]
        if not members:
            if 0 not in L:
                return {}, None, True  # all numbers are 0, as the proof says
            continue
        W, G, st = columns_tables(members, k, L, mutation)
        if mutation is None:
            if not stats_ok(st):
                class_fail = True
            for xs in W:
                c = sum(xs)
                if G[xs] != 1 or W[xs] != (1 if min(c, k + 1) in L else 0):
                    class_fail = True
        tables.append((members, W))
        total_vars += st["gate_vars"]
        total_width += st["width"]
    Y = defaultdict(int)
    for xbits in range(1 << n):
        x = [(xbits >> v) & 1 for v in range(n)]
        p = 1
        for members, W in tables:
            p *= W[tuple(x[u] for u in members)]
            if p == 0:
                break
        if p == 0:
            continue
        U = {v for v in range(n) if x[v]}
        if U and n_components(nbrs, U) == 1:
            Y[(len(U), sum(kappa[v] for v in U))] += p
    sizes = (total_vars, total_width, total_vars + total_width + n)
    size_ok = total_vars <= 5 * n and total_width <= 14 * n and sizes[2] <= 20 * n
    return dict(Y), sizes, (not class_fail) and size_ok


# ---------------------------------------------------------------------------------------------
# Structured instances.
# ---------------------------------------------------------------------------------------------

def structured(rng):
    out = []

    def mk(n, edges, cls, k, Lams, kappa=None):
        nbrs = [[] for _ in range(n)]
        for u, v in edges:
            nbrs[u].append(v)
            nbrs[v].append(u)
        return dict(n=n, edges=edges, nbrs=nbrs, cls=cls, k=k, Lams=Lams,
                    kappa=kappa if kappa is not None else [1] * n)

    path7 = [(i, i + 1) for i in range(6)]
    K7 = [(u, v) for u in range(7) for v in range(u + 1, 7)]
    # one class with all 7 vertices and k >= 7: the width counterexample to 3 ceil(log(n+1))
    out.append(mk(7, path7, [list(range(7))], 7, [{3, 4}]))
    out.append(mk(7, K7, [list(range(7))], 9, [set(range(11))]))
    # Graph Motif: colours 0,1,2 with multiplicities (2,1,1), k = max M_i = 2
    out.append(mk(7, path7 + [(0, 3), (2, 5)], [[0, 3, 6], [1, 4], [2, 5]], 2, [{2}, {1}, {1}]))
    # same with k = 1 (then M_i = 2 = k+1 means "at least 2"): differs on some graphs
    out.append(mk(7, K7, [[0, 3, 6], [1, 4], [2, 5]], 1, [{2}, {1}, {1}]))
    # colourful connected sets, k = 1, Lambda = {0,1}
    out.append(mk(6, [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 0)], [[0, 3], [1, 4], [2, 5]], 1,
                  [{0, 1}] * 3))
    # meets every class exactly once, k = 1
    out.append(mk(6, [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5)], [[0, 3], [1, 4], [2, 5]], 1, [{1}] * 3))
    # k = 0 with Lambda = {0,1} (the whole range) and {1} ("meets the class")
    out.append(mk(5, [(0, 1), (1, 2), (2, 3), (3, 4)], [[0, 2], [1, 3], [4]], 0, [{0, 1}, {1}, {1}]))
    # empty classes: one with 0 in Lambda (dropped), one without (all numbers 0)
    out.append(mk(4, [(0, 1), (1, 2), (2, 3)], [[0, 1], [], [2, 3]], 3, [{1, 2}, {0}, {0, 1, 2}]))
    out.append(mk(4, [(0, 1), (1, 2), (2, 3)], [[0, 1], [], [2, 3]], 3, [{1, 2}, {1}, {0, 1, 2}]))
    # isolated vertices, every vertex its own class
    out.append(mk(5, [(0, 1)], [[0], [1], [2], [3], [4]], 4, [{0, 1}] * 5))
    return out


# ---------------------------------------------------------------------------------------------
# Main.
# ---------------------------------------------------------------------------------------------

def main():
    t0 = time.time()
    rng = random.Random(20261225)
    failures = []
    n_inst = 0
    n_joint = 0
    n_k_large = 0
    n_zero = 0
    n_nonzero_y = 0
    width_viol_note = []  # violations of largest <= 3 ceil(log2(n+1))
    max_tot_ratio = 0.0
    mutations = ["cap_ki", "z0_one", "drop_last_in_block", "ki_minus_2", "no_cap"]
    mut_detect = {m: 0 for m in mutations}
    variant_changes = 0
    variant_width_viol = 0
    insts = structured(rng) + [random_instance(rng) for _ in range(8000)]
    for inst in insts:
        n_inst += 1
        n = inst["n"]
        if all(inst["k"] > len(c) for c in inst["cls"]):
            n_k_large += 1
        D = clean(direct(inst))
        Dy = ycoef(D)
        P = clean(component_polynomial(inst, check_mu=True, failures=failures))
        if not P and not D:
            n_zero += 1
        if Dy:
            n_nonzero_y += 1
        if P != D:
            failures.append(("P != direct", inst))
        if ycoef(P) != Dy:
            failures.append(("ycoef != direct", inst))
        if joint_size(inst) <= 20000:
            n_joint += 1
            PJ = clean(component_polynomial_joint(inst))
            if PJ != D:
                failures.append(("joint P != direct", inst))
        # widths
        total, largest, per_class, blocks_ok = widths(inst)
        if not blocks_ok:
            failures.append(("block width > 3 b_i", inst))
        for ni, ki, tot in per_class:
            if tot > 6 * ni + 3 + math.log2(ki + 2) + EPS or tot > 7 * ni + 4 + EPS:
                failures.append(("class width", inst, ni, ki, tot))
        tsum = n + sum(7 * ni + 4 for ni, ki, tot in per_class)
        if total > tsum + EPS or tsum > 12 * n + EPS:
            failures.append(("total width", inst, total))
        max_tot_ratio = max(max_tot_ratio, total / (12 * n))
        if largest > 3 * clog2(n + 2) + EPS:
            failures.append(("largest > 3 ceil(log(n+2))", inst, largest))
        if largest > 3 * clog2(n + 1) + EPS:
            width_viol_note.append((n, [len(c) for c in inst["cls"]], inst["k"], round(largest, 3),
                                    3 * clog2(n + 1)))
        # variant k_i = min{k, n_i - 1}: same counts, width <= 3 ceil(log(n+1))
        PV = clean(component_polynomial(inst, mutation="variant_ni_minus_1"))
        if PV != D:
            variant_changes += 1
        _, largestV, _, _ = widths(inst, mutation="variant_ni_minus_1")
        if largestV > 3 * clog2(n + 1) + EPS:
            variant_width_viol += 1
        # mutations
        for m in mutations:
            PM = clean(component_polynomial(inst, mutation=m))
            if ycoef(PM) != Dy or PM != D:
                mut_detect[m] += 1
    tA = time.time() - t0
    print(f"[A] instances: {n_inst} (k > every class size in {n_k_large}; all numbers 0 in {n_zero}, nonzero coefficient of y in {n_nonzero_y}), "
          f"joint brute force on {n_joint}, failures: {len(failures)}; time {tA:.1f} s")
    print(f"[A] max total width / 12n = {max_tot_ratio:.3f}")
    print(f"[A] note's claim largest width <= 3 ceil(log2(n+1)) violated on {len(width_viol_note)} instances"
          f" (all satisfy 3 ceil(log2(n+2))); examples (n, class sizes, k, largest, bound): "
          f"{width_viol_note[:3]}")
    print(f"[A] variant k_i = min(k, n_i - 1): counts changed on {variant_changes} (must be 0); "
          f"largest width > 3 ceil(log2(n+1)) on {variant_width_viol} (must be 0)")
    print("[A] mutations, instances on which each is detected (must be > 0):")
    for m in mutations:
        print(f"      {m}: {mut_detect[m]}")

    # Part B
    t1 = time.time()
    failsB = []
    nB = 0
    max_aux_ratio = 0.0
    max_arity = 0
    detB = 0
    nonzeroB = 0
    rngB = random.Random(7)
    instsB = structured(rngB) + [random_instance(rngB) for _ in range(4000)]
    for inst in instsB:
        nB += 1
        Dy = ycoef(clean(direct(inst)))
        if Dy:
            nonzeroB += 1
        Y, aux, ar = circuit_ycoef(inst)
        if {k_: v for k_, v in Y.items() if v} != Dy:
            failsB.append(("circuit ycoef != direct", inst))
        max_aux_ratio = max(max_aux_ratio, aux / inst["n"])
        max_arity = max(max_arity, ar)
        YM, _, _ = circuit_ycoef(inst, mutation="drop_final_carry")
        if {k_: v for k_, v in YM.items() if v} != Dy:
            detB += 1
    print(f"[B] adder-circuit instances (Boolean variables only): {nB} ({nonzeroB} with nonzero coefficient of y), failures: {len(failsB)}; "
          f"max arity {max_arity} (must be <= 5); max auxiliary variables per vertex {max_aux_ratio:.2f}; "
          f"mutation drop_final_carry detected on {detB} (must be > 0); time {time.time() - t1:.1f} s")

    # Part C: widths only on larger instances
    t2 = time.time()
    rngC = random.Random(11)
    failsC = []
    violC = 0
    max_ratio_C = 0.0
    max_aux_C = 0.0
    max_ar_C = 0
    for it in range(1500):
        n = rngC.randint(1, 400)
        t = rngC.randint(1, n + 1)
        cls = [[] for _ in range(t)]
        for v in range(n):
            cls[rngC.randrange(t)].append(v)
        k = rngC.choice([0, 1, 2, rngC.randint(3, 50), rngC.randint(51, 10 ** 6)])
        inst = dict(n=n, edges=[], nbrs=[[] for _ in range(n)], cls=cls, k=k,
                    Lams=[{0, 1} for _ in range(t)], kappa=[0] * n)
        total, largest, per_class, blocks_ok = widths(inst)
        tsum = n + sum(7 * ni + 4 for ni, ki, tot in per_class)
        if not blocks_ok or total > tsum + EPS or tsum > 12 * n + EPS:
            failsC.append(("width", n, k))
        if largest > 3 * clog2(n + 2) + EPS:
            failsC.append(("largest > 3 ceil(log(n+2))", n, k, largest))
        if largest > 3 * clog2(n + 1) + EPS:
            violC += 1
        max_ratio_C = max(max_ratio_C, total / (12 * n))
        if it < 300:
            for c in cls:
                if c:
                    circ = class_circuit(c, k, {0, 1})
                    max_aux_C = max(max_aux_C, circ.n_aux / len(c))
                    max_ar_C = max(max_ar_C, max(len(vs) for vs, f in circ.factors))
    # one class with all n vertices, n + 1 a power of two, k >= n
    single = []
    for n in (7, 15, 31, 63, 127, 255):
        inst = dict(n=n, edges=[], nbrs=[[] for _ in range(n)], cls=[list(range(n))], k=n,
                    Lams=[{0}], kappa=[0] * n)
        _, largest, _, _ = widths(inst)
        single.append((n, round(largest, 2), 3 * clog2(n + 1)))
    print(f"[C] width-only instances: 1500 (n <= 400, k <= 10^6), failures: {len(failsC)}; "
          f"max total/12n = {max_ratio_C:.3f}; note's largest-width claim violated on {violC}")
    print(f"[C] one class of n vertices, k = n (n, largest width, 3 ceil(log2(n+1))): {single}")
    print(f"[C] adder circuits: max arity {max_ar_C}, max auxiliary variables per vertex {max_aux_C:.2f}")
    print(f"[C] time {time.time() - t2:.1f} s")

    # Part D: the circuit of the proof of cor:class-counts
    t3 = time.time()
    failsD = []
    nD = 0
    detD = {m: 0 for m in ("carry_or", "no_half_adder", "mux_swap", "cap_k")}
    rngD = random.Random(20261226)
    instsD = structured(rngD) + [random_instance(rngD) for _ in range(3000)]
    max_ratios = [0.0, 0.0, 0.0]
    for inst in instsD:
        nD += 1
        Dy = ycoef(clean(direct(inst)))
        Y, sizes, ok = columns_ycoef(inst)
        if {k_: v for k_, v in Y.items() if v} != Dy:
            failsD.append(("circuit ycoef != direct", inst))
        if not ok:
            failsD.append(("class circuit or size claim", inst))
        if sizes is not None:
            n = inst["n"]
            max_ratios = [max(max_ratios[0], sizes[0] / n), max(max_ratios[1], sizes[1] / n),
                          max(max_ratios[2], sizes[2] / n)]
        for m in detD:
            YM, _, _ = columns_ycoef(inst, mutation=m)
            if {k_: v for k_, v in YM.items() if v} != Dy:
                detD[m] += 1
    # counts and widths alone for large classes
    for ni in list(range(1, 300)) + [511, 512, 513, 1000, 1023, 1024, 4095]:
        _, st = class_circuit_columns(list(range(ni)), ni, {0, 1})
        if not stats_ok(st):
            failsD.append(("large class stats", ni, st))
    print(f"[D] proof circuit (column compression, multiplexer tree): {nD} instances, failures: {len(failsD)}; "
          f"max variables/n {max_ratios[0]:.2f} (<= 5), max total width/n {max_ratios[1]:.2f} (<= 14), "
          f"max S/n {max_ratios[2]:.2f} (<= 20); mutations detected on {detD} (each must be > 0); "
          f"time {time.time() - t3:.1f} s")

    ok = (not failures and not failsB and not failsC and all(mut_detect[m] > 0 for m in mutations)
          and variant_changes == 0 and variant_width_viol == 0 and detB > 0 and max_arity <= 5
          and max_ar_C <= 5 and not failsD and all(v > 0 for v in detD.values()))
    print(f"[result] {'PASS' if ok else 'FAIL'} in {time.time() - t0:.1f} s "
          f"(the violations of the note's largest-width claim are a finding, not a script failure)")
    if failures:
        print("first failures:", failures[:3])
    if failsB:
        print("first Part B failures:", failsB[:3])
    if failsC:
        print("first Part C failures:", failsC[:3])
    if failsD:
        print("first Part D failures:", failsD[:3])
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
