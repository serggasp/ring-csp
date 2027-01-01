#!/usr/bin/env python3
"""Check G2d of sec:own-encoding (main.tex): lemma enc:final-sum, steps (1)-(6) in exact
rationals on synthetic terms.

A synthetic instance has M_0 positions, a set S_b of nu rows, and a list
of records.  A record carries an error word z, one check program per
position (one word comparison of two words of width w_pf, accepting one
outcome, so that z_p is the output and the locally consistent
transcripts with all prefix tests holding number z_p, as enc:transcript
says) and a list of pairs (f, T), each with a value t in
{0,...,2^mu'-1} standing for [pin-consistent][F(f,T)=F] omega_A(f) and
with the tree tests of its non-tree edges, on words of width w_tr with
random outcomes (false trees included).  S_{b,F} is the sum of t over
the records with z = 0 and the pairs whose tree tests all hold.

The rows are not chosen by enc:rows here (that is check G2a): any set of
rows with properties (a) and (b) of enc:rows makes the steps of
enc:final-sum valid, and the script rejects an instance whose rows do
not have them.  As in check F1e, the numbers are the least values the
proof allows, H' being ceil(log2) of the true l_1-norm of step (1).  The
caps are then those of sec:own-encoding (main.tex) (R_tr, Q' = R_tr + M_tr lambda_nu^G,
Y_max, q_max, L_max = n_rw ceil(M_0/k_*), H_pf, M_pf, R_pf, E_G, K_G by
its formulas, see paper_numbers), and a second run uses the least values
(Q' the true denominator bound, Y_max = H' + nu + Q', L_rows in H_pf), so
that (K2) discards tuples and D3 tests them.  Tested:
  D1  step (1): the sum over records, pairs and mark sets with the row
      indicators equals S_{b,F} exactly;
  D2  step (2): the truncation of the tree tests differs by at most 1/16
      (at these widths every grade tuple is kept, so it is exact), and
      the retained products have denominators dividing 2^{Q'};
  D3  step (3): the parity expansion is exact, and every tuple has
      value * 2^{Q'} an integer divisible by 2^{max(0, sum|Y| - nu)},
      so that a tuple with sum|Y| > Y_max is a multiple of 2^{H'+1};
      every discarded tuple, and the discarded part, is a multiple of
      2^{H'+1} (at both sets of caps); the paper's values are at least
      the least ones, and L_rows <= L_max;
  D4  step (4): replacing the factors z_p of the requested positions by
      their transcripts is exact, and a term has at most q_max requested
      positions;
  D5  step (5): the l_1-norm is at most 2^{H_pf} for the H_pf of
      sec:own-encoding and for its least valid value, and the truncation of
      the prefix tests differs by at most 1/16;
  D6  step (6): the codes summed per grade into Delta_rho reproduce the
      value, the sum over the cases of sigma 2^e N_{sigma,e} rounded and
      reduced modulo 2^{H'+1} is S_{b,F}, every case has -E_G <= e <=
      Y_max, and 0 <= N_{sigma,e} < 2^{K_G}.
Mutations (each must be detected):
  M1  (K2) with Q' omitted, that is the cap Y' = H' + nu: a discarded
      tuple is then not a multiple of 2^{H'+1} on some instance (the
      discarded part itself can stay one by cancellation, so the test is
      made tuple by tuple, as the proof argues);
  M2  the prefix tests truncated at the number of prefix tests, below
      the bound of lem:truncation: the error exceeds 1/16 somewhere.
Run: python3 -I checks/g2_d_final.py   Prints "[result] PASS" or "FAIL".
"""
import itertools
import math
import os
import random
import sys
from fractions import Fraction

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from g2_common import (binom, clog2, code_cases, code_denominator_bound,  # noqa
                       conv, delta, loads, passes, weight)

SEED = 20270208
FAILS = []
STATS = dict(inst=0, terms=0, kept=0, disc=0, falsepair=0, falserec=0)


def fail(s):
    FAILS.append(s)
    if len(FAILS) <= 15:
        print("  FAIL", s)


# --------------------------------------------------------------- instances
W_TR = 2           # width of a tree test
W_PF = 2           # width of the words of a check program
MU = 1             # mu', so t in {0, 1}


def outcomes(w):
    return ['eq'] + [('d', j, b) for j in range(1, w + 1) for b in (0, 1)]


def true_outcome(x, y, w):
    for j in range(1, w + 1):
        bx = (x >> (w - j)) & 1
        by = (y >> (w - j)) & 1
        if bx != by:
            return ('d', j, bx)
    return 'eq'


def prefix_tests(x, y, w, out):
    """The prefix tests of the transcript claiming `out`: (x, y, width)."""
    if out == 'eq':
        return [(x, y, w)]
    _, j, _b = out
    if j == 1:
        return []
    sh = w - (j - 1)
    return [(x >> sh, y >> sh, j - 1)]


def locally_consistent(x, y, w, out):
    if out == 'eq':
        return True
    _, j, b = out
    bx = (x >> (w - j)) & 1
    by = (y >> (w - j)) & 1
    return bx == b and by == 1 - b


def make_instance(rnd, M0=6, k_star=2, nu=2, nrec=4, npair=3, ntest=1):
    for _ in range(400):
        rows = []
        while len(rows) < nu:
            r = frozenset(rnd.sample(range(M0), -(-M0 // k_star)))
            if r not in rows:
                rows.append(r)
        recs = []
        for i in range(nrec):
            if i == 0:
                z = tuple([0] * M0)
            elif i == 1:
                z = tuple([1] * M0)
            else:
                z = tuple(int(rnd.random() < 0.4) for _ in range(M0))
            prog = []
            for p in range(M0):
                x = rnd.randrange(1 << W_PF)
                if z[p]:
                    y = rnd.randrange(1 << W_PF)
                    acc = true_outcome(x, y, W_PF)
                else:
                    while True:
                        y = rnd.randrange(1 << W_PF)
                        acc = rnd.choice(outcomes(W_PF))
                        if acc != true_outcome(x, y, W_PF):
                            break
                prog.append((x, y, acc))
            pairs = []
            for _ in range(npair):
                tests = []
                for _t in range(ntest):
                    a = rnd.randrange(1 << W_TR)
                    b = a if rnd.random() < 0.5 else rnd.randrange(1 << W_TR)
                    tests.append((a, b))
                pairs.append((1 if rnd.random() < 0.7 else 0, tests))
            recs.append(dict(z=z, prog=prog, pairs=pairs))
        inst = dict(M0=M0, k_star=k_star, rows=rows, recs=recs)
        if rows_ok(inst):
            return inst
    raise RuntimeError("no instance with rows as in enc:rows")


def rows_ok(inst):
    """(a) and (b) of enc:rows for the records of the instance."""
    for rec in inst['recs']:
        z = rec['z']
        p = all(passes(z, r) for r in inst['rows'])
        if p and weight(z) >= inst['k_star']:
            return False
        if weight(z) == 0 and not p:
            return False
    return True


# ------------------------------------------------------------- the pipeline
def marks(M0, k_star):
    for j in range(k_star):
        for M in itertools.combinations(range(M0), j):
            yield frozenset(M)


def s_true(inst):
    tot = 0
    for rec in inst['recs']:
        if weight(rec['z']):
            continue
        for t, tests in rec['pairs']:
            if all(a == b for a, b in tests):
                tot += t
    return tot


def grade_tuples(ntests, w, R):
    for g in itertools.product(range(1, w + 1), repeat=ntests):
        if sum(g) <= R:
            yield g


def paper_numbers(H1, nu, M_tr, M0, k_star):
    """The numbers of sec:own-encoding (main.tex) (paragraph before enc:def-terms) with
    H' = H1, n_rw = nu, lambda_nu^G = ceil(log 2 w_tr), L_max = n_rw *
    ceil(M_0/k_*), c_tr*lambda replaced by the largest transcript of the
    synthetic programs (claimed outcome ceil(log 2w)+1 bits and two claimed
    bits) and 2c_0(h+1) by 1, the most prefix tests of one transcript."""
    lam = clog2(2 * W_TR)
    ctrl = clog2(2 * W_PF) + 1 + 2
    R_tr = 2 * (H1 + 4 * M_tr + 4)
    Qp = R_tr + M_tr * lam
    Y_max = H1 + nu + Qp
    q_max = k_star - 1 + Y_max
    L_max = nu * (-(-M0 // k_star))
    logt = 0 if L_max == 0 else math.ceil(
        Y_max * math.log2(math.e * (L_max + Y_max) / Y_max))
    H_pf = (H1 + 2 * R_tr + M_tr * (lam + 3) + 2 * Y_max + logt
            + q_max * (ctrl + 1))
    M_pf = q_max
    R_pf = 2 * (H_pf + 4 * M_pf + 4)
    E_G = Qp + R_pf + q_max * ctrl
    K_G = (H_pf + 2 * R_tr + M_tr * (2 * lam + 1) + 3 * R_pf
           + 2 * q_max * ctrl + M_pf)
    return dict(R_tr=R_tr, Qp=Qp, Y_max=Y_max, q_max=q_max, L_max=L_max,
                H_pf=H_pf, M_pf=M_pf, R_pf=R_pf, E_G=E_G, K_G=K_G)


def pipeline(inst, y_cap=None, r_pf_small=False, paper=True):
    """Steps (1)-(6).  Returns a dict of the stage values, the case
    counts, the discarded part and the diagnostics.  With paper=True the
    caps are those of sec:own-encoding (main.tex); otherwise the least values the proof
    allows (true denominators in Q', true row lengths)."""
    M0, k_star, rows = inst['M0'], inst['k_star'], inst['rows']
    nu = len(rows)
    lam_tr = clog2(2 * W_TR)
    # ---- step (1)
    s1 = 0
    norm1 = 0
    ntriples = 0
    for rec in inst['recs']:
        z = rec['z']
        rowind = all(passes(z, r) for r in rows)
        for t, tests in rec['pairs']:
            ntriples += 1
            treeval = 1 if all(a == b for a, b in tests) else 0
            for M in marks(M0, k_star):
                zz = 1
                for p in M:
                    zz *= z[p]
                c = (-1) ** len(M) * (1 if rowind else 0) * zz * t
                norm1 += abs(c)
                s1 += c * treeval
    H1 = clog2(max(1, norm1))
    M_tr = len(inst['recs'][0]['pairs'][0][1])
    R_tr = 2 * (H1 + 4 * M_tr + 4)
    Qp = M_tr * max(code_denominator_bound(W_TR, r)
                    for r in range(1, W_TR + 1))
    Y_max = H1 + nu + Qp if y_cap is None else y_cap
    q_max = k_star - 1 + Y_max
    L_rows = sum(len(r) for r in rows)
    B_tr = 2          # at most one claimed outcome per program, so <= 2
    H_pf = (H1 + R_tr
            + math.ceil(Y_max * math.log2(math.e * (L_rows + Y_max) / Y_max))
            + Y_max + q_max * clog2(B_tr + 1))
    M_pf = q_max * 1  # at most one prefix test per transcript here
    R_pf = 2 * (H_pf + 4 * M_pf + 4)
    E_G = Qp + R_pf + q_max * clog2(2 * W_PF)
    least = dict(Qp=Qp, Y_max=Y_max, H_pf=H_pf, R_pf=R_pf, E_G=E_G)
    pn = paper_numbers(H1, nu, M_tr, M0, k_star)
    if paper:
        Qp, q_max, H_pf, M_pf, R_pf, E_G = (pn['Qp'], pn['q_max'],
                                            pn['H_pf'], pn['M_pf'],
                                            pn['R_pf'], pn['E_G'])
        Y_max = pn['Y_max'] if y_cap is None else y_cap
        if y_cap is not None:
            q_max = k_star - 1 + y_cap
    # ---- steps (2)-(6), term by term
    s2 = Fraction(0)
    s3_keep = Fraction(0)
    s3_disc = Fraction(0)
    disc_bad = 0
    s4 = Fraction(0)
    s5 = Fraction(0)
    cases = {}
    norm5 = 0
    nprefmax = 0
    for rec in inst['recs']:
        z, prog = rec['z'], rec['prog']
        # the locally consistent transcripts of each position
        lct = []
        for p in range(M0):
            x, y, acc = prog[p]
            ts = [prefix_tests(x, y, W_PF, acc)] \
                if locally_consistent(x, y, W_PF, acc) else []
            lct.append([(x, y, pt) for pt in ts])
            got = sum(1 for _x, _y, pt in lct[p]
                      if all(a == b for a, b, _w in pt))
            if got != z[p]:
                fail("transcripts of a position do not count z_p")
        for t, tests in rec['pairs']:
            for M in marks(M0, k_star):
                sgn = (-1) ** len(M)
                for g in grade_tuples(M_tr, W_TR, R_tr):
                    dtree = Fraction(1)
                    den = 0
                    ctree = {(1, 0): 1}
                    for (a, b), rho in zip(tests, g):
                        dtree *= delta(a, b, W_TR, rho)
                        den += code_denominator_bound(W_TR, rho)
                        ctree = conv(ctree, code_cases(a, b, W_TR, rho))
                    if den > Qp:
                        fail("D2 denominator above Q'")
                    if dtree != 0 and (dtree * (1 << Qp)).denominator != 1:
                        fail("D2 denominator not dividing 2^Q'")
                    rowprod = 1
                    for r in rows:
                        rowprod *= int(sum(z[p] for p in r) % 2 == 0)
                    s2 += sgn * markz(M, z) * t * rowprod * dtree
                    # ---- step (3): the parity expansion
                    for ys in itertools.product(*[subsets(r) for r in rows]):
                        tot = sum(len(y) for y in ys)
                        coef = 1
                        for y in ys:
                            if y:
                                coef *= (-1) ** len(y) * (1 << (len(y) - 1))
                        req = set(M)
                        for y in ys:
                            req |= set(y)
                        zz = markz(M, z)
                        for y in ys:
                            zz *= markz(y, z)
                        val = sgn * coef * zz * t * dtree
                        chk = val * (1 << Qp)
                        if chk.denominator != 1:
                            fail("D3 not an integer after 2^Q'")
                        d = max(0, tot - nu)
                        if chk % (1 << d) != 0:
                            fail("D3 divisibility")
                        STATS['terms'] += 1
                        if tot > Y_max:
                            s3_disc += val
                            STATS['disc'] += 1
                            if (val / (1 << (H1 + 1))).denominator != 1:
                                disc_bad += 1
                            continue
                        STATS['kept'] += 1
                        s3_keep += val
                        if len(req) > q_max:
                            fail("D4 too many requested positions")
                        # ---- step (4): transcripts
                        base = sgn * coef * t
                        for pick in itertools.product(
                                *[lct[p] for p in sorted(req)]):
                            pts = [pt for _x, _y, ptl in pick for pt in ptl]
                            nprefmax = max(nprefmax, len(pts))
                            v = Fraction(1)
                            for a, b, w in pts:
                                v *= int(a == b)
                            s4 += base * dtree * v
                            norm5 += abs(base * dtree)
                            # ---- step (5): truncate the prefix tests
                            Rp = len(pts) if r_pf_small else R_pf
                            for gp in itertools.product(
                                    *[range(1, w + 1) for _a, _b, w in pts]):
                                if sum(gp) > Rp:
                                    continue
                                dv = Fraction(1)
                                cpf = ctree
                                for (a, b, w), rho in zip(pts, gp):
                                    dv *= delta(a, b, w, rho)
                                    cpf = conv(cpf, code_cases(a, b, w, rho))
                                s5 += base * dtree * dv
                                # ---- step (6): collect by case
                                for (sg, e), n in cpf.items():
                                    key = (sg * (1 if base >= 0 else -1),
                                           expo(base) - e)
                                    if t and n:
                                        cases[key] = cases.get(key, 0) \
                                            + n * t
    return dict(s1=s1, s2=s2, s3=s3_keep, disc=s3_disc, s4=s4, s5=s5,
                cases=cases, H1=H1, Qp=Qp, Y_max=Y_max, q_max=q_max,
                R_tr=R_tr, nu=nu, norm1=norm1, norm5=norm5, H_pf=H_pf,
                disc_bad=disc_bad,
                M_pf=M_pf, R_pf=R_pf, E_G=E_G, L_rows=L_rows,
                ntriples=ntriples, nprefmax=nprefmax, M_tr=M_tr,
                least=least, paper=pn)


def expo(base):
    """base is +-2^e times an odd number or 0; returns e of the power of
    two in the parity coefficient (base = sign * 2^e * t)."""
    b = abs(base)
    if b == 0:
        return 0
    e = 0
    while b % 2 == 0:
        b //= 2
        e += 1
    return e


def subsets(s):
    s = sorted(s)
    out = []
    for j in range(len(s) + 1):
        for c in itertools.combinations(s, j):
            out.append(frozenset(c))
    return out


def markz(M, z):
    v = 1
    for p in M:
        v *= z[p]
    return v


def main():
    rnd = random.Random(SEED)
    ninst = 10
    det_m1 = False
    det_m2 = False
    for _ in range(ninst):
        inst = make_instance(rnd)
        STATS['inst'] += 1
        out = pipeline(inst)
        st = s_true(inst)
        # the paper's numbers are at least the least valid values, and
        # L_rows <= L_max
        pn, lv = out['paper'], out['least']
        for key in ('Qp', 'Y_max', 'H_pf', 'R_pf', 'E_G'):
            if pn[key] < lv[key]:
                fail("paper value %s below its least valid value" % key)
        if out['L_rows'] > pn['L_max']:
            fail("L_rows above L_max")
        # the least values: (K2) at the least cap discards tuples, which
        # D3 tests; the same tests for this second run
        lo = pipeline(inst, paper=False)
        if lo['disc_bad'] or lo['s3'] + lo['disc'] != lo['s2']:
            fail("D3 at the least cap Y_max = H' + nu + Q'_true")
        if lo['s4'] != lo['s3'] or abs(lo['s5'] - lo['s4']) > Fraction(1, 16):
            fail("D4/D5 at the least values")
        if lo['norm5'] > (1 << lo['H_pf']):
            fail("D5 l_1-norm above the least H_pf")
        # D1
        if out['s1'] != st:
            fail("D1 step (1) %s != %s" % (out['s1'], st))
        # D2
        if abs(out['s2'] - out['s1']) > Fraction(1, 16):
            fail("D2 truncation error")
        # D3
        if out['s3'] + out['disc'] != out['s2']:
            fail("D3 parity expansion not exact")
        if out['disc'] != 0 and \
                (out['disc'] / (1 << (out['H1'] + 1))).denominator != 1:
            fail("D3 discarded part not a multiple of 2^(H'+1)")
        if out['disc_bad']:
            fail("D3 a discarded tuple is not a multiple of 2^(H'+1)")
        # D4, D5
        if out['s4'] != out['s3']:
            fail("D4 transcripts not exact")
        if abs(out['s5'] - out['s4']) > Fraction(1, 16):
            fail("D5 second truncation error")
        if out['norm5'] > (1 << out['H_pf']):
            fail("D5 l_1-norm above 2^H_pf")
        # D6
        tot = sum(Fraction(sg * n, 1) * Fraction(2) ** e
                  for (sg, e), n in out['cases'].items())
        if tot != out['s5']:
            fail("D6 codes do not reproduce the value: %s != %s"
                 % (tot, out['s5']))
        rounded = int(tot + Fraction(1, 2)) % (1 << (out['H1'] + 1))
        if rounded != st:
            fail("D6 rounding gives %s, not %s" % (rounded, st))
        E_G = out['E_G']
        if out['nprefmax'] > out['M_pf']:
            fail("D5 more prefix tests than M_pf")
        for (sg, e), n in out['cases'].items():
            if e > out['Y_max'] or e < -E_G:
                fail("D6 case exponent %d out of [-%d, %d]"
                     % (e, E_G, out['Y_max']))
            if n < 0 or n >= (1 << pn['K_G']):
                fail("D6 count outside [0, 2^K_G)")
        # M1: the cap without Q'
        mut = pipeline(inst, y_cap=out['H1'] + out['nu'], paper=False)
        if mut['disc_bad'] or (mut['disc'] != 0 and
                               (mut['disc'] / (1 << (out['H1'] + 1))
                                ).denominator != 1):
            det_m1 = True
        # M2: the prefix tests truncated below the bound
        m2 = pipeline(inst, r_pf_small=True, paper=False)
        if abs(m2['s5'] - m2['s4']) > Fraction(1, 16):
            det_m2 = True
    print("[G2d] %d instances, %d tuples (%d kept, %d discarded by (K2))"
          % (STATS['inst'], STATS['terms'], STATS['kept'], STATS['disc']))
    if not det_m1:
        fail("mutation M1 ((K2) without Q') not detected")
    if not det_m2:
        fail("mutation M2 (truncation below the bound) not detected")
    print("[G2d] mutations detected: M1 %s, M2 %s" % (det_m1, det_m2))
    print("[result] %s" % ("FAIL" if FAILS else "PASS"))
    return 1 if FAILS else 0


if __name__ == "__main__":
    sys.exit(main())
