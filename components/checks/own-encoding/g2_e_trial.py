#!/usr/bin/env python3
"""Check G2e of sec:own-encoding (main.tex): lemma enc:trial-sum.

The pipeline of check G2d, with the changes of enc:trial-sum: no fields
and no spanning tree, so no tree tests and Q' = 0; mark sets of size
exactly k_* with sign +1; H_b in place of H'_b; the trial caps
Y^tr(S) = H_b + |S| (trial (K2)) and R^0_pf (trial (K3)); and mu' = 0.
The numbers at mu' = 0 (Y^0_max, q^0_max, Q'^0, H^0_pf, M^0_pf, R^0_pf,
E^0_G, K^0_G) are those of sec:own-encoding (main.tex), computed by
g2_d_final.paper_numbers from H_b, n_rw (the number of rows of the
instance), M_tr and L_max = n_rw ceil(M_0/k_*).  The records, their error words and their check programs are
those of g2_d_final (one word comparison per position, one accepted
outcome), and C(S) is computed by brute force over the records.
Tested, for every set S of rows of the instance:
  E1  step (1): the sum over the records and the mark sets of size k_*
      with the row indicators equals C(S) exactly (enc:marks);
  E2  step (3): every tuple of the parity expansion has an integer
      value divisible by 2^{max(0, sum|Y| - |S|)}, and the discarded
      part, and every discarded tuple, is a multiple of 2^{H_b+1};
  E3  step (4): the transcripts are exact;
  E4  steps (5), (6): the l_1-norm is at most 2^{H^0_pf}, the truncation
      at R^0_pf errs by at most 1/16, the codes reproduce the value, and
      the sum over the cases rounded and reduced modulo 2^{H_b+1} is C(S);
      every case has -E^0_G <= e <= Y^0_max and count below 2^{K^0_G};
  E5  the numbers: at most q^tr = k_* + Y^tr requested positions,
      Y^tr <= Y^0_max - Q'^0, q^tr <= q^0_max and L(S) <= L_max.
Mutations (each must be detected):
  M1  mark sets of size below k_* admitted: the rounded sum is then not
      C(S);
  M2  the cap Y_max^tr lowered by 2, below H_b + |S|: a discarded tuple
      is then not a multiple of 2^{H_b+1}.
Run: python3 -I checks/g2_e_trial.py   Prints "[result] PASS" or "FAIL".
"""
import itertools
import os
import random
import sys
from fractions import Fraction

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from g2_common import (binom, clog2, code_cases, conv, delta,  # noqa: E402
                       passes, trial_count, weight)
from g2_d_final import (W_PF, locally_consistent, make_instance,  # noqa: E402
                        prefix_tests, subsets, markz, expo, paper_numbers)

SEED = 20270209
FAILS = []
STATS = dict(inst=0, sets=0, tuples=0, disc=0)


def fail(s):
    FAILS.append(s)
    if len(FAILS) <= 15:
        print("  FAIL", s)


def trial_pipeline(inst, rows, drop_k=False, cap_delta=0):
    M0, k_star = inst['M0'], inst['k_star']
    S = len(rows)
    n_rw = len(inst['rows'])
    M_tr = len(inst['recs'][0]['pairs'][0][1])
    sizes = range(k_star) if drop_k else [k_star]
    msets = [frozenset(c) for j in sizes
             for c in itertools.combinations(range(M0), j)]
    # ---- step (1)
    s1, norm1 = 0, 0
    for rec in inst['recs']:
        z = rec['z']
        ri = 1 if all(passes(z, r) for r in rows) else 0
        for M in msets:
            norm1 += markz(M, z)
            s1 += ri * markz(M, z)
    H_b = clog2(max(1, norm1))
    pn = paper_numbers(H_b, n_rw, M_tr, M0, k_star)
    Y_tr = H_b + S
    Y_max = Y_tr - cap_delta
    q_tr = k_star + Y_tr
    L_S = sum(len(r) for r in rows)
    if Y_tr > pn['Y_max'] - pn['Qp'] or q_tr > pn['q_max'] \
            or L_S > pn['L_max']:
        fail("E5 trial numbers above the numbers at mu'=0")
    R_pf = pn['R_pf']
    norm5 = 0
    # ---- steps (3)-(6)
    s3, disc, disc_bad, s4, s5 = Fraction(0), Fraction(0), 0, \
        Fraction(0), Fraction(0)
    cases = {}
    for rec in inst['recs']:
        z, prog = rec['z'], rec['prog']
        lct = []
        for p in range(M0):
            x, y, acc = prog[p]
            lct.append([(x, y, prefix_tests(x, y, W_PF, acc))]
                       if locally_consistent(x, y, W_PF, acc) else [])
        for M in msets:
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
                val = Fraction(coef * zz)
                if val.denominator != 1:
                    fail("E2 not an integer")
                if val % (1 << max(0, tot - S)) != 0:
                    fail("E2 divisibility")
                STATS['tuples'] += 1
                if tot > Y_max:
                    disc += val
                    STATS['disc'] += 1
                    if (val / (1 << (H_b + 1))).denominator != 1:
                        disc_bad += 1
                    continue
                s3 += val
                if len(req) > q_tr:
                    fail("E5 too many requested positions")
                for pick in itertools.product(*[lct[p] for p in sorted(req)]):
                    pts = [pt for _x, _y, ptl in pick for pt in ptl]
                    v = Fraction(1)
                    for a, b, w in pts:
                        v *= int(a == b)
                    s4 += coef * v
                    norm5 += abs(coef)
                    for gp in itertools.product(
                            *[range(1, w + 1) for _a, _b, w in pts]):
                        if sum(gp) > R_pf:
                            continue
                        dv = Fraction(1)
                        cpf = {(1, 0): 1}
                        for (a, b, w), rho in zip(pts, gp):
                            dv *= delta(a, b, w, rho)
                            cpf = conv(cpf, code_cases(a, b, w, rho))
                        s5 += coef * dv
                        for (sg, e), n in cpf.items():
                            key = (sg * (1 if coef >= 0 else -1),
                                   expo(coef) - e)
                            cases[key] = cases.get(key, 0) + n
    return dict(s1=s1, s3=s3, disc=disc, disc_bad=disc_bad, s4=s4, s5=s5,
                cases=cases, H_b=H_b, Y_max=Y_max, q_tr=q_tr, S=S,
                norm5=norm5, pn=pn)


def main():
    rnd = random.Random(SEED)
    det_m1 = det_m2 = False
    for _ in range(6):
        inst = make_instance(rnd)
        STATS['inst'] += 1
        allrows = inst['rows']
        for k in range(len(allrows) + 1):
            for rows in itertools.combinations(allrows, k):
                rows = list(rows)
                if not rows:
                    continue
                STATS['sets'] += 1
                out = trial_pipeline(inst, rows)
                C = trial_count(inst['recs'] and
                                [r['z'] for r in inst['recs']], rows,
                                inst['k_star'])
                if out['s1'] != C:
                    fail("E1 %s != %s" % (out['s1'], C))
                if out['s3'] + out['disc'] != out['s1']:
                    fail("E2 expansion not exact")
                if out['disc_bad']:
                    fail("E2 a discarded tuple is not a multiple")
                if out['s4'] != out['s3']:
                    fail("E3 transcripts not exact")
                if abs(out['s5'] - out['s4']) > Fraction(1, 16):
                    fail("E4 truncation error")
                pn = out['pn']
                if out['norm5'] > (1 << pn['H_pf']):
                    fail("E4 l_1-norm above 2^{H^0_pf}")
                for (sg, e), n in out['cases'].items():
                    if e > pn['Y_max'] or e < -pn['E_G']:
                        fail("E4 case exponent out of range")
                    if n < 0 or n >= (1 << pn['K_G']):
                        fail("E4 count outside [0, 2^{K^0_G})")
                tot = sum(Fraction(sg * n) * Fraction(2) ** e
                          for (sg, e), n in out['cases'].items())
                if tot != out['s5']:
                    fail("E4 codes do not reproduce the value")
                if int(tot + Fraction(1, 2)) % (1 << (out['H_b'] + 1)) != C:
                    fail("E4 rounding")
                m1 = trial_pipeline(inst, rows, drop_k=True)
                t1 = sum(Fraction(sg * n) * Fraction(2) ** e
                         for (sg, e), n in m1['cases'].items())
                if int(t1 + Fraction(1, 2)) % (1 << (m1['H_b'] + 1)) != C:
                    det_m1 = True
                m2 = trial_pipeline(inst, rows, cap_delta=2)
                if m2['disc_bad']:
                    det_m2 = True
    print("[G2e] %d instances, %d sets of rows, %d tuples (%d discarded)"
          % (STATS['inst'], STATS['sets'], STATS['tuples'], STATS['disc']))
    if not det_m1:
        fail("mutation M1 (marks of size below k_*) not detected")
    if not det_m2:
        fail("mutation M2 (the cap lowered below H_b + |S|) not detected")
    print("[G2e] mutations detected: M1 %s, M2 %s" % (det_m1, det_m2))
    print("[result] %s" % ("FAIL" if FAILS else "PASS"))
    return 1 if FAILS else 0


if __name__ == "__main__":
    sys.exit(main())
