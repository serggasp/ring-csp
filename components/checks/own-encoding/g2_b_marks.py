#!/usr/bin/env python3
"""Check G2b of sec:own-encoding (main.tex): lemmas enc:marks and enc:parity.

Exhaustive over words z in {0,1}^{M_0} with M_0 <= 8, rows of at most 8
positions and sets of at most 3 rows.  Tested:
  B1  enc:marks, first identity: for |z| < k_*, the signed sum over the
      mark sets M contained in the support of z with |M| < k_* is [z=0];
  B2  enc:marks, second identity: for every z, the number of such M with
      |M| = k_* is binom(|z|, k_*);
  B3  enc:parity, the expansion: 1 + sum over the nonempty Y of
      (-1)^|Y| 2^(|Y|-1) prod_{p in Y} z_p equals the indicator that the
      row sum is even, and equals (1 + prod (1-2 z_p))/2;
  B4  enc:parity, the product over a set S of rows: multiplying out the
      expansions reproduces the product of the indicators term by term,
      the coefficient of a choice (Y_s) is +-2^(sum (|Y_s|-1)_+), and it
      is divisible by 2^(sum |Y_s| - |S|) when that exponent is at
      least 0;
  B5  the use made in enc:final-sum step (3): for sum |Y_s| > Y, the
      coefficient is divisible by 2^(Y+1-|S|).
Mutations (each must be detected): M1 the sign (-1)^|M| dropped from
enc:marks, so B1 fails; M2 mark sets of size k_* admitted in the first
identity, so B1 fails on a word of weight k_*; M3 the factor 2^(|Y|-1)
replaced by 2^|Y| in enc:parity, so B3 fails.
Run: python3 -I checks/g2_b_marks.py   Prints "[result] PASS" or "FAIL".
"""
import itertools
import os
import random
import sys
from fractions import Fraction

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from g2_common import binom, weight  # noqa: E402

SEED = 20270206
FAILS = []


def fail(s):
    FAILS.append(s)
    if len(FAILS) <= 15:
        print("  FAIL", s)


def mark_sum(z, k_star, drop_sign=False, allow_k=False):
    supp = [p for p, b in enumerate(z) if b]
    tot = 0
    for j in range(0, (k_star + 1) if allow_k else k_star):
        for M in itertools.combinations(supp, j):
            tot += 1 if drop_sign else (-1) ** len(M)
    return tot


def mark_count_k(z, k_star):
    supp = [p for p, b in enumerate(z) if b]
    return sum(1 for _ in itertools.combinations(supp, k_star))


def parity_terms(row, mutate=False):
    """[(Y, coefficient)] of the expansion of enc:parity, empty set first."""
    out = [(frozenset(), 1)]
    row = sorted(row)
    for j in range(1, len(row) + 1):
        for Y in itertools.combinations(row, j):
            c = (-1) ** j * (1 << (j if mutate else j - 1))
            out.append((frozenset(Y), c))
    return out


def main():
    rnd = random.Random(SEED)
    # B1, B2
    for M0 in range(0, 9):
        for k_star in range(1, 5):
            for bits in itertools.product((0, 1), repeat=M0):
                w = weight(bits)
                if w < k_star:
                    if mark_sum(bits, k_star) != int(w == 0):
                        fail("B1 M0=%d k=%d z=%s" % (M0, k_star, bits))
                if mark_count_k(bits, k_star) != binom(w, k_star):
                    fail("B2 M0=%d k=%d z=%s" % (M0, k_star, bits))
    print("[G2b] B1, B2 exhaustive for M_0 <= 8, k_* <= 4")

    # B3, B4, B5
    nsets = 0
    for M0 in (4, 6, 8):
        for _ in range(40):
            nrows = rnd.randint(1, 3)
            rows = [frozenset(p for p in range(M0) if rnd.random() < 0.5)
                    for _ in range(nrows)]
            exps = [parity_terms(r) for r in rows]
            for bits in itertools.product((0, 1), repeat=M0):
                truth = 1
                for r in rows:
                    truth *= int(sum(bits[p] for p in r) % 2 == 0)
                for r, ex in zip(rows, exps):
                    direct = (1 + prodz(r, bits, neg=True)) // 2
                    v = sum(c * prodz(Y, bits) for Y, c in ex)
                    if v != int(sum(bits[p] for p in r) % 2 == 0) \
                            or direct != v:
                        fail("B3")
                tot = 0
                for choice in itertools.product(*exps):
                    coef = 1
                    for _Y, c in choice:
                        coef *= c
                    val = 1
                    for Y, _c in choice:
                        val *= prodz(Y, bits)
                    tot += coef * val
                    e = sum(max(len(Y) - 1, 0) for Y, _c in choice)
                    if abs(coef) != 1 << e:
                        fail("B4 coefficient")
                    sy = sum(len(Y) for Y, _c in choice)
                    if sy >= nrows and coef % (1 << (sy - nrows)) != 0:
                        fail("B4 divisibility")
                    for Y in range(0, 6):
                        if sy > Y and Y + 1 - nrows >= 0 \
                                and coef % (1 << (Y + 1 - nrows)) != 0:
                            fail("B5")
                if tot != truth:
                    fail("B4 product")
            nsets += 1
    print("[G2b] B3, B4, B5 on %d sets of rows, all words" % nsets)

    # mutations
    det = []
    bad = False
    for bits in itertools.product((0, 1), repeat=5):
        if weight(bits) < 3 and mark_sum(bits, 3, drop_sign=True) \
                != int(weight(bits) == 0):
            bad = True
    det.append(("M1 sign dropped", bad))
    bad = False
    for bits in itertools.product((0, 1), repeat=5):
        if mark_sum(bits, 3, allow_k=True) != int(weight(bits) == 0):
            bad = True
    det.append(("M2 marks of size k_* admitted", bad))
    bad = False
    row = frozenset((0, 1, 2))
    for bits in itertools.product((0, 1), repeat=4):
        v = sum(c * prodz(Y, bits) for Y, c in parity_terms(row, True))
        if v != int(sum(bits[p] for p in row) % 2 == 0):
            bad = True
    det.append(("M3 2^|Y| for 2^(|Y|-1)", bad))
    for name, found in det:
        if not found:
            fail("mutation not detected: %s" % name)
    print("[G2b] mutations detected:",
          ", ".join(n for n, f in det if f))
    print("[result] %s" % ("FAIL" if FAILS else "PASS"))
    return 1 if FAILS else 0


def prodz(Y, bits, neg=False):
    p = 1
    for q in Y:
        p *= (1 - 2 * bits[q]) if neg else bits[q]
    return p


if __name__ == "__main__":
    sys.exit(main())
