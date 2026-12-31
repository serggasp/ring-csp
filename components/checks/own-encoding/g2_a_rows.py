#!/usr/bin/env python3
"""Check G2a of sec:own-encoding (main.tex): lemma enc:rows.

A multiset of error words in {0,1}^{M_0} stands for the records of
R_b (zero words included), and the trial count C(S) of enc:def-rows is
computed by brute force over it.  The deterministic procedure of
enc:rows is run exactly: at every step all (2 M_0)^d candidates are
enumerated (d = ceil(M_0/k_*) pairs of a position and a coefficient),
grouped by the row they give, and the candidate minimising Phi in the
fixed order of candidates is added.  H_b is the least integer with
C(empty) <= 2^{H_b}, so nu = 3(H_b+2) is as small as the lemma allows.
Tested, with M_0 <= 10 and k_* <= 5:
  A1  Phi(S_j) <= 2 after every step (and Phi(empty) <= 2);
  A2  the mean of Phi(S_j u {s}) over the candidates is at most Phi(S_j),
      and its two halves separately: the mean of C(S_j u {s}) is at most
      (3/4) C(S_j) (A2c) and the mean of sum_p 2^ld(p) is at most
      (1+2/k_*) times its value in S_j (A2l).  These are the two
      conditional-expectation steps of the proof;
  A3  after nu rows, C = 0 and every word passing every row has weight
      below k_* (claim (a));
  A4  every zero word passes every row (claim (b));
  A5  every row has at most ceil(M_0/k_*) positions, and every load, in
      every set S_j u {s} evaluated and in the final set, is at most
      ld_max = 2 + ceil(log_2 M_0) + ceil(3 nu/k_*) (claim (c));
  A6  the two probabilities of the proof, computed exactly over the
      candidates: a word of weight at least k_* has even row sum with
      probability at most 3/4, and a position enters a candidate row
      with probability at most 1/k_*;
  A7  the case M_0 < k_*: nu = 0 and every word has weight below k_*.
Mutation (must be detected): ceil(M_0/(4 k_*)) draws per candidate.  The
probability bound A6 and the expectation step A2c then fail.  The final
guarantee A3 need not fail at these sizes, because the greedy choice is
stronger than the bound that justifies it; the script prints which tests
the mutation broke.
Run: python3 -I checks/g2_a_rows.py   Prints "[result] PASS" or "FAIL".
"""
import itertools
import math
import os
import random
import sys
from fractions import Fraction

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from g2_common import (binom, candidate_rows, clog2, loads, passes,  # noqa
                       phi, select_rows, trial_count, weight)

SEED = 20270205
FAILS = []


def fail(s):
    FAILS.append(s)
    if len(FAILS) <= 15:
        print("  FAIL", s)


def random_words(rnd, M0, nwords):
    out = []
    for _ in range(nwords):
        if rnd.random() < 0.3:
            out.append(tuple([0] * M0))
        else:
            p = rnd.choice([0.2, 0.4, 0.6, 0.8])
            out.append(tuple(int(rnd.random() < p) for _ in range(M0)))
    return out


def probabilities(M0, d, k_star):
    """Exact probabilities over the (2 M_0)^d candidates: the largest
    probability of an even row sum over the words of weight at least k_*,
    and the largest probability that a position enters the row."""
    cands = candidate_rows(M0, d)
    tot = sum(n for n, _ in cands.values())
    worst_even = Fraction(0)
    for supp in itertools.combinations(range(M0), k_star):
        z = tuple(int(p in supp) for p in range(M0))
        ok = sum(n for row, (n, _) in cands.items() if passes(z, row))
        worst_even = max(worst_even, Fraction(ok, tot))
    worst_in = Fraction(0)
    for p in range(M0):
        ok = sum(n for row, (n, _) in cands.items() if p in row)
        worst_in = max(worst_in, Fraction(ok, tot))
    return worst_even, worst_in


def run_case(M0, k_star, words, mutate, tag):
    """Returns the set of test names that failed on this case."""
    bad = set()
    C0 = trial_count(words, [], k_star)
    H_b = clog2(max(1, C0))
    if C0 > (1 << H_b):
        fail("%s H_b" % tag)
    if M0 >= k_star:
        nu = 3 * (H_b + 2)
        d = (M0 + 4 * k_star - 1) // (4 * k_star) if mutate else \
            (M0 + k_star - 1) // k_star
        d = max(d, 1)
    else:
        nu, d = 0, 1
    ld_max = 2 + clog2(M0) + -(-3 * nu // k_star)
    dmax = -(-M0 // k_star)

    rows, trace = select_rows(words, M0, k_star, H_b, nu, d)
    if phi(words, [], M0, k_star, H_b) > 2:
        bad.add("A1")
    for st in trace:
        if st["after"] > 2:
            bad.add("A1")
        if st["mean"] > st["before"]:
            bad.add("A2")
        if st["mean_c"] * 4 > st["c_before"] * 3:
            bad.add("A2c")
        if st["mean_l"] * k_star > st["l_before"] * (k_star + 2):
            bad.add("A2l")
        if st["maxload"] > ld_max:
            bad.add("A5")
    # A3, A4, A5
    if trial_count(words, rows, k_star) != 0:
        bad.add("A3")
    for z in words:
        if all(passes(z, r) for r in rows):
            if weight(z) >= k_star:
                bad.add("A3")
        if weight(z) == 0 and not all(passes(z, r) for r in rows):
            bad.add("A4")
    for r in rows:
        if len(r) > dmax:
            bad.add("A5")
    if max(loads(rows, M0), default=0) > ld_max:
        bad.add("A5")
    # A6
    if M0 >= k_star:
        we, wi = probabilities(M0, d, k_star)
        if we > Fraction(3, 4):
            bad.add("A6")
        if wi > Fraction(1, k_star):
            bad.add("A6")
    return bad


def main():
    rnd = random.Random(SEED)
    cases = []
    for (M0, k_star) in [(4, 2), (6, 3), (6, 2), (8, 4), (9, 3), (10, 5),
                         (3, 5), (2, 4)]:
        for _ in range(3):
            cases.append((M0, k_star, random_words(rnd, M0, 12)))
    # A7: the case M_0 < k_*
    for (M0, k_star, words) in cases:
        if M0 < k_star:
            for z in words:
                if weight(z) >= k_star:
                    fail("A7 weight")
    ncase = 0
    for (M0, k_star, words) in cases:
        bad = run_case(M0, k_star, words, False, "M0=%d k=%d" % (M0, k_star))
        for t in sorted(bad):
            fail("%s on M0=%d k_*=%d" % (t, M0, k_star))
        ncase += 1
    print("[G2a] %d cases of the true procedure checked (A1-A7)" % ncase)

    # mutation
    broke = {}
    for (M0, k_star, words) in cases:
        if M0 < k_star:
            continue
        bad = run_case(M0, k_star, words, True, "mut")
        for t in bad:
            broke[t] = broke.get(t, 0) + 1
    if not broke:
        fail("mutation ceil(M_0/(4k_*)) draws not detected")
    else:
        print("[G2a] mutation detected, failing tests:",
              ", ".join("%s (%d cases)" % (t, n)
                        for t, n in sorted(broke.items())))
    print("[result] %s" % ("FAIL" if FAILS else "PASS"))
    return 1 if FAILS else 0


if __name__ == "__main__":
    sys.exit(main())
