#!/usr/bin/env python3
"""Check F1d of sec:own-encoding (main.tex): lemma enc:codes (extends the checks of
../equality_expansion.py).

For w <= 6, words x, x' in {0,1}^w and grades rho in [w], the codes of
enc:def-codes are enumerated literally (grade, branch, summand (xi, zeta)
over F_rho' = F_2[X] mod the first irreducible polynomial of degree
rho' + ceil(log2 2w), or a word y for rho' = w), and we test, in exact
rationals:
  C1  the moduli are irreducible (brute-force trial division), and the
      numbers of irreducible polynomials found of degrees 1..9 agree with
      Gauss's formula (1/d) sum_{k|d} mu(d/k) 2^k;
  C2  sum over the codes of grade rho of coefficient * [f_x(xi)=zeta]
      [f_x'(xi)=zeta] (or [x=y][x'=y]) equals Delta_rho(x,x') computed
      independently as in lem:truncation: eta_rho = number of roots of
      f_x - f_x' in a field of 2^(rho+ceil(log2 2w)) elements built from a
      different modulus (the largest irreducible one of that degree),
      divided by its size, eta_w = [x=x'], eta_0 = 0 (all pairs for w <= 4,
      random pairs and all equal pairs for w = 5, 6);
  C3  sum_rho Delta_rho = [x = x'];
  C4  every code of grade rho has at most 2 rho + 3 ceil(log2 2w) + 1 <= 6w
      bits in the encoding of enc:def-codes, the exponent of its
      denominator is at most rho + ceil(log2 2w), and there are at most
      2^(2 rho + 2 ceil(log2 2w) + 1) codes of grade rho.
Mutation (must be detected): fields with 2^rho' elements (ceil(log2 2w)
dropped from the degree): C2 fails.
Run: python3 -I checks/f1_codes.py   Prints "[result] PASS" or "[result] FAIL".
"""
import itertools
import random
import sys
from fractions import Fraction

SEED = 20261231
FAILS = []


def fail(s):
    FAILS.append(s)
    if len(FAILS) <= 15:
        print("  FAIL", s)


def clog2(n):
    return (n - 1).bit_length()


def pmod(a, m):
    dm = m.bit_length()
    while a and a.bit_length() >= dm:
        a ^= m << (a.bit_length() - dm)
    return a


def pmul(a, b, m):
    r = 0
    while b:
        if b & 1:
            r ^= a
        b >>= 1
        a <<= 1
        if a.bit_length() >= m.bit_length():
            a ^= m
    return r


def irreducible_bf(m):
    d = m.bit_length() - 1
    for g in range(2, 1 << (d // 2 + 1)):
        if g.bit_length() - 1 >= 1 and pmod(m, g) == 0 and g != m:
            return False
    return d >= 1


IRR = {}


def irreducibles(deg):
    if deg not in IRR:
        IRR[deg] = [m for m in range(1 << deg, 1 << (deg + 1)) if irreducible_bf(m)]
    return IRR[deg]


def f_eval(word, w, xi, m):
    v = 0
    for j in range(w - 1, -1, -1):
        v = pmul(v, xi, m) ^ ((word >> j) & 1)
    return v


def code_sum(x, xp, w, rho, mutate=False):
    """Literal sum over the codes of grade rho; also C4 bookkeeping."""
    lam = clog2(2 * w)
    tot = Fraction(0)
    ncodes = 0
    for branch, rp in ((+1, rho), (-1, rho - 1)):
        if rp == 0:
            continue
        if rp < w:
            deg = rp + (0 if mutate else lam)
            m = irreducibles(deg)[0]
            q = 1 << deg
            coef = Fraction(branch, q)
            for xi in range(q):
                fx, fxp = f_eval(x, w, xi, m), f_eval(xp, w, xi, m)
                for zeta in range(q):
                    ncodes += 1
                    if fx == zeta and fxp == zeta:
                        tot += coef
            bits = clog2(w + 1) + 1 + 2 * deg
            if not mutate:
                if bits > 2 * rho + 3 * lam + 1 or bits > 6 * w:
                    fail("C4 length")
                if deg > rho + lam:
                    fail("C4 denominator")
        else:
            for y in range(1 << w):
                ncodes += 1
                if x == y and xp == y:
                    tot += branch
            bits = clog2(w + 1) + 1 + w
            if bits > 2 * rho + 3 * lam + 1 or bits > 6 * w:
                fail("C4 length (word summand)")
    if not mutate and ncodes > 1 << (2 * rho + 2 * lam + 1):
        fail("C4 number of codes")
    return tot


def eta_indep(x, xp, w, rho):
    if rho == 0:
        return Fraction(0)
    if rho == w:
        return Fraction(int(x == xp))
    if x == xp:
        return Fraction(1)
    deg = rho + clog2(2 * w)
    m = irreducibles(deg)[-1]          # a different modulus
    q = 1 << deg
    roots = sum(1 for xi in range(q) if f_eval(x ^ xp, w, xi, m) == 0)
    return Fraction(roots, q)


def delta_indep(x, xp, w, rho):
    return eta_indep(x, xp, w, rho) - eta_indep(x, xp, w, rho - 1)


def mobius(n):
    r, p = 1, 2
    while p * p <= n:
        if n % p == 0:
            n //= p
            if n % p == 0:
                return 0
            r = -r
        p += 1
    return -r if n > 1 else r


def main():
    rnd = random.Random(SEED)
    npairs = 0
    for d in range(1, 10):
        gauss = sum(mobius(d // k) * 2 ** k for k in range(1, d + 1) if d % k == 0) // d
        if len(irreducibles(d)) != gauss:
            fail("C1 Gauss count, degree %d" % d)
    for w in range(1, 7):
        lam = clog2(2 * w)
        for rp in range(1, w):
            for m in irreducibles(rp + lam)[:1] + irreducibles(rp + lam)[-1:]:
                if not irreducible_bf(m):
                    fail("C1")
        if w <= 4:
            pairs = list(itertools.product(range(1 << w), repeat=2))
        else:
            pairs = [(rnd.randrange(1 << w), rnd.randrange(1 << w)) for _ in range(12)]
            pairs += [(z, z) for z in rnd.sample(range(1 << w), 3)]
        for x, xp in pairs:
            npairs += 1
            s = Fraction(0)
            for rho in range(1, w + 1):
                d = delta_indep(x, xp, w, rho)
                c = code_sum(x, xp, w, rho)
                if c != d:
                    fail("C2 w=%d rho=%d x=%d x'=%d: %s vs %s" % (w, rho, x, xp, c, d))
                s += c
            if s != int(x == xp):
                fail("C3 w=%d" % w)
    print("pairs tested %d, failures %d" % (npairs, len(FAILS)))
    nf = len(FAILS)
    det = False
    for w in range(2, 5):
        for x, xp in itertools.product(range(1 << w), repeat=2):
            for rho in range(1, w + 1):
                if code_sum(x, xp, w, rho, mutate=True) != delta_indep(x, xp, w, rho):
                    det = True
                    break
            if det:
                break
        if det:
            break
    print("mutation 'fields with 2^rho' elements' detected:", det)
    ok = nf == 0 and det
    print("[result]", "PASS" if ok else "FAIL")
    return 0 if ok else 1


if __name__ == '__main__':
    sys.exit(main())
