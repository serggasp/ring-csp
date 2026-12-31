#!/usr/bin/env python3
"""Checks of lem:truncation and of the parity discards of it:T-mass in main.tex.

Written in the letters of the paper.  The expansion is Tandon's
(arXiv:2612.36006, https://arxiv.org/abs/2612.36006, Sec. 3.2-3.3).

Paper notation (paragraph "Equality tests." before lem:truncation): words
x, x' in {0,1}^b, b >= 1, f_x(xi) = sum_{j=1}^b x_j xi^(j-1);
eta_0 = 0, eta_b = [x = x'], and for 0 < rho < b
    eta_rho(x,x') = |F_rho|^-1 sum_{xi,zeta in F_rho} [f_x(xi)=zeta][f_x'(xi)=zeta],
F_rho a field with 2^(rho + ceil(log2(2b))) elements;
Delta_rho = eta_rho - eta_(rho-1) for rho in [b], the term of grade rho.
For S = sum_t c_t prod_{i<=M_t} [x_{t,i} = x'_{t,i}], the mass is sum_t |c_t|
and S_R keeps the products of the expansions of total grade at most R.

What is tested (a pass is evidence at the sizes below, not a proof):
  A. The expansion (proof of lem:truncation).
     A0  the moduli used for the fields are irreducible and primitive;
     A1  for b <= 4 and all pairs of words, eta_rho by the literal double sum
         over xi and zeta equals the number of roots of f_x - f_x' in F_rho
         divided by |F_rho| (the "summing over zeta first" step);
     A2  the root count by brute force over F_rho equals the root count by
         deg gcd(f, X^(2^e) - X), for all differences with b <= 7 and
         samples with b = 8 (the gcd form is then used for words of length
         up to 64);
     A3  equal words: eta_rho = 1 for rho in [b], Delta_1 = 1, Delta_rho = 0
         for rho >= 2;
     A4  unequal words: eta_rho < 2^(-rho-1) for 0 <= rho <= b;
     A5  |Delta_rho| <= 2^(1-rho) (the bound of the proof), hence
         |Delta_rho| <= 4 * 2^(-rho) (Tandon's bound);
     A6  sum_{rho=1}^b Delta_rho = [x = x'] (telescoping, exact).
     All pairs for b <= 8 (A3-A6 depend only on x XOR x'); for 9 <= b <= 40
     random differences and structured ones with many roots
     (X^(2^j) + X, X^k (X+1), sparse ones).
  B. lem:truncation on random sums: coefficients of both signs (dyadic
     rationals or integers), mass at most 2^H1, at most M tests per term,
     words of length 1..32, true and false tests.
     B1  |S - S_R| <= sum_t |c_t| 2^(-R/2) (2/(sqrt2-1))^(M_t) for every
         R = 0, ..., 2(H1+4M+4) (the inequality chain of the proof);
     B2  |S - S_R| <= 1/16 at R = 2(H1+4M+4) (the statement), exactly;
     B3  if all c_t are integers, rounding S_R at that R gives S.
     The script reports how many sums have S_R != S at that R, that is,
     on how many the truncation is not exact, and the largest |S - S_R|
     there.  That error is far below 1/16, so B2 would not detect a grade
     threshold or a constant that is off by a moderate factor; D6 below
     tests the clause "whatever the outcomes of the tests" of the mass.
     B4  B1 and B2 on an adversarial family: all tests false, words longer
         than R = 2(H1+4M+4), every difference a product of distinct
         irreducible polynomials whose degrees divide the degree of the
         field of grade R or of a random grade (so it has as many roots
         there as its degree), coefficients of one sign and mass 2^H1.
         The script reports the largest |S - S_R| at that R and the largest
         |S - S_R| divided by the bound of B1 for R >= 1.  B1 is slack by
         design: for one false test on words of length b > R with
         coefficient c, |S - S_R| = |c| eta_R < |c| 2^(-R-1) (A4 and
         telescoping), against |c| 2^(-R/2) 2/(sqrt2-1) in B1; B4 measures
         how close the errors come.
  C. The parity expansion and the discards of it:T-mass.
     C1  [sum_{i in P} z_i even] = 1 + sum_{T nonempty} (-1)^|T| 2^(|T|-1)
         prod_{i in T} z_i, for |P| <= 8 and all z;
     C2  in the product of l such expansions, a term selecting more than
         h + l positions has a coefficient divisible by 2^(h+1) (all terms,
         l <= 3, row sizes <= 4, h <= 10);
     C3  end to end: records with error words, l rows, dyadic coefficients
         with denominators dividing 2^Q summing to 1 per record, count
         C < 2^H; discarding the terms that select more than H + l + Q
         positions changes the sum by an integer multiple of 2^(H+1), so the
         retained sum reduced modulo 2^(H+1) is C.
  D. Mutations, each of which must be detected:
     D1  field with 2^rho elements (ceil(log2(2b)) dropped): A4 fails;
     D2  claimed bound |Delta_rho| <= 2^(-rho): A5 fails;
     D3  eta_b by the field formula instead of [x = x']: A6 fails;
     D4  parity coefficient 2^|T| instead of 2^(|T|-1): C1 fails;
     D5  discard threshold H + Q instead of H + l + Q: C3 fails;
     D6  mass taken only over the terms whose tests hold, on the sum
         2^20 [x = x'] with words of length 17 whose difference is X^4 + X
         (round-2 review of lem:truncation): the mass is then 0, so H1 = 0,
         M = 1, R = 16 and S_R = 1 > 1/16 while S = 0; B2 fails.  With the
         mass of the paper (H1 = 20, R = 56 > 17) the same sum has S_R = S.

Run:  python3 -I checks/equality_expansion.py   (about 10 seconds).
Prints a final line "[result] PASS ..." or "[result] FAIL ...".
"""
import itertools
import math
import random
import sys
import time
from fractions import Fraction

SEED = 20261226
C_SUM = 2 / (math.sqrt(2) - 1)          # sum_{rho>=1} 2^(1-rho/2)
FAILS = []


def fail(msg):
    FAILS.append(msg)
    if len(FAILS) <= 20:
        print("  FAIL", msg)


# ------------------------------------------------------ GF(2)[X] as ints
def clog2(n):
    """ceil(log2 n) for n >= 1."""
    return (n - 1).bit_length()


def pmod(a, m):
    dm = m.bit_length()
    while a and a.bit_length() >= dm:
        a ^= m << (a.bit_length() - dm)
    return a


def pmulmod(a, b, m):
    r = 0
    while b:
        if b & 1:
            r ^= a
        b >>= 1
        a <<= 1
        if a.bit_length() >= m.bit_length():
            a ^= m
    return r


def pgcd(a, b):
    while b:
        a, b = b, pmod(a, b)
    return a


def is_irreducible(m):
    e = m.bit_length() - 1
    # m has no factor of degree k <= e/2 iff gcd(m, X^(2^k) - X) = 1 for these k
    xk = 2
    for k in range(1, e // 2 + 1):
        xk = pmulmod(xk, xk, m)
        if pgcd(m, xk ^ 2) != 1:
            return False
    return True


def primitive_modulus(e):
    """Smallest irreducible m of degree e in which X has order 2^e - 1."""
    order = (1 << e) - 1
    primes = [p for p in range(2, order + 1)
              if order % p == 0 and all(p % q for q in range(2, int(p ** .5) + 1))]
    for m in range(1 << e, 1 << (e + 1)):
        if not m & 1 or not is_irreducible(m):
            continue
        ok = True
        for p in primes:
            # X^(order/p) != 1
            r, base, k = 1, 2, order // p
            while k:
                if k & 1:
                    r = pmulmod(r, base, m)
                base = pmulmod(base, base, m)
                k >>= 1
            if r == 1:
                ok = False
                break
        if ok:
            return m
    raise ValueError(e)


class Field:
    """GF(2^e) by exp/log tables (brute force only, e <= 12)."""

    def __init__(self, e):
        self.e, self.q = e, 1 << e
        self.m = primitive_modulus(e) if e >= 1 else None
        self.exp, self.log = [0] * (2 * self.q), [0] * self.q
        x = 1
        for i in range(self.q - 1):
            self.exp[i] = x
            self.log[x] = i
            x = pmulmod(x, 2, self.m) if e >= 1 else 1
        for i in range(self.q - 1, 2 * self.q):
            self.exp[i] = self.exp[i - (self.q - 1)]

    def mul(self, a, b):
        if a == 0 or b == 0:
            return 0
        return self.exp[self.log[a] + self.log[b]]

    def evalword(self, word, b, xi):
        """f_word(xi) = sum_{j=1}^b x_j xi^(j-1); bit j-1 of word is x_j."""
        v = 0
        for j in range(b - 1, -1, -1):          # Horner from the top coefficient
            v = self.mul(v, xi) ^ ((word >> j) & 1)
        return v


FIELDS = {}


def field(e):
    if e not in FIELDS:
        FIELDS[e] = Field(e)
    return FIELDS[e]


def roots_brute(d, b, e):
    F = field(e)
    return sum(1 for xi in range(F.q) if F.evalword(d, b, xi) == 0)


ROOTS = {}


def roots_gcd(d, e):
    """Number of distinct roots of f_d in GF(2^e): deg gcd(f_d, X^(2^e) - X)."""
    key = (d, e)
    if key not in ROOTS:
        if d == 0:
            ROOTS[key] = 1 << e
        elif d.bit_length() == 1:          # f_d = 1 (constant), no roots
            ROOTS[key] = 0
        else:
            x = 2                          # X mod f_d (deg f_d >= 1)
            x = pmod(x, d)
            for _ in range(e):
                x = pmulmod(x, x, d)
            ROOTS[key] = pgcd(d, x ^ pmod(2, d)).bit_length() - 1
    return ROOTS[key]


# ------------------------------------------------------ the expansion
def eta(x, xp, b, rho, mut=None):
    """eta_rho(x, x') as in the paper; mut selects a mutation (D1, D3)."""
    if rho == 0:
        return Fraction(0)
    if rho == b and mut != 'D3':
        return Fraction(int(x == xp))
    e = rho if mut == 'D1' else rho + clog2(2 * b)
    return Fraction(roots_gcd(x ^ xp, e), 1 << e)


def deltas(x, xp, b, mut=None):
    """[None, Delta_1, ..., Delta_b]."""
    et = [eta(x, xp, b, r, mut) for r in range(b + 1)]
    return [None] + [et[r] - et[r - 1] for r in range(1, b + 1)]


def eta_literal(x, xp, b, rho):
    """The literal double sum over xi and zeta (small fields only)."""
    if rho == 0:
        return Fraction(0)
    if rho == b:
        return Fraction(int(x == xp))
    e = rho + clog2(2 * b)
    F = field(e)
    tot = 0
    for xi in range(F.q):
        fx, fxp = F.evalword(x, b, xi), F.evalword(xp, b, xi)
        for zeta in range(F.q):
            tot += (fx == zeta) * (fxp == zeta)
    return Fraction(tot, F.q)


def check_differences(b, diffs, mut=None, quiet=False):
    """A3-A6 for words x = 0, x' = d (everything depends only on x XOR x')."""
    bad = 0
    for d in diffs:
        x, xp = 0, d
        et = [eta(x, xp, b, r, mut) for r in range(b + 1)]
        D = deltas(x, xp, b, mut)
        if d == 0:
            if any(et[r] != 1 for r in range(1, b + 1)) or D[1] != 1 or any(D[r] != 0 for r in range(2, b + 1)):
                bad += 1
                quiet or fail(f"A3 b={b} d={d}")
        else:
            for r in range(0, b + 1):
                if not et[r] < Fraction(1, 2 ** (r + 1)):
                    bad += 1
                    quiet or fail(f"A4 b={b} d={d:b} rho={r} eta={et[r]}")
        lim = (lambda r: Fraction(1, 2 ** r)) if mut == 'D2' else (lambda r: Fraction(2, 2 ** r))
        for r in range(1, b + 1):
            if abs(D[r]) > lim(r) or abs(D[r]) > Fraction(4, 2 ** r):
                bad += 1
                quiet or fail(f"A5 b={b} d={d:b} rho={r} Delta={D[r]}")
        if sum(D[1:]) != int(d == 0):
            bad += 1
            quiet or fail(f"A6 b={b} d={d:b} sum={sum(D[1:])}")
    return bad


def structured_diffs(b, rng, k):
    out = {0, 1, (1 << b) - 1}
    j = 1
    while (1 << j) < b:
        out.add((1 << (1 << j)) | 2)            # X^(2^j) + X
        j += 1
    for s in range(min(b - 1, 6)):
        out.add(3 << s)                         # X^s (X + 1)
    for _ in range(k):
        out.add(rng.randrange(1 << b))
        w = rng.randrange(1, min(b, 4) + 1)
        out.add(sum(1 << p for p in rng.sample(range(b), w)))  # sparse
    return sorted(out)


def part_a(rng):
    print("A. expansion of an equality test")
    # A0
    for e in range(1, 13):
        m = field(e).m
        if not is_irreducible(m):
            fail(f"A0 modulus of degree {e} reducible")
        if len(set(field(e).exp[:field(e).q - 1])) != field(e).q - 1:
            fail(f"A0 modulus of degree {e} not primitive")
    print("  A0 moduli of degrees 1..12 irreducible and primitive")
    # A1
    n1 = 0
    for b in range(1, 5):
        for x in range(1 << b):
            for xp in range(1 << b):
                for r in range(b + 1):
                    if eta_literal(x, xp, b, r) != eta(x, xp, b, r):
                        fail(f"A1 b={b} x={x} x'={xp} rho={r}")
                    n1 += 1
    print(f"  A1 literal double sum = root-count form: {n1} cases (b <= 4, all pairs)")
    # A2
    n2 = 0
    for b in range(1, 9):
        ds = range(1 << b) if b <= 7 else structured_diffs(b, rng, 24)
        for d in ds:
            for r in range(1, b):
                e = r + clog2(2 * b)
                if e > 12:
                    continue
                if roots_brute(d, b, e) != roots_gcd(d, e):
                    fail(f"A2 b={b} d={d} e={e}")
                n2 += 1
    print(f"  A2 brute-force root count = gcd root count: {n2} cases "
          f"(all differences for b <= 7, structured and random for b = 8)")
    # A3-A6
    n3 = 0
    for b in range(1, 9):
        n3 += 1 << b
        check_differences(b, range(1 << b))
    for b in range(9, 41):
        ds = structured_diffs(b, rng, 40)
        n3 += len(ds)
        check_differences(b, ds)
    print(f"  A3-A6 bounds and telescoping: {n3} differences "
          f"(all for b <= 8, structured and random for 9 <= b <= 40)")


# ------------------------------------------------------ lem:truncation
def grade_poly(vectors, cap):
    """poly[g] = sum over tuples with total grade g <= cap of prod vectors[i][rho_i]."""
    poly = [Fraction(1)]
    for vec in vectors:
        new = [Fraction(0)] * min(cap + 1, len(poly) + len(vec) - 1)
        for g, pv in enumerate(poly):
            if pv == 0:
                continue
            for r in range(1, len(vec)):
                if g + r > cap:
                    break
                if vec[r]:
                    new[g + r] += pv * vec[r]
        poly = new
    return poly


def random_test(rng, maxb):
    b = rng.randint(1, maxb)
    if rng.random() < 0.4:
        x = rng.randrange(1 << b)
        return b, x, x
    d = rng.choice(structured_diffs(b, rng, 3)[1:] or [1])
    x = rng.randrange(1 << b)
    return b, x, x ^ d


def part_b(rng, trials=1500):
    print("B. lem:truncation on random sums")
    nontrivial = worst_ratio = worst_err0 = 0
    for trial in range(trials):
        M = rng.randint(1, 3)
        nterms = rng.randint(1, 8)
        integer = rng.random() < 0.5
        terms = []
        for t in range(nterms):
            Mt = M if t == 0 else rng.randint(0, M)
            tests = [random_test(rng, 32) for _ in range(Mt)]
            if integer:
                c = Fraction(rng.choice([-1, 1]) * rng.randint(1, 9))
            else:
                c = Fraction(rng.choice([-1, 1]) * rng.randint(1, 63), 2 ** rng.randint(0, 6))
            terms.append((c, tests))
        mass = sum(abs(c) for c, _ in terms)
        H1 = 0
        while 2 ** H1 < mass:
            H1 += 1
        R0 = 2 * (H1 + 4 * M + 4)
        S = sum(c * int(all(x == xp for _, x, xp in tests)) for c, tests in terms)
        polys = [grade_poly([deltas(x, xp, b) for b, x, xp in tests], R0) for _, tests in terms]
        cum = [Fraction(0)] * (R0 + 1)          # cum[R] = S_R
        for (c, _), poly in zip(terms, polys):
            acc = Fraction(0)
            for R in range(R0 + 1):
                if R < len(poly):
                    acc += poly[R]
                cum[R] += c * acc
        for R in range(R0 + 1):
            err = abs(S - cum[R])
            bound = sum(float(abs(c)) * 2 ** (-R / 2) * C_SUM ** len(tests) for c, tests in terms)
            if float(err) > bound * (1 + 1e-9):
                fail(f"B1 trial={trial} R={R} err={float(err)} bound={bound}")
            if bound > 0:
                worst_ratio = max(worst_ratio, float(err) / bound)
        err0 = abs(S - cum[R0])
        if err0 > Fraction(1, 16):
            fail(f"B2 trial={trial} err={float(err0)}")
        if err0 != 0:
            nontrivial += 1
            worst_err0 = max(worst_err0, float(err0))
        if integer and math.floor(cum[R0] + Fraction(1, 2)) != S:
            fail(f"B3 trial={trial}")
    print(f"  B1-B3: {trials} sums; S_R != S at R = 2(H1+4M+4) in {nontrivial} of them, "
          f"largest |S-S_R| there {worst_err0:.3g} (B2 bound 1/16 = 0.0625); "
          f"largest |S-S_R|/bound of B1 over all R: {worst_ratio:.3g}")
    if nontrivial == 0:
        fail("B2 vacuous: no sum with S_R != S at R = 2(H1+4M+4)")


def lemma_error(terms, mut=None):
    """(S, S_R, R, H1) for R = 2(H1+4M+4) as in lem:truncation.

    terms is a list of (c_t, [(b, x, x'), ...]).  The mass is sum_t |c_t|,
    whatever the outcomes of the tests; mut 'D6' takes it only over the
    terms whose tests hold.
    """
    def holds(tests):
        return all(x == xp for _, x, xp in tests)
    mass = sum(abs(c) for c, tests in terms if mut != 'D6' or holds(tests))
    H1 = 0
    while 2 ** H1 < mass:
        H1 += 1
    M = max(len(tests) for _, tests in terms)
    R = 2 * (H1 + 4 * M + 4)
    S = sum(c * holds(tests) for c, tests in terms)
    SR = sum(c * sum(grade_poly([deltas(x, xp, b) for b, x, xp in tests], R))
             for c, tests in terms)
    return S, SR, R, H1


def d6_sum():
    """2^20 [x = x'], words of length 17 with difference X^4 + X (bits 1, 4)."""
    return [(Fraction(2 ** 20), [(17, 0, (1 << 4) | (1 << 1))])]


def pmul(a, b):
    """Carry-less product in GF(2)[X]."""
    r = 0
    while b:
        if b & 1:
            r ^= a
        a <<= 1
        b >>= 1
    return r


IRRED = {}


def irreducibles(k):
    """The irreducible polynomials of degree k over GF(2), as ints."""
    if k not in IRRED:
        IRRED[k] = [m for m in range(1 << k, 1 << (k + 1)) if is_irreducible(m)]
    return IRRED[k]


def split_diff(b, e):
    """A difference of degree < b with as many roots in GF(2^e) as its degree.

    The product of distinct irreducible polynomials whose degrees divide e,
    smallest degrees first (degrees at most 12), while the degree stays below
    b.  All its roots are distinct and lie in GF(2^e), so it has as many
    roots there as its degree.
    """
    d, deg = 1, 0
    for k in range(1, 13):
        if e % k:
            continue
        for m in irreducibles(k):
            if deg + k > b - 1:
                return d
            d, deg = pmul(d, m), deg + k
    return d


def part_b4(rng, trials=300, maxb=64):
    """B1 and B2 on sums of false tests whose differences split (B4)."""
    worst_ratio = worst_err0 = 0.0
    done = 0
    while done < trials:
        M = rng.randint(1, 3)
        H1 = rng.randint(0, 6)
        R0 = 2 * (H1 + 4 * M + 4)
        if R0 >= maxb:
            continue
        nterms = rng.randint(1, 2)
        sign = rng.choice([-1, 1])
        terms = []
        for _ in range(nterms):
            tests = []
            for _ in range(M):
                b = rng.randint(R0 + 1, maxb)
                # target the field of grade R0 (B2) or of a random grade (B1)
                rho = R0 if rng.random() < 0.5 else rng.randint(1, R0)
                e = rho + clog2(2 * b)
                d = split_diff(b, e)
                if roots_gcd(d, e) != d.bit_length() - 1:
                    fail(f"B4 split_diff b={b} e={e}")
                tests.append((b, 0, d))
            terms.append((Fraction(sign * 2 ** H1, nterms), tests))
        polys = [grade_poly([deltas(x, xp, b) for b, x, xp in tests], R0) for _, tests in terms]
        for R in range(R0 + 1):
            SR = sum(c * sum(poly[:R + 1]) for (c, _), poly in zip(terms, polys))
            err = abs(SR)                       # S = 0: every term has a false test
            bound = sum(float(abs(c)) * 2 ** (-R / 2) * C_SUM ** len(t) for c, t in terms)
            if float(err) > bound * (1 + 1e-9):
                fail(f"B4/B1 R={R} err={float(err)} bound={bound}")
            if R >= 1:
                worst_ratio = max(worst_ratio, float(err) / bound)
            if R == R0:
                if err > Fraction(1, 16):
                    fail(f"B4/B2 err={float(err)}")
                worst_err0 = max(worst_err0, float(err))
        done += 1
    print(f"  B4 adversarial family: {trials} sums of false tests whose differences split "
          f"in the fields of the cut; largest |S-S_R| at R = 2(H1+4M+4) {worst_err0:.3g}; "
          f"largest |S-S_R|/bound of B1 for R >= 1: {worst_ratio:.3g}")


# ------------------------------------------------------ parity (it:T-mass)
def gamma(T_size, mut=None):
    if T_size == 0:
        return 1
    return (-1) ** T_size * 2 ** (T_size if mut == 'D4' else T_size - 1)


def check_c1(mut=None):
    bad = 0
    for size in range(0, 9):
        for z in itertools.product([0, 1], repeat=size):
            val = sum(gamma(len(T), mut) * all(z[i] for i in T)
                      for k in range(size + 1) for T in itertools.combinations(range(size), k))
            if val != int(sum(z) % 2 == 0):
                bad += 1
    return bad


def subsets(P):
    return [T for k in range(len(P) + 1) for T in itertools.combinations(P, k)]


def c3_instance(rng, mut=None):
    """Discards of it:T-mass on random records; True if both claims hold.

    Every record r has an error word z_r and dyadic coefficients q_(r,k)
    with denominators dividing 2^Q, standing for its tree coefficients.
    (i) For arbitrary such q, discarding the terms that select more than
        H + l + Q positions changes sum_(r,k) q_(r,k) prod_j [row j even]
        by an integer multiple of 2^(H+1).
    (ii) If sum_k q_(r,k) = 1 for every r, the full sum is the count C of
        records with all rows even, C < 2^H, and the retained sum reduced
        modulo 2^(H+1) is C.
    """
    M0 = rng.randint(3, 7)
    ell = rng.randint(1, 3)
    rows = [tuple(sorted(rng.sample(range(M0), rng.randint(1, min(4, M0))))) for _ in range(ell)]
    nrec = rng.randint(1, 3)
    H = nrec.bit_length()                       # nrec < 2^H
    Q = rng.randint(0, 2)
    thr = H + Q if mut == 'D5' else H + ell + Q
    ok = True
    for normalised in (False, True):
        recs = []
        for _ in range(nrec):
            z = [int(rng.random() < 0.7) for _ in range(M0)]
            k = rng.randint(1, 3)
            pieces = [Fraction(rng.randint(-5, 5), 2 ** Q) for _ in range(k)]
            if normalised:
                pieces[-1] = 1 - sum(pieces[:-1])
            recs.append((z, pieces))
        full = retained = Fraction(0)
        for z, pieces in recs:
            even = all(sum(z[i] for i in P) % 2 == 0 for P in rows)
            full += sum(pieces) * even
            for Ts in itertools.product(*[subsets(P) for P in rows]):
                if sum(len(T) for T in Ts) > thr or not all(z[i] for T in Ts for i in T):
                    continue
                coef = 1
                for T in Ts:
                    coef *= gamma(len(T))
                for q in pieces:
                    retained += coef * q
        ok &= ((full - retained) / 2 ** (H + 1)).denominator == 1
        if normalised:
            count = sum(all(sum(z[i] for i in P) % 2 == 0 for P in rows) for z, _ in recs)
            ok &= full == count and retained.denominator == 1 \
                and int(retained) % 2 ** (H + 1) == count
    return ok


def part_c(rng, trials=2000):
    print("C. parity expansion and discards (it:T-mass)")
    if check_c1():
        fail("C1 parity identity")
    print("  C1 parity identity: |P| <= 8, all z")
    n2 = 0
    for ell in range(1, 4):
        for sizes in itertools.product(range(5), repeat=ell):
            for Tsizes in itertools.product(*[range(s + 1) for s in sizes]):
                coef = 1
                for t in Tsizes:
                    coef *= gamma(t)
                for h in range(11):
                    if sum(Tsizes) > h + ell and coef % 2 ** (h + 1):
                        fail(f"C2 ell={ell} sizes={Tsizes} h={h}")
                    n2 += 1
    print(f"  C2 divisibility of discarded coefficients: {n2} cases")
    bad = sum(not c3_instance(rng) for _ in range(trials))
    if bad:
        fail(f"C3 {bad} instances")
    print(f"  C3 discards change the sum by multiples of 2^(H+1): {trials} instances")


# ------------------------------------------------------ mutations
def part_d(rng):
    print("D. mutations (each must be detected)")
    det = {}
    det['D1'] = sum(check_differences(b, range(1 << b), 'D1', quiet=True) for b in range(2, 7)) > 0
    det['D2'] = sum(check_differences(b, range(1 << b), 'D2', quiet=True) for b in range(1, 7)) > 0
    det['D3'] = sum(check_differences(b, range(1 << b), 'D3', quiet=True) for b in range(1, 7)) > 0
    det['D4'] = check_c1('D4') > 0
    det['D5'] = any(not c3_instance(rng, 'D5') for _ in range(2000))
    S, SR, R, _ = lemma_error(d6_sum(), 'D6')
    det['D6'] = abs(S - SR) > Fraction(1, 16)
    S1, SR1, R1, _ = lemma_error(d6_sum())
    if SR1 != S1:
        fail(f"D6 control: the sum of D6 with the mass of the paper has S_R={SR1} != S={S1}")
    names = {'D1': 'field with 2^rho elements', 'D2': 'bound 2^(-rho) on |Delta_rho|',
             'D3': 'eta_b by the field formula', 'D4': 'parity coefficient 2^|T|',
             'D5': 'discard threshold H+Q',
             'D6': f'mass over the terms whose tests hold (S={S}, S_R={SR} at R={R}; '
                   f'with the mass of the paper R={R1}, S_R={SR1})'}
    for k in sorted(det):
        print(f"  {k} {names[k]}: {'detected' if det[k] else 'NOT DETECTED'}")
        if not det[k]:
            fail(f"mutation {k} not detected")


def main():
    t0 = time.time()
    rng = random.Random(SEED)
    part_a(rng)
    part_b(rng)
    part_b4(rng)
    part_c(rng)
    part_d(rng)
    ok = not FAILS
    print(f"[result] {'PASS' if ok else 'FAIL'} in {time.time() - t0:.1f} s"
          + ("" if ok else f" ({len(FAILS)} failures)"))
    sys.exit(0 if ok else 1)


if __name__ == "__main__":
    main()
