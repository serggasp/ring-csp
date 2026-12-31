"""Check F2c (enc:messages): message domain sizes against enumeration for
U' <= 8, c <= 4, P <= 8 (exact formula and the stated upper bounds),
Vandermonde's inequality and the per-type bound on random splits.
Mutation: a wrong composition count binom(P+c-1, c) must be detected.

Run: python3 -I f2_messages.py
"""
import itertools
import math
import random
from functools import lru_cache

LOG2E = math.log2(math.e)


@lru_cache(maxsize=None)
def n_words(c, P):
    """Number of c-tuples of words over {0,1} of total length P (enumerated)."""
    n = 0
    for lens in itertools.product(range(P + 1), repeat=c):
        if sum(lens) == P:
            n += 2 ** P
    return n


def enum_domain(U, c, P):
    """|D| by enumerating sets of c pairs (link, word) with distinct links."""
    if c == 0:
        return 1 if P == 0 else 0
    return sum(n_words(c, P) for _ in itertools.combinations(range(U), c))


def exact(U, c, P, mutate=False):
    if c == 0:
        return 1 if P == 0 else 0
    if c > U:
        return 0
    comp = math.comb(P + c - 1, c) if mutate else math.comb(P + c - 1, c - 1)
    return math.comb(U, c) * 2 ** P * comp


def nvars(D):
    return math.ceil(math.log2(max(1, D)))


def var_bound(U, c, P):
    return c * math.log2(math.e * U / c) + P + c * math.log2(math.e * (P + c) / c) + 1


def main():
    cases = 0
    for U in range(0, 9):
        for c in range(0, 5):
            for P in range(0, 9):
                D = enum_domain(U, c, P)
                assert D == exact(U, c, P), (U, c, P)
                if 1 <= c <= U:
                    assert D <= math.comb(U, c) * 2 ** P * math.comb(P + c, c)
                    assert nvars(D) <= var_bound(U, c, P) + 1e-9
                else:
                    assert nvars(D) == 0
                cases += 1
    print("F2c: %d triples (U', c, P): exact count, element bound and variable bound hold"
          % cases)
    det = sum(enum_domain(U, c, P) != exact(U, c, P, True)
              for U in range(9) for c in range(1, 5) for P in range(9))
    assert det > 0
    print("mutation binom(P+c-1, c): detected on %d triples" % det)

    rng = random.Random(5)
    tight = 0
    for _ in range(20000):
        J = rng.randint(2, 4)
        k = rng.randint(1, J * (J - 1))
        Us = [rng.randint(0, 8) for _ in range(k)]
        cs = [rng.randint(0, u) for u in Us]
        Ps = [rng.randint(0, 8) if c else 0 for c in cs]
        # Vandermonde
        lhs = math.prod(math.comb(u, c) for u, c in zip(Us, cs))
        assert lhs <= math.comb(sum(Us), sum(cs))
        lhs2 = math.prod(math.comb(p + c, c) for p, c in zip(Ps, cs))
        assert lhs2 <= math.comb(sum(Ps) + sum(cs), sum(cs))
        K, Pt = sum(cs), sum(Ps)
        Ut = sum(Us) + rng.randint(0, 3)
        tot = sum(nvars(exact(u, c, p)) for u, c, p in zip(Us, cs, Ps))
        if K == 0:
            assert tot == 0
            continue
        bound = K * math.log2(math.e * Ut / K) + Pt + K * math.log2(math.e * (Pt + K) / K) + J * (J - 1)
        assert tot <= bound + 1e-9, (Us, cs, Ps, tot, bound)
        tight = max(tight, tot / bound)
    print("F2c: Vandermonde and the per-type bound hold on 20000 random splits"
          " (largest ratio variables/bound %.3f)" % tight)
    # mutation: the per-type bound without the rounding term J(J-1) must fail
    # (the variable count of a channel is a ceiling, so the logarithm of
    # the product of the domain sizes alone is not an upper bound)
    r2 = random.Random(6)
    det3 = 0
    for _ in range(20000):
        J = r2.randint(2, 4)
        k = J * (J - 1)
        Us = [r2.choice([3, 5, 6, 7]) for _ in range(k)]
        tot = sum(nvars(u) for u in Us)
        det3 += tot > math.log2(math.prod(Us)) + 1e-9
    assert det3 > 0
    print("mutation (rounding term J(J-1) dropped from log of the product):"
          " detected in %d of 20000 splits" % det3)


if __name__ == "__main__":
    main()
