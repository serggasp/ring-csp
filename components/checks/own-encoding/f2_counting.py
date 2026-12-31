"""Check F2a (enc:counting): for random local systems with at most 6 cells
in 2 or 3 blocks, build Q_o with binary codes for every realised outer data
o and some unrealised ones, contract by brute force with a random A, and
compare with the sum of A(y(x)) over the locally valid terms with o(x)=o.
Also count the scopes of every variable. Mutations (condition (ii) or (iv)
of enc:def-instances dropped) must be detected.

Run: python3 -I f2_counting.py
"""
import os
import random
import sys
from collections import Counter

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import f2_common as fc  # noqa: E402

MAXBITS = 14


def direct(L, o, A):
    return sum(A(fc.output(L, x)) for x in fc.terms(L)
               if fc.locally_valid(L, x) and fc.outer(L, x) == o)


def one_system(rng, mutate=None, stats=None):
    L = fc.random_system(rng)
    os_ = {fc.outer(L, x) for x in fc.terms(L) if fc.locally_valid(L, x)}
    # add unrealised outer data: perturb a subtotal or a count
    extra = set()
    for o in list(os_)[:2]:
        sub, cl = o
        extra.add((tuple(s + 1 for s in sub), cl))
        cl2 = list(cl)
        k = rng.randrange(len(cl2))
        cl2[k] = (cl2[k][0] + 1, cl2[k][1])
        extra.add((sub, tuple(cl2)))
    ny = len(L["out"])
    Atab = {}

    def A(y):
        if y not in Atab:
            Atab[y] = rng.randint(-3, 5)
        return Atab[y]

    bad = 0
    tested = 0
    for o in sorted(os_ | extra, key=repr):
        variables, cons, yv = fc.build_Q(L, o, random.Random(rng.random()), mutate)
        if len(variables) > MAXBITS:
            continue
        lhs = fc.contract(variables, cons, yv, A)
        rhs = direct(L, o, A)
        tested += 1
        if lhs != rhs:
            bad += 1
        if mutate is None:
            assert lhs == rhs, (o, lhs, rhs)
            # scopes: message variables in exactly two, y_u in exactly one
            cnt = Counter(v for scope, _ in cons for v in scope)
            for v in variables:
                want = 2 if v[0] == "m" else 1
                assert cnt[v] == want, (v, cnt[v])
            if stats is not None:
                stats["instances"] += 1
                stats["unrealised"] += o not in os_
                stats["nonzero"] += lhs != 0
                stats["maxbits"] = max(stats["maxbits"], len(variables))
    return tested, bad


def main():
    rng = random.Random(20261228)
    stats = Counter()
    n = 0
    while n < 150:
        t, _ = one_system(rng, None, stats)
        n += t > 0
    print("F2a: %d systems, %d instances Q_o (%d unrealised o, %d with Z != 0),"
          " up to %d variables: all agree, scopes 2/1"
          % (n, stats["instances"], stats["unrealised"], stats["nonzero"], stats["maxbits"]))
    for mut in ("no_send", "no_sub"):
        r = random.Random(7)
        det = 0
        for _ in range(150):
            _, bad = one_system(r, mut)
            det += bad > 0
        assert det > 0, mut
        print("mutation %s: detected in %d of 150 systems" % (mut, det))


if __name__ == "__main__":
    main()
