"""Check F2b (enc:determined): add computed fields (two in sequence, the
second reading a link added for the first) to random local systems of
check F2a and compare the sums of A over locally valid terms, directly and
through the instances Q_o of enc:counting summed over all outer data.
Negative case: an added field that no check reads multiplies the count by
its number of values. Mutation: the pinning check of a computed field
dropped must be detected.

Run: python3 -I f2_determined.py
"""
import os
import random
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import f2_common as fc  # noqa: E402


def add_field(L, s0, Z, pin, new_links):
    """L+ with a field z in Z at cell s0. pin(x_s0, z, pays) -> 0/1 is the
    extra check at s0 (pays: all payloads received by s0 in L+, old links
    first); new_links: list of (receiver, type, payload function of (x, z)).
    Other checks ignore the added links."""
    S = L["S"]
    X = [[(v, z) for v in L["X"][s] for z in (Z if s == s0 else [None])] for s in range(S)]
    links = [(a, b, t, {w: pay[w[0]] for w in X[a]}) for (a, b, t, pay) in L["links"]]
    for (b, t, f) in new_links:
        links.append((s0, b, t, {w: f(w[0], w[1]) for w in X[s0]}))
    nold = [len(fc.received(L, s)) for s in range(S)]
    check = []
    for s in range(S):
        def C(w, pays, s=s):
            if not L["check"][s](w[0], pays[:nold[s]]):
                return 0
            if s == s0:
                return pin(w[0], w[1], pays)
            return 1
        check.append(C)
    q = [{w: L["q"][s][w[0]] for w in X[s]} for s in range(S)]
    out = [(s, {w: f[w[0]] for w in X[s]}) for s, f in L["out"]]
    return dict(S=S, J=L["J"], group=L["group"], X=X, links=links, check=check, q=q, out=out)


def lv_sum(L, A):
    return sum(A(fc.output(L, x)) for x in fc.terms(L) if fc.locally_valid(L, x))


def via_instances(L, A, rng):
    os_ = {fc.outer(L, x) for x in fc.terms(L) if fc.locally_valid(L, x)}
    tot = 0
    for o in os_:
        v, c, yv = fc.build_Q(L, o, random.Random(rng.random()))
        if len(v) > 14:
            return None
        tot += fc.contract(v, c, yv, A)
    return tot


def trial(rng, mutate=False):
    L = fc.random_system(rng)
    Atab = {}

    def A(y):
        if y not in Atab:
            Atab[y] = rng.randint(-2, 5)
        return Atab[y]

    base = lv_sum(L, A)
    S = L["S"]
    s0, s1 = rng.sample(range(S), 2)
    h1 = fc.Memo(random.Random(rng.random()), 0.5)
    # field 1 at s0: a bit computed from x_s0 and the payloads it receives
    pin1 = (lambda v, z, pays: 1) if mutate else (lambda v, z, pays: int(z == h1(v, pays)))
    L1 = add_field(L, s0, [0, 1], pin1,
                   [(s1, rng.randint(0, 1), lambda v, z: str(z))])
    # field 2 at s1: a value in {0,1,2} computed from all it receives,
    # including the new link carrying field 1
    h2 = fc.Memo(random.Random(rng.random()), 0.5)
    L2 = add_field(L1, s1, [0, 1, 2],
                   lambda v, z, pays: int(z == (h2(v, pays) + len(pays)) % 3), [])
    s1_sum = lv_sum(L2, A)
    inst = via_instances(L2, A, rng) if not mutate else None
    # negative case: a field at s1 read by no check doubles the count
    L3 = add_field(L, s1, [0, 1], lambda v, z, pays: 1, [])
    return base, s1_sum, inst, lv_sum(L3, A)


def main():
    rng = random.Random(4242)
    n_inst = 0
    nonzero = 0
    for _ in range(200):
        base, s, inst, neg = trial(rng)
        assert s == base, (s, base)
        if inst is not None:
            assert inst == base, (inst, base)
            n_inst += 1
        assert neg == 2 * base
        nonzero += base != 0
    print("F2b: 200 systems (%d with nonzero sum), two computed fields in sequence:"
          " sums agree; through instances for %d; unread field doubles: yes"
          % (nonzero, n_inst))
    r = random.Random(99)
    det = 0
    for _ in range(200):
        base, s, _, _ = trial(r, mutate=True)
        det += s != base
    assert det > 0
    print("mutation (pinning check of field 1 dropped): detected in %d of 200" % det)


if __name__ == "__main__":
    main()
