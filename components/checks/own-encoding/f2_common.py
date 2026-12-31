"""Shared code for checks F2a and F2b: random local systems (enc:def-local),
their instances Q_o (enc:def-instances) and brute-force contraction.

A local system is a dict with
  cells 0..S-1 (keys 'S'), block group[s] in 0..J-1 (key 'group'),
  X[s]: list of local values (hashable),
  links: list of (sender, receiver, type, payload) with payload a dict
         local value of the sender -> None (the value none) or a str over {0,1},
  check[s]: function (x_s, tuple of payloads of received links, in the
            order of `links`) -> 0/1,
  q[s]: dict local value -> int (k = 1 additive quantity),
  out: list of (cell, dict local value -> 0/1), one per u in U.
"""
import itertools
import math
import random


class Memo:
    """A fixed random Boolean function, filled lazily (bias p for 1)."""

    def __init__(self, rng, p):
        self.rng, self.p, self.t = rng, p, {}

    def __call__(self, *key):
        if key not in self.t:
            self.t[key] = 1 if self.rng.random() < self.p else 0
        return self.t[key]


WORDS = ["", "0", "1", "01", "10"]


def random_system(rng, max_sites=6):
    S = rng.randint(3, max_sites)
    J = rng.choice([2, 3]) if S >= 3 else 2
    group = [i % J for i in range(S)]
    rng.shuffle(group)
    X = [list(range(rng.randint(1, 3))) for _ in range(S)]
    links = []
    for _ in range(rng.randint(1, 6)):
        a, b = rng.sample(range(S), 2)
        t = rng.randint(0, 1)
        pay = {v: (None if rng.random() < 0.35 else rng.choice(WORDS)) for v in X[a]}
        links.append((a, b, t, pay))
    check = [Memo(random.Random(rng.random()), 0.8) for _ in range(S)]
    q = [{v: rng.randint(0, 1) for v in X[s]} for s in range(S)]
    out = [(rng.randrange(S), None) for _ in range(rng.randint(0, 2))]
    out = [(s, {v: rng.randint(0, 1) for v in X[s]}) for s, _ in out]
    return dict(S=S, J=J, group=group, X=X, links=links, check=check, q=q, out=out)


def received(L, s):
    return [i for i, l in enumerate(L["links"]) if l[1] == s]


def channels(L):
    J = L["J"]
    return [(g, h, t) for g in range(J) for h in range(J) if g != h for t in (0, 1)]


def chan_links(L, ch):
    g, h, t = ch
    return [i for i, (a, b, ty, _) in enumerate(L["links"])
            if L["group"][a] == g and L["group"][b] == h and ty == t]


def message(L, ch, x):
    return frozenset((i, L["links"][i][3][x[L["links"][i][0]]])
                     for i in chan_links(L, ch)
                     if L["links"][i][3][x[L["links"][i][0]]] is not None)


def locally_valid(L, x):
    for s in range(L["S"]):
        pays = tuple(L["links"][i][3][x[L["links"][i][0]]] for i in received(L, s))
        if not L["check"][s](x[s], pays):
            return False
    return True


def outer(L, x):
    sub = tuple(sum(L["q"][s][x[s]] for s in range(L["S"]) if L["group"][s] == g)
                for g in range(L["J"]))
    cl = []
    for ch in channels(L):
        M = message(L, ch, x)
        cl.append((len(M), sum(len(p) for _, p in M)))
    return (sub, tuple(cl))


def output(L, x):
    return tuple(f[x[s]] for s, f in L["out"])


def terms(L):
    return itertools.product(*L["X"])


def words_of_total(c, P):
    """All c-tuples of words over {0,1} of total length P."""
    for lens in itertools.product(range(P + 1), repeat=c):
        if sum(lens) != P:
            continue
        for bits in itertools.product("01", repeat=P):
            w, k = [], 0
            for ln in lens:
                w.append("".join(bits[k:k + ln]))
                k += ln
            yield tuple(w)


def domain(L, ch, c, P):
    pl = chan_links(L, ch)
    D = []
    for sub in itertools.combinations(pl, c):
        for w in words_of_total(c, P):
            D.append(frozenset(zip(sub, w)))
    return D


def nbits(D):
    return math.ceil(math.log2(max(1, len(D))))


def build_Q(L, o, rng, mutate=None):
    """Instance Q_o: returns (variables, constraints) where variables are
    names, each constraint is (scope, function on dict var->bit)."""
    sub, cl = o
    chs = channels(L)
    code, dec, var = {}, {}, {}
    for k, ch in enumerate(chs):
        D = domain(L, ch, *cl[k])
        rng.shuffle(D)  # a random fixed injective code
        b = nbits(D)
        var[ch] = [("m", ch, j) for j in range(b)]
        dec[ch] = {tuple((i >> j) & 1 for j in range(b)): d for i, d in enumerate(D)}
        code[ch] = {d: c for c, d in dec[ch].items()}
    yv = [("y", u) for u in range(len(L["out"]))]
    cons = []
    for g in range(L["J"]):
        sites = [s for s in range(L["S"]) if L["group"][s] == g]
        inc = [ch for ch in chs if ch[0] == g or ch[1] == g]
        scope = [v for ch in inc for v in var[ch]] + \
                [("y", u) for u, (s, _) in enumerate(L["out"]) if L["group"][s] == g]

        def f(a, g=g, sites=sites, inc=inc):
            Dm = {}
            for ch in inc:  # condition (i)
                key = tuple(a[v] for v in var[ch])
                if key not in dec[ch]:
                    return 0
                Dm[ch] = dec[ch][key]
            cnt = 0
            for xg in itertools.product(*[L["X"][s] for s in sites]):
                x = dict(zip(sites, xg))
                ok = True
                if mutate != "no_send":  # condition (ii)
                    for ch in inc:
                        if ch[0] == g and Dm[ch] != message(L, ch, x):
                            ok = False
                            break
                if not ok:
                    continue
                for s in sites:  # condition (iii)
                    pays = []
                    for i in received(L, s):
                        snd = L["links"][i][0]
                        if L["group"][snd] == g:
                            pays.append(L["links"][i][3][x[snd]])
                        else:
                            ch = (L["group"][snd], g, L["links"][i][2])
                            pp = [p for (j, p) in Dm[ch] if j == i]
                            pays.append(pp[0] if pp else None)
                    if not L["check"][s](x[s], tuple(pays)):
                        ok = False
                        break
                if not ok:
                    continue
                if mutate != "no_sub" and sum(L["q"][s][x[s]] for s in sites) != sub[g]:
                    continue  # condition (iv)
                if any(L["group"][s] == g and a[("y", u)] != fu[x[s]]
                       for u, (s, fu) in enumerate(L["out"])):
                    continue  # condition (v)
                cnt += 1
            return cnt

        cons.append((scope, f))
    variables = [v for ch in chs for v in var[ch]] + yv
    return variables, cons, yv


def contract(variables, cons, yv, A):
    total = 0
    for bits in itertools.product((0, 1), repeat=len(variables)):
        a = dict(zip(variables, bits))
        val = A(tuple(a[v] for v in yv))
        if val == 0:
            continue
        for scope, f in cons:
            val *= f(a)
            if val == 0:
                break
        total += val
    return total
