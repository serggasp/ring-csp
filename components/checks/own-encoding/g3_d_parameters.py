"""Check G3d: the parameter facts used by Part G.3, for every lambda in range.

For ell = ceil(log(S+2)) we take Delta_s = ell^2, lambda = ceil(log(2 ell)),
t_i = 2^{2^i+i+1}, P_i = prod_{j<i} t_j, h = min{i : P_i >= ell^2},
bar h = floor(h/2) (written c in the code), all logarithms base 2, computed exactly in log space.
Checked, for ell = 2..2^17 exactly and ell = 2^L, 2^L + 1 for L <= 4096:
 (a) 2^h < 4 lambda + 2 and 4^{bar h} <= 2^h;
 (b) log P_h < 2^{h+1} and 2^h > log ell >= lambda - 2 (the steps of the
     proof of enc:eq-Pc);
 (c) enc:eq-Pc, which the paper states as lambda = O(P_{bar h}) and
     4^h = O(lambda P_{bar h}) (the proof only
     says that lambda 2^{1-sqrt((lambda-2)/2)} is bounded): checked here with
     the witnessing constants, lambda <= 6 P_{bar h} and
     4^h <= 156 lambda P_{bar h} (156 = 26 * 6; C1 in the code), and the
     analytic bound lambda 2^{1-sqrt((lambda-2)/2)} <= 6 on a fine grid of
     real lambda in [2, 10^4], maximum below 5.2 near lambda = 14 (beyond
     10^4 it decreases: the exponent dominates);
 (d) the array bits of enc:paths (ii) per task, (lambda 4^{bar h} + lambda
     4^h / P_{bar h}), are O(lambda^2), checked as at most C_arr lambda^2 with
     C_arr = 4 + 2/2 + 156 (from 4^{bar h} < 4 lambda + 2 and (c));
 (e) log |Ball_{4^h}| <= 4^h log(2 Delta_s + 1) <= 32 lambda^3 + 34 lambda^2
     (enc:payload: every per-cell bound is 2^{O(lambda^3)}), and the number of
     junction senders (2 Delta_s + 1)^{4^{bar h}} has log at most 9 lambda^2.
Mutation (Z): second segments at every task (bar h = 0 in (d), so the array
bits are lambda 4^h per task); (d) must fail for large lambda.
Run: python3 -I g3_d_parameters.py
"""
import math

C3 = 6
C1 = 26 * C3
C_ARR = 4 + 1 + C1


def logt(j):
    return 2 ** j + j + 1


def params(logell, lam):
    """h, c, log P_c, log P_h from log ell (float or int) and lambda."""
    target = 2 * logell
    logP, i = 0, 0
    logPs = [0]
    while logP < target:
        logP += logt(i)
        i += 1
        logPs.append(logP)
    h = i
    c = h // 2
    return h, c, logPs[c], logPs[h]


def check_one(logell, lam, mut=False):
    h, c, lPc, lPh = params(logell, lam)
    errs = []
    if not (2 ** h < 4 * lam + 2):
        errs.append("2^h")
    if not (4 ** c <= 2 ** h):
        errs.append("4^c")
    if h > 0 and not (lPh < 2 ** (h + 1)):
        errs.append("logPh")
    if not (2 ** h > logell >= lam - 2 - 1e-12):
        errs.append("2^h>logell")
    # (c) in log space
    if not (math.log2(lam) <= math.log2(C3) + lPc + 1e-12):
        errs.append("lam<=c3Pc")
    if not (2 * h <= math.log2(C1 * lam) + lPc + 1e-12):
        errs.append("4^h<=c1 lam Pc")
    # (d)
    cc = 0 if mut else c
    lPcc = 0 if mut else lPc
    arr = lam * 4 ** cc + lam * 2 ** (2 * h - lPcc)
    if arr > C_ARR * lam ** 2:
        errs.append("array bits")
    # (e)
    logball = 4 ** h * math.log2(2 * 2 ** (2 * logell) + 1) if logell < 500 else 4 ** h * (2 * logell + 1.01)
    if logball > 32 * lam ** 3 + 34 * lam ** 2:
        errs.append("ball")
    logj = 4 ** c * (math.log2(2 * 2 ** (2 * logell) + 1) if logell < 500 else 2 * logell + 1.01)
    if logj > 9 * lam ** 2:
        errs.append("junction")
    return errs, (h, c, lPc)


def cases():
    for ell in range(2, 2 ** 17 + 1):
        yield math.log2(ell), math.ceil(math.log2(2 * ell) - 1e-12) if ell & (ell - 1) else int(math.log2(ell)) + 1, ell
    for L in range(17, 4097):
        yield L, L + 1, "2^%d" % L
        yield L + 1e-9, L + 2, "2^%d+1" % L  # log(2^L + 1) > L, lambda = L + 2


def main():
    fails, n, hs = 0, 0, set()
    for logell, lam, tag in cases():
        errs, (h, c, lPc) = check_one(logell, lam)
        n += 1
        hs.add(h)
        if errs:
            fails += 1
            if fails < 10:
                print("FAIL", tag, lam, h, c, lPc, errs)
    # analytic bound on a grid
    gmax, at = 0, None
    x = 2.0
    while x <= 1e4:
        g = x * 2 ** (1 - math.sqrt((x - 2) / 2))
        if g > gmax:
            gmax, at = g, x
        x += 0.001 if x < 100 else 0.5
    print("G3d: cases", n, "h values", sorted(hs), "fails", fails,
          "max lambda 2^(1-sqrt((lambda-2)/2)) = %.4f at %.2f" % (gmax, at))
    assert fails == 0 and gmax < 5.2 and 12 < at < 16, "G3d FAILED"
    # mutation (Z)
    detected = False
    for logell, lam, tag in cases():
        errs, _ = check_one(logell, lam, mut=True)
        if "array bits" in errs:
            detected = True
            print("  mutation Z detected at ell =", tag, "lambda =", lam)
            break
    assert detected, "mutation Z not detected"
    print("G3d: all checks passed; mutation Z detected")


if __name__ == "__main__":
    main()
