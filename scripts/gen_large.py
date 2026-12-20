"""Regenerate the 107 intervals and 141 relations in Hickerson/LargeTable.lean.

The search uses python-flint 0.9.0. Checking a candidate in Lean needs no
external library. The proof checks all interval endpoints and coefficients.
"""

from argparse import ArgumentParser
from bisect import bisect_right
from itertools import accumulate
from math import factorial, isqrt, prod
from pathlib import Path

from flint import fmpz_mat

if not __debug__:
    raise RuntimeError("Assertions must be enabled.")

PRIMES = [p for p in range(2, 4097) if all(p % j for j in range(2, isqrt(p) + 1))]
REBATES = [(2, 297), (3, 290), (4, 223), (5, 200), (6, 189),
           (8, 28), (10, 17), (20, 36), (30, 14), (40, 10)]
LENGTHS = [(2, 2), (3, 4), (5, 12)]
TARGET = Path(__file__).resolve().parent.parent / "Hickerson" / "LargeTable.lean"


def weight(x):
    return (x**256).bit_length()


PREFIX = [0] + list(accumulate(weight(p) for p in PRIMES[2:]))


def theta(x):
    return PREFIX[max(0, bisect_right(PRIMES, x) - 2)]


def budget(a, b, d):
    s = d + d % 2
    reps = sum(((d - 1) // p) * weight(p) for p in PRIMES[2:] if p < d)
    cost = 15 * (s // 2) * 1000 * 256 + 1304 * (theta(b) + reps)
    cost -= sum(c * max(0, theta(a // t) - theta(d - 1)) for t, c in REBATES)
    return 2 + 3 * cost // (410 * 256 * s)


def val(a, p):
    """The p-adic order of a!."""
    r = 0
    while a:
        a //= p
        r += a
    return r


def fraction_round(z):
    numerator, denominator = int(z.p), int(z.q)
    return (2 * numerator + denominator) // (2 * denominator)


def modulus(a, d, p, u, v):
    extra = u if p == 2 else v if p == 3 else 0
    return p ** (val(a, p) - val(d - 1, p) + extra)


def relation(a, d, B, u, v, r, strength):
    """Find positive integral coefficients by rounding a target in a reduced basis."""
    primes = PRIMES[:r]
    powers = [modulus(a, d, p, u, v) for p in primes]
    D = prod(powers)
    assert D > 1 << B

    # Coordinates are the scaled nonreference coefficients, followed by a
    # multiple of their sum minus the reference coefficient. For d > 2 the
    # geometric scales favor dominance of each large coefficient over the
    # sum of the smaller ones. Only the final integer inequalities matter.
    base = 1 if d == 2 else 2 * d
    weights = [base ** (r - 1 - i) for i in range(1, r)]
    slack = weights[0] * strength
    step = [D // q for q in powers]
    rows = [
        [step[i] * weights[j - 1] if j == i else 0 for j in range(1, r)]
        + [step[i] * slack * (1 << B) * (-1 if i == 0 else 1)]
        for i in range(r)
    ]
    matrix = fmpz_mat(rows).lll()
    x = matrix.transpose().solve(fmpz_mat([[1]] * (r - 1) + [[0]]))
    z = matrix.transpose().solve(fmpz_mat([[0]] * (r - 1) + [[-1]]))
    xc, zc = x.entries(), z.entries()
    for pct in (65, 80, 90, 55, 73, 85, 93, 50, 40, 75, 82, 87, 69, 57, 60, 77, 81, 88, 64, 71):
        target = D * pct // (100 * (r - 1 if d == 2 else d))
        last = target * (2 if pct % 2 else 1)
        cs = [fraction_round(t * target + w * last) for t, w in zip(xc, zc)]
        result = [int(q) for q in (fmpz_mat([cs]) * matrix).entries()]
        entries = [value // scale for value, scale in zip(result[:-1], weights)]
        k = -result[-1] // (slack * (1 << B))
        Y = sum(entries) + k
        if k <= 0 or Y <= 0 or any(j < 0 for j in entries):
            continue
        bound = k << B
        if (d - 1) * sum(entries) + bound >= D:
            continue
        body = []
        for i, t in enumerate(entries, 1):
            if t == 0:
                continue
            if t <= bound:
                break
            if d != 2:
                bound += (d - 1) * t
            assert t % step[i] == 0
            body.append((primes[i], t // step[i]))
        else:
            assert Y % step[0] == 0
            return D, Y // step[0], body[::-1]
    return None


def try_relation(a, d, B, u=0, v=0, limit=37):
    D = 1
    for r, p in enumerate(PRIMES[:limit], 1):
        if p > a:
            break
        D *= modulus(a, d, p, u, v)
        # Skip some short prefixes that leave very little room for rounding.
        if d == 2:
            required = r * (r + 1).bit_length() + r
        else:
            required = r * (r - 1) * (2 * d - 1).bit_length() // 2 + r
        if D.bit_length() - B < required and r < min(limit, bisect_right(PRIMES, a)):
            continue
        if D <= 1 << B:
            continue
        for strength in (8, 4, 16):
            cert = relation(a, d, B, u, v, r, strength)
            if cert:
                return cert
    return None


def interval(a, b, lo, hi):
    B = max(budget(a, b, d) for d in range(lo, hi + 1))
    if lo > 2 or a >= 200:
        direct = try_relation(a, hi, B, limit=29 if lo == 2 else 16)
        if direct:
            return B, 0, 0, 0, 0, [direct]
        if lo > 2 or b > 300:
            return None

    # For d = 2, sufficiently large n forces extra powers of 2 or 3.
    margin = factorial(a).bit_length() - B
    for target in (198, 185, 175, 165, 155):
        low = min(B, prod(p ** val(a, p) for p in PRIMES[:32]).bit_length() - target)
        Y = 2 * low - 1 - factorial(b).bit_length()
        x = (Y + 6) // 7
        y = (Y + 3) // 4
        z = (Y - y + 11) // 12
        if Y <= 0 or margin + min(y, x + (3**z).bit_length()) < 145:
            continue
        direct = try_relation(a, 2, low, limit=32)
        if not direct:
            continue
        if low == B:
            return B, 0, 0, 0, 0, [direct]
        only2 = try_relation(a, 2, B, y, 0, limit=34)
        if not only2:
            continue
        pair = try_relation(a, 2, B, x, z, limit=34)
        if pair:
            return B, low, x, y, z, [direct, only2, pair]
    return None


def write_cert(cert):
    D, ref, body = cert
    rest = ", ".join(f"({p}, 0x{q:x})" for p, q in body)
    return f"⟨0x{D:x}, 0x{ref:x}, [{rest}]⟩"


def write_case(b, result):
    B, h, x, y, z, certs = result
    if h:
        assert b <= 300 and factorial(b) << (7 * x) < 1 << (2 * h + 6)
        assert factorial(b) << (y + 12 * z) < 1 << (2 * h + 11)
        kind = f".split {h} {x} {y} {z} "
    else:
        kind = ".plain "
    return f"⟨{b}, {B}, {kind}" + " ".join(write_cert(c) for c in certs) + "⟩"


def ceiling(a, lo):
    if lo == 2:
        if a < 200:
            return PRIMES[bisect_right(PRIMES, a)] - 1
        pct = 104 if a <= 280 else 107 if 500 < a <= 1600 else 106
    elif lo == 3:
        pct = 106 if a < 194 else 113 if a < 340 else 121
    else:
        pct = 116 if a < 240 else 128
    return min(a * pct // 100, 4095)


def generate(lo, hi):
    a = 128
    rows = []
    relations = 0
    while a < 4096:
        b = ceiling(a, lo)
        while True:
            result = interval(a, b, lo, hi)
            if result:
                break
            if b == a:
                raise ArithmeticError((lo, hi, a, b))
            b = (a + b) // 2
        rows.append(write_case(b, result))
        relations += len(result[-1])
        a = b + 1
    print(f"d = {lo}..{hi}: {len(rows)} intervals, {relations} relations", flush=True)
    return rows


def source():
    out = [
        "module", "", "public import Hickerson.LargeCover", "",
        "@[expose] public section", "",
        "/- Generated by scripts/gen_large.py. Each interval and integer relation",
        "   is checked below by reduction in the Lean kernel. -/", "",
        "namespace Hickerson.Large", "",
        "set_option maxRecDepth 16384", "set_option maxHeartbeats 8000000", "",
    ]
    for lo, hi in LENGTHS:
        out.extend([
            f"def rows{lo} : List Row := [",
            "  " + ",\n  ".join(generate(lo, hi)) + "]", "",
            f"theorem rows{lo}_checked : cover {lo} {hi} 128 rows{lo} = true := by",
            "  decide +kernel", "",
        ])
    out.extend(["end Hickerson.Large", ""])
    return "\n".join(out)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="compare existing data without writing")
    args = parser.parse_args()
    result = source()
    if args.check:
        if result != TARGET.read_text(encoding="utf-8"):
            raise SystemExit("Certificate search produced different data. Check the python-flint build.")
        print("LargeTable.lean reproduced exactly.")
    else:
        TARGET.write_text(result, encoding="utf-8", newline="\n")
