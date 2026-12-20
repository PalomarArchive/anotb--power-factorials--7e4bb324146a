"""Regenerate the small-m valuation and CRT certificates for Erdős problem 373.

Run with Python 3.10 or newer. The script uses only the standard library.
The search is untrusted. SmallKernel.lean checks the inequalities, the full
cover of possible parameters and every CRT tuple by integer arithmetic.
"""

from argparse import ArgumentParser
from functools import lru_cache
from math import factorial, prod
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1] / "Hickerson"
CAPS = (21, 27, 36, 48, 64, 80, 96, 112, 127)
FACT = [factorial(i) for i in range(129)]
# Choose the first two coefficients of the linear valuation estimates.
SLOPES = {
    2: [(0, 0)],
    3: [(8, 0)],
    5: [(8, 13), (21, 0)],
    7: [(8, 32), (21, 0)],
    11: [(8, 34), (25, 0)],
    13: [(8, 35), (26, 0)],
}
# Minimum and maximum length, number of primes, bit interval growth in percent.
CONFIGS = [(2, 2, 6, 12), (3, 3, 3, 15), (4, 4, 2, 25), (5, 6, 2, 35), (7, 9, 2, 55)]


def vp(a, p):
    """Order of p in a!."""
    v = 0
    while a > 0:
        a //= p
        v += a
    return v


def ceildiv(a, b):
    return -((-a) // b)


@lru_cache(None)
def profile(cap):
    """Find k with (a!)^8 ≤ 2^(b v₂(a!) + c v₃(a!) + k vₚ(a!)) for all a ≤ cap."""
    rows = []
    for p, slopes in SLOPES.items():
        rules = []
        for b, c in slopes:
            k = max(
                ceildiv((FACT[a] ** 8 - 1).bit_length() - b * vp(a, 2) - c * vp(a, 3), vp(a, p))
                for a in range(p, cap + 1)
            )
            k = max(1, k)
            for a in range(2, cap + 1):
                assert FACT[a] ** 8 <= 2 ** (b * vp(a, 2) + c * vp(a, 3) + k * vp(a, p))
            rules.append((b, c, k))
        rows.append((p, rules))
    return rows


def lower8(b, D, d):
    """Integer lower bound for 8 log₂(P) throughout the bit interval."""
    return (((1 << b) - D + 1) ** (8 * d)).bit_length() - 1


def powers(A, D, cap, u, U, v, V, limit):
    """Bound the prime powers dividing single block terms over a valuation rectangle."""
    qs = []
    for p, rules in profile(cap)[:limit]:
        e = max(ceildiv(A - b * U - c * V, k) for b, c, k in rules)
        if p == 2:
            e = max(e, u)
        if p == 3:
            e = max(e, v)
        t = vp(D - 1, p)
        if e > t:
            qs.append((p ** (e - t), p, e - t, t))
    return sorted(qs, reverse=True)


def certificate(b, B, D, qs):
    """Try prefix sets of descending prime powers until every CRT root is excluded."""
    low, high = 1 << b, 1 << B
    if prod(q for q, *_ in qs) < high:
        return None
    M, roots, selected = 1, [0], []
    for q, p, e, t in qs:
        if q <= D:
            continue
        selected.append((p, e, t))
        if M >= high:
            roots = [x for x in roots if x % q < D]
        else:
            inv = pow(M, -1, q)
            roots = [
                z for x in roots for j in range(D)
                if (z := x + M * ((j - x) * inv % q)) < high
            ]
        M *= q
        if M >= high:
            roots = [x for x in roots if x >= low]
            if not roots:
                return selected
    return None


def widen(start, stop, test):
    """Greedily widen a certified interval. Every returned witness is checked by Lean."""
    result = test(stop)
    if result is not None:
        return stop, result
    result = test(start)
    if result is None:
        return start, None
    while start + 1 < stop:
        mid = (start + stop) // 2
        trial = test(mid)
        if trial is None:
            stop = mid
        else:
            start, result = mid, trial
    return start, result


def grid(b, B, d, D, cap, limit):
    """Cover v₂(P) × v₃(P) when 2^b ≤ n < 2^B and d ≤ length ≤ D."""
    A = lower8(b, D, d)
    u_max, v_max = B - 1 + vp(D - 1, 2), B - 1 + vp(D - 1, 3)
    k2, k3 = (rules[0][-1] for p, rules in profile(cap)[:2])

    def strip(u, U):
        # The first box and the first strip also cover smaller, impossible valuations.
        v = max(0, ceildiv(A - 8 * U, k3))
        boxes = []
        while v <= v_max:
            def try_box(V):
                qs = powers(A, D, cap, u, U, v, V, limit)
                return certificate(b, B, D, qs)

            V, witness = widen(v, v_max, try_box)
            if witness is None:
                return None
            boxes.append((V, witness))
            v = V + 1
        return boxes

    strips = []
    u = ceildiv(A, k2)
    while u <= u_max:
        U, boxes = widen(u, u_max, lambda x: strip(u, x))
        if boxes is None:
            return None
        strips.append((U, boxes))
        u = U + 1
    return strips


def scan(d, D, limit, pct):
    b = 20
    while b < 1350:
        B = min(max(b + 1, b * (100 + pct) // 100), 1350)
        while B > b:
            cap = next((a for a in CAPS if FACT[a + 1] > 1 << (B * D)), 127)
            strips = grid(b, B, d, D, cap, limit)
            if strips is not None:
                break
            B -= 1
        else:
            raise ValueError(f"no cover at bit {b} for lengths {d} to {D}")
        yield b, B, cap, strips
        b = B


def lean_tuple(*fields):
    return "⟨" + ", ".join(map(str, fields)) + "⟩"


def lean_list(items, indent=None):
    sep = ", " if indent is None else ",\n" + " " * indent
    return "[" + sep.join(items) + "]"


def header(mod):
    return f"""module

public import Hickerson.{mod}

@[expose] public section

/- Generated by SmallGen.py. The kernel checks all certificate data. -/
namespace Hickerson.Small

set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

"""


def emit(name, contents, check):
    path = ROOT / (name + ".lean")
    contents += "end Hickerson.Small\n"
    if check:
        if path.read_text(encoding="utf-8") != contents:
            raise ValueError(f"regenerated certificate differs in {path}")
    else:
        path.write_text(contents, encoding="utf-8", newline="\n")
    print(name, path.stat().st_size, "bytes", flush=True)


def table(check):
    out = header("SmallKernel")
    for cap in CAPS:
        rows = lean_list((lean_tuple(p, *r) for p, rs in profile(cap) for r in rs), 5)
        out += f"def profile{cap} : Profile :=\n  ⟨{cap},\n    {rows}, by decide +kernel⟩\n\n"
    emit("SmallTable", out, check)


def lean_band(b, B, d, D, cap, strips):
    A = lower8(b, D, d)
    lean_strips = []
    u = 0
    for U, boxes in strips:
        lean_boxes = []
        v = 0
        for V, qs in boxes:
            M = prod(p ** e for p, e, t in qs)
            entries = []
            for p, e, t in qs:
                assert (p == 2 and e + t <= u) or (p == 3 and e + t <= v) or any(
                    x * U + y * V + k * (e + t) < A + k
                    for p0, rs in profile(cap) if p0 == p for x, y, k in rs
                )
                q = p ** e
                entries.append(lean_tuple(p, e, t, pow(M // q, -1, q)))
            lean_boxes.append(f"mkBox {V} " + lean_list(entries))
            v = V + 1
        assert v > B - 1 + vp(D - 1, 3)
        lean_strips.append(lean_tuple(U, lean_list(lean_boxes, 7)))
        u = U + 1
    assert u > B - 1 + vp(D - 1, 2)
    return lean_tuple(B - 1, A, f"profile{cap}", lean_list(lean_strips, 5))


def generate(d, D, limit, pct, check):
    out = header("SmallTable")
    parts, proofs = [], []
    first, batch = 20, 0
    bands = nstrips = nboxes = checks = 0
    for b, B, cap, strips in scan(d, D, limit, pct):
        parts.append(lean_band(b, B, d, D, cap, strips))
        bands += 1
        nstrips += len(strips)
        nboxes += sum(len(boxes) for U, boxes in strips)
        count = sum(D ** len(qs) for U, boxes in strips for V, qs in boxes)
        checks += count
        batch += count
        if B == 1350 or batch >= 1800:
            tag = f"{d}_{len(proofs) + 1}"
            proofs.append("done" + tag)
            out += f"private def bands{tag} : List Band :=\n  {lean_list(parts, 3)}\n\n"
            out += f"""private theorem done{tag} : Done {d} {D} {first} {B} := by
  intro n d m l h hδ hd hm hlo hhi
  exact reject (zs := bands{tag}) (by decide +kernel) h hδ hd hm hlo hhi

"""
            first, batch, parts = B, 0, []
    proof = proofs[-1]
    for item in reversed(proofs[:-1]):
        proof = f"{item}.merge\n    ({proof})"
    out += f"theorem done{d} : Done {d} {D} 20 1350 :=\n  {proof}\n\n"
    emit(f"SmallData{d}", out, check)
    print(f"  {bands} bands, {nstrips} strips, {nboxes} boxes, {checks} CRT tuples")


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="compare existing files without writing")
    args = parser.parse_args()
    table(args.check)
    for config in CONFIGS:
        generate(*config, args.check)
