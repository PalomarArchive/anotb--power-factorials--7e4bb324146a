"""Read the finite Hickerson tables as data and check them with exact integers.

Usage: python replay.py /path/to/factorial-lean/Hickerson
Python 3.10+ with the standard library. No Lean or certificate generators needed.
This is an additional arithmetic check, not a verifier for the analytic theorems.
"""
from ast import literal_eval
from fractions import Fraction as F
from itertools import accumulate, product
from math import factorial, isqrt, prod
from pathlib import Path
from re import DOTALL, findall, fullmatch, search, sub
from sys import argv

if not __debug__:
    raise RuntimeError("Assertions must be enabled.")


def source_dir():
    if len(argv) > 1:
        root = Path(argv[1])
        return root / "Hickerson" if (root / "Hickerson").is_dir() else root
    for base in Path(__file__).resolve().parents:
        for rel in ("Hickerson", "factorial-lean/Hickerson"):
            root = base / rel
            if (root / "LargeTable.lean").is_file():
                return root
    raise FileNotFoundError("Pass the directory containing LargeTable.lean.")


ROOT = source_dir()


def text(module):
    return (ROOT / (module + ".lean")).read_text(encoding="utf-8-sig")


def data(src):
    # Lean integer tuples and lists only. No generated expression is executed.
    src = src.replace("⟨", "(").replace("⟩", ")")
    assert fullmatch(r"[\s0-9a-fx,()\[\]]+", src)
    return literal_eval(src)


def vp(i, p):
    """Valuation of i!."""
    v = 0
    while i:
        i //= p
        v += i
    return v


def lg_floor(n):
    assert n > 0
    return n.bit_length() - 1


def exact_constants():
    def log_bounds(x):
        y = F(x - 1) / (x + 1)
        assert 0 <= y < 1
        lower = sum(2*y**j/j for j in range(1, 65, 2))
        return lower, lower + 2*y**65/(65*(1-y*y))

    L2, U2 = log_bounds(2)
    U3 = log_bounds(3)[1]
    B = F(24, 5)*log_bounds(F(7, 2))[1] - 2*log_bounds(F(5, 2))[0] - F(483, 100)
    assert 2*(F(1, 1000) + max(0, log_bounds(6)[1]+B)) + 4*U2 + 4*U3 < 10
    assert 40*L2 > 27 and 15*L2 > 10 and 370*L2 > 256 and 10*U2 < 9
    x, y, z = F(1870828, 10**6), F(964678, 10**6), F(732997, 10**6)
    assert x*x < F(7, 2) and y**8 < F(3, 4) and z**8 < F(1, 12)
    assert x*(y+z)/2 > F(1588, 1000)
    kap = F(41, 300)
    assert F(47,100)-F(1,3) == kap
    assert F(47,100)+F(5,6) <= F(1304,1000)
    for j, loss in [(F(3,2),500)] + [(t,1304-sum(c for k,c in REBATES if k<=t))
                                      for t,_ in REBATES]:
        e = F(loss, 1000) + (min(0, F(j, 6)-1) if j>=2 else 0)
        assert e >= 0 and (F(127,100)*j-e)**2 <= F(794,625)**2*(j*j-1)
    assert F(794,625) > F(127,100)
    for a in range(2, 301):
        value = factorial(a)
        if a <= 31:
            assert value**2 <= 1 << (9 * vp(a, 2))
        if a <= 127:
            assert value <= 1 << (6 * vp(a, 2))
        assert value <= 1 << (7 * vp(a, 2))
        assert value <= 1 << (vp(a, 2) + 12*vp(a, 3))
    print("Numerical constants and factorial comparisons passed.")


def first_cases():
    def residual(P, bound, acc):
        if P == 1:
            yield acc
        for a in range(2, bound+1):
            if P % factorial(a):
                break
            yield from residual(P // factorial(a), a, acc + (a,))

    known = [(n, l) for n in range(2, 17) for l in residual(factorial(n), n-2, ())]
    assert sorted(known) == [(9, (7, 3, 3, 2)), (10, (7, 5, 3)), (10, (7, 6)), (16, (14, 5, 2))]
    print("Exact solutions through 16:", sorted(known))

    def trial(n, d, mmax):
        P = prod(range(n-d+1, n+1))
        for m in range(2, min(mmax, n-d)+1):
            if P % factorial(m):
                break
            q = P // factorial(m)
            if q not in (1, 2, 6) and q % 4:
                continue
            Q = factorial(m)**20
            assert any(Q % (n-i) for i in range(d)), (n,d,m)

    # A direct scan here avoids needing the 48-term prime-gap lemma.
    for n in range(17, 4096):
        for d in range(2, n-1):
            if any(IS_PRIME[n-i] for i in range(d)):
                break
            trial(n, d, n-d)
    count = 0
    for j in range(12, 20):
        for d in range(2, 15):
            q = 1 << max(0, (2*d*(j-1)+8)//9 - (d-2))
            for r in range(d):
                for n in range((1<<j)+((r-(1<<j)) % q), 1<<(j+1), q):
                    count += 1
                    trial(n, d, 31)
    print(f"No candidates for 17 <= n < 2^20, including {count:,} dyadic trials above 4095.")


def primes(limit):
    f = bytearray([1])*(limit+1)
    f[:2] = b"\x00\x00"
    for p in range(2, isqrt(limit)+1):
        if f[p]:
            f[p*p::p] = bytes(1+(limit-p*p)//p)
    return f


IS_PRIME = primes(65536)
W = [(p**256).bit_length() if IS_PRIME[p] and p>=5 else 0 for p in range(65537)]
T = list(accumulate(W))
REBATES = data(search(r"def rebates[^:]*: .*?:=\s*(\[.*?\])", text("Basic"), DOTALL).group(1))
assert REBATES == [(2,297),(3,290),(4,223),(5,200),(6,189),
                   (8,28),(10,17),(20,36),(30,14),(40,10)]


def cutoff():
    weights = [1304,1007,494,77,60,10]
    for i, w in enumerate(weights):
        assert 1304-sum(c for j,c in REBATES if j<=2**i) == w
    assert 257*sum(F(w,2**i) for i,w in enumerate(weights)) <= 499785
    assert 257*sum(weights) == 758664
    assert (410*3726-3*499785)*128 > 3*(1304*514+F(3840000+758664+1304*514,16))
    assert T[127] <= 50000
    assert 410*256*2*1349 > 3*(15*1000*256+1304*T[127])
    cuts = data(search(r"private def cuts : List ℕ := (\[.*?\])", text("Theta"), DOTALL).group(1))
    a, minimum = 4096, None
    for b in cuts:
        assert a <= b <= 65535
        C = 15*8*1000*256 + 1304*(T[b]+4*514*15)-sum(c*T[a//j] for j,c in REBATES)
        gap = 410*a*2702 - 3*C
        assert gap > 0, (a,b,gap)
        minimum = gap if minimum is None else min(minimum,gap)
        a = b+1
    assert a == 65536
    print(f"{len(cuts)} prime-sum intervals excluded, minimum integer gap {minimum:,}.")


def budget(a,b,d):
    s = d+d%2
    repeats = sum(((d-1)//p)*W[p] for p in range(5,d))
    C = 15*(s//2)*1000*256+1304*(T[b]+repeats)
    C -= sum(c*max(0,T[a//j]-T[d-1]) for j,c in REBATES)
    assert C >= 0
    return 2+3*C//(410*256*s)


def big_cert(a,d,B,u,v,cert):
    D, ref, body = cert

    def coeff(p,c):
        assert IS_PRIME[p]
        e = vp(a,p)-vp(d-1,p)+(u if p==2 else v if p==3 else 0)
        assert e >= 0
        q = p**e
        assert D%q == 0
        return (D//q)*c

    Y = coeff(2,ref)
    A = [coeff(p,z) for p,z in body]
    k = Y-sum(A)
    gap = k<<B
    assert k>0 and (d-1)*sum(A)+gap < D
    s = 0
    for w in reversed(A):
        assert w > gap+(0 if d==2 else (d-1)*s)
        s += w
    return 1+len(A)


def large():
    table = text("LargeTable")
    for lo,d in ((2,2),(3,4),(5,12)):
        block = table.split(f"def rows{lo} : List Row := [")[1].split("theorem")[0].strip()[:-1]
        a, count, certs, maxB = 128, 0, [], 0
        for line in block.strip().splitlines():
            match = fullmatch(r"⟨(\d+), (\d+), \.(plain|split) (.*?)⟩,?",line.strip())
            b,B = map(int, match.group(1,2))
            mode, rest = match.group(3,4)
            assert a<=b<=4095 and B>=max(budget(a,b,t) for t in range(lo,d+1))
            maxB = max(maxB,B)
            if mode=="plain":
                args = [(B,0,0)]
            else:
                h,x,y,z,rest = rest.split(" ",4)
                h,x,y,z = map(int,(h,x,y,z))
                assert d==2 and b<=300
                assert factorial(b) << (7*x) < 1<<(2*h+6)
                assert factorial(b) << (y+12*z) < 1<<(2*h+11)
                args = [(h,0,0),(B,y,0),(B,x,z)]
            boxes = data("["+rest.replace("⟩ ⟨","⟩, ⟨")+"]")
            for triple, box in zip(args,boxes,strict=True):
                certs.append(big_cert(a,d,*triple,box))
            a = b+1
            count += 1
        assert a == 4096
        print(f"d={lo}..{d}: {count} intervals, {len(certs)} relations, "
              f"{sum(certs)} prime powers, max width {max(certs)}, max B {maxB}.")


def small():
    tables = {}
    for cap,raw in findall(r"def profile(\d+) : Profile :=\s*⟨\d+,\s*(\[.*?\]), by",text("SmallTable"),DOTALL):
        cap=int(cap)
        rows = data(raw)
        for p,b,c,k in rows:
            assert IS_PRIME[p] and k>0
            for i in range(cap+1):
                assert factorial(i)**8 <= 1 << (b*vp(i,2)+c*vp(i,3)+k*vp(i,p))
        tables[cap]=rows
    for lo,d in ((2,2),(3,3),(4,4),(5,6),(7,9)):
        b=20
        bands=nstrips=boxes=roots=0
        raw=text(f"SmallData{lo}")
        for group in findall(r"private def bands\d+_\d+ : List Band :=\s*(\[.*?\])\s*private theorem",raw,DOTALL):
            group=sub(r"mkBox (\d+) (\[.*?\])",r"(\1,\2)",group,flags=DOTALL).replace("profile","")
            for last,A,cap,strips in data(group):
                B=last+1
                assert b<B<=1350 and (1<<A) <= ((1<<b)-d+1)**(8*lo)
                assert cap>=127 or factorial(cap+1)>1<<(B*d)
                bands+=1
                u=0
                for U,items in strips:
                    assert u<=U
                    v=0
                    nstrips+=1
                    for V,entries in items:
                        assert v<=V
                        M=prod(p**e for p,e,t,c in entries)
                        assert M>=1<<B
                        coeffs=[]
                        for p,e,t,c in entries:
                            assert IS_PRIME[p] and vp(d-1,p)<=t
                            assert ((p==2 and e+t<=u) or (p==3 and e+t<=v) or
                                    any(f==p and r*U+s*V+k*(e+t)<A+k for f,r,s,k in tables[cap]))
                            coeffs.append(c*(M//p**e))
                        assert sum(coeffs)%M==1
                        for offsets in product(range(d),repeat=len(coeffs)):
                            n=sum(t*c for t,c in zip(offsets,coeffs))%M
                            assert not 1<<b <= n < 1<<B
                            roots+=1
                        boxes+=1
                        v=V+1
                    assert v>=B+vp(d-1,3)
                    u=U+1
                assert u>=B+vp(d-1,2)
                b=B
        assert b==1350
        print(f"d={lo}..{d}: {bands} bands, {nstrips} strips, {boxes} boxes, {roots:,} residue tuples.")


if __name__=="__main__":
    exact_constants()
    first_cases()
    cutoff()
    small()
    large()

