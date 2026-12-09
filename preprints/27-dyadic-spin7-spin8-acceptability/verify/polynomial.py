"""Compute defining polynomials over Q(zeta_9) and verify the residue certificate."""
from fractions import Fraction
from functools import reduce
from math import gcd, lcm
from pathlib import Path
import json

class C(tuple):
    """Coefficients in power basis 1,t,...,t^5, t^6 = -t^3-1."""
    def __new__(cls, a=0):
        if isinstance(a,(int,Fraction)):
            a = [a]
        p = list(map(Fraction,a)) + [0]*6
        for i in range(len(p)-1,5,-1):
            p[i-6] -= p[i]
            p[i-3] -= p[i]
        return super().__new__(cls,p[:6])
    def __add__(self,other):
        return C(a+b for a,b in zip(self,C(other)))
    __radd__ = __add__
    def __neg__(self):
        return C(-a for a in self)
    def __sub__(self,other):
        return self + -C(other)
    def __rsub__(self,other):
        return C(other) + -self
    def __mul__(self,other):
        p = [0]*11
        for i,a in enumerate(self):
            for j,b in enumerate(C(other)):
                p[i+j] += a*b
        return C(p)
    __rmul__ = __mul__
    def __pow__(self,n):
        result = C(1)
        for _ in range(n):
            result *= self
        return result

t = C([0,1])
z = t**3
assert t**9 == C(1) and z*z+z+1 == C(0)
ts = [t,t**4,t**7]
us = [1+2*s for s in ts]
def inv_u(s):
    return ((1-2*s+4*s*s)*(1+8*z*z))*Fraction(1,57)
bs = [us[i]*inv_u(ts[(i+1)%3]) for i in range(3)]
assert all(b*us[(i+1)%3] == us[i] for i,b in enumerate(bs))
assert reduce(lambda x,y:x*y,bs) == C(1)
def gal(x,k):
    return sum((c*t**(j*k % 9) for j,c in enumerate(x)),C())
assert all(gal(b,4) == bs[(i+1)%3] for i,b in enumerate(bs))
B = sum(bs,C())
D = sum((bs[i]*bs[(i+1)%3] for i in range(3)),C())
quartic = [B*B-4*D,C(-8),-2*B,C(),C(1)]
assert all(gal(x,4)==x for x in quartic)

def pmul(p,q):
    r = [C()]*(len(p)+len(q)-1)
    for i,a in enumerate(p):
        for j,b in enumerate(q):
            r[i+j] += a*b
    return r

shift2 = [t*t,-2*t,C(1)]
f = pmul(shift2,shift2)
for i,v in enumerate(shift2):
    f[i] -= 2*(bs[0]+bs[1])*v
f[0] += (bs[0]-bs[1])**2
norm = reduce(pmul, [[gal(x,k) for x in f] for k in (1,2,4,5,7,8)])
assert len(norm)==25 and all(all(c==0 for c in x[1:]) for x in norm)
den = lcm(*(x[0].denominator for x in norm))
poly = [int(x[0]*den) for x in norm]
assert reduce(gcd,poly)==1

def residue(x):
    assert all(c.denominator % 2 for c in x)
    return sum((int(c.numerator)%2)<<i for i,c in enumerate(x))

def line(i):
    return {residue((gal(b,i)-1)*Fraction(1,2)) for b in bs} | {0}
assert len(line(1)) == len(line(8)) == 4 and line(1) & line(8) == {0}
def abs_trace_residue(x):
    return residue(sum((gal(x,k) for k in (1,2,4,8,7,5)),C()))
xs = [(b-1)*Fraction(1,2) for b in bs]
assert all(abs_trace_residue(x*y)==0 for x in xs for y in xs)
print("quartic coefficients (ascending; basis 1,zeta_3):")
for x in quartic:
    assert all(x[j]==0 for j in (1,2,4,5))
    print(str(x[0]), str(x[3]))
print("nonzero leading residues in t-power-basis bit encoding:", sorted(line(1)-{0}), sorted(line(8)-{0}))
print("9/9 Hilbert residue traces vanish; degree-24 primitive polynomial in polynomials.json.")
Path(__file__).with_name("polynomials.json").write_text(json.dumps({
    "order":"ascending powers",
    "quartic_basis":"1, zeta_3",
    "quartic":[[str(x[0]),str(x[3])] for x in quartic],
    "primitive_Q2":poly},indent=2)+"\n")
