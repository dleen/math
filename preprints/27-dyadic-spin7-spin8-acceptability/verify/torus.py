"""Exact Weyl transporter sweep on the even-denominator D4 tori."""
from collections import Counter
from functools import cache
from itertools import permutations, product
import sys

N = int(sys.argv[1]) if len(sys.argv) == 2 else 4
assert N in (4,6,8)
# The Spin torus is R^4 / D4. Coordinates here are in units of 1/N turns.
# Central shifts are 0, a full turn, four half-turns, and their sum.
# Weyl transformations are permutations and an even number of sign changes.
WEYL = [(p, s) for p in permutations(range(4))
        for s in product([1,-1],repeat=4) if s.count(-1) % 2 == 0]
def central_class(v):
    if all(a % N == 0 for a in v):
        return sum(a//N for a in v)%2
    if all(a % N == N//2 for a in v):
        return 2 + sum((a-N//2)//N for a in v)%2
    return None

@cache
def transport(v):
    masks = [0]*4
    for i,(p,s) in enumerate(WEYL):
        diff = [s[j]*v[p[j]]-v[j] for j in range(4)]
        z = central_class(diff)
        if z is not None:
            masks[z] |= 1 << i
    return masks

# Independent changes of the lifts of the two generators do not affect any
# transporter (the Weyl group fixes the center).
grid = [v for v in product(range(N),repeat=4) if sum(v)%2==0]
def mixed(v,w,i,j):
    return tuple((i*a+j*b)%N for a,b in zip(v,w))
stats = Counter()
first = {}
seen = set()
for x in grid:
    if x in seen:
        continue
    orbit = {tuple(s[j]*x[p[j]] % N for j in range(4)) for p,s in WEYL}
    seen.update(orbit)
    tx = transport(x)
    if not tx[1]:
        continue
    for y in grid:
        ty = transport(y)
        if not ty[2]:
            continue
        if not all(transport(mixed(x,y,i,j))[(i%2)+2*(j%2)]
                   for i,j in product(range(N),repeat=2)):
            continue
        # The central twist sends the two generators to -1 and omega.
        # Can a single Weyl element realize it modulo one central direction?
        dirs = tuple(z for z in [1,2,3]
                     if (tx[1]|tx[1^z]) & (ty[2]|ty[2^z]))
        key = (bool(tx[1]&ty[2]),len(dirs))
        stats[key] += len(orbit)
        first.setdefault(key,(x,y,dirs))
print(f"D4 denominator {N}: number of ordered projected generator pairs for each")
print("(globally conjugate, number of rank-one directions allowing a reduction)")
for key in sorted(stats):
    print(key,stats[key],"example",first[key])
