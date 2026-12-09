from itertools import combinations, product
from collections import Counter

def census(n, dimension):
    zero = (0,)*dimension
    def neg(x):
        return tuple(-t % n for t in x)
    def canonical(x):
        return min(x, neg(x))
    points = sorted(x for x in product(range(n), repeat=dimension) if x < neg(x))
    triples = set()
    for a,b in combinations(points, 2):
        for sign in (-1, 1):
            c=canonical(tuple((x+sign*y)%n for x,y in zip(a,b)))
            if c!=neg(c) and c not in (a,b):
                triples.add(tuple(sorted((a,b,c))))
    counts = Counter()
    for q in combinations(points, 4):
        counts[sum(t in triples for t in combinations(q,3))]+=1
    print(n,dimension,dict(sorted(counts.items())))
    if dimension==2:
        q=sorted(canonical(x) for x in [(1,0),(0,1),(1,1),(1,n-1)])
        print('distinguished quadruple:',q,'pole order:',sum(t in triples for t in combinations(q,3)))
    return counts
assert census(3,2)[4]==1
assert census(5,2)[4]==0
assert census(3,3)[4]==13
assert census(9,2)[4]==1

# Independent Newton-character computation for V on (F_3)^2 semidirect {+1,-1}.
def mul(g,h):
    x,y,e=g
    u,v,f=h
    return ((x+e*u)%3,(y+e*v)%3,e*f)
def trace(g):
    x,y,e=g
    return 0 if e==-1 else (8 if (x,y)==(0,0) else -1)
total_ext=total_sym=0
classes=Counter()
for g in product(range(3),range(3),(1,-1)):
    square=mul(g,g)
    a,b,c=trace(g),trace(square),trace(mul(g,square))
    ext=(a**3-3*a*b+2*c)//6
    sym=(a*a+b)//2
    total_ext+=ext
    total_sym+=sym
    classes[(a,ext,sym)]+=1
print('class sizes grouped by (V, wedge3, sym2):',classes)
assert total_ext==total_sym==4*18

# For a good prime p, roots fixed by Frobenius in each cubic permutation
# action give trace = number of roots - 1 on its two-dimensional constituent.
radicands=(2,5,10,50)
def root_counts(p):
    hist=Counter(pow(x,3,p) for x in range(p))
    return tuple(hist[n%p] for n in radicands)
first={}
for p in range(7,400):
    if any(p%d==0 for d in range(2,int(p**0.5)+1)):
        continue
    counts=root_counts(p)
    t=sum(counts)-4
    assert t in (-1,0,8)
    first.setdefault(t,(p,counts))
print('first good primes >=7 grouped by adjoint trace:',first)
assert len(first)==3

# Mixed quadratic fields: U x 1, U x sign, 1 x U, sign x U for S3 x S3.
# Class indices 0,1,2 denote identity, transposition, three-cycle.
sizes=[1,3,2]
signs=[1,-1,1]
U=[2,0,-1]
squares=[0,0,2]
cubes=[0,1,0]
def mixed_trace(i,j):
    return U[i]*(1+signs[j])+U[j]*(1+signs[i])
sym_sum=cube_sum=0
for i,j in product(range(3),repeat=2):
    a=mixed_trace(i,j)
    b=mixed_trace(squares[i],squares[j])
    c=mixed_trace(cubes[i],cubes[j])
    cube_sum+=sizes[i]*sizes[j]*(a**3-3*a*b+2*c)//6
    sym_sum+=sizes[i]*sizes[j]*(a*a+b)//2
assert (cube_sum,sym_sum)==(0,4*36)
print('S3 x S3 mixed determinant control: wedge3 0, sym2 4')

patterns = [m for m in product(range(3),repeat=4)
            if sum(m)==4 and all(m[i]+m[j]<=2 for i,j in combinations(range(4),2))]
assert patterns==[(1,1,1,1)]
# Algebraic negative control before finite-order reduction: the same layout in Z².
z_weights=[(1,0),(0,1),(1,1),(1,-1)]
def zero_sum(weights, signs):
    return all(sum(s*w[i] for w,s in zip(weights,signs))==0 for i in (0,1))
integer_cube_order=sum(any(zero_sum(t, (1,s,u)) for s,u in product((-1,1),repeat=2))
                       for t in combinations(z_weights,3))
assert integer_cube_order==2
print('fourfold saturation patterns:',patterns,'free rank-two control:',integer_cube_order)
