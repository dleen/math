#!/usr/bin/env python3
"""Exact small-group controls for the exterior-cube test. Python 3.12, no dependencies."""
from collections import Counter, defaultdict
from dataclasses import dataclass
from functools import reduce
from itertools import combinations, permutations, product
from math import isqrt
from operator import xor

# Reduction of cyclotomic integers into F_p, with p prime to every group order.
# Each recovered inner product lies in [0,64], strictly below p.
P = 2521
assert all(P % n for n in range(2, isqrt(P) + 1))
GEN = next(x for x in range(2, P) if all(pow(x, (P-1)//q, P) != 1 for q in (2,3,5,7)))


def root(n, j):
    assert (P - 1) % n == 0
    return pow(GEN, ((P - 1)//n * j) % (P - 1), P)


@dataclass
class Model:
    name: str
    elements: list  # identity first
    mul: object
    chars: dict     # ordinary complex characters, reduced in the chosen field


def compose(a, b):
    return tuple(a[i] for i in b)


def sign(a):
    return (-1)**sum(x > y for x, y in combinations(a, 2))


def fixed(a):
    return sum(x == i for i, x in enumerate(a))


def group(n, alternating=False):
    el = [g for g in permutations(range(n)) if not alternating or sign(g) == 1]
    ch = {'1': lambda g: 1, 'std': lambda g: fixed(g)-1}
    if not alternating:
        ch['sgn'] = sign
    if n == 4 and not alternating:
        ch['rot'] = lambda g: sign(g)*(fixed(g)-1)
        # Permutation action on three unordered splittings 2+2, minus constants.
        ch['plane'] = lambda g: sum({g[0],g[i]} in ({0,i}, set(range(4))-{0,i})
                                    for i in (1,2,3))-1
    if n == 5:
        cycle = (1,2,3,4,0)
        # Even conjugacies distinguish the two 5-cycle classes.
        cls = {tuple(h[cycle[h.index(i)]] for i in range(5)) for h in el}
        for j in (1,2):
            def rotation(g, j=j):
                f = fixed(g)
                if f:
                    return {5:3, 1:-1, 2:0}[f]
                k = j if g in cls else 3-j
                return 1 + root(5,k) + root(5,-k)
            ch['rot'+str(j)] = rotation
        # Traceless Sym^2 of the rotations: the binary icosahedral Sym^4 model.
        rot = ch['rot1']
        ch['five'] = lambda g: ((rot(g)**2+rot(compose(g,g)))*pow(2,-1,P)-1) % P
    return Model(('A' if alternating else 'S')+str(n), el, compose, ch)


def elementary(rank):
    return Model('C2^'+str(rank), list(range(2**rank)), xor,
                 {str(x): (lambda g, x=x: (-1)**((x & g).bit_count()))
                  for x in range(2**rank)})


def dihedral(n):
    el = list(product(range(n),range(2)))
    def mul(g,h):
        a,s = g
        b,t = h
        return ((a+(-1)**s*b)%n,s^t)
    ch = {f'line{j}{k}': (lambda g,j=j,k=k: (-1)**(j*g[0]+k*g[1]))
          for j in range(1+(n%2==0)) for k in (0,1)}
    for j in range(1,(n+1)//2):
        ch['plane'+str(j)] = lambda g,j=j: 0 if g[1] else root(n,j*g[0])+root(n,-j*g[0])
    return Model(f'D({n})',el,mul,ch)


def direct(a,b):
    return Model(a.name+' x '+b.name, list(product(a.elements,b.elements)),
                 lambda g,h:(a.mul(g[0],h[0]),b.mul(g[1],h[1])),
                 {u+'*'+v:(lambda g,f=f,k=k:f(g[0])*k(g[1])%P)
                  for u,f in a.chars.items() for v,k in b.chars.items()
                  if f(a.elements[0])*k(b.elements[0]) <= 8})


def affine(p,rank,gens,name):
    """Characters from orbits of the dual abelian group, with trivial inertia twist."""
    vec = list(product(range(p),repeat=rank))
    def apply(a,v):
        return tuple(sum(x*y for x,y in zip(row,v))%p for row in a)
    def mm(a,b):
        return tuple(apply(tuple(zip(*b)), row) for row in a)
    one = tuple(tuple(int(i==j) for i in range(rank)) for j in range(rank))
    matrices = [one]
    for m in matrices:
        for s in gens:
            t = mm(m,s)
            if t not in matrices:
                matrices.append(t)
    def mul(g,h):
        v,m = g
        w,n = h
        return tuple((x+y)%p for x,y in zip(v,apply(m,w))),mm(m,n)
    def dual(m,u):   # right action, stabilizers and orbits as required
        return apply(tuple(zip(*m)),u)
    ch = {}
    for u in vec:
        orbit = sorted({dual(m,u) for m in matrices})
        if u != orbit[0] or len(orbit)>8:
            continue
        ch[str(u)] = lambda g,o=orbit: sum(root(p,sum(x*y for x,y in zip(t,g[0])))
                                             for t in o if dual(g[1],t)==t)%P
    return Model(name,list(product(vec,matrices)),mul,ch)


def monomial3():
    # Diagonal determinant-one fifth roots and all three coordinate permutations.
    v = [(a,b,(-a-b)%5) for a,b in product(range(5), repeat=2)]
    s3 = group(3)
    def mul(g,h):
        x,p = g
        y,q = h
        return tuple((x[i]+y[p.index(i)])%5 for i in range(3)),compose(p,q)
    def roots(g):
        x,p = g
        return sum(root(5,x[i]-x[j]) for i,j in permutations(range(3),2)
                   if p[i]==i and p[j]==j)%P
    return Model('C5^2:S3',list(product(v,s3.elements)),mul,
                 {'1':lambda g:1,'sign':lambda g:sign(g[1]),
                  'Cartan':lambda g:fixed(g[1])-1,'root spaces':roots})



def binary_tetrahedral():
    # Unit Hurwitz quaternions, stored as doubled integral coordinates.
    el = [(2,0,0,0)]
    for i in range(4):
        for t in (-2,2):
            g = tuple(t if j==i else 0 for j in range(4))
            if g not in el:
                el.append(g)
    el.extend(product((-1,1),repeat=4))
    def mul(g,h):
        a,b,c,d = g
        e,f,k,l = h
        nums = (a*e-b*f-c*k-d*l, a*f+b*e+c*l-d*k,
                a*k-b*l+c*e+d*f, a*l+b*k-c*f+d*e)
        assert all(n%2==0 for n in nums)
        return tuple(n//2 for n in nums)
    # The defining SU(2) character is twice the real part. Its square
    # here means the symmetric power of the representation, of degree 3.
    assert sum(mul(g,g)[0] for g in el)==-len(el)
    return Model('binary A4',el,mul,{'1':lambda g:1,'Sym2':lambda g:g[0]**2-1})


def asai():
    s = group(3)
    f = s.chars['std']
    def mul(g,h):
        a,b,t = g
        c,d,u = h
        if t:
            c,d = d,c
        return compose(a,c),compose(b,d),t^u
    def tensor(g):
        a,b,t = g
        return f(compose(a,b)) if t else f(a)*f(b)
    def induced(g):
        a,b,t = g
        return 0 if t else f(a)+f(b)
    return Model('S3 wr C2',list(product(s.elements,s.elements,range(2))),mul,
                 {'As+':tensor,'As-':lambda g:(-1)**g[2]*tensor(g),
                  'ind':induced,'sign':lambda g:(-1)**g[2],'1':lambda g:1})


def parts(n, least=1):
    if n==0:
        yield ()
    for d in range(least,n+1):
        for rest in parts(n-d,d):
            yield (d,)+rest


def top_wedge(traces):
    coefficients = [1]
    for d in range(1,len(traces)+1):
        total = sum((-1)**(j-1)*coefficients[d-j]*traces[j-1] for j in range(1,d+1))
        coefficients.append(total*pow(d,-1,P)%P)
    return coefficients[-1]


def scan(model, totals, witnesses):
    el, identity = model.elements, model.elements[0]
    size = len(el)
    weights = pow(size,-1,P)
    powers = []
    for g in el:
        seq = [g]
        while len(seq)<8:
            seq.append(model.mul(seq[-1],g))
        powers.append(seq)
    rows, labels, degrees, masks = [],[],[],[]
    for name,f in model.chars.items():
        d = f(identity)%P
        traces = [tuple(f(t)%P for t in seq) for seq in powers]
        if sum(z[1] for z in traces)*weights%P != 1:  # Frobenius-Schur
            continue
        row = tuple(z[0] for z in traces)
        assert sum(t*t for t in row)*weights%P==1, (model.name,name)
        assert all(sum(a*b for a,b in zip(row,other))*weights%P==0 for other in rows)
        det = [top_wedge(z[:d]) for z in traces]
        assert set(det)<={1,P-1}
        masks.append(sum(1<<i for i,t in enumerate(det) if t==P-1))
        rows.append(row)
        labels.append(name)
        degrees.append(d)
    lookup = {g:i for i,g in enumerate(el)}
    powers23 = [(lookup[t[1]],lookup[t[2]]) for t in powers]
    # Compress equal power-character signatures only; class sizes are retained.
    signatures = Counter(tuple((r[i],r[j],r[k]) for r in rows)
                         for i,(j,k) in enumerate(powers23))
    count = 0
    for shape in parts(8):
        choices = [combinations([i for i,d in enumerate(degrees) if d==dim],m)
                   for dim,m in Counter(shape).items()]
        for blocks in product(*choices):
            ids = sum(blocks,())
            if reduce(xor,(masks[i] for i in ids),0):
                continue
            sym, alt = 0,0
            for signature,n in signatures.items():
                a,b,c = map(sum,zip(*(signature[i] for i in ids)))
                sym += n*(a*a+b)
                alt += n*(a**3-3*a*b+2*c)
            sym = sym*pow(2*size,-1,P)%P
            alt = alt*pow(6*size,-1,P)%P
            assert sym==len(ids) and alt<=56
            if alt==len(ids) and shape in ((3,5),(2,3,3)):
                # For an oriented real triple B its adjoint has character B^2-1.
                oriented = [i for i in ids if degrees[i]==3 and masks[i]==0]
                assert len(oriented)==1
                source = rows[oriented[0]]
                assert all((t*t-1-sum(rows[i][v] for i in ids))%P==0
                           for v,t in enumerate(source))
            totals[shape][alt]+=1
            witnesses.setdefault((shape,alt),(model.name,tuple(labels[i] for i in ids)))
            count+=1
    print(f'{model.name:18s} order {size:3d}   admissible sums {count}')


def main():
    a4,a5,s3,s4 = group(4,True),group(5,True),group(3),group(4)
    v4 = elementary(2)
    models = [direct(g,v4) for g in (dihedral(4),dihedral(6),a4,s4,a5)]
    models += [direct(binary_tetrahedral(),v4),direct(s3,s3),direct(s3,s4),direct(s3,a5),asai(),monomial3()]
    j = ((0,1),(2,0))
    k = ((1,1),(1,2))
    for tag,gens in [('C2',[((2,0),(0,2))]),('C4',[j]),('Q8',[j,k])]:
        models.append(affine(3,2,gens,'C3^2:'+tag))
    # Fano-plane multiplication table e_i e_{i+1}=e_{i+3} cyclically.
    # Singer cycle permutes its oriented lines, dual translations change signs.
    models.append(affine(2,3,[((0,0,1),(1,0,1),(0,1,0))],'C2^3:C7 in G2'))
    totals,witnesses = defaultdict(Counter),{}
    for g in models:
        scan(g,totals,witnesses)
    shapes = sorted(parts(8), key=lambda s:(len(s),s))
    assert len(shapes)==22 and all(totals[s] for s in shapes)
    print('shape | counts by exterior-cube multiplicity | example attaining maximum')
    for s in shapes:
        n = max(totals[s])
        print('+'.join(map(str,s)),dict(sorted(totals[s].items())),witnesses[s,n],sep=' | ')
    eligible = {(8,),(4,4),(3,5),(2,6),(2,3,3),(2,2,2,2)}
    assert {s for s in shapes if len(s) in totals[s]} == eligible
    bounds = [1,1,2,2,2, 2,1,2,2,3, 1,3,3,2,4, 4,3,4, 3,5, 5,7]
    assert len(bounds)==len(shapes)
    assert all(max(totals[s])<=bound<=len(s) for s,bound in zip(shapes,bounds))
    print('Total admissible labelled sums:',sum(sum(hist.values()) for hist in totals.values()))


if __name__=='__main__':
    main()
