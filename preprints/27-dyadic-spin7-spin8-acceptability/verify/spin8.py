"""Exhaust the 72 projected elements and 16 central twists of the Spin8 witness."""
from itertools import product
from fractions import Fraction
from clifford import ONE, adj, blade, mul, neg, prod, signed_perm_lift, unit_axis

def mat(a, b):
    return tuple(tuple(sum(a[i][k]*b[k][j] for k in range(2)) % 3
                       for j in range(2)) for i in range(2))

def act(q, v):
    return tuple(sum(row[j]*v[j] for j in range(2)) % 3 for row in q)

def minus(v):
    return tuple(-x % 3 for x in v)

I = ((1, 0), (0, 1))
A = ((0, 1), (2, 0))
B = ((1, 1), (1, 2))
Q = {I: (0, 0)}
pending = [I]
while pending:
    q = pending.pop()
    for j, gen in enumerate([A, B]):
        r = mat(gen, q)
        parity = tuple(b ^ (i == j) for i, b in enumerate(Q[q]))
        if r not in Q:
            Q[r] = parity
            pending.append(r)
        assert Q[r] == parity
assert len(Q) == 8
planes = ((1, 0), (0, 1), (1, 1), (1, 2))
units = [blade((2*j, 2*j+1)) for j in range(4)]
omega = blade(range(8))
assert mul(omega, omega) == ONE
chars = list(product(range(2), repeat=2))

def dot(u, v):
    return sum(a*b for a, b in zip(u, v))

def perm(q):
    p = []
    for v in planes:
        w = act(q, v)
        j = planes.index(w if w in planes else minus(w))
        p.extend([2*j+1, (2*j+2) * (1 if w in planes else -1)])
    return tuple(p)

Qspin = {q: signed_perm_lift(perm(q)) for q in Q}
assert all(all(m.bit_count() % 2 == 0 for m in u) for u in Qspin.values())

def rot(a):
    factors = []
    for j, v in enumerate(planes):
        phase = dot(a, v) % 3
        if phase:
            biv = next(iter(units[j]))
            factors.append({0: (1, 0), biv: (0, 1 if phase == 1 else -1)})
    return prod(*factors)

def vector_trace(a, q):
    return sum((2 if dot(a, v) % 3 == 0 else -1)
               for v in planes if act(q, v) == v)

def squares(u):
    a, b = u.get(0, (0, 0))
    c, d = u.get(255, (0, 0))
    norm = sum(x*x + 3*y*y for x,y in u.values())
    assert sum(x*y for x,y in u.values()) == 0
    out = []
    for s in [1,-1]:
        x, y = a+s*c, b+s*d
        assert x*y == 0
        out.append(Fraction(64*(x*x+3*y*y), norm))
    return out

translations = list(product(range(3), repeat=2))
section = {(a,q): mul(rot(a), Qspin[q]) for a in translations for q in Q}
sheets = {tuple(sorted(w.items())) for u in section.values() for w in (u,neg(u))}
assert len(sheets) == 144
# Every lifted generator acts on the expected group law up to the spin sheet.
def dual_act(q, a):
    invt = ((q[1][1], -q[1][0]), (-q[0][1], q[0][0]))
    return act(invt, a)

for b, r in [((1,0),I), ((0,1),I), ((0,0),A), ((0,0),B)]:
    h = section[b,r]
    for (a,q), u in section.items():
        c = tuple((x+y) % 3 for x,y in zip(b, dual_act(r,a)))
        expected = section[c,mat(r,q)]
        assert mul(h,u) in (expected, neg(expected))

# Split the spin cover explicitly. Odd-order lifts of translations are
# unique, and the two quaternion lifts have matching central squares.
u, v = Qspin[A], Qspin[B]
common = blade((1,3,5,7))
assert all(mul(w,w) == common for w in (u,v,mul(u,v)))
assert mul(common,common) == ONE
gens = [neg(rot((1,0))), neg(rot((0,1))), u, v]
assert all(prod(w,w,w) == ONE for w in gens[:2])
found = {tuple(ONE.items())}
todo = [ONE]
while todo:
    w = todo.pop()
    for g in gens:
        new = mul(g,w)
        key = tuple(sorted(new.items()))
        if key not in found:
            assert key in sheets
            found.add(key)
            todo.append(new)
assert len(found) == 72 and tuple(neg(ONE).items()) not in found
print("Explicit 72-element complement generated; negative spin scalar absent.")

# Matrix character inner products. The signed permutation of nonzero dual
# vectors has no fixed labels for q != 1, including q=-1.
inner = [0, 0, 0]
for (a,q), u in section.items():
    v = vector_trace(a,q)
    plus, minus_sq = squares(u)
    assert u.get(255, (0, 0)) == (0, 0)  # equality of both signed half traces
    reflection = unit_axis(0)
    exterior = prod(reflection, u, adj(reflection))
    assert exterior.get(0, (0,0)) == u.get(0, (0,0))
    assert exterior.get(255, (0,0)) == u.get(255, (0,0))
    if q != I:
        assert v == plus == minus_sq == 0
    for i, value in enumerate((v*v, plus, minus_sq)):
        inner[i] += value
assert inner == [72]*3

# Intertwiners V -> chi V: one normalized diagonal sign per real weight plane.
# All other orthogonal intertwiners differ by a global scalar.
weight_q = {act(q,planes[0]): bits for q,bits in Q.items()}
def implementer(chi):
    indices = [i for j,v in enumerate(planes) if dot(chi,weight_q[v]) % 2
               for i in (2*j,2*j+1)]
    return blade(indices)

def twisted(u, q, chi, lam):
    v = mul(omega,u) if dot(chi,Q[q]) % 2 else u
    return neg(v) if dot(lam,Q[q]) % 2 else v

table = []
for chi, lam in product(chars, repeat=2):
    s = implementer(chi)
    global_ok = True
    for (a,q), u in section.items():
        t = twisted(u,q,chi,lam)
        # Complete class comparison here: adjoint trace unchanged by a central
        # twist, hence compare vector and two signed half-spin characters.
        if dot(chi,Q[q]) % 2:
            assert vector_trace(a,q) == 0
        assert all(t.get(m,(0,0)) == u.get(m,(0,0)) for m in (0,255))
        global_ok &= prod(s,u,adj(s)) == t
    rank = len({(dot(chi,b)%2, dot(lam,b)%2) for b in chars})
    table.append((chi,lam,rank,global_ok))
    print("chi", chi, "lambda", lam, "image", rank, "global", global_ok)
assert sum(r == 4 and not ok for _,_,r,ok in table) == 3
assert sum(r == 2 and not ok for _,_,r,ok in table) == 9
assert ((1,0),(0,1),4,False) in table and ((1,0),(1,1),4,True) in table
assert sum(ok for *_,ok in table) == 4
print("Spin8 source order 144; character norms V, S+, S- =", [x//72 for x in inner])
print("16/16 twists locally conjugate;", sum(not ok for *_,ok in table),
      "globally inequivalent to inclusion.")
print("Pure Pin reflection locally conjugate (volume coefficient zero on 72/72);")
print("every quadratic vector intertwiner has determinant +1.")

# Explicit three-trace collision: angles (0,pi,0,pi) and (0,pi,pi/2,pi/2).
g = prod(units[1],units[3])
def quarter(j):
    return ONE | units[j]
h = prod(units[1],quarter(2),quarter(3))
assert squares(g) == squares(h) == [0,0]
def trace_by_conjugation(u):
    tr = 0
    for j in range(8):
        e = blade([j])
        v = prod(u,e,adj(u))
        # Used only for these signed-permutation rotors.
        assert len(v) == 1 and list(v.values())[0] in ((1,0),(-1,0))
        tr += v.get(1 << j,(0,0))[0]
    return tr
assert trace_by_conjugation(g) == trace_by_conjugation(h) == 0
tr2 = [trace_by_conjugation(mul(u,u)) for u in (g,h)]
assert tr2 == [8,0]
print("Collision: both triples (0,0,0); adjoint traces", [-t//2 for t in tr2])
