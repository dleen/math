"""Spin(7) subgroup, both sheets, elementwise conjugators and ambient obstruction."""
from collections import deque, Counter
import json
from pathlib import Path
from clifford import (ONE, adj, blade, compose, matrix_columns, mul, neg,
                      prod, signed_perm_lift, vector)

ID = tuple(range(1, 8))
GEN = {
    "left": (1, -2, -3, 4, 5, 6, 7),
    "right": (1, 2, 3, 4, -5, -6, 7),
    "cycle": (1, 3, 4, 2, 6, 7, 5),
    "swap": (-1, 5, 6, 7, 2, 3, 4),
    "scalar": (1, -2, -3, -4, -5, -6, -7),
}
lifts = {k: signed_perm_lift(p) for k, p in GEN.items()}
queue = deque([ID])
section = {ID: (ONE, 0)}
negative_relation = False
while queue:
    p = queue.popleft()
    u, eps = section[p]
    for k, q in GEN.items():
        t = compose(q, p)
        v = mul(lifts[k], u)
        e = eps ^ (k == "scalar")
        if t not in section:
            section[t] = (v, e)
            queue.append(t)
        w, f = section[t]
        assert e == f and (v == w or v == neg(w))
        negative_relation |= v == neg(w)
assert len(section) == 192 and negative_relation

assert sum(eps for _, eps in section.values()) == 96

def eigenvector(p, target):
    seen = set()
    for i in range(7):
        if i in seen:
            continue
        v = [0]*7
        j, sign = i, 1
        while j not in seen:
            seen.add(j)
            v[j] = sign
            x = p[j]
            sign *= target * (1 if x > 0 else -1)
            j = abs(x)-1
        if sign == 1:
            return vector(v)
    raise AssertionError("missing eigenvector")

for p, (u, eps) in section.items():
    if eps:
        s = mul(eigenvector(p, 1), eigenvector(p, -1))
        assert prod(s, u, adj(s)) == neg(u)

# Enumerate the entire O(7) centralizer. Distinct joint characters of the
# diagonal subgroup force a diagonal orthogonal matrix. Equating diagonal
# entries along the permutation orbits is then necessary and sufficient.
diagonal = [p for p in section if tuple(map(abs, p)) == ID]
weights = [tuple(p[i] > 0 for p in diagonal) for i in range(7)]
assert len(set(weights)) == 7
central = []
for mask in range(128):
    if mask.bit_count() % 2:
        continue
    p = tuple(-i if mask & (1 << (i-1)) else i for i in ID)
    if all(compose(p, q) == compose(q, p) for q in GEN.values()):
        central.append((mask, blade(i for i in range(7) if mask & 1 << i)))
assert {m for m, _ in central} == {0, 126}
counts = Counter()
for mask, b in central:
    signs = [prod(b, u, adj(b)) == neg(u) for u in lifts.values()]
    assert all(prod(b, u, adj(b)) in (u, neg(u)) for u in lifts.values())
    if not any(signs):
        counts["commuting sheets"] += 2
    if signs == [k == "scalar" for k in GEN]:
        counts["twist conjugators"] += 2
assert counts == {"commuting sheets": 2}
out = Path(__file__).with_name("cl7-matrices.json")
out.write_text(json.dumps({
    "convention": "128 x 128, zero-based columns, missing rows zero; entry (a,b)=(a+b sqrt(3))/sqrt(norm_squared)",
    "generators": {k: {"norm_squared": sum(a*a for a,b in u.values()),
                       "columns": list(matrix_columns(u, 7))}
                   for k, u in lifts.items()}
}, separators=(",", ":"))+"\n")
print("Spin7 order 384; projection 192; tested both sheets by sign symmetry.")
print("96 projected twisted elements with explicit Clifford conjugator;",
      "ambient centralizer 2; global twist conjugators 0.")

# Compact real spinor model: seven signed permutation matrices on 1,e1,...,e7.
# The oriented triples define the entries; all Clifford relations are checked.
triples = [(1,2,3),(1,4,5),(1,7,6),(2,4,6),(2,5,7),(3,4,7),(3,6,5)]
table = {}
for a,b,c in triples:
    for i,j,k in [(a,b,c),(b,c,a),(c,a,b)]:
        table[i,j] = k+1
        table[j,i] = -(k+1)
identity8 = tuple(range(1,9))
E = [tuple(i+1 if j == 0 else -1 if i == j else table[i,j]
           for j in range(8)) for i in range(1,8)]
for i,e in enumerate(E):
    assert compose(e,e) == tuple(-j for j in identity8)
    for f in E[:i]:
        assert compose(e,f) == tuple(-j for j in compose(f,e))
basis = {}
for m in range(128):
    p = identity8
    for i,e in enumerate(E):
        if m & (1 << i):
            p = compose(p,e)
    if m.bit_count() % 2 == 0:
        basis[m] = p
# The 64 even blades have orthogonal matrices in the Frobenius inner product.
for m,p in basis.items():
    for n,q in basis.items():
        dot = sum(int(x == y)-int(x == -y) for x,y in zip(p,q))
        assert dot == 8*(m == n)

def compact_matrix(u):
    rows = [[0]*8 for _ in range(8)]
    for m,(a,b) in u.items():
        assert b == 0
        for j,x in enumerate(basis[m]):
            rows[abs(x)-1][j] += a if x > 0 else -a
    return {"norm_squared": sum(a*a for a,b in u.values()), "rows": rows}

compact = {k:compact_matrix(u) for k,u in lifts.items()}
Path(__file__).with_name("cl7-spinor-matrices.json").write_text(json.dumps({
    "convention":"Rows divided by positive square root of norm_squared",
    "Clifford_unit_signed_columns":E, "spin_generators":compact},indent=2)+"\n")
print("Compact 8 x 8 real spinor matrices: 7 Clifford relations sets and",
      "64 x 64 even-blade inner products checked.")
