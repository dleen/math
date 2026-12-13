"""Exact finite checks for many-secants.md, independent of the asymptotic inputs."""

from fractions import Fraction as Q
from itertools import combinations, product
from random import Random


def edges(copies):
    return [(i+t, j+t) for i, j, m in copies for t in range(m)]


def graph(H, copies):
    adj = [set() for _ in range(H)]
    for i, j in edges(copies):
        adj[i].add(j)
        adj[j].add(i)
    return adj


def ranks(H, copies):
    # Components via undirected connectivity. The prefix rank counts vertices
    # having a smaller representative even if the path leaves the prefix.
    adj = graph(H, copies)
    minima = set()
    reached = set()
    for i in range(H):
        if i in reached:
            continue
        minima.add(i)
        todo = [i]
        while todo:
            v = todo.pop()
            if v not in reached:
                reached.add(v)
                todo.extend(adj[v] - reached)
    R = [0]
    for j in range(H):
        R.append(R[-1]+(j not in minima))
    return R


def exact_matches(word):
    for j in range(1, len(word)):
        for i in range(j):
            m = 0
            while j+m < len(word) and word[i+m] == word[j+m]:
                m += 1
            if m and j+m < len(word):
                yield i, j, m


def compression(H, copies, depth):
    # (a,b,l) maps [a,b) into the positions shifted by l.
    maps = [(i, i+m, j-i) for i, j, m in copies] + [(j, j+m, i-j) for i, j, m in copies]
    paths = {(0, H, 0)}
    shifts = [0]*H
    for _ in range(depth):
        new = set()
        for a, b, l in paths:
            for c, d, k in maps:
                u, v = max(a, c-l), min(b, d-l)
                if u < v:
                    new.add((u, v, l+k))
        paths = new
        for a, b, l in sorted(paths):
            if l < 0:
                for i in range(a, b):
                    shifts[i] = l
    # Compare to a separate graph search.
    adj = graph(H, copies)
    for i in range(H):
        ball = {i}
        for _ in range(depth):
            ball |= set().union(*(adj[v] for v in ball))
        assert (min(ball) < i) == bool(shifts[i])
    return shifts


def carry_expansion(bits, shifts, h):
    # Test backward substitution, without using any copied bits to build the
    # answer except through their multipliers and the earlier root/partial root.
    A, z = [Q(1)], [Q(0)]
    for b in bits[:h]:
        z.append(z[-1]+A[-1]*b/3)
        A.append(A[-1]*Q(2, 3**b))
    end_of_run = [h]*h
    for i in range(h-2, -1, -1):
        end_of_run[i] = end_of_run[i+1] if shifts[i] == shifts[i+1] else i+1
    requests = set()

    def expand(lo, hi):
        total = Q(0)
        i = lo
        while i < hi:
            j = min(hi, end_of_run[i])
            lag = -shifts[i]
            if not lag:
                requests.add((i, j))
                total += z[j]-z[i]
            else:
                assert i >= lag and bits[i:j] == bits[i-lag:j-lag]
                u, v = divmod(j-i, lag)
                B = A[i]/A[i-lag]
                assert B != 1 and B**u == A[i+lag*u]/A[i]
                root = expand(i-lag, i) if u else 0
                prefix = expand(i-lag, i-lag+v)
                total += A[i]*((1-B**u)/(1-B)*root+B**u*prefix)
            i = j
        return total/A[lo]

    assert expand(0, h) == z[h]
    charged = {u for i, j in requests for u in range(i, j)}
    assert charged == {u for u in range(h) if not shifts[u]}


def retain(H, copies, width, K):
    selected = set()
    for a in range(0, H, width):
        b = min(a+width, H)
        buckets = [{}, {}]
        for idx, (i, j, m) in enumerate(copies):
            assert m >= width
            for start, lag in ((i, j-i), (j, i-j)):
                l, r = max(start, a), min(start+m, b)
                if r <= l:
                    continue
                assert l == a or r == b
                group = buckets[int(l != a)]
                group[lag] = max(group.get(lag, (0, 0)), (r-l, idx))
        for group in buckets:
            selected.update(idx for _, idx in sorted(group.values(), reverse=True)[:K])
    short = [copies[i] for i in selected]
    A, B = graph(H, copies), graph(H, short)
    assert all(len(B[i]) >= K for i in range(H) if A[i]-B[i])
    R, R0 = ranks(H, copies), ranks(H, short)
    assert all(0 <= K*(x-y) <= R0[-1] for x, y in zip(R, R0))
    assert len(short) <= 2*K*((H+width-1)//width)


def seed(bits):
    x, mod = 0, 1
    for b in reversed(bits):
        mod *= 2
        x = (2*x-b)*pow(3**b, -1, mod) % mod
    x = x or mod
    y = x
    for b in bits:
        assert y % 2 == b
        y = (3**b*y+b)//2
    return x


def counterexamples():
    for P in (1, 2, 3, 5, 8, 16, 31, 64, 127):
        H = 8*P
        w = (1,)*(4*P)+(0,)+(1,)*(4*P)
        x = seed(w)
        cs = [(4*P+1-t*P, 4*P+1, t*P-1) for t in (2, 3, 4)]
        for i, j, m in cs:
            assert w[i:i+m] == w[j:j+m] and w[i+m] != w[j+m]
        assert len(edges(cs)) == 9*P-3
        assert ranks(H, cs)[-1] == 7*P-2
        assert ranks(H, cs[1:]) == ranks(H, cs)
        if P >= 5:
            # At mu=log2(3/2), compare the exponentiated raw-sum claim.
            assert 3**len(edges(cs))*2**H > x*3**H
        assert seed((1,)*H+(0,)) == 2**H-1
        assert ranks(H, [(0, 1, H-1)])[-1] == H-1
    print("nine three-match counterfamily sizes and lag-one controls")


def determinant_controls():
    # Four-term determinant of the irregular-profile proof. Only finite
    # identities and size estimates are tested. No asymptotic cutoff is used.
    from check_marked import valuation
    cases = 0
    for x in (7, 19, 27, 31, 97, 127):
        Y, V = [x], [Q(1)]
        while Y[-1] != 1 and len(Y) <= 32:
            t = Y[-1]
            Y.append((3*t+1)//2 if t % 2 else t//2)
            V.append(V[-1]*Q(3**(t % 2), 2))
        w = [t % 2 for t in Y]
        best = {}
        for i, j, m in exact_matches(w):
            if j+m not in best or m > best[j+m][2]:
                best[j+m] = i, j, m
        for (i, j, m), (u, v, n) in combinations(best.values(), 2):
            X = Y[j]-Y[i]
            Z = Y[v]-Y[u]
            B = X*(V[v]-V[u])-Z*(V[j]-V[i])
            assert B and valuation(B) == min(m-v, n-j)
            def minor(a, b):
                return Y[a]*V[b]-Y[b]*V[a]
            assert B == minor(j, v)-minor(j, u)-minor(i, v)+minor(i, u)
            assert abs(B) <= 4*Q(3, 2)**max(j, v)
            cases += 1
    assert cases
    print("unnormalized irregular-profile determinants", cases)


def exhaustive():
    pairs = triples = counts = 0
    H = 8
    for w in product((0, 1), repeat=H+1):
        cs = sorted(exact_matches(w), key=lambda c: c[1]+c[2])
        for a, b in combinations(cs, 2):
            if sum(a[1:]) != sum(b[1:]):
                assert ranks(H, (a, b))[-1] == a[2]+b[2]
                pairs += 1
        for a, b, c in combinations(cs, 3):
            u, v, t = [j+m for _, j, m in (a, b, c)]
            if u < v < t:
                assert ranks(H, (a, b, c))[-1] >= a[2]+b[2]+min(c[2], t-v)
                triples += 1
        for m in range(1, H+1):
            fac = [w[i:i+m] for i in range(H-m+1)]
            eq = [(i, j, m) for i, j in combinations(range(len(fac)), 2) if fac[i] == fac[j]]
            if eq:
                assert ranks(H, eq)[-1] >= H-len(set(fac))
                counts += 1
    print(f"{pairs} distinct-break pairs, {triples} triples, {counts} factor-count cases")


def randomized():
    rng = Random(64335)
    for _ in range(280):
        H = rng.randrange(5, 42)
        width = rng.randrange(1, H)
        cs = []
        for _ in range(rng.randrange(1, 65)):
            m = rng.randrange(width, H)
            i, j = sorted(rng.sample(range(H-m+1), 2))
            cs.append((i, j, m))
        # Include overlapping and parallel constraints.
        retain(H, cs+cs[:2], width, rng.randrange(1, 6))
        few = cs[:4]
        adj = graph(H, few)
        w = [None]*H
        for i in range(H):
            if w[i] is None:
                todo = [i]
                bit = rng.randrange(2)
                while todo:
                    u = todo.pop()
                    if w[u] is None:
                        w[u] = bit
                        todo.extend(adj[u])
        depth = rng.randrange(1, 6)
        shifts = compression(H, few, depth)
        R = ranks(H, few)
        for h in (H, rng.randrange(1, H)):
            missed = R[h]-sum(bool(x) for x in shifts[:h])
            assert 0 <= missed*(1+depth//2) <= H
            carry_expansion(w, shifts, h)
    print("280 bounded selections and 560 prefix carry expansions")


if __name__ == "__main__":
    counterexamples()
    determinant_controls()
    exhaustive()
    randomized()
