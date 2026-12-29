"""Exact three-person regressions. No external packages or files."""
from fractions import Fraction as F
from itertools import permutations, product
N = range(3)
orders = list(permutations(N))
profiles = list(product(orders,repeat=3))
def ps(p):
    x = [[F(0)]*3 for _ in N]
    rem = [F(1)]*3
    while any(rem):
        best = [next(j for j in r if rem[j]) for r in p]
        d = min(rem[j]/best.count(j) for j in best)
        for i,j in enumerate(best):
            x[i][j] += d
            rem[j] -= d
    return x
def rule(p, local):
    t = tuple(r[0] for r in p)
    s = ps(p)
    if len(set(t))!=2:
        return s
    a,b,c = sorted(N,key=t.count,reverse=True)
    k = t.index(b)
    pair = [i for i in N if i!=k]
    want = [i for i in pair if p[i][1]==b]
    m = len(want)
    code = 1+9*k+3*a+b
    x = [[F(0)]*3 for _ in N]
    for i in pair:
        x[i][a] = F(1,2)
        if i in want and not local:
            x[i][b] = (F((code+i)%17,35) if m==1 else F(code%13,39))
        x[i][c] = F(1,2)-x[i][b]
    x[k][c] = sum(row[b] for row in x)
    x[k][b] = 1-x[k][c]
    if local:
        w = F(code%7,6)
        assert all(not x[i][j] or s[i][j]>0 for i in N for j in N)
        x = [[w*u+(1-w)*v for u,v in zip(l,r)] for l,r in zip(x,s)]
    return x
def key(x,r):
    return tuple(x[j] for j in r)
def check(local):
    data = {p:rule(p,local) for p in profiles}
    n = 0
    for p,x in data.items():
        assert all(min(r)>=0 and sum(r)==1 for r in x)
        assert all(sum(c)==1 for c in zip(*x))
        arcs = set()
        for i,r in enumerate(p):
            assert all(key(x[i],r)>=key(y,r) for y in x)
            for u in orders:
                z = data[p[:i]+(u,)+p[i+1:]][i]
                assert key(x[i],r)>=key(z,r)
                n += u!=r
            for j in N:
                if x[i][j]:
                    arcs.update((j,h) for h in r[:r.index(j)])
        for a,b,c in orders:
            if (a,b) in arcs:
                assert (b,a) not in arcs and not ((b,c) in arcs and (c,a) in arcs)
    print('local' if local else 'box', len(data), 'profiles;', n, 'nonidentity deviations; PASS')
check(True)
check(False)
