from itertools import product, permutations

if not __debug__:
    raise SystemExit('Run without -O')
C = '123'
rows = ['210','120','030']
matrices = [(x,y,z[::-1]) for y in ('111','102')
            for i,x in enumerate(rows) for j,z in enumerate(rows)
            if y=='102' or i<=j]
matrices += [('111','111','111'), ('012','111','210'), ('012','102','111')]
for M in matrices:
    F = {}
    for c,row in zip(C,M):
        bag = ''.join(k*int(m) for k,m in zip(C,row))
        for p,q,r in permutations(bag):
            saved = F.setdefault((c,p,q),r)
            assert saved==r
    dead, periods = [], []
    for t in product(C,repeat=8):
        start = ''.join(t)
        path = []
        s = start
        while s not in path:
            path.append(s)
            L,A,U,V,W,B,Y,Z = s
            x,y = F.get((A,L,B)), F.get((B,U,A))
            if x is None or y is None:
                dead.append(len(path)-1)
                break
            s = A+x+V+W+B+Y+Z+y
        else:
            assert s==start
            if start==min(path):
                a,b = (''.join(v[i] for v in path) for i in (1,5))
                assert set(a+b)==set(C)
                periods.append(a+'/'+b)
    assert len(dead)+sum(len(w)//2 for w in periods)==3**8
    print('/'.join(M),dead.count(0),max(dead),*periods)
