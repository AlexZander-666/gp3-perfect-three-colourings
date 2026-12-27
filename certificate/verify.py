"""Standalone semantic verifier. Python 3.10+, standard library, no generator imports.
Read a directory of four TSV files. Never writes. Check only public mathematical data.
"""
from collections import Counter
from fractions import Fraction
from itertools import combinations_with_replacement, groupby, permutations, product
from pathlib import Path
import csv, sys

C = '123'
I = range(3)
PAIRS = list(product(C, repeat=2))
PERMS = list(permutations(I))
# A second literal input from the path and triangle display, deliberately independent
# of the parametric generator. The four nonempty classes and expected cycles are
# the predictions under test, never used to select or remove states.
REP = dict(zip('P1111 P1211 P1311 P2211 P2311 P3311 P1112 P1212 P1312 P2112 P2212 P2312 P3112 P3212 P3312 A3 A4 C'.split(),
    '''210/111/012 210/111/021 210/111/030 120/111/021 120/111/030 030/111/030
       210/102/012 210/102/021 210/102/030 120/102/012 120/102/021 120/102/030
       030/102/012 030/102/021 030/102/030 111/111/111 012/111/210 012/102/111'''.split(),strict=True))
PRED = {'P2211':(4,3),'P2212':(5,3),'P3112':(5,2),'C':(4,3)}

def need(test,*where):
    if not test:
        raise ValueError(where)

def table(base,name,header):
    with (base/(name+'.tsv')).open(encoding='ascii', newline='') as f:
        reader=csv.reader(f,delimiter='\t',quoting=csv.QUOTE_NONE)
        keys=header.split()
        need(next(reader,None)==keys,'header',name)
        for row in reader:
            need(len(row)==len(keys),'columns',name,reader.line_num)
            yield row

def histogram(s):
    return ''.join(str(s.count(color)) for color in C)

def inverse_labels(m,p):
    # p[j] is the old label that becomes j. Construct the original matrix
    # entry by entry from the representative, rather than normalizing m.
    q=[p.index(i) for i in I]
    return '/'.join(''.join(m[4*i+j] for j in q) for i in q)

def verify_matrices(base):
    allowed_rows={histogram(x) for x in combinations_with_replacement(C,3)}
    unseen={'/'.join(x) for x in product(allowed_rows,repeat=3)}
    need(len(unseen)==1000,'domain')
    orbit={}
    for rep,m in REP.items():
        for p in PERMS:
            original=inverse_labels(m,p)
            name=''.join(C[i] for i in p)
            orbit.setdefault(original,[]).append((rep,name))
    stats=Counter()
    for t,decision,wit,ren,num in table(base,'matrices','matrix decision witness to_rep all_maps'):
        need(t in unseen,'missing or duplicate matrix',t)
        unseen.remove(t)
        a=[list(map(int,row)) for row in t.split('/')]
        bad=[(i,j) for i in I for j in I if i<j and (a[i][j]==0)!=(a[j][i]==0)]
        # Propagate rational class-size ratios. A disagreement is an
        # obstruction to balance, independently of the product test.
        if bad:
            i,j=bad[0]
            expect=('asym',C[i]+C[j],'-','0')
        else:
            mass={0:Fraction(1)}
            todo=[0]
            conflict=False
            while todo:
                i=todo.pop()
                for j in I:
                    if a[i][j]:
                        val=mass[i]*a[i][j]/a[j][i]
                        if j in mass:
                            conflict |= mass[j]!=val
                        else:
                            mass[j]=val
                            todo.append(j)
            if len(mass)!=3:
                iso=next(i for i in I if all(a[i][j]==0 for j in I if i!=j))
                expect=('isolated',C[iso],'-','0')
            elif conflict:
                x=a[0][1]*a[1][2]*a[2][0]
                y=a[0][2]*a[2][1]*a[1][0]
                need(x!=y,'bad cycle obstruction',t)
                expect=('balance',str(x)+'!='+str(y),'-','0')
            else:
                maps=orbit.get(t,[])
                need(len(set(rep for rep,p in maps))==1,'representative missing or ambiguous',t)
                r,p=min(maps)
                expect=(r,'-',p,str(len(maps)))
        need((decision,wit,ren,num)==expect,'matrix certificate',t,expect)
        need((t in orbit)==(decision in REP),'orbit vs balance',t)
        stats[decision]+=1
    need(not unseen and len(orbit)==88 and (stats['asym'],stats['isolated'],stats['balance'])==(864,28,20),'coverage',stats)
    need(set(orbit) <= {'/'.join(x) for x in product(allowed_rows,repeat=3)},'bad candidate row')
    for r in REP:
        need(stats[r]==len({inverse_labels(REP[r],p) for p in PERMS}),'orbit size',r)
    print('matrix rows=1000 asymmetric=864 disconnected=28 inconsistent=20 kept=88 representatives=18')
    return stats,orbit

def verify_phase(a,b,mat):
    # Never regard a short period as a simple graph of its own.
    d=len(a)
    need(d>0 and len(b)==d and set(a+b)==set(C),'period/colors',a,b)
    for i in range(d):
        external=a[(i-1)%d]+a[(i+1)%d]+b[i]
        internal=b[(i-3)%d]+b[(i+3)%d]+a[i]
        need(histogram(external)==mat[int(a[i])-1] and histogram(internal)==mat[int(b[i])-1],
             'periodic neighborhood',i,a,b)
        if i:
            need((a[i:]+a[:i],b[i:]+b[:i])!=(a,b),'not primitive',a,b,i)
    return a[-1]+a[0]+''.join(b[i%d] for i in range(-3,3))

def phase_claims(base):
    data={}
    for r,num,d,h,s,a,b,c1,c2,c3 in table(base,'cycles','rep cycle period phase state a b uses_1 uses_2 uses_3'):
        need(r in REP and (r,s) not in data,'duplicate phase',r,s)
        need(verify_phase(a,b,REP[r].split('/'))==s,'phase window',r,s)
        need(d==str(len(a)) and (c1,c2,c3)==tuple(str((a+b).count(c)) for c in C),'color counts',r,s)
        data[r,s]=(num,d,h,a,b)
    return data

def verify_group(rep,rows,phase,stats,summary):
    mat=REP[rep].split('/')
    local={c:row for c,row in zip(C,mat)}
    # Explicitly try all nine assignments to the two new cells on every state.
    # No residual-color function, no backward peeling, no presumed period bound.
    trip={''.join(t):histogram(t) for t in product(C,repeat=3)}
    edge={}
    annotation={}
    for _,s,reported,fail,rank,num,h in rows:
        need(s not in edge and len(s)==8 and set(s)<=set(C),'state coverage',rep,s)
        prev,center,left,u,v,inner,w,z=s
        options=[]
        for x,y in PAIRS:
            outer_ok=trip[prev+inner+x]==local[center]
            inner_ok=trip[left+center+y]==local[inner]
            if outer_ok and inner_ok:
                options.append(center+x+u+v+inner+w+z+y)
        need(len(options)<=1,'not functional',rep,s)
        dest=options[0] if options else '-'
        need(dest==reported,'successor',rep,s,reported,dest)
        if dest=='-':
            over=[letter+c for letter,pair,t in [('a',prev+inner,center),('b',left+center,inner)]
                  for c in C if pair.count(c)>int(local[t][int(c)-1])]
            need(over and fail==over[0],'missing invalidity witness',rep,s)
        else:
            need(fail=='-','false invalidity',rep,s)
        edge[s]=dest
        annotation[s]=(rank,num,h)
    need(len(edge)==3**8,'state coverage',rep,len(edge))
    images=[x for x in edge.values() if x!='-']
    need(len(set(images))==len(images),'incoming collision',rep)
    distance=Counter()
    cycles={}
    words=set()
    # Follow from every state independently until failure or the first repetition.
    # Compare the stored rank and overlays only AFTER deriving this path.
    for s in sorted(edge):
        seq=[]
        t=s
        while t!='-' and t not in seq:
            seq.append(t)
            t=edge[t]
        if t=='-':
            d=len(seq)-1
            need(annotation[s]==(str(d),'-','-'),'depth',rep,s,d)
            if d:
                need(annotation[edge[s]][0]==str(d-1),'descent',rep,s)
            need((rep,s) not in phase,'claimed dead cycle',rep,s)
            distance[d]+=1
        else:
            need(t==s,'transient enters a cycle',rep,s)
            start=min(seq)
            if start not in cycles:
                cycles[start]=(len(cycles)+1,len(seq))
            num,d=cycles[start]
            h=(-seq.index(start))%d
            a=''.join(q[1] for q in seq)
            b=''.join(q[5] for q in seq)
            need(phase.pop((rep,s),None)==(str(num),str(d),str(h),a,b),'orbit annotation',rep,s)
            need(annotation[s]==('-',str(num),str(h)),'phase label',rep,s)
            need(annotation[edge[s]]==('-',str(num),str((h+1)%d)),'phase order',rep,s)
            need((a,b) not in words,'repeated origin',rep,a,b)
            words.add((a,b))
    periods=[d for num,d in cycles.values()]
    d,k=PRED.get(rep,(0,0))
    need(periods==[d]*k and len(words)==d*k,'claimed spectrum',rep,periods)
    hist=','.join(str(distance[j]) for j in range(max(distance)+1))
    actual=[rep,REP[rep],str(stats[rep]),str(distance[0]),str(len(images)),str(max(distance)),
            str(len(periods)),str(len(words)),','.join(map(str,periods)) or '-',hist]
    need(summary.pop(rep,None)==actual,'summary',actual)
    print(rep,'states',len(edge),'undefined',distance[0],'max_chain',max(distance),
          'periods',periods,'phases',len(words))
    return words,Counter(states=len(edge),undefined=distance[0],cycles=len(cycles),phases=len(words))

def verify(base):
    stats,orbit=verify_matrices(base)
    phases=phase_claims(base)
    summary={}
    for line in table(base,'summary','rep matrix orbit invalid valid dmax cycles points periods depth_histogram'):
        need(line[0] not in summary,'duplicate summary',line)
        summary[line[0]]=line
    seen={}
    totals=Counter()
    rows=table(base,'states','rep state successor overdraw depth cycle phase')
    for rep,group in groupby(rows,key=lambda row:row[0]):
        need(rep in REP and rep not in seen,'unrecognized group',rep)
        words,sub=verify_group(rep,group,phases,stats,summary)
        seen[rep]=words
        totals.update(sub)
    need(set(seen)==set(REP) and not summary and not phases,'unconsumed data')
    need(totals==Counter(states=118098,undefined=94770,cycles=11,phases=49),'global totals',totals)
    counts=Counter()
    nonempty=0
    for t,mappings in orbit.items():
        # Every possible choice of the conjugating permutation must give
        # exactly the same set, even in the presence of a nontrivial stabilizer.
        wordsets=[]
        for r,p in mappings:
            conv=str.maketrans(C,p)
            transported={(a.translate(conv),b.translate(conv)) for a,b in seen[r]}
            need(len(transported)==len(seen[r]),'rename cardinality',t)
            for a,b in transported:
                verify_phase(a,b,t.split('/'))
            wordsets.append(transported)
        need(all(w==wordsets[0] for w in wordsets),'dependence on relabeling',t)
        nonempty+=bool(wordsets[0])
        counts.update(len(a) for a,b in wordsets[0])
    need(nonempty==18 and counts==Counter({4:72,5:150}),'named groups',nonempty,counts)
    print('all states=118098 tried pairs=1062882 invalid=94770 valid=23328 chains_points=118049 cycles=11 phases=49')
    print('named matrices with solutions=18, 4-period phases=72, 5-period phases=150')
    print('PASS')

if __name__=='__main__':
    verify(Path(sys.argv[1] if len(sys.argv)>1 else '.'))
