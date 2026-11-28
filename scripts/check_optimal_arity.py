#!/usr/bin/env python3
"""Independent explicit finite check of the optimal-arity witness.

Checks the diary axioms and every marked support on the two 8-leaf
diaries in the manuscript. This is a regression, not a Lean proof.
"""
from itertools import combinations
from functools import lru_cache

# Coordinates in the enumeration, with the two distinguished independent pair splits swapped.
def diary(reverse):
    pairs = list(combinations(range(8), 2))
    special = [((0,1),(2,3)), ((4,5),(6,7))]
    groups = [(p,) for p in pairs if all(p not in s for s in special)] + special
    roles = ['M'] * 3
    events = []
    for group in groups[:-1]:
        events.append((len(roles), 'P', group))
        roles.append('P')
    for group in (special[::-1] if reverse else special):
        events.append((len(roles), 'P', (group[1],)))
        roles.append('P')
    for i in range(7):
        events.append((len(roles), 'S', tuple(range(i+1,8))))
        roles.append('S')
    leaves = tuple(range(len(roles),len(roles)+8))
    roles.extend(['L']*8)
    edges = set()
    for i, kind, positive in events:
        edges.add((0,2 if kind=='P' else 1,i))
        if kind == 'P':
            edges.update((i,leaves[a],leaves[b]) for a,b in positive)
        else:
            edges.update((0,i,leaves[a]) for a in positive)
    edges.update((1,a,b) for a,b in combinations(leaves,2))
    E = lambda a,b,c: (a,b,c) in edges
    @lru_cache(None)
    def one(i,x):
        return tuple(E(a,b,x) for a,b in combinations(range(i),2))
    @lru_cache(None)
    def two(i,p):
        a,b=p
        return one(i,a),one(i,b),tuple(E(x,a,b) for x in range(i))
    @lru_cache(None)
    def m1(x,y):
        return max(i for i in range(min(x,y)+1) if one(i,x)==one(i,y))
    @lru_cache(None)
    def m2(p,q):
        return max(i for i in range(min(p[0],q[0])+1) if two(i,p)==two(i,q))
    leafpairs=tuple(combinations(leaves,2))
    # V1/V2: every positive class coherent, and every split witnessed.
    for i,kind,pos in events:
        if kind=='S':
            positives=[a for a in leaves if E(0,i,a)]
            assert len({one(i,a) for a in positives})==1
            assert any(m1(a,b)==i for a,b in leafpairs)
        else:
            positives=[p for p in leafpairs if E(i,*p)]
            assert len({two(i,p) for p in positives})==1
            assert any(m2(p,q)==i for p,q in combinations(leafpairs,2))
    # Role and permitted edge shapes, V3, S1 and S2.
    for v in range(3,len(roles)):
        assert (E(0,1,v),E(0,2,v)) == {'L':(False,False),'S':(True,False),'P':(False,True)}[roles[v]]
    for a,b,c in edges:
        assert a<b<c
        assert (a==0 and b in (1,2) and c>=3) or (a==0 and roles[b]=='S' and roles[c]=='L') or (roles[a]=='P' and roles[b]==roles[c]=='L') or (a in (1,2) and roles[b]==roles[c]=='L') or (roles[a]==roles[b]==roles[c]=='L')
    for a,b in leafpairs:
        i=m1(a,b)
        assert roles[i]=='S' and i<a
        lex=E(m2((i,a),(i,b)),i,b)
        assert E(1,a,b)==lex and E(2,a,b)!=lex
    for p,q in combinations(leafpairs,2):
        i=m2(p,q)
        assert i==1 or roles[i]=='P' or (i==p[0]==q[0])
    def support(X):
        ls=tuple(leaves[i] for i in X)
        ps=tuple(combinations(ls,2))
        s=sorted(set((0,1,2))|set(ls)|{m1(x,y) for x in ls for y in ls}|{m2(p,q) for p in ps for q in ps})
        inv={v:i for i,v in enumerate(s)}
        return tuple(inv[x] for x in ls), tuple(sorted((inv[a],inv[b],inv[c]) for a,b,c in edges if all(x in inv for x in (a,b,c))))
    return len(roles),support

if __name__=='__main__':
    n,s=diary(False)
    n2,t=diary(True)
    assert n==n2==45
    count=0
    for k in range(8):
        for X in combinations(range(8),k):
            assert s(X)==t(X),X
            count+=1
    assert s(range(8))!=t(range(8))
    print(f'{n} vertices each; V/E/S checks passed; {count} equal proper marked supports; distinct full supports')
