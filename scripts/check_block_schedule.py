#!/usr/bin/env python3
"""Finite regression of the universal diary block schedule.

Truncate the label universe at height H, omit empty-side splits, and
check each prescribed transition on the actual active leaf and pair
partitions. This is not a proof for the countable label universe.
"""
from itertools import product, combinations
from collections import defaultdict


def labels(H):
    q = [((), (0,), (0, 0))]
    out = q[:]
    for n in range(3, H):
        q = [s + (c,) for s in q for c in product((0, 1), repeat=n)]
        out += q
    return sorted(out, key=lambda a: (len(a), a))


def word(a, b):
    sig = int(a < b)
    return (0, sig, 1-sig) + tuple(b[len(a)][j] if len(a)<len(b) else 0 for j in range(3, len(a)))


def c(n, q):
    return (0,)*(n+1) if len(q)==n else q[n]+(1,)


def e(n, a, b):
    return 0 if len(a)==n else word(a,b)[n]


def edge(a,b,c_):
    return c_[len(b)][len(a)] if len(a)<len(b)<len(c_) else 0


def group(xs, key):
    out = defaultdict(list)
    for x in xs:
        out[key(x)].append(x)
    return list(out.values())


def refine(classes, features, *, check_split=None):
    """Refine one bit at a time, splitting each occupied class separately."""
    count = 0
    for j in range(len(features[classes[0][0]]) if classes else 0):
        nxt = []
        for cls in classes:
            neg, pos = [], []
            for x in cls:
                (pos if features[x][j] else neg).append(x)
            if neg and pos:
                count += 1
                if check_split is not None:
                    check_split(neg, pos)
                nxt.extend([neg, pos])
            else:
                nxt.append(cls)
        classes = nxt
    return classes, count


def index(classes):
    return {x: i for i, cl in enumerate(classes) for x in cl}


def partition_equal(A, B):
    return {frozenset(x) for x in A} == {frozenset(x) for x in B}


def check(H):
    L = labels(H)
    pairs = list(combinations(L, 2))
    O = [L]
    P = group(pairs, lambda p: word(*p)[:3])
    events = []
    for n in range(3, H+1):
        assert partition_equal(O, group([x for cl in O for x in cl], lambda x: x[:n]))
        assert partition_equal(P, group([p for cl in P for p in cl], lambda p: (p[0][:n],p[1][:n],word(*p)[:n])))
        # 2-splits precede 1-splits.
        pf = {p: (e(n,*p),)+c(n,p[0])+c(n,p[1]) for cl in P for p in cl}
        P, pcount = refine(P,pf)
        of = {x: c(n,x) for cl in O for x in cl}
        def lex_check(neg,pos):
            assert max(neg) < min(pos)
        O, ocount = refine(O,of,check_split=lex_check)
        oi = index(O)
        for cl in P:
            assert len({(oi[a],oi[b]) for a,b in cl}) == 1
        # Coding terminal labels deletes their classes without refinements.
        terminal = [x for x in L if len(x)==n]
        for s in terminal:
            oi = index(O)
            pi = index(P)
            assert O[oi[s]] == [s]
            for cl in P:
                if any(a == s for a,b in cl):
                    assert all(a==s for a,b in cl)
                else:
                    assert all(a!=s and b!=s for a,b in cl)
                    assert len({edge(s,a,b) for a,b in cl}) <= 1
                    assert all(edge(s,a,b)==e(n,a,b) for a,b in cl)
            for cl in O:
                if cl==[s]: continue
                assert all((s,x) in pi for x in cl)
                assert len({pi[(s,x)] for x in cl})==1
            O = [cl for cl in O if cl != [s]]
            P = [cl for cl in P if cl[0][0]!=s]
        events.append((n,pcount,ocount,len(terminal)))
    assert not O and not P
    print(f'H={H}: {len(L)} leaves, {len(pairs)} pairs, block events (n, pair splits, singleton splits, coding) = {events}')


def availability(n):
    # All admissible states, both next bits. Explicit n+1 and n+2 witnesses.
    Q = [q for q in labels(n) if len(q)==n]
    count = 0
    for s,t in product(Q,repeat=2):
        for sig in (0,1):
            if s != t and int(s<t) != sig: continue
            for tail in product((0,1), repeat=n-3):
                p = (0,sig,1-sig)+tail
                for bit in (0,1):
                    a = s+((1-sig,)*n,)
                    b = t+((sig,)*n,p+(bit,))
                    assert a[:n]==s and b[:n]==t and word(a,b)[:n]==p
                    assert int(a<b)==sig and e(n,a,b)==bit
                    count += 1
    print(f'n={n}: {count} admissible state/next-bit cases checked')


if __name__=='__main__':
    for H in (3,4,5): check(H)
    for n in (3,4,5): availability(n)
