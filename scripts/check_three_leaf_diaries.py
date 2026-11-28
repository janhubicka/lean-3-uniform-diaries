#!/usr/bin/env python3
"""Exhaust actual three-leaf diary tables, independently of partition recursion.

The sharp split bound gives two 1-splits and at most two 2-splits.
Each witness requires a nonempty proper positive subset of its active
leaves/pairs. The sign of an increasing leaf pair is determined by its
first 1-split difference, by S1 and the marker-orientation axioms.
Check the literal capped full meets and every V/E/S clause on the
resulting finite tables. This regression is not a Lean cardinal proof.
"""
from functools import lru_cache
from itertools import combinations, permutations, product


def nontrivial_subsets(xs):
    return [frozenset(c) for k in range(1, len(xs)) for c in combinations(xs, k)]


def candidates(ordinary_edge):
    for k in range(3):
        for roles in sorted(set(permutations('LLLOO' + 'T' * k))):
            n = 3 + len(roles)
            leaves = tuple(i for i in range(3, n) if roles[i - 3] == 'L')
            ones = tuple(i for i in range(3, n) if roles[i - 3] == 'O')
            twos = tuple(i for i in range(3, n) if roles[i - 3] == 'T')
            pairs = tuple(combinations(leaves, 2))
            one_choices = [nontrivial_subsets(tuple(x for x in leaves if s < x)) for s in ones]
            two_choices = [nontrivial_subsets(tuple(p for p in pairs if s < p[0])) for s in twos]
            if any(not c for c in one_choices + two_choices):
                continue
            for omasks in product(*one_choices):
                signs = {}
                for x, y in pairs:
                    s = next((s for s, mask in zip(ones, omasks)
                              if s < x and ((x in mask) != (y in mask))), None)
                    if s is None:
                        break
                    signs[x, y] = y in omasks[ones.index(s)]
                if len(signs) != len(pairs):
                    continue
                for tmasks in product(*two_choices):
                    es = {(0, 1, s) for s in ones} | {(0, 2, s) for s in twos}
                    es |= {(0, s, x) for s, mask in zip(ones, omasks) for x in mask}
                    es |= {(s, x, y) for s, mask in zip(twos, tmasks) for x, y in mask}
                    es |= {(1 if signs[x, y] else 2, x, y) for x, y in pairs}
                    if ordinary_edge:
                        es.add(leaves)
                    yield n, leaves, ones, twos, frozenset(es)


def valid(n, leaves, ones, twos, edges):
    @lru_cache(None)
    def one(i, a, b):
        return all(((x, y, a) in edges) == ((x, y, b) in edges)
                   for x, y in combinations(range(i), 2))

    @lru_cache(None)
    def two(i, a, b, c, d):
        return one(i, a, c) and one(i, b, d) and all(
            ((x, a, b) in edges) == ((x, c, d) in edges) for x in range(i))

    @lru_cache(None)
    def meet1(a, b):
        return max(i for i in range(min(a, b) + 1) if one(i, a, b))

    @lru_cache(None)
    def meet2(a, b, c, d):
        return max(i for i in range(min(a, c) + 1) if two(i, a, b, c, d))

    def lex(a, b):
        m = meet1(a, b)
        return (a < b and m == a) or (m < min(a, b) and (meet2(m, a, m, b), m, b) in edges)

    pairs = tuple(combinations(leaves, 2))
    for s in ones:
        positive = [a for a in leaves if (0, s, a) in edges]
        if not all(one(s, a, b) for a, b in product(positive, repeat=2)):
            return False
        if not any(s < a and s < b and meet1(a, b) == s for a, b in pairs):
            return False
    for s in twos:
        positive = [p for p in pairs if (s, *p) in edges]
        if not all(two(s, *p, *q) for p, q in product(positive, repeat=2)):
            return False
        if not any(s < p[0] and s < q[0] and meet2(*p, *q) == s for p, q in product(pairs, repeat=2)):
            return False
    for a, b in pairs:
        if ((1, a, b) in edges) != lex(a, b) or ((2, a, b) in edges) == lex(a, b):
            return False
    for x in range(3, n):
        marker = ((0, 1, x) in edges, (0, 2, x) in edges)
        if marker not in ((False, False), (True, False), (False, True)):
            return False
        if (x in leaves, x in ones, x in twos) != (marker == (False, False), marker == (True, False), marker == (False, True)):
            return False
    for a, b, c in edges:
        if not (0 <= a < b < c < n and c >= 3):
            return False
        if not ((a == 0 and b in (1, 2)) or (a == 0 and b in ones and c in leaves)
                or (a in twos and b in leaves and c in leaves)
                or (a in (1, 2) and b in leaves and c in leaves)
                or (a in leaves and b in leaves and c in leaves)):
            return False
    if not all(meet1(a, b) in ones for a, b in pairs):
        return False
    if not all(meet2(*p, *q) in (min(p[0], q[0]), 1, *twos) for p, q in product(pairs, repeat=2)):
        return False
    return True


def run(ordinary_edge):
    hist = {p: 0 for p in permutations(range(3))}
    result = set()
    tested = 0
    for n, leaves, ones, twos, edges in candidates(ordinary_edge):
        tested += 1
        if not valid(n, leaves, ones, twos, edges):
            continue
        key = (n, edges)
        assert key not in result, 'duplicate actual diary table'
        result.add(key)
        matches = [p for p in hist if all(((1, leaves[i], leaves[j]) in edges) == (p.index(i) < p.index(j))
                   for i, j in combinations(range(3), 2))]
        assert len(matches) == 1
        hist[matches[0]] += 1
    return tested, [hist[p] for p in hist], result


if __name__ == '__main__':
    for e in (False, True):
        tested, counts, diagrams = run(e)
        assert counts == [34, 7, 6, 7, 6, 34], counts
        assert len(diagrams) == 94
        print(f'actual three-leaf tables edge={int(e)}: tested {tested}; counts {counts}; total {len(diagrams)}')
