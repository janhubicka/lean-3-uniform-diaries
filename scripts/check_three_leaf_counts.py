#!/usr/bin/env python3
"""Independent finite partition recursion from main-dense-matrix.tex.

This is a regression test of the printed counting example, not a Lean
proof of the counting recursion, nor a proof of the BRD characterization.
"""
from functools import lru_cache
from itertools import combinations, permutations


def count_diaries(order, edge):
    m = len(order)
    position = {x: i for i, x in enumerate(order)}

    def canon(partition):
        return tuple(sorted(tuple(sorted(c)) for c in partition if c))

    pairs = tuple(combinations(range(m), 2))

    def coordinate_compatible(P, Q):
        pc = {v: i for i, c in enumerate(P) for v in c}
        return all(len({(pc[x], pc[y]) for x, y in c}) == 1 for c in Q)

    @lru_cache(None)
    def go(P, Q):
        if not P:
            return 1
        ans = 0
        for i, c in enumerate(P):
            ordered = sorted(c, key=position.get)
            for j in range(1, len(c)):
                p = canon(P[:i] + P[i+1:] + (ordered[:j], ordered[j:]))
                if coordinate_compatible(p, Q):
                    ans += go(p, Q)
        for i, c in enumerate(Q):
            for mask in range(1, (1 << len(c)) - 1):
                a = tuple(v for j, v in enumerate(c) if mask >> j & 1)
                b = tuple(v for j, v in enumerate(c) if not mask >> j & 1)
                ans += go(P, canon(Q[:i] + Q[i+1:] + (a, b)))
        v = min(x for c in P for x in c)
        if (v,) in P and all(
            all(x == v for x, y in c) or all(x != v for x, y in c)
            for c in Q
        ):
            q = canon(c for c in Q if all(x != v for x, y in c))
            p = canon(c for c in P if c != (v,))
            pair_class = {pr: i for i, c in enumerate(Q) for pr in c}
            if all(len({pair_class[(v, x)] for x in c}) == 1 for c in p) and all(
                len({edge(v, x, y) for x, y in c}) == 1 for c in q
            ):
                ans += go(p, q)
        return ans

    return go((tuple(range(m)),), canon((
        tuple(p for p in pairs if position[p[0]] < position[p[1]]),
        tuple(p for p in pairs if position[p[0]] > position[p[1]]),
    )))


if __name__ == "__main__":
    for value in (0, 1):
        counts = [
            count_diaries(order, lambda *_: value)
            for order in permutations(range(3))
        ]
        assert counts == [34, 7, 6, 7, 6, 34], counts
        assert sum(counts) == 94
        print(f"three-leaf edge={value}: {counts}; total {sum(counts)}")
