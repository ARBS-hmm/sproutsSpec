#!/usr/bin/env python3
"""Canonical code of a connected graph with a rotation system.
Each neighbour list is read as the cyclic order around that vertex.
Edit ADJ, then:  python3 canon.py"""

ADJ = {
    0: [1],
    1: [0, 2, 7],
    2: [1, 3, 4],
    3: [2, 4],
    4: [2, 3, 5],
    5: [7, 4, 6],
    6: [5],
    7: [1, 5],
}

def darts(adj):
    """A dart is a pair (from, to). sigma turns at a vertex, alpha flips the edge."""
    sigma, alpha = {}, {}
    for u, nbrs in adj.items():
        if len(set(nbrs)) != len(nbrs) or u in nbrs:
            raise ValueError(f"vertex {u}: loops and repeated edges need explicit darts")
        for i, v in enumerate(nbrs):
            if u not in adj.get(v, []):
                raise ValueError(f"{u} lists {v}, but {v} does not list {u}")
            sigma[u, v] = (u, nbrs[(i + 1) % len(nbrs)])
            alpha[u, v] = (v, u)
    return sigma, alpha

def code_from(root, sigma, alpha):
    num, order, out = {root: 1}, [root], []
    for d in order:                     # order grows as we go
        for e in (sigma[d], alpha[d]):  # always sigma first, then alpha
            if e not in num:
                num[e] = len(num) + 1
                order.append(e)
        out.append((num[sigma[d]], num[alpha[d]]))
    if len(out) != len(sigma):
        raise ValueError("graph is not connected")
    return tuple(out)

def canonical(adj):
    sigma, alpha = darts(adj)
    codes = {r: code_from(r, sigma, alpha) for r in sigma}
    best = min(codes.values(), default=())
    return best, [r for r, c in codes.items() if c == best]

if __name__ == "__main__":
    best, roots = canonical(ADJ)
    print("code:", " ".join(f"({s},{a})" for s, a in best))
    print("best starting darts:", roots)
