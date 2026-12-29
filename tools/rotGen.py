#!/usr/bin/env python3
"""Generate Agda vertices and a rotMap from adjacency lists."""

# Neighbours in rotation order.
ADJ = {
    0: [1,2],
    1: [4,2,0],
    2: [0,1, 3],
    3: [2, 4],
    4: [1,5,3],
    5: [4],
#    6: [7],
#    7: [6, 8],
#    8: [7]
}

# Primitive direction is low -> high, except for pairs listed here.
# (4, 2) makes the dart 4 -> 2 atomic and 2 -> 4 its dual.
FLIP = set()

NAME = "graphRot"
MAX_DEGREE = 3  # you have r1, r2, r3


def check(adj):
    assert sorted(adj) == list(range(len(adj))), "number vertices 0..n-1"
    for u, ns in adj.items():
        assert 1 <= len(ns) <= MAX_DEGREE, f"vertex {u}: unsupported degree {len(ns)}"
        assert len(set(ns)) == len(ns), f"vertex {u}: repeated neighbour"
        for v in ns:
            assert v != u, f"vertex {u}: self-loop"
            assert u in adj.get(v, []), f"{u} lists {v}, but not the reverse"
    for u, v in FLIP:
        assert v in adj.get(u, []), f"FLIP {(u, v)} is not an edge"
        assert (v, u) not in FLIP, f"both directions of {(u, v)} in FLIP"


def generate(adj):
    check(adj)
    n = len(adj)

    def primitive(u, v):
        if (u, v) in FLIP:
            return True
        if (v, u) in FLIP:
            return False
        return u < v

    def edge(u, v):
        if primitive(u, v):
            return f"(mkEdge v{u} v{v})"
        return f"(inv (mkEdge v{v} v{u}))"

    out = [" ".join(f"v{i}" for i in range(n)) + " : Vertex"]
    out += [f"v{i} = mkVertex (free {i})" for i in range(n)]
    out += ["", f"{NAME} : rotMap {n}", f"{NAME} ="]
    for u in range(n):
        ns = adj[u]
        args = " ".join(edge(u, v) for v in ns)
        proofs = " ".join("{atomD}" if primitive(u, v) else "{dualD}" for v in ns)
        opening = "" if u == 0 else "("
        out.append(f"  {opening}cons v{u} (r{len(ns)} {args} {proofs})")
    out.append("  nil" + ")" * (n - 1))
    return "\n".join(out)


if __name__ == "__main__":
    print(generate(ADJ))
