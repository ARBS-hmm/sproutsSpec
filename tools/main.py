graph = {
    0: [1,5],
    1: [2,0],
    2: [3,1],
    3: [4,2],
    4: [5,3],
    5: [0, 6,4],
    6: [5],
}

darts = [(u, v) for u in graph for v in graph[u]]
index = {d: i for i, d in enumerate(darts)}

for u in graph:
    for v in graph[u]:
        assert u in graph[v], f"edge {u}-{v} is not symmetric"

alpha = {d: (d[1], d[0]) for d in darts}

sigma = {}
for u in graph:
    nbrs = graph[u]
    for i, v in enumerate(nbrs):
        sigma[(u, v)] = (u, nbrs[(i + 1) % len(nbrs)])

phi = {d: sigma[alpha[d]] for d in darts}

seen = set()
faces = []
for d in darts:
    if d in seen:
        continue
    cycle = []
    cur = d
    while cur not in seen:
        seen.add(cur)
        cycle.append(cur)
        cur = phi[cur]
    faces.append(cycle)

print("dart list")
for d in darts:
    print(f"  {index[d]}: {d}")

print("\nalpha map")
for d in darts:
    print(f"  {d} -> {alpha[d]}")

print("\nsigma map")
for d in darts:
    print(f"  {d} -> {sigma[d]}")

print("\nface cycle map (phi = sigma after alpha)")
for d in darts:
    print(f"  {d} -> {phi[d]}")

print("\nface cycles (as dart tuples)")
for i, f in enumerate(faces):
    print(f"  face {i}: {f}")

print("\nface vertex cycles (as vertex tuples)")
for i, f in enumerate(faces):
    vf = [d[0] for d in f]
    print(f"  face {i}: {tuple(vf)}")
