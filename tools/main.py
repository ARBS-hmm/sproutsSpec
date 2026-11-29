"""
graph = {
    0: [1],
    #0 : [1,7],
    1: [0, 2,9],
    2: [1, 3, 6],
    3: [2, 4, 6],
    4: [3, 5],
    5: [4, 6],
    6: [2, 3, 5,7],
    7 : [6,8,9],
    #7 : [0,9,6,8],
    8 : [7],
    9 : [1,7]
}
#######3 note, give in rotation order
"""
graph = {
    1 : [4,6],
    2 : [4],
    3 :[5],
    4: [1,5,2],
    5: [6,3,4],
    6 : [1,5]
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

vertex_faces = [[d[0] for d in f] for f in faces]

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

print("\nface vertex cycles")
for i, vf in enumerate(vertex_faces):
    print(f"  face {i}: {vf}")
