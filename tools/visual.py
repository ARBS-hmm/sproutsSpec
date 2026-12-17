#!/usr/bin/env python3
"""Draw the graph in gen_rotmap.py, respecting rotation order if planar."""
import os
import matplotlib.pyplot as plt
import networkx as nx
from rotGen import ADJ, FLIP, check

check(ADJ)
emb = nx.PlanarEmbedding()
emb.set_data(ADJ)  # neighbour lists are read as CLOCKWISE order

# trace the faces; Euler's formula tells us if the rotation is planar
seen, faces = set(), []
for u in ADJ:
    for v in ADJ[u]:
        if (u, v) not in seen:
            faces.append(emb.traverse_face(u, v, mark_half_edges=seen))
for f in faces:
    print("face:", f)

G = nx.Graph([(u, v) for u in ADJ for v in ADJ[u]])
assert nx.is_connected(G), "graph must be connected"
genus = (2 - (len(ADJ) - G.number_of_edges() + len(faces))) // 2
print("genus:", genus)

if genus == 0:
    pos = nx.combinatorial_embedding_to_pos(emb)
    title = "planar embedding (rotation: clockwise)"
else:
    pos = nx.spring_layout(G, seed=1)
    title = f"genus {genus}: rotation order NOT shown faithfully"

arcs = [((v, u) if (v, u) in FLIP or ((u, v) not in FLIP and u > v) else (u, v))
        for u, v in G.edges()]
nx.draw(nx.DiGraph(arcs), pos, with_labels=True, node_color="white",
        edgecolors="black", node_size=600, arrowsize=15)
plt.title(title)
plt.savefig("graph.png", dpi=150)
print("saved", os.path.abspath("graph.png"))
plt.show()
