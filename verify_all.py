"""
Independent stdlib-only computational verifier for FORM-21948:
Structural Classification of Generalized Tantrix Graphs T_n
(Burgiel & El-Hashash, The Mathematical Gazette 101(550), 2017, pp. 83-89).

Verifies:
  1. Exact construction & connectivity of T_n for n = 1, 2, 3, 4.
  2. Complete planarity classification:
     - T_1 = K_1, T_2 = K_2 (planar).
     - Explicit 8-vertex K_{3,3} subdivision in T_3^comm (and T_3).
     - Explicit 18-vertex K_{3,3} subdivision in W_3 (interior swaps only)
       and injective embedding into T_n for n = 4..10.
  3. Complete Eulerian classification:
     - T_1 all degrees even (deg = 0).
     - Exact odd-degree witnesses: deg(canon_2) = 1, deg(canon_n) = n (odd n >= 3),
       deg(vB_n) = n + 3 (even n >= 4), checked for n = 1..10.
  4. Commercial Tantrix graph T_3^comm (14 vertices) vs. full T_3 (16 vertices):
     - T_3 has 16 vertices, 36 edges, explicit 16-vertex Hamiltonian cycle,
       min degree 3, max degree 6 (Steinitz + Balinski polytope obstruction).
     - T_3^comm has 14 vertices, 30 edges, unbalanced (8, 6) bipartition
       (hence no Hamiltonian path or cycle), and contains the 8-vertex K_{3,3}.
"""

from collections import deque
from pathlib import Path


def canonical_rotation(seq):
    L = len(seq)
    return min(seq[i:] + seq[:i] for i in range(L))


def rot(seq, r):
    L = len(seq)
    return tuple(seq[(i + r) % L] for i in range(L))


def swap_adj(seq, p):
    L = len(seq)
    u = list(seq)
    a, b = p % L, (p + 1) % L
    u[a], u[b] = u[b], u[a]
    return tuple(u)


def build_Tn(n):
    counts = [2] * n
    vertices = set()
    cur = []

    def gen():
        if len(cur) == 2 * n:
            vertices.add(canonical_rotation(tuple(cur)))
            return
        for c in range(n):
            if counts[c] > 0:
                counts[c] -= 1
                cur.append(c)
                gen()
                cur.pop()
                counts[c] += 1

    counts[0] -= 1
    cur.append(0)
    gen()

    verts = sorted(vertices)
    idx = {v: i for i, v in enumerate(verts)}
    adj = [set() for _ in verts]
    L = 2 * n
    for i, v in enumerate(verts):
        for p in range(L):
            w = swap_adj(v, p)
            j = idx[canonical_rotation(w)]
            if j != i:
                adj[i].add(j)
                adj[j].add(i)
    return verts, adj


def is_connected(adj):
    if not adj:
        return True
    seen = {0}
    q = deque([0])
    while q:
        u = q.popleft()
        for v in adj[u]:
            if v not in seen:
                seen.add(v)
                q.append(v)
    return len(seen) == len(adj)


def verify_k33_subdivision(adj_fn, A, B, paths):
    assert len(A) == 3 and len(B) == 3
    branch = set(A) | set(B)
    assert len(branch) == 6, "Branch vertices must be 6 distinct vertices"
    used_internals = set()
    for a in A:
        for b in B:
            P = paths[(a, b)]
            assert len(P) >= 2 and P[0] == a and P[-1] == b
            assert len(set(P)) == len(P), f"Path {(a, b)} not simple"
            for u, v in zip(P, P[1:]):
                assert adj_fn(u, v), f"Non-edge {(u, v)} in path {(a, b)}"
            internals = set(P[1:-1])
            assert internals.isdisjoint(branch), f"Internal hits branch in {(a, b)}"
            assert internals.isdisjoint(used_internals), f"Internal overlap in {(a, b)}"
            used_internals.update(internals)


def neighbors_of_word(w):
    cw = canonical_rotation(w)
    nbrs = set()
    for p in range(len(w)):
        cu = canonical_rotation(swap_adj(w, p))
        if cu != cw:
            nbrs.add(cu)
    return nbrs


def main():
    # 1. Verify T_1, T_2, T_3, T_4 exact order, size, connectivity
    expected = {
        1: (1, 0),
        2: (2, 1),
        3: (16, 36),
        4: (318, 1080),
    }
    graphs = {}
    for n, (exp_V, exp_E) in expected.items():
        verts, adj = build_Tn(n)
        V = len(verts)
        E = sum(len(a) for a in adj) // 2
        assert V == exp_V, f"T_{n}: expected V={exp_V}, got {V}"
        assert E == exp_E, f"T_{n}: expected E={exp_E}, got {E}"
        assert is_connected(adj), f"T_{n} is not connected"
        graphs[n] = (verts, adj)
        print(f"[OK] T_{n}: V={V}, E={E}, connected=True")

    # 2. Verify K_{3,3} subdivision in T_3^comm (and T_3)
    verts3, adj3 = graphs[3]
    idx3 = {v: i for i, v in enumerate(verts3)}
    omitted = {(0, 1, 2, 0, 1, 2), (0, 2, 1, 0, 2, 1)}
    comm_set = {i for i, v in enumerate(verts3) if v not in omitted}
    assert len(comm_set) == 14
    comm_E = sum(len(adj3[i] & comm_set) for i in comm_set) // 2
    assert comm_E == 30

    A_t3 = [idx3[(0, 0, 1, 2, 1, 2)], idx3[(0, 0, 2, 1, 2, 1)], idx3[(0, 1, 0, 1, 2, 2)]]
    B_t3 = [idx3[(0, 0, 1, 2, 2, 1)], idx3[(0, 1, 0, 2, 1, 2)], idx3[(0, 0, 2, 1, 1, 2)]]
    int1, int2 = idx3[(0, 0, 1, 1, 2, 2)], idx3[(0, 1, 1, 2, 0, 2)]
    paths_t3 = {(a, b): [a, b] for a in A_t3 for b in B_t3}
    paths_t3[(A_t3[2], B_t3[2])] = [A_t3[2], int1, int2, B_t3[2]]
    verify_k33_subdivision(lambda u, v: (u in comm_set and v in comm_set and v in adj3[u]), A_t3, B_t3, paths_t3)
    print("[OK] Explicit 8-vertex K_{3,3} subdivision verified inside T_3^comm (and T_3)")

    # 3. Verify 18-vertex K_{3,3} subdivision in W_3 and embedded in T_n for n = 4..10
    A_w3 = [(0, 1, 0, 2, 1, 2), (0, 1, 2, 0, 1, 2), (0, 1, 2, 0, 2, 1)]
    B_w3 = [(0, 1, 2, 1, 0, 2), (0, 2, 1, 0, 1, 2), (1, 0, 2, 0, 1, 2)]
    paths_w3 = {
        (A_w3[0], B_w3[0]): [A_w3[0], (0, 1, 0, 1, 2, 2), (0, 1, 1, 0, 2, 2), (0, 1, 1, 2, 0, 2), B_w3[0]],
        (A_w3[0], B_w3[1]): [A_w3[0], (0, 0, 1, 2, 1, 2), (0, 0, 2, 1, 1, 2), (0, 2, 0, 1, 1, 2), B_w3[1]],
        (A_w3[0], B_w3[2]): [A_w3[0], (1, 0, 0, 2, 1, 2), B_w3[2]],
        (A_w3[1], B_w3[0]): [A_w3[1], B_w3[0]],
        (A_w3[1], B_w3[1]): [A_w3[1], B_w3[1]],
        (A_w3[1], B_w3[2]): [A_w3[1], B_w3[2]],
        (A_w3[2], B_w3[0]): [A_w3[2], (0, 1, 2, 2, 0, 1), (0, 1, 2, 2, 1, 0), (0, 1, 2, 1, 2, 0), B_w3[0]],
        (A_w3[2], B_w3[1]): [A_w3[2], (0, 2, 1, 0, 2, 1), B_w3[1]],
        (A_w3[2], B_w3[2]): [A_w3[2], (1, 0, 2, 0, 2, 1), B_w3[2]],
    }
    for n in range(4, 11):
        tail = tuple(c for c in range(3, n) for _ in range(2))
        emb = lambda w: canonical_rotation(w + tail)
        A_n = [emb(w) for w in A_w3]
        B_n = [emb(w) for w in B_w3]
        paths_n = {(emb(a), emb(b)): [emb(w) for w in P] for (a, b), P in paths_w3.items()}
        verify_k33_subdivision(lambda u, v: v in neighbors_of_word(u), A_n, B_n, paths_n)
    print("[OK] Explicit 18-vertex K_{3,3} subdivision verified in T_n for n = 4..10")

    # 4. Verify Eulerian odd-degree witnesses for n = 1..10
    assert len(neighbors_of_word((0, 0))) == 0
    assert len(neighbors_of_word((0, 0, 1, 1))) == 1
    for n in range(3, 11):
        canon = tuple(c for c in range(n) for _ in range(2))
        assert len(neighbors_of_word(canon)) == n
        if n >= 4:
            vB = (0, 1, 0, 2, 1, 2) + tuple(c for c in range(3, n) for _ in range(2))
            assert len(neighbors_of_word(vB)) == n + 3
    print("[OK] Exact degree witnesses verified: deg(canon_n) = n (n>=3), deg(vB_n) = n+3 (n>=4)")

    # 5. Verify T_3 Hamiltonian cycle and T_3^comm unbalanced (8, 6) bipartition
    ham3 = [0, 1, 2, 4, 3, 10, 9, 8, 5, 14, 12, 11, 13, 15, 7, 6]
    assert len(ham3) == 16 and len(set(ham3)) == 16
    for i in range(16):
        assert ham3[(i + 1) % 16] in adj3[ham3[i]]
    print("[OK] Explicit 16-vertex Hamiltonian cycle in T_3 verified")

    bip = {0, 2, 3, 5, 7, 9, 12, 13}
    for u in range(16):
        for v in adj3[u]:
            assert (u in bip) != (v in bip)
    comm_false = [i for i in comm_set if i in bip]
    comm_true = [i for i in comm_set if i not in bip]
    assert len(comm_false) == 8 and len(comm_true) == 6
    print("[OK] T_3^comm unbalanced (8, 6) bipartition verified (no Hamiltonian path or cycle)")

    # 6. Verify T_3 degree obstruction (min deg 3, max deg 6)
    degs3 = [len(adj3[i]) for i in range(16)]
    assert min(degs3) == 3 and max(degs3) == 6
    print("[OK] T_3 polytope degree obstruction verified: min_deg = 3, max_deg = 6")

    print("\nALL VERIFICATIONS PASSED!")


if __name__ == "__main__":
    main()
