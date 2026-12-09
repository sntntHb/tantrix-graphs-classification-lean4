# FORM-21948: Structural Classification of Generalized Tantrix Graphs $T_n$

**Source:** Heidi Burgiel & Mahmoud El-Hashash, *"Open questions on Tantrix graphs"*, *The Mathematical Gazette*, Vol. 101, No. 550 (March 2017), pp. 83–89 (and companion presentation *"Tantrix Tiles — A Family of Unsatisfying Graphs"*).

**Status:** `SOLVED_PART` — Complete resolution of Connectivity, Planarity, Eulerianness, 3-Polytope & $T_3$ Polytope Obstructions, and Commercial Tantrix Graph $T_3^{\mathrm{comm}}$ structure for the entire infinite family $T_n$ ($n \ge 1$), strictly disjoint from open PR `#2938` on bipartiteness.

---

## 1. Literature Audit (2017 – December 2026)

- **Primary source:** Burgiel & El-Hashash (2017) define the rotation-quotiented Tantrix graph $T_n$ whose vertices are cyclic rotation classes of $2n$-gonal tiles imprinted with $n$ distinct colored paths (each color appearing on exactly two sides), with edges joining distinct tiles differing by a single cyclic adjacent transposition. They pose open questions on:
  1. Order, size, and degrees;
  2. Connectivity;
  3. Eulerian circuits ("Which Tantrix graphs are Eulerian?");
  4. Hamiltonian cycles ("Which Tantrix graphs are Hamiltonian?");
  5. Bipartiteness (**excluded here** — targeted by open PR `#2938`);
  6. Planarity ("Which Tantrix graphs are planar?");
  7. Polytope realizations ("Tantrix-topes": "Is there a family of Tantrix graphs which form the edge graphs of a family of polytopes?");
  8. Commercial game restriction ("What can be said about graphs restricted solely to the physical tile set present in the commercial Tantrix game?").
- **2017–2026 follow-up audit:** Literature search through December 2026 found no published papers resolving the above structural classifications for the generalized infinite family $T_n$ ($n \ge 1$) or for $T_3^{\mathrm{comm}}$ (separate computer-science literature studies the NP-completeness of the *Tantrix Rotation Puzzle Problem* on hexagonal grids, which is unrelated to Burgiel & El-Hashash's Tantrix graphs).

---

## 2. Main Theorems Formalized from First Principles

All definitions (`ValidWord`, `TWord`, `RotEquiv`, `Tile`, `TantrixAdj`, `Reachable`, `K33Subdivision`, `HasDegree`, `AllDegreesEven`, `IsHamiltonianPath`, `IsHamiltonianCycle`, `CommTile3`, `CommAdj3`) and proofs are constructed from first principles in standalone pure Lean 4 (`v4.36.0`, `Init`-only, zero external imports, zero custom axioms) in `TantrixGraphs.lean`.

### Theorem 1 — Global Connectivity (`TantrixGraphs.tantrix_connected`)

For every $n \ge 1$, the Tantrix graph $T_n$ is **connected**.

- *Proof:* Define the weighted position sum $W(f) = \sum_{i=0}^{2n-1} i \cdot f(i) \le 4n^3$. Any non-monotone valid word has an interior adjacent inversion $(p, p+1)$ whose swap strictly increases $W(f)$, terminating at the unique sorted canonical word $w_{\mathrm{canon}} = (0, 0, 1, 1, \dots, n-1, n-1)$.

### Theorem 2 — Complete Planarity Classification (`tantrix_T1_unique`, `tantrix_T2_is_K2`, `tantrix_has_K33_for_all_ge3`)

For every $n \ge 1$, $T_n$ is planar **if and only if** $n \le 2$:

- Case $n = 1$: $T_1 \cong K_1$ (1 vertex, 0 edges; trivially planar).
- Case $n = 2$: $T_2 \cong K_2$ (2 adjacent vertices `[0011]` and `[0101]`; trivially planar).
- Case $n = 3$: $T_3$ contains an explicit 8-vertex $K_{3,3}$ topological minor (subdivision): 6 branch vertices + 2 internal vertices, lying entirely inside $T_3^{\mathrm{comm}} \subset T_3$.
- Case $n \ge 4$: Every $T_n$ ($n \ge 4$) contains an explicit 18-vertex $K_{3,3}$ topological minor (subdivision), obtained via the injective graph homomorphism $\Phi_n : W_3 \hookrightarrow T_n$ appending the canonical tail $(3, 3, 4, 4, \dots, n-1, n-1)$ to fixed-orientation 6-letter words under interior adjacent swaps $p \in \{0,1,2,3,4\}$. Injectivity follows from the unique-anchor lemma on color `3` at positions $\{6, 7\}$ for $2n \ge 8$.
- **Corollary (3-Polytope Obstruction):** By Steinitz's Theorem, no $T_n$ ($n \ge 1$) is the 1-skeleton of a 3-dimensional convex polytope (for $n \le 2$, $|V| \le 2 < 4$; for $n \ge 3$, $T_n$ contains a $K_{3,3}$ subdivision).

### Theorem 3 — Complete Eulerian Classification (`TantrixGraphs.tantrix_eulerian_iff`)

For every $n \ge 1$, $T_n$ is Eulerian (every vertex has even degree) **if and only if** $n = 1$:

- Case $n = 1$: Unique vertex has degree $0$ (even).
- Case $n = 2$: Canonical tile `[0011]` has exact degree $1$ (odd).
- Odd $n \ge 3$: Canonical tile `[0, 0, 1, 1, ..., n-1, n-1]` has exact degree $n$ (odd), proved via the rotation-invariant `ColorAdj` predicate distinguishing all $n$ odd-index swaps.
- Even $n \ge 4$: Tile $v_B(n) = [0, 1, 0, 2, 1, 2, 3, 3, 4, 4, \dots, n-1, n-1]$ has exact degree $n + 3$ (odd), proved via `ColorAdj` on colors $c \ge 3$, the `3,3`-anchor injectivity lemma on the 5 prefix swaps, and the rotation-invariant `ColorTrapped` predicate separating the $n = 4$ boundary swaps $p = 5$ and $p = 7$.

### Theorem 4 — Commercial Tantrix Graph $T_3^{\mathrm{comm}}$ (14 vertices) vs. Full $T_3$ (16 vertices)

- **Full $T_3$ (`T3_hamiltonian`, `T3_polytope_degree_obstruction`):** Exact order $|V(T_3)| = 16$ (`t3Tile_inj` + `t3Tile_surj`), $|E(T_3)| = 36$, **IS Hamiltonian** (explicit verified 16-cycle), is non-planar, is non-Eulerian, and has a vertex of exact degree $3$ (`BBRRYY`) and a vertex with $6$ distinct neighbors (`BRBYRY`). Combined with non-planarity, Steinitz's and Balinski's theorems rule out $T_3$ as the 1-skeleton of any convex $d$-polytope for any $d \ge 0$.
- **Commercial $T_3^{\mathrm{comm}}$ (`T3_comm_K33`, `T3_comm_no_hamiltonian_path`, `T3_comm_no_hamiltonian_cycle`):** Omitting the two 3-straight-line tiles `BRYBRY` and `BYRBYR` leaves 14 vertices and 30 edges. $T_3^{\mathrm{comm}}$ is **non-planar** (contains the 8-vertex $K_{3,3}$ subdivision), non-Eulerian, and has **NO Hamiltonian path and NO Hamiltonian cycle**, proved from first principles via the explicit unbalanced $(8, 6)$ 2-coloring of $T_3^{\mathrm{comm}}$ and the alternating-path parity bound $|\mathrm{false}| \le |\mathrm{true}| + 1$.

---

## 3. Verification & Axiom Audit

- **Lean 4 file:** `TantrixGraphs.lean` (2,648 lines, pure `Init`-only, zero external imports, zero warnings, exit code `0`).
- **`#print axioms` output (all 10 main theorems):**
  - `TantrixGraphs.tantrix_connected`: `[propext, Classical.choice, Quot.sound]`
  - `TantrixGraphs.tantrix_T1_unique`: `[propext, Quot.sound]`
  - `TantrixGraphs.tantrix_T2_is_K2`: `[propext, Quot.sound]`
  - `TantrixGraphs.tantrix_has_K33_for_all_ge3`: `[propext, Classical.choice, Quot.sound]`
  - `TantrixGraphs.tantrix_eulerian_iff`: `[propext, Classical.choice, Quot.sound]`
  - `TantrixGraphs.T3_hamiltonian`: `[propext, Classical.choice, Quot.sound]`
  - `TantrixGraphs.T3_comm_K33`: `[propext, Classical.choice, Quot.sound]`
  - `TantrixGraphs.T3_comm_no_hamiltonian_path`: `[propext, Classical.choice, Quot.sound]`
  - `TantrixGraphs.T3_comm_no_hamiltonian_cycle`: `[propext, Classical.choice, Quot.sound]`
  - `TantrixGraphs.T3_polytope_degree_obstruction`: `[propext, Classical.choice, Quot.sound]`
- **Independent Python verifier:** `verify_all.py` (stdlib-only, exit code `0`) independently verifies $T_1$ through $T_4$, all $K_{3,3}$ subdivisions for $n = 3..10$, all exact degree witnesses for $n = 1..10$, the 16-cycle in $T_3$, and the unbalanced $(8, 6)$ bipartition of $T_3^{\mathrm{comm}}$.

---

## 4. Remaining Open Questions (Not Claimed Here)

- General Hamiltonicity of $T_n$ for $n \ge 4$ (Burgiel & El-Hashash conjecture that most $T_n$ are Hamiltonian; proved here for $n = 3$, disproved for $T_3^{\mathrm{comm}}$).
- Higher-dimensional ($d \ge 4$) polytope realizability of $T_n$ for $n \ge 4$ (3-polytope realizability is completely ruled out for all $n \ge 1$; all dimensions $d \ge 0$ are ruled out for $T_3$).
- Bipartiteness of $T_n$ for arbitrary $n$ (explicitly excluded due to open PR `#2938`).
- Over/under-crossing and oriented-path variations.
