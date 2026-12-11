# Structural Classification of Generalized Tantrix Graphs $T_n$ in Lean 4

[![Lean 4](https://img.shields.io/badge/Lean-4.36.0_(Init--only)-blue)](https://lean-lang.org/)
[![License: MIT](https://img.shields.io/badge/License-MIT-green.svg)](LICENSE)
[![unsolved-science PR #4812](https://img.shields.io/badge/unsolved--science-PR_%234812-brightgreen)](https://github.com/Okidoki9903/unsolved-science/pull/4812)
[![Verify Lean 4](https://github.com/sntntHb/tantrix-graphs-classification-lean4/actions/workflows/verify.yml/badge.svg)](https://github.com/sntntHb/tantrix-graphs-classification-lean4/actions/workflows/verify.yml)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25076078.svg)](https://doi.org/10.5281/zenodo.25076078)

Standalone pure Lean 4 (`v4.36.0`, `Init`-only, zero external imports, zero custom axioms) first-principles resolution of Connectivity, Planarity, Eulerianness, Polytope Obstructions, and Commercial Graph $T_3^{\mathrm{comm}}$ structure for the generalized rotation-quotiented Tantrix graphs $T_n$ ($n \ge 1$) from Heidi Burgiel and Mahmoud El-Hashash, *Open questions on Tantrix graphs*, *The Mathematical Gazette*, Vol. 101, No. 550, March 2017, pp. 83–89 (`FORM-21948`).

## Main Results

1. **Global Connectivity (`tantrix_connected`):** $T_n$ is connected for every $n \ge 1$ via weighted position-sum monotonicity into the canonical tile.
2. **Complete Planarity Classification (`tantrix_T1_unique`, `tantrix_T2_is_K2`, `tantrix_has_K33_for_all_ge3`):** $T_n$ is planar if and only if $n \le 2$ ($T_1 \cong K_1$, $T_2 \cong K_2$). For every $n \ge 3$, $T_n$ contains an explicit $K_{3,3}$ subdivision (8-vertex for $n = 3$, 18-vertex for all $n \ge 4$), ruling out any $T_n$ as a 3-polytope 1-skeleton by Steinitz's Theorem.
3. **Complete Eulerian Classification (`tantrix_eulerian_iff`):** All vertex degrees of $T_n$ are even if and only if $n = 1$, via explicit odd-degree witnesses $\deg = 1$ ($n = 2$), $\deg = n$ (odd $n \ge 3$), and $\deg = n + 3$ (even $n \ge 4$).
4. **Full $T_3$ vs. Commercial $T_3^{\mathrm{comm}}$ (`T3_hamiltonian`, `T3_comm_K33`, `T3_comm_no_hamiltonian_path`, `T3_comm_no_hamiltonian_cycle`, `T3_polytope_degree_obstruction`):** Full $T_3$ ($|V| = 16, |E| = 36$) is Hamiltonian and ruled out as a $d$-polytope 1-skeleton for every $d \ge 0$ (min degree 3, max degree 6, non-planar), whereas the 14-vertex commercial graph $T_3^{\mathrm{comm}}$ is non-planar and has **no Hamiltonian path and no Hamiltonian cycle** via its unbalanced $(8, 6)$ bipartition.

*Scope note:* Completely disjoint from open PR `#2938` on `Okidoki9903/unsolved-science` (which addresses bipartiteness of rotation-quotiented Tantrix graphs).

## Files

- [`TantrixGraphs.lean`](TantrixGraphs.lean) — 2,648-line standalone pure Lean 4 (`Init`-only) formalization (all 10 main theorems audited to `[propext, Classical.choice, Quot.sound]` / `[propext, Quot.sound]`).
- [`verify_all.py`](verify_all.py) — portable stdlib-only verifier checking $T_1$ through $T_4$, $K_{3,3}$ subdivisions ($n = 3..10$), exact degree witnesses ($n = 1..10$), the $T_3$ 16-cycle, and the $(8, 6)$ bipartition of $T_3^{\mathrm{comm}}$.
- [`REPORT.md`](REPORT.md) — full literature audit (through Dec 2026), proof overview, and axiom audit.

## Verification

```bash
lean TantrixGraphs.lean
python3 verify_all.py
```
