# EFX for Indivisible Goods in Lean 4

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24852984.svg)](https://doi.org/10.5281/zenodo.24852984)

A self-contained, **zero-`sorry`**, **zero-`native_decide`** Lean 4 (`v4.36.0` + Mathlib `v4.36.0`) formalization library for **Envy-Freeness up to Any Good (`EFX₀` / `EFX`)** in discrete fair division — comprising **11 Lean files (32,356 LOC)** using strictly targeted Mathlib submodule imports throughout (`zero` blanket `import Mathlib`).

Every headline theorem (**178 audited declarations** across all library modules) is verified in [`EfxGoods/Audit.lean`](EfxGoods/Audit.lean) and depends **only** on Lean's three standard axioms:
```
[propext, Classical.choice, Quot.sound]
```

## Mathematical Overview

Given a finite set of agents $N$ ($|N| = n$) and indivisible goods $M$ ($|M| = m$) with nonnegative valuations $v_i$, a partial allocation $A = (A_1, \dots, A_n)$ (pairwise disjoint bundles, unallocated pool $P = M \setminus \bigcup_i A_i$) is:

- **Strong EFX (`IsEFX0`)** if for all $i, j \in N$ and every $g \in A_j$, $v_i(A_j \setminus \{g\}) \le v_i(A_i)$;
- **Standard EFX (`IsEFX`)** if the same inequality holds for every $g \in A_j$ with strictly positive marginal value $v_i(A_j \setminus \{g\}) < v_i(A_j)$;
- **$\alpha$-EFX₀ (`IsAlphaEFX0`)** if $\alpha \cdot v_i(A_j \setminus \{g\}) \le v_i(A_i)$ for all $i, j$ and $g \in A_j$.

Whether a complete exact `EFX₀` allocation always exists for **$n \ge 4$ additive agents** remains the central open problem of discrete fair division (and beating Amanatidis–Markakis–Ntokos's $(\sqrt{5}-1)/2 \approx 0.618$ multiplicative approximation for arbitrary $n$ likewise remains open). This library combines:

1. A comprehensive Lean 4 formalization of classical and 2024–2026 landmarks (Lipton–Markakis–Mossel–Saberi envy-cycle elimination, Plaut–Roughgarden, Chaudhury–Garg–Mehlhorn / Akrami et al. $n = 3$ exact EFX, Amanatidis–Markakis–Ntokos $0.618$-EFX, Markakis–Santorinaios, Chaudhury–Kavitha–Mehlhorn–Sgouritsa & Berger–Cohen–Feldman–Fiat charity, Mahara $m \le n + 3$ & $k = 2$ types, Ashuri–Gkatzelis–Sgouritsa $n = 4$ exact `EF2X₀`, Ghosal et al. AAAI 2025 $k$-type charity, Akrami–Mackenzie–Mehlhorn Apr 2026 submodular non-existence, Sivashankar Jul 2026 $R(d) < ed$, and Filos-Ratsikas–Kalantzis–Wang Nov 2026 $2/3$-EFX₀ for $n \le 8$ & $3/4$-EF2X₀ for all $n$);
2. Original theorems pushing beyond the 2026 literature (improved rainbow path degree $H(\ell) \le \ell^2 - 4\ell + 7$ beating $\ell^2 - 3\ell + 3$ for $\ell \ge 5$, bipartition inequality yielding pure analytic $H(4)=7, R(3)=3, R(4)\le 5$, log-free sublinear charity $2\sqrt{eq/\varepsilon} + e$, new infinite exact classes `AllButOneIDO` + 1 arbitrary monotone and `TwoOppositeOrderings`, personalized $r$-bounded-ratio $\alpha$-EFX₀ strictly beating $(\sqrt{5}-1)/2$ for every finite $r$, distinct Top-$k$ $\frac{k+1}{k+2}$-EFX₀, general-$n$ `G3PA+` $2/3$-EFX₀ extensions, and top-good peeling $m \le 2n+3$ / $n=4, m \le 11$); and
3. Kernel-verified counterexamples certifying the sharp boundaries between additive, cancelable, submodular, and subadditive valuations, as well as the failure of naive MNW, IDO-alignment, Round-Robin, envy-cycle, and 1-charity completion strategies.

## Headline Results

| Theorem | Mathematical Statement | Provenance | Module |
|---|---|---|---|
| `exists_complete_isEFX0_three_agents_mmsFeasible`, `_additive` | **3-Agent Exact `EFX₀`**: 2 arbitrary monotone + 1 monotone MMS-feasible (in particular cancelable or additive) agent admit complete `EFX₀` | CGM (2020) / Akrami et al. (2023) | [`ThreeAgents.lean`](EfxGoods/ThreeAgents.lean) |
| `exists_complete_isEF2X0_four_cancelable`, `_additive` | **4-Agent Exact `EF2X₀`**: 1 arbitrary monotone + 3 cancelable (or 4 additive) agents admit complete `EF2X₀` | Ashuri–Gkatzelis–Sgouritsa (`arXiv:2412.00254`) | [`FourAgents.lean`](EfxGoods/FourAgents.lean) |
| `exists_complete_isEFX0_allButOneIDO`, `_twoOppositeOrderings`, `exists_complete_isEFX_restrictedAdditive` | **Infinite Exact Subclasses (all $n, m$)**: $(n-1)$ cancelable IDO + 1 arbitrary monotone (`EFX₀`); two-opposite-orderings cancelable (`EFX₀`, yielding two good types); $(n-1)$ Pos-IDO / restricted additive (`EFX`) | **Original** | [`FourAgents.lean`](EfxGoods/FourAgents.lean) |
| `rainbowPathDegree_le_quad_improved`, `rainbow_bipartition_ineq`, `rainbowCycleNumber_four_le_five`, `rainbowPathDegree_le_of_universalPermSeq` | **Rainbow Cycle & Path Breakthroughs**: $H(\ell) \le L(\ell-1)$ bridge; $H(\ell) \le \ell^2 - 4\ell + 7$ ($\ell \ge 4$, $H(5) \le 12 < 13$, beating $\ell^2 - 3\ell + 3$ for $\ell \ge 5$); bipartition bound $b H(a+1) + a H(b+1) \le abd$ giving pure analytic $H(4)=7, R(3)=3, R(4)\le 5$ | **Original** | [`Charity.lean`](EfxGoods/Charity.lean) |
| `rainbowCycleNumber_lt_exp_mul`, `exists_approx_efx0_fewTypes_sublinear_charity`, `exists_efx0_charity_n_sub_two` | Sivashankar (Jul 2026) $R(d) < e d$; log-free sublinear $(1-\varepsilon)$-`EFX₀` charity $\le 2\sqrt{eq/\varepsilon}+e$ (+ `NoPoolEnvy`); CKMS $n-1$ & BCFF/Mahara $n-2$ exact `EFX₀` charity ($1$ for $n=4$) | CKMS / BCFF / Sivashankar (2026) + **Original** | [`Charity.lean`](EfxGoods/Charity.lean) |
| `exists_complete_phi_sub_one_EFX0`, `exists_complete_two_thirds_EFX0_eight_agents`, `exists_complete_efkx_approx` | AMN20 general-$n$ $(\sqrt{5}-1)/2$-`EFX₀` + `EF1`; FKW (Nov 2026) $2/3$-`EFX₀` for $n \le 8$ and $\frac{k+1}{k+2}$-`EFkX₀` ($3/4$-`EF2X₀`) for all $n$; AFS multigraph $2/3$-`EFX₀` | AMN (2020) / AFS (2024) / FKW (Nov 2026) | [`ApproxEFX.lean`](EfxGoods/ApproxEFX.lean) |
| `exists_complete_draft_and_eliminate_boundedRatio`, `exists_complete_distinctTopK_EFX0`, `g3pa_complete_of_unique_source_one_size2` | **New `α`-EFX₀ Bounds (all $n, m$)**: personalized $r$-bounded-ratio ($3/4$ for $r \le 3$, $2/3$ for $r \le 9$, $> (\sqrt{5}-1)/2$ for every finite $r$); distinct Top-$k$ $\frac{k+1}{k+2}$-`EFX₀` + `EF1`; general-$n$ `G3PA+` $2/3$-`EFX₀` extensions | **Original** | [`ApproxEFX.lean`](EfxGoods/ApproxEFX.lean) |
| `exists_complete_efx0_m_le_n_add_three_additive`, `exists_efx0_k_types_charity_k_sub_two_additive`, `m_eq_n_add_four_obstruction` | Complete exact `EFX₀` for all $n, m \le n + 3$; $k$ agent types with $\le k - 2$ charity (+ `NoPoolEnvy`); exact structural obstruction at $m = n + 4$ | Mahara (2021/2024) / Ghosal et al. (AAAI 2025) + extension | [`FewGoods.lean`](EfxGoods/FewGoods.lean) |
| `exists_complete_isEFX0_identical`, `_two_agents`, `_IDO`, `_bivalued`, `_isPO_lexicographic`, `_twoTypes`, `exists_complete_isEF1` | Classical exact pillars: `EF1` via envy cycles, identical `leximin++`, $n=2$ cut-and-choose, IDO, binary/bivalued $\{a,b\}$, lexicographic `EFX₀ + PO`, and 2 agent types | LMMS / PR / ABFRV / HSY / Mahara | [`Basic.lean`](EfxGoods/Basic.lean), [`Classical.lean`](EfxGoods/Classical.lean) |
| `minimal_counterexample_obstructions`, `exists_complete_isEFX0_of_topGoodMatching_card_le_two_mul_add_three`, `exists_complete_isEFX0_of_posVal_isEFX` | **17 simultaneous minimal-counterexample obstructions** ($n \ge 4, m \ge n + 4, m \ge 8, \ge 3$ types); top-good peeling $m \le 2n+3$ ($n=4, m \le 11$ extending `arXiv:2608.08590` Lemma L1); topology-free `PosVal EFX → NonnegVal EFX₀` transfer | Strengthened synthesis | [`Reductions.lean`](EfxGoods/Reductions.lean) |
| `ammSubmodVal_no_complete_isEFX`, `ammExtendedVal_no_complete_isEFX0`, `prZeroVal_no_isEFX0_and_isPO`, `mnwFailVal_no_isMNW_and_isEFX` | **Certified Counterexamples (zero `native_decide`)**: Akrami–Mackenzie–Mehlhorn (Apr 2026) 3-agent 8-good strictly monotone submodular non-existence (+ $n \ge 3, m \ge n+5$ padding & subadditive $891/1000$ barrier), `EFX₀ + PO` impossibility, positive MNW failing `EFX`, IDO/Round-Robin/ECE/1-charity barriers | AMM (2026) / PR (2018) + barriers | [`Counterexamples.lean`](EfxGoods/Counterexamples.lean) |

## Repository Structure

| File | LOC | Description |
|---|---:|---|
| [`EfxGoods.lean`](EfxGoods.lean) | 69 | Root umbrella module importing all 9 library modules |
| [`EfxGoods/Basic.lean`](EfxGoods/Basic.lean) | 1,427 | Valuations, `PartialAlloc`, `IsEFX0`/`IsEFX`/`IsAlphaEFX0`/`IsEFkX0`/`IsPO`/`IsMMS`, envy-cycle elimination, `EF1` |
| [`EfxGoods/Classical.lean`](EfxGoods/Classical.lean) | 2,597 | 6 classical exact `EFX₀` pillars (`leximin++`, $n=2$, IDO, bivalued, lexicographic + PO, 2 types) & `R ×ₗ ℕ` perturbation |
| [`EfxGoods/ThreeAgents.lean`](EfxGoods/ThreeAgents.lean) | 1,113 | Landmark 3-agent exact `EFX₀` theorem (2 monotone + 1 MMS-feasible / cancelable / additive) |
| [`EfxGoods/ApproxEFX.lean`](EfxGoods/ApproxEFX.lean) | 6,402 | `1/2`-EFX₀, AMN20 $(\sqrt{5}-1)/2$-EFX₀, bounded-ratio & Top-$k$, MS23, AFS, FKW Nov 2026 (`G3PA+`, $n \le 8$, `EFkX₀`) |
| [`EfxGoods/Charity.lean`](EfxGoods/Charity.lean) | 7,851 | CKMS $n-1$, BCFF $n-2$, Sivashankar $R(d) < ed$, original $H(\ell) \le \ell^2-4\ell+7$ / $R(3)=3, R(4) \le 5$, log-free sublinear charity |
| [`EfxGoods/FewGoods.lean`](EfxGoods/FewGoods.lean) | 1,894 | Mahara $m \le n + 3$ complete `EFX₀`, $m = n + 4$ structural obstruction, AAAI 2025 $k$-type $\le k - 2$ charity |
| [`EfxGoods/FourAgents.lean`](EfxGoods/FourAgents.lean) | 7,048 | Ashuri–Gkatzelis–Sgouritsa $n = 4$ exact `EF2X₀`, `AllButOneIDO`, restricted additive, `TwoOppositeOrderings` / two good types |
| [`EfxGoods/Reductions.lean`](EfxGoods/Reductions.lean) | 1,481 | Top-good peeling ($m \le 2n+3$; $n=4, m \le 11$), singleton dominance, algebraic perturbation transfer, 17-obstruction master theorem |
| [`EfxGoods/Counterexamples.lean`](EfxGoods/Counterexamples.lean) | 2,195 | AMM Apr 2026 submodular/subadditive non-existence, `EFX₀ + PO` impossibility, MNW/IDO/RR/ECE/charity barriers |
| [`EfxGoods/Audit.lean`](EfxGoods/Audit.lean) | 279 | Type-ascription fidelity checks and `#print axioms` verification for all 178 audited declarations |
| **Total** | **32,356** | **11 Lean 4 files — 0 `sorry`, 0 `native_decide`, standard 3 axioms** |

## Building and Auditing

Requires Lean 4 (`v4.36.0`) and Mathlib (`v4.36.0`):

```bash
lake exe cache get
lake build
lake env lean EfxGoods/Audit.lean
```

## License

Licensed under the [Apache License 2.0](LICENSE).
