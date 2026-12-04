/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import EfxGoods.Basic
public import EfxGoods.Classical
public import EfxGoods.ThreeAgents
public import EfxGoods.ApproxEFX
public import EfxGoods.Charity
public import EfxGoods.FewGoods
public import EfxGoods.FourAgents
public import EfxGoods.Reductions
public import EfxGoods.Counterexamples

/-!
# EFX for Indivisible Goods — Lean 4 Formalization Library

A self-contained, zero-`sorry`, zero-`native_decide`, standard-3-axioms
(`[propext, Classical.choice, Quot.sound]`) Lean 4 (`v4.36.0` + Mathlib `v4.36.0`) formalization
library for **Envy-Freeness up to Any Good (`EFX₀` / `EFX`)** in discrete fair division, using
strictly targeted Mathlib submodule imports throughout.

## Main Components

- **Core Framework & Envy-Cycle Elimination (`EfxGoods.Basic`)**: polymorphic additive and general
  monotone valuation hierarchy, `PartialAlloc`, `IsEFX0` vs `IsEFX`, `IsAlphaEFX0`/`IsAlphaEFX`,
  `IsEF1`, `IsEFkX0`/`IsEF2X0`, `IsPO`, `IsMMS`, `NoPoolEnvy`, Lipton–Markakis–Mossel–Saberi
  (2004) envy-cycle elimination, and complete `EF1` existence.
- **Classical Exact `EFX₀` Pillars (`EfxGoods.Classical`)**: `n = 2` cut-and-choose (monotone),
  identical monotone (`leximin++`), identical-order (IDO) additive, binary & bivalued (`{a, b}`),
  lexicographic (`EFX₀ + PO`), and two types of agents (`k = 2`), plus exact infinitesimal
  non-degeneracy perturbation in `R ×ₗ ℕ`.
- **Landmark 3-Agent Theorem (`EfxGoods.ThreeAgents`)**: Chaudhury–Garg–Mehlhorn (2020) and
  Akrami et al. (2023) complete exact `IsEFX0` for 2 arbitrary monotone agents + 1 monotone
  MMS-feasible (in particular cancelable or additive) agent.
- **Multiplicative Approximate `EFX₀` (`EfxGoods.ApproxEFX`)**: Plaut–Roughgarden `1/2`-EFX₀,
  Amanatidis–Markakis–Ntokos (2020) `(√5 - 1)/2`-EFX₀ world record, Markakis–Santorinaios Top-`n`
  & Top-`kn`, Filos-Ratsikas–Kalantzis–Wang (Nov 2026) `((k+1)/(k+2))`-EFkX₀ / `3/4`-EF2X₀ for all
  `n` & `2/3`-EFX₀ for `n ≤ 8`, AFS multigraph `2/3`-EFX₀, plus original parameterized
  `r`-bounded-ratio (`3/4` for `r ≤ 3`, `2/3` for `r ≤ 9`, `> (√5 - 1)/2` for all finite `r`),
  distinct Top-`k` `((k+1)/(k+2))`-EFX₀, and general-`n` `G3PA+` `2/3`-EFX₀ extensions.
- **EFX with Charity & Rainbow Cycle Number (`EfxGoods.Charity`)**: CKMS `n - 1` & BCFF/Mahara
  `n - 2` exact `EFX₀` charity (`≤ 1` for `n = 4`), Sivashankar (July 2026) `R(d) < e·d`,
  sublinear `(1 - ε)`-EFX₀ charity `≤ 2√(eq/ε) + e` (removing the `√(log q)` factor), plus
  original rainbow-cycle breakthroughs: bipartition inequality, pure analytic `H(4) = 7` /
  `R(3) = 3` / `R(4) ≤ 5`, universal permutation supersequence bridge `H(ℓ) ≤ L(ℓ - 1)`, and
  improved upper bound `H(ℓ) ≤ ℓ² - 4ℓ + 7` (`H(5) ≤ 12 < 13`, beating `ℓ² - 3ℓ + 3` for `ℓ ≥ 5`).
- **Few-Goods & Bounded-Types Frontier (`EfxGoods.FewGoods`)**: Mahara complete exact `EFX₀` for
  all `n, m ≤ n + 3`, exact `m = n + 4` structural obstruction, and Ghosal et al. (AAAI 2025)
  `k`-type `≤ k - 2` charity + `NoPoolEnvy`.
- **4-Agent Frontier & New Infinite Exact Subclasses (`EfxGoods.FourAgents`)**: complete exact
  `IsEF2X0` for 4 agents (Ashuri–Gkatzelis–Sgouritsa, `arXiv:2412.00254`, 1 monotone + 3
  cancelable), plus original infinite exact classes: `(n - 1)` cancelable IDO + `1` arbitrary
  monotone (`IsEFX0`), `(n - 1)` Pos-IDO / restricted additive (`IsEFX`), and two-opposite-orderings
  (polarized 1D) cancelable monotone (`IsEFX0`, with two types of goods corollary).
- **Minimal Counterexample Reductions (`EfxGoods.Reductions`)**: top-good peeling (`m ≤ 2n + 3`
  distinct favorites; `n = 4, m ≤ 11` extending `arXiv:2608.08590` Lemma L1), singleton dominance,
  topology-free algebraic `PosVal EFX → NonnegVal EFX₀` transfer, and 17 simultaneous obstructions
  on any minimal counterexample (`4 ≤ n`, `n + 4 ≤ m`, `8 ≤ m`, `≥ 3` types).
- **Certified Counterexamples & Barriers (`EfxGoods.Counterexamples`)**: Akrami–Mackenzie–Mehlhorn
  et al. (2026, `arXiv:2604.18216`) 3-agent 8-good strictly monotone submodular non-existence &
  `n ≥ 3, m ≥ n + 5` padding + subadditive `891/1000` barrier, Plaut–Roughgarden `EFX₀ + PO`
  impossibility, positive MNW failing `EFX`, mixed-sign `EFX₀` non-existence, IDO reduction failure,
  Round-Robin & ECE trajectory barriers, and naive `n = 4` 1-charity completion barrier.

Run `lake env lean EfxGoods/Audit.lean` to verify `#print axioms` across all audited declarations.
-/
