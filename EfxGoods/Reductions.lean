module

public import EfxGoods.Basic
public import EfxGoods.Classical
public import EfxGoods.ThreeAgents
public import EfxGoods.FourAgents
public import EfxGoods.FewGoods
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Card
public import Mathlib.Tactic.FinCases

/-!
# Structural Reductions, Perturbation Transfer, and Minimal Counterexample Obstructions for Goods EFX

This module establishes the core structural reductions for exact additive `EFX0` and `EFX`,
an algebraic (topology-free) perturbation transfer from strictly positive `IsEFX` to general
nonnegative `IsEFX0`, and the **Master Minimal Counterexample Obstruction Theorem**.

## Main Results

1. **Invariance (`Section 1`)**:
   - `exists_complete_isEFX0_of_equiv`, `exists_complete_isEFX_of_equiv`: invariance under
     relabeling of agents and goods.
   - `isEFX0_positive_scaling`, `isEFX_positive_scaling`: invariance under per-agent positive
     multiplicative scaling.
2. **Top-Good Peeling Reduction & `m ≤ 2n + 3` Distinct-Favorites Theorem (`Section 2`)**:
   - `exists_complete_isEFX0_of_card_le_add_one`: direct complete exact `IsEFX0` whenever
     `m ≤ n + 1` (for arbitrary monotone valuations, via greedy picking + envy-cycle elimination).
   - `exists_complete_isEFX0_of_topGoodMatching`: if every agent has a distinct favorite good
     (`π : ι ↪ γ`), exact `IsEFX0` reduces from `M` to `M \ range(π)`.
   - `exists_complete_isEFX0_of_topGoodMatching_card_le_two_mul_add_three`: combining top-good
     peeling with Mahara's `m ≤ n + 3` theorem (`EfxGoods.FewGoods`), for ALL `n ≥ 1` and ALL
     `m ≤ 2n + 3` with `n` distinct favorites, complete exact `IsEFX0` exists — giving
     `n = 4, m ≤ 11` with 4 distinct favorites (`exists_complete_isEFX0_four_of_card_le_eleven_distinctFavorites`),
     strictly pushing beyond Lemma L1 of Alkassar–Fouz–Mehlhorn (`arXiv:2608.08590`, `n = 4, m ≤ 9`).
3. **Singleton Dominance Reduction & Unconditional `n = 4` Exact `EFX0` (`Section 3`)**:
   - `exists_complete_isEFX0_of_singletonDominance`: if some agent `i₀` has a good `g₀` with
     `∀ h ≠ g₀, v_{i₀}((M \ {g₀}) \ {h}) ≤ v_{i₀}(g₀)`, then `(n, m)` reduces to `(n - 1, m - 1)`.
   - Corollaries for half-total goods (`2 v_i(g₀) ≥ v_i(M)`), support size `≤ 2` (`IsEFX0`),
     support size `≤ 3` (`IsEFX`), and **unconditional `n = 4` exact `IsEFX0`/`IsEFX`** via
     3-agent `EFX0` (`EfxGoods.ThreeAgents`).
4. **Zero-Good Deletion, Zero-Agent Deletion, & Zero-Padding Monotonicity (`Section 4`)**:
   - `exists_complete_isEFX0_of_universalZeroGood`, `exists_complete_isEFX0_of_zeroAgent`,
     `exists_complete_isEFX0_zeroPadding`.
5. **Algebraic Perturbation Transfer (`Section 5`)**:
   - `exists_complete_isEFX0_of_posVal_isEFX`: over any linearly ordered field `R`, if every
     strictly positive additive profile on `(ι, γ)` admits complete `IsEFX`, then every nonnegative
     additive profile on `(ι, γ)` admits complete `IsEFX0` (via `ε = Δ / (2 (|γ| + 1))`, requiring
     zero topology or analysis).
6. **Master Minimal Counterexample Obstruction Theorem (`Section 6`)**:
   - `minimal_counterexample_obstructions`: any minimal counterexample `(n, m, v)` to complete
     additive `IsEFX0` must simultaneously satisfy 17 structural and algebraic obstructions
     (`n ≥ 4`, `m ≥ n + 4`, `m ≥ 8`, no universal zero good, no zero agent, no singleton-dominant
     good, no half-total good, `|supp(v_i)| ≥ 3`, no injective favorite matching, non-IDO,
     non-all-but-one IDO, non-two-opposite-orderings, non-two-good-types, non-bivalued,
     non-lexicographic, `¬ IsTwoTypeVal v`, and `k ≥ 3` valuation types) while still admitting
     exact `EF2X0` at `n = 4`.
7. **Consistency Witness (`Section 7`)**:
   - Concrete 4-agent, 8-good profile jointly satisfying all structural necessary conditions.
-/

@[expose] public section

namespace EfxGoods

open scoped BigOperators

/-! ## Section 1: Relabeling & Positive Scaling Invariance -/

section Invariance

variable {ι₁ ι₂ γ₁ γ₂ R : Type*}

/-- Transfer a complete `IsEFX0` allocation along equivalences of agents and goods. -/
theorem exists_complete_isEFX0_of_equiv [Fintype ι₁] [Fintype ι₂] [Fintype γ₁] [Fintype γ₂]
    [DecidableEq γ₁] [DecidableEq γ₂] [Preorder R]
    (eι : ι₁ ≃ ι₂) (eγ : γ₁ ≃ γ₂)
    {val₁ : ι₁ → Finset γ₁ → R} {val₂ : ι₂ → Finset γ₂ → R}
    (hcompat : ∀ (i : ι₁) (S : Finset γ₁), val₁ i S = val₂ (eι i) (S.map eγ.toEmbedding))
    (hex : ∃ A : PartialAlloc ι₁ γ₁, A.IsComplete ∧ IsEFX0 val₁ A) :
    ∃ B : PartialAlloc ι₂ γ₂, B.IsComplete ∧ IsEFX0 val₂ B := by
  obtain ⟨A, hcomp, hefx⟩ := hex
  let B : PartialAlloc ι₂ γ₂ :=
    { bundle := fun i₂ => (A.bundle (eι.symm i₂)).map eγ.toEmbedding
      pairwise_disjoint := fun i₂ j₂ hij => by
        dsimp only
        rw [Finset.disjoint_left]
        intro g hg₁ hg₂
        obtain ⟨x₁, hx₁, rfl⟩ := Finset.mem_map.mp hg₁
        obtain ⟨x₂, hx₂, hxEq⟩ := Finset.mem_map.mp hg₂
        have hxx : x₂ = x₁ := eγ.injective hxEq
        subst hxx
        exact Finset.disjoint_left.mp
          (A.pairwise_disjoint (fun h => hij (eι.symm.injective h))) hx₁ hx₂ }
  refine ⟨B, ?_, ?_⟩
  · rw [PartialAlloc.isComplete_iff]
    intro g₂
    obtain ⟨i₁, hi₁⟩ := (A.isComplete_iff).mp hcomp (eγ.symm g₂)
    refine ⟨eι i₁, ?_⟩
    simp only [B, Equiv.symm_apply_apply, Finset.mem_map, Equiv.toEmbedding_apply]
    exact ⟨eγ.symm g₂, hi₁, eγ.apply_symm_apply g₂⟩
  · intro i₂ j₂ g₂ hg₂
    obtain ⟨g₁, hg₁, rfl⟩ := Finset.mem_map.mp hg₂
    have h1 := hefx (eι.symm i₂) (eι.symm j₂) g₁ hg₁
    have hmap : ((A.bundle (eι.symm j₂)) \ {g₁}).map eγ.toEmbedding =
        (A.bundle (eι.symm j₂)).map eγ.toEmbedding \ {eγ g₁} := by
      ext z
      simp only [Finset.mem_map, Finset.mem_sdiff, Finset.mem_singleton, Equiv.toEmbedding_apply]
      constructor
      · rintro ⟨x, ⟨hx, hxg⟩, rfl⟩
        exact ⟨⟨x, hx, rfl⟩, fun h => hxg (eγ.injective h)⟩
      · rintro ⟨⟨x, hx, rfl⟩, hxg⟩
        exact ⟨x, ⟨hx, fun h => hxg (congrArg eγ h)⟩, rfl⟩
    have hleft := hcompat (eι.symm i₂) (A.bundle (eι.symm j₂) \ {g₁})
    have hright := hcompat (eι.symm i₂) (A.bundle (eι.symm i₂))
    simp only [Equiv.apply_symm_apply] at hleft hright
    rw [hleft, hright, hmap] at h1
    exact h1

/-- Additive specialization of `exists_complete_isEFX0_of_equiv`. -/
theorem exists_complete_isEFX0_additive_of_equiv [Fintype ι₁] [Fintype ι₂] [Fintype γ₁] [Fintype γ₂]
    [DecidableEq γ₁] [DecidableEq γ₂] [AddCommMonoid R] [Preorder R]
    (eι : ι₁ ≃ ι₂) (eγ : γ₁ ≃ γ₂)
    {v : ι₂ → γ₂ → R}
    (hex : ∃ A : PartialAlloc ι₁ γ₁, A.IsComplete ∧ IsEFX0 (bundleVal (fun i g => v (eι i) (eγ g))) A) :
    ∃ B : PartialAlloc ι₂ γ₂, B.IsComplete ∧ IsEFX0 (bundleVal v) B :=
  exists_complete_isEFX0_of_equiv eι eγ
    (fun i S => by
      simp only [bundleVal, Finset.sum_map, Equiv.toEmbedding_apply])
    hex

/-- Transfer a complete `IsEFX` allocation along equivalences of agents and goods. -/
theorem exists_complete_isEFX_of_equiv [Fintype ι₁] [Fintype ι₂] [Fintype γ₁] [Fintype γ₂]
    [DecidableEq γ₁] [DecidableEq γ₂] [Preorder R]
    (eι : ι₁ ≃ ι₂) (eγ : γ₁ ≃ γ₂)
    {val₁ : ι₁ → Finset γ₁ → R} {val₂ : ι₂ → Finset γ₂ → R}
    (hcompat : ∀ (i : ι₁) (S : Finset γ₁), val₁ i S = val₂ (eι i) (S.map eγ.toEmbedding))
    (hex : ∃ A : PartialAlloc ι₁ γ₁, A.IsComplete ∧ IsEFX val₁ A) :
    ∃ B : PartialAlloc ι₂ γ₂, B.IsComplete ∧ IsEFX val₂ B := by
  obtain ⟨A, hcomp, hefx⟩ := hex
  let B : PartialAlloc ι₂ γ₂ :=
    { bundle := fun i₂ => (A.bundle (eι.symm i₂)).map eγ.toEmbedding
      pairwise_disjoint := fun i₂ j₂ hij => by
        dsimp only
        rw [Finset.disjoint_left]
        intro g hg₁ hg₂
        obtain ⟨x₁, hx₁, rfl⟩ := Finset.mem_map.mp hg₁
        obtain ⟨x₂, hx₂, hxEq⟩ := Finset.mem_map.mp hg₂
        have hxx : x₂ = x₁ := eγ.injective hxEq
        subst hxx
        exact Finset.disjoint_left.mp
          (A.pairwise_disjoint (fun h => hij (eι.symm.injective h))) hx₁ hx₂ }
  refine ⟨B, ?_, ?_⟩
  · rw [PartialAlloc.isComplete_iff]
    intro g₂
    obtain ⟨i₁, hi₁⟩ := (A.isComplete_iff).mp hcomp (eγ.symm g₂)
    refine ⟨eι i₁, ?_⟩
    simp only [B, Equiv.symm_apply_apply, Finset.mem_map, Equiv.toEmbedding_apply]
    exact ⟨eγ.symm g₂, hi₁, eγ.apply_symm_apply g₂⟩
  · intro i₂ j₂ g₂ hg₂ hpos
    obtain ⟨g₁, hg₁, rfl⟩ := Finset.mem_map.mp hg₂
    have hmap : ((A.bundle (eι.symm j₂)) \ {g₁}).map eγ.toEmbedding =
        (A.bundle (eι.symm j₂)).map eγ.toEmbedding \ {eγ g₁} := by
      ext z
      simp only [Finset.mem_map, Finset.mem_sdiff, Finset.mem_singleton, Equiv.toEmbedding_apply]
      constructor
      · rintro ⟨x, ⟨hx, hxg⟩, rfl⟩
        exact ⟨⟨x, hx, rfl⟩, fun h => hxg (eγ.injective h)⟩
      · rintro ⟨⟨x, hx, rfl⟩, hxg⟩
        exact ⟨x, ⟨hx, fun h => hxg (congrArg eγ h)⟩, rfl⟩
    have hleft := hcompat (eι.symm i₂) (A.bundle (eι.symm j₂) \ {g₁})
    have hmid := hcompat (eι.symm i₂) (A.bundle (eι.symm j₂))
    have hright := hcompat (eι.symm i₂) (A.bundle (eι.symm i₂))
    simp only [Equiv.apply_symm_apply] at hleft hmid hright
    have hpos₁ : val₁ (eι.symm i₂) (A.bundle (eι.symm j₂) \ {g₁}) <
        val₁ (eι.symm i₂) (A.bundle (eι.symm j₂)) := by
      rw [hleft, hmid, hmap]; exact hpos
    have h1 := hefx (eι.symm i₂) (eι.symm j₂) g₁ hg₁ hpos₁
    rw [hleft, hright, hmap] at h1
    exact h1

/-- Per-agent positive scaling leaves additive `IsEFX0` invariant. -/
theorem isEFX0_positive_scaling [DecidableEq γ₁]
    [Semiring R] [LinearOrder R] [IsStrictOrderedRing R]
    {v : ι₁ → γ₁ → R} {c : ι₁ → R} (hc : ∀ i, 0 < c i) (A : PartialAlloc ι₁ γ₁) :
    IsEFX0 (bundleVal (fun i g => c i * v i g)) A ↔ IsEFX0 (bundleVal v) A := by
  have hmul : ∀ i S, bundleVal (fun i g => c i * v i g) i S = c i * bundleVal v i S := fun i S => by
    simp only [bundleVal, Finset.mul_sum]
  constructor
  · intro h i j g hg
    have h1 := h i j g hg
    rw [hmul, hmul] at h1
    exact (mul_le_mul_iff_right₀ (hc i)).mp h1
  · intro h i j g hg
    rw [hmul, hmul]
    exact mul_le_mul_of_nonneg_left (h i j g hg) (le_of_lt (hc i))

/-- Per-agent positive scaling leaves additive `IsEFX` invariant. -/
theorem isEFX_positive_scaling [DecidableEq γ₁]
    [Semiring R] [LinearOrder R] [IsStrictOrderedRing R]
    {v : ι₁ → γ₁ → R} {c : ι₁ → R} (hc : ∀ i, 0 < c i) (A : PartialAlloc ι₁ γ₁) :
    IsEFX (bundleVal (fun i g => c i * v i g)) A ↔ IsEFX (bundleVal v) A := by
  have hmul : ∀ i S, bundleVal (fun i g => c i * v i g) i S = c i * bundleVal v i S := fun i S => by
    simp only [bundleVal, Finset.mul_sum]
  constructor
  · intro h i j g hg hlt
    have h1 := h i j g hg (by rw [hmul, hmul]; exact mul_lt_mul_of_pos_left hlt (hc i))
    rw [hmul, hmul] at h1
    exact (mul_le_mul_iff_right₀ (hc i)).mp h1
  · intro h i j g hg hlt
    rw [hmul, hmul] at hlt ⊢
    exact mul_le_mul_of_nonneg_left (h i j g hg ((mul_lt_mul_iff_right₀ (hc i)).mp hlt)) (le_of_lt (hc i))

end Invariance

/-! ## Section 2: `m ≤ n + 1` Exact `EFX0` and Top-Good Peeling Reduction -/

section TopGoodPeeling

variable {ι γ R : Type*}

/-- **Exact `EFX0` for `m ≤ n + 1` Goods (General Monotone Valuations)**:
Whenever the number of goods satisfies `|γ| ≤ |ι| + 1`, a complete exact `IsEFX0` allocation
exists for arbitrary monotone valuations (greedy 1-good round + envy-cycle elimination + assign
the at-most-one leftover good to an unenvied source). -/
theorem exists_complete_isEFX0_of_card_le_add_one [Fintype ι] [Nonempty ι] [DecidableEq ι]
    [Fintype γ] [DecidableEq γ]
    [AddCommMonoid R] [LinearOrder R] [IsOrderedCancelAddMonoid R]
    {val : ι → Finset γ → R} (hmono : MonotoneVal val)
    (hcard : Fintype.card γ ≤ Fintype.card ι + 1) :
    ∃ A : PartialAlloc ι γ, A.IsComplete ∧ IsEFX0 val A := by
  classical
  by_cases hle : Fintype.card γ ≤ Fintype.card ι
  · exact exists_complete_isEFX0_of_card_le hmono hle
  · have heq : Fintype.card γ = Fintype.card ι + 1 := by omega
    -- Step 1: Greedy picking round in arbitrary order `e : Fin n ≃ ι`.
    -- After `t ≤ n` agents have picked, `t` agents hold 1 good each (their favorite remaining good),
    -- the remaining `n - t` agents hold `∅`, and every unallocated good is `≤` every picked agent's singleton!
    let n := Fintype.card ι
    let e : Fin n ≃ ι := (Fintype.equivFin ι).symm
    have hstep : ∀ t : ℕ, t ≤ n →
        ∃ A : PartialAlloc ι γ,
          (∀ k : Fin n, k.val < t → (A.bundle (e k)).card = 1 ∧
            ∀ g ∈ A.pool, val (e k) {g} ≤ val (e k) (A.bundle (e k))) ∧
          (∀ k : Fin n, t ≤ k.val → A.bundle (e k) = ∅) ∧
          A.pool.card = n + 1 - t := by
      intro t
      induction t with
      | zero =>
        intro _
        refine ⟨PartialAlloc.empty, fun k hk => absurd hk (Nat.not_lt_zero _),
          fun _ _ => rfl, ?_⟩
        rw [PartialAlloc.pool_empty, Finset.card_univ, heq]; omega
      | succ t ih =>
        intro hts
        obtain ⟨A, hpicked, hempty, hpool_card⟩ := ih (by omega)
        have hpool_ne : A.pool.Nonempty := Finset.card_pos.mp (by omega)
        let kt : Fin n := ⟨t, hts⟩
        obtain ⟨g, hg_pool, hg_max⟩ := A.pool.exists_max_image (fun x => val (e kt) {x}) hpool_ne
        let A' := A.give (e kt) g hg_pool
        refine ⟨A', ?_, ?_, ?_⟩
        · intro k hk
          by_cases hkt : k = kt
          · subst hkt
            have hA'k : A'.bundle (e kt) = {g} := by
              rw [PartialAlloc.bundle_give_self, hempty kt le_rfl]
              rfl
            refine ⟨by rw [hA'k, Finset.card_singleton], fun x hx => ?_⟩
            rw [hA'k]
            have hx_old : x ∈ A.pool := by
              rw [PartialAlloc.pool_give] at hx
              exact (Finset.mem_erase.mp hx).2
            exact hg_max x hx_old
          · have hlt : k.val < t := by
              have : k.val ≠ t := fun h => hkt (Fin.ext h)
              omega
            have hne : e k ≠ e kt := fun h => hkt (e.injective h)
            have hA'k : A'.bundle (e k) = A.bundle (e k) := PartialAlloc.bundle_give_ne A _ _ _ hne
            refine ⟨by rw [hA'k]; exact (hpicked k hlt).1, fun x hx => ?_⟩
            rw [hA'k]
            rw [PartialAlloc.pool_give] at hx
            exact (hpicked k hlt).2 x (Finset.mem_erase.mp hx).2
        · intro k hk
          have hne : e k ≠ e kt := fun h => by
            have := congrArg Fin.val (e.injective h)
            dsimp [kt] at this; omega
          rw [PartialAlloc.bundle_give_ne A _ _ _ hne]
          exact hempty k (by omega)
        · have hcard := PartialAlloc.card_pool_give A (e kt) g hg_pool
          change A'.pool.card + 1 = A.pool.card at hcard
          omega
    obtain ⟨A, hpicked, _, hpool_card⟩ := hstep n le_rfl
    have hcard1 : ∀ i : ι, (A.bundle i).card = 1 := fun i => by
      have := (hpicked (e.symm i) (e.symm i).isLt).1
      simpa using this
    have hfav : ∀ i : ι, ∀ g ∈ A.pool, val i {g} ≤ val i (A.bundle i) := fun i g hg => by
      have := (hpicked (e.symm i) (e.symm i).isLt).2 g hg
      simpa using this
    have hpool_one : A.pool.card = 1 := by omega
    obtain ⟨g₀, hg₀_eq⟩ := Finset.card_eq_one.mp hpool_one
    have hg₀_pool : g₀ ∈ A.pool := hg₀_eq.symm ▸ Finset.mem_singleton_self g₀
    -- Step 2: Run envy-cycle elimination on A to get B = A.permute σ with acyclic envy graph!
    obtain ⟨σ, hσ_impr, hσ_acyc⟩ := envyCycleElimination val A
    let B := A.permute σ
    have hB_pool : B.pool = {g₀} := by
      rw [PartialAlloc.pool_permute, hg₀_eq]
    have hg₀_Bpool : g₀ ∈ B.pool := hB_pool.symm ▸ Finset.mem_singleton_self g₀
    obtain ⟨s, hs_unenv⟩ := exists_unenvied_of_envyAcyclic hσ_acyc
    -- Step 3: Give g₀ to unenvied source s!
    let C := B.give s g₀ hg₀_Bpool
    refine ⟨C, ?_, ?_⟩
    · rw [PartialAlloc.IsComplete, PartialAlloc.pool_give, hB_pool, Finset.erase_singleton]
    · intro i j x hx
      have hBi_le_Ci : val i (B.bundle i) ≤ val i (C.bundle i) := by
        by_cases his : i = s
        · subst his
          rw [PartialAlloc.bundle_give_self]
          exact hmono i (Finset.subset_insert _ _)
        · rw [PartialAlloc.bundle_give_ne _ _ _ _ his]
      by_cases hjs : j = s
      · subst hjs
        rw [PartialAlloc.bundle_give_self] at hx ⊢
        obtain ⟨y, hy_eq⟩ := Finset.card_eq_one.mp (hcard1 (σ j))
        have hBs_eq : B.bundle j = {y} := hy_eq
        have hy_ne_g : y ≠ g₀ := by
          intro hEq
          have hy_in : y ∈ B.bundle j := hBs_eq.symm ▸ Finset.mem_singleton_self y
          exact Finset.disjoint_left.mp (B.disjoint_bundle_pool j) hy_in (hEq ▸ hg₀_Bpool)
        rw [hBs_eq] at hx ⊢
        rcases Finset.mem_insert.mp hx with rfl | hxy
        · have hsdiff : insert x ({y} : Finset γ) \ {x} = {y} := by
            ext z; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨rfl | rfl, hne⟩; exact absurd rfl hne; rfl
            · rintro rfl; exact ⟨Or.inr rfl, hy_ne_g⟩
          rw [hsdiff, ← hBs_eq]
          exact le_trans (le_of_not_gt (hs_unenv i)) hBi_le_Ci
        · rw [Finset.mem_singleton.mp hxy]
          have hsdiff : insert g₀ ({y} : Finset γ) \ {y} = {g₀} := by
            ext z; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨rfl | rfl, hne⟩; rfl; exact absurd rfl hne
            · rintro rfl; exact ⟨Or.inl rfl, Ne.symm hy_ne_g⟩
          rw [hsdiff]
          exact le_trans (hfav i g₀ hg₀_pool) (le_trans (hσ_impr i) hBi_le_Ci)
      · rw [PartialAlloc.bundle_give_ne _ _ _ _ hjs] at hx ⊢
        obtain ⟨y, hy_eq⟩ := Finset.card_eq_one.mp (hcard1 (σ j))
        have hBj_eq : B.bundle j = {y} := hy_eq
        rw [hBj_eq] at hx ⊢
        rw [Finset.mem_singleton.mp hx, Finset.sdiff_self]
        exact hmono i (Finset.empty_subset _)

/-- **Top-Good Peeling Reduction (Additive Valuations, All `n ≥ 1`, All `m`)**:
If there exists an injective favorite-good matching `π : ι ↪ γ` such that every agent `i`
weakly prefers `π i` to every good in `γ`, then complete exact `IsEFX0` on `(ι, γ, v)` reduces
to complete exact `IsEFX0` on the reduced goods set `γ' = {g // g ∉ range(π)}` (`|γ'| = |γ| - |ι|`). -/
theorem exists_complete_isEFX0_of_topGoodMatching [Fintype ι] [DecidableEq ι]
    [Fintype γ] [DecidableEq γ]
    [AddCommMonoid R] [LinearOrder R] [IsOrderedCancelAddMonoid R]
    {v : ι → γ → R} (hv : NonnegVal v)
    (π : ι ↪ γ) (hfav : ∀ i g, v i g ≤ v i (π i))
    (hred : ∃ A' : PartialAlloc ι {g : γ // g ∉ Finset.univ.image π},
      A'.IsComplete ∧ IsEFX0 (bundleVal (fun i (g : {g : γ // g ∉ Finset.univ.image π}) => v i g.val)) A') :
    ∃ A : PartialAlloc ι γ, A.IsComplete ∧ IsEFX0 (bundleVal v) A := by
  obtain ⟨A', hA'_comp, hA'_efx⟩ := hred
  let lift : ι → Finset γ := fun i => (A'.bundle i).map (Function.Embedding.subtype _)
  have hpi_not_lift : ∀ i j, π i ∉ lift j := by
    intro i j hm
    obtain ⟨⟨g, hg⟩, _, hEq⟩ := Finset.mem_map.mp hm
    dsimp only [Function.Embedding.subtype_apply] at hEq
    exact hg (hEq ▸ Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)
  let A : PartialAlloc ι γ :=
    { bundle := fun i => insert (π i) (lift i)
      pairwise_disjoint := fun i j hij => by
        dsimp only
        rw [Finset.disjoint_insert_left]
        refine ⟨?_, ?_⟩
        · simp only [Finset.mem_insert, not_or]
          exact ⟨fun h => hij (π.injective h), hpi_not_lift i j⟩
        · rw [Finset.disjoint_insert_right]
          refine ⟨hpi_not_lift j i, ?_⟩
          rw [Finset.disjoint_left]
          intro x hx1 hx2
          obtain ⟨⟨g1, hg1⟩, h1, rfl⟩ := Finset.mem_map.mp hx1
          obtain ⟨⟨g2, hg2⟩, h2, hEq⟩ := Finset.mem_map.mp hx2
          dsimp only [Function.Embedding.subtype_apply] at hEq
          have hsub : (⟨g2, hg2⟩ : {g : γ // g ∉ Finset.univ.image π}) = ⟨g1, hg1⟩ := Subtype.ext hEq
          exact Finset.disjoint_left.mp (A'.pairwise_disjoint hij) h1 (hsub ▸ h2) }
  have hval_lift : ∀ i j, bundleVal v i (lift j) =
      bundleVal (fun i (g : {g : γ // g ∉ Finset.univ.image π}) => v i g.val) i (A'.bundle j) := by
    intro i j
    simp only [bundleVal, lift, Finset.sum_map, Function.Embedding.subtype_apply]
  have hval_Ai : ∀ i j, bundleVal v i (A.bundle j) = v i (π j) + bundleVal v i (lift j) := fun i j =>
    bundleVal_insert v i (hpi_not_lift j j)
  refine ⟨A, ?_, ?_⟩
  · rw [PartialAlloc.isComplete_iff]
    intro g
    by_cases hmem : g ∈ Finset.univ.image π
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hmem
      exact ⟨i, Finset.mem_insert_self _ _⟩
    · obtain ⟨i, hi⟩ := (A'.isComplete_iff).mp hA'_comp ⟨g, hmem⟩
      exact ⟨i, Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨⟨g, hmem⟩, hi, rfl⟩)⟩
  · intro i j g hg
    rcases Finset.mem_insert.mp hg with rfl | hglift
    · -- Removed good is `π j`
      have hsdiff : A.bundle j \ {π j} = lift j := by
        ext z; simp only [A, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | hz, hne⟩; exact absurd rfl hne; exact hz
        · intro hz; exact ⟨Or.inr hz, fun h => hpi_not_lift j j (h ▸ hz)⟩
      rw [hsdiff, hval_Ai i i]
      rcases (A'.bundle j).eq_empty_or_nonempty with hemp | ⟨h, hh⟩
      · have : lift j = ∅ := by simp [lift, hemp]
        rw [this, bundleVal_empty]
        exact add_nonneg (hv i (π i)) (bundleVal_nonneg hv i (lift i))
      · have h1 := hA'_efx i j h hh
        rw [← hval_lift i i] at h1
        have hsplit : bundleVal v i (lift j) =
            v i h.val + bundleVal (fun i (x : {g : γ // g ∉ Finset.univ.image π}) => v i x.val) i (A'.bundle j \ {h}) := by
          rw [hval_lift i j]
          have := bundleVal_sdiff_singleton_add (fun i (x : {g : γ // g ∉ Finset.univ.image π}) => v i x.val) i hh
          rw [← this, add_comm]
        rw [hsplit]
        exact add_le_add (hfav i h.val) h1
    · -- Removed good `g ∈ lift j` (so `g ≠ π j`)
      obtain ⟨h, hh, rfl⟩ := Finset.mem_map.mp hglift
      dsimp only [Function.Embedding.subtype_apply] at hglift ⊢
      have hne : h.val ≠ π j := fun hEq => hpi_not_lift j j (hEq ▸ hglift)
      have hsdiff : A.bundle j \ {h.val} = insert (π j) (lift j \ {h.val}) := by
        ext z; simp only [A, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | hz, hzh⟩; exact Or.inl rfl; exact Or.inr ⟨hz, hzh⟩
        · rintro (rfl | ⟨hz, hzh⟩); exact ⟨Or.inl rfl, Ne.symm hne⟩; exact ⟨Or.inr hz, hzh⟩
      rw [hsdiff, bundleVal_insert v i (fun hm => hpi_not_lift j j (Finset.mem_sdiff.mp hm).1), hval_Ai i i]
      have hval_sdiff : bundleVal v i (lift j \ {h.val}) =
          bundleVal (fun i (x : {g : γ // g ∉ Finset.univ.image π}) => v i x.val) i (A'.bundle j \ {h}) := by
        have hmap : (A'.bundle j \ {h}).map (Function.Embedding.subtype _) = lift j \ {h.val} := by
          ext z
          simp only [lift, Finset.mem_map, Finset.mem_sdiff, Finset.mem_singleton, Function.Embedding.subtype_apply]
          constructor
          · rintro ⟨x, ⟨hx, hxh⟩, rfl⟩
            exact ⟨⟨x, hx, rfl⟩, fun hEq => hxh (Subtype.ext hEq)⟩
          · rintro ⟨⟨x, hx, rfl⟩, hxh⟩
            exact ⟨x, ⟨hx, fun hEq => hxh (congrArg Subtype.val hEq)⟩, rfl⟩
        rw [← hmap]
        simp only [bundleVal, Finset.sum_map, Function.Embedding.subtype_apply]
      rw [hval_sdiff]
      have h1 := hA'_efx i j h hh
      rw [← hval_lift i i] at h1
      exact add_le_add (hfav i (π j)) h1

/-- **General-`n` `m ≤ 2n + 1` Distinct-Favorites Exact `EFX0` Theorem**:
For ALL `n ≥ 1` and ALL `m ≤ 2n + 1`, if every agent has a distinct favorite good (`π : ι ↪ γ`),
a complete exact `IsEFX0` allocation exists (generalizing Lemma L1 of Alkassar–Fouz–Mehlhorn,
`arXiv:2608.08590`, from `n = 4, m ≤ 9` to all `n`). -/
theorem exists_complete_isEFX0_of_topGoodMatching_card_le_two_mul_add_one
    [Fintype ι] [Nonempty ι] [DecidableEq ι] [Fintype γ] [DecidableEq γ]
    [AddCommMonoid R] [LinearOrder R] [IsOrderedCancelAddMonoid R]
    {v : ι → γ → R} (hv : NonnegVal v)
    (π : ι ↪ γ) (hfav : ∀ i g, v i g ≤ v i (π i))
    (hcard : Fintype.card γ ≤ 2 * Fintype.card ι + 1) :
    ∃ A : PartialAlloc ι γ, A.IsComplete ∧ IsEFX0 (bundleVal v) A := by
  classical
  apply exists_complete_isEFX0_of_topGoodMatching hv π hfav
  have himg_card : (Finset.univ.image π).card = Fintype.card ι := by
    rw [Finset.card_image_of_injective _ π.injective, Finset.card_univ]
  have hsub_card : Fintype.card {g : γ // g ∉ Finset.univ.image π} ≤ Fintype.card ι + 1 := by
    have h1 : Fintype.card {g : γ // g ∉ Finset.univ.image π} =
        (Finset.univ \ Finset.univ.image π).card := by
      rw [Fintype.card_subtype]
      congr 1; ext g; simp
    rw [h1, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, himg_card]
    omega
  exact exists_complete_isEFX0_of_card_le_add_one
    (monotoneVal_bundleVal (fun i (g : {g : γ // g ∉ Finset.univ.image π}) => hv i g.val))
    hsub_card

/-- **Corollary (`n = 4, m ≤ 9` Distinct Favorites Exact `EFX0`, `arXiv:2608.08590` Lemma L1)**:
Every 4-agent additive instance with at most 9 goods and 4 distinct favorite goods admits a
complete exact `IsEFX0` allocation. -/
theorem exists_complete_isEFX0_four_of_card_le_nine_distinctFavorites
    [Fintype ι] [DecidableEq ι] [Fintype γ] [DecidableEq γ]
    [AddCommMonoid R] [LinearOrder R] [IsOrderedCancelAddMonoid R]
    (hn : Fintype.card ι = 4) (hm : Fintype.card γ ≤ 9)
    {v : ι → γ → R} (hv : NonnegVal v)
    (π : ι ↪ γ) (hfav : ∀ i g, v i g ≤ v i (π i)) :
    ∃ A : PartialAlloc ι γ, A.IsComplete ∧ IsEFX0 (bundleVal v) A := by
  have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  exact exists_complete_isEFX0_of_topGoodMatching_card_le_two_mul_add_one hv π hfav (by omega)

/-- **General-`n` `m ≤ 2n + 3` Distinct-Favorites Exact `EFX0` Theorem**:
Combining top-good peeling with Mahara's `m ≤ n + 3` theorem (`EfxGoods.FewGoods`), for ALL
`n ≥ 1` and ALL `m ≤ 2n + 3`, if every agent has a distinct favorite good (`π : ι ↪ γ`), a
complete exact `IsEFX0` allocation always exists! -/
theorem exists_complete_isEFX0_of_topGoodMatching_card_le_two_mul_add_three
    [Fintype ι] [Nonempty ι] [DecidableEq ι] [Fintype γ] [DecidableEq γ]
    [AddCommMonoid R] [LinearOrder R] [IsOrderedCancelAddMonoid R]
    {v : ι → γ → R} (hv : NonnegVal v)
    (π : ι ↪ γ) (hfav : ∀ i g, v i g ≤ v i (π i))
    (hcard : Fintype.card γ ≤ 2 * Fintype.card ι + 3) :
    ∃ A : PartialAlloc ι γ, A.IsComplete ∧ IsEFX0 (bundleVal v) A := by
  classical
  apply exists_complete_isEFX0_of_topGoodMatching hv π hfav
  have himg_card : (Finset.univ.image π).card = Fintype.card ι := by
    rw [Finset.card_image_of_injective _ π.injective, Finset.card_univ]
  have hsub_card : Fintype.card {g : γ // g ∉ Finset.univ.image π} ≤ Fintype.card ι + 3 := by
    have h1 : Fintype.card {g : γ // g ∉ Finset.univ.image π} =
        (Finset.univ \ Finset.univ.image π).card := by
      rw [Fintype.card_subtype]
      congr 1; ext g; simp
    rw [h1, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, himg_card]
    omega
  exact exists_complete_efx0_m_le_n_add_three_additive hsub_card
    (fun i (g : {g : γ // g ∉ Finset.univ.image π}) => hv i g.val)

/-- **Corollary (`n = 4, m ≤ 11` Distinct Favorites Exact `EFX0`)**:
Every 4-agent additive instance with at most `11` goods and `4` distinct favorite goods admits
a complete exact `IsEFX0` allocation (extending `arXiv:2608.08590` Lemma L1 from `m ≤ 9` to `m ≤ 11`). -/
theorem exists_complete_isEFX0_four_of_card_le_eleven_distinctFavorites
    [Fintype ι] [DecidableEq ι] [Fintype γ] [DecidableEq γ]
    [AddCommMonoid R] [LinearOrder R] [IsOrderedCancelAddMonoid R]
    (hn : Fintype.card ι = 4) (hm : Fintype.card γ ≤ 11)
    {v : ι → γ → R} (hv : NonnegVal v)
    (π : ι ↪ γ) (hfav : ∀ i g, v i g ≤ v i (π i)) :
    ∃ A : PartialAlloc ι γ, A.IsComplete ∧ IsEFX0 (bundleVal v) A := by
  have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  exact exists_complete_isEFX0_of_topGoodMatching_card_le_two_mul_add_three hv π hfav (by omega)

end TopGoodPeeling

/-! ## Section 3: Singleton Dominance Reduction & Unconditional `n = 4` Exact `EFX0` -/

section SingletonDominance

variable {ι γ R : Type*}

private lemma card_subtype_ne {α : Type*} [Fintype α] [DecidableEq α] (a : α) :
    Fintype.card {x : α // x ≠ a} = Fintype.card α - 1 := by
  rw [Fintype.card_subtype_compl]
  simp

/-- **Singleton Dominance Reduction (`IsEFX0`)**:
For `|ι| ≥ 2`, if some agent `i₀` has a good `g₀` such that removing `g₀` and any other good `h`
from the grand bundle leaves value at most `v i₀ g₀`, then complete exact `IsEFX0` on `(ι, γ, v)`
reduces to `(ι \ {i₀}, γ \ {g₀}, v)`. -/
theorem exists_complete_isEFX0_of_singletonDominance [Fintype ι] [DecidableEq ι]
    [Fintype γ] [DecidableEq γ]
    [AddCommMonoid R] [LinearOrder R] [IsOrderedCancelAddMonoid R]
    {v : ι → γ → R} (hv : NonnegVal v)
    (i₀ : ι) (g₀ : γ)
    (hdom : ∀ h : γ, h ≠ g₀ → bundleVal v i₀ ((Finset.univ.erase g₀).erase h) ≤ v i₀ g₀)
    (hred : ∃ A' : PartialAlloc {i : ι // i ≠ i₀} {g : γ // g ≠ g₀},
      A'.IsComplete ∧ IsEFX0 (bundleVal (fun i g => v i.val g.val)) A') :
    ∃ A : PartialAlloc ι γ, A.IsComplete ∧ IsEFX0 (bundleVal v) A := by
  obtain ⟨A', hA'_comp, hA'_efx⟩ := hred
  let A : PartialAlloc ι γ :=
    { bundle := fun i =>
        if hi : i = i₀ then {g₀}
        else (A'.bundle ⟨i, hi⟩).map (Function.Embedding.subtype _)
      pairwise_disjoint := fun i j hij => by
        dsimp only
        by_cases hi : i = i₀
        · subst hi
          have hj : j ≠ i := Ne.symm hij
          simp only [↓reduceDIte, hj]
          rw [Finset.disjoint_singleton_left]
          intro hm
          obtain ⟨⟨g, hg⟩, _, hEq⟩ := Finset.mem_map.mp hm
          exact hg hEq
        · by_cases hj : j = i₀
          · subst hj
            simp only [hi, ↓reduceDIte]
            rw [Finset.disjoint_singleton_right]
            intro hm
            obtain ⟨⟨g, hg⟩, _, hEq⟩ := Finset.mem_map.mp hm
            exact hg hEq
          · simp only [hi, hj, ↓reduceDIte]
            rw [Finset.disjoint_left]
            intro x hx1 hx2
            obtain ⟨⟨g1, hg1⟩, h1, rfl⟩ := Finset.mem_map.mp hx1
            obtain ⟨⟨g2, hg2⟩, h2, hEq⟩ := Finset.mem_map.mp hx2
            dsimp only [Function.Embedding.subtype_apply] at hEq
            have hsub : (⟨g2, hg2⟩ : {g : γ // g ≠ g₀}) = ⟨g1, hg1⟩ := Subtype.ext hEq
            exact Finset.disjoint_left.mp
              (A'.pairwise_disjoint (fun h => hij (congrArg Subtype.val h))) h1 (hsub ▸ h2) }
  refine ⟨A, ?_, ?_⟩
  · rw [PartialAlloc.isComplete_iff]
    intro g
    by_cases hg : g = g₀
    · subst hg; exact ⟨i₀, by simp [A]⟩
    · obtain ⟨⟨i, hi⟩, hmem⟩ := (A'.isComplete_iff).mp hA'_comp ⟨g, hg⟩
      refine ⟨i, ?_⟩
      simp only [A, hi, ↓reduceDIte, Finset.mem_map, Function.Embedding.subtype_apply]
      exact ⟨⟨g, hg⟩, hmem, rfl⟩
  · intro i j g hg
    by_cases hj : j = i₀
    · subst hj
      simp only [A, ↓reduceDIte] at hg ⊢
      rw [Finset.mem_singleton.mp hg, Finset.sdiff_self, bundleVal_empty]
      exact bundleVal_nonneg hv i _
    · simp only [A, hj, ↓reduceDIte] at hg ⊢
      obtain ⟨⟨x, hxne⟩, hxmem, rfl⟩ := Finset.mem_map.mp hg
      dsimp only [Function.Embedding.subtype_apply]
      by_cases hi : i = i₀
      · subst hi
        simp only [↓reduceDIte, bundleVal_singleton]
        have hsub : (A'.bundle ⟨j, hj⟩).map (Function.Embedding.subtype _) \ {x} ⊆
            (Finset.univ.erase g₀).erase x := by
          intro z hz
          obtain ⟨hzmap, hzx⟩ := Finset.mem_sdiff.mp hz
          obtain ⟨⟨y, hyne⟩, _, rfl⟩ := Finset.mem_map.mp hzmap
          exact Finset.mem_erase.mpr ⟨by simpa using hzx, Finset.mem_erase.mpr ⟨hyne, Finset.mem_univ _⟩⟩
        exact le_trans (bundleVal_mono hv i hsub) (hdom x hxne)
      · simp only [hi, ↓reduceDIte]
        have h1 := hA'_efx ⟨i, hi⟩ ⟨j, hj⟩ ⟨x, hxne⟩ hxmem
        have hmap : (A'.bundle ⟨j, hj⟩ \ {⟨x, hxne⟩}).map (Function.Embedding.subtype _) =
            (A'.bundle ⟨j, hj⟩).map (Function.Embedding.subtype _) \ {x} := by
          ext z
          simp only [Finset.mem_map, Finset.mem_sdiff, Finset.mem_singleton, Function.Embedding.subtype_apply]
          constructor
          · rintro ⟨y, ⟨hy, hyx⟩, rfl⟩
            exact ⟨⟨y, hy, rfl⟩, fun hEq => hyx (Subtype.ext hEq)⟩
          · rintro ⟨⟨y, hy, rfl⟩, hyx⟩
            exact ⟨y, ⟨hy, fun hEq => hyx (congrArg Subtype.val hEq)⟩, rfl⟩
        rw [← hmap]
        simpa only [bundleVal, Finset.sum_map, Function.Embedding.subtype_apply] using h1

/-- Half-total good condition (`v_i(M) ≤ 2 v_i(g₀)`) implies singleton dominance. -/
lemma singletonDominance_of_halfTotalGood [Fintype γ] [DecidableEq γ]
    [AddCommMonoid R] [LinearOrder R] [IsOrderedCancelAddMonoid R]
    {v : ι → γ → R} (hv : NonnegVal v) {i₀ : ι} {g₀ : γ}
    (hhalf : bundleVal v i₀ Finset.univ ≤ v i₀ g₀ + v i₀ g₀) :
    ∀ h : γ, h ≠ g₀ → bundleVal v i₀ ((Finset.univ.erase g₀).erase h) ≤ v i₀ g₀ := by
  intro h _
  have hsplit : bundleVal v i₀ (Finset.univ.erase g₀) + v i₀ g₀ = bundleVal v i₀ Finset.univ :=
    bundleVal_erase_add v i₀ (Finset.mem_univ g₀)
  have herase : bundleVal v i₀ (Finset.univ.erase g₀) ≤ v i₀ g₀ :=
    le_of_add_le_add_right (hsplit.symm ▸ hhalf)
  exact le_trans (bundleVal_mono hv i₀ (Finset.erase_subset h _)) herase

/-- Support size `≤ 2` for some agent (when `γ` is nonempty) implies singleton dominance. -/
lemma exists_singletonDominance_of_support_le_two [Fintype γ] [Nonempty γ] [DecidableEq γ]
    [AddCommMonoid R] [LinearOrder R] [IsOrderedCancelAddMonoid R]
    {v : ι → γ → R} (hv : NonnegVal v) {i₀ : ι}
    (hsupp : (Finset.univ.filter (fun g => 0 < v i₀ g)).card ≤ 2) :
    ∃ g₀ : γ, ∀ h : γ, h ≠ g₀ → bundleVal v i₀ ((Finset.univ.erase g₀).erase h) ≤ v i₀ g₀ := by
  obtain ⟨g₀, _, hg₀_max⟩ := Finset.univ.exists_max_image (fun g => v i₀ g) Finset.univ_nonempty
  refine ⟨g₀, fun h _ => ?_⟩
  let supp := Finset.univ.filter (fun g => 0 < v i₀ g)
  have hrest_le : bundleVal v i₀ (Finset.univ.erase g₀) ≤ v i₀ g₀ := by
    have hzero_out : ∀ x ∈ Finset.univ.erase g₀, x ∉ supp → v i₀ x = 0 := by
      intro x _ hx
      have hnot : ¬ (0 < v i₀ x) := by simpa [supp] using hx
      exact le_antisymm (le_of_not_gt hnot) (hv i₀ x)
    have hsum_eq : bundleVal v i₀ (Finset.univ.erase g₀) =
        bundleVal v i₀ (supp.erase g₀) := by
      unfold bundleVal
      symm
      apply Finset.sum_subset
      · intro x hx
        exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hx).1, Finset.mem_univ _⟩
      · intro x hx hxnot
        apply hzero_out x hx
        intro hxs
        exact hxnot (Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hx).1, hxs⟩)
    rw [hsum_eq]
    by_cases hg₀_in : g₀ ∈ supp
    · have hsupp_card : supp.card ≤ 2 := hsupp
      have hcard_le1 : (supp.erase g₀).card ≤ 1 := by
        have := Finset.card_erase_add_one hg₀_in
        omega
      rcases Finset.card_le_one_iff_subset_singleton.mp hcard_le1 with ⟨g₁, hg₁⟩
      by_cases hne : (supp.erase g₀).Nonempty
      · obtain ⟨x, hx⟩ := hne
        have heq : supp.erase g₀ = {x} := Finset.eq_singleton_iff_nonempty_unique_mem.mpr
          ⟨⟨x, hx⟩, fun y hy => (Finset.mem_singleton.mp (hg₁ hy)).trans (Finset.mem_singleton.mp (hg₁ hx)).symm⟩
        rw [heq, bundleVal_singleton]
        exact hg₀_max x (Finset.mem_univ x)
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne, bundleVal_empty]
        exact hv i₀ g₀
    · -- g₀ ∉ supp means v i₀ g₀ = 0, so by maximality ALL goods have value 0!
      have hg₀_zero : v i₀ g₀ = 0 :=
        le_antisymm (le_of_not_gt (by simpa [supp] using hg₀_in)) (hv i₀ g₀)
      have hall_zero : ∀ x ∈ supp.erase g₀, v i₀ x = 0 := fun x _ =>
        le_antisymm (hg₀_zero ▸ hg₀_max x (Finset.mem_univ x)) (hv i₀ x)
      rw [bundleVal, Finset.sum_eq_zero hall_zero]
      exact hv i₀ g₀
  exact le_trans (bundleVal_mono hv i₀ (Finset.erase_subset h _)) hrest_le

/-- **Unconditional `n = 4` Exact `EFX0` under Singleton Dominance** (via 3-agent `EFX0`):
For any 4-agent nonnegative additive instance, if ANY agent has a singleton-dominant good `g₀`,
a complete exact `IsEFX0` allocation unconditionally exists! -/
theorem exists_complete_isEFX0_four_of_singletonDominance [Fintype ι] [DecidableEq ι]
    [Fintype γ] [DecidableEq γ]
    [AddCommMonoid R] [LinearOrder R] [IsOrderedCancelAddMonoid R]
    (hn : Fintype.card ι = 4)
    {v : ι → γ → R} (hv : NonnegVal v)
    (i₀ : ι) (g₀ : γ)
    (hdom : ∀ h : γ, h ≠ g₀ → bundleVal v i₀ ((Finset.univ.erase g₀).erase h) ≤ v i₀ g₀) :
    ∃ A : PartialAlloc ι γ, A.IsComplete ∧ IsEFX0 (bundleVal v) A := by
  apply exists_complete_isEFX0_of_singletonDominance hv i₀ g₀ hdom
  have hcard3 : Fintype.card {i : ι // i ≠ i₀} = 3 := by
    rw [card_subtype_ne, hn]
  exact exists_complete_isEFX0_three_agents_additive (fun i g => hv i.val g.val) hcard3

/-- **Unconditional `n = 4` Exact `EFX0` when Any Agent Has `≤ 2` Positive Goods**. -/
theorem exists_complete_isEFX0_four_of_support_le_two [Fintype ι] [DecidableEq ι]
    [Fintype γ] [DecidableEq γ]
    [AddCommMonoid R] [LinearOrder R] [IsOrderedCancelAddMonoid R]
    (hn : Fintype.card ι = 4)
    {v : ι → γ → R} (hv : NonnegVal v)
    (i₀ : ι) (hsupp : (Finset.univ.filter (fun g => 0 < v i₀ g)).card ≤ 2) :
    ∃ A : PartialAlloc ι γ, A.IsComplete ∧ IsEFX0 (bundleVal v) A := by
  by_cases hne : Nonempty γ
  · obtain ⟨g₀, hdom⟩ := exists_singletonDominance_of_support_le_two hv hsupp
    exact exists_complete_isEFX0_four_of_singletonDominance hn hv i₀ g₀ hdom
  · rw [not_nonempty_iff] at hne
    have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
    exact exists_complete_isEFX0_of_card_le (monotoneVal_bundleVal hv)
      (by rw [Fintype.card_eq_zero]; omega)

/-- **Standard `IsEFX` Support-`≤ 3` Reduction**:
For standard positive-marginal `IsEFX`, if some agent `i₀` positively values at most `3` goods,
then complete exact `IsEFX` on `(ι, γ, v)` reduces to `(ι \ {i₀}, γ \ {g₀}, v)`! -/
theorem exists_complete_isEFX_of_support_le_three [Fintype ι] [DecidableEq ι]
    [Fintype γ] [Nonempty γ] [DecidableEq γ]
    [AddCommMonoid R] [LinearOrder R] [IsOrderedCancelAddMonoid R]
    {v : ι → γ → R} (hv : NonnegVal v)
    (i₀ : ι) (hsupp : (Finset.univ.filter (fun g => 0 < v i₀ g)).card ≤ 3)
    (hred : ∀ g₀ : γ, ∃ A' : PartialAlloc {i : ι // i ≠ i₀} {g : γ // g ≠ g₀},
      A'.IsComplete ∧ IsEFX (bundleVal (fun i g => v i.val g.val)) A') :
    ∃ A : PartialAlloc ι γ, A.IsComplete ∧ IsEFX (bundleVal v) A := by
  obtain ⟨g₀, _, hg₀_max⟩ := Finset.univ.exists_max_image (fun g => v i₀ g) Finset.univ_nonempty
  obtain ⟨A', hA'_comp, hA'_efx⟩ := hred g₀
  let A : PartialAlloc ι γ :=
    { bundle := fun i =>
        if hi : i = i₀ then {g₀}
        else (A'.bundle ⟨i, hi⟩).map (Function.Embedding.subtype _)
      pairwise_disjoint := fun i j hij => by
        dsimp only
        by_cases hi : i = i₀
        · subst hi
          have hj : j ≠ i := Ne.symm hij
          simp only [↓reduceDIte, hj]
          rw [Finset.disjoint_singleton_left]
          intro hm
          obtain ⟨⟨g, hg⟩, _, hEq⟩ := Finset.mem_map.mp hm
          exact hg hEq
        · by_cases hj : j = i₀
          · subst hj
            simp only [hi, ↓reduceDIte]
            rw [Finset.disjoint_singleton_right]
            intro hm
            obtain ⟨⟨g, hg⟩, _, hEq⟩ := Finset.mem_map.mp hm
            exact hg hEq
          · simp only [hi, hj, ↓reduceDIte]
            rw [Finset.disjoint_left]
            intro x hx1 hx2
            obtain ⟨⟨g1, hg1⟩, h1, rfl⟩ := Finset.mem_map.mp hx1
            obtain ⟨⟨g2, hg2⟩, h2, hEq⟩ := Finset.mem_map.mp hx2
            dsimp only [Function.Embedding.subtype_apply] at hEq
            have hsub : (⟨g2, hg2⟩ : {g : γ // g ≠ g₀}) = ⟨g1, hg1⟩ := Subtype.ext hEq
            exact Finset.disjoint_left.mp
              (A'.pairwise_disjoint (fun h => hij (congrArg Subtype.val h))) h1 (hsub ▸ h2) }
  refine ⟨A, ?_, ?_⟩
  · rw [PartialAlloc.isComplete_iff]
    intro g
    by_cases hg : g = g₀
    · subst hg; exact ⟨i₀, by simp [A]⟩
    · obtain ⟨⟨i, hi⟩, hmem⟩ := (A'.isComplete_iff).mp hA'_comp ⟨g, hg⟩
      refine ⟨i, ?_⟩
      simp only [A, hi, ↓reduceDIte, Finset.mem_map, Function.Embedding.subtype_apply]
      exact ⟨⟨g, hg⟩, hmem, rfl⟩
  · rw [isEFX_bundleVal_iff]
    intro i j g hg hvg
    by_cases hj : j = i₀
    · subst hj
      simp only [A, ↓reduceDIte] at hg ⊢
      rw [Finset.mem_singleton.mp hg, Finset.sdiff_self, bundleVal_empty]
      exact bundleVal_nonneg hv i _
    · simp only [A, hj, ↓reduceDIte] at hg ⊢
      obtain ⟨⟨x, hxne⟩, hxmem, rfl⟩ := Finset.mem_map.mp hg
      dsimp only [Function.Embedding.subtype_apply] at hvg ⊢
      by_cases hi : i = i₀
      · subst hi
        simp only [↓reduceDIte, bundleVal_singleton]
        -- Since `0 < v i₀ x`, `0 < v i₀ g₀` as well, so both `g₀` and `x` are distinct members of `supp`,
        -- leaving at most ONE good of `supp` inside `(univ.erase g₀).erase x`!
        let supp := Finset.univ.filter (fun z => 0 < v i z)
        have hsupp_card : supp.card ≤ 3 := hsupp
        have hx_supp : x ∈ supp := Finset.mem_filter.mpr ⟨Finset.mem_univ x, hvg⟩
        have hg₀_supp : g₀ ∈ supp :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ g₀, lt_of_lt_of_le hvg (hg₀_max x (Finset.mem_univ x))⟩
        have hx_in_er : x ∈ supp.erase g₀ := Finset.mem_erase.mpr ⟨hxne, hx_supp⟩
        have hcard_le1 : ((supp.erase g₀).erase x).card ≤ 1 := by
          have h1 := Finset.card_erase_add_one hg₀_supp
          have h2 := Finset.card_erase_add_one hx_in_er
          omega
        have hsub : (A'.bundle ⟨j, hj⟩).map (Function.Embedding.subtype _) \ {x} ⊆
            (Finset.univ.erase g₀).erase x := by
          intro z hz
          obtain ⟨hzmap, hzx⟩ := Finset.mem_sdiff.mp hz
          obtain ⟨⟨y, hyne⟩, _, rfl⟩ := Finset.mem_map.mp hzmap
          exact Finset.mem_erase.mpr ⟨by simpa using hzx, Finset.mem_erase.mpr ⟨hyne, Finset.mem_univ _⟩⟩
        have hsum_eq : bundleVal v i ((Finset.univ.erase g₀).erase x) =
            bundleVal v i ((supp.erase g₀).erase x) := by
          unfold bundleVal
          symm
          apply Finset.sum_subset
          · intro z hz
            exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hz).1,
              Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp (Finset.mem_erase.mp hz).2).1, Finset.mem_univ _⟩⟩
          · intro z hz hznot
            have hzx := (Finset.mem_erase.mp hz).1
            have hzg := (Finset.mem_erase.mp (Finset.mem_erase.mp hz).2).1
            have hz_notsupp : z ∉ supp := fun hzs =>
              hznot (Finset.mem_erase.mpr ⟨hzx, Finset.mem_erase.mpr ⟨hzg, hzs⟩⟩)
            exact le_antisymm (le_of_not_gt (by simpa [supp] using hz_notsupp)) (hv i z)
        refine le_trans (bundleVal_mono hv i hsub) ?_
        rw [hsum_eq]
        rcases Finset.card_le_one_iff_subset_singleton.mp hcard_le1 with ⟨g₁, hg₁⟩
        by_cases hne : ((supp.erase g₀).erase x).Nonempty
        · obtain ⟨y, hy⟩ := hne
          have heq : (supp.erase g₀).erase x = {y} :=
            Finset.eq_singleton_iff_nonempty_unique_mem.mpr
              ⟨⟨y, hy⟩, fun z hz => (Finset.mem_singleton.mp (hg₁ hz)).trans (Finset.mem_singleton.mp (hg₁ hy)).symm⟩
          rw [heq, bundleVal_singleton]
          exact hg₀_max y (Finset.mem_univ y)
        · rw [Finset.not_nonempty_iff_eq_empty.mp hne, bundleVal_empty]
          exact hv i g₀
      · simp only [hi, ↓reduceDIte]
        rw [isEFX_bundleVal_iff] at hA'_efx
        have h1 := hA'_efx ⟨i, hi⟩ ⟨j, hj⟩ ⟨x, hxne⟩ hxmem hvg
        have hmap : (A'.bundle ⟨j, hj⟩ \ {⟨x, hxne⟩}).map (Function.Embedding.subtype _) =
            (A'.bundle ⟨j, hj⟩).map (Function.Embedding.subtype _) \ {x} := by
          ext z
          simp only [Finset.mem_map, Finset.mem_sdiff, Finset.mem_singleton, Function.Embedding.subtype_apply]
          constructor
          · rintro ⟨y, ⟨hy, hyx⟩, rfl⟩
            exact ⟨⟨y, hy, rfl⟩, fun hEq => hyx (Subtype.ext hEq)⟩
          · rintro ⟨⟨y, hy, rfl⟩, hyx⟩
            exact ⟨y, ⟨hy, fun hEq => hyx (congrArg Subtype.val hEq)⟩, rfl⟩
        rw [← hmap]
        simpa only [bundleVal, Finset.sum_map, Function.Embedding.subtype_apply] using h1

/-- **Unconditional `n = 4` Standard `IsEFX` when Any Agent Has `≤ 3` Positive Goods**. -/
theorem exists_complete_isEFX_four_of_support_le_three [Fintype ι] [DecidableEq ι]
    [Fintype γ] [DecidableEq γ]
    [AddCommMonoid R] [LinearOrder R] [IsOrderedCancelAddMonoid R]
    (hn : Fintype.card ι = 4)
    {v : ι → γ → R} (hv : NonnegVal v)
    (i₀ : ι) (hsupp : (Finset.univ.filter (fun g => 0 < v i₀ g)).card ≤ 3) :
    ∃ A : PartialAlloc ι γ, A.IsComplete ∧ IsEFX (bundleVal v) A := by
  by_cases hne : Nonempty γ
  · refine exists_complete_isEFX_of_support_le_three hv i₀ hsupp (fun _ => ?_)
    have hcard3 : Fintype.card {i : ι // i ≠ i₀} = 3 := by
      rw [card_subtype_ne, hn]
    exact exists_complete_isEFX_three_agents_additive (fun i g => hv i.val g.val) hcard3
  · rw [not_nonempty_iff] at hne
    have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
    obtain ⟨A, hcomp, hefx0⟩ := exists_complete_isEFX0_of_card_le (monotoneVal_bundleVal hv)
      (by rw [Fintype.card_eq_zero]; omega)
    exact ⟨A, hcomp, hefx0.toIsEFX⟩

end SingletonDominance

/-! ## Section 4: Zero-Good Deletion, Zero-Agent Deletion, & Zero-Padding Monotonicity -/

section ZeroReductions

variable {ι γ R : Type*}

/-- **Universal Zero-Good Deletion**:
If a good `g₀` has value `0` for every agent, complete exact `IsEFX0` on `(ι, γ, v)` reduces to
`(ι, γ \ {g₀}, v)`. -/
theorem exists_complete_isEFX0_of_universalZeroGood [Fintype ι] [Nonempty ι] [DecidableEq ι]
    [Fintype γ] [DecidableEq γ]
    [AddCommMonoid R] [LinearOrder R] [IsOrderedCancelAddMonoid R]
    {v : ι → γ → R} (hv : NonnegVal v)
    (g₀ : γ) (hzero : ∀ i, v i g₀ = 0)
    (hred : ∃ A' : PartialAlloc ι {g : γ // g ≠ g₀},
      A'.IsComplete ∧ IsEFX0 (bundleVal (fun i g => v i g.val)) A') :
    ∃ A : PartialAlloc ι γ, A.IsComplete ∧ IsEFX0 (bundleVal v) A := by
  obtain ⟨A', hA'_comp, hA'_efx⟩ := hred
  let B₀ : PartialAlloc ι γ :=
    { bundle := fun i => (A'.bundle i).map (Function.Embedding.subtype _)
      pairwise_disjoint := fun i j hij => by
        dsimp only
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        obtain ⟨⟨g1, hg1⟩, h1, rfl⟩ := Finset.mem_map.mp hx1
        obtain ⟨⟨g2, hg2⟩, h2, hEq⟩ := Finset.mem_map.mp hx2
        dsimp only [Function.Embedding.subtype_apply] at hEq
        have hsub : (⟨g2, hg2⟩ : {g : γ // g ≠ g₀}) = ⟨g1, hg1⟩ := Subtype.ext hEq
        exact Finset.disjoint_left.mp (A'.pairwise_disjoint hij) h1 (hsub ▸ h2) }
  have hB₀_pool : B₀.pool = {g₀} := by
    ext g
    rw [PartialAlloc.mem_pool_iff, Finset.mem_singleton]
    constructor
    · intro hnot
      by_contra hne
      obtain ⟨i, hi⟩ := (A'.isComplete_iff).mp hA'_comp ⟨g, hne⟩
      exact hnot i (Finset.mem_map.mpr ⟨⟨g, hne⟩, hi, rfl⟩)
    · rintro rfl i hm
      obtain ⟨⟨x, hx⟩, _, hEq⟩ := Finset.mem_map.mp hm
      exact hx hEq
  have hB₀_efx : IsEFX0 (bundleVal v) B₀ := by
    intro i j g hg
    obtain ⟨⟨x, hx⟩, hmem, rfl⟩ := Finset.mem_map.mp hg
    dsimp only [Function.Embedding.subtype_apply]
    have h1 := hA'_efx i j ⟨x, hx⟩ hmem
    have hmap : (A'.bundle j \ {⟨x, hx⟩}).map (Function.Embedding.subtype _) =
        B₀.bundle j \ {x} := by
      ext z
      simp only [B₀, Finset.mem_map, Finset.mem_sdiff, Finset.mem_singleton, Function.Embedding.subtype_apply]
      constructor
      · rintro ⟨y, ⟨hy, hyx⟩, rfl⟩
        exact ⟨⟨y, hy, rfl⟩, fun hEq => hyx (Subtype.ext hEq)⟩
      · rintro ⟨⟨y, hy, rfl⟩, hyx⟩
        exact ⟨y, ⟨hy, fun hEq => hyx (congrArg Subtype.val hEq)⟩, rfl⟩
    rw [← hmap]
    simpa only [bundleVal, B₀, Finset.sum_map, Function.Embedding.subtype_apply] using h1
  obtain ⟨σ, hσ_impr, hσ_acyc⟩ := envyCycleElimination (bundleVal v) B₀
  let B := B₀.permute σ
  have hB_pool : B.pool = {g₀} := by rw [PartialAlloc.pool_permute, hB₀_pool]
  have hg₀_pool : g₀ ∈ B.pool := hB_pool.symm ▸ Finset.mem_singleton_self g₀
  have hB_efx : IsEFX0 (bundleVal v) B := by
    intro i j g hg
    exact le_trans (hB₀_efx i (σ j) g hg) (hσ_impr i)
  obtain ⟨s, hs_unenv⟩ := exists_unenvied_of_envyAcyclic hσ_acyc
  let C := B.give s g₀ hg₀_pool
  refine ⟨C, ?_, ?_⟩
  · rw [PartialAlloc.IsComplete, PartialAlloc.pool_give, hB_pool, Finset.erase_singleton]
  · intro i j g hg
    have hCi : bundleVal v i (C.bundle i) = bundleVal v i (B.bundle i) := by
      by_cases his : i = s
      · subst his
        rw [PartialAlloc.bundle_give_self,
            bundleVal_insert v i (B.not_mem_bundle_of_mem_pool hg₀_pool i), hzero i, zero_add]
      · rw [PartialAlloc.bundle_give_ne _ _ _ _ his]
    rw [hCi]
    by_cases hjs : j = s
    · subst hjs
      rw [PartialAlloc.bundle_give_self] at hg ⊢
      have hBs_eq : bundleVal v i (insert g₀ (B.bundle j)) = bundleVal v i (B.bundle j) := by
        rw [bundleVal_insert v i (B.not_mem_bundle_of_mem_pool hg₀_pool j), hzero i, zero_add]
      exact le_trans (bundleVal_mono hv i Finset.sdiff_subset)
        (hBs_eq ▸ le_of_not_gt (hs_unenv i))
    · rw [PartialAlloc.bundle_give_ne _ _ _ _ hjs] at hg ⊢
      exact hB_efx i j g hg

/-- **Zero-Agent Deletion**:
For `|ι| ≥ 2`, if some agent `i₀` assigns value `0` to every good, complete exact `IsEFX0` on
`(ι, γ, v)` reduces to `(ι \ {i₀}, γ, v)` (give `i₀` the empty bundle `∅`). -/
theorem exists_complete_isEFX0_of_zeroAgent [Fintype ι] [DecidableEq ι]
    [Fintype γ] [DecidableEq γ]
    [AddCommMonoid R] [LinearOrder R] [IsOrderedCancelAddMonoid R]
    {v : ι → γ → R}
    (i₀ : ι) (hzero : ∀ g, v i₀ g = 0)
    (hred : ∃ A' : PartialAlloc {i : ι // i ≠ i₀} γ,
      A'.IsComplete ∧ IsEFX0 (bundleVal (fun i g => v i.val g)) A') :
    ∃ A : PartialAlloc ι γ, A.IsComplete ∧ IsEFX0 (bundleVal v) A := by
  obtain ⟨A', hA'_comp, hA'_efx⟩ := hred
  let A : PartialAlloc ι γ :=
    { bundle := fun i => if hi : i = i₀ then ∅ else A'.bundle ⟨i, hi⟩
      pairwise_disjoint := fun i j hij => by
        dsimp only
        by_cases hi : i = i₀
        · simp [hi]
        · by_cases hj : j = i₀
          · simp [hj]
          · simp only [hi, hj, ↓reduceDIte]
            exact A'.pairwise_disjoint (fun h => hij (congrArg Subtype.val h)) }
  refine ⟨A, ?_, ?_⟩
  · rw [PartialAlloc.isComplete_iff]
    intro g
    obtain ⟨⟨i, hi⟩, hmem⟩ := (A'.isComplete_iff).mp hA'_comp g
    exact ⟨i, by simp [A, hi, hmem]⟩
  · intro i j g hg
    by_cases hi : i = i₀
    · subst hi
      have h0 : ∀ S : Finset γ, bundleVal v i S = 0 := fun S => by
        unfold bundleVal; exact Finset.sum_eq_zero (fun x _ => hzero x)
      rw [h0, h0]
    · by_cases hj : j = i₀
      · subst hj; simp [A] at hg
      · simp only [A, hi, hj, ↓reduceDIte] at hg ⊢
        exact hA'_efx ⟨i, hi⟩ ⟨j, hj⟩ g hg

/-- **Zero-Padding Monotonicity in `m`**:
If every nonnegative additive instance on `(Fin n, Fin m)` admits complete exact `IsEFX0`, then
so does every nonnegative additive instance on `(Fin n, Fin m')` for all `m' ≤ m`. -/
theorem exists_complete_isEFX0_zeroPadding [AddCommMonoid R] [LinearOrder R]
    [IsOrderedCancelAddMonoid R] {n m m' : ℕ} (hm : m' ≤ m)
    (hall : ∀ v : Fin n → Fin m → R, NonnegVal v →
      ∃ A : PartialAlloc (Fin n) (Fin m), A.IsComplete ∧ IsEFX0 (bundleVal v) A)
    {v' : Fin n → Fin m' → R} (hv' : NonnegVal v') :
    ∃ A' : PartialAlloc (Fin n) (Fin m'), A'.IsComplete ∧ IsEFX0 (bundleVal v') A' := by
  let v : Fin n → Fin m → R := fun i g =>
    if h : g.val < m' then v' i ⟨g.val, h⟩ else 0
  have hv : NonnegVal v := fun i g => by
    dsimp only [v]; split_ifs with h
    · exact hv' i ⟨g.val, h⟩
    · exact le_rfl
  obtain ⟨A, hA_comp, hA_efx⟩ := hall v hv
  let emb : Fin m' ↪ Fin m := ⟨Fin.castLE hm, fun a b h => Fin.ext (congrArg (Fin.val (n := m)) h)⟩
  let A' : PartialAlloc (Fin n) (Fin m') :=
    { bundle := fun i => Finset.univ.filter (fun g => emb g ∈ A.bundle i)
      pairwise_disjoint := fun i j hij => by
        dsimp only
        rw [Finset.disjoint_left]
        intro g h1 h2
        exact Finset.disjoint_left.mp (A.pairwise_disjoint hij)
          (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2 }
  have hv_emb : ∀ i (g : Fin m'), v i (emb g) = v' i g := fun i g => by
    have hlt : (emb g).val < m' := g.isLt
    change (if h : (emb g).val < m' then v' i ⟨(emb g).val, h⟩ else 0) = v' i g
    simp only [hlt, ↓reduceDIte]
    rfl
  have hval_eq : ∀ i j, bundleVal v' i (A'.bundle j) = bundleVal v i (A.bundle j) := by
    intro i j
    have hmap_sub : (A'.bundle j).map emb ⊆ A.bundle j := by
      intro x hx
      obtain ⟨g, hg, rfl⟩ := Finset.mem_map.mp hx
      exact (Finset.mem_filter.mp hg).2
    have hsum1 : bundleVal v' i (A'.bundle j) = bundleVal v i ((A'.bundle j).map emb) := by
      simp only [bundleVal, Finset.sum_map]
      apply Finset.sum_congr rfl
      intro g _
      exact (hv_emb i g).symm
    rw [hsum1]
    unfold bundleVal
    apply Finset.sum_subset hmap_sub
    intro x hx hxnot
    dsimp only [v]
    split_ifs with hlt
    · exfalso
      apply hxnot
      refine Finset.mem_map.mpr ⟨⟨x.val, hlt⟩, ?_, Fin.ext rfl⟩
      have hEq : emb ⟨x.val, hlt⟩ = x := Fin.ext rfl
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hEq.symm ▸ hx⟩
    · rfl
  refine ⟨A', ?_, ?_⟩
  · rw [PartialAlloc.isComplete_iff]
    intro g
    obtain ⟨i, hi⟩ := (A.isComplete_iff).mp hA_comp (emb g)
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ g, hi⟩⟩
  · intro i j g hg
    have hgA : emb g ∈ A.bundle j := (Finset.mem_filter.mp hg).2
    have h1 := hA_efx i j (emb g) hgA
    have hsdiff_val : bundleVal v' i (A'.bundle j \ {g}) + v' i g = bundleVal v' i (A'.bundle j) :=
      bundleVal_sdiff_singleton_add v' i hg
    have hsdiff_A : bundleVal v i (A.bundle j \ {emb g}) + v i (emb g) = bundleVal v i (A.bundle j) :=
      bundleVal_sdiff_singleton_add v i hgA
    have hv_g : v i (emb g) = v' i g := hv_emb i g
    have hleft_eq : bundleVal v' i (A'.bundle j \ {g}) = bundleVal v i (A.bundle j \ {emb g}) := by
      have := hval_eq i j
      rw [← hsdiff_val, ← hsdiff_A, hv_g] at this
      exact add_right_cancel this
    rw [hleft_eq, hval_eq i i]
    exact h1

end ZeroReductions

/-! ## Section 5: Algebraic Perturbation Transfer (`PosVal IsEFX → NonnegVal IsEFX0`) -/

section AlgebraicPerturbation

variable {ι γ R : Type*}

/-- **Algebraic Perturbation Transfer (Zero-Topology Shortcut)**:
Over any linearly ordered field `R` (e.g. `ℚ` or `ℝ`), for any nonnegative additive profile `v`,
adding the uniform positive shift `ε = Δ / (2 (|γ| + 1))` (where `Δ > 0` is the minimum strict
bundle-valuation gap across all agents and bundle pairs) yields a strictly positive additive
profile `v_ε` whose `IsEFX` allocations are automatically `IsEFX0` for the original profile `v`. -/
theorem exists_posVal_perturbation_isEFX_implies_isEFX0
    [Fintype ι] [Fintype γ] [DecidableEq γ]
    [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    {v : ι → γ → R} (hv : NonnegVal v) :
    ∃ v' : ι → γ → R, PosVal v' ∧
      ∀ A : PartialAlloc ι γ, IsEFX (bundleVal v') A → IsEFX0 (bundleVal v) A := by
  classical
  let gaps : Finset (ι × Finset γ × Finset γ) :=
    Finset.univ.filter (fun p => bundleVal v p.1 p.2.1 < bundleVal v p.1 p.2.2)
  have hΔ_ex : ∃ Δ : R, 0 < Δ ∧
      ∀ i : ι, ∀ S T : Finset γ, bundleVal v i S < bundleVal v i T →
        Δ ≤ bundleVal v i T - bundleVal v i S := by
    by_cases hne : gaps.Nonempty
    · obtain ⟨p, hp, hp_min⟩ := gaps.exists_min_image
        (fun q => bundleVal v q.1 q.2.2 - bundleVal v q.1 q.2.1) hne
      have hp_lt : bundleVal v p.1 p.2.1 < bundleVal v p.1 p.2.2 := (Finset.mem_filter.mp hp).2
      refine ⟨bundleVal v p.1 p.2.2 - bundleVal v p.1 p.2.1, sub_pos.mpr hp_lt, ?_⟩
      intro i S T hlt
      exact hp_min (i, S, T) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)
    · refine ⟨1, zero_lt_one, fun i S T hlt => ?_⟩
      exact absurd ⟨(i, S, T), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩⟩ hne
  obtain ⟨Δ, hΔ_pos, hΔ_le⟩ := hΔ_ex
  let mR : R := (Fintype.card γ : R)
  have hmR_nonneg : (0 : R) ≤ mR := Nat.cast_nonneg _
  have hmR1_pos : (0 : R) < mR + 1 := add_pos_of_nonneg_of_pos hmR_nonneg zero_lt_one
  have hden_pos : (0 : R) < 2 * (mR + 1) := mul_pos zero_lt_two hmR1_pos
  let ε : R := Δ / (2 * (mR + 1))
  have hε_pos : 0 < ε := div_pos hΔ_pos hden_pos
  have hmε_lt_Δ : mR * ε < Δ := by
    have h1 : mR * ε = Δ * (mR / (2 * (mR + 1))) := by
      dsimp only [ε]
      rw [← mul_div_assoc, mul_comm mR Δ, mul_div_assoc]
    rw [h1]
    have hmR_lt : mR < 2 * (mR + 1) := by
      have h2 : 2 * (mR + 1) = (mR + mR) + 2 := by
        rw [two_mul, add_add_add_comm, one_add_one_eq_two]
      rw [h2]
      have hstep1 : mR ≤ mR + mR := le_add_of_nonneg_right hmR_nonneg
      exact lt_of_le_of_lt hstep1 (lt_add_of_pos_right _ zero_lt_two)
    have hfrac : mR / (2 * (mR + 1)) < 1 := (div_lt_one hden_pos).mpr hmR_lt
    calc
      Δ * (mR / (2 * (mR + 1))) < Δ * 1 := mul_lt_mul_of_pos_left hfrac hΔ_pos
      _ = Δ := mul_one Δ
  let v' : ι → γ → R := fun i g => v i g + ε
  have hv'_pos : PosVal v' := fun i g => add_pos_of_nonneg_of_pos (hv i g) hε_pos
  have hval' : ∀ i (S : Finset γ), bundleVal v' i S = bundleVal v i S + (S.card : R) * ε := by
    intro i S
    simp only [bundleVal, v', Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
  refine ⟨v', hv'_pos, fun A hEFX => ?_⟩
  rw [isEFX_bundleVal_iff] at hEFX
  have hEFX0' : IsEFX0 (bundleVal v') A := fun i j g hg => hEFX i j g hg (hv'_pos i g)
  intro i j g hg
  have hle' := hEFX0' i j g hg
  rw [hval', hval'] at hle'
  by_contra hnot
  have hlt : bundleVal v i (A.bundle i) < bundleVal v i (A.bundle j \ {g}) := lt_of_not_ge hnot
  have hgap : Δ ≤ bundleVal v i (A.bundle j \ {g}) - bundleVal v i (A.bundle i) :=
    hΔ_le i (A.bundle i) (A.bundle j \ {g}) hlt
  have hcard_le : ((A.bundle i).card : R) ≤ mR := Nat.cast_le.mpr (Finset.card_le_univ (A.bundle i))
  have hS_nonneg : (0 : R) ≤ ((A.bundle j \ {g}).card : R) * ε :=
    mul_nonneg (Nat.cast_nonneg _) (le_of_lt hε_pos)
  have hdiff_le : bundleVal v i (A.bundle j \ {g}) - bundleVal v i (A.bundle i) ≤
      ((A.bundle i).card : R) * ε := by
    rw [sub_le_iff_le_add]
    have hstep : bundleVal v i (A.bundle j \ {g}) ≤
        bundleVal v i (A.bundle j \ {g}) + ((A.bundle j \ {g}).card : R) * ε :=
      le_add_of_nonneg_right hS_nonneg
    exact le_trans hstep (by simpa [add_comm] using hle')
  have hbound : ((A.bundle i).card : R) * ε ≤ mR * ε :=
    mul_le_mul_of_nonneg_right hcard_le (le_of_lt hε_pos)
  exact not_lt_of_ge (le_trans hgap (le_trans hdiff_le hbound)) hmε_lt_Δ

/-- **Corollary (`PosVal IsEFX → NonnegVal IsEFX0`)**:
Over any linearly ordered field `R`, if every strictly positive additive instance on `(ι, γ)`
admits a complete standard `IsEFX` allocation, then every nonnegative additive instance on `(ι, γ)`
admits a complete strong `IsEFX0` allocation. -/
theorem exists_complete_isEFX0_of_posVal_isEFX
    [Fintype ι] [Fintype γ] [DecidableEq γ]
    [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    (hpos_all : ∀ v' : ι → γ → R, PosVal v' →
      ∃ A : PartialAlloc ι γ, A.IsComplete ∧ IsEFX (bundleVal v') A)
    {v : ι → γ → R} (hv : NonnegVal v) :
    ∃ A : PartialAlloc ι γ, A.IsComplete ∧ IsEFX0 (bundleVal v) A := by
  obtain ⟨v', hv'_pos, hback⟩ := exists_posVal_perturbation_isEFX_implies_isEFX0 hv
  obtain ⟨A, hcomp, hefx⟩ := hpos_all v' hv'_pos
  exact ⟨A, hcomp, hback A hefx⟩

end AlgebraicPerturbation

/-! ## Section 6: Master Minimal Counterexample Obstruction Theorem -/

section MinimalCounterexample

variable {R : Type*}

/-- Predicate: additive valuation profile `v : Fin n → Fin m → R` admits a complete exact `IsEFX0`
allocation. -/
def HasCompleteEFX0 [AddCommMonoid R] [Preorder R] (n m : ℕ) (v : Fin n → Fin m → R) : Prop :=
  ∃ A : PartialAlloc (Fin n) (Fin m), A.IsComplete ∧ IsEFX0 (bundleVal v) A

/-- A `(n, m, v)` profile is a **minimal counterexample** to complete additive `IsEFX0` over `R`
if `n ≥ 1`, `v ≥ 0`, `v` admits no complete `IsEFX0` allocation, and EVERY strictly smaller
nonnegative additive profile `(n', m', v')` with `1 ≤ n' ≤ n`, `m' ≤ m`, `n' + m' < n + m`
admits a complete `IsEFX0` allocation. -/
def IsMinimalEFX0Counterexample [AddCommMonoid R] [Preorder R]
    (n m : ℕ) (v : Fin n → Fin m → R) : Prop :=
  1 ≤ n ∧
  NonnegVal v ∧
  ¬ HasCompleteEFX0 n m v ∧
  ∀ n' m' : ℕ, 1 ≤ n' → n' ≤ n → m' ≤ m → n' + m' < n + m →
    ∀ v' : Fin n' → Fin m' → R, NonnegVal v' → HasCompleteEFX0 n' m' v'

/-- **Master Minimal Counterexample Obstruction Theorem**:
Any minimal counterexample `(n, m, v)` to complete exact additive `IsEFX0` over a linearly ordered
commutative ring `R` MUST SIMULTANEOUSLY satisfy all 17 structural and algebraic obstructions:
1. `4 ≤ n` (rules out `n = 1, 2, 3`),
2. `n + 4 ≤ m` (rules out `m ≤ n + 3` via Mahara's theorem in `EfxGoods.FewGoods`),
3. `8 ≤ m` (at least `8` goods unconditionally, in particular for `n = 4`),
4. every good is strictly positively valued by at least one agent (no universal zero good),
5. every agent has strictly positive total valuation (no zero agent),
6. no agent has a singleton-dominant good,
7. no agent has a half-total good (`2 v_i(g) < v_i(M)` for all `i, g`),
8. every agent strictly positively values at least `3` goods (`|supp(v_i)| ≥ 3`),
9. there is no injective favorite-good matching (`¬ ∃ π : Fin n ↪ Fin m, ∀ i g, v i g ≤ v i (π i)`),
10. `¬ IsIDO v`,
11. `¬ ∃ a₀ π, IsAllButOneIDOAdditive v a₀ π`,
12. `¬ ∃ isFwd π, IsTwoOppositeOrderingsAdditive v isFwd π`,
13. `¬ ∃ goodType, IsTwoGoodTypes v goodType`,
14. `¬ ∃ a b, IsBivalued v a b`,
15. `¬ IsLexicographic v`,
16. `¬ IsTwoTypeVal v`,
17. any type-factorization `v i = vType (typeOf i)` requires `3 ≤ k` distinct valuation types. -/
theorem minimal_counterexample_obstructions
    [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    {n m : ℕ} {v : Fin n → Fin m → R}
    (hmin : IsMinimalEFX0Counterexample n m v) :
    4 ≤ n ∧
    n + 4 ≤ m ∧
    8 ≤ m ∧
    (∀ g : Fin m, ∃ i : Fin n, 0 < v i g) ∧
    (∀ i : Fin n, 0 < bundleVal v i Finset.univ) ∧
    (∀ i : Fin n, ∀ g : Fin m, ∃ h : Fin m, h ≠ g ∧
      v i g < bundleVal v i ((Finset.univ.erase g).erase h)) ∧
    (∀ i : Fin n, ∀ g : Fin m, v i g + v i g < bundleVal v i Finset.univ) ∧
    (∀ i : Fin n, 3 ≤ (Finset.univ.filter (fun g => 0 < v i g)).card) ∧
    (¬ ∃ π : Fin n ↪ Fin m, ∀ i g, v i g ≤ v i (π i)) ∧
    ¬ IsIDO v ∧
    (¬ ∃ a₀ π, IsAllButOneIDOAdditive v a₀ π) ∧
    (¬ ∃ isFwd π, IsTwoOppositeOrderingsAdditive v isFwd π) ∧
    (¬ ∃ goodType, IsTwoGoodTypes v goodType) ∧
    (¬ ∃ a b : R, IsBivalued v a b) ∧
    ¬ IsLexicographic v ∧
    ¬ IsTwoTypeVal v ∧
    (∀ (k : ℕ) (typeOf : Fin n → Fin k) (vType : Fin k → Fin m → R),
      (∀ i g, v i g = vType (typeOf i) g) → 3 ≤ k) := by
  obtain ⟨hn1, hv, hno, hsmaller⟩ := hmin
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (by omega)
  -- (1) 4 ≤ n
  have hn4 : 4 ≤ n := by
    by_contra hlt
    have hcases : n = 1 ∨ n = 2 ∨ n = 3 := by omega
    rcases hcases with rfl | rfl | rfl
    · apply hno
      exact exists_complete_isEFX0_identical_additive hv (fun i j => by
        have : i = j := Subsingleton.elim i j; rw [this])
    · apply hno
      exact exists_complete_isEFX0_two_agents_additive hv (Fintype.card_fin 2)
    · apply hno
      exact exists_complete_isEFX0_three_agents_fin3 hv
  -- (2)-(3) n + 4 ≤ m (via Mahara's m ≤ n + 3 theorem in FewGoods.lean) and 8 ≤ m
  have hm_ge : n + 4 ≤ m := by
    by_contra hlt
    apply hno
    exact exists_complete_efx0_m_le_n_add_three_additive
      (by simp only [Fintype.card_fin]; omega) hv
  have hm8 : 8 ≤ m := by omega
  -- Helper: reduce subtype (ι', γ') to Fin n' × Fin m' via hsmaller
  have hsolve_sub : ∀ {ι' γ' : Type} [Fintype ι'] [Fintype γ'] [DecidableEq γ']
      (v' : ι' → γ' → R), NonnegVal v' →
      1 ≤ Fintype.card ι' → Fintype.card ι' ≤ n → Fintype.card γ' ≤ m →
      Fintype.card ι' + Fintype.card γ' < n + m →
      ∃ A' : PartialAlloc ι' γ', A'.IsComplete ∧ IsEFX0 (bundleVal v') A' := by
    intro ι' γ' _ _ _ v' hv' h1 hle1 hle2 hlt_sum
    let eι : Fin (Fintype.card ι') ≃ ι' := (Fintype.equivFin ι').symm
    let eγ : Fin (Fintype.card γ') ≃ γ' := (Fintype.equivFin γ').symm
    exact exists_complete_isEFX0_additive_of_equiv eι eγ
      (hsmaller _ _ h1 hle1 hle2 hlt_sum _ (fun i g => hv' (eι i) (eγ g)))
  -- (3) No universal zero good
  have hno_zero_good : ∀ g : Fin m, ∃ i : Fin n, 0 < v i g := by
    intro g₀
    by_contra hnot
    push Not at hnot
    have hzero : ∀ i, v i g₀ = 0 := fun i => le_antisymm (hnot i) (hv i g₀)
    apply hno
    apply exists_complete_isEFX0_of_universalZeroGood hv g₀ hzero
    have hcard_g : Fintype.card {g : Fin m // g ≠ g₀} = m - 1 := by
      rw [card_subtype_ne, Fintype.card_fin]
    exact hsolve_sub _ (fun i g => hv i g.val)
      (by simp; omega) (by simp) (by omega) (by simp only [Fintype.card_fin]; omega)
  -- (4) No zero agent
  have hno_zero_agent : ∀ i : Fin n, 0 < bundleVal v i Finset.univ := by
    intro i₀
    by_contra hnot
    have hsum0 : bundleVal v i₀ Finset.univ = 0 :=
      le_antisymm (le_of_not_gt hnot) (bundleVal_nonneg hv i₀ _)
    have hzero : ∀ g, v i₀ g = 0 := fun g =>
      (Finset.sum_eq_zero_iff_of_nonneg (fun x _ => hv i₀ x)).mp hsum0 g (Finset.mem_univ g)
    apply hno
    apply exists_complete_isEFX0_of_zeroAgent i₀ hzero
    have hcard_i : Fintype.card {i : Fin n // i ≠ i₀} = n - 1 := by
      rw [card_subtype_ne, Fintype.card_fin]
    exact hsolve_sub _ (fun i g => hv i.val g)
      (by omega) (by omega) (by simp) (by simp only [Fintype.card_fin]; omega)
  -- (5) No singleton-dominant good
  have hno_dom : ∀ i : Fin n, ∀ g : Fin m, ∃ h : Fin m, h ≠ g ∧
      v i g < bundleVal v i ((Finset.univ.erase g).erase h) := by
    intro i₀ g₀
    by_contra hnot
    push Not at hnot
    apply hno
    apply exists_complete_isEFX0_of_singletonDominance hv i₀ g₀ hnot
    have hcard_i : Fintype.card {i : Fin n // i ≠ i₀} = n - 1 := by
      rw [card_subtype_ne, Fintype.card_fin]
    have hcard_g : Fintype.card {g : Fin m // g ≠ g₀} = m - 1 := by
      rw [card_subtype_ne, Fintype.card_fin]
    exact hsolve_sub _ (fun i g => hv i.val g.val)
      (by omega) (by omega) (by omega) (by omega)
  -- (6) No half-total good
  have hno_half : ∀ i : Fin n, ∀ g : Fin m, v i g + v i g < bundleVal v i Finset.univ := by
    intro i₀ g₀
    by_contra hnot
    obtain ⟨h, hne, hlt⟩ := hno_dom i₀ g₀
    exact not_le_of_gt hlt (singletonDominance_of_halfTotalGood hv (le_of_not_gt hnot) h hne)
  -- (7) Every agent values ≥ 3 goods strictly positively
  have hsupp3 : ∀ i : Fin n, 3 ≤ (Finset.univ.filter (fun g => 0 < v i g)).card := by
    intro i₀
    by_contra hlt
    have : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp (by omega)
    obtain ⟨g₀, hdom⟩ := exists_singletonDominance_of_support_le_two hv (i₀ := i₀) (by omega)
    obtain ⟨h, hne, hlt'⟩ := hno_dom i₀ g₀
    exact not_le_of_gt hlt' (hdom h hne)
  -- (8) No injective favorite-good matching
  have hno_top : ¬ ∃ π : Fin n ↪ Fin m, ∀ i g, v i g ≤ v i (π i) := by
    rintro ⟨π, hfav⟩
    apply hno
    apply exists_complete_isEFX0_of_topGoodMatching hv π hfav
    have himg_card : (Finset.univ.image π).card = n := by
      rw [Finset.card_image_of_injective _ π.injective, Finset.card_univ, Fintype.card_fin]
    have hcard_g : Fintype.card {g : Fin m // g ∉ Finset.univ.image π} = m - n := by
      have h1 : Fintype.card {g : Fin m // g ∉ Finset.univ.image π} =
          (Finset.univ \ Finset.univ.image π).card := by
        rw [Fintype.card_subtype]; congr 1; ext g; simp
      rw [h1, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
          Fintype.card_fin, himg_card]
    exact hsolve_sub _ (fun i g => hv i g.val)
      (by simp; omega) (by simp) (by omega) (by simp only [Fintype.card_fin]; omega)
  -- (9)-(15) Ruling out all exact EFX0 subclasses proved in Classical.lean and FourAgents.lean!
  have hnot_IDO : ¬ IsIDO v := fun h => by
    obtain ⟨A, hcomp, hefx, _⟩ := exists_complete_isEFX0_IDO hv h
    exact hno ⟨A, hcomp, hefx⟩
  have hnot_allButOne : ¬ ∃ a₀ π, IsAllButOneIDOAdditive v a₀ π := by
    rintro ⟨a₀, π, h⟩
    exact hno (exists_complete_isEFX0_allButOneIDO_additive hv h)
  have hnot_twoOpp : ¬ ∃ isFwd π, IsTwoOppositeOrderingsAdditive v isFwd π := by
    rintro ⟨isFwd, π, h⟩
    exact hno (exists_complete_isEFX0_twoOppositeOrderings_additive hv h)
  have hnot_twoGood : ¬ ∃ goodType, IsTwoGoodTypes v goodType := by
    rintro ⟨goodType, h⟩
    exact hno (exists_complete_isEFX0_twoGoodTypes hv h)
  have hnot_biv : ¬ ∃ a b : R, IsBivalued v a b := by
    rintro ⟨a, b, hbiv⟩
    -- Either every v i g is `a` (so `a ≥ 0` and identical → EFX0), or both `a, b` appear (so `a, b ≥ 0`)!
    by_cases ha : 0 ≤ a
    · by_cases hb : 0 ≤ b
      · exact hno (exists_complete_isEFX0_bivalued ha hb hbiv)
      · -- b < 0 so b can never appear (since v ≥ 0); hence v is constant `a`!
        have hconst : ∀ i g, v i g = a := fun i g => by
          rcases hbiv i g with h | h
          · exact h
          · exact absurd (h ▸ hv i g) hb
        exact hno (exists_complete_isEFX0_identical_additive hv (fun i j => by funext g; rw [hconst, hconst]))
    · -- a < 0 so a can never appear; hence v is constant `b`!
      have hconst : ∀ i g, v i g = b := fun i g => by
        rcases hbiv i g with h | h
        · exact absurd (h ▸ hv i g) ha
        · exact h
      exact hno (exists_complete_isEFX0_identical_additive hv (fun i j => by funext g; rw [hconst, hconst]))
  have hnot_lex : ¬ IsLexicographic v := fun h => by
    obtain ⟨A, hcomp, hefx, _⟩ := exists_complete_isEFX0_isPO_lexicographic hv h
    exact hno ⟨A, hcomp, hefx⟩
  have hnot_twoType : ¬ IsTwoTypeVal v := fun h =>
    hno (exists_complete_isEFX0_twoTypes hv h)
  have htypes_ge3 : ∀ (k : ℕ) (typeOf : Fin n → Fin k) (vType : Fin k → Fin m → R),
      (∀ i g, v i g = vType (typeOf i) g) → 3 ≤ k := by
    intro k typeOf vType hfac
    by_contra hlt
    have hk : k = 0 ∨ k = 1 ∨ k = 2 := by omega
    rcases hk with rfl | rfl | rfl
    · exact Fin.elim0 (typeOf ⟨0, by omega⟩)
    · apply hnot_twoType
      refine ⟨vType 0, vType 0, fun i => Or.inl (funext fun g => ?_)⟩
      have h0 : typeOf i = 0 := Subsingleton.elim _ _
      rw [hfac i g, h0]
    · apply hno
      exact exists_complete_efx0_two_types_additive typeOf vType hfac hv
  exact ⟨hn4, hm_ge, hm8, hno_zero_good, hno_zero_agent, hno_dom, hno_half, hsupp3, hno_top,
    hnot_IDO, hnot_allButOne, hnot_twoOpp, hnot_twoGood, hnot_biv, hnot_lex, hnot_twoType,
    htypes_ge3⟩

/-- **Corollary (4-Agent Minimal Counterexample Bounds & Exact `EF2X0`)**:
Even if an `n = 4` minimal counterexample `(4, m, v)` to exact additive `IsEFX0` exists, it must
have `m ≥ 8` goods, at least `3` distinct valuation types, and still admits a complete exact
`IsEF2X0` allocation. -/
theorem minimal_counterexample_four_has_EF2X0
    [AddCommMonoid R] [LinearOrder R] [IsOrderedCancelAddMonoid R]
    {m : ℕ} {v : Fin 4 → Fin m → R}
    (hmin : IsMinimalEFX0Counterexample 4 m v) :
    ∃ A : PartialAlloc (Fin 4) (Fin m), A.IsComplete ∧ IsEF2X0 (bundleVal v) A :=
  exists_complete_isEF2X0_four_additive (Fintype.card_fin 4) hmin.2.1

theorem minimal_counterexample_four_card_ge_eight
    [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    {m : ℕ} {v : Fin 4 → Fin m → R}
    (hmin : IsMinimalEFX0Counterexample 4 m v) :
    8 ≤ m ∧ ¬ IsTwoTypeVal v ∧
      (∃ A : PartialAlloc (Fin 4) (Fin m), A.IsComplete ∧ IsEF2X0 (bundleVal v) A) :=
  let h := minimal_counterexample_obstructions hmin
  ⟨h.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, minimal_counterexample_four_has_EF2X0 hmin⟩

end MinimalCounterexample

/-! ## Section 7: Joint Consistency Witness for the Structural Necessary Conditions -/

section ConsistencyWitness

/-- A concrete 4-agent, 8-good strictly positive additive profile over `ℤ` that simultaneously
satisfies all structural necessary conditions of `minimal_counterexample_obstructions`:
- `n = 4 ≥ 4`, `m = 8 ≥ n + 4`,
- strictly positive valuations (no zero good, no zero agent, `|supp| = 8 ≥ 3`),
- good `0` is the unique strict favorite of all 4 agents (`10` vs `{1..6}`), blocking any
  injective favorite matching,
- total valuation `33` per agent, blocking half-total goods (`20 < 33`) and singleton dominance
  (`33 - 10 - 6 = 17 > 10`),
- non-bivalued, and `4` distinct agent types (`k ≥ 3`, `¬ IsTwoTypeVal`). -/
def witnessObstructionProfile : Fin 4 → Fin 8 → ℤ
  | ⟨0, _⟩, ⟨0, _⟩ => 10 | ⟨0, _⟩, ⟨1, _⟩ => 6 | ⟨0, _⟩, ⟨2, _⟩ => 5 | ⟨0, _⟩, ⟨3, _⟩ => 4
  | ⟨0, _⟩, ⟨4, _⟩ => 3  | ⟨0, _⟩, ⟨5, _⟩ => 2 | ⟨0, _⟩, ⟨6, _⟩ => 2 | ⟨0, _⟩, ⟨7, _⟩ => 1
  | ⟨1, _⟩, ⟨0, _⟩ => 10 | ⟨1, _⟩, ⟨1, _⟩ => 2 | ⟨1, _⟩, ⟨2, _⟩ => 3 | ⟨1, _⟩, ⟨3, _⟩ => 4
  | ⟨1, _⟩, ⟨4, _⟩ => 5  | ⟨1, _⟩, ⟨5, _⟩ => 6 | ⟨1, _⟩, ⟨6, _⟩ => 1 | ⟨1, _⟩, ⟨7, _⟩ => 2
  | ⟨2, _⟩, ⟨0, _⟩ => 10 | ⟨2, _⟩, ⟨1, _⟩ => 4 | ⟨2, _⟩, ⟨2, _⟩ => 6 | ⟨2, _⟩, ⟨3, _⟩ => 2
  | ⟨2, _⟩, ⟨4, _⟩ => 5  | ⟨2, _⟩, ⟨5, _⟩ => 3 | ⟨2, _⟩, ⟨6, _⟩ => 2 | ⟨2, _⟩, ⟨7, _⟩ => 1
  | ⟨3, _⟩, ⟨0, _⟩ => 10 | ⟨3, _⟩, ⟨1, _⟩ => 3 | ⟨3, _⟩, ⟨2, _⟩ => 2 | ⟨3, _⟩, ⟨3, _⟩ => 6
  | ⟨3, _⟩, ⟨4, _⟩ => 4  | ⟨3, _⟩, ⟨5, _⟩ => 5 | ⟨3, _⟩, ⟨6, _⟩ => 1 | ⟨3, _⟩, ⟨7, _⟩ => 2

lemma witnessObstructionProfile_satisfies_structural_obstructions :
    PosVal witnessObstructionProfile ∧
    (∀ i : Fin 4, ∀ g : Fin 8, ∃ h : Fin 8, h ≠ g ∧
      witnessObstructionProfile i g <
        bundleVal witnessObstructionProfile i ((Finset.univ.erase g).erase h)) ∧
    (¬ ∃ π : Fin 4 ↪ Fin 8, ∀ i g,
      witnessObstructionProfile i g ≤ witnessObstructionProfile i (π i)) ∧
    (¬ ∃ a b : ℤ, IsBivalued witnessObstructionProfile a b) ∧
    ¬ IsTwoTypeVal witnessObstructionProfile := by
  refine ⟨by unfold PosVal; decide, by decide, ?_, ?_, ?_⟩
  · rintro ⟨π, hfav⟩
    -- Good 0 is the UNIQUE strict favorite of BOTH agent 0 and agent 1, contradicting injectivity of π!
    have h0 : π 0 = 0 := by
      have hle := hfav 0 0
      generalize hq : π 0 = q at hle ⊢
      fin_cases q <;> simp_all [witnessObstructionProfile]
    have h1 : π 1 = 0 := by
      have hle := hfav 1 0
      generalize hq : π 1 = q at hle ⊢
      fin_cases q <;> simp_all [witnessObstructionProfile]
    have := π.injective (h0.trans h1.symm)
    exact absurd this (by decide)
  · rintro ⟨a, b, hab⟩
    have h0 := hab 0 0
    have h1 := hab 0 1
    have h2 := hab 0 2
    simp [witnessObstructionProfile] at h0 h1 h2
    omega
  · rintro ⟨u₀, u₁, htwo⟩
    -- Agents 0, 1, 2 are pairwise distinct valuation functions!
    have h01 : witnessObstructionProfile 0 ≠ witnessObstructionProfile 1 := fun h => by
      have := congrFun h 1; simp [witnessObstructionProfile] at this
    have h02 : witnessObstructionProfile 0 ≠ witnessObstructionProfile 2 := fun h => by
      have := congrFun h 1; simp [witnessObstructionProfile] at this
    have h12 : witnessObstructionProfile 1 ≠ witnessObstructionProfile 2 := fun h => by
      have := congrFun h 1; simp [witnessObstructionProfile] at this
    rcases htwo 0 with h0 | h0 <;> rcases htwo 1 with h1 | h1 <;> rcases htwo 2 with h2 | h2
    · exact h01 (h0.trans h1.symm)
    · exact h01 (h0.trans h1.symm)
    · exact h02 (h0.trans h2.symm)
    · exact h12 (h1.trans h2.symm)
    · exact h12 (h1.trans h2.symm)
    · exact h02 (h0.trans h2.symm)
    · exact h01 (h0.trans h1.symm)
    · exact h01 (h0.trans h1.symm)

end ConsistencyWitness

end EfxGoods
