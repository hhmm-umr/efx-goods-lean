/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import EfxGoods.Basic
public import EfxGoods.Classical
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Analysis.Real.Sqrt

/-!
# Multiplicative Approximate EFX (`α-EFX0`) and `α-EFkX0` Allocations

This module formalizes the classical, 2020–2026 frontier, and original multiplicative
approximate EFX existence theorems for indivisible goods under nonnegative additive valuations:

1. **Master Partial-to-Full Allocation (`P2FA`) & Uncontested Critical Goods (`UCG`) Engines**:
   - `IsAlphaEFkX0`: multiplicative `α`-approximate strong `EFkX0` (`k = 1` recovers `IsAlphaEFX0`).
   - `p2fa_isAlphaEFX0_of_no_critical`, `p2fa_isAlphaEFkX0_of_no_critical`, and the sharpened
     bounded-ratio `P2FA` lemma `p2fa_isAlphaEFX0_boundedRatio`.
   - **Plaut–Roughgarden (2018)** `1/2`-EFX0 + `EF1` for all `n ≥ 1, m ≥ 0`
     (`exists_complete_half_EFX0`).
   - **Uncontested Critical Goods (`UCG`)** engine (`ucg_eliminate_critical`) for arbitrary
     `α, β ≥ 0` with `α * (1 + β) ≤ 1`.
2. **Parameterized `Draft-and-Eliminate(τ)` — AMN (2020) `(√5 - 1)/2`-EFX0 & Original
   Personalized `r`-Bounded-Ratio Breakthrough** (all `n ≥ 1, m ≥ 0`).
3. **Ordinal & Top-`k` Approximation Frontier** (Markakis–Santorinaios 2023 + original
   Distinct Top-`k` `((k+1)/(k+2))`-EFX0 for all `k ≥ 1`).
4. **Generalized `G3PA+` (`k ≥ 1`) Engine**:
   - **Filos-Ratsikas–Kalantzis–Wang (2026)** `((k+1)/(k+2))`-EFkX0 for all `k ≥ 2, n, m`
     (including `3/4`-EF2X0 for all `n, m`),
   - **Amanatidis–Filos-Ratsikas–Sgouritsa (2024/2026)** `2/3`-EFX0 for multigraphs & `n ≤ 7`,
   - **FKW (2026)** `2/3`-EFX0 for `n ≤ 8`, and original general-`n` `G3PA+` extensions.
-/

@[expose] public section

namespace EfxGoods

/-! ## Section 1: `α-EFkX0`, Master `P2FA` Framework, `1/2`-EFX0, and `UCG` Engine -/

section P2FAAndUCG

variable {ι γ R : Type*}

/-- Multiplicative `α`-approximate strong envy-freeness up to any `k` goods (`α-EFkX0`). -/
def IsAlphaEFkX0 [DecidableEq γ] [Mul R] [Preorder R]
    (val : ι → Finset γ → R) (α : R) (k : ℕ) (A : PartialAlloc ι γ) : Prop :=
  ∀ i j, ∀ S ⊆ A.bundle j, S.card = k → α * val i (A.bundle j \ S) ≤ val i (A.bundle i)

/-- Personalized `r`-bounded valuation ratio: for every agent `i`, the ratio between any two
goods' values is at most `r` (allows personalized scales per agent and zero-valuation agents). -/
def BoundedRatioVal [Mul R] [LE R] (r : R) (v : ι → γ → R) : Prop :=
  ∀ i g₁ g₂, v i g₁ ≤ r * v i g₂

lemma isAlphaEFkX0_one_iff [DecidableEq γ] [Mul R] [Preorder R]
    (val : ι → Finset γ → R) (α : R) (A : PartialAlloc ι γ) :
    IsAlphaEFkX0 val α 1 A ↔ IsAlphaEFX0 val α A := by
  constructor
  · intro h i j g hg
    exact h i j {g} (Finset.singleton_subset_iff.mpr hg) (Finset.card_singleton g)
  · intro h i j S hS hcard
    obtain ⟨g, rfl⟩ := Finset.card_eq_one.mp hcard
    exact h i j g (Finset.singleton_subset_iff.mp hS)

lemma isAlphaEFkX0_of_isEFkX0 [DecidableEq γ] [Semiring R] [PartialOrder R] [IsOrderedRing R]
    {val : ι → Finset γ → R} {α : R} {k : ℕ} {A : PartialAlloc ι γ}
    (hnonneg : ∀ i S, 0 ≤ val i S) (hα : α ≤ 1) (h : IsEFkX0 val k A) :
    IsAlphaEFkX0 val α k A := by
  intro i j S hS hcard
  calc
    α * val i (A.bundle j \ S) ≤ 1 * val i (A.bundle j \ S) :=
      mul_le_mul_of_nonneg_right hα (hnonneg i _)
    _ = val i (A.bundle j \ S) := one_mul _
    _ ≤ val i (A.bundle i) := h i j S hS hcard

lemma IsAlphaEFkX0.permute [DecidableEq γ] [Mul R] [Preorder R]
    {val : ι → Finset γ → R} {α : R} {k : ℕ} {A : PartialAlloc ι γ} {σ : Equiv.Perm ι}
    (h : IsAlphaEFkX0 val α k A) (himp : ∀ i, val i (A.bundle i) ≤ val i ((A.permute σ).bundle i)) :
    IsAlphaEFkX0 val α k (A.permute σ) := by
  intro i j S hS hcard
  exact le_trans (h i (σ j) S hS hcard) (himp i)

lemma IsAlphaEFkX0.mono_alpha [DecidableEq γ] [Semiring R] [PartialOrder R] [IsOrderedRing R]
    {val : ι → Finset γ → R} {α β : R} {k : ℕ} {A : PartialAlloc ι γ}
    (hnonneg : ∀ i S, 0 ≤ val i S) (hαβ : α ≤ β) (h : IsAlphaEFkX0 val β k A) :
    IsAlphaEFkX0 val α k A :=
  fun i j S hS hcard =>
    le_trans (mul_le_mul_of_nonneg_right hαβ (hnonneg i _)) (h i j S hS hcard)

lemma alpha_le_one_of_mul_one_add_le [Semiring R] [LinearOrder R] [IsStrictOrderedRing R]
    {α β : R} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hαβ : α * (1 + β) ≤ 1) : α ≤ 1 := by
  have h1 : α ≤ α * (1 + β) := by
    have h1β : (1 : R) ≤ 1 + β := le_add_of_nonneg_right hβ
    simpa [mul_one] using mul_le_mul_of_nonneg_left h1β hα
  exact le_trans h1 hαβ

/-- **Master Partial-to-Full Allocation (`P2FA`) Lemma for `α-EFkX0` + `EF1`**
(Markakis–Santorinaios 2023; Amanatidis–Filos-Ratsikas–Sgouritsa 2024; Filos-Ratsikas et al. 2026):
If a partial allocation `A` is `α-EFkX0` and `EF1`, and every unallocated good `g ∈ A.pool` is
non-critical (`v i g ≤ β * bundleVal v i (A.bundle i)`) with `α * (1 + β) ≤ 1`, then Envy-Cycle
Elimination extends `A` to a complete `α-EFkX0`, `EF1`, envy-acyclic allocation in which every
agent weakly improves. -/
theorem p2fa_isAlphaEFkX0_of_no_critical [Fintype ι] [Nonempty ι] [DecidableEq ι]
    [Fintype γ] [DecidableEq γ]
    [CommSemiring R] [LinearOrder R] [IsStrictOrderedRing R]
    {v : ι → γ → R} (hv : NonnegVal v) {α β : R} {k : ℕ}
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hαβ : α * (1 + β) ≤ 1)
    {A : PartialAlloc ι γ}
    (hEFkX : IsAlphaEFkX0 (bundleVal v) α k A)
    (hEF1 : IsEF1 (bundleVal v) A)
    (hcrit : ∀ i, ∀ g ∈ A.pool, v i g ≤ β * bundleVal v i (A.bundle i)) :
    ∃ B : PartialAlloc ι γ,
      B.IsComplete ∧
      (∀ i, bundleVal v i (A.bundle i) ≤ bundleVal v i (B.bundle i)) ∧
      IsAlphaEFkX0 (bundleVal v) α k B ∧
      IsEF1 (bundleVal v) B ∧
      EnvyAcyclic (bundleVal v) B := by
  have hstep : ∀ n : ℕ, ∀ C : PartialAlloc ι γ, C.pool.card = n →
      IsAlphaEFkX0 (bundleVal v) α k C →
      IsEF1 (bundleVal v) C →
      (∀ i, ∀ g ∈ C.pool, v i g ≤ β * bundleVal v i (C.bundle i)) →
      ∃ B : PartialAlloc ι γ,
        B.IsComplete ∧
        (∀ i, bundleVal v i (C.bundle i) ≤ bundleVal v i (B.bundle i)) ∧
        IsAlphaEFkX0 (bundleVal v) α k B ∧
        IsEF1 (bundleVal v) B ∧
        EnvyAcyclic (bundleVal v) B := by
    intro n
    induction n with
    | zero =>
      intro C hcard hC_efkx hC_ef1 _
      obtain ⟨σ, himp, hacyc⟩ := envyCycleElimination (bundleVal v) C
      refine ⟨C.permute σ, ?_, himp, hC_efkx.permute himp, hC_ef1.permute himp, hacyc⟩
      unfold PartialAlloc.IsComplete
      rw [PartialAlloc.pool_permute]
      exact Finset.card_eq_zero.mp hcard
    | succ n ih =>
      intro C hcard hC_efkx hC_ef1 hC_crit
      obtain ⟨σ, himp, hacyc⟩ := envyCycleElimination (bundleVal v) C
      let D := C.permute σ
      have hD_efkx : IsAlphaEFkX0 (bundleVal v) α k D := hC_efkx.permute himp
      have hD_ef1 : IsEF1 (bundleVal v) D := hC_ef1.permute himp
      have hD_pool : D.pool.card = n + 1 := by simpa [D] using hcard
      have hD_crit : ∀ i, ∀ g ∈ D.pool, v i g ≤ β * bundleVal v i (D.bundle i) := by
        intro i g hg
        have hgC : g ∈ C.pool := by simpa [D] using hg
        exact le_trans (hC_crit i g hgC) (mul_le_mul_of_nonneg_left (himp i) hβ)
      obtain ⟨s, hs⟩ := exists_unenvied_of_envyAcyclic hacyc
      have hne_pool : D.pool.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨g, hg⟩ := hne_pool
      let E := D.give s g hg
      have hE_card : E.pool.card = n := by
        have h := D.card_pool_give s g hg
        change E.pool.card + 1 = D.pool.card at h
        omega
      have hE_ge : ∀ i, bundleVal v i (D.bundle i) ≤ bundleVal v i (E.bundle i) := by
        intro i
        by_cases his : i = s
        · subst his
          exact bundleVal_mono hv i (by simp [E])
        · simp [E, his]
      have hE_efkx : IsAlphaEFkX0 (bundleVal v) α k E := by
        intro i j S hS hScard
        by_cases hjs : j = s
        · subst hjs
          have hg_not : g ∉ D.bundle j := D.not_mem_bundle_of_mem_pool hg j
          have hunenv : bundleVal v i (D.bundle j) ≤ bundleVal v i (D.bundle i) :=
            (isUnenvied_iff (bundleVal v) D j).mp hs i
          have hsub : bundleVal v i (E.bundle j \ S) ≤ bundleVal v i (E.bundle j) :=
            bundleVal_mono hv i Finset.sdiff_subset
          have hins : bundleVal v i (E.bundle j) = v i g + bundleVal v i (D.bundle j) := by
            simp [E, bundleVal_insert v i hg_not]
          have hsum : bundleVal v i (E.bundle j) ≤ (1 + β) * bundleVal v i (D.bundle i) := by
            rw [hins, add_mul, one_mul, add_comm]
            exact add_le_add hunenv (hD_crit i g hg)
          calc
            α * bundleVal v i (E.bundle j \ S)
                ≤ α * bundleVal v i (E.bundle j) := mul_le_mul_of_nonneg_left hsub hα
            _ ≤ α * ((1 + β) * bundleVal v i (D.bundle i)) := mul_le_mul_of_nonneg_left hsum hα
            _ = (α * (1 + β)) * bundleVal v i (D.bundle i) := (mul_assoc _ _ _).symm
            _ ≤ 1 * bundleVal v i (D.bundle i) :=
                mul_le_mul_of_nonneg_right hαβ (bundleVal_nonneg hv i _)
            _ = bundleVal v i (D.bundle i) := one_mul _
            _ ≤ bundleVal v i (E.bundle i) := hE_ge i
        · have hS' : S ⊆ D.bundle j := by simpa [E, hjs] using hS
          rw [PartialAlloc.bundle_give_ne D s g hg hjs]
          exact le_trans (hD_efkx i j S hS' hScard) (hE_ge i)
      have hE_ef1 : IsEF1 (bundleVal v) E := by
        intro i j hjne
        by_cases hjs : j = s
        · subst hjs
          refine ⟨g, by simp [E], ?_⟩
          have hg_not : g ∉ D.bundle j := D.not_mem_bundle_of_mem_pool hg j
          have hsdiff : E.bundle j \ {g} = D.bundle j := by
            rw [Finset.sdiff_singleton_eq_erase]
            simp [E, Finset.erase_insert hg_not]
          rw [hsdiff]
          exact le_trans ((isUnenvied_iff (bundleVal v) D j).mp hs i) (hE_ge i)
        · have hjne' : (D.bundle j).Nonempty := by simpa [E, hjs] using hjne
          obtain ⟨h, hh, hle⟩ := hD_ef1 i j hjne'
          refine ⟨h, by simpa [E, hjs] using hh, ?_⟩
          rw [PartialAlloc.bundle_give_ne D s g hg hjs]
          exact le_trans hle (hE_ge i)
      have hE_crit : ∀ i, ∀ x ∈ E.pool, v i x ≤ β * bundleVal v i (E.bundle i) := by
        intro i x hx
        have hxD : x ∈ D.pool := Finset.mem_of_mem_erase (by simpa [E] using hx)
        exact le_trans (hD_crit i x hxD) (mul_le_mul_of_nonneg_left (hE_ge i) hβ)
      obtain ⟨B, hB_comp, hB_ge, hB_efkx, hB_ef1, hB_acyc⟩ := ih E hE_card hE_efkx hE_ef1 hE_crit
      exact ⟨B, hB_comp, fun i => le_trans (himp i) (le_trans (hE_ge i) (hB_ge i)),
        hB_efkx, hB_ef1, hB_acyc⟩
  exact hstep A.pool.card A rfl hEFkX hEF1 hcrit

/-- **Master `P2FA` Lemma for `α-EFX0` + `EF1`** (`k = 1` specialization). -/
theorem p2fa_isAlphaEFX0_of_no_critical [Fintype ι] [Nonempty ι] [DecidableEq ι]
    [Fintype γ] [DecidableEq γ]
    [CommSemiring R] [LinearOrder R] [IsStrictOrderedRing R]
    {v : ι → γ → R} (hv : NonnegVal v) {α β : R}
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hαβ : α * (1 + β) ≤ 1)
    {A : PartialAlloc ι γ}
    (hEFX : IsAlphaEFX0 (bundleVal v) α A)
    (hEF1 : IsEF1 (bundleVal v) A)
    (hcrit : ∀ i, ∀ g ∈ A.pool, v i g ≤ β * bundleVal v i (A.bundle i)) :
    ∃ B : PartialAlloc ι γ,
      B.IsComplete ∧
      (∀ i, bundleVal v i (A.bundle i) ≤ bundleVal v i (B.bundle i)) ∧
      IsAlphaEFX0 (bundleVal v) α B ∧
      IsEF1 (bundleVal v) B ∧
      EnvyAcyclic (bundleVal v) B := by
  obtain ⟨B, h1, h2, h3, h4, h5⟩ :=
    p2fa_isAlphaEFkX0_of_no_critical hv hα hβ hαβ
      ((isAlphaEFkX0_one_iff (bundleVal v) α A).mpr hEFX) hEF1 hcrit
  exact ⟨B, h1, h2, (isAlphaEFkX0_one_iff (bundleVal v) α B).mp h3, h4, h5⟩

/-- **Sharpened Bounded-Ratio `P2FA` Lemma**:
Under personalized `r`-bounded ratio (`∀ i g₁ g₂, v i g₁ ≤ r * v i g₂`, `1 ≤ r`), removing any
item `h ≠ g` from `insert g (D.bundle s)` deducts at least `(1 / r) * v i g`, strengthening the
completion factor from `1 / (1 + β)` to `1 / (1 + (1 - 1/r) * β)`. -/
theorem p2fa_isAlphaEFX0_boundedRatio [Fintype ι] [Nonempty ι] [DecidableEq ι]
    [Fintype γ] [DecidableEq γ]
    [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    {v : ι → γ → R} (hv : NonnegVal v) {r α β : R}
    (hr : 1 ≤ r) (hbr : BoundedRatioVal r v)
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hβ : 0 ≤ β)
    (hαβ : α * (1 + (1 - 1 / r) * β) ≤ 1)
    {A : PartialAlloc ι γ}
    (hEFX : IsAlphaEFX0 (bundleVal v) α A)
    (hEF1 : IsEF1 (bundleVal v) A)
    (hcrit : ∀ i, ∀ g ∈ A.pool, v i g ≤ β * bundleVal v i (A.bundle i)) :
    ∃ B : PartialAlloc ι γ,
      B.IsComplete ∧
      (∀ i, bundleVal v i (A.bundle i) ≤ bundleVal v i (B.bundle i)) ∧
      IsAlphaEFX0 (bundleVal v) α B ∧
      IsEF1 (bundleVal v) B ∧
      EnvyAcyclic (bundleVal v) B := by
  have hr_pos : 0 < r := lt_of_lt_of_le zero_lt_one hr
  have h1r_nonneg : 0 ≤ 1 - 1 / r := by
    rw [sub_nonneg, div_le_one hr_pos]
    exact hr
  have hstep : ∀ n : ℕ, ∀ C : PartialAlloc ι γ, C.pool.card = n →
      IsAlphaEFX0 (bundleVal v) α C →
      IsEF1 (bundleVal v) C →
      (∀ i, ∀ g ∈ C.pool, v i g ≤ β * bundleVal v i (C.bundle i)) →
      ∃ B : PartialAlloc ι γ,
        B.IsComplete ∧
        (∀ i, bundleVal v i (C.bundle i) ≤ bundleVal v i (B.bundle i)) ∧
        IsAlphaEFX0 (bundleVal v) α B ∧
        IsEF1 (bundleVal v) B ∧
        EnvyAcyclic (bundleVal v) B := by
    intro n
    induction n with
    | zero =>
      intro C hcard hC_efx hC_ef1 _
      obtain ⟨σ, himp, hacyc⟩ := envyCycleElimination (bundleVal v) C
      refine ⟨C.permute σ, ?_, himp, hC_efx.permute himp, hC_ef1.permute himp, hacyc⟩
      unfold PartialAlloc.IsComplete
      rw [PartialAlloc.pool_permute]
      exact Finset.card_eq_zero.mp hcard
    | succ n ih =>
      intro C hcard hC_efx hC_ef1 hC_crit
      obtain ⟨σ, himp, hacyc⟩ := envyCycleElimination (bundleVal v) C
      let D := C.permute σ
      have hD_efx : IsAlphaEFX0 (bundleVal v) α D := hC_efx.permute himp
      have hD_ef1 : IsEF1 (bundleVal v) D := hC_ef1.permute himp
      have hD_pool : D.pool.card = n + 1 := by simpa [D] using hcard
      have hD_crit : ∀ i, ∀ g ∈ D.pool, v i g ≤ β * bundleVal v i (D.bundle i) := by
        intro i g hg
        have hgC : g ∈ C.pool := by simpa [D] using hg
        exact le_trans (hC_crit i g hgC) (mul_le_mul_of_nonneg_left (himp i) hβ)
      obtain ⟨s, hs⟩ := exists_unenvied_of_envyAcyclic hacyc
      have hne_pool : D.pool.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨g, hg⟩ := hne_pool
      let E := D.give s g hg
      have hE_card : E.pool.card = n := by
        have h := D.card_pool_give s g hg
        change E.pool.card + 1 = D.pool.card at h
        omega
      have hE_ge : ∀ i, bundleVal v i (D.bundle i) ≤ bundleVal v i (E.bundle i) := by
        intro i
        by_cases his : i = s
        · subst his
          exact bundleVal_mono hv i (by simp [E])
        · simp [E, his]
      have hE_efx : IsAlphaEFX0 (bundleVal v) α E := by
        intro i j h hh
        by_cases hjs : j = s
        · subst hjs
          have hg_not : g ∉ D.bundle j := D.not_mem_bundle_of_mem_pool hg j
          have hunenv : bundleVal v i (D.bundle j) ≤ bundleVal v i (D.bundle i) :=
            (isUnenvied_iff (bundleVal v) D j).mp hs i
          by_cases hhg : h = g
          · subst hhg
            have hsdiff : E.bundle j \ {h} = D.bundle j := by
              rw [Finset.sdiff_singleton_eq_erase]
              simp [E, Finset.erase_insert hg_not]
            rw [hsdiff]
            calc
              α * bundleVal v i (D.bundle j) ≤ 1 * bundleVal v i (D.bundle j) :=
                mul_le_mul_of_nonneg_right hα1 (bundleVal_nonneg hv i _)
              _ = bundleVal v i (D.bundle j) := one_mul _
              _ ≤ bundleVal v i (D.bundle i) := hunenv
              _ ≤ bundleVal v i (E.bundle i) := hE_ge i
          · have hadd := bundleVal_sdiff_singleton_add v i hh
            have hins : bundleVal v i (E.bundle j) = v i g + bundleVal v i (D.bundle j) := by
              simp [E, bundleVal_insert v i hg_not]
            have hdiv : (1 / r) * v i g ≤ v i h := by
              rw [one_div, inv_mul_le_iff₀ hr_pos]
              exact hbr i g h
            have hdiff : v i g - v i h ≤ (1 - 1 / r) * v i g := by
              rw [sub_mul, one_mul]
              exact sub_le_sub_left hdiv _
            have hrem : bundleVal v i (E.bundle j \ {h}) ≤
                (1 + (1 - 1 / r) * β) * bundleVal v i (D.bundle i) := by
              have heq : bundleVal v i (E.bundle j \ {h}) =
                  bundleVal v i (D.bundle j) + (v i g - v i h) := by
                have := hadd
                rw [hins] at this
                exact eq_sub_of_add_eq this |>.trans (by ring)
              rw [heq, add_mul, one_mul, mul_assoc]
              exact add_le_add hunenv
                (le_trans hdiff (mul_le_mul_of_nonneg_left (hD_crit i g hg) h1r_nonneg))
            calc
              α * bundleVal v i (E.bundle j \ {h})
                  ≤ α * ((1 + (1 - 1 / r) * β) * bundleVal v i (D.bundle i)) :=
                    mul_le_mul_of_nonneg_left hrem hα0
              _ = (α * (1 + (1 - 1 / r) * β)) * bundleVal v i (D.bundle i) :=
                    (mul_assoc _ _ _).symm
              _ ≤ 1 * bundleVal v i (D.bundle i) :=
                    mul_le_mul_of_nonneg_right hαβ (bundleVal_nonneg hv i _)
              _ = bundleVal v i (D.bundle i) := one_mul _
              _ ≤ bundleVal v i (E.bundle i) := hE_ge i
        · have hh' : h ∈ D.bundle j := by simpa [E, hjs] using hh
          rw [PartialAlloc.bundle_give_ne D s g hg hjs]
          exact le_trans (hD_efx i j h hh') (hE_ge i)
      have hE_ef1 : IsEF1 (bundleVal v) E := by
        intro i j hjne
        by_cases hjs : j = s
        · subst hjs
          refine ⟨g, by simp [E], ?_⟩
          have hg_not : g ∉ D.bundle j := D.not_mem_bundle_of_mem_pool hg j
          have hsdiff : E.bundle j \ {g} = D.bundle j := by
            rw [Finset.sdiff_singleton_eq_erase]
            simp [E, Finset.erase_insert hg_not]
          rw [hsdiff]
          exact le_trans ((isUnenvied_iff (bundleVal v) D j).mp hs i) (hE_ge i)
        · have hjne' : (D.bundle j).Nonempty := by simpa [E, hjs] using hjne
          obtain ⟨h, hh, hle⟩ := hD_ef1 i j hjne'
          refine ⟨h, by simpa [E, hjs] using hh, ?_⟩
          rw [PartialAlloc.bundle_give_ne D s g hg hjs]
          exact le_trans hle (hE_ge i)
      have hE_crit : ∀ i, ∀ x ∈ E.pool, v i x ≤ β * bundleVal v i (E.bundle i) := by
        intro i x hx
        have hxD : x ∈ D.pool := Finset.mem_of_mem_erase (by simpa [E] using hx)
        exact le_trans (hD_crit i x hxD) (mul_le_mul_of_nonneg_left (hE_ge i) hβ)
      obtain ⟨B, hB_comp, hB_ge, hB_efx, hB_ef1, hB_acyc⟩ := ih E hE_card hE_efx hE_ef1 hE_crit
      exact ⟨B, hB_comp, fun i => le_trans (himp i) (le_trans (hE_ge i) (hB_ge i)),
        hB_efx, hB_ef1, hB_acyc⟩
  exact hstep A.pool.card A rfl hEFX hEF1 hcrit

/-- Helper: one greedy picking round over a list `l` of distinct agents, where each agent picks
their favorite remaining good from the pool (stopping early if the pool runs out). -/
lemma exists_greedy_round [Fintype ι] [DecidableEq ι] [Fintype γ] [DecidableEq γ]
    [AddCommMonoid R] [LinearOrder R] [IsOrderedAddMonoid R]
    (v : ι → γ → R)
    (l : List ι) (hl : l.Nodup) (A : PartialAlloc ι γ) :
    ∃ B : PartialAlloc ι γ,
      B.pool ⊆ A.pool ∧
      (∀ i, i ∉ l → B.bundle i = A.bundle i) ∧
      (∀ i ∈ l, B.bundle i = A.bundle i ∨
        ∃ g ∈ A.pool, g ∉ B.pool ∧ B.bundle i = insert g (A.bundle i) ∧
          ∀ x ∈ B.pool, v i x ≤ v i g) ∧
      (∀ i ∈ l, B.pool.Nonempty →
        ∃ g ∈ A.pool, g ∉ B.pool ∧ B.bundle i = insert g (A.bundle i) ∧
          ∀ x ∈ B.pool, v i x ≤ v i g) ∧
      (∀ i ∈ l, ∀ j ∈ l, ∀ a b, (ha : a < l.length) → (hb : b < l.length) →
        l[a] = i → l[b] = j → a < b →
        ∀ g ∈ B.bundle j \ A.bundle j,
          ∃ h ∈ B.bundle i \ A.bundle i, v i g ≤ v i h) := by
  induction l generalizing A with
  | nil =>
    refine ⟨A, Finset.Subset.refl _, fun _ _ => rfl, ?_, ?_, ?_⟩
    · intro _ hi; simp at hi
    · intro _ hi; simp at hi
    · intro _ hi; simp at hi
  | cons a tl ih =>
    rw [List.nodup_cons] at hl
    obtain ⟨ha_not, htl⟩ := hl
    by_cases hne : A.pool.Nonempty
    · obtain ⟨g, hg_mem, hg_max⟩ := A.pool.exists_max_image (fun x => v a x) hne
      let A₁ := A.give a g hg_mem
      have hg_not_bundle : g ∉ A.bundle a := A.not_mem_bundle_of_mem_pool hg_mem a
      have hA₁_pool : A₁.pool = A.pool.erase g := A.pool_give a g hg_mem
      obtain ⟨B, hB_sub, hB_out, hB_mem, hB_ne, hB_ord⟩ := ih htl A₁
      have hB_sub_A : B.pool ⊆ A.pool := hB_sub.trans (by rw [hA₁_pool]; exact Finset.erase_subset _ _)
      have hg_not_B : g ∉ B.pool := fun h => by
        have := hB_sub h
        rw [hA₁_pool] at this
        exact (Finset.mem_erase.mp this).1 rfl
      have hBa : B.bundle a = insert g (A.bundle a) := by
        rw [hB_out a ha_not]
        simp [A₁]
      refine ⟨B, hB_sub_A, ?_, ?_, ?_, ?_⟩
      · intro i hi
        have hia : i ≠ a := fun h => hi (h ▸ List.mem_cons_self)
        have hitl : i ∉ tl := fun h => hi (List.mem_cons_of_mem a h)
        rw [hB_out i hitl, PartialAlloc.bundle_give_ne A a g hg_mem hia]
      · intro i hi
        rcases List.mem_cons.mp hi with rfl | hitl
        · right
          refine ⟨g, hg_mem, hg_not_B, hBa, fun x hx => hg_max x (hB_sub_A hx)⟩
        · have hia : i ≠ a := fun h => ha_not (h ▸ hitl)
          have hA₁i : A₁.bundle i = A.bundle i := PartialAlloc.bundle_give_ne A a g hg_mem hia
          rcases hB_mem i hitl with heq | ⟨g', hg'A₁, hg'B, hBi, hmax⟩
          · left; rw [heq, hA₁i]
          · right
            have hg'A : g' ∈ A.pool := Finset.mem_of_mem_erase (by rwa [← hA₁_pool])
            exact ⟨g', hg'A, hg'B, by rwa [hA₁i] at hBi, hmax⟩
      · intro i hi hBne
        rcases List.mem_cons.mp hi with rfl | hitl
        · exact ⟨g, hg_mem, hg_not_B, hBa, fun x hx => hg_max x (hB_sub_A hx)⟩
        · have hia : i ≠ a := fun h => ha_not (h ▸ hitl)
          have hA₁i : A₁.bundle i = A.bundle i := PartialAlloc.bundle_give_ne A a g hg_mem hia
          obtain ⟨g', hg'A₁, hg'B, hBi, hmax⟩ := hB_ne i hitl hBne
          have hg'A : g' ∈ A.pool := Finset.mem_of_mem_erase (by rwa [← hA₁_pool])
          exact ⟨g', hg'A, hg'B, by rwa [hA₁i] at hBi, hmax⟩
      · intro i hi j hj p q hp hq hlp hlq hpq x hx
        cases p with
        | zero =>
          have hia : a = i := by simpa using hlp
          subst hia
          cases q with
          | zero => omega
          | succ q' =>
            have hjtl : j ∈ tl := by
              have : tl[q']'(by simpa using hq) = j := by simpa using hlq
              exact this ▸ List.getElem_mem _
            have hja : j ≠ a := fun h => ha_not (h ▸ hjtl)
            have hA₁j : A₁.bundle j = A.bundle j := PartialAlloc.bundle_give_ne A a g hg_mem hja
            have hx_pool : x ∈ A.pool := by
              rcases hB_mem j hjtl with heq | ⟨g', hg'A₁, _, hBj, _⟩
              · rw [heq, hA₁j, Finset.sdiff_self] at hx
                simp at hx
              · rw [hBj, hA₁j, Finset.mem_sdiff, Finset.mem_insert] at hx
                rcases hx.1 with rfl | hmem
                · exact Finset.mem_of_mem_erase (by rwa [← hA₁_pool])
                · exact absurd hmem hx.2
            refine ⟨g, ?_, hg_max x hx_pool⟩
            rw [hBa, Finset.mem_sdiff]
            exact ⟨Finset.mem_insert_self g _, hg_not_bundle⟩
        | succ p' =>
          cases q with
          | zero => omega
          | succ q' =>
            have hitl : i ∈ tl := by
              have : tl[p']'(by simpa using hp) = i := by simpa using hlp
              exact this ▸ List.getElem_mem _
            have hjtl : j ∈ tl := by
              have : tl[q']'(by simpa using hq) = j := by simpa using hlq
              exact this ▸ List.getElem_mem _
            have hia : i ≠ a := fun h => ha_not (h ▸ hitl)
            have hja : j ≠ a := fun h => ha_not (h ▸ hjtl)
            have hA₁i : A₁.bundle i = A.bundle i := PartialAlloc.bundle_give_ne A a g hg_mem hia
            have hA₁j : A₁.bundle j = A.bundle j := PartialAlloc.bundle_give_ne A a g hg_mem hja
            obtain ⟨y, hy, hle⟩ := hB_ord i hitl j hjtl p' q' (by simpa using hp) (by simpa using hq)
              (by simpa using hlp) (by simpa using hlq) (by omega)
              x (by rwa [hA₁j])
            exact ⟨y, by rwa [hA₁i] at hy, hle⟩
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      refine ⟨A, Finset.Subset.refl _, fun _ _ => rfl, fun _ _ => Or.inl rfl, ?_, ?_⟩
      · intro _ _ hBne
        rw [hne] at hBne
        simp at hBne
      · intro _ _ _ _ _ _ _ _ _ _ _ x hx
        rw [Finset.sdiff_self] at hx
        simp at hx

/-- **Plaut–Roughgarden (2018) `1/2`-EFX0 + `EF1` Existence Theorem**:
Every finite nonnegative additive goods instance admits a complete allocation that is
simultaneously `(1/2)`-`IsAlphaEFX0`, `IsEF1`, and `EnvyAcyclic`. -/
theorem exists_complete_half_EFX0 [Fintype ι] [Nonempty ι] [DecidableEq ι]
    [Fintype γ] [DecidableEq γ]
    [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    {v : ι → γ → R} (hv : NonnegVal v) :
    ∃ A : PartialAlloc ι γ,
      A.IsComplete ∧
      IsAlphaEFX0 (bundleVal v) (1 / 2) A ∧
      IsEF1 (bundleVal v) A ∧
      EnvyAcyclic (bundleVal v) A := by
  let l : List ι := (Finset.univ : Finset ι).toList
  have hl : l.Nodup := Finset.nodup_toList _
  obtain ⟨S, _, _, hS_mem, hS_ne, _⟩ := exists_greedy_round v l hl (PartialAlloc.empty (ι := ι) (γ := γ))
  have hS_card : ∀ i, (S.bundle i).card ≤ 1 := by
    intro i
    have hi : i ∈ l := Finset.mem_toList.mpr (Finset.mem_univ i)
    rcases hS_mem i hi with heq | ⟨g, _, _, hSi, _⟩
    · simp [heq]
    · simp [hSi]
  have hS_efx0 : IsEFX0 (bundleVal v) S := by
    intro i j g hg
    have hcard : (S.bundle j).card ≤ 1 := hS_card j
    have hge1 : 1 ≤ (S.bundle j).card := Finset.card_pos.mpr ⟨g, hg⟩
    have heq1 : (S.bundle j).card = 1 := le_antisymm hcard hge1
    obtain ⟨x, hx⟩ := Finset.card_eq_one.mp heq1
    have hgx : g = x := Finset.mem_singleton.mp (hx ▸ hg)
    rw [hx, hgx, Finset.sdiff_self, bundleVal_empty]
    exact bundleVal_nonneg hv i _
  have hhalf_nonneg : (0 : R) ≤ 1 / 2 := div_nonneg zero_le_one (by norm_num)
  have hhalf_le_one : (1 / 2 : R) ≤ 1 := by
    rw [div_le_one (by norm_num : (0 : R) < 2)]
    norm_num
  have hS_efx : IsAlphaEFX0 (bundleVal v) (1 / 2) S := by
    have h1 : IsAlphaEFX0 (bundleVal v) 1 S := (isAlphaEFX0_one_iff (bundleVal v) S).mpr hS_efx0
    exact h1.mono_alpha (fun i B => bundleVal_nonneg hv i B) hhalf_le_one
  have hS_ef1 : IsEF1 (bundleVal v) S := hS_efx0.toIsEF1
  have hS_crit : ∀ i, ∀ g ∈ S.pool, v i g ≤ 1 * bundleVal v i (S.bundle i) := by
    intro i g hg
    have hi : i ∈ l := Finset.mem_toList.mpr (Finset.mem_univ i)
    obtain ⟨gᵢ, _, _, hSi, hmax⟩ := hS_ne i hi ⟨g, hg⟩
    rw [one_mul, hSi]
    simpa using hmax g hg
  have hprod : (1 / 2 : R) * (1 + 1) ≤ 1 := by
    have h2 : (1 : R) + 1 = 2 := by norm_num
    rw [h2, one_div_mul_cancel (by norm_num : (2 : R) ≠ 0)]
  obtain ⟨B, hcomp, _, hEFX, hEF1, hacyc⟩ :=
    p2fa_isAlphaEFX0_of_no_critical hv (α := (1 / 2 : R)) (β := 1)
      hhalf_nonneg zero_le_one hprod hS_efx hS_ef1 hS_crit
  exact ⟨B, hcomp, hEFX, hEF1, hacyc⟩

/-- **Uncontested Critical Goods (`UCG`) Elimination Engine**
(Amanatidis–Filos-Ratsikas–Sgouritsa 2024, generalized to arbitrary `α, β ≥ 0` with
`α * (1 + β) ≤ 1`):
If `A` is a partial `α-EFX0` allocation such that no pool good is `β`-critical for two distinct
agents, then `UCG` produces a partial `α-EFX0` allocation `B` with `B.pool ⊆ A.pool`, every agent
weakly improved, and no `β`-critical goods remaining in `B.pool`. -/
theorem ucg_eliminate_critical [Fintype ι] [Nonempty ι] [DecidableEq ι]
    [Fintype γ] [DecidableEq γ]
    [CommSemiring R] [LinearOrder R] [IsStrictOrderedRing R]
    {v : ι → γ → R} (hv : NonnegVal v) {α β : R}
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hαβ : α * (1 + β) ≤ 1)
    {A : PartialAlloc ι γ}
    (hEFX : IsAlphaEFX0 (bundleVal v) α A)
    (hUnc : ∀ g ∈ A.pool, ∀ i j,
      β * bundleVal v i (A.bundle i) < v i g →
      β * bundleVal v j (A.bundle j) < v j g → i = j) :
    ∃ B : PartialAlloc ι γ,
      B.pool ⊆ A.pool ∧
      (∀ i, bundleVal v i (A.bundle i) ≤ bundleVal v i (B.bundle i)) ∧
      IsAlphaEFX0 (bundleVal v) α B ∧
      (∀ i, ∀ g ∈ B.pool, v i g ≤ β * bundleVal v i (B.bundle i)) := by
  have hα1 : α ≤ 1 := alpha_le_one_of_mul_one_add_le hα hβ hαβ
  have hstep : ∀ n : ℕ, ∀ C : PartialAlloc ι γ, C.pool.card = n →
      IsAlphaEFX0 (bundleVal v) α C →
      (∀ g ∈ C.pool, ∀ i j,
        β * bundleVal v i (C.bundle i) < v i g →
        β * bundleVal v j (C.bundle j) < v j g → i = j) →
      ∃ B : PartialAlloc ι γ,
        B.pool ⊆ C.pool ∧
        (∀ i, bundleVal v i (C.bundle i) ≤ bundleVal v i (B.bundle i)) ∧
        IsAlphaEFX0 (bundleVal v) α B ∧
        (∀ i, ∀ g ∈ B.pool, v i g ≤ β * bundleVal v i (B.bundle i)) := by
    intro n
    induction n with
    | zero =>
      intro C hcard hC_efx _
      refine ⟨C, Finset.Subset.refl _, fun _ => le_rfl, hC_efx, ?_⟩
      intro i g hg
      have hemp : C.pool = ∅ := Finset.card_eq_zero.mp hcard
      rw [hemp] at hg
      simp at hg
    | succ n ih =>
      intro C hcard hC_efx hC_unc
      obtain ⟨σ, himp, hacyc⟩ := envyCycleElimination (bundleVal v) C
      let D := C.permute σ
      have hD_efx : IsAlphaEFX0 (bundleVal v) α D := hC_efx.permute himp
      have hD_pool : D.pool = C.pool := C.pool_permute σ
      have hD_unc : ∀ g ∈ D.pool, ∀ i j,
          β * bundleVal v i (D.bundle i) < v i g →
          β * bundleVal v j (D.bundle j) < v j g → i = j := by
        intro g hg i j hi hj
        have hgC : g ∈ C.pool := by rwa [← hD_pool]
        exact hC_unc g hgC i j
          (lt_of_le_of_lt (mul_le_mul_of_nonneg_left (himp i) hβ) hi)
          (lt_of_le_of_lt (mul_le_mul_of_nonneg_left (himp j) hβ) hj)
      by_cases hex : ∃ g ∈ D.pool, ∃ i, β * bundleVal v i (D.bundle i) < v i g
      · obtain ⟨g, hg, i, hi_crit⟩ := hex
        obtain ⟨s, hs_unenv, hreach⟩ := exists_unenvied_reaching_of_envyAcyclic hacyc i
        have hg_not : g ∉ D.bundle s := D.not_mem_bundle_of_mem_pool hg s
        have hother_efx : ∀ j, j ≠ i → ∀ h ∈ insert g (D.bundle s),
            α * bundleVal v j (insert g (D.bundle s) \ {h}) ≤ bundleVal v j (D.bundle j) := by
          intro j hji h _
          have hj_not_crit : v j g ≤ β * bundleVal v j (D.bundle j) := by
            by_contra hlt
            push Not at hlt
            exact hji (hD_unc g hg j i hlt hi_crit)
          have hunenv : bundleVal v j (D.bundle s) ≤ bundleVal v j (D.bundle j) :=
            (isUnenvied_iff (bundleVal v) D s).mp hs_unenv j
          have hsub : bundleVal v j (insert g (D.bundle s) \ {h}) ≤
              bundleVal v j (insert g (D.bundle s)) := bundleVal_mono hv j Finset.sdiff_subset
          have hins : bundleVal v j (insert g (D.bundle s)) =
              v j g + bundleVal v j (D.bundle s) := bundleVal_insert v j hg_not
          have hsum : bundleVal v j (insert g (D.bundle s)) ≤
              (1 + β) * bundleVal v j (D.bundle j) := by
            rw [hins, add_mul, one_mul, add_comm]
            exact add_le_add hunenv hj_not_crit
          calc
            α * bundleVal v j (insert g (D.bundle s) \ {h})
                ≤ α * bundleVal v j (insert g (D.bundle s)) :=
                  mul_le_mul_of_nonneg_left hsub hα
            _ ≤ α * ((1 + β) * bundleVal v j (D.bundle j)) :=
                  mul_le_mul_of_nonneg_left hsum hα
            _ = (α * (1 + β)) * bundleVal v j (D.bundle j) := (mul_assoc _ _ _).symm
            _ ≤ 1 * bundleVal v j (D.bundle j) :=
                  mul_le_mul_of_nonneg_right hαβ (bundleVal_nonneg hv j _)
            _ = bundleVal v j (D.bundle j) := one_mul _
        by_cases hpref : bundleVal v i (insert g (D.bundle s)) ≤ bundleVal v i (D.bundle i)
        · -- Give `g` directly to `s`
          let E := D.give s g hg
          have hE_card : E.pool.card = n := by
            have h := D.card_pool_give s g hg
            change E.pool.card + 1 = D.pool.card at h
            rw [hD_pool, hcard] at h
            omega
          have hE_ge : ∀ j, bundleVal v j (D.bundle j) ≤ bundleVal v j (E.bundle j) := by
            intro j
            by_cases hjs : j = s
            · subst hjs; exact bundleVal_mono hv j (by simp [E])
            · simp [E, hjs]
          have hE_efx : IsAlphaEFX0 (bundleVal v) α E := by
            intro j k h hh
            by_cases hks : k = s
            · subst hks
              simp only [E, PartialAlloc.bundle_give_self] at hh ⊢
              by_cases hji : j = i
              · subst hji
                calc
                  α * bundleVal v j (insert g (D.bundle k) \ {h})
                      ≤ 1 * bundleVal v j (insert g (D.bundle k) \ {h}) :=
                        mul_le_mul_of_nonneg_right hα1 (bundleVal_nonneg hv j _)
                  _ = bundleVal v j (insert g (D.bundle k) \ {h}) := one_mul _
                  _ ≤ bundleVal v j (insert g (D.bundle k)) :=
                        bundleVal_mono hv j Finset.sdiff_subset
                  _ ≤ bundleVal v j (D.bundle j) := hpref
                  _ ≤ bundleVal v j (E.bundle j) := hE_ge j
              · exact le_trans (hother_efx j hji h hh) (hE_ge j)
            · have hh' : h ∈ D.bundle k := by simpa [E, hks] using hh
              rw [PartialAlloc.bundle_give_ne D s g hg hks]
              exact le_trans (hD_efx j k h hh') (hE_ge j)
          have hE_sub : E.pool ⊆ D.pool := by
            rw [PartialAlloc.pool_give]
            exact Finset.erase_subset _ _
          have hE_unc : ∀ x ∈ E.pool, ∀ a b,
              β * bundleVal v a (E.bundle a) < v a x →
              β * bundleVal v b (E.bundle b) < v b x → a = b := by
            intro x hx a b ha hb
            exact hD_unc x (hE_sub hx) a b
              (lt_of_le_of_lt (mul_le_mul_of_nonneg_left (hE_ge a) hβ) ha)
              (lt_of_le_of_lt (mul_le_mul_of_nonneg_left (hE_ge b) hβ) hb)
          obtain ⟨B, hB_sub, hB_ge, hB_efx, hB_crit⟩ := ih E hE_card hE_efx hE_unc
          exact ⟨B, hB_sub.trans (hE_sub.trans (by rw [hD_pool])),
            fun j => le_trans (himp j) (le_trans (hE_ge j) (hB_ge j)), hB_efx, hB_crit⟩
        · -- Shift along simple envy path `p = [s, ..., i]` via `(D.give s g hg).permute p.formPerm`
          push Not at hpref
          obtain ⟨p, hp_nodup, hp_ne, hp_head, hp_last, hp_edges⟩ :=
            exists_nodup_path_of_reflTransGen hreach
          let E₀ := D.give s g hg
          let E := E₀.permute p.formPerm
          have hE_card : E.pool.card = n := by
            have h := D.card_pool_give s g hg
            change E₀.pool.card + 1 = D.pool.card at h
            have heq : E.pool = E₀.pool := E₀.pool_permute p.formPerm
            rw [heq]
            rw [hD_pool, hcard] at h
            omega
          have hp0_eq : p[0]'hp_ne = s := hp_head
          have hplast_eq : p[p.length - 1]'(Nat.sub_lt hp_ne Nat.zero_lt_one) = i := hp_last
          have hfp_i : p.formPerm i = s := by
            have hidx : p.length - 1 < p.length := Nat.sub_lt hp_ne Nat.zero_lt_one
            have hfp := List.formPerm_apply_getElem p hp_nodup (p.length - 1) hidx
            have hmod : (p.length - 1 + 1) % p.length = 0 := by
              rw [Nat.sub_add_cancel hp_ne, Nat.mod_self]
            simpa [hplast_eq, hmod, hp0_eq] using hfp
          have hE_ge : ∀ j, bundleVal v j (D.bundle j) ≤ bundleVal v j (E.bundle j) := by
            intro j
            by_cases hjp : j ∈ p
            · obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem hjp
              have hfp := List.formPerm_apply_getElem p hp_nodup t ht
              by_cases hlast : t = p.length - 1
              · subst hlast
                have hmod : (p.length - 1 + 1) % p.length = 0 := by
                  rw [Nat.sub_add_cancel hp_ne, Nat.mod_self]
                have hfp' : p.formPerm i = s := by simpa [hplast_eq, hmod, hp0_eq] using hfp
                simp only [hplast_eq, E, PartialAlloc.bundle_permute, hfp', E₀,
                  PartialAlloc.bundle_give_self]
                exact le_of_lt hpref
              · have ht1 : t + 1 < p.length := by omega
                have hmod : (t + 1) % p.length = t + 1 := Nat.mod_eq_of_lt ht1
                have hne_s : p[t + 1]'ht1 ≠ s := by
                  intro heq
                  rw [← hp0_eq] at heq
                  have := (List.nodup_iff_injective_getElem.mp hp_nodup)
                    (a₁ := ⟨t + 1, ht1⟩) (a₂ := ⟨0, hp_ne⟩) heq
                  simp at this
                have hedge : Envies (bundleVal v) D (p[t]'ht) (p[t + 1]'ht1) := hp_edges t ht1
                simp only [E, PartialAlloc.bundle_permute, hfp, hmod, E₀,
                  PartialAlloc.bundle_give_ne D s g hg hne_s]
                exact le_of_lt hedge
            · have hfp : p.formPerm j = j := List.formPerm_apply_of_notMem hjp
              have hjs : j ≠ s := fun h => hjp (h ▸ hp0_eq ▸ List.getElem_mem _)
              simp only [E, PartialAlloc.bundle_permute, hfp, E₀,
                PartialAlloc.bundle_give_ne D s g hg hjs]
              exact le_rfl
          have hE_efx : IsAlphaEFX0 (bundleVal v) α E := by
            intro j k h hh
            by_cases hki : k = i
            · subst hki
              have hEk : E.bundle k = insert g (D.bundle s) := by
                simp [E, hfp_i, E₀]
              rw [hEk] at hh ⊢
              by_cases hjk : j = k
              · subst hjk
                rw [hEk]
                calc
                  α * bundleVal v j (insert g (D.bundle s) \ {h})
                      ≤ 1 * bundleVal v j (insert g (D.bundle s) \ {h}) :=
                        mul_le_mul_of_nonneg_right hα1 (bundleVal_nonneg hv j _)
                  _ = bundleVal v j (insert g (D.bundle s) \ {h}) := one_mul _
                  _ ≤ bundleVal v j (insert g (D.bundle s)) :=
                        bundleVal_mono hv j Finset.sdiff_subset
              · exact le_trans (hother_efx j hjk h hh) (hE_ge j)
            · have hne_s : p.formPerm k ≠ s := by
                intro heq
                exact hki (p.formPerm.injective (heq.trans hfp_i.symm))
              have hEk : E.bundle k = D.bundle (p.formPerm k) := by
                simp [E, E₀, PartialAlloc.bundle_give_ne D s g hg hne_s]
              rw [hEk] at hh ⊢
              exact le_trans (hD_efx j (p.formPerm k) h hh) (hE_ge j)
          have hE_sub : E.pool ⊆ D.pool := by
            rw [PartialAlloc.pool_permute, PartialAlloc.pool_give]
            exact Finset.erase_subset _ _
          have hE_unc : ∀ x ∈ E.pool, ∀ a b,
              β * bundleVal v a (E.bundle a) < v a x →
              β * bundleVal v b (E.bundle b) < v b x → a = b := by
            intro x hx a b ha hb
            exact hD_unc x (hE_sub hx) a b
              (lt_of_le_of_lt (mul_le_mul_of_nonneg_left (hE_ge a) hβ) ha)
              (lt_of_le_of_lt (mul_le_mul_of_nonneg_left (hE_ge b) hβ) hb)
          obtain ⟨B, hB_sub, hB_ge, hB_efx, hB_crit⟩ := ih E hE_card hE_efx hE_unc
          exact ⟨B, hB_sub.trans (hE_sub.trans (by rw [hD_pool])),
            fun j => le_trans (himp j) (le_trans (hE_ge j) (hB_ge j)), hB_efx, hB_crit⟩
      · push Not at hex
        exact ⟨D, by rw [hD_pool], himp, hD_efx, fun i g hg => hex g hg i⟩
  exact hstep A.pool.card A rfl hEFX hUnc

end P2FAAndUCG

/-! ## Section 2: Parameterized `Draft-and-Eliminate(τ)` — AMN (2020) `(√5 - 1)/2`-EFX0 &
Personalized `r`-Bounded-Ratio Breakthrough -/

section DraftAndEliminate

variable {ι γ R : Type*}

/-- Any finite set `S` with an injective `ℕ`-timestamp function `ts` can be enumerated in
strictly decreasing timestamp order as a `Nodup` list. -/
lemma exists_decreasing_list_of_inj [DecidableEq ι] (S : Finset ι) (ts : ι → ℕ)
    (hinj : ∀ x ∈ S, ∀ y ∈ S, ts x = ts y → x = y) :
    ∃ l : List ι,
      l.Nodup ∧
      (∀ x, x ∈ l ↔ x ∈ S) ∧
      (∀ a b, (ha : a < l.length) → (hb : b < l.length) → a < b → ts l[b] < ts l[a]) := by
  have haux : ∀ n : ℕ, ∀ T : Finset ι, T.card = n →
      (∀ x ∈ T, ∀ y ∈ T, ts x = ts y → x = y) →
      ∃ l : List ι,
        l.Nodup ∧
        (∀ x, x ∈ l ↔ x ∈ T) ∧
        (∀ a b, (ha : a < l.length) → (hb : b < l.length) → a < b → ts l[b] < ts l[a]) := by
    intro n
    induction n with
    | zero =>
      intro T hcard _
      refine ⟨[], List.nodup_nil, ?_, ?_⟩
      · intro x; simp [Finset.card_eq_zero.mp hcard]
      · intro a _ ha; simp at ha
    | succ n ih =>
      intro T hcard hTinj
      have hne : T.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨m, hm_mem, hm_max⟩ := T.exists_max_image ts hne
      let T' := T.erase m
      have hcard' : T'.card = n := by
        have h := Finset.card_erase_add_one hm_mem
        change T'.card + 1 = T.card at h
        omega
      have hT'inj : ∀ x ∈ T', ∀ y ∈ T', ts x = ts y → x = y := fun x hx y hy =>
        hTinj x (Finset.mem_of_mem_erase hx) y (Finset.mem_of_mem_erase hy)
      obtain ⟨tl, htl_nodup, htl_mem, htl_dec⟩ := ih T' hcard' hT'inj
      have hm_not_tl : m ∉ tl := fun h => by
        have := (htl_mem m).mp h
        exact (Finset.mem_erase.mp this).1 rfl
      refine ⟨m :: tl, List.nodup_cons.mpr ⟨hm_not_tl, htl_nodup⟩, ?_, ?_⟩
      · intro x
        simp only [List.mem_cons, htl_mem, T', Finset.mem_erase]
        constructor
        · rintro (rfl | ⟨_, hx⟩)
          · exact hm_mem
          · exact hx
        · intro hx
          by_cases hxm : x = m
          · exact Or.inl hxm
          · exact Or.inr ⟨hxm, hx⟩
      · intro a b ha hb hab
        cases a with
        | zero =>
          cases b with
          | zero => omega
          | succ b' =>
            have hmem_b' : tl[b']'(by simpa using hb) ∈ T' :=
              (htl_mem _).mp (List.getElem_mem _)
            have hne_m : tl[b']'(by simpa using hb) ≠ m := (Finset.mem_erase.mp hmem_b').1
            have hmem_T : tl[b']'(by simpa using hb) ∈ T := Finset.mem_of_mem_erase hmem_b'
            have hle : ts (tl[b']'(by simpa using hb)) ≤ ts m := hm_max _ hmem_T
            have hts_ne : ts (tl[b']'(by simpa using hb)) ≠ ts m := fun heq =>
              hne_m (hTinj _ hmem_T m hm_mem heq)
            simpa using lt_of_le_of_ne hle hts_ne
        | succ a' =>
          cases b with
          | zero => omega
          | succ b' =>
            simpa using htl_dec a' b' (by simpa using ha) (by simpa using hb) (by omega)
  exact haux S.card S rfl hinj

/-- **Parameterized AMN Preprocessing (`τ > 1`)**:
Whenever `|ι| ≤ |γ|` and `1 < τ`, produces a partition `L ⊆ ι`, an injective Round-1 assignment
`h : ι → γ` (with remaining pool `M = univ \ h(univ)`), and injective timestamps `ts` on `Lᶜ`
satisfying all five Amanatidis–Markakis–Ntokos (2020) inequalities. -/
theorem exists_amn_preprocess [Fintype ι] [DecidableEq ι] [Fintype γ] [DecidableEq γ]
    [Semiring R] [LinearOrder R] [IsStrictOrderedRing R]
    {v : ι → γ → R} (hv : NonnegVal v) {τ : R} (hτ : 1 < τ)
    (hcard : Fintype.card ι ≤ Fintype.card γ) :
    ∃ (L : Finset ι) (h : ι → γ) (ts : ι → ℕ),
      Function.Injective h ∧
      (∀ x ∉ L, ∀ y ∉ L, ts x = ts y → x = y) ∧
      (∀ i ∈ L, ∀ g ∈ Finset.univ \ Finset.univ.image h, τ * v i g ≤ v i (h i)) ∧
      (∀ i ∈ L, ∀ j ∉ L, v i (h j) ≤ v i (h i)) ∧
      (∀ i ∉ L, ∀ j ∉ L, ts j < ts i → v i (h j) ≤ τ * v i (h i)) ∧
      (∀ i ∉ L, ∀ j ∉ L, ts i < ts j → v i (h j) ≤ v i (h i)) ∧
      (∀ i ∉ L, ∀ g ∈ Finset.univ \ Finset.univ.image h, v i g ≤ v i (h i)) := by
  classical
  let N := Fintype.card ι
  have hτ_le : (1 : R) ≤ τ := le_of_lt hτ
  have hτ_nonneg : (0 : R) ≤ τ := le_trans zero_le_one hτ_le
  -- Inductive loop over `measure = (N - L.card) * (N + 1) + A.card`
  have hloop : ∀ m : ℕ,
      ∀ (L A : Finset ι) (h : ι → γ) (ts : ι → ℕ) (t : ℕ),
        (N - L.card) * (N + 1) + A.card = m →
        Disjoint L A →
        (∀ x ∈ Aᶜ, ∀ y ∈ Aᶜ, h x = h y → x = y) →
        (∀ x ∈ Finset.univ \ (L ∪ A), ts x < t) →
        (∀ x ∈ Finset.univ \ (L ∪ A), ∀ y ∈ Finset.univ \ (L ∪ A), ts x = ts y → x = y) →
        (∀ i ∈ L, ∀ g ∈ Finset.univ \ Aᶜ.image h, τ * v i g ≤ v i (h i)) →
        (∀ i ∈ L, ∀ j ∈ Finset.univ \ (L ∪ A), v i (h j) ≤ v i (h i)) →
        (∀ i ∈ Finset.univ \ (L ∪ A), ∀ j ∈ Finset.univ \ (L ∪ A),
          ts j < ts i → v i (h j) ≤ τ * v i (h i)) →
        (∀ i ∈ Finset.univ \ (L ∪ A), ∀ j ∈ Finset.univ \ (L ∪ A),
          ts i < ts j → v i (h j) ≤ v i (h i)) →
        (∀ i ∈ Finset.univ \ (L ∪ A), ∀ g ∈ Finset.univ \ Aᶜ.image h, v i g ≤ v i (h i)) →
        ∃ (L' : Finset ι) (h' : ι → γ) (ts' : ι → ℕ),
          Function.Injective h' ∧
          (∀ x ∉ L', ∀ y ∉ L', ts' x = ts' y → x = y) ∧
          (∀ i ∈ L', ∀ g ∈ Finset.univ \ Finset.univ.image h', τ * v i g ≤ v i (h' i)) ∧
          (∀ i ∈ L', ∀ j ∉ L', v i (h' j) ≤ v i (h' i)) ∧
          (∀ i ∉ L', ∀ j ∉ L', ts' j < ts' i → v i (h' j) ≤ τ * v i (h' i)) ∧
          (∀ i ∉ L', ∀ j ∉ L', ts' i < ts' j → v i (h' j) ≤ v i (h' i)) ∧
          (∀ i ∉ L', ∀ g ∈ Finset.univ \ Finset.univ.image h', v i g ≤ v i (h' i)) := by
    intro m
    induction m using Nat.strongRecOn with
    | ind m ih =>
      intro L A h ts t hm hdisj hinj hts_lt hts_inj hL_M hL_R hR_lt hR_gt hR_M
      let Rset : Finset ι := Finset.univ \ (L ∪ A)
      let M : Finset γ := Finset.univ \ Aᶜ.image h
      by_cases hA : A.Nonempty
      · obtain ⟨i, hiA⟩ := hA
        have hi_not_L : i ∉ L := Finset.disjoint_right.mp hdisj hiA
        have hi_not_Ac : i ∉ Aᶜ := by simp [hiA]
        -- Show `M` is nonempty since `Aᶜ.image h` has card `< card γ`
        have hM_ne : M.Nonempty := by
          have hAc_card : Aᶜ.card < N := by
            have hsum := Finset.card_add_card_compl A
            have hApos : 0 < A.card := Finset.card_pos.mpr ⟨i, hiA⟩
            change A.card + Aᶜ.card = N at hsum
            omega
          have himg_le : (Aᶜ.image h).card ≤ Aᶜ.card := Finset.card_image_le
          have hlt_γ : (Aᶜ.image h).card < Fintype.card γ := lt_of_le_of_lt himg_le (lt_of_lt_of_le hAc_card hcard)
          have hsub : Aᶜ.image h ⊆ Finset.univ := Finset.subset_univ _
          have hcard_M : M.card = Fintype.card γ - (Aᶜ.image h).card := by
            simp only [M, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]
          exact Finset.card_pos.mp (by omega)
        obtain ⟨gstar, hgstar_M, hgstar_max⟩ := M.exists_max_image (fun g => v i g) hM_ne
        by_cases hbranch : ∃ j ∈ Rset, τ * v i gstar < v i (h j)
        · -- Branch 1: `i` enters `L`, takes `h jstar`, and `jstar` returns to `A`
          have hR_ne : Rset.Nonempty := by
            obtain ⟨j, hj, _⟩ := hbranch; exact ⟨j, hj⟩
          obtain ⟨jstar, hjstar_R, hjstar_max⟩ := Rset.exists_max_image (fun j => v i (h j)) hR_ne
          have hlt_jstar : τ * v i gstar < v i (h jstar) := by
            obtain ⟨j, hj, hlt⟩ := hbranch
            exact lt_of_lt_of_le hlt (hjstar_max j hj)
          have hjstar_not_L : jstar ∉ L := fun hL => by
            have := (Finset.mem_sdiff.mp hjstar_R).2
            exact this (Finset.mem_union_left A hL)
          have hjstar_not_A : jstar ∉ A := fun hA' => by
            have := (Finset.mem_sdiff.mp hjstar_R).2
            exact this (Finset.mem_union_right L hA')
          have hjstar_ne_i : jstar ≠ i := fun heq => hjstar_not_A (heq ▸ hiA)
          let L' : Finset ι := insert i L
          let A' : Finset ι := insert jstar (A.erase i)
          let h' : ι → γ := Function.update h i (h jstar)
          have hL'_card : L'.card = L.card + 1 := Finset.card_insert_of_notMem hi_not_L
          have hA'_card : A'.card = A.card := by
            have hnot : jstar ∉ A.erase i := fun hx => hjstar_not_A (Finset.mem_of_mem_erase hx)
            rw [Finset.card_insert_of_notMem hnot, Finset.card_erase_add_one hiA]
          have hL_lt_N : L.card < N := by
            have hle : L'.card ≤ N := Finset.card_le_univ L'
            omega
          have hm'_lt : (N - L'.card) * (N + 1) + A'.card < m := by
            have hA_le : A.card ≤ N := Finset.card_le_univ A
            rw [← hm, hL'_card, hA'_card]
            have h1 : N - (L.card + 1) + 1 = N - L.card := by omega
            calc
              (N - (L.card + 1)) * (N + 1) + A.card
                  < (N - (L.card + 1)) * (N + 1) + (N + 1) + A.card := by omega
              _ = (N - (L.card + 1) + 1) * (N + 1) + A.card := by ring
              _ = (N - L.card) * (N + 1) + A.card := by rw [h1]
          have hdisj' : Disjoint L' A' := by
            rw [Finset.disjoint_left]
            intro x hxL hxA
            simp only [L', A', Finset.mem_insert, Finset.mem_erase] at hxL hxA
            rcases hxL with rfl | hxL
            · rcases hxA with heq | ⟨hne, _⟩
              · exact hjstar_ne_i heq.symm
              · exact hne rfl
            · rcases hxA with rfl | ⟨_, hxA⟩
              · exact hjstar_not_L hxL
              · exact Finset.disjoint_left.mp hdisj hxL hxA
          have hAc'_eq : A'ᶜ = insert i (Aᶜ.erase jstar) := by
            ext x
            simp only [A', Finset.mem_compl, Finset.mem_insert, Finset.mem_erase]
            by_cases hxi : x = i
            · subst hxi; simp [hjstar_ne_i.symm]
            · by_cases hxj : x = jstar
              · subst hxj; simp [hjstar_ne_i]
              · simp [hxi, hxj]
          have hR'_eq : Finset.univ \ (L' ∪ A') = Rset.erase jstar := by
            ext x
            simp only [Rset, L', A', Finset.mem_sdiff, Finset.mem_univ, true_and,
              Finset.mem_union, Finset.mem_insert, Finset.mem_erase]
            by_cases hxi : x = i
            · subst hxi; simp [hiA]
            · by_cases hxj : x = jstar
              · subst hxj; simp
              · simp [hxi, hxj]
          have hImg'_eq : A'ᶜ.image h' = Aᶜ.image h := by
            ext y
            simp only [hAc'_eq, Finset.mem_image, Finset.mem_insert, Finset.mem_erase]
            constructor
            · rintro ⟨x, rfl | ⟨hxj, hxAc⟩, rfl⟩
              · exact ⟨jstar, by simp [hjstar_not_A], by simp [h']⟩
              · have hxi : x ≠ i := fun heq => hi_not_Ac (heq ▸ hxAc)
                exact ⟨x, hxAc, by simp [h', hxi]⟩
            · rintro ⟨x, hxAc, rfl⟩
              by_cases hxj : x = jstar
              · subst hxj
                exact ⟨i, Or.inl rfl, by simp [h']⟩
              · have hxi : x ≠ i := fun heq => hi_not_Ac (heq ▸ hxAc)
                exact ⟨x, Or.inr ⟨hxj, hxAc⟩, by simp [h', hxi]⟩
          have hinj' : ∀ x ∈ A'ᶜ, ∀ y ∈ A'ᶜ, h' x = h' y → x = y := by
            intro x hx y hy heq
            rw [hAc'_eq, Finset.mem_insert, Finset.mem_erase] at hx hy
            rcases hx with hxeq | ⟨hxj, hxAc⟩ <;> rcases hy with hyeq | ⟨hyj, hyAc⟩
            · exact hxeq.trans hyeq.symm
            · subst x
              have hyi : y ≠ i := fun h1 => hi_not_Ac (h1 ▸ hyAc)
              simp only [h', Function.update_self, Function.update_of_ne hyi] at heq
              have := hinj jstar (by simp [hjstar_not_A]) y hyAc heq
              exact absurd this.symm hyj
            · subst y
              have hxi : x ≠ i := fun h1 => hi_not_Ac (h1 ▸ hxAc)
              simp only [h', Function.update_self, Function.update_of_ne hxi] at heq
              have := hinj x hxAc jstar (by simp [hjstar_not_A]) heq
              exact absurd this hxj
            · have hxi : x ≠ i := fun h1 => hi_not_Ac (h1 ▸ hxAc)
              have hyi : y ≠ i := fun h1 => hi_not_Ac (h1 ▸ hyAc)
              simp only [h', Function.update_of_ne hxi, Function.update_of_ne hyi] at heq
              exact hinj x hxAc y hyAc heq
          have hh'_ne : ∀ x, x ≠ i → h' x = h x := fun x hx => Function.update_of_ne hx _ _
          refine ih _ hm'_lt L' A' h' ts t rfl hdisj' hinj' ?_ ?_ ?_ ?_ ?_ ?_ ?_
          · intro x hx
            rw [hR'_eq] at hx
            exact hts_lt x (Finset.mem_of_mem_erase hx)
          · intro x hx y hy
            rw [hR'_eq] at hx hy
            exact hts_inj x (Finset.mem_of_mem_erase hx) y (Finset.mem_of_mem_erase hy)
          · intro a ha g hg
            rw [hImg'_eq] at hg
            rcases Finset.mem_insert.mp ha with rfl | haL
            · simp only [h', Function.update_self]
              exact le_trans (mul_le_mul_of_nonneg_left (hgstar_max g hg) hτ_nonneg) (le_of_lt hlt_jstar)
            · have hai : a ≠ i := fun heq => hi_not_L (heq ▸ haL)
              rw [hh'_ne a hai]
              exact hL_M a haL g hg
          · intro a ha b hb
            rw [hR'_eq] at hb
            have hbR : b ∈ Rset := Finset.mem_of_mem_erase hb
            have hbi : b ≠ i := fun heq => by
              have := (Finset.mem_sdiff.mp hbR).2
              exact this (Finset.mem_union_right L (heq ▸ hiA))
            rw [hh'_ne b hbi]
            rcases Finset.mem_insert.mp ha with rfl | haL
            · simp only [h', Function.update_self]
              exact hjstar_max b hbR
            · have hai : a ≠ i := fun heq => hi_not_L (heq ▸ haL)
              rw [hh'_ne a hai]
              exact hL_R a haL b hbR
          · intro a ha b hb hlt
            rw [hR'_eq] at ha hb
            have haR := Finset.mem_of_mem_erase ha
            have hbR := Finset.mem_of_mem_erase hb
            have hai : a ≠ i := fun heq => (Finset.mem_sdiff.mp haR).2 (Finset.mem_union_right L (heq ▸ hiA))
            have hbi : b ≠ i := fun heq => (Finset.mem_sdiff.mp hbR).2 (Finset.mem_union_right L (heq ▸ hiA))
            rw [hh'_ne a hai, hh'_ne b hbi]
            exact hR_lt a haR b hbR hlt
          · intro a ha b hb hlt
            rw [hR'_eq] at ha hb
            have haR := Finset.mem_of_mem_erase ha
            have hbR := Finset.mem_of_mem_erase hb
            have hai : a ≠ i := fun heq => (Finset.mem_sdiff.mp haR).2 (Finset.mem_union_right L (heq ▸ hiA))
            have hbi : b ≠ i := fun heq => (Finset.mem_sdiff.mp hbR).2 (Finset.mem_union_right L (heq ▸ hiA))
            rw [hh'_ne a hai, hh'_ne b hbi]
            exact hR_gt a haR b hbR hlt
          · intro a ha g hg
            rw [hR'_eq] at ha
            rw [hImg'_eq] at hg
            have haR := Finset.mem_of_mem_erase ha
            have hai : a ≠ i := fun heq => (Finset.mem_sdiff.mp haR).2 (Finset.mem_union_right L (heq ▸ hiA))
            rw [hh'_ne a hai]
            exact hR_M a haR g hg
        · -- Branch 2: `i` enters `Rset` with `h' i = gstar` and timestamp `t`
          push Not at hbranch
          let A' : Finset ι := A.erase i
          let h' : ι → γ := Function.update h i gstar
          let ts' : ι → ℕ := Function.update ts i t
          have hA'_card : A'.card + 1 = A.card := Finset.card_erase_add_one hiA
          have hm'_lt : (N - L.card) * (N + 1) + A'.card < m := by omega
          have hdisj' : Disjoint L A' := hdisj.mono_right (Finset.erase_subset i A)
          have hAc'_eq : A'ᶜ = insert i Aᶜ := by
            ext x
            simp only [A', Finset.mem_compl, Finset.mem_erase, Finset.mem_insert]
            by_cases hxi : x = i
            · subst hxi; simp
            · simp [hxi]
          have hR'_eq : Finset.univ \ (L ∪ A') = insert i Rset := by
            ext x
            simp only [Rset, A', Finset.mem_sdiff, Finset.mem_univ, true_and,
              Finset.mem_union, Finset.mem_erase, Finset.mem_insert]
            by_cases hxi : x = i
            · subst hxi; simp [hi_not_L]
            · simp [hxi]
          have hgstar_not_img : gstar ∉ Aᶜ.image h := (Finset.mem_sdiff.mp hgstar_M).2
          have hImg'_eq : A'ᶜ.image h' = insert gstar (Aᶜ.image h) := by
            ext y
            simp only [hAc'_eq, Finset.mem_image, Finset.mem_insert]
            constructor
            · rintro ⟨x, rfl | hxAc, rfl⟩
              · exact Or.inl (by simp [h'])
              · have hxi : x ≠ i := fun heq => hi_not_Ac (heq ▸ hxAc)
                exact Or.inr ⟨x, hxAc, by simp [h', hxi]⟩
            · rintro (rfl | ⟨x, hxAc, rfl⟩)
              · exact ⟨i, Or.inl rfl, by simp [h']⟩
              · have hxi : x ≠ i := fun heq => hi_not_Ac (heq ▸ hxAc)
                exact ⟨x, Or.inr hxAc, by simp [h', hxi]⟩
          have hM'_sub : Finset.univ \ A'ᶜ.image h' ⊆ M := by
            intro g hg
            rw [hImg'_eq] at hg
            simp only [M, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert] at hg ⊢
            exact fun hmem => hg (Or.inr hmem)
          have hinj' : ∀ x ∈ A'ᶜ, ∀ y ∈ A'ᶜ, h' x = h' y → x = y := by
            intro x hx y hy heq
            rw [hAc'_eq, Finset.mem_insert] at hx hy
            rcases hx with hxeq | hxAc <;> rcases hy with hyeq | hyAc
            · exact hxeq.trans hyeq.symm
            · subst x
              have hyi : y ≠ i := fun h1 => hi_not_Ac (h1 ▸ hyAc)
              simp only [h', Function.update_self, Function.update_of_ne hyi] at heq
              exact absurd (Finset.mem_image.mpr ⟨y, hyAc, heq.symm⟩) hgstar_not_img
            · subst y
              have hxi : x ≠ i := fun h1 => hi_not_Ac (h1 ▸ hxAc)
              simp only [h', Function.update_self, Function.update_of_ne hxi] at heq
              exact absurd (Finset.mem_image.mpr ⟨x, hxAc, heq⟩) hgstar_not_img
            · have hxi : x ≠ i := fun h1 => hi_not_Ac (h1 ▸ hxAc)
              have hyi : y ≠ i := fun h1 => hi_not_Ac (h1 ▸ hyAc)
              simp only [h', Function.update_of_ne hxi, Function.update_of_ne hyi] at heq
              exact hinj x hxAc y hyAc heq
          have hh'_ne : ∀ x, x ≠ i → h' x = h x := fun x hx => Function.update_of_ne hx _ _
          have hts'_ne : ∀ x, x ≠ i → ts' x = ts x := fun x hx => Function.update_of_ne hx _ _
          refine ih _ hm'_lt L A' h' ts' (t + 1) rfl hdisj' hinj' ?_ ?_ ?_ ?_ ?_ ?_ ?_
          · intro x hx
            rw [hR'_eq] at hx
            rcases Finset.mem_insert.mp hx with rfl | hxR
            · simp [ts']
            · have hxi : x ≠ i := fun heq => (Finset.mem_sdiff.mp hxR).2 (Finset.mem_union_right L (heq ▸ hiA))
              rw [hts'_ne x hxi]
              exact Nat.lt_succ_of_lt (hts_lt x hxR)
          · intro x hx y hy heq
            rw [hR'_eq] at hx hy
            rcases Finset.mem_insert.mp hx with hxeq | hxR <;> rcases Finset.mem_insert.mp hy with hyeq | hyR
            · exact hxeq.trans hyeq.symm
            · subst x
              have hyi : y ≠ i := fun h1 => (Finset.mem_sdiff.mp hyR).2 (Finset.mem_union_right L (h1 ▸ hiA))
              simp only [ts', Function.update_self, Function.update_of_ne hyi] at heq
              exact absurd heq (ne_of_gt (hts_lt y hyR))
            · subst y
              have hxi : x ≠ i := fun h1 => (Finset.mem_sdiff.mp hxR).2 (Finset.mem_union_right L (h1 ▸ hiA))
              simp only [ts', Function.update_self, Function.update_of_ne hxi] at heq
              exact absurd heq (ne_of_lt (hts_lt x hxR))
            · have hxi : x ≠ i := fun h1 => (Finset.mem_sdiff.mp hxR).2 (Finset.mem_union_right L (h1 ▸ hiA))
              have hyi : y ≠ i := fun h1 => (Finset.mem_sdiff.mp hyR).2 (Finset.mem_union_right L (h1 ▸ hiA))
              simp only [ts', Function.update_of_ne hxi, Function.update_of_ne hyi] at heq
              exact hts_inj x hxR y hyR heq
          · intro a ha g hg
            have hai : a ≠ i := fun heq => hi_not_L (heq ▸ ha)
            rw [hh'_ne a hai]
            exact hL_M a ha g (hM'_sub hg)
          · intro a ha b hb
            rw [hR'_eq] at hb
            have hai : a ≠ i := fun heq => hi_not_L (heq ▸ ha)
            rw [hh'_ne a hai]
            rcases Finset.mem_insert.mp hb with rfl | hbR
            · simp only [h', Function.update_self]
              calc
                v a gstar = 1 * v a gstar := (one_mul _).symm
                _ ≤ τ * v a gstar := mul_le_mul_of_nonneg_right hτ_le (hv a gstar)
                _ ≤ v a (h a) := hL_M a ha gstar hgstar_M
            · have hbi : b ≠ i := fun h1 => (Finset.mem_sdiff.mp hbR).2 (Finset.mem_union_right L (h1 ▸ hiA))
              rw [hh'_ne b hbi]
              exact hL_R a ha b hbR
          · intro a ha b hb hlt
            rw [hR'_eq] at ha hb
            rcases Finset.mem_insert.mp ha with haeq | haR <;> rcases Finset.mem_insert.mp hb with hbeq | hbR
            · subst a; subst b; exact absurd hlt (lt_irrefl _)
            · subst a
              have hbi : b ≠ i := fun h1 => (Finset.mem_sdiff.mp hbR).2 (Finset.mem_union_right L (h1 ▸ hiA))
              simp only [h', Function.update_self, Function.update_of_ne hbi]
              exact hbranch b hbR
            · subst b
              have hai : a ≠ i := fun h1 => (Finset.mem_sdiff.mp haR).2 (Finset.mem_union_right L (h1 ▸ hiA))
              simp only [ts', Function.update_self, Function.update_of_ne hai] at hlt
              exact absurd hlt (not_lt_of_gt (hts_lt a haR))
            · have hai : a ≠ i := fun h1 => (Finset.mem_sdiff.mp haR).2 (Finset.mem_union_right L (h1 ▸ hiA))
              have hbi : b ≠ i := fun h1 => (Finset.mem_sdiff.mp hbR).2 (Finset.mem_union_right L (h1 ▸ hiA))
              simp only [ts', Function.update_of_ne hai, Function.update_of_ne hbi] at hlt
              rw [hh'_ne a hai, hh'_ne b hbi]
              exact hR_lt a haR b hbR hlt
          · intro a ha b hb hlt
            rw [hR'_eq] at ha hb
            rcases Finset.mem_insert.mp ha with haeq | haR <;> rcases Finset.mem_insert.mp hb with hbeq | hbR
            · subst a; subst b; exact absurd hlt (lt_irrefl _)
            · subst a
              have hbi : b ≠ i := fun h1 => (Finset.mem_sdiff.mp hbR).2 (Finset.mem_union_right L (h1 ▸ hiA))
              simp only [ts', Function.update_self, Function.update_of_ne hbi] at hlt
              exact absurd hlt (not_lt_of_gt (hts_lt b hbR))
            · subst b
              have hai : a ≠ i := fun h1 => (Finset.mem_sdiff.mp haR).2 (Finset.mem_union_right L (h1 ▸ hiA))
              simp only [h', Function.update_self, Function.update_of_ne hai]
              exact hR_M a haR gstar hgstar_M
            · have hai : a ≠ i := fun h1 => (Finset.mem_sdiff.mp haR).2 (Finset.mem_union_right L (h1 ▸ hiA))
              have hbi : b ≠ i := fun h1 => (Finset.mem_sdiff.mp hbR).2 (Finset.mem_union_right L (h1 ▸ hiA))
              simp only [ts', Function.update_of_ne hai, Function.update_of_ne hbi] at hlt
              rw [hh'_ne a hai, hh'_ne b hbi]
              exact hR_gt a haR b hbR hlt
          · intro a ha g hg
            rw [hR'_eq] at ha
            rcases Finset.mem_insert.mp ha with rfl | haR
            · simp only [h', Function.update_self]
              exact hgstar_max g (hM'_sub hg)
            · have hai : a ≠ i := fun h1 => (Finset.mem_sdiff.mp haR).2 (Finset.mem_union_right L (h1 ▸ hiA))
              rw [hh'_ne a hai]
              exact hR_M a haR g (hM'_sub hg)
      · -- Base case: `A = ∅`, so `Aᶜ = univ` and `Rset = univ \ L`
        rw [Finset.not_nonempty_iff_eq_empty] at hA
        subst hA
        have hAc : (∅ : Finset ι)ᶜ = Finset.univ := Finset.compl_empty
        have hR : Finset.univ \ (L ∪ ∅) = Lᶜ := by
          ext x; simp
        refine ⟨L, h, ts, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro x y heq
          exact hinj x (by simp) y (by simp) heq
        · intro x hx y hy
          exact hts_inj x (by simpa [hR] using hx) y (by simpa [hR] using hy)
        · intro i hi g hg
          exact hL_M i hi g (by simpa [hAc] using hg)
        · intro i hi j hj
          exact hL_R i hi j (by simpa [hR] using hj)
        · intro i hi j hj hlt
          exact hR_lt i (by simpa [hR] using hi) j (by simpa [hR] using hj) hlt
        · intro i hi j hj hlt
          exact hR_gt i (by simpa [hR] using hi) j (by simpa [hR] using hj) hlt
        · intro i hi g hg
          exact hR_M i (by simpa [hR] using hi) g (by simpa [hAc] using hg)
  -- Invoke `hloop` from initial state `L = ∅, A = univ` (handling `IsEmpty ι` trivially if needed)
  by_cases hneγ : Nonempty γ
  · let g₀ : γ := Classical.arbitrary γ
    exact hloop ((N - 0) * (N + 1) + N) ∅ Finset.univ (fun _ => g₀) (fun _ => 0) 0
      (by simp [N]) (Finset.disjoint_empty_left _)
      (by intro x hx; simp at hx)
      (by intro x hx; simp at hx)
      (by intro x hx; simp at hx)
      (by intro i hi; simp at hi)
      (by intro i hi; simp at hi)
      (by intro i hi; simp at hi)
      (by intro i hi; simp at hi)
      (by intro i hi; simp at hi)
  · have hcard0 : Fintype.card γ = 0 := Fintype.card_eq_zero_iff.mpr (not_nonempty_iff.mp hneγ)
    have hι0 : Fintype.card ι = 0 := Nat.eq_zero_of_le_zero (hcard0 ▸ hcard)
    have hempty : IsEmpty ι := Fintype.card_eq_zero_iff.mp hι0
    refine ⟨∅, fun i => (hempty.false i).elim, fun _ => 0,
      fun i => (hempty.false i).elim, fun i => (hempty.false i).elim,
      fun i => (hempty.false i).elim, fun i => (hempty.false i).elim,
      fun i => (hempty.false i).elim, fun i => (hempty.false i).elim,
      fun i => (hempty.false i).elim⟩

/-- **Partial Allocation Output of Phases 1 & 2 of `Draft-and-Eliminate(τ)`**:
When `|ι| ≤ |γ|` and `1 < τ`, produces a partial allocation `A₂` where:
- `A₂` is `IsEF1`,
- every bundle has cardinality `1` or `2`,
- for every `i, j` and `g ∈ A₂.bundle j`, either `bundleVal v i (A₂.bundle j \ {g}) ≤ bundleVal v i (A₂.bundle i)`
  OR there exist `h_i ∈ A₂.bundle i` and `h'_i ∈ A₂.bundle i` (`h_i ≠ h'_i`) and `h_j` with
  `A₂.bundle j \ {g} = {h_j}` and `v i h_j ≤ τ * v i h_i`,
- every unallocated good `u ∈ A₂.pool` satisfies `v i u ≤ max (1 / τ) (1 / 2) * bundleVal v i (A₂.bundle i)`. -/
lemma exists_draft_partial [Fintype ι] [DecidableEq ι] [Fintype γ] [DecidableEq γ]
    [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    {v : ι → γ → R} (hv : NonnegVal v) {τ : R} (hτ : 1 < τ)
    (hcard : Fintype.card ι ≤ Fintype.card γ) :
    ∃ A₂ : PartialAlloc ι γ,
      IsEF1 (bundleVal v) A₂ ∧
      (∀ i j, ∀ g ∈ A₂.bundle j,
        bundleVal v i (A₂.bundle j \ {g}) ≤ bundleVal v i (A₂.bundle i) ∨
        ∃ a b c : γ, a ∈ A₂.bundle i ∧ b ∈ A₂.bundle i ∧ a ≠ b ∧
          A₂.bundle j \ {g} = {c} ∧ v i c ≤ τ * v i a) ∧
      (∀ i, ∀ u ∈ A₂.pool, v i u ≤ max (1 / τ) (1 / 2) * bundleVal v i (A₂.bundle i)) := by
  classical
  have hτ_pos : (0 : R) < τ := lt_trans zero_lt_one hτ
  have hτ_le : (1 : R) ≤ τ := le_of_lt hτ
  obtain ⟨L, h, ts, h_inj, hts_inj, hL_M, hL_R, hR_lt, hR_gt, hR_M⟩ :=
    exists_amn_preprocess hv hτ hcard
  -- Round 1 partial allocation: `A₁.bundle i = {h i}`
  let A₁ : PartialAlloc ι γ :=
    { bundle := fun i => {h i}
      pairwise_disjoint := fun i j hij =>
        Finset.disjoint_singleton.mpr (fun heq => hij (h_inj heq)) }
  have hA₁_pool : A₁.pool = Finset.univ \ Finset.univ.image h := by
    ext g
    simp only [PartialAlloc.mem_pool_iff, A₁, Finset.mem_singleton, Finset.mem_sdiff,
      Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · rintro hg ⟨i, rfl⟩; exact hg i rfl
    · intro hg i heq; exact hg ⟨i, heq.symm⟩
  -- Round 2: greedy round over `Lᶜ` in strictly decreasing `ts` order
  obtain ⟨revL, hrev_nodup, hrev_mem, hrev_dec⟩ :=
    exists_decreasing_list_of_inj Lᶜ ts (fun x hx y hy =>
      hts_inj x (Finset.mem_compl.mp hx) y (Finset.mem_compl.mp hy))
  obtain ⟨A₂, hA₂_sub, hA₂_out, hA₂_mem, hA₂_ne, hA₂_ord⟩ :=
    exists_greedy_round v revL hrev_nodup A₁
  have hA₂_sub_M : A₂.pool ⊆ Finset.univ \ Finset.univ.image h := hA₁_pool ▸ hA₂_sub
  have hh_mem_A₂ : ∀ i, h i ∈ A₂.bundle i := by
    intro i
    by_cases hi : i ∈ revL
    · rcases hA₂_mem i hi with heq | ⟨g', _, _, hBi, _⟩
      · simp [heq, A₁]
      · simp [hBi, A₁]
    · simp [hA₂_out i hi, A₁]
  have hhi_le_A₂ : ∀ i, v i (h i) ≤ bundleVal v i (A₂.bundle i) := by
    intro i
    calc
      v i (h i) = bundleVal v i {h i} := (bundleVal_singleton v i (h i)).symm
      _ ≤ bundleVal v i (A₂.bundle i) :=
        bundleVal_mono hv i (Finset.singleton_subset_iff.mpr (hh_mem_A₂ i))
  have hA₂_pair_or_efx : ∀ i j, ∀ g ∈ A₂.bundle j,
      bundleVal v i (A₂.bundle j \ {g}) ≤ bundleVal v i (A₂.bundle i) ∨
      ∃ a b c : γ, a ∈ A₂.bundle i ∧ b ∈ A₂.bundle i ∧ a ≠ b ∧
        A₂.bundle j \ {g} = {c} ∧ v i c ≤ τ * v i a := by
    intro i j g hg
    by_cases hjL : j ∈ L
    · have hj_not : j ∉ revL := fun hr => (Finset.mem_compl.mp ((hrev_mem j).mp hr)) hjL
      have hBj : A₂.bundle j = {h j} := by simpa [A₁] using hA₂_out j hj_not
      have hgj : g = h j := Finset.mem_singleton.mp (hBj ▸ hg)
      left
      rw [hBj, hgj, Finset.sdiff_self, bundleVal_empty]
      exact bundleVal_nonneg hv i _
    · have hj_rev : j ∈ revL := (hrev_mem j).mpr (Finset.mem_compl.mpr hjL)
      rcases hA₂_mem j hj_rev with hBj | ⟨gⱼ, hgⱼ_pool, _, hBj, _⟩
      · have hBj' : A₂.bundle j = {h j} := by simpa [A₁] using hBj
        have hgj : g = h j := Finset.mem_singleton.mp (hBj' ▸ hg)
        left
        rw [hBj', hgj, Finset.sdiff_self, bundleVal_empty]
        exact bundleVal_nonneg hv i _
      · have hgⱼ_M : gⱼ ∈ Finset.univ \ Finset.univ.image h := hA₁_pool ▸ hgⱼ_pool
        have hgⱼ_ne : gⱼ ≠ h j := by
          intro heq
          have hmem : h j ∈ Finset.univ.image h := Finset.mem_image_of_mem h (Finset.mem_univ j)
          exact (Finset.mem_sdiff.mp hgⱼ_M).2 (heq ▸ hmem)
        have hBj' : A₂.bundle j = {gⱼ, h j} := by simpa [A₁] using hBj
        have hrem_cases : A₂.bundle j \ {g} = {h j} ∨ A₂.bundle j \ {g} = {gⱼ} := by
          rw [hBj'] at hg ⊢
          rcases Finset.mem_insert.mp hg with rfl | hg2
          · left
            ext x
            simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨rfl | rfl, hne⟩
              · exact absurd rfl hne
              · rfl
            · rintro rfl
              exact ⟨Or.inr rfl, hgⱼ_ne.symm⟩
          · have hgh : g = h j := Finset.mem_singleton.mp hg2
            subst hgh
            right
            ext x
            simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨rfl | rfl, hne⟩
              · rfl
              · exact absurd rfl hne
            · rintro rfl
              exact ⟨Or.inl rfl, hgⱼ_ne⟩
        by_cases hiL : i ∈ L
        · left
          rcases hrem_cases with hrem | hrem <;> rw [hrem, bundleVal_singleton]
          · exact le_trans (hL_R i hiL j hjL) (hhi_le_A₂ i)
          · have h1 : v i gⱼ ≤ τ * v i gⱼ := by
              simpa [one_mul] using mul_le_mul_of_nonneg_right hτ_le (hv i gⱼ)
            exact le_trans (le_trans h1 (hL_M i hiL gⱼ hgⱼ_M)) (hhi_le_A₂ i)
        · by_cases hij : i = j
          · subst hij
            left
            exact bundleVal_mono hv i Finset.sdiff_subset
          · have hts_ne : ts i ≠ ts j := fun heq => hij (hts_inj i hiL j hjL heq)
            rcases lt_or_gt_of_ne hts_ne with hlt | hgt
            · -- `ts i < ts j`: `i` picked BEFORE `j` in Round 1
              left
              rcases hrem_cases with hrem | hrem <;> rw [hrem, bundleVal_singleton]
              · exact le_trans (hR_gt i hiL j hjL hlt) (hhi_le_A₂ i)
              · exact le_trans (hR_M i hiL gⱼ hgⱼ_M) (hhi_le_A₂ i)
            · -- `ts j < ts i`: `i` comes BEFORE `j` in `revL`, so `i` picked `gᵢ` with `v i gⱼ ≤ v i gᵢ`
              have hi_rev : i ∈ revL := (hrev_mem i).mpr (Finset.mem_compl.mpr hiL)
              obtain ⟨a, ha, hla⟩ := List.getElem_of_mem hi_rev
              obtain ⟨b, hb, hlb⟩ := List.getElem_of_mem hj_rev
              have hab : a < b := by
                rcases lt_trichotomy a b with h1 | rfl | h2
                · exact h1
                · exact absurd (hla.symm.trans hlb) hij
                · have hdec := hrev_dec b a hb ha h2
                  rw [hla, hlb] at hdec
                  exact absurd hgt (not_lt_of_gt hdec)
              have hgⱼ_sdiff : gⱼ ∈ A₂.bundle j \ A₁.bundle j := by
                rw [hBj', Finset.mem_sdiff]
                exact ⟨Finset.mem_insert_self _ _, by simpa [A₁] using hgⱼ_ne⟩
              obtain ⟨gᵢ, hgᵢ_sdiff, hgⱼ_le_gᵢ⟩ := hA₂_ord i hi_rev j hj_rev a b ha hb hla hlb hab gⱼ hgⱼ_sdiff
              have hgᵢ_mem : gᵢ ∈ A₂.bundle i := (Finset.mem_sdiff.mp hgᵢ_sdiff).1
              have hgᵢ_ne_hi : gᵢ ≠ h i := by
                have := (Finset.mem_sdiff.mp hgᵢ_sdiff).2
                simpa [A₁] using this
              rcases hrem_cases with hrem | hrem
              · right
                exact ⟨h i, gᵢ, h j, hh_mem_A₂ i, hgᵢ_mem, hgᵢ_ne_hi.symm, hrem,
                  hR_lt i hiL j hjL hgt⟩
              · left
                rw [hrem, bundleVal_singleton]
                calc
                  v i gⱼ ≤ v i gᵢ := hgⱼ_le_gᵢ
                  _ = bundleVal v i {gᵢ} := (bundleVal_singleton v i gᵢ).symm
                  _ ≤ bundleVal v i (A₂.bundle i) :=
                    bundleVal_mono hv i (Finset.singleton_subset_iff.mpr hgᵢ_mem)
  -- Verify `IsEF1 (bundleVal v) A₂`
  have hA₂_ef1 : IsEF1 (bundleVal v) A₂ := by
    intro i j _
    by_cases hjL : j ∈ L
    · have hj_not : j ∉ revL := fun hr => (Finset.mem_compl.mp ((hrev_mem j).mp hr)) hjL
      have hBj : A₂.bundle j = {h j} := by simpa [A₁] using hA₂_out j hj_not
      refine ⟨h j, by simp [hBj], ?_⟩
      rw [hBj, Finset.sdiff_self, bundleVal_empty]
      exact bundleVal_nonneg hv i _
    · have hj_rev : j ∈ revL := (hrev_mem j).mpr (Finset.mem_compl.mpr hjL)
      rcases hA₂_mem j hj_rev with hBj | ⟨gⱼ, hgⱼ_pool, _, hBj, _⟩
      · have hBj' : A₂.bundle j = {h j} := by simpa [A₁] using hBj
        refine ⟨h j, by simp [hBj'], ?_⟩
        rw [hBj', Finset.sdiff_self, bundleVal_empty]
        exact bundleVal_nonneg hv i _
      · have hgⱼ_M : gⱼ ∈ Finset.univ \ Finset.univ.image h := hA₁_pool ▸ hgⱼ_pool
        have hgⱼ_ne : gⱼ ≠ h j := fun heq =>
          (Finset.mem_sdiff.mp hgⱼ_M).2 (heq ▸ Finset.mem_image_of_mem h (Finset.mem_univ j))
        have hBj' : A₂.bundle j = {gⱼ, h j} := by simpa [A₁] using hBj
        -- Always remove `h j`, leaving `{gⱼ}`!
        refine ⟨h j, by simp [hBj'], ?_⟩
        have hsdiff : A₂.bundle j \ {h j} = {gⱼ} := by
          rw [hBj']; ext x; simp [hgⱼ_ne]
        rw [hsdiff, bundleVal_singleton]
        by_cases hiL : i ∈ L
        · have h1 : v i gⱼ ≤ τ * v i gⱼ := by
            simpa [one_mul] using mul_le_mul_of_nonneg_right hτ_le (hv i gⱼ)
          exact le_trans (le_trans h1 (hL_M i hiL gⱼ hgⱼ_M)) (hhi_le_A₂ i)
        · by_cases hij : i = j
          · subst hij
            calc
              v i gⱼ = bundleVal v i {gⱼ} := (bundleVal_singleton v i gⱼ).symm
              _ ≤ bundleVal v i (A₂.bundle i) :=
                bundleVal_mono hv i (by simp [hBj'])
          · have hts_ne : ts i ≠ ts j := fun heq => hij (hts_inj i hiL j hjL heq)
            rcases lt_or_gt_of_ne hts_ne with hlt | hgt
            · exact le_trans (hR_M i hiL gⱼ hgⱼ_M) (hhi_le_A₂ i)
            · have hi_rev : i ∈ revL := (hrev_mem i).mpr (Finset.mem_compl.mpr hiL)
              obtain ⟨a, ha, hla⟩ := List.getElem_of_mem hi_rev
              obtain ⟨b, hb, hlb⟩ := List.getElem_of_mem hj_rev
              have hab : a < b := by
                rcases lt_trichotomy a b with h1 | rfl | h2
                · exact h1
                · exact absurd (hla.symm.trans hlb) hij
                · have hdec := hrev_dec b a hb ha h2
                  rw [hla, hlb] at hdec
                  exact absurd hgt (not_lt_of_gt hdec)
              have hgⱼ_sdiff : gⱼ ∈ A₂.bundle j \ A₁.bundle j := by
                rw [hBj', Finset.mem_sdiff]
                exact ⟨Finset.mem_insert_self _ _, by simpa [A₁] using hgⱼ_ne⟩
              obtain ⟨gᵢ, hgᵢ_sdiff, hgⱼ_le_gᵢ⟩ := hA₂_ord i hi_rev j hj_rev a b ha hb hla hlb hab gⱼ hgⱼ_sdiff
              have hgᵢ_mem : gᵢ ∈ A₂.bundle i := (Finset.mem_sdiff.mp hgᵢ_sdiff).1
              calc
                v i gⱼ ≤ v i gᵢ := hgⱼ_le_gᵢ
                _ = bundleVal v i {gᵢ} := (bundleVal_singleton v i gᵢ).symm
                _ ≤ bundleVal v i (A₂.bundle i) :=
                  bundleVal_mono hv i (Finset.singleton_subset_iff.mpr hgᵢ_mem)
  -- Verify pool criticality bound with `β = max (1 / τ) (1 / 2)`
  have hA₂_crit : ∀ i, ∀ u ∈ A₂.pool,
      v i u ≤ max (1 / τ) (1 / 2) * bundleVal v i (A₂.bundle i) := by
    intro i u hu
    have huM : u ∈ Finset.univ \ Finset.univ.image h := hA₂_sub_M hu
    by_cases hiL : i ∈ L
    · have h1 : v i u ≤ (1 / τ) * bundleVal v i (A₂.bundle i) := by
        rw [one_div, le_inv_mul_iff₀ hτ_pos]
        exact le_trans (hL_M i hiL u huM) (hhi_le_A₂ i)
      exact le_trans h1
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (bundleVal_nonneg hv i _))
    · have hi_rev : i ∈ revL := (hrev_mem i).mpr (Finset.mem_compl.mpr hiL)
      obtain ⟨gᵢ, hgᵢ_pool, _, hBi, hmax⟩ := hA₂_ne i hi_rev ⟨u, hu⟩
      have hgᵢ_M : gᵢ ∈ Finset.univ \ Finset.univ.image h := hA₁_pool ▸ hgᵢ_pool
      have hgᵢ_ne : gᵢ ≠ h i := fun heq =>
        (Finset.mem_sdiff.mp hgᵢ_M).2 (heq ▸ Finset.mem_image_of_mem h (Finset.mem_univ i))
      have hval_Bi : bundleVal v i (A₂.bundle i) = v i gᵢ + v i (h i) := by
        rw [hBi]
        have hnot : gᵢ ∉ A₁.bundle i := by simpa [A₁] using hgᵢ_ne
        simpa [A₁] using bundleVal_insert v i hnot
      have h2 : (2 : R) * v i u ≤ bundleVal v i (A₂.bundle i) := by
        rw [hval_Bi, two_mul]
        exact add_le_add (hmax u hu) (hR_M i hiL u huM)
      have h1 : v i u ≤ (1 / 2 : R) * bundleVal v i (A₂.bundle i) := by
        rw [one_div, le_inv_mul_iff₀ (by norm_num : (0 : R) < 2)]
        exact h2
      exact le_trans h1
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (bundleVal_nonneg hv i _))
  exact ⟨A₂, hA₂_ef1, hA₂_pair_or_efx, hA₂_crit⟩

/-- **Parameterized General `Draft-and-Eliminate(τ)` Theorem** (Amanatidis–Markakis–Ntokos 2020):
For any `1 < τ` and `0 ≤ α` satisfying `α ≤ 1 / τ` and `α * (1 + max (1 / τ) (1 / 2)) ≤ 1`,
every finite nonnegative additive goods instance admits a complete allocation that is
simultaneously `α-EFX0`, `EF1`, and `EnvyAcyclic`. -/
theorem exists_complete_draft_and_eliminate [Fintype ι] [Nonempty ι] [DecidableEq ι]
    [Fintype γ] [DecidableEq γ]
    [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    {v : ι → γ → R} (hv : NonnegVal v) {τ α : R}
    (hτ : 1 < τ) (hα0 : 0 ≤ α) (hατ : α ≤ 1 / τ)
    (hαβ : α * (1 + max (1 / τ) (1 / 2)) ≤ 1) :
    ∃ A : PartialAlloc ι γ,
      A.IsComplete ∧
      IsAlphaEFX0 (bundleVal v) α A ∧
      IsEF1 (bundleVal v) A ∧
      EnvyAcyclic (bundleVal v) A := by
  have hτ_pos : (0 : R) < τ := lt_trans zero_lt_one hτ
  have hβ0 : (0 : R) ≤ max (1 / τ) (1 / 2) :=
    le_trans (div_nonneg zero_le_one (by norm_num)) (le_max_right _ _)
  have hα1 : α ≤ 1 := alpha_le_one_of_mul_one_add_le hα0 hβ0 hαβ
  by_cases hcard : Fintype.card γ ≤ Fintype.card ι
  · obtain ⟨A, hcomp, hEFX0⟩ := exists_complete_isEFX0_of_card_le (monotoneVal_bundleVal hv) hcard
    obtain ⟨σ, himp, hacyc⟩ := envyCycleElimination (bundleVal v) A
    have hEFX0' : IsEFX0 (bundleVal v) (A.permute σ) := hEFX0.permute himp
    have hαEFX : IsAlphaEFX0 (bundleVal v) α (A.permute σ) :=
      ((isAlphaEFX0_one_iff (bundleVal v) _).mpr hEFX0').mono_alpha
        (fun i S => bundleVal_nonneg hv i S) hα1
    exact ⟨A.permute σ, by simpa using hcomp, hαEFX, hEFX0'.toIsEF1, hacyc⟩
  · have hle : Fintype.card ι ≤ Fintype.card γ := Nat.le_of_not_ge hcard
    obtain ⟨A₂, hEF1, hpair, hcrit⟩ := exists_draft_partial hv hτ hle
    have hA₂_efx : IsAlphaEFX0 (bundleVal v) α A₂ := by
      intro i j g hg
      rcases hpair i j g hg with hle_own | ⟨a, _, c, ha_mem, _, _, hsdiff, hc_le⟩
      · calc
          α * bundleVal v i (A₂.bundle j \ {g})
              ≤ 1 * bundleVal v i (A₂.bundle j \ {g}) :=
                mul_le_mul_of_nonneg_right hα1 (bundleVal_nonneg hv i _)
          _ = bundleVal v i (A₂.bundle j \ {g}) := one_mul _
          _ ≤ bundleVal v i (A₂.bundle i) := hle_own
      · rw [hsdiff, bundleVal_singleton]
        have ha_le : v i a ≤ bundleVal v i (A₂.bundle i) := by
          calc
            v i a = bundleVal v i {a} := (bundleVal_singleton v i a).symm
            _ ≤ bundleVal v i (A₂.bundle i) :=
              bundleVal_mono hv i (Finset.singleton_subset_iff.mpr ha_mem)
        calc
          α * v i c ≤ (1 / τ) * v i c := mul_le_mul_of_nonneg_right hατ (hv i c)
          _ ≤ (1 / τ) * (τ * v i a) :=
            mul_le_mul_of_nonneg_left hc_le (div_nonneg zero_le_one (le_of_lt hτ_pos))
          _ = v i a := by rw [← mul_assoc, one_div_mul_cancel (ne_of_gt hτ_pos), one_mul]
          _ ≤ bundleVal v i (A₂.bundle i) := ha_le
    obtain ⟨B, hcomp, _, hEFX, hEF1', hacyc⟩ :=
      p2fa_isAlphaEFX0_of_no_critical hv hα0 hβ0 hαβ hA₂_efx hEF1 hcrit
    exact ⟨B, hcomp, hEFX, hEF1', hacyc⟩

/-- **Amanatidis–Markakis–Ntokos (2020) World-Record `(φ - 1)`-EFX0 Theorem**:
For every finite nonnegative additive goods instance over `ℝ`, there exists a complete allocation
that is simultaneously `((Real.sqrt 5 - 1) / 2)`-`IsAlphaEFX0` (`≈ 0.6180339...`), `IsEF1`, and
`EnvyAcyclic`. -/
theorem exists_complete_phi_sub_one_EFX0 [Fintype ι] [Nonempty ι] [DecidableEq ι]
    [Fintype γ] [DecidableEq γ]
    {v : ι → γ → ℝ} (hv : NonnegVal v) :
    ∃ A : PartialAlloc ι γ,
      A.IsComplete ∧
      IsAlphaEFX0 (bundleVal v) ((Real.sqrt 5 - 1) / 2) A ∧
      IsEF1 (bundleVal v) A ∧
      EnvyAcyclic (bundleVal v) A := by
  let φ : ℝ := (1 + Real.sqrt 5) / 2
  have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hsqrt5_gt1 : (1 : ℝ) < Real.sqrt 5 := by
    have h1 : (1 : ℝ) < 5 := by norm_num
    simpa [Real.sqrt_one] using Real.sqrt_lt_sqrt zero_le_one h1
  have hsqrt5_lt3 : Real.sqrt 5 < 3 := by
    have h3 : (5 : ℝ) < 3 ^ 2 := by norm_num
    calc
      Real.sqrt 5 < Real.sqrt (3 ^ 2) := Real.sqrt_lt_sqrt (by norm_num) h3
      _ = 3 := Real.sqrt_sq (by norm_num)
  have hφ_gt1 : 1 < φ := by
    change 1 < (1 + Real.sqrt 5) / 2
    linarith
  have hφ_lt2 : φ < 2 := by
    change (1 + Real.sqrt 5) / 2 < 2
    linarith
  have hφ_pos : 0 < φ := lt_trans zero_lt_one hφ_gt1
  have hφ_inv : 1 / φ = (Real.sqrt 5 - 1) / 2 := by
    rw [div_eq_iff (ne_of_gt hφ_pos)]
    change 1 = (Real.sqrt 5 - 1) / 2 * ((1 + Real.sqrt 5) / 2)
    have hprod : (Real.sqrt 5 - 1) / 2 * ((1 + Real.sqrt 5) / 2) = (Real.sqrt 5 ^ 2 - 1) / 4 := by
      ring
    rw [hprod, hsq5]
    norm_num
  have hmax : max (1 / φ) (1 / 2) = 1 / φ := by
    apply max_eq_left
    rw [div_le_div_iff₀ (by norm_num) hφ_pos]
    linarith
  have hα0 : 0 ≤ (Real.sqrt 5 - 1) / 2 := by linarith
  have hαβ : ((Real.sqrt 5 - 1) / 2) * (1 + max (1 / φ) (1 / 2)) ≤ 1 := by
    rw [hmax, hφ_inv]
    have hexp : ((Real.sqrt 5 - 1) / 2) * (1 + (Real.sqrt 5 - 1) / 2) =
        (Real.sqrt 5 ^ 2 - 1) / 4 := by ring
    rw [hexp, hsq5]
    norm_num
  exact exists_complete_draft_and_eliminate hv hφ_gt1 hα0 (le_of_eq hφ_inv.symm) hαβ

/-- **Original Personalized `r`-Bounded-Ratio `Draft-and-Eliminate(τ)` Theorem**:
Under personalized `r`-bounded ratio (`∀ i g₁ g₂, v i g₁ ≤ r * v i g₂`, `1 ≤ r`), for any
`1 < τ` and `0 ≤ α ≤ 1` satisfying `α ≤ 1 / τ + 1 / r` and
`α * (1 + (1 - 1 / r) * max (1 / τ) (1 / 2)) ≤ 1`, every finite instance admits a complete
`α-EFX0`, `EF1`, `EnvyAcyclic` allocation. -/
theorem exists_complete_draft_and_eliminate_boundedRatio [Fintype ι] [Nonempty ι] [DecidableEq ι]
    [Fintype γ] [DecidableEq γ]
    [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    {v : ι → γ → R} (hv : NonnegVal v) {r τ α : R}
    (hr : 1 ≤ r) (hbr : BoundedRatioVal r v)
    (hτ : 1 < τ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hα3 : α ≤ 1 / τ + 1 / r)
    (hαβ : α * (1 + (1 - 1 / r) * max (1 / τ) (1 / 2)) ≤ 1) :
    ∃ A : PartialAlloc ι γ,
      A.IsComplete ∧
      IsAlphaEFX0 (bundleVal v) α A ∧
      IsEF1 (bundleVal v) A ∧
      EnvyAcyclic (bundleVal v) A := by
  have hτ_pos : (0 : R) < τ := lt_trans zero_lt_one hτ
  have hr_pos : (0 : R) < r := lt_of_lt_of_le zero_lt_one hr
  have hβ0 : (0 : R) ≤ max (1 / τ) (1 / 2) :=
    le_trans (div_nonneg zero_le_one (by norm_num)) (le_max_right _ _)
  by_cases hcard : Fintype.card γ ≤ Fintype.card ι
  · obtain ⟨A, hcomp, hEFX0⟩ := exists_complete_isEFX0_of_card_le (monotoneVal_bundleVal hv) hcard
    obtain ⟨σ, himp, hacyc⟩ := envyCycleElimination (bundleVal v) A
    have hEFX0' : IsEFX0 (bundleVal v) (A.permute σ) := hEFX0.permute himp
    have hαEFX : IsAlphaEFX0 (bundleVal v) α (A.permute σ) :=
      ((isAlphaEFX0_one_iff (bundleVal v) _).mpr hEFX0').mono_alpha
        (fun i S => bundleVal_nonneg hv i S) hα1
    exact ⟨A.permute σ, by simpa using hcomp, hαEFX, hEFX0'.toIsEF1, hacyc⟩
  · have hle : Fintype.card ι ≤ Fintype.card γ := Nat.le_of_not_ge hcard
    obtain ⟨A₂, hEF1, hpair, hcrit⟩ := exists_draft_partial hv hτ hle
    have hA₂_efx : IsAlphaEFX0 (bundleVal v) α A₂ := by
      intro i j g hg
      rcases hpair i j g hg with hle_own | ⟨a, b, c, ha_mem, hb_mem, hab, hsdiff, hc_le⟩
      · calc
          α * bundleVal v i (A₂.bundle j \ {g})
              ≤ 1 * bundleVal v i (A₂.bundle j \ {g}) :=
                mul_le_mul_of_nonneg_right hα1 (bundleVal_nonneg hv i _)
          _ = bundleVal v i (A₂.bundle j \ {g}) := one_mul _
          _ ≤ bundleVal v i (A₂.bundle i) := hle_own
      · rw [hsdiff, bundleVal_singleton]
        have hab_sub : ({a, b} : Finset γ) ⊆ A₂.bundle i := by
          intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hx2
          · exact ha_mem
          · rw [Finset.mem_singleton.mp hx2]; exact hb_mem
        have hab_val : v i a + v i b ≤ bundleVal v i (A₂.bundle i) := by
          have hpair_val : bundleVal v i {a, b} = v i a + v i b := by
            have hnot : a ∉ ({b} : Finset γ) := Finset.notMem_singleton.mpr hab
            simpa using bundleVal_insert v i hnot
          rw [← hpair_val]
          exact bundleVal_mono hv i hab_sub
        have h1 : (1 / τ) * v i c ≤ v i a := by
          rw [one_div, inv_mul_le_iff₀ hτ_pos]
          exact hc_le
        have h2 : (1 / r) * v i c ≤ v i b := by
          rw [one_div, inv_mul_le_iff₀ hr_pos]
          exact hbr i c b
        calc
          α * v i c ≤ (1 / τ + 1 / r) * v i c := mul_le_mul_of_nonneg_right hα3 (hv i c)
          _ = (1 / τ) * v i c + (1 / r) * v i c := add_mul _ _ _
          _ ≤ v i a + v i b := add_le_add h1 h2
          _ ≤ bundleVal v i (A₂.bundle i) := hab_val
    obtain ⟨B, hcomp, _, hEFX, hEF1', hacyc⟩ :=
      p2fa_isAlphaEFX0_boundedRatio hv hr hbr hα0 hα1 hβ0 hαβ hA₂_efx hEF1 hcrit
    exact ⟨B, hcomp, hEFX, hEF1', hacyc⟩

/-- **Corollary (`1 ≤ r ≤ 4` → `(2r / (3r - 1))`-EFX0 + `EF1`)**:
In particular yields `4/5`-EFX0 for `r = 2`, `3/4`-EFX0 for `r = 3`, and `8/11`-EFX0 for `r = 4`
for ALL `n ≥ 1, m ≥ 0`. -/
theorem exists_complete_two_r_div_EFX0_of_boundedRatio [Fintype ι] [Nonempty ι] [DecidableEq ι]
    [Fintype γ] [DecidableEq γ]
    [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    {v : ι → γ → R} (hv : NonnegVal v) {r : R}
    (hr1 : 1 ≤ r) (hr4 : r ≤ 4) (hbr : BoundedRatioVal r v) :
    ∃ A : PartialAlloc ι γ,
      A.IsComplete ∧
      IsAlphaEFX0 (bundleVal v) ((2 * r) / (3 * r - 1)) A ∧
      IsEF1 (bundleVal v) A ∧
      EnvyAcyclic (bundleVal v) A := by
  have hr_pos : (0 : R) < r := lt_of_lt_of_le zero_lt_one hr1
  have hden_pos : (0 : R) < 3 * r - 1 := by linarith
  have hα0 : (0 : R) ≤ (2 * r) / (3 * r - 1) := div_nonneg (by linarith) (le_of_lt hden_pos)
  have hα1 : (2 * r) / (3 * r - 1) ≤ 1 := by
    rw [div_le_one hden_pos]; linarith
  have hα3 : (2 * r) / (3 * r - 1) ≤ 1 / (2 : R) + 1 / r := by
    have h2r_pos : (0 : R) < 2 * r := by linarith
    have hrhs : 1 / (2 : R) + 1 / r = (r + 2) / (2 * r) := by
      field_simp
    rw [hrhs, div_le_div_iff₀ hden_pos h2r_pos]
    nlinarith
  have hmax : max (1 / (2 : R)) (1 / 2) = 1 / 2 := max_self _
  have hαβ : ((2 * r) / (3 * r - 1)) * (1 + (1 - 1 / r) * max (1 / (2 : R)) (1 / 2)) ≤ 1 := by
    rw [hmax]
    have hfac : 1 + (1 - 1 / r) * (1 / (2 : R)) = (3 * r - 1) / (2 * r) := by
      field_simp
      ring
    rw [hfac, div_mul_div_cancel₀ (ne_of_gt hden_pos), div_self (by linarith)]
  exact exists_complete_draft_and_eliminate_boundedRatio hv hr1 hbr (by norm_num : (1 : R) < 2)
    hα0 hα1 hα3 hαβ

/-- **Corollary (`r ≤ 3` → `3/4`-EFX0 + `EF1`, ALL `n, m`)**. -/
theorem exists_complete_three_fourths_EFX0_of_boundedRatio_three
    [Fintype ι] [Nonempty ι] [DecidableEq ι] [Fintype γ] [DecidableEq γ]
    [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    {v : ι → γ → R} (hv : NonnegVal v) (hbr : BoundedRatioVal (3 : R) v) :
    ∃ A : PartialAlloc ι γ,
      A.IsComplete ∧
      IsAlphaEFX0 (bundleVal v) (3 / 4) A ∧
      IsEF1 (bundleVal v) A ∧
      EnvyAcyclic (bundleVal v) A := by
  have heq : ((2 * (3 : R)) / (3 * 3 - 1)) = 3 / 4 := by norm_num
  simpa [heq] using exists_complete_two_r_div_EFX0_of_boundedRatio hv (r := (3 : R))
    (by norm_num) (by norm_num) hbr

/-- **Corollary (`r ≤ 9` → `2/3`-EFX0 + `EF1`, ALL `n, m`)**:
Beating `(√5 - 1)/2` and reaching `2/3`-EFX0 for arbitrary `n` whenever personalized item ratios
are at most `9` (in fact holds up to `5 + √19 ≈ 9.3589`). -/
theorem exists_complete_two_thirds_EFX0_of_boundedRatio_nine
    [Fintype ι] [Nonempty ι] [DecidableEq ι] [Fintype γ] [DecidableEq γ]
    [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    {v : ι → γ → R} (hv : NonnegVal v) (hbr : BoundedRatioVal (9 : R) v) :
    ∃ A : PartialAlloc ι γ,
      A.IsComplete ∧
      IsAlphaEFX0 (bundleVal v) (2 / 3) A ∧
      IsEF1 (bundleVal v) A ∧
      EnvyAcyclic (bundleVal v) A := by
  have hτ : (1 : R) < 16 / 9 := by norm_num
  have hmax : max (1 / (16 / 9 : R)) (1 / 2) = 9 / 16 := by
    have h1 : (1 : R) / (16 / 9) = 9 / 16 := by norm_num
    rw [h1]
    exact max_eq_left (by norm_num)
  have hα0 : (0 : R) ≤ 2 / 3 := by norm_num
  have hα1 : (2 / 3 : R) ≤ 1 := by norm_num
  have hα3 : (2 / 3 : R) ≤ 1 / (16 / 9) + 1 / 9 := by norm_num
  have hαβ : (2 / 3 : R) * (1 + (1 - 1 / 9) * max (1 / (16 / 9 : R)) (1 / 2)) ≤ 1 := by
    rw [hmax]
    norm_num
  exact exists_complete_draft_and_eliminate_boundedRatio hv (by norm_num) hbr hτ hα0 hα1 hα3 hαβ

/-- **Strict Universal Improvement over `φ - 1` for Every Finite Personalized Ratio `r ≥ 1`**:
For every `r ≥ 1` and every `r`-bounded-ratio additive instance over `ℝ`, there exists a constant
`α > (Real.sqrt 5 - 1) / 2` (explicitly `min ((Real.sqrt 5 - 1)/2 + 1/r) (r * φ / (r * φ + r - 1))`)
such that a complete `α-EFX0` + `EF1` allocation exists. -/
theorem exists_complete_strictly_gt_phi_sub_one_of_boundedRatio
    [Fintype ι] [Nonempty ι] [DecidableEq ι] [Fintype γ] [DecidableEq γ]
    {v : ι → γ → ℝ} (hv : NonnegVal v) {r : ℝ} (hr : 1 ≤ r) (hbr : BoundedRatioVal r v) :
    ∃ α : ℝ, (Real.sqrt 5 - 1) / 2 < α ∧
      ∃ A : PartialAlloc ι γ,
        A.IsComplete ∧
        IsAlphaEFX0 (bundleVal v) α A ∧
        IsEF1 (bundleVal v) A ∧
        EnvyAcyclic (bundleVal v) A := by
  let φ : ℝ := (1 + Real.sqrt 5) / 2
  have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hsqrt5_gt1 : (1 : ℝ) < Real.sqrt 5 := by
    simpa [Real.sqrt_one] using Real.sqrt_lt_sqrt zero_le_one (by norm_num : (1 : ℝ) < 5)
  have hsqrt5_lt3 : Real.sqrt 5 < 3 := by
    calc
      Real.sqrt 5 < Real.sqrt (3 ^ 2) := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      _ = 3 := Real.sqrt_sq (by norm_num)
  have hφ_gt1 : 1 < φ := by change 1 < (1 + Real.sqrt 5) / 2; linarith
  have hφ_lt2 : φ < 2 := by change (1 + Real.sqrt 5) / 2 < 2; linarith
  have hφ_pos : 0 < φ := lt_trans zero_lt_one hφ_gt1
  have hr_pos : 0 < r := lt_of_lt_of_le zero_lt_one hr
  have hφ_inv : 1 / φ = (Real.sqrt 5 - 1) / 2 := by
    rw [div_eq_iff (ne_of_gt hφ_pos)]
    change 1 = (Real.sqrt 5 - 1) / 2 * ((1 + Real.sqrt 5) / 2)
    have hprod : (Real.sqrt 5 - 1) / 2 * ((1 + Real.sqrt 5) / 2) = (Real.sqrt 5 ^ 2 - 1) / 4 := by ring
    rw [hprod, hsq5]; norm_num
  have hφ_sq : φ * φ = φ + 1 := by
    change ((1 + Real.sqrt 5) / 2) * ((1 + Real.sqrt 5) / 2) = (1 + Real.sqrt 5) / 2 + 1
    have : ((1 + Real.sqrt 5) / 2) * ((1 + Real.sqrt 5) / 2) = (1 + 2 * Real.sqrt 5 + Real.sqrt 5 ^ 2) / 4 := by ring
    rw [this, hsq5]; ring
  have hmax : max (1 / φ) (1 / 2) = 1 / φ := by
    apply max_eq_left
    rw [div_le_div_iff₀ (by norm_num) hφ_pos]; linarith
  let α₁ : ℝ := 1 / φ + 1 / r
  let α₂ : ℝ := (r * φ) / (r * φ + r - 1)
  let α : ℝ := min 1 (min α₁ α₂)
  have hden_pos : 0 < r * φ + r - 1 := by nlinarith
  have hφ_sub_lt1 : (Real.sqrt 5 - 1) / 2 < 1 := by linarith
  have hα₁_gt : (Real.sqrt 5 - 1) / 2 < α₁ := by
    change (Real.sqrt 5 - 1) / 2 < 1 / φ + 1 / r
    rw [hφ_inv]
    linarith [div_pos zero_lt_one hr_pos]
  have hα₂_gt : (Real.sqrt 5 - 1) / 2 < α₂ := by
    change (Real.sqrt 5 - 1) / 2 < (r * φ) / (r * φ + r - 1)
    rw [← hφ_inv, div_lt_div_iff₀ hφ_pos hden_pos]
    rw [mul_assoc, hφ_sq]
    nlinarith
  have hα_gt : (Real.sqrt 5 - 1) / 2 < α :=
    lt_min hφ_sub_lt1 (lt_min hα₁_gt hα₂_gt)
  have hα0 : 0 ≤ α := le_trans (by linarith) (le_of_lt hα_gt)
  have hα1 : α ≤ 1 := min_le_left _ _
  have hα3 : α ≤ 1 / φ + 1 / r := le_trans (min_le_right _ _) (min_le_left _ _)
  have hα_le_α₂ : α ≤ α₂ := le_trans (min_le_right _ _) (min_le_right _ _)
  have hfac_eq : 1 + (1 - 1 / r) * (1 / φ) = (r * φ + r - 1) / (r * φ) := by
    field_simp [ne_of_gt hr_pos, ne_of_gt hφ_pos]
    ring
  have hfac_nonneg : 0 ≤ 1 + (1 - 1 / r) * (1 / φ) := by
    rw [hfac_eq]
    exact div_nonneg (le_of_lt hden_pos) (le_of_lt (mul_pos hr_pos hφ_pos))
  have hαβ : α * (1 + (1 - 1 / r) * max (1 / φ) (1 / 2)) ≤ 1 := by
    rw [hmax]
    calc
      α * (1 + (1 - 1 / r) * (1 / φ))
          ≤ α₂ * (1 + (1 - 1 / r) * (1 / φ)) := mul_le_mul_of_nonneg_right hα_le_α₂ hfac_nonneg
      _ = ((r * φ) / (r * φ + r - 1)) * ((r * φ + r - 1) / (r * φ)) := by rw [hfac_eq]
      _ = 1 := by
        rw [div_mul_div_cancel₀ (ne_of_gt hden_pos), div_self (ne_of_gt (mul_pos hr_pos hφ_pos))]
  exact ⟨α, hα_gt, exists_complete_draft_and_eliminate_boundedRatio hv hr hbr hφ_gt1 hα0 hα1 hα3 hαβ⟩

end DraftAndEliminate

/-! ## Section 3: Ordinal & Top-`k` Approximation Frontier

1. **Original Theorem (`HasDistinctTopKGoods`)**: When agents have pairwise disjoint sets of top-`k`
   goods (`k ≥ 1`), one greedy round plus `P2FA` yields a complete `((k + 1) / (k + 2))`-`EFX0` and
   `EF1` allocation for all `n ≥ 1, m ≥ 0` (`k = 1 → 2/3`, recovering Markakis–Santorinaios 2023
   Cor. 4.3; `k = 2 → 3/4`; `k = 3 → 4/5`).
2. **Markakis–Santorinaios (2023) Theorem 4.1 (`HasCommonTopNSet`)**: Agreement on the unordered
   set of the top `n` goods yields a complete `2/3`-`EFX0` and `EF1` allocation.
3. **Markakis–Santorinaios (2023) Corollary 4.1 (`HasCommonTopRanking`)**: Identical ordinal
   ranking on a common set of at least `k * n` top goods (`k ≥ 1`) yields a complete
   `(k / (k + 1))`-`EFX0` and `EF1` allocation via `exists_complete_isEFX0_IDO` + `P2FA`.
-/

section OrdinalTopK

variable {ι γ R : Type*}

/-- Pairwise disjoint top-`k` good sets: each agent `i` has a set `T i` of `k` goods such that
the sets `T i` are pairwise disjoint and `i` values every good in `T i` at least as much as every
good outside `T i`. -/
def HasDistinctTopKGoods [LE R] (k : ℕ) (v : ι → γ → R) : Prop :=
  ∃ T : ι → Finset γ,
    (∀ i, (T i).card = k) ∧
    Pairwise (fun i j => Disjoint (T i) (T j)) ∧
    ∀ i, ∀ g ∈ T i, ∀ h ∉ T i, v i h ≤ v i g

/-- Common top-`n` set of goods (Markakis–Santorinaios 2023): there exists a set `S` of `|ι|`
goods such that every agent values every good in `S` at least as much as every good outside `S`. -/
def HasCommonTopNSet [Fintype ι] [LE R] (v : ι → γ → R) : Prop :=
  ∃ S : Finset γ, S.card = Fintype.card ι ∧ ∀ i, ∀ g ∈ S, ∀ h ∉ S, v i h ≤ v i g

/-- Common top-`ℓ` ranking (Markakis–Santorinaios 2023): there exists a set `S` of at least `ℓ`
goods on which all agents share an identical ordinal ranking (`IsIDO`), and every agent values
every good in `S` at least as much as every good outside `S`. -/
def HasCommonTopRanking [LE R] (ℓ : ℕ) (v : ι → γ → R) : Prop :=
  ∃ S : Finset γ, ℓ ≤ S.card ∧
    IsIDO (fun i (g : {x // x ∈ S}) => v i g.1) ∧
    ∀ i, ∀ g ∈ S, ∀ h ∉ S, v i h ≤ v i g

/-- **Original Theorem — Distinct Top-`k` Goods `((k+1)/(k+2))`-`EFX0` + `EF1`**:
If agents have pairwise disjoint top-`k` good sets (`k : ℕ`; at `k = 0` this holds vacuously for
all profiles and recovers `1/2`-`EFX0` + `EF1`), then a complete `((k + 1) / (k + 2))`-`EFX0` and
`EF1` allocation always exists. -/
theorem exists_complete_distinctTopK_EFX0
    [Fintype ι] [Nonempty ι] [DecidableEq ι]
    [Fintype γ] [DecidableEq γ]
    [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    {v : ι → γ → R} (hv : NonnegVal v) {k : ℕ}
    (htop : HasDistinctTopKGoods k v) :
    ∃ A : PartialAlloc ι γ,
      A.IsComplete ∧
      IsAlphaEFX0 (bundleVal v) (((k : R) + 1) / ((k : R) + 2)) A ∧
      IsEF1 (bundleVal v) A := by
  obtain ⟨T, hTcard, hTdisj, hTdom⟩ := htop
  let A₁ : PartialAlloc ι γ := ⟨T, hTdisj⟩
  let order : List ι := (Finset.univ : Finset ι).toList
  have hord_nodup : order.Nodup := Finset.nodup_toList _
  obtain ⟨A₂, hA₂_sub, _, hA₂_mem, hA₂_ne, _⟩ := exists_greedy_round v order hord_nodup A₁
  have hmem_order : ∀ i : ι, i ∈ order := fun i => Finset.mem_toList.mpr (Finset.mem_univ i)
  have hT_sub_A₂ : ∀ i : ι, T i ⊆ A₂.bundle i := by
    intro i
    rcases hA₂_mem i (hmem_order i) with hEq | ⟨g, _, _, hEq, _⟩
    · rw [hEq]
    · rw [hEq]; exact Finset.subset_insert _ _
  have hcard_le : ∀ i : ι, (A₂.bundle i).card ≤ k + 1 := by
    intro i
    rcases hA₂_mem i (hmem_order i) with hEq | ⟨g, _, _, hEq, _⟩
    · rw [hEq]; have := hTcard i; change (T i).card ≤ k + 1; omega
    · rw [hEq]
      calc
        (insert g (T i)).card ≤ (T i).card + 1 := Finset.card_insert_le _ _
        _ = k + 1 := by rw [hTcard i]
  have hk1_pos : (0 : R) < (k : R) + 1 := by positivity
  have hk2_pos : (0 : R) < (k : R) + 2 := by positivity
  -- `A₂` is exact `IsEFX0`
  have hA₂_efx : IsEFX0 (bundleVal v) A₂ := by
    intro i j g hg
    by_cases hij : i = j
    · subst hij
      exact bundleVal_mono hv i Finset.sdiff_subset
    · have hS_card : (A₂.bundle j \ {g}).card ≤ k := by
        have h1 : (A₂.bundle j \ {g}).card = (A₂.bundle j).card - 1 := by
          rw [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr hg), Finset.card_singleton]
        have h2 := hcard_le j
        omega
      by_cases hk0 : k = 0
      · have hemp : A₂.bundle j \ {g} = ∅ := Finset.card_eq_zero.mp (by omega)
        rw [hemp, bundleVal_empty]
        exact bundleVal_nonneg hv i _
      · have hk_pos : (0 : R) < (k : R) := by exact_mod_cast (Nat.pos_of_ne_zero hk0)
        have hS_disj : ∀ x ∈ A₂.bundle j \ {g}, x ∉ T i := by
          intro x hx hxTi
          have hxBj : x ∈ A₂.bundle j := (Finset.mem_sdiff.mp hx).1
          have hxBi : x ∈ A₂.bundle i := hT_sub_A₂ i hxTi
          exact Finset.disjoint_left.mp (A₂.pairwise_disjoint hij) hxBi hxBj
        have hsum_le :
            ((T i).card : R) * bundleVal v i (A₂.bundle j \ {g}) ≤
              ((A₂.bundle j \ {g}).card : R) * bundleVal v i (T i) := by
          simp only [bundleVal]
          calc
            ((T i).card : R) * ∑ x ∈ A₂.bundle j \ {g}, v i x
                = ∑ x ∈ A₂.bundle j \ {g}, ((T i).card : R) * v i x := Finset.mul_sum _ _ _
            _ = ∑ x ∈ A₂.bundle j \ {g}, ∑ _y ∈ T i, v i x := by
                  refine Finset.sum_congr rfl ?_
                  intro x _
                  rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ ∑ x ∈ A₂.bundle j \ {g}, ∑ y ∈ T i, v i y := by
                  refine Finset.sum_le_sum ?_
                  intro x hx
                  refine Finset.sum_le_sum ?_
                  intro y hy
                  exact hTdom i y hy x (hS_disj x hx)
            _ = ((A₂.bundle j \ {g}).card : R) * ∑ y ∈ T i, v i y := by
                  rw [Finset.sum_const, nsmul_eq_mul]
        have hTi_nonneg : 0 ≤ bundleVal v i (T i) := bundleVal_nonneg hv i (T i)
        have hS_card_le : ((A₂.bundle j \ {g}).card : R) ≤ (k : R) := by exact_mod_cast hS_card
        have hmul_le : (k : R) * bundleVal v i (A₂.bundle j \ {g}) ≤ (k : R) * bundleVal v i (A₂.bundle i) := by
          calc
            (k : R) * bundleVal v i (A₂.bundle j \ {g})
                = ((T i).card : R) * bundleVal v i (A₂.bundle j \ {g}) := by rw [hTcard i]
            _ ≤ ((A₂.bundle j \ {g}).card : R) * bundleVal v i (T i) := hsum_le
            _ ≤ (k : R) * bundleVal v i (T i) := mul_le_mul_of_nonneg_right hS_card_le hTi_nonneg
            _ ≤ (k : R) * bundleVal v i (A₂.bundle i) :=
                mul_le_mul_of_nonneg_left (bundleVal_mono hv i (hT_sub_A₂ i)) (le_of_lt hk_pos)
        exact le_of_mul_le_mul_left hmul_le hk_pos
  have hA₂_ef1 : IsEF1 (bundleVal v) A₂ := by
    intro i j hne
    obtain ⟨g, hg⟩ := hne
    exact ⟨g, hg, hA₂_efx i j g hg⟩
  let α : R := ((k : R) + 1) / ((k : R) + 2)
  let β : R := 1 / ((k : R) + 1)
  have hα0 : 0 ≤ α := div_nonneg (le_of_lt hk1_pos) (le_of_lt hk2_pos)
  have hα1 : α ≤ 1 := by
    rw [div_le_one hk2_pos]; linarith
  have hβ0 : 0 ≤ β := div_nonneg zero_le_one (le_of_lt hk1_pos)
  have hαβ : α * (1 + β) ≤ 1 := by
    have h1 : 1 + β = ((k : R) + 2) / ((k : R) + 1) := by
      change 1 + 1 / ((k : R) + 1) = ((k : R) + 2) / ((k : R) + 1)
      field_simp [ne_of_gt hk1_pos]
      ring
    rw [h1]
    change (((k : R) + 1) / ((k : R) + 2)) * (((k : R) + 2) / ((k : R) + 1)) ≤ 1
    rw [div_mul_div_cancel₀ (ne_of_gt hk2_pos), div_self (ne_of_gt hk1_pos)]
  have hA₂_alpha : IsAlphaEFX0 (bundleVal v) α A₂ := by
    intro i j g hg
    calc
      α * bundleVal v i (A₂.bundle j \ {g})
          ≤ 1 * bundleVal v i (A₂.bundle j \ {g}) :=
            mul_le_mul_of_nonneg_right hα1 (bundleVal_nonneg hv i _)
      _ = bundleVal v i (A₂.bundle j \ {g}) := one_mul _
      _ ≤ bundleVal v i (A₂.bundle i) := hA₂_efx i j g hg
  have hno_crit : ∀ i, ∀ g ∈ A₂.pool, v i g ≤ β * bundleVal v i (A₂.bundle i) := by
    intro i g hg
    obtain ⟨gᵢ, hgᵢ_pool, _, hBi, hgᵢ_max⟩ := hA₂_ne i (hmem_order i) ⟨g, hg⟩
    have hgᵢ_not_Ti : gᵢ ∉ T i := fun hmem =>
      (Finset.mem_sdiff.mp hgᵢ_pool).2 (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hmem⟩)
    have hg_not_Ti : g ∉ T i := fun hmem =>
      (Finset.mem_sdiff.mp (hA₂_sub hg)).2 (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hmem⟩)
    have hBi_card : (A₂.bundle i).card = k + 1 := by
      rw [hBi]
      change (insert gᵢ (T i)).card = k + 1
      rw [Finset.card_insert_of_notMem hgᵢ_not_Ti, hTcard i]
    have hsum : ((k : R) + 1) * v i g ≤ bundleVal v i (A₂.bundle i) := by
      have hcast : ((k : R) + 1) = ((A₂.bundle i).card : R) := by
        rw [hBi_card]; push_cast; ring
      rw [hcast]
      calc
        ((A₂.bundle i).card : R) * v i g = ∑ _y ∈ A₂.bundle i, v i g := by
          rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ y ∈ A₂.bundle i, v i y := by
          refine Finset.sum_le_sum ?_
          intro y hy
          rw [hBi] at hy
          rcases Finset.mem_insert.mp hy with rfl | hyTi
          · exact hgᵢ_max g hg
          · exact hTdom i y hyTi g hg_not_Ti
    have hmul : ((k : R) + 1) * v i g ≤ ((k : R) + 1) * (β * bundleVal v i (A₂.bundle i)) := by
      change ((k : R) + 1) * v i g ≤ ((k : R) + 1) * ((1 / ((k : R) + 1)) * bundleVal v i (A₂.bundle i))
      rw [← mul_assoc, mul_one_div_cancel (ne_of_gt hk1_pos), one_mul]
      exact hsum
    exact le_of_mul_le_mul_left hmul hk1_pos
  obtain ⟨B, hB_comp, _, hB_alpha, hB_ef1, _⟩ :=
    p2fa_isAlphaEFX0_of_no_critical hv hα0 hβ0 hαβ hA₂_alpha hA₂_ef1 hno_crit
  exact ⟨B, hB_comp, hB_alpha, hB_ef1⟩

/-- **Markakis–Santorinaios (2023) Corollary 4.3 (`k = 1`)**: Distinct favorite goods yield a
complete `2/3`-`EFX0` and `EF1` allocation. -/
theorem exists_complete_two_thirds_EFX0_distinctFavorites
    [Fintype ι] [Nonempty ι] [DecidableEq ι]
    [Fintype γ] [DecidableEq γ]
    [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    {v : ι → γ → R} (hv : NonnegVal v)
    (htop : HasDistinctTopKGoods 1 v) :
    ∃ A : PartialAlloc ι γ,
      A.IsComplete ∧ IsAlphaEFX0 (bundleVal v) ((2 : R) / 3) A ∧ IsEF1 (bundleVal v) A := by
  have h := exists_complete_distinctTopK_EFX0 hv htop
  have hα : (((1 : ℕ) : R) + 1) / (((1 : ℕ) : R) + 2) = (2 : R) / 3 := by norm_num
  rwa [hα] at h

/-- **Original Corollary (`k = 2`)**: Pairwise disjoint top-2 good sets yield a complete
`3/4`-`EFX0` and `EF1` allocation. -/
theorem exists_complete_three_fourths_EFX0_distinctTopTwo
    [Fintype ι] [Nonempty ι] [DecidableEq ι]
    [Fintype γ] [DecidableEq γ]
    [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    {v : ι → γ → R} (hv : NonnegVal v)
    (htop : HasDistinctTopKGoods 2 v) :
    ∃ A : PartialAlloc ι γ,
      A.IsComplete ∧ IsAlphaEFX0 (bundleVal v) ((3 : R) / 4) A ∧ IsEF1 (bundleVal v) A := by
  have h := exists_complete_distinctTopK_EFX0 hv htop
  have hα : (((2 : ℕ) : R) + 1) / (((2 : ℕ) : R) + 2) = (3 : R) / 4 := by norm_num
  rwa [hα] at h

/-- **Original Corollary (`k = 3`)**: Pairwise disjoint top-3 good sets yield a complete
`4/5`-`EFX0` and `EF1` allocation. -/
theorem exists_complete_four_fifths_EFX0_distinctTopThree
    [Fintype ι] [Nonempty ι] [DecidableEq ι]
    [Fintype γ] [DecidableEq γ]
    [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    {v : ι → γ → R} (hv : NonnegVal v)
    (htop : HasDistinctTopKGoods 3 v) :
    ∃ A : PartialAlloc ι γ,
      A.IsComplete ∧ IsAlphaEFX0 (bundleVal v) ((4 : R) / 5) A ∧ IsEF1 (bundleVal v) A := by
  have h := exists_complete_distinctTopK_EFX0 hv htop
  have hα : (((3 : ℕ) : R) + 1) / (((3 : ℕ) : R) + 2) = (4 : R) / 5 := by norm_num
  rwa [hα] at h

/-- Auxiliary single-pass classification loop for Markakis–Santorinaios (2023) Theorem 4.1:
processes a nodup list of agents, assigning each either to the content set `C` (receiving one top
good from `T`) or to the non-content set `N` (receiving one non-top good from `Tᶜ`, to be paired
with a leftover good from `T` after the loop). -/
lemma exists_commonTopN_loop
    [Fintype ι] [Nonempty ι] [DecidableEq ι]
    [Fintype γ] [DecidableEq γ]
    [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    {v : ι → γ → R} (hv : NonnegVal v)
    {T : Finset γ} (hTcard : T.card = Fintype.card ι)
    (hTdom : ∀ i, ∀ g ∈ T, ∀ h ∉ T, v i h ≤ v i g) :
    ∀ (l : List ι), l.Nodup →
      ∃ (C N : Finset ι) (T_rem B_rem : Finset γ) (pick : ι → γ),
        Disjoint C N ∧
        (∀ i, i ∈ C ∪ N ↔ i ∈ l) ∧
        T_rem ⊆ T ∧
        B_rem ⊆ Tᶜ ∧
        T_rem.card + C.card = T.card ∧
        B_rem.card + N.card = Tᶜ.card ∧
        (∀ i ∈ C, pick i ∈ T \ T_rem) ∧
        (∀ i ∈ N, pick i ∈ Tᶜ \ B_rem) ∧
        (∀ i ∈ C ∪ N, ∀ j ∈ C ∪ N, pick i = pick j → i = j) ∧
        (∀ i ∈ C, (∀ g ∈ T_rem, v i g ≤ v i (pick i)) ∧
                  (∀ g ∈ B_rem, 2 * v i g ≤ v i (pick i))) ∧
        (∀ i ∈ N, (∀ g ∈ B_rem, v i g ≤ v i (pick i)) ∧
                  ∃ h_i ∈ T, (∀ g ∈ T_rem, v i g ≤ v i h_i) ∧
                    ∀ g ∈ T_rem, ((2 : R) / 3) * v i h_i ≤ v i g + v i (pick i)) := by
  have hT_ne : T.Nonempty := Finset.card_pos.mp (by rw [hTcard]; exact Fintype.card_pos)
  obtain ⟨g₀, _⟩ := hT_ne
  intro l
  induction l with
  | nil =>
    intro _
    refine ⟨∅, ∅, T, Tᶜ, fun _ => g₀,
      Finset.disjoint_empty_left _, ?_, Finset.Subset.refl _, Finset.Subset.refl _,
      by simp, by simp, ?_, ?_, ?_, ?_, ?_⟩
    · intro i; simp
    · intro i hi; simp at hi
    · intro i hi; simp at hi
    · intro i hi; simp at hi
    · intro i hi; simp at hi
    · intro i hi; simp at hi
  | cons a rest ih =>
    intro hnodup
    rw [List.nodup_cons] at hnodup
    obtain ⟨ha_not_rest, hrest_nodup⟩ := hnodup
    obtain ⟨C, N, T_rem, B_rem, pick, hCN_disj, hCN_mem, hTrem_sub, hBrem_sub, hcard_eq,
      hBcard_eq, hC_pick, hN_pick, hinj, hC_inv, hN_inv⟩ := ih hrest_nodup
    have ha_not_CN : a ∉ C ∪ N := fun hmem => ha_not_rest ((hCN_mem a).mp hmem)
    have ha_not_C : a ∉ C := fun hmem => ha_not_CN (Finset.mem_union_left N hmem)
    have ha_not_N : a ∉ N := fun hmem => ha_not_CN (Finset.mem_union_right C hmem)
    have hC_lt_card : C.card < Fintype.card ι := by
      have hssub : C ⊂ Finset.univ := Finset.ssubset_univ_iff.mpr (fun h => ha_not_C (h ▸ Finset.mem_univ a))
      exact Finset.card_lt_card hssub
    have hTrem_ne : T_rem.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hemp
      rw [hemp, Finset.card_empty, zero_add, hTcard] at hcard_eq
      omega
    obtain ⟨h_a, hh_a_mem, hh_a_max⟩ := Finset.exists_max_image T_rem (v a) hTrem_ne
    obtain ⟨g_1, hg_1_mem, hg_1_min⟩ := Finset.exists_min_image T_rem (v a) hTrem_ne
    -- Split on whether `B_rem` is nonempty and whether `a` is non-content
    by_cases hBne : B_rem.Nonempty
    · obtain ⟨g_2, hg_2_mem, hg_2_max⟩ := Finset.exists_max_image B_rem (v a) hBne
      by_cases hnonc : ((2 : R) / 3) * v a h_a ≤ v a g_1 + v a g_2
      · -- Agent `a` is non-content: enters `N`, picks `g_2` from `B_rem`
        let N' : Finset ι := insert a N
        let B_rem' : Finset γ := B_rem.erase g_2
        let pick' : ι → γ := Function.update pick a g_2
        have hBrem'_sub_B : B_rem' ⊆ B_rem := Finset.erase_subset _ _
        have hdisj' : Disjoint C N' := by
          rw [Finset.disjoint_insert_right]; exact ⟨ha_not_C, hCN_disj⟩
        have hmem' : ∀ i, i ∈ C ∪ N' ↔ i ∈ a :: rest := by
          intro i
          simp only [N', Finset.mem_union, Finset.mem_insert, List.mem_cons]
          constructor
          · rintro (hiC | rfl | hiN)
            · exact Or.inr ((hCN_mem i).mp (Finset.mem_union_left N hiC))
            · exact Or.inl rfl
            · exact Or.inr ((hCN_mem i).mp (Finset.mem_union_right C hiN))
          · rintro (rfl | hirest)
            · exact Or.inr (Or.inl rfl)
            · rcases Finset.mem_union.mp ((hCN_mem i).mpr hirest) with hiC | hiN
              · exact Or.inl hiC
              · exact Or.inr (Or.inr hiN)
        have hBcard_eq' : B_rem'.card + N'.card = Tᶜ.card := by
          have h1 : B_rem'.card + 1 = B_rem.card := Finset.card_erase_add_one hg_2_mem
          have h2 : N'.card = N.card + 1 := Finset.card_insert_of_notMem ha_not_N
          omega
        have hpick'_ne : ∀ i, i ≠ a → pick' i = pick i := fun i hi => Function.update_of_ne hi _ _
        refine ⟨C, N', T_rem, B_rem', pick', hdisj', hmem', hTrem_sub,
          hBrem'_sub_B.trans hBrem_sub, hcard_eq, hBcard_eq', ?_, ?_, ?_, ?_, ?_⟩
        · intro i hiC
          have hia : i ≠ a := fun h => ha_not_C (h ▸ hiC)
          rw [hpick'_ne i hia]
          exact hC_pick i hiC
        · intro i hiN'
          rcases Finset.mem_insert.mp hiN' with rfl | hiN
          · simp only [pick', Function.update_self, Finset.mem_sdiff]
            exact ⟨hBrem_sub hg_2_mem, Finset.notMem_erase _ _⟩
          · have hia : i ≠ a := fun h => ha_not_N (h ▸ hiN)
            rw [hpick'_ne i hia]
            have hp := hN_pick i hiN
            exact Finset.mem_sdiff.mpr
              ⟨(Finset.mem_sdiff.mp hp).1, fun hmem => (Finset.mem_sdiff.mp hp).2 (hBrem'_sub_B hmem)⟩
        · intro i hi j hj heq
          have hi' : i = a ∨ i ∈ C ∪ N := by
            rcases Finset.mem_union.mp hi with hiC | hiN'
            · exact Or.inr (Finset.mem_union_left N hiC)
            · rcases Finset.mem_insert.mp hiN' with rfl | hiN
              · exact Or.inl rfl
              · exact Or.inr (Finset.mem_union_right C hiN)
          have hj' : j = a ∨ j ∈ C ∪ N := by
            rcases Finset.mem_union.mp hj with hjC | hjN'
            · exact Or.inr (Finset.mem_union_left N hjC)
            · rcases Finset.mem_insert.mp hjN' with rfl | hjN
              · exact Or.inl rfl
              · exact Or.inr (Finset.mem_union_right C hjN)
          rcases hi' with hieq | hiCN <;> rcases hj' with hjeq | hjCN
          · exact hieq.trans hjeq.symm
          · subst i
            have hja : j ≠ a := fun h => ha_not_CN (h ▸ hjCN)
            simp only [pick', Function.update_self, Function.update_of_ne hja] at heq
            rcases Finset.mem_union.mp hjCN with hjC | hjN
            · have hpT : pick j ∈ T := (Finset.mem_sdiff.mp (hC_pick j hjC)).1
              have hg2_notT : g_2 ∉ T := Finset.mem_compl.mp (hBrem_sub hg_2_mem)
              exact absurd (heq ▸ hpT) hg2_notT
            · have hp_notB : pick j ∉ B_rem := (Finset.mem_sdiff.mp (hN_pick j hjN)).2
              exact absurd (heq ▸ hg_2_mem) hp_notB
          · subst j
            have hia : i ≠ a := fun h => ha_not_CN (h ▸ hiCN)
            simp only [pick', Function.update_self, Function.update_of_ne hia] at heq
            rcases Finset.mem_union.mp hiCN with hiC | hiN
            · have hpT : pick i ∈ T := (Finset.mem_sdiff.mp (hC_pick i hiC)).1
              have hg2_notT : g_2 ∉ T := Finset.mem_compl.mp (hBrem_sub hg_2_mem)
              exact absurd (heq.symm ▸ hpT) hg2_notT
            · have hp_notB : pick i ∉ B_rem := (Finset.mem_sdiff.mp (hN_pick i hiN)).2
              exact absurd (heq.symm ▸ hg_2_mem) hp_notB
          · have hia : i ≠ a := fun h => ha_not_CN (h ▸ hiCN)
            have hja : j ≠ a := fun h => ha_not_CN (h ▸ hjCN)
            rw [hpick'_ne i hia, hpick'_ne j hja] at heq
            exact hinj i hiCN j hjCN heq
        · intro i hiC
          have hia : i ≠ a := fun h => ha_not_C (h ▸ hiC)
          rw [hpick'_ne i hia]
          exact ⟨(hC_inv i hiC).1, fun g hg => (hC_inv i hiC).2 g (hBrem'_sub_B hg)⟩
        · intro i hiN'
          rcases Finset.mem_insert.mp hiN' with hieq | hiN
          · subst i
            simp only [pick', Function.update_self]
            refine ⟨fun g hg => hg_2_max g (hBrem'_sub_B hg), h_a, hTrem_sub hh_a_mem, hh_a_max, ?_⟩
            intro g hg
            exact le_trans hnonc (add_le_add (hg_1_min g hg) (le_refl _))
          · have hia : i ≠ a := fun h => ha_not_N (h ▸ hiN)
            rw [hpick'_ne i hia]
            obtain ⟨hB, h_i, hh_iT, hh_i_max, hh_i_bound⟩ := hN_inv i hiN
            exact ⟨fun g hg => hB g (hBrem'_sub_B hg), h_i, hh_iT, hh_i_max, hh_i_bound⟩
      · -- Agent `a` is content: enters `C`, picks `h_a` from `T_rem`
        push Not at hnonc
        let C' : Finset ι := insert a C
        let T_rem' : Finset γ := T_rem.erase h_a
        let pick' : ι → γ := Function.update pick a h_a
        have hTrem'_sub_T : T_rem' ⊆ T_rem := Finset.erase_subset _ _
        have hdisj' : Disjoint C' N := by
          rw [Finset.disjoint_insert_left]; exact ⟨ha_not_N, hCN_disj⟩
        have hmem' : ∀ i, i ∈ C' ∪ N ↔ i ∈ a :: rest := by
          intro i
          simp only [C', Finset.mem_union, Finset.mem_insert, List.mem_cons]
          constructor
          · rintro ((rfl | hiC) | hiN)
            · exact Or.inl rfl
            · exact Or.inr ((hCN_mem i).mp (Finset.mem_union_left N hiC))
            · exact Or.inr ((hCN_mem i).mp (Finset.mem_union_right C hiN))
          · rintro (rfl | hirest)
            · exact Or.inl (Or.inl rfl)
            · rcases Finset.mem_union.mp ((hCN_mem i).mpr hirest) with hiC | hiN
              · exact Or.inl (Or.inr hiC)
              · exact Or.inr hiN
        have hcard_eq' : T_rem'.card + C'.card = T.card := by
          have h1 : T_rem'.card + 1 = T_rem.card := Finset.card_erase_add_one hh_a_mem
          have h2 : C'.card = C.card + 1 := Finset.card_insert_of_notMem ha_not_C
          omega
        have hpick'_ne : ∀ i, i ≠ a → pick' i = pick i := fun i hi => Function.update_of_ne hi _ _
        have h2g2_le_ha : ∀ g ∈ B_rem, 2 * v a g ≤ v a h_a := by
          intro g hg
          have hg2_le_g1 : v a g_2 ≤ v a g_1 :=
            hTdom a g_1 (hTrem_sub hg_1_mem) g_2 (Finset.mem_compl.mp (hBrem_sub hg_2_mem))
          have hg_le_g2 : v a g ≤ v a g_2 := hg_2_max g hg
          have hv_ha_nonneg : 0 ≤ v a h_a := hv a h_a
          linarith
        refine ⟨C', N, T_rem', B_rem, pick', hdisj', hmem',
          hTrem'_sub_T.trans hTrem_sub, hBrem_sub, hcard_eq', hBcard_eq, ?_, ?_, ?_, ?_, ?_⟩
        · intro i hiC'
          rcases Finset.mem_insert.mp hiC' with rfl | hiC
          · simp only [pick', Function.update_self, Finset.mem_sdiff]
            exact ⟨hTrem_sub hh_a_mem, Finset.notMem_erase _ _⟩
          · have hia : i ≠ a := fun h => ha_not_C (h ▸ hiC)
            rw [hpick'_ne i hia]
            have hp := hC_pick i hiC
            exact Finset.mem_sdiff.mpr
              ⟨(Finset.mem_sdiff.mp hp).1, fun hmem => (Finset.mem_sdiff.mp hp).2 (hTrem'_sub_T hmem)⟩
        · intro i hiN
          have hia : i ≠ a := fun h => ha_not_N (h ▸ hiN)
          rw [hpick'_ne i hia]
          exact hN_pick i hiN
        · intro i hi j hj heq
          have hi' : i = a ∨ i ∈ C ∪ N := by
            rcases Finset.mem_union.mp hi with hiC' | hiN
            · rcases Finset.mem_insert.mp hiC' with rfl | hiC
              · exact Or.inl rfl
              · exact Or.inr (Finset.mem_union_left N hiC)
            · exact Or.inr (Finset.mem_union_right C hiN)
          have hj' : j = a ∨ j ∈ C ∪ N := by
            rcases Finset.mem_union.mp hj with hjC' | hjN
            · rcases Finset.mem_insert.mp hjC' with rfl | hjC
              · exact Or.inl rfl
              · exact Or.inr (Finset.mem_union_left N hjC)
            · exact Or.inr (Finset.mem_union_right C hjN)
          rcases hi' with hieq | hiCN <;> rcases hj' with hjeq | hjCN
          · exact hieq.trans hjeq.symm
          · subst i
            have hja : j ≠ a := fun h => ha_not_CN (h ▸ hjCN)
            simp only [pick', Function.update_self, Function.update_of_ne hja] at heq
            rcases Finset.mem_union.mp hjCN with hjC | hjN
            · have hp_notTrem : pick j ∉ T_rem := (Finset.mem_sdiff.mp (hC_pick j hjC)).2
              exact absurd (heq ▸ hh_a_mem) hp_notTrem
            · have hp_notT : pick j ∉ T := Finset.mem_compl.mp (Finset.mem_sdiff.mp (hN_pick j hjN)).1
              exact absurd (heq ▸ hTrem_sub hh_a_mem) hp_notT
          · subst j
            have hia : i ≠ a := fun h => ha_not_CN (h ▸ hiCN)
            simp only [pick', Function.update_self, Function.update_of_ne hia] at heq
            rcases Finset.mem_union.mp hiCN with hiC | hiN
            · have hp_notTrem : pick i ∉ T_rem := (Finset.mem_sdiff.mp (hC_pick i hiC)).2
              exact absurd (heq.symm ▸ hh_a_mem) hp_notTrem
            · have hp_notT : pick i ∉ T := Finset.mem_compl.mp (Finset.mem_sdiff.mp (hN_pick i hiN)).1
              exact absurd (heq.symm ▸ hTrem_sub hh_a_mem) hp_notT
          · have hia : i ≠ a := fun h => ha_not_CN (h ▸ hiCN)
            have hja : j ≠ a := fun h => ha_not_CN (h ▸ hjCN)
            rw [hpick'_ne i hia, hpick'_ne j hja] at heq
            exact hinj i hiCN j hjCN heq
        · intro i hiC'
          rcases Finset.mem_insert.mp hiC' with rfl | hiC
          · simp only [pick', Function.update_self]
            exact ⟨fun g hg => hh_a_max g (hTrem'_sub_T hg), h2g2_le_ha⟩
          · have hia : i ≠ a := fun h => ha_not_C (h ▸ hiC)
            rw [hpick'_ne i hia]
            exact ⟨fun g hg => (hC_inv i hiC).1 g (hTrem'_sub_T hg), (hC_inv i hiC).2⟩
        · intro i hiN
          have hia : i ≠ a := fun h => ha_not_N (h ▸ hiN)
          rw [hpick'_ne i hia]
          obtain ⟨hB, h_i, hh_iT, hh_i_max, hh_i_bound⟩ := hN_inv i hiN
          exact ⟨hB, h_i, hh_iT,
            fun g hg => hh_i_max g (hTrem'_sub_T hg),
            fun g hg => hh_i_bound g (hTrem'_sub_T hg)⟩
    · -- `B_rem = ∅`: agent `a` enters `C` and picks `h_a` from `T_rem`
      rw [Finset.not_nonempty_iff_eq_empty] at hBne
      let C' : Finset ι := insert a C
      let T_rem' : Finset γ := T_rem.erase h_a
      let pick' : ι → γ := Function.update pick a h_a
      have hTrem'_sub_T : T_rem' ⊆ T_rem := Finset.erase_subset _ _
      have hdisj' : Disjoint C' N := by
        rw [Finset.disjoint_insert_left]; exact ⟨ha_not_N, hCN_disj⟩
      have hmem' : ∀ i, i ∈ C' ∪ N ↔ i ∈ a :: rest := by
        intro i
        simp only [C', Finset.mem_union, Finset.mem_insert, List.mem_cons]
        constructor
        · rintro ((rfl | hiC) | hiN)
          · exact Or.inl rfl
          · exact Or.inr ((hCN_mem i).mp (Finset.mem_union_left N hiC))
          · exact Or.inr ((hCN_mem i).mp (Finset.mem_union_right C hiN))
        · rintro (rfl | hirest)
          · exact Or.inl (Or.inl rfl)
          · rcases Finset.mem_union.mp ((hCN_mem i).mpr hirest) with hiC | hiN
            · exact Or.inl (Or.inr hiC)
            · exact Or.inr hiN
      have hcard_eq' : T_rem'.card + C'.card = T.card := by
        have h1 : T_rem'.card + 1 = T_rem.card := Finset.card_erase_add_one hh_a_mem
        have h2 : C'.card = C.card + 1 := Finset.card_insert_of_notMem ha_not_C
        omega
      have hpick'_ne : ∀ i, i ≠ a → pick' i = pick i := fun i hi => Function.update_of_ne hi _ _
      refine ⟨C', N, T_rem', B_rem, pick', hdisj', hmem',
        hTrem'_sub_T.trans hTrem_sub, hBrem_sub, hcard_eq', hBcard_eq, ?_, ?_, ?_, ?_, ?_⟩
      · intro i hiC'
        rcases Finset.mem_insert.mp hiC' with rfl | hiC
        · simp only [pick', Function.update_self, Finset.mem_sdiff]
          exact ⟨hTrem_sub hh_a_mem, Finset.notMem_erase _ _⟩
        · have hia : i ≠ a := fun h => ha_not_C (h ▸ hiC)
          rw [hpick'_ne i hia]
          have hp := hC_pick i hiC
          exact Finset.mem_sdiff.mpr
            ⟨(Finset.mem_sdiff.mp hp).1, fun hmem => (Finset.mem_sdiff.mp hp).2 (hTrem'_sub_T hmem)⟩
      · intro i hiN
        have hia : i ≠ a := fun h => ha_not_N (h ▸ hiN)
        rw [hpick'_ne i hia]
        exact hN_pick i hiN
      · intro i hi j hj heq
        have hi' : i = a ∨ i ∈ C ∪ N := by
          rcases Finset.mem_union.mp hi with hiC' | hiN
          · rcases Finset.mem_insert.mp hiC' with rfl | hiC
            · exact Or.inl rfl
            · exact Or.inr (Finset.mem_union_left N hiC)
          · exact Or.inr (Finset.mem_union_right C hiN)
        have hj' : j = a ∨ j ∈ C ∪ N := by
          rcases Finset.mem_union.mp hj with hjC' | hjN
          · rcases Finset.mem_insert.mp hjC' with rfl | hjC
            · exact Or.inl rfl
            · exact Or.inr (Finset.mem_union_left N hjC)
          · exact Or.inr (Finset.mem_union_right C hjN)
        rcases hi' with hieq | hiCN <;> rcases hj' with hjeq | hjCN
        · exact hieq.trans hjeq.symm
        · subst i
          have hja : j ≠ a := fun h => ha_not_CN (h ▸ hjCN)
          simp only [pick', Function.update_self, Function.update_of_ne hja] at heq
          rcases Finset.mem_union.mp hjCN with hjC | hjN
          · have hp_notTrem : pick j ∉ T_rem := (Finset.mem_sdiff.mp (hC_pick j hjC)).2
            exact absurd (heq ▸ hh_a_mem) hp_notTrem
          · have hp_notT : pick j ∉ T := Finset.mem_compl.mp (Finset.mem_sdiff.mp (hN_pick j hjN)).1
            exact absurd (heq ▸ hTrem_sub hh_a_mem) hp_notT
        · subst j
          have hia : i ≠ a := fun h => ha_not_CN (h ▸ hiCN)
          simp only [pick', Function.update_self, Function.update_of_ne hia] at heq
          rcases Finset.mem_union.mp hiCN with hiC | hiN
          · have hp_notTrem : pick i ∉ T_rem := (Finset.mem_sdiff.mp (hC_pick i hiC)).2
            exact absurd (heq.symm ▸ hh_a_mem) hp_notTrem
          · have hp_notT : pick i ∉ T := Finset.mem_compl.mp (Finset.mem_sdiff.mp (hN_pick i hiN)).1
            exact absurd (heq.symm ▸ hTrem_sub hh_a_mem) hp_notT
        · have hia : i ≠ a := fun h => ha_not_CN (h ▸ hiCN)
          have hja : j ≠ a := fun h => ha_not_CN (h ▸ hjCN)
          rw [hpick'_ne i hia, hpick'_ne j hja] at heq
          exact hinj i hiCN j hjCN heq
      · intro i hiC'
        rcases Finset.mem_insert.mp hiC' with rfl | hiC
        · simp only [pick', Function.update_self]
          exact ⟨fun g hg => hh_a_max g (hTrem'_sub_T hg), fun g hg => by rw [hBne] at hg; simp at hg⟩
        · have hia : i ≠ a := fun h => ha_not_C (h ▸ hiC)
          rw [hpick'_ne i hia]
          exact ⟨fun g hg => (hC_inv i hiC).1 g (hTrem'_sub_T hg), (hC_inv i hiC).2⟩
      · intro i hiN
        have hia : i ≠ a := fun h => ha_not_N (h ▸ hiN)
        rw [hpick'_ne i hia]
        obtain ⟨hB, h_i, hh_iT, hh_i_max, hh_i_bound⟩ := hN_inv i hiN
        exact ⟨hB, h_i, hh_iT,
          fun g hg => hh_i_max g (hTrem'_sub_T hg),
          fun g hg => hh_i_bound g (hTrem'_sub_T hg)⟩

/-- **Markakis–Santorinaios (2023) Theorem 4.1 (`CommonTopNSet`)**:
If all agents agree on the unordered set of the top `n` goods, then a complete `2/3`-`EFX0` and
`EF1` allocation always exists. -/
theorem exists_complete_two_thirds_EFX0_commonTopNSet
    [Fintype ι] [Nonempty ι] [DecidableEq ι]
    [Fintype γ] [DecidableEq γ]
    [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    {v : ι → γ → R} (hv : NonnegVal v)
    (htop : HasCommonTopNSet v) :
    ∃ A : PartialAlloc ι γ,
      A.IsComplete ∧ IsAlphaEFX0 (bundleVal v) ((2 : R) / 3) A ∧ IsEF1 (bundleVal v) A := by
  obtain ⟨T, hTcard, hTdom⟩ := htop
  obtain ⟨C, N, T_rem, B_rem, pick, hCN_disj, hCN_mem, hTrem_sub, hBrem_sub, hcard_eq,
    hBcard_eq, hC_pick, hN_pick, hinj, hC_inv, hN_inv⟩ :=
    exists_commonTopN_loop hv hTcard hTdom (Finset.univ : Finset ι).toList (Finset.nodup_toList _)
  have hCN_univ : C ∪ N = Finset.univ := by
    ext i
    simp [hCN_mem i]
  have hCN_card : C.card + N.card = Fintype.card ι := by
    rw [← Finset.card_union_of_disjoint hCN_disj, hCN_univ, Finset.card_univ]
  have hN_eq_Trem : N.card = T_rem.card := by omega
  let e : {i // i ∈ N} ≃ {g // g ∈ T_rem} :=
    Fintype.equivOfCardEq (by simp [hN_eq_Trem])
  let bdl : ι → Finset γ := fun i =>
    if hi : i ∈ N then {(e ⟨i, hi⟩).1, pick i} else {pick i}
  have hdisj_bdl : Pairwise (fun i j => Disjoint (bdl i) (bdl j)) := by
    intro i j hij
    rw [Finset.disjoint_left]
    intro x hxi hxj
    have hiCN : i ∈ C ∪ N := hCN_univ ▸ Finset.mem_univ i
    have hjCN : j ∈ C ∪ N := hCN_univ ▸ Finset.mem_univ j
    by_cases hiN : i ∈ N <;> by_cases hjN : j ∈ N
    · simp only [bdl, hiN, hjN, ↓reduceDIte, Finset.mem_insert, Finset.mem_singleton] at hxi hxj
      rcases hxi with rfl | rfl <;> rcases hxj with heq | heq
      · have hsub : (⟨i, hiN⟩ : {k // k ∈ N}) = ⟨j, hjN⟩ := e.injective (Subtype.ext heq)
        exact hij (congrArg Subtype.val hsub)
      · have h1 : (e ⟨i, hiN⟩).1 ∈ T := hTrem_sub (e ⟨i, hiN⟩).2
        have h2 : pick j ∉ T := Finset.mem_compl.mp (Finset.mem_sdiff.mp (hN_pick j hjN)).1
        exact h2 (heq ▸ h1)
      · have h1 : (e ⟨j, hjN⟩).1 ∈ T := hTrem_sub (e ⟨j, hjN⟩).2
        have h2 : pick i ∉ T := Finset.mem_compl.mp (Finset.mem_sdiff.mp (hN_pick i hiN)).1
        exact h2 (heq.symm ▸ h1)
      · exact hij (hinj i hiCN j hjCN heq)
    · have hjC : j ∈ C := (Finset.mem_union.mp hjCN).resolve_right hjN
      simp only [bdl, hiN, hjN, ↓reduceDIte, Finset.mem_insert, Finset.mem_singleton] at hxi hxj
      rcases hxi with rfl | rfl
      · have h1 : (e ⟨i, hiN⟩).1 ∈ T_rem := (e ⟨i, hiN⟩).2
        have h2 : pick j ∉ T_rem := (Finset.mem_sdiff.mp (hC_pick j hjC)).2
        exact h2 (hxj ▸ h1)
      · exact hij (hinj i hiCN j hjCN hxj)
    · have hiC : i ∈ C := (Finset.mem_union.mp hiCN).resolve_right hiN
      simp only [bdl, hiN, hjN, ↓reduceDIte, Finset.mem_insert, Finset.mem_singleton] at hxi hxj
      rcases hxj with heq | heq
      · have h1 : (e ⟨j, hjN⟩).1 ∈ T_rem := (e ⟨j, hjN⟩).2
        have h2 : pick i ∉ T_rem := (Finset.mem_sdiff.mp (hC_pick i hiC)).2
        rw [← hxi, heq] at h2
        exact h2 h1
      · exact hij (hinj i hiCN j hjCN (hxi.symm.trans heq))
    · simp only [bdl, hiN, hjN, ↓reduceDIte, Finset.mem_singleton] at hxi hxj
      exact hij (hinj i hiCN j hjCN (hxi.symm.trans hxj))
  let A : PartialAlloc ι γ := ⟨bdl, hdisj_bdl⟩
  have hpool_sub_Brem : A.pool ⊆ B_rem := by
    intro g hg
    by_cases hgT : g ∈ T
    · by_cases hgTrem : g ∈ T_rem
      · exfalso
        let i_sub := e.symm ⟨g, hgTrem⟩
        have hmem_bdl : g ∈ A.bundle i_sub.1 := by
          change g ∈ bdl i_sub.1
          simp only [bdl, i_sub.2, ↓reduceDIte, Finset.mem_insert]
          left
          exact (congrArg Subtype.val (e.apply_symm_apply ⟨g, hgTrem⟩)).symm
        exact (Finset.mem_sdiff.mp hg).2 (Finset.mem_biUnion.mpr ⟨i_sub.1, Finset.mem_univ _, hmem_bdl⟩)
      · exfalso
        have hTdiff_card : (T \ T_rem).card = C.card := by
          rw [Finset.card_sdiff_of_subset hTrem_sub]; omega
        have himg_sub : C.image pick ⊆ T \ T_rem := by
          intro x hx
          obtain ⟨i, hiC, rfl⟩ := Finset.mem_image.mp hx
          exact hC_pick i hiC
        have himg_card : (C.image pick).card = C.card := by
          rw [Finset.card_image_iff]
          intro i hi j hj heq
          exact hinj i (Finset.mem_union_left N hi) j (Finset.mem_union_left N hj) heq
        have himg_eq : C.image pick = T \ T_rem :=
          Finset.eq_of_subset_of_card_le himg_sub (by rw [hTdiff_card, himg_card])
        have hg_img : g ∈ C.image pick := himg_eq ▸ Finset.mem_sdiff.mpr ⟨hgT, hgTrem⟩
        obtain ⟨i, hiC, rfl⟩ := Finset.mem_image.mp hg_img
        have hiN : i ∉ N := Finset.disjoint_left.mp hCN_disj hiC
        have hmem_bdl : pick i ∈ A.bundle i := by
          change pick i ∈ bdl i
          simp [bdl, hiN]
        exact (Finset.mem_sdiff.mp hg).2 (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hmem_bdl⟩)
    · by_contra hg_notB
      have hBdiff_card : (Tᶜ \ B_rem).card = N.card := by
        rw [Finset.card_sdiff_of_subset hBrem_sub]; omega
      have himg_sub : N.image pick ⊆ Tᶜ \ B_rem := by
        intro x hx
        obtain ⟨i, hiN, rfl⟩ := Finset.mem_image.mp hx
        exact hN_pick i hiN
      have himg_card : (N.image pick).card = N.card := by
        rw [Finset.card_image_iff]
        intro i hi j hj heq
        exact hinj i (Finset.mem_union_right C hi) j (Finset.mem_union_right C hj) heq
      have himg_eq : N.image pick = Tᶜ \ B_rem :=
        Finset.eq_of_subset_of_card_le himg_sub (by rw [hBdiff_card, himg_card])
      have hg_img : g ∈ N.image pick :=
        himg_eq ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_compl.mpr hgT, hg_notB⟩
      obtain ⟨i, hiN, rfl⟩ := Finset.mem_image.mp hg_img
      have hmem_bdl : pick i ∈ A.bundle i := by
        change pick i ∈ bdl i
        simp [bdl, hiN]
      exact (Finset.mem_sdiff.mp hg).2 (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hmem_bdl⟩)
  -- Helper: for `i ∈ N`, `(e ⟨i, hiN⟩).1 ≠ pick i`, so `bundleVal v i (A.bundle i) = v i (e ...) + v i (pick i)`
  have he_ne_pick : ∀ (i : ι) (hiN : i ∈ N), (e ⟨i, hiN⟩).1 ≠ pick i := by
    intro i hiN heq
    have h1 : (e ⟨i, hiN⟩).1 ∈ T := hTrem_sub (e ⟨i, hiN⟩).2
    have h2 : pick i ∉ T := Finset.mem_compl.mp (Finset.mem_sdiff.mp (hN_pick i hiN)).1
    exact h2 (heq ▸ h1)
  have hval_N : ∀ (i : ι) (hiN : i ∈ N),
      bundleVal v i (A.bundle i) = v i (e ⟨i, hiN⟩).1 + v i (pick i) := by
    intro i hiN
    change bundleVal v i (bdl i) = _
    simp only [bdl, hiN, ↓reduceDIte, bundleVal]
    rw [Finset.sum_insert (by simp [he_ne_pick i hiN]), Finset.sum_singleton]
  have hval_C : ∀ (i : ι) (hiC : i ∈ C),
      bundleVal v i (A.bundle i) = v i (pick i) := by
    intro i hiC
    have hiN : i ∉ N := Finset.disjoint_left.mp hCN_disj hiC
    change bundleVal v i (bdl i) = _
    simp [bdl, hiN, bundleVal_singleton]
  -- Every agent `i` has some top good `t ∈ T` inside `A.bundle i`
  have hhas_top : ∀ i : ι, ∃ t ∈ A.bundle i, t ∈ T := by
    intro i
    by_cases hiN : i ∈ N
    · refine ⟨(e ⟨i, hiN⟩).1, ?_, hTrem_sub (e ⟨i, hiN⟩).2⟩
      change (e ⟨i, hiN⟩).1 ∈ bdl i
      simp [bdl, hiN]
    · have hiC : i ∈ C := (Finset.mem_union.mp (hCN_univ ▸ Finset.mem_univ i)).resolve_right hiN
      refine ⟨pick i, ?_, (Finset.mem_sdiff.mp (hC_pick i hiC)).1⟩
      change pick i ∈ bdl i
      simp [bdl, hiN]
  -- `A` is `2/3`-EFX0
  have hA_alpha : IsAlphaEFX0 (bundleVal v) ((2 : R) / 3) A := by
    intro i j g hg
    by_cases hjN : j ∈ N
    · have hBj : A.bundle j = {(e ⟨j, hjN⟩).1, pick j} := by
        change bdl j = _; simp [bdl, hjN]
      have hne_j := he_ne_pick j hjN
      have hrem_cases : A.bundle j \ {g} = {pick j} ∨ A.bundle j \ {g} = {(e ⟨j, hjN⟩).1} := by
        rw [hBj] at hg ⊢
        rcases Finset.mem_insert.mp hg with rfl | hg2
        · left
          ext x
          simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨rfl | rfl, hne⟩
            · exact absurd rfl hne
            · rfl
          · rintro rfl
            exact ⟨Or.inr rfl, hne_j.symm⟩
        · have hgp : g = pick j := Finset.mem_singleton.mp hg2
          subst hgp
          right
          ext x
          simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨rfl | rfl, hne⟩
            · rfl
            · exact absurd rfl hne
          · rintro rfl
            exact ⟨Or.inl rfl, hne_j⟩
      have hpickj_notT : pick j ∉ T := Finset.mem_compl.mp (Finset.mem_sdiff.mp (hN_pick j hjN)).1
      by_cases hiN : i ∈ N
      · obtain ⟨_, h_i, hh_iT, hh_i_max, hh_i_bound⟩ := hN_inv i hiN
        have hrem_le : bundleVal v i (A.bundle j \ {g}) ≤ v i h_i := by
          rcases hrem_cases with hrem | hrem <;> rw [hrem, bundleVal_singleton]
          · exact hTdom i h_i hh_iT (pick j) hpickj_notT
          · exact hh_i_max (e ⟨j, hjN⟩).1 (e ⟨j, hjN⟩).2
        calc
          ((2 : R) / 3) * bundleVal v i (A.bundle j \ {g})
              ≤ ((2 : R) / 3) * v i h_i := mul_le_mul_of_nonneg_left hrem_le (by norm_num)
          _ ≤ v i (e ⟨i, hiN⟩).1 + v i (pick i) := hh_i_bound (e ⟨i, hiN⟩).1 (e ⟨i, hiN⟩).2
          _ = bundleVal v i (A.bundle i) := (hval_N i hiN).symm
      · have hiC : i ∈ C := (Finset.mem_union.mp (hCN_univ ▸ Finset.mem_univ i)).resolve_right hiN
        have hpicki_T : pick i ∈ T := (Finset.mem_sdiff.mp (hC_pick i hiC)).1
        have hrem_le : bundleVal v i (A.bundle j \ {g}) ≤ v i (pick i) := by
          rcases hrem_cases with hrem | hrem <;> rw [hrem, bundleVal_singleton]
          · exact hTdom i (pick i) hpicki_T (pick j) hpickj_notT
          · exact (hC_inv i hiC).1 (e ⟨j, hjN⟩).1 (e ⟨j, hjN⟩).2
        rw [hval_C i hiC]
        calc
          ((2 : R) / 3) * bundleVal v i (A.bundle j \ {g})
              ≤ 1 * bundleVal v i (A.bundle j \ {g}) :=
                mul_le_mul_of_nonneg_right (by norm_num) (bundleVal_nonneg hv i _)
          _ = bundleVal v i (A.bundle j \ {g}) := one_mul _
          _ ≤ v i (pick i) := hrem_le
    · have hBj : A.bundle j = {pick j} := by
        change bdl j = _; simp [bdl, hjN]
      have hgp : g = pick j := Finset.mem_singleton.mp (hBj ▸ hg)
      rw [hBj, hgp, Finset.sdiff_self, bundleVal_empty, mul_zero]
      exact bundleVal_nonneg hv i _
  -- `A` is `EF1`
  have hA_ef1 : IsEF1 (bundleVal v) A := by
    intro i j _
    by_cases hjN : j ∈ N
    · have hBj : A.bundle j = {(e ⟨j, hjN⟩).1, pick j} := by
        change bdl j = _; simp [bdl, hjN]
      refine ⟨(e ⟨j, hjN⟩).1, by rw [hBj]; simp, ?_⟩
      have hrem : A.bundle j \ {(e ⟨j, hjN⟩).1} = {pick j} := by
        rw [hBj]
        ext x
        simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | rfl, hne⟩
          · exact absurd rfl hne
          · rfl
        · rintro rfl
          exact ⟨Or.inr rfl, (he_ne_pick j hjN).symm⟩
      rw [hrem, bundleVal_singleton]
      obtain ⟨t, htA, htT⟩ := hhas_top i
      have hpickj_notT : pick j ∉ T := Finset.mem_compl.mp (Finset.mem_sdiff.mp (hN_pick j hjN)).1
      exact le_trans (hTdom i t htT (pick j) hpickj_notT)
        (Finset.single_le_sum (f := v i) (fun x _ => hv i x) htA)
    · have hBj : A.bundle j = {pick j} := by
        change bdl j = _; simp [bdl, hjN]
      refine ⟨pick j, by rw [hBj]; simp, ?_⟩
      rw [hBj, Finset.sdiff_self, bundleVal_empty]
      exact bundleVal_nonneg hv i _
  -- No critical goods for `β = 1/2`
  have hno_crit : ∀ i, ∀ g ∈ A.pool, v i g ≤ ((1 : R) / 2) * bundleVal v i (A.bundle i) := by
    intro i g hg
    have hgB : g ∈ B_rem := hpool_sub_Brem hg
    have hg_notT : g ∉ T := Finset.mem_compl.mp (hBrem_sub hgB)
    have h2 : 2 * v i g ≤ bundleVal v i (A.bundle i) := by
      by_cases hiN : i ∈ N
      · rw [hval_N i hiN]
        have h1 : v i g ≤ v i (e ⟨i, hiN⟩).1 := hTdom i (e ⟨i, hiN⟩).1 (hTrem_sub (e ⟨i, hiN⟩).2) g hg_notT
        have h2' : v i g ≤ v i (pick i) := (hN_inv i hiN).1 g hgB
        linarith
      · have hiC : i ∈ C := (Finset.mem_union.mp (hCN_univ ▸ Finset.mem_univ i)).resolve_right hiN
        rw [hval_C i hiC]
        exact (hC_inv i hiC).2 g hgB
    linarith
  obtain ⟨B, hB_comp, _, hB_alpha, hB_ef1, _⟩ :=
    p2fa_isAlphaEFX0_of_no_critical hv (by norm_num) (by norm_num) (by norm_num)
      hA_alpha hA_ef1 hno_crit
  exact ⟨B, hB_comp, hB_alpha, hB_ef1⟩

/-- **Markakis–Santorinaios (2023) Corollary 4.1 (`CommonTopRanking`)**:
If all agents agree on the identical ordinal ranking of a common set of at least `k * n` top goods
(`k ≥ 1`), then a complete `(k / (k + 1))`-`EFX0` and `EF1` allocation always exists. -/
theorem exists_complete_commonTopRanking_EFX0
    [Fintype ι] [Nonempty ι] [DecidableEq ι]
    [Fintype γ] [DecidableEq γ]
    [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    {v : ι → γ → R} (hv : NonnegVal v) {k : ℕ} (hk : 1 ≤ k)
    (htop : HasCommonTopRanking (k * Fintype.card ι) v) :
    ∃ A : PartialAlloc ι γ,
      A.IsComplete ∧
      IsAlphaEFX0 (bundleVal v) ((k : R) / ((k : R) + 1)) A ∧
      IsEF1 (bundleVal v) A := by
  obtain ⟨S, hScard, hSido, hSdom⟩ := htop
  let vS : ι → {x // x ∈ S} → R := fun i g => v i g.1
  have hvS : NonnegVal vS := fun i g => hv i g.1
  obtain ⟨AS, hAS_comp, hAS_efx, _⟩ := exists_complete_isEFX0_IDO hvS hSido
  -- Lift `AS` to a partial allocation on `γ` whose allocated set is `S`
  let lift : ι → Finset γ := fun i => (AS.bundle i).map ⟨Subtype.val, Subtype.val_injective⟩
  have hlift_disj : Pairwise (fun i j => Disjoint (lift i) (lift j)) := by
    intro i j hij
    rw [Finset.disjoint_left]
    intro x hxi hxj
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hxi
    obtain ⟨b, hb, hba⟩ := Finset.mem_map.mp hxj
    have hab : a = b := Subtype.ext hba.symm
    exact Finset.disjoint_left.mp (AS.pairwise_disjoint hij) ha (hab ▸ hb)
  let A : PartialAlloc ι γ := ⟨lift, hlift_disj⟩
  have hlift_val : ∀ i (B : Finset {x // x ∈ S}),
      bundleVal v i (B.map ⟨Subtype.val, Subtype.val_injective⟩) = bundleVal vS i B := by
    intro i B
    simp [bundleVal, vS, Finset.sum_map]
  have hA_sub_S : ∀ i, A.bundle i ⊆ S := by
    intro i x hx
    obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp hx
    exact a.2
  have hA_alloc : A.allocated = S := by
    ext x
    simp only [PartialAlloc.allocated, Finset.mem_biUnion, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, hx⟩
      exact hA_sub_S i hx
    · intro hxS
      have hmem : (⟨x, hxS⟩ : {y // y ∈ S}) ∈ AS.allocated := by
        have hcomp : AS.allocated = Finset.univ := by
          ext y
          simp only [Finset.mem_univ, iff_true]
          by_contra hnot
          have hpool : y ∈ AS.pool := Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, hnot⟩
          rw [hAS_comp] at hpool
          simp at hpool
        rw [hcomp]
        exact Finset.mem_univ _
      obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hmem
      exact ⟨i, Finset.mem_map.mpr ⟨⟨x, hxS⟩, hi, rfl⟩⟩
  have hA_efx : IsEFX0 (bundleVal v) A := by
    intro i j g hg
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hg
    have hsdiff : A.bundle j \ {a.1} = (AS.bundle j \ {a}).map ⟨Subtype.val, Subtype.val_injective⟩ := by
      ext x
      simp only [A, lift, Finset.mem_sdiff, Finset.mem_map, Function.Embedding.coeFn_mk,
        Finset.mem_singleton]
      constructor
      · rintro ⟨⟨b, hb, rfl⟩, hne⟩
        exact ⟨b, ⟨hb, fun hba => hne (congrArg Subtype.val hba)⟩, rfl⟩
      · rintro ⟨b, ⟨hb, hne⟩, rfl⟩
        exact ⟨⟨b, hb, rfl⟩, fun hval => hne (Subtype.ext hval)⟩
    change bundleVal v i (A.bundle j \ {a.1}) ≤ bundleVal v i (A.bundle i)
    rw [hsdiff, hlift_val i (AS.bundle j \ {a})]
    change bundleVal vS i (AS.bundle j \ {a}) ≤ bundleVal v i ((AS.bundle i).map ⟨Subtype.val, Subtype.val_injective⟩)
    rw [hlift_val i (AS.bundle i)]
    exact hAS_efx i j a ha
  have hA_ef1 : IsEF1 (bundleVal v) A := by
    intro i j hne
    obtain ⟨g, hg⟩ := hne
    exact ⟨g, hg, hA_efx i j g hg⟩
  have hk_pos : (0 : R) < (k : R) := by exact_mod_cast (by omega : 0 < k)
  have hk1_pos : (0 : R) < (k : R) + 1 := by linarith
  let α : R := (k : R) / ((k : R) + 1)
  let β : R := 1 / (k : R)
  have hα0 : 0 ≤ α := div_nonneg (le_of_lt hk_pos) (le_of_lt hk1_pos)
  have hα1 : α ≤ 1 := by rw [div_le_one hk1_pos]; linarith
  have hβ0 : 0 ≤ β := div_nonneg zero_le_one (le_of_lt hk_pos)
  have hαβ : α * (1 + β) ≤ 1 := by
    have h1 : 1 + β = ((k : R) + 1) / (k : R) := by
      change 1 + 1 / (k : R) = ((k : R) + 1) / (k : R)
      field_simp [ne_of_gt hk_pos]
    rw [h1]
    change ((k : R) / ((k : R) + 1)) * (((k : R) + 1) / (k : R)) ≤ 1
    rw [div_mul_div_cancel₀ (ne_of_gt hk1_pos), div_self (ne_of_gt hk_pos)]
  have hA_alpha : IsAlphaEFX0 (bundleVal v) α A := by
    intro i j g hg
    calc
      α * bundleVal v i (A.bundle j \ {g})
          ≤ 1 * bundleVal v i (A.bundle j \ {g}) :=
            mul_le_mul_of_nonneg_right hα1 (bundleVal_nonneg hv i _)
      _ = bundleVal v i (A.bundle j \ {g}) := one_mul _
      _ ≤ bundleVal v i (A.bundle i) := hA_efx i j g hg
  -- No critical goods for `β = 1 / k` via pigeonhole + `hA_efx`
  have hno_crit : ∀ i, ∀ h ∈ A.pool, v i h ≤ β * bundleVal v i (A.bundle i) := by
    intro i h hh
    have hh_notS : h ∉ S := by
      have hnot_alloc : h ∉ A.allocated := (Finset.mem_sdiff.mp hh).2
      rwa [hA_alloc] at hnot_alloc
    have hkv_le : (k : R) * v i h ≤ bundleVal v i (A.bundle i) := by
      by_cases hcard_i : k ≤ (A.bundle i).card
      · calc
          (k : R) * v i h
              ≤ ((A.bundle i).card : R) * v i h :=
                mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_i) (hv i h)
          _ = ∑ _g ∈ A.bundle i, v i h := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ∑ g ∈ A.bundle i, v i g := by
                refine Finset.sum_le_sum ?_
                intro g hg
                exact hSdom i g (hA_sub_S i hg) h hh_notS
      · -- By pigeonhole, some agent `j` has `(A.bundle j).card ≥ k + 1`
        have hex_j : ∃ j : ι, k + 1 ≤ (A.bundle j).card := by
          by_contra hall
          push Not at hall
          have hsum_card : ∑ j : ι, (A.bundle j).card = S.card := by
            rw [← hA_alloc, PartialAlloc.allocated, Finset.card_biUnion]
            intro x _ y _ hxy
            exact A.pairwise_disjoint hxy
          have hsum_lt : ∑ j : ι, (A.bundle j).card < ∑ _j : ι, k := by
            refine Finset.sum_lt_sum (fun j _ => by have := hall j; omega) ?_
            exact ⟨i, Finset.mem_univ i, by omega⟩
          rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm, hsum_card] at hsum_lt
          omega
        obtain ⟨j, hj_card⟩ := hex_j
        have hj_ne : (A.bundle j).Nonempty := Finset.card_pos.mp (by omega)
        obtain ⟨g, hg⟩ := hj_ne
        have hrem_card : k ≤ (A.bundle j \ {g}).card := by
          rw [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr hg), Finset.card_singleton]
          omega
        calc
          (k : R) * v i h
              ≤ ((A.bundle j \ {g}).card : R) * v i h :=
                mul_le_mul_of_nonneg_right (by exact_mod_cast hrem_card) (hv i h)
          _ = ∑ _x ∈ A.bundle j \ {g}, v i h := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ∑ x ∈ A.bundle j \ {g}, v i x := by
                refine Finset.sum_le_sum ?_
                intro x hx
                exact hSdom i x (hA_sub_S j (Finset.sdiff_subset hx)) h hh_notS
          _ ≤ bundleVal v i (A.bundle i) := hA_efx i j g hg
    have hmul : (k : R) * v i h ≤ (k : R) * (β * bundleVal v i (A.bundle i)) := by
      change (k : R) * v i h ≤ (k : R) * ((1 / (k : R)) * bundleVal v i (A.bundle i))
      rw [← mul_assoc, mul_one_div_cancel (ne_of_gt hk_pos), one_mul]
      exact hkv_le
    exact le_of_mul_le_mul_left hmul hk_pos
  obtain ⟨B, hB_comp, _, hB_alpha, hB_ef1, _⟩ :=
    p2fa_isAlphaEFX0_of_no_critical hv hα0 hβ0 hαβ hA_alpha hA_ef1 hno_crit
  exact ⟨B, hB_comp, hB_alpha, hB_ef1⟩

/-- **Markakis–Santorinaios (2023) (`k = 2`)**: Identical ranking on the top `2n` goods yields
a complete `2/3`-`EFX0` and `EF1` allocation. -/
theorem exists_complete_two_thirds_EFX0_commonTopTwoN
    [Fintype ι] [Nonempty ι] [DecidableEq ι]
    [Fintype γ] [DecidableEq γ]
    [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    {v : ι → γ → R} (hv : NonnegVal v)
    (htop : HasCommonTopRanking (2 * Fintype.card ι) v) :
    ∃ A : PartialAlloc ι γ,
      A.IsComplete ∧ IsAlphaEFX0 (bundleVal v) ((2 : R) / 3) A ∧ IsEF1 (bundleVal v) A := by
  have h := exists_complete_commonTopRanking_EFX0 hv (by omega : 1 ≤ 2) htop
  have hα : ((2 : ℕ) : R) / (((2 : ℕ) : R) + 1) = (2 : R) / 3 := by norm_num
  rwa [hα] at h

/-- **Markakis–Santorinaios (2023) (`k = 3`)**: Identical ranking on the top `3n` goods yields
a complete `3/4`-`EFX0` and `EF1` allocation. -/
theorem exists_complete_three_fourths_EFX0_commonTopThreeN
    [Fintype ι] [Nonempty ι] [DecidableEq ι]
    [Fintype γ] [DecidableEq γ]
    [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    {v : ι → γ → R} (hv : NonnegVal v)
    (htop : HasCommonTopRanking (3 * Fintype.card ι) v) :
    ∃ A : PartialAlloc ι γ,
      A.IsComplete ∧ IsAlphaEFX0 (bundleVal v) ((3 : R) / 4) A ∧ IsEF1 (bundleVal v) A := by
  have h := exists_complete_commonTopRanking_EFX0 hv (by omega : 1 ≤ 3) htop
  have hα : ((3 : ℕ) : R) / (((3 : ℕ) : R) + 1) = (3 : R) / 4 := by norm_num
  rwa [hα] at h

end OrdinalTopK

/-! ## Section 4: Generalized `G3PA+` (`k ≥ 1`) Engine, `AEC` (`k ≥ 2`), Multigraphs & `2/3`-EFX0 Frontier

This section builds the unified potential-maximizing `G3PA+` engine for arbitrary `k ≥ 1` using
the Filos-Ratsikas–Kalantzis–Wang (2026) proxy valuation `proxyVal v k` (making the modified envy
graph `G_r` literally `Envies (proxyVal v k)`), and derives:
1. **Filos-Ratsikas–Kalantzis–Wang (2026) `AEC` Theorem (`k ≥ 2`)**: Complete
   `((k + 1) / (k + 2))`-`EFkX0` for ALL `n ≥ 1, m ≥ 0` (`exists_complete_efkx_approx`), and
   complete `3/4`-`EF2X0` for ALL `n ≥ 1, m ≥ 0` (`exists_complete_three_fourths_EF2X0`).
2. **Amanatidis–Filos-Ratsikas–Sgouritsa (2024/2026) Multigraph Theorem**: Complete `2/3`-`EFX0`
   for ALL multigraph additive instances (`exists_complete_two_thirds_EFX0_multigraph`).
3. **Original General-`n` `G3PA+` (`k = 1`) `2/3`-`EFX0` Extensions `(3a)`, `(3b)`, `(3c)`** and
   as immediate corollaries: **AFS24 `n ≤ 7`** and **FKW26 `n ≤ 8`** complete `2/3`-`EFX0`.
-/

section G3PAEngine

variable {ι γ R : Type*}

/-- **`P2FA` Completion Lemma for `α-EFkX0` (without requiring `IsEF1`)**:
Used after `G3PA+` + `AEC` / `ACC` + `UCG`, where the input partial allocation satisfies
`α-EFkX0` and has no `β`-critical goods remaining in the pool. -/
theorem p2fa_isAlphaEFkX0_complete [Fintype ι] [Nonempty ι] [DecidableEq ι]
    [Fintype γ] [DecidableEq γ]
    [CommSemiring R] [LinearOrder R] [IsStrictOrderedRing R]
    {v : ι → γ → R} (hv : NonnegVal v) {α β : R} {k : ℕ}
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hαβ : α * (1 + β) ≤ 1)
    {A : PartialAlloc ι γ}
    (hEFkX : IsAlphaEFkX0 (bundleVal v) α k A)
    (hcrit : ∀ i, ∀ g ∈ A.pool, v i g ≤ β * bundleVal v i (A.bundle i)) :
    ∃ B : PartialAlloc ι γ,
      B.IsComplete ∧
      (∀ i, bundleVal v i (A.bundle i) ≤ bundleVal v i (B.bundle i)) ∧
      IsAlphaEFkX0 (bundleVal v) α k B ∧
      EnvyAcyclic (bundleVal v) B := by
  have hstep : ∀ n : ℕ, ∀ C : PartialAlloc ι γ, C.pool.card = n →
      IsAlphaEFkX0 (bundleVal v) α k C →
      (∀ i, ∀ g ∈ C.pool, v i g ≤ β * bundleVal v i (C.bundle i)) →
      ∃ B : PartialAlloc ι γ,
        B.IsComplete ∧
        (∀ i, bundleVal v i (C.bundle i) ≤ bundleVal v i (B.bundle i)) ∧
        IsAlphaEFkX0 (bundleVal v) α k B ∧
        EnvyAcyclic (bundleVal v) B := by
    intro n
    induction n with
    | zero =>
      intro C hcard hC_efkx _
      obtain ⟨σ, himp, hacyc⟩ := envyCycleElimination (bundleVal v) C
      refine ⟨C.permute σ, ?_, himp, hC_efkx.permute himp, hacyc⟩
      unfold PartialAlloc.IsComplete
      rw [PartialAlloc.pool_permute]
      exact Finset.card_eq_zero.mp hcard
    | succ n ih =>
      intro C hcard hC_efkx hC_crit
      obtain ⟨σ, himp, hacyc⟩ := envyCycleElimination (bundleVal v) C
      let D := C.permute σ
      have hD_efkx : IsAlphaEFkX0 (bundleVal v) α k D := hC_efkx.permute himp
      have hD_pool : D.pool.card = n + 1 := by simpa [D] using hcard
      have hD_crit : ∀ i, ∀ g ∈ D.pool, v i g ≤ β * bundleVal v i (D.bundle i) := by
        intro i g hg
        have hgC : g ∈ C.pool := by simpa [D] using hg
        exact le_trans (hC_crit i g hgC) (mul_le_mul_of_nonneg_left (himp i) hβ)
      obtain ⟨s, hs⟩ := exists_unenvied_of_envyAcyclic hacyc
      have hne_pool : D.pool.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨g, hg⟩ := hne_pool
      let E := D.give s g hg
      have hE_card : E.pool.card = n := by
        have h := D.card_pool_give s g hg
        change E.pool.card + 1 = D.pool.card at h
        omega
      have hE_ge : ∀ i, bundleVal v i (D.bundle i) ≤ bundleVal v i (E.bundle i) := by
        intro i
        by_cases his : i = s
        · subst his; exact bundleVal_mono hv i (by simp [E])
        · simp [E, his]
      have hE_efkx : IsAlphaEFkX0 (bundleVal v) α k E := by
        intro i j S hS hScard
        by_cases hjs : j = s
        · subst hjs
          have hg_not : g ∉ D.bundle j := D.not_mem_bundle_of_mem_pool hg j
          have hunenv : bundleVal v i (D.bundle j) ≤ bundleVal v i (D.bundle i) :=
            (isUnenvied_iff (bundleVal v) D j).mp hs i
          have hsub : bundleVal v i (E.bundle j \ S) ≤ bundleVal v i (E.bundle j) :=
            bundleVal_mono hv i Finset.sdiff_subset
          have hins : bundleVal v i (E.bundle j) = v i g + bundleVal v i (D.bundle j) := by
            simp [E, bundleVal_insert v i hg_not]
          have hsum : bundleVal v i (E.bundle j) ≤ (1 + β) * bundleVal v i (D.bundle i) := by
            rw [hins, add_mul, one_mul, add_comm]
            exact add_le_add hunenv (hD_crit i g hg)
          calc
            α * bundleVal v i (E.bundle j \ S)
                ≤ α * bundleVal v i (E.bundle j) := mul_le_mul_of_nonneg_left hsub hα
            _ ≤ α * ((1 + β) * bundleVal v i (D.bundle i)) := mul_le_mul_of_nonneg_left hsum hα
            _ = (α * (1 + β)) * bundleVal v i (D.bundle i) := (mul_assoc _ _ _).symm
            _ ≤ 1 * bundleVal v i (D.bundle i) :=
                mul_le_mul_of_nonneg_right hαβ (bundleVal_nonneg hv i _)
            _ = bundleVal v i (D.bundle i) := one_mul _
            _ ≤ bundleVal v i (E.bundle i) := hE_ge i
        · have hS' : S ⊆ D.bundle j := by simpa [E, hjs] using hS
          rw [PartialAlloc.bundle_give_ne D s g hg hjs]
          exact le_trans (hD_efkx i j S hS' hScard) (hE_ge i)
      have hE_crit : ∀ i, ∀ x ∈ E.pool, v i x ≤ β * bundleVal v i (E.bundle i) := by
        intro i x hx
        have hxD : x ∈ D.pool := Finset.mem_of_mem_erase (by simpa [E] using hx)
        exact le_trans (hD_crit i x hxD) (mul_le_mul_of_nonneg_left (hE_ge i) hβ)
      obtain ⟨B, hB_comp, hB_ge, hB_efkx, hB_acyc⟩ := ih E hE_card hE_efkx hE_crit
      exact ⟨B, hB_comp, fun i => le_trans (himp i) (le_trans (hE_ge i) (hB_ge i)),
        hB_efkx, hB_acyc⟩
  exact hstep A.pool.card A rfl hEFkX hcrit

/-- **`P2FA` Completion Lemma for `α-EFX0` (without requiring `IsEF1`)**. -/
theorem p2fa_isAlphaEFX0_complete [Fintype ι] [Nonempty ι] [DecidableEq ι]
    [Fintype γ] [DecidableEq γ]
    [CommSemiring R] [LinearOrder R] [IsStrictOrderedRing R]
    {v : ι → γ → R} (hv : NonnegVal v) {α β : R}
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hαβ : α * (1 + β) ≤ 1)
    {A : PartialAlloc ι γ}
    (hEFX : IsAlphaEFX0 (bundleVal v) α A)
    (hcrit : ∀ i, ∀ g ∈ A.pool, v i g ≤ β * bundleVal v i (A.bundle i)) :
    ∃ B : PartialAlloc ι γ,
      B.IsComplete ∧
      (∀ i, bundleVal v i (A.bundle i) ≤ bundleVal v i (B.bundle i)) ∧
      IsAlphaEFX0 (bundleVal v) α B ∧
      EnvyAcyclic (bundleVal v) B := by
  obtain ⟨B, h1, h2, h3, h4⟩ :=
    p2fa_isAlphaEFkX0_complete hv hα hβ hαβ
      ((isAlphaEFkX0_one_iff (bundleVal v) α A).mpr hEFX) hcrit
  exact ⟨B, h1, h2, (isAlphaEFkX0_one_iff (bundleVal v) α B).mp h3, h4⟩

/-- Proxy valuation function of Filos-Ratsikas–Kalantzis–Wang (2026) for parameter `k ≥ 1`:
scales multi-item bundles (`|B| ≠ 1`) by `(k + 2) / (k + 1) = 1 / α` while keeping singletons at
exact valuation `v_i(B)`. The modified envy graph `G_r(A)` is identically `Envies (proxyVal v k) A`. -/
def proxyVal [Field R] (v : ι → γ → R) (k : ℕ) (i : ι) (B : Finset γ) : R :=
  if B.card = 1 then bundleVal v i B
  else (((k : R) + 2) / ((k : R) + 1)) * bundleVal v i B

lemma proxyVal_card_one [Field R] (v : ι → γ → R) (k : ℕ) (i : ι) {B : Finset γ}
    (hB : B.card = 1) : proxyVal v k i B = bundleVal v i B := by
  simp [proxyVal, hB]

lemma proxyVal_card_ne_one [Field R] (v : ι → γ → R) (k : ℕ) (i : ι) {B : Finset γ}
    (hB : B.card ≠ 1) :
    proxyVal v k i B = (((k : R) + 2) / ((k : R) + 1)) * bundleVal v i B := by
  simp [proxyVal, hB]

lemma proxyVal_nonneg [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    {v : ι → γ → R} (hv : NonnegVal v) (k : ℕ) (i : ι) (B : Finset γ) :
    0 ≤ proxyVal v k i B := by
  unfold proxyVal
  split_ifs
  · exact bundleVal_nonneg hv i B
  · exact mul_nonneg (div_nonneg (by positivity) (by positivity)) (bundleVal_nonneg hv i B)

lemma bundleVal_le_proxyVal [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    {v : ι → γ → R} (hv : NonnegVal v) (k : ℕ) (i : ι) (B : Finset γ) :
    bundleVal v i B ≤ proxyVal v k i B := by
  unfold proxyVal
  split_ifs
  · exact le_rfl
  · have hge1 : (1 : R) ≤ ((k : R) + 2) / ((k : R) + 1) := by
      rw [one_le_div (by positivity : (0 : R) < (k : R) + 1)]
      linarith
    simpa [one_mul] using mul_le_mul_of_nonneg_right hge1 (bundleVal_nonneg hv i B)

lemma proxyVal_le_scale_bundleVal [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    {v : ι → γ → R} (hv : NonnegVal v) (k : ℕ) (i : ι) (B : Finset γ) :
    proxyVal v k i B ≤ (((k : R) + 2) / ((k : R) + 1)) * bundleVal v i B := by
  unfold proxyVal
  split_ifs
  · have hge1 : (1 : R) ≤ ((k : R) + 2) / ((k : R) + 1) := by
      rw [one_le_div (by positivity : (0 : R) < (k : R) + 1)]
      linarith
    simpa [one_mul] using mul_le_mul_of_nonneg_right hge1 (bundleVal_nonneg hv i B)
  · exact le_rfl

/-- Feasibility predicate for the `G3PA+` (`k ≥ 1`) potential-maximizer: every bundle has size `1`
or `k + 1`, and every good in any `(k + 1)`-bundle is bounded by each agent's proxy value (which
simultaneously encodes exact `EFkX0` for singleton agents and `((k+1)/(k+2))`-`EFkX0` for all). -/
def G3PAFeasible [Field R] [LE R] (v : ι → γ → R) (k : ℕ) (A : PartialAlloc ι γ) : Prop :=
  (∀ i, (A.bundle i).card = 1 ∨ (A.bundle i).card = k + 1) ∧
  (∀ i j, ∀ g ∈ A.bundle j, (A.bundle j).card = k + 1 → v i g ≤ proxyVal v k i (A.bundle i))

/-- Bundled postconditions of the `G3PA+(k)` potential-maximizing partial allocation `D`
(capturing Properties (a)–(f) and exhaustion of Steps 1–8* of Filos-Ratsikas–Kalantzis–Wang 2026). -/
structure G3PAPlusState [Fintype ι] [DecidableEq ι] [Fintype γ] [DecidableEq γ]
    [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    (v : ι → γ → R) (k : ℕ) (D : PartialAlloc ι γ) : Prop where
  hk : 1 ≤ k
  pool_ne : D.pool.Nonempty
  size : ∀ i, (D.bundle i).card = 1 ∨ (D.bundle i).card = k + 1
  proxy_bound : ∀ i j, ∀ g ∈ D.bundle j, (D.bundle j).card = k + 1 →
    v i g ≤ proxyVal v k i (D.bundle i)
  pool_bound : ∀ i, ∀ g ∈ D.pool, v i g ≤ proxyVal v k i (D.bundle i)
  step4 : ∀ i, (D.bundle i).card = k + 1 → ∀ g ∈ D.pool, ∀ g' ∈ D.bundle i, v i g ≤ v i g'
  step3 : ∀ i, (D.bundle i).card = 1 → ∀ Y ⊆ D.pool, Y.card = k + 1 →
    proxyVal v k i Y ≤ proxyVal v k i (D.bundle i)
  acyc : EnvyAcyclic (proxyVal v k) D
  source_size : ∀ s, IsUnenvied (proxyVal v k) D s → (D.bundle s).card = k + 1
  prpa : ∀ s, IsUnenvied (proxyVal v k) D s →
    ∀ i, Relation.ReflTransGen (Envies (proxyVal v k) D) s i →
    ∀ Y ⊆ D.bundle s ∪ D.pool, Y.card = k + 1 →
    proxyVal v k i Y ≤ proxyVal v k i (D.bundle i)

lemma G3PAFeasible.isAlphaEFkX0 [DecidableEq γ] [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    {v : ι → γ → R} (hv : NonnegVal v) {k : ℕ} (hk : 1 ≤ k) {A : PartialAlloc ι γ}
    (hF : G3PAFeasible v k A) :
    IsAlphaEFkX0 (bundleVal v) (((k : R) + 1) / ((k : R) + 2)) k A := by
  intro i j S hS hScard
  have hk1_pos : (0 : R) < (k : R) + 1 := by positivity
  have hk2_pos : (0 : R) < (k : R) + 2 := by positivity
  have hα_nonneg : (0 : R) ≤ ((k : R) + 1) / ((k : R) + 2) :=
    div_nonneg (le_of_lt hk1_pos) (le_of_lt hk2_pos)
  rcases hF.1 j with hj1 | hjk
  · have hrem_card : (A.bundle j \ S).card = 0 := by
      rw [Finset.card_sdiff_of_subset hS]; omega
    have hrem_emp : A.bundle j \ S = ∅ := Finset.card_eq_zero.mp hrem_card
    rw [hrem_emp, bundleVal_empty, mul_zero]
    exact bundleVal_nonneg hv i _
  · have hrem_card : (A.bundle j \ S).card = 1 := by
      rw [Finset.card_sdiff_of_subset hS]; omega
    obtain ⟨g, hg_eq⟩ := Finset.card_eq_one.mp hrem_card
    have hg_mem : g ∈ A.bundle j := Finset.sdiff_subset (hg_eq ▸ Finset.mem_singleton_self g)
    rw [hg_eq, bundleVal_singleton]
    have hvg : v i g ≤ proxyVal v k i (A.bundle i) := hF.2 i j g hg_mem hjk
    have hpx : proxyVal v k i (A.bundle i) ≤ (((k : R) + 2) / ((k : R) + 1)) * bundleVal v i (A.bundle i) :=
      proxyVal_le_scale_bundleVal hv k i (A.bundle i)
    calc
      (((k : R) + 1) / ((k : R) + 2)) * v i g
          ≤ (((k : R) + 1) / ((k : R) + 2)) * ((((k : R) + 2) / ((k : R) + 1)) * bundleVal v i (A.bundle i)) :=
            mul_le_mul_of_nonneg_left (le_trans hvg hpx) hα_nonneg
      _ = ((((k : R) + 1) / ((k : R) + 2)) * (((k : R) + 2) / ((k : R) + 1))) * bundleVal v i (A.bundle i) :=
            (mul_assoc _ _ _).symm
      _ = 1 * bundleVal v i (A.bundle i) := by
            rw [div_mul_div_cancel₀ (ne_of_gt hk2_pos), div_self (ne_of_gt hk1_pos)]
      _ = bundleVal v i (A.bundle i) := one_mul _

lemma G3PAPlusState.toFeasible [Fintype ι] [DecidableEq ι] [Fintype γ] [DecidableEq γ]
    [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    {v : ι → γ → R} {k : ℕ} {D : PartialAlloc ι γ}
    (hD : G3PAPlusState v k D) : G3PAFeasible v k D :=
  ⟨hD.size, hD.proxy_bound⟩

lemma G3PAPlusState.isAlphaEFkX0 [Fintype ι] [DecidableEq ι] [Fintype γ] [DecidableEq γ]
    [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    {v : ι → γ → R} (hv : NonnegVal v) {k : ℕ} {D : PartialAlloc ι γ}
    (hD : G3PAPlusState v k D) :
    IsAlphaEFkX0 (bundleVal v) (((k : R) + 1) / ((k : R) + 2)) k D :=
  hD.toFeasible.isAlphaEFkX0 hv hD.hk

lemma G3PAPlusState.size_succ_no_crit [Fintype ι] [DecidableEq ι] [Fintype γ] [DecidableEq γ]
    [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    {v : ι → γ → R} {k : ℕ} {D : PartialAlloc ι γ}
    (hD : G3PAPlusState v k D) {i : ι} (hi : (D.bundle i).card = k + 1)
    {g : γ} (hg : g ∈ D.pool) :
    v i g ≤ (1 / ((k : R) + 1)) * bundleVal v i (D.bundle i) := by
  have hk1_pos : (0 : R) < (k : R) + 1 := by positivity
  have hsum : ((k : R) + 1) * v i g ≤ bundleVal v i (D.bundle i) := by
    have hcast : ((k : R) + 1) = ((D.bundle i).card : R) := by rw [hi]; push_cast; ring
    rw [hcast]
    calc
      ((D.bundle i).card : R) * v i g = ∑ _x ∈ D.bundle i, v i g := by
        rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ x ∈ D.bundle i, v i x := Finset.sum_le_sum (fun x hx => hD.step4 i hi g hg x hx)
  have hmul : ((k : R) + 1) * v i g ≤ ((k : R) + 1) * ((1 / ((k : R) + 1)) * bundleVal v i (D.bundle i)) := by
    rw [← mul_assoc, mul_one_div_cancel (ne_of_gt hk1_pos), one_mul]
    exact hsum
  exact le_of_mul_le_mul_left hmul hk1_pos

lemma G3PAPlusState.crit_card_le [Fintype ι] [DecidableEq ι] [Fintype γ] [DecidableEq γ]
    [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    {v : ι → γ → R} (hv : NonnegVal v) {k : ℕ} {D : PartialAlloc ι γ}
    (hD : G3PAPlusState v k D) {i : ι} (hi : (D.bundle i).card = 1) :
    (D.pool.filter (fun g => (1 / ((k : R) + 1)) * bundleVal v i (D.bundle i) < v i g)).card ≤ k := by
  let Yc := D.pool.filter (fun g => (1 / ((k : R) + 1)) * bundleVal v i (D.bundle i) < v i g)
  by_contra hgt
  push Not at hgt
  change k < Yc.card at hgt
  obtain ⟨Y, hY_sub, hY_card⟩ := Finset.exists_subset_card_eq (show k + 1 ≤ Yc.card by omega)
  have hY_pool : Y ⊆ D.pool := hY_sub.trans (Finset.filter_subset _ _)
  have hk1_pos : (0 : R) < (k : R) + 1 := by positivity
  have hk2_pos : (0 : R) < (k : R) + 2 := by positivity
  have hY_ne : Y.Nonempty := Finset.card_pos.mp (by omega)
  have hsum_gt : bundleVal v i (D.bundle i) < bundleVal v i Y := by
    have hstrict : ∑ _g ∈ Y, (1 / ((k : R) + 1)) * bundleVal v i (D.bundle i) < ∑ g ∈ Y, v i g :=
      Finset.sum_lt_sum_of_nonempty hY_ne (fun g hg => (Finset.mem_filter.mp (hY_sub hg)).2)
    rw [Finset.sum_const, hY_card, nsmul_eq_mul] at hstrict
    have hcast : ((k + 1 : ℕ) : R) = (k : R) + 1 := by push_cast; ring
    rw [hcast, ← mul_assoc, mul_one_div_cancel (ne_of_gt hk1_pos), one_mul] at hstrict
    exact hstrict
  have hpx_Y : proxyVal v k i Y = (((k : R) + 2) / ((k : R) + 1)) * bundleVal v i Y :=
    proxyVal_card_ne_one v k i (by have := hD.hk; omega)
  have hpx_i : proxyVal v k i (D.bundle i) = bundleVal v i (D.bundle i) :=
    proxyVal_card_one v k i hi
  have hle := hD.step3 i hi Y hY_pool hY_card
  rw [hpx_Y, hpx_i] at hle
  have hge1 : (1 : R) ≤ ((k : R) + 2) / ((k : R) + 1) := by
    rw [one_le_div hk1_pos]; linarith
  have hbd_le : bundleVal v i Y ≤ (((k : R) + 2) / ((k : R) + 1)) * bundleVal v i Y := by
    simpa [one_mul] using mul_le_mul_of_nonneg_right hge1 (bundleVal_nonneg hv i Y)
  linarith

lemma G3PAPlusState.crit_sum_le [Fintype ι] [DecidableEq ι] [Fintype γ] [DecidableEq γ]
    [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    {v : ι → γ → R} (hv : NonnegVal v) {k : ℕ} {D : PartialAlloc ι γ}
    (hD : G3PAPlusState v k D) {i : ι} (hi : (D.bundle i).card = 1) :
    bundleVal v i (D.pool.filter (fun g => (1 / ((k : R) + 1)) * bundleVal v i (D.bundle i) < v i g)) ≤
      (((k : R) + 1) / ((k : R) + 2)) * bundleVal v i (D.bundle i) := by
  let Yc := D.pool.filter (fun g => (1 / ((k : R) + 1)) * bundleVal v i (D.bundle i) < v i g)
  have hYc_card : Yc.card ≤ k := hD.crit_card_le hv hi
  obtain ⟨s, hs_unenv, hreach⟩ := exists_unenvied_reaching_of_envyAcyclic hD.acyc i
  have hs_card : (D.bundle s).card = k + 1 := hD.source_size s hs_unenv
  obtain ⟨Z, hZ_sub, hZ_card⟩ :=
    Finset.exists_subset_card_eq (show k + 1 - Yc.card ≤ (D.bundle s).card by omega)
  have hdisj_YZ : Disjoint Yc Z := by
    rw [Finset.disjoint_left]
    intro g hgYc hgZ
    exact D.not_mem_bundle_of_mem_pool ((Finset.mem_filter.mp hgYc).1) s (hZ_sub hgZ)
  let Y := Yc ∪ Z
  have hY_sub : Y ⊆ D.bundle s ∪ D.pool := by
    intro g hg
    rcases Finset.mem_union.mp hg with hgYc | hgZ
    · exact Finset.mem_union_right _ ((Finset.mem_filter.mp hgYc).1)
    · exact Finset.mem_union_left _ (hZ_sub hgZ)
  have hY_card : Y.card = k + 1 := by
    rw [Finset.card_union_of_disjoint hdisj_YZ, hZ_card]; omega
  have hprpa := hD.prpa s hs_unenv i hreach Y hY_sub hY_card
  rw [proxyVal_card_ne_one v k i (by have := hD.hk; omega), proxyVal_card_one v k i hi] at hprpa
  have hk1_pos : (0 : R) < (k : R) + 1 := by positivity
  have hk2_pos : (0 : R) < (k : R) + 2 := by positivity
  have hYc_le_Y : bundleVal v i Yc ≤ bundleVal v i Y := bundleVal_mono hv i Finset.subset_union_left
  calc
    bundleVal v i Yc
        = 1 * bundleVal v i Yc := (one_mul _).symm
    _ = ((((k : R) + 1) / ((k : R) + 2)) * (((k : R) + 2) / ((k : R) + 1))) * bundleVal v i Yc := by
          rw [div_mul_div_cancel₀ (ne_of_gt hk2_pos), div_self (ne_of_gt hk1_pos)]
    _ = (((k : R) + 1) / ((k : R) + 2)) * ((((k : R) + 2) / ((k : R) + 1)) * bundleVal v i Yc) :=
          mul_assoc _ _ _
    _ ≤ (((k : R) + 1) / ((k : R) + 2)) * ((((k : R) + 2) / ((k : R) + 1)) * bundleVal v i Y) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hYc_le_Y (div_nonneg (le_of_lt hk2_pos) (le_of_lt hk1_pos)))
            (div_nonneg (le_of_lt hk1_pos) (le_of_lt hk2_pos))
    _ ≤ (((k : R) + 1) / ((k : R) + 2)) * bundleVal v i (D.bundle i) :=
          mul_le_mul_of_nonneg_left hprpa (div_nonneg (le_of_lt hk1_pos) (le_of_lt hk2_pos))

/-- **Generalized `G3PA+` Engine (`k ≥ 1`) via Potential Maximization**:
For every nonnegative additive instance and `k ≥ 1`, either a complete `((k+1)/(k+2))`-`EFkX0`
allocation already exists (covering `m < n`, empty pool, or Substep 6.2 `0 < |P| < k` with a
size-1 source), OR there exists a partial allocation `D` satisfying `G3PAPlusState v k D`
(Properties (a)–(f) and exhaustion of all Steps 1–8*). -/
theorem exists_g3pa_plus
    [Fintype ι] [Nonempty ι] [DecidableEq ι]
    [Fintype γ] [DecidableEq γ]
    [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    {v : ι → γ → R} (hv : NonnegVal v) {k : ℕ} (hk : 1 ≤ k) :
    (∃ B : PartialAlloc ι γ,
      B.IsComplete ∧ IsAlphaEFkX0 (bundleVal v) (((k : R) + 1) / ((k : R) + 2)) k B) ∨
    (∃ D : PartialAlloc ι γ, G3PAPlusState v k D) := by
  classical
  have hk1_pos : (0 : R) < (k : R) + 1 := by positivity
  have hk2_pos : (0 : R) < (k : R) + 2 := by positivity
  have hα_nonneg : (0 : R) ≤ ((k : R) + 1) / ((k : R) + 2) :=
    div_nonneg (le_of_lt hk1_pos) (le_of_lt hk2_pos)
  have hα_le1 : (((k : R) + 1) / ((k : R) + 2)) ≤ 1 := by
    rw [div_le_one hk2_pos]; linarith
  by_cases hcard : Fintype.card ι ≤ Fintype.card γ
  · -- Seed allocation exists (`|ι| ≤ |γ|`), so `Feasible(k)` is nonempty
    let feasSet : Finset (PartialAlloc ι γ) := Finset.univ.filter (G3PAFeasible v k)
    have hseed : ∃ A₀ : PartialAlloc ι γ, G3PAFeasible v k A₀ := by
      have hcard_le : Fintype.card ι ≤ Fintype.card γ := hcard
      let eι : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
      let eγ : Fin (Fintype.card γ) ≃ γ := (Fintype.equivFin γ).symm
      let f : ι → γ := fun i => eγ ⟨(eι i).1, lt_of_lt_of_le (eι i).2 hcard_le⟩
      have hf_inj : Function.Injective f := by
        intro a b hab
        have h1 := eγ.injective hab
        have h2 : (eι a).1 = (eι b).1 := by simpa using congrArg Fin.val h1
        exact eι.injective (Fin.ext h2)
      let A₀ : PartialAlloc ι γ :=
        { bundle := fun i => {f i}
          pairwise_disjoint := fun i j hij =>
            Finset.disjoint_singleton.mpr (fun heq => hij (hf_inj heq)) }
      refine ⟨A₀, fun i => Or.inl (Finset.card_singleton _), ?_⟩
      intro i j g _ hjk
      have h1 : (A₀.bundle j).card = 1 := Finset.card_singleton _
      omega
    obtain ⟨A₀, hA₀⟩ := hseed
    have hfeas_ne : feasSet.Nonempty := ⟨A₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hA₀⟩⟩
    let score : PartialAlloc ι γ → R ×ₗ ℕ :=
      fun A => toLex (∑ i : ι, proxyVal v k i (A.bundle i), A.allocated.card)
    obtain ⟨Amax, hAmax_mem, hAmax_max⟩ := feasSet.exists_max_image score hfeas_ne
    have hAmax_feas : G3PAFeasible v k Amax := (Finset.mem_filter.mp hAmax_mem).2
    -- Apply `envyCycleElimination` on `proxyVal v k` to get an acyclic global maximizer `D`!
    obtain ⟨σ, hσ_imp, hD_acyc⟩ := envyCycleElimination (proxyVal v k) Amax
    let D : PartialAlloc ι γ := Amax.permute σ
    have hD_feas : G3PAFeasible v k D := by
      constructor
      · intro i; exact hAmax_feas.1 (σ i)
      · intro i j g hg hjk
        exact le_trans (hAmax_feas.2 i (σ j) g hg hjk) (hσ_imp i)
    have hD_alloc_card : D.allocated.card = Amax.allocated.card := by
      have h1 : D.pool = Amax.pool := Amax.pool_permute σ
      have h2 : D.allocated = Amax.allocated := by
        ext x
        have hx1 : x ∈ D.allocated ↔ x ∉ D.pool := by simp [PartialAlloc.pool]
        have hx2 : x ∈ Amax.allocated ↔ x ∉ Amax.pool := by simp [PartialAlloc.pool]
        rw [hx1, hx2, h1]
      rw [h2]
    have hD_max : ∀ B : PartialAlloc ι γ, G3PAFeasible v k B → score B ≤ score D := by
      intro B hB
      have hB_le_Amax : score B ≤ score Amax :=
        hAmax_max B (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hB⟩)
      have hAmax_le_D : score Amax ≤ score D := by
        have hsum_le : ∑ i : ι, proxyVal v k i (Amax.bundle i) ≤
            ∑ i : ι, proxyVal v k i (D.bundle i) :=
          Finset.sum_le_sum (fun i _ => hσ_imp i)
        rcases eq_or_lt_of_le hsum_le with heq | hlt
        · exact le_of_eq (by
            show toLex (_, Amax.allocated.card) = toLex (_, D.allocated.card)
            rw [heq, hD_alloc_card])
        · exact le_of_lt (Prod.Lex.toLex_lt_toLex.mpr (Or.inl hlt))
      exact le_trans hB_le_Amax hAmax_le_D
    -- Helper: no feasible `B` can strictly beat `D` in `score`
    have hnot_gt : ∀ B : PartialAlloc ι γ, G3PAFeasible v k B → ¬(score D < score B) :=
      fun B hB hlt => not_lt_of_ge (hD_max B hB) hlt
    -- Check if `D.pool = ∅`: already complete!
    by_cases hpool : D.pool.Nonempty
    · -- Prove Steps 1 & 2 (`pool_bound`)
      have hpool_bound : ∀ i, ∀ g ∈ D.pool, v i g ≤ proxyVal v k i (D.bundle i) := by
        intro i g hg
        by_contra hlt
        push Not at hlt
        let bdl' : ι → Finset γ := Function.update D.bundle i {g}
        have hdisj' : Pairwise (fun a b => Disjoint (bdl' a) (bdl' b)) := by
          intro a b hab
          by_cases hai : a = i
          · subst hai
            have hbi : b ≠ a := hab.symm
            simp only [bdl', Function.update_self, Function.update_of_ne hbi, Finset.disjoint_singleton_left]
            exact D.not_mem_bundle_of_mem_pool hg b
          · by_cases hbi : b = i
            · subst hbi
              simp only [bdl', Function.update_self, Function.update_of_ne hai, Finset.disjoint_singleton_right]
              exact D.not_mem_bundle_of_mem_pool hg a
            · simp only [bdl', Function.update_of_ne hai, Function.update_of_ne hbi]
              exact D.pairwise_disjoint hab
        let B : PartialAlloc ι γ := ⟨bdl', hdisj'⟩
        have hpx_ge : ∀ a, proxyVal v k a (D.bundle a) ≤ proxyVal v k a (B.bundle a) := by
          intro a
          by_cases hai : a = i
          · subst hai
            have hBa : B.bundle a = {g} := by simp [B, bdl']
            rw [hBa, proxyVal_card_one v k a (Finset.card_singleton g), bundleVal_singleton]
            exact le_of_lt hlt
          · change proxyVal v k a (D.bundle a) ≤ proxyVal v k a (bdl' a)
            simp [bdl', hai]
        have hB_feas : G3PAFeasible v k B := by
          constructor
          · intro a
            by_cases hai : a = i
            · subst hai; left; simp [B, bdl']
            · simpa [B, bdl', hai] using hD_feas.1 a
          · intro a b x hx hbk
            by_cases hbi : b = i
            · subst hbi
              have h1 : (B.bundle b).card = 1 := by simp [B, bdl']
              omega
            · have hx' : x ∈ D.bundle b := by simpa [B, bdl', hbi] using hx
              have hbk' : (D.bundle b).card = k + 1 := by simpa [B, bdl', hbi] using hbk
              exact le_trans (hD_feas.2 a b x hx' hbk') (hpx_ge a)
        have hsum_lt : ∑ a : ι, proxyVal v k a (D.bundle a) <
            ∑ a : ι, proxyVal v k a (B.bundle a) := by
          refine Finset.sum_lt_sum (fun a _ => hpx_ge a) ⟨i, Finset.mem_univ i, ?_⟩
          have hBi : B.bundle i = {g} := by simp [B, bdl']
          rw [hBi, proxyVal_card_one v k i (Finset.card_singleton g), bundleVal_singleton]
          exact hlt
        exact hnot_gt B hB_feas (Prod.Lex.toLex_lt_toLex.mpr (Or.inl hsum_lt))
      -- Prove Step 4 (`step4`)
      have hstep4 : ∀ i, (D.bundle i).card = k + 1 → ∀ g ∈ D.pool, ∀ g' ∈ D.bundle i, v i g ≤ v i g' := by
        intro i hi g hg g' hg'
        by_contra hlt
        push Not at hlt
        let newB : Finset γ := insert g ((D.bundle i).erase g')
        have hg_not_Di : g ∉ D.bundle i := D.not_mem_bundle_of_mem_pool hg i
        have hg_not_er : g ∉ (D.bundle i).erase g' := fun hm => hg_not_Di (Finset.mem_of_mem_erase hm)
        have hnewB_card : newB.card = k + 1 := by
          rw [Finset.card_insert_of_notMem hg_not_er]
          have := Finset.card_erase_add_one hg'
          omega
        let bdl' : ι → Finset γ := Function.update D.bundle i newB
        have hdisj' : Pairwise (fun a b => Disjoint (bdl' a) (bdl' b)) := by
          intro a b hab
          by_cases hai : a = i
          · subst hai
            have hbi : b ≠ a := hab.symm
            simp only [bdl', Function.update_self, Function.update_of_ne hbi]
            rw [Finset.disjoint_left]
            intro x hx hxb
            rcases Finset.mem_insert.mp hx with rfl | hx_er
            · exact D.not_mem_bundle_of_mem_pool hg b hxb
            · exact Finset.disjoint_left.mp (D.pairwise_disjoint hab) (Finset.mem_of_mem_erase hx_er) hxb
          · by_cases hbi : b = i
            · subst hbi
              simp only [bdl', Function.update_self, Function.update_of_ne hai]
              rw [Finset.disjoint_right]
              intro x hx hxa
              rcases Finset.mem_insert.mp hx with rfl | hx_er
              · exact D.not_mem_bundle_of_mem_pool hg a hxa
              · exact Finset.disjoint_left.mp (D.pairwise_disjoint hab) hxa (Finset.mem_of_mem_erase hx_er)
            · simp only [bdl', Function.update_of_ne hai, Function.update_of_ne hbi]
              exact D.pairwise_disjoint hab
        let B : PartialAlloc ι γ := ⟨bdl', hdisj'⟩
        have hval_lt : bundleVal v i (D.bundle i) < bundleVal v i newB := by
          have h1 : bundleVal v i (D.bundle i) = v i g' + bundleVal v i ((D.bundle i).erase g') := by
            simp only [bundleVal]; exact (Finset.add_sum_erase _ _ hg').symm
          have h2 : bundleVal v i newB = v i g + bundleVal v i ((D.bundle i).erase g') := by
            simp only [newB, bundleVal]; exact Finset.sum_insert hg_not_er
          linarith
        have hpx_i_lt : proxyVal v k i (D.bundle i) < proxyVal v k i (B.bundle i) := by
          have hBi : B.bundle i = newB := by simp [B, bdl']
          rw [hBi, proxyVal_card_ne_one v k i (by omega), proxyVal_card_ne_one v k i (by omega)]
          exact mul_lt_mul_of_pos_left hval_lt (div_pos hk2_pos hk1_pos)
        have hpx_ge : ∀ a, proxyVal v k a (D.bundle a) ≤ proxyVal v k a (B.bundle a) := by
          intro a
          by_cases hai : a = i
          · subst hai; exact le_of_lt hpx_i_lt
          · change proxyVal v k a (D.bundle a) ≤ proxyVal v k a (bdl' a); simp [bdl', hai]
        have hB_feas : G3PAFeasible v k B := by
          constructor
          · intro a
            by_cases hai : a = i
            · subst hai; right; simpa [B, bdl'] using hnewB_card
            · simpa [B, bdl', hai] using hD_feas.1 a
          · intro a b x hx hbk
            by_cases hbi : b = i
            · subst hbi
              have hx' : x ∈ newB := by simpa [B, bdl'] using hx
              rcases Finset.mem_insert.mp hx' with hxg | hx_er
              · subst x; exact le_trans (hpool_bound a g hg) (hpx_ge a)
              · exact le_trans (hD_feas.2 a b x (Finset.mem_of_mem_erase hx_er) hi) (hpx_ge a)
            · have hx' : x ∈ D.bundle b := by simpa [B, bdl', hbi] using hx
              have hbk' : (D.bundle b).card = k + 1 := by simpa [B, bdl', hbi] using hbk
              exact le_trans (hD_feas.2 a b x hx' hbk') (hpx_ge a)
        have hsum_lt : ∑ a : ι, proxyVal v k a (D.bundle a) <
            ∑ a : ι, proxyVal v k a (B.bundle a) :=
          Finset.sum_lt_sum (fun a _ => hpx_ge a) ⟨i, Finset.mem_univ i, hpx_i_lt⟩
        exact hnot_gt B hB_feas (Prod.Lex.toLex_lt_toLex.mpr (Or.inl hsum_lt))
      -- Prove Step 3 (`step3`)
      have hstep3 : ∀ i, (D.bundle i).card = 1 → ∀ Y ⊆ D.pool, Y.card = k + 1 →
          proxyVal v k i Y ≤ proxyVal v k i (D.bundle i) := by
        intro i _ Y hY_sub hY_card
        by_contra hlt
        push Not at hlt
        let bdl' : ι → Finset γ := Function.update D.bundle i Y
        have hdisj' : Pairwise (fun a b => Disjoint (bdl' a) (bdl' b)) := by
          intro a b hab
          by_cases hai : a = i
          · subst hai
            have hbi : b ≠ a := hab.symm
            simp only [bdl', Function.update_self, Function.update_of_ne hbi]
            rw [Finset.disjoint_left]
            intro x hx hxb
            exact D.not_mem_bundle_of_mem_pool (hY_sub hx) b hxb
          · by_cases hbi : b = i
            · subst hbi
              simp only [bdl', Function.update_self, Function.update_of_ne hai]
              rw [Finset.disjoint_right]
              intro x hx hxa
              exact D.not_mem_bundle_of_mem_pool (hY_sub hx) a hxa
            · simp only [bdl', Function.update_of_ne hai, Function.update_of_ne hbi]
              exact D.pairwise_disjoint hab
        let B : PartialAlloc ι γ := ⟨bdl', hdisj'⟩
        have hpx_ge : ∀ a, proxyVal v k a (D.bundle a) ≤ proxyVal v k a (B.bundle a) := by
          intro a
          by_cases hai : a = i
          · subst hai; exact le_of_lt (by simpa [B, bdl'] using hlt)
          · change proxyVal v k a (D.bundle a) ≤ proxyVal v k a (bdl' a); simp [bdl', hai]
        have hB_feas : G3PAFeasible v k B := by
          constructor
          · intro a
            by_cases hai : a = i
            · subst hai; right; simpa [B, bdl'] using hY_card
            · simpa [B, bdl', hai] using hD_feas.1 a
          · intro a b x hx hbk
            by_cases hbi : b = i
            · subst hbi
              have hx' : x ∈ Y := by simpa [B, bdl'] using hx
              exact le_trans (hpool_bound a x (hY_sub hx')) (hpx_ge a)
            · have hx' : x ∈ D.bundle b := by simpa [B, bdl', hbi] using hx
              have hbk' : (D.bundle b).card = k + 1 := by simpa [B, bdl', hbi] using hbk
              exact le_trans (hD_feas.2 a b x hx' hbk') (hpx_ge a)
        have hsum_lt : ∑ a : ι, proxyVal v k a (D.bundle a) <
            ∑ a : ι, proxyVal v k a (B.bundle a) :=
          Finset.sum_lt_sum (fun a _ => hpx_ge a) ⟨i, Finset.mem_univ i, by simpa [B, bdl'] using hlt⟩
        exact hnot_gt B hB_feas (Prod.Lex.toLex_lt_toLex.mpr (Or.inl hsum_lt))
      -- Check Step 6: does any source `s` of `G_r(D)` have `(D.bundle s).card = 1`?
      by_cases hsrc1 : ∃ s, IsUnenvied (proxyVal v k) D s ∧ (D.bundle s).card = 1
      · obtain ⟨s, hs_unenv, hs1⟩ := hsrc1
        by_cases hpool_k : k ≤ D.pool.card
        · -- Substep 6.1: contradicts lexicographic maximality of `D`!
          exfalso
          obtain ⟨Y, hY_sub, hY_card⟩ := Finset.exists_subset_card_eq hpool_k
          have hdisj_sY : Disjoint (D.bundle s) Y := by
            rw [Finset.disjoint_right]
            intro x hx
            exact D.not_mem_bundle_of_mem_pool (hY_sub hx) s
          let newB : Finset γ := D.bundle s ∪ Y
          have hnewB_card : newB.card = k + 1 := by
            rw [Finset.card_union_of_disjoint hdisj_sY, hs1, hY_card]; omega
          let bdl' : ι → Finset γ := Function.update D.bundle s newB
          have hdisj' : Pairwise (fun a b => Disjoint (bdl' a) (bdl' b)) := by
            intro a b hab
            by_cases has : a = s
            · subst has
              have hbs : b ≠ a := hab.symm
              simp only [bdl', Function.update_self, Function.update_of_ne hbs]
              rw [Finset.disjoint_left]
              intro x hx hxb
              rcases Finset.mem_union.mp hx with hxs | hxY
              · exact Finset.disjoint_left.mp (D.pairwise_disjoint hab) hxs hxb
              · exact D.not_mem_bundle_of_mem_pool (hY_sub hxY) b hxb
            · by_cases hbs : b = s
              · subst hbs
                simp only [bdl', Function.update_self, Function.update_of_ne has]
                rw [Finset.disjoint_right]
                intro x hx hxa
                rcases Finset.mem_union.mp hx with hxs | hxY
                · exact Finset.disjoint_left.mp (D.pairwise_disjoint hab) hxa hxs
                · exact D.not_mem_bundle_of_mem_pool (hY_sub hxY) a hxa
              · simp only [bdl', Function.update_of_ne has, Function.update_of_ne hbs]
                exact D.pairwise_disjoint hab
          let B : PartialAlloc ι γ := ⟨bdl', hdisj'⟩
          have hpx_ge : ∀ a, proxyVal v k a (D.bundle a) ≤ proxyVal v k a (B.bundle a) := by
            intro a
            by_cases has : a = s
            · subst has
              have hBa : B.bundle a = newB := by simp [B, bdl']
              rw [hBa, proxyVal_card_one v k a hs1]
              exact le_trans (bundleVal_mono hv a Finset.subset_union_left)
                (bundleVal_le_proxyVal hv k a newB)
            · change proxyVal v k a (D.bundle a) ≤ proxyVal v k a (bdl' a); simp [bdl', has]
          have hB_feas : G3PAFeasible v k B := by
            constructor
            · intro a
              by_cases has : a = s
              · subst has; right; simpa [B, bdl'] using hnewB_card
              · simpa [B, bdl', has] using hD_feas.1 a
            · intro a b x hx hbk
              by_cases hbs : b = s
              · subst hbs
                have hx' : x ∈ newB := by simpa [B, bdl'] using hx
                rcases Finset.mem_union.mp hx' with hxs | hxY
                · obtain ⟨g₀, hg₀⟩ := Finset.card_eq_one.mp hs1
                  have hxg : x = g₀ := Finset.mem_singleton.mp (hg₀ ▸ hxs)
                  have hunenv := (isUnenvied_iff (proxyVal v k) D b).mp hs_unenv a
                  rw [proxyVal_card_one v k a hs1, hg₀, bundleVal_singleton] at hunenv
                  exact le_trans (hxg ▸ hunenv) (hpx_ge a)
                · exact le_trans (hpool_bound a x (hY_sub hxY)) (hpx_ge a)
              · have hx' : x ∈ D.bundle b := by simpa [B, bdl', hbs] using hx
                have hbk' : (D.bundle b).card = k + 1 := by simpa [B, bdl', hbs] using hbk
                exact le_trans (hD_feas.2 a b x hx' hbk') (hpx_ge a)
          have hsum_le : ∑ a : ι, proxyVal v k a (D.bundle a) ≤
              ∑ a : ι, proxyVal v k a (B.bundle a) :=
            Finset.sum_le_sum (fun a _ => hpx_ge a)
          have halloc_lt : D.allocated.card < B.allocated.card := by
            have hD_sum : D.allocated.card = ∑ a : ι, (D.bundle a).card :=
              Finset.card_biUnion (fun a _ b _ hab => D.pairwise_disjoint hab)
            have hB_sum : B.allocated.card = ∑ a : ι, (B.bundle a).card :=
              Finset.card_biUnion (fun a _ b _ hab => B.pairwise_disjoint hab)
            rw [hD_sum, hB_sum]
            refine Finset.sum_lt_sum ?_ ⟨s, Finset.mem_univ s, ?_⟩
            · intro a _
              by_cases has : a = s
              · subst has
                have hBa : B.bundle a = newB := by simp [B, bdl']
                rw [hBa]; omega
              · simp [B, bdl', has]
            · have hBs : B.bundle s = newB := by simp [B, bdl']
              rw [hBs]; omega
          have hscore_lt : score D < score B := by
            rcases eq_or_lt_of_le hsum_le with heq | hlt
            · exact Prod.Lex.toLex_lt_toLex.mpr (Or.inr ⟨heq, halloc_lt⟩)
            · exact Prod.Lex.toLex_lt_toLex.mpr (Or.inl hlt)
          exact hnot_gt B hB_feas hscore_lt
        · -- Substep 6.2 (`0 < D.pool.card < k`): give ALL of `D.pool` to `s` → complete `α-EFkX0`!
          left
          push Not at hpool_k
          have hdisj_sP : Disjoint (D.bundle s) D.pool := by
            rw [Finset.disjoint_right]
            intro x hx
            exact D.not_mem_bundle_of_mem_pool hx s
          let newB : Finset γ := D.bundle s ∪ D.pool
          have hnewB_card : newB.card ≤ k := by
            rw [Finset.card_union_of_disjoint hdisj_sP, hs1]; omega
          let bdl' : ι → Finset γ := Function.update D.bundle s newB
          have hdisj' : Pairwise (fun a b => Disjoint (bdl' a) (bdl' b)) := by
            intro a b hab
            by_cases has : a = s
            · subst has
              have hbs : b ≠ a := hab.symm
              simp only [bdl', Function.update_self, Function.update_of_ne hbs]
              rw [Finset.disjoint_left]
              intro x hx hxb
              rcases Finset.mem_union.mp hx with hxs | hxP
              · exact Finset.disjoint_left.mp (D.pairwise_disjoint hab) hxs hxb
              · exact D.not_mem_bundle_of_mem_pool hxP b hxb
            · by_cases hbs : b = s
              · subst hbs
                simp only [bdl', Function.update_self, Function.update_of_ne has]
                rw [Finset.disjoint_right]
                intro x hx hxa
                rcases Finset.mem_union.mp hx with hxs | hxP
                · exact Finset.disjoint_left.mp (D.pairwise_disjoint hab) hxa hxs
                · exact D.not_mem_bundle_of_mem_pool hxP a hxa
              · simp only [bdl', Function.update_of_ne has, Function.update_of_ne hbs]
                exact D.pairwise_disjoint hab
          let B : PartialAlloc ι γ := ⟨bdl', hdisj'⟩
          have hB_comp : B.IsComplete := by
            unfold PartialAlloc.IsComplete
            rw [Finset.eq_empty_iff_forall_notMem]
            intro x hx
            have hnot_alloc : x ∉ B.allocated := (Finset.mem_sdiff.mp hx).2
            by_cases hxP : x ∈ D.pool
            · exact hnot_alloc (Finset.mem_biUnion.mpr ⟨s, Finset.mem_univ s,
                by change x ∈ bdl' s; simp [bdl', newB, hxP]⟩)
            · have hxA : x ∈ D.allocated := by
                by_contra hna
                exact hxP (Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hna⟩)
              obtain ⟨a, _, hxa⟩ := Finset.mem_biUnion.mp hxA
              by_cases has : a = s
              · subst has
                exact hnot_alloc (Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ a,
                  by change x ∈ bdl' a; simp [bdl', newB, hxa]⟩)
              · exact hnot_alloc (Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ a,
                  by change x ∈ bdl' a; simp [bdl', has, hxa]⟩)
          have hB_ge : ∀ a, bundleVal v a (D.bundle a) ≤ bundleVal v a (B.bundle a) := by
            intro a
            by_cases has : a = s
            · subst has; exact bundleVal_mono hv a (by change D.bundle a ⊆ bdl' a; simp [bdl', newB])
            · simp [B, bdl', has]
          have hB_efkx : IsAlphaEFkX0 (bundleVal v) (((k : R) + 1) / ((k : R) + 2)) k B := by
            intro a b S hS hScard
            by_cases hbs : b = s
            · subst hbs
              have hrem0 : (B.bundle b \ S).card = 0 := by
                rw [Finset.card_sdiff_of_subset hS]
                have : (B.bundle b).card ≤ k := by simpa [B, bdl'] using hnewB_card
                omega
              rw [Finset.card_eq_zero.mp hrem0, bundleVal_empty, mul_zero]
              exact bundleVal_nonneg hv a _
            · have hS' : S ⊆ D.bundle b := by simpa [B, bdl', hbs] using hS
              have hbd : B.bundle b = D.bundle b := by simp [B, bdl', hbs]
              rw [hbd]
              exact le_trans (hD_feas.isAlphaEFkX0 hv hk a b S hS' hScard) (hB_ge a)
          exact ⟨B, hB_comp, hB_efkx⟩
      · -- Every source of `G_r(D)` has size `k + 1`! Now prove Steps 7 & 8* (`prpa`)!
        right
        push Not at hsrc1
        have hsource_size : ∀ s, IsUnenvied (proxyVal v k) D s → (D.bundle s).card = k + 1 := by
          intro s hs
          rcases hD_feas.1 s with h1 | hk1
          · exact absurd h1 (hsrc1 s hs)
          · exact hk1
        have hprpa : ∀ s, IsUnenvied (proxyVal v k) D s →
            ∀ i, Relation.ReflTransGen (Envies (proxyVal v k) D) s i →
            ∀ Y ⊆ D.bundle s ∪ D.pool, Y.card = k + 1 →
            proxyVal v k i Y ≤ proxyVal v k i (D.bundle i) := by
          intro s hs_unenv i hreach Y hY_sub hY_card
          by_contra hlt
          push Not at hlt
          obtain ⟨p, hp_nodup, hp_pos, hp_head, hp_last, hp_edges⟩ :=
            exists_nodup_path_of_reflTransGen hreach
          have hs_card : (D.bundle s).card = k + 1 := hsource_size s hs_unenv
          let t : ℕ := p.length - 1
          have ht_lt : t < p.length := Nat.sub_lt hp_pos Nat.one_pos
          have hp_last' : p[t] = i := hp_last
          -- Define shifted bundles along the nodup path `p`
          let bdl' : ι → Finset γ := fun a =>
            if ha : a ∈ p then
              let idx := p.idxOf a
              if hidx : idx + 1 < p.length then D.bundle p[idx + 1]
              else Y
            else D.bundle a
          have hidx_eq : ∀ (r : ℕ) (hr : r < p.length), p.idxOf p[r] = r :=
            fun r hr => List.Nodup.idxOf_getElem hp_nodup r hr
          have hbdl'_get : ∀ (r : ℕ) (hr : r < p.length),
              bdl' p[r] = if h : r + 1 < p.length then D.bundle p[r + 1] else Y := by
            intro r hr
            have hmem : p[r] ∈ p := List.getElem_mem hr
            simp only [bdl', hmem, ↓reduceDIte, hidx_eq r hr]
          have hbdl'_last : bdl' i = Y := by
            rw [← hp_last', hbdl'_get t ht_lt]
            have hnot : ¬(t + 1 < p.length) := by omega
            simp [hnot]
          have hbdl'_step : ∀ (r : ℕ) (hr : r + 1 < p.length), bdl' p[r] = D.bundle p[r + 1] := by
            intro r hr
            rw [hbdl'_get r (Nat.lt_of_succ_lt hr)]
            simp [hr]
          have hbdl'_out : ∀ a ∉ p, bdl' a = D.bundle a := fun a ha => by simp [bdl', ha]
          -- Helper: `a ∈ p` has `p[p.idxOf a] = a`
          have hget_idx : ∀ a (ha : a ∈ p), p[p.idxOf a]'(List.idxOf_lt_length_of_mem ha) = a :=
            fun a ha => List.getElem_idxOf (List.idxOf_lt_length_of_mem ha)
          -- Clean direct proof of pairwise disjointness of `bdl'` via `src : ι → ι`
          have hdisj_Y_ne_s : ∀ j, j ≠ s → Disjoint Y (D.bundle j) := by
            intro j hjs
            rw [Finset.disjoint_left]
            intro x hxY hxj
            rcases Finset.mem_union.mp (hY_sub hxY) with hxs | hxP
            · exact Finset.disjoint_left.mp (D.pairwise_disjoint hjs.symm) hxs hxj
            · exact D.not_mem_bundle_of_mem_pool hxP j hxj
          -- Helper: for `a ∈ p` with `a ≠ i`, `p.idxOf a + 1 < p.length`
          have hidx_succ_lt : ∀ a, a ≠ i → ∀ (ha : a ∈ p), p.idxOf a + 1 < p.length := by
            intro a hai ha
            have hlt_a := List.idxOf_lt_length_of_mem ha
            by_contra hge
            have hrt : p.idxOf a = t := by omega
            have h1 : p[p.idxOf a]'hlt_a = p[t]'ht_lt := by
              congr 1
            rw [hget_idx a ha, hp_last'] at h1
            exact hai h1
          -- Map each `a ≠ i` to its source index `src a ≠ s`, injective on `{a | a ≠ i}`!
          let src : ι → ι := fun a =>
            if ha : a ∈ p then
              if hr1 : p.idxOf a + 1 < p.length then p[p.idxOf a + 1] else s
            else a
          have hsrc_bdl : ∀ a, a ≠ i → bdl' a = D.bundle (src a) := by
            intro a hai
            by_cases hap : a ∈ p
            · have hr1 := hidx_succ_lt a hai hap
              simp only [bdl', src, hap, ↓reduceDIte, hr1]
            · simp only [bdl', src, hap, ↓reduceDIte]
          have hsrc_ne_s : ∀ a, a ≠ i → src a ≠ s := by
            intro a hai
            by_cases hap : a ∈ p
            · have hr1 := hidx_succ_lt a hai hap
              simp only [src, hap, ↓reduceDIte, hr1]
              intro heq
              rw [← hp_head] at heq
              have hfin := (List.nodup_iff_injective_getElem.mp hp_nodup)
                (a₁ := ⟨p.idxOf a + 1, hr1⟩) (a₂ := ⟨0, hp_pos⟩) heq
              have : p.idxOf a + 1 = 0 := congrArg Fin.val hfin
              omega
            · simp only [src, hap, ↓reduceDIte]
              intro has
              exact hap (has ▸ hp_head ▸ List.getElem_mem hp_pos)
          have hsrc_inj : ∀ a b, a ≠ i → b ≠ i → src a = src b → a = b := by
            intro a b hai hbi heq
            by_cases hap : a ∈ p <;> by_cases hbp : b ∈ p
            · have hra := hidx_succ_lt a hai hap
              have hrb := hidx_succ_lt b hbi hbp
              simp only [src, hap, hbp, ↓reduceDIte, hra, hrb] at heq
              have hfin := (List.nodup_iff_injective_getElem.mp hp_nodup)
                (a₁ := ⟨p.idxOf a + 1, hra⟩) (a₂ := ⟨p.idxOf b + 1, hrb⟩) heq
              have hval_eq : p.idxOf a + 1 = p.idxOf b + 1 := congrArg Fin.val hfin
              have hidx_eq' : p.idxOf a = p.idxOf b := by omega
              rw [← hget_idx a hap, ← hget_idx b hbp]
              congr 1
            · have hra := hidx_succ_lt a hai hap
              simp only [src, hap, hbp, ↓reduceDIte, hra] at heq
              exact absurd (heq ▸ List.getElem_mem hra) hbp
            · have hrb := hidx_succ_lt b hbi hbp
              simp only [src, hap, hbp, ↓reduceDIte, hrb] at heq
              exact absurd (heq.symm ▸ List.getElem_mem hrb) hap
            · simpa [src, hap, hbp] using heq
          have hdisj' : Pairwise (fun a b => Disjoint (bdl' a) (bdl' b)) := by
            intro a b hab
            by_cases hai : a = i
            · subst hai
              rw [hbdl'_last, hsrc_bdl b hab.symm]
              exact hdisj_Y_ne_s (src b) (hsrc_ne_s b hab.symm)
            · by_cases hbi : b = i
              · subst hbi
                rw [hbdl'_last, hsrc_bdl a hab]
                exact (hdisj_Y_ne_s (src a) (hsrc_ne_s a hab)).symm
              · rw [hsrc_bdl a hai, hsrc_bdl b hbi]
                exact D.pairwise_disjoint (fun heq => hab (hsrc_inj a b hai hbi heq))
          let B : PartialAlloc ι γ := ⟨bdl', hdisj'⟩
          have hpx_ge : ∀ a, proxyVal v k a (D.bundle a) ≤ proxyVal v k a (B.bundle a) := by
            intro a
            by_cases hai : a = i
            · subst hai; change proxyVal v k a (D.bundle a) ≤ proxyVal v k a (bdl' a)
              rw [hbdl'_last]; exact le_of_lt hlt
            · change proxyVal v k a (D.bundle a) ≤ proxyVal v k a (bdl' a)
              by_cases hap : a ∈ p
              · have hra := hidx_succ_lt a hai hap
                have hstep := hp_edges (p.idxOf a) hra
                rw [hget_idx a hap] at hstep
                rw [hsrc_bdl a hai]
                simp only [src, hap, ↓reduceDIte, hra]
                exact le_of_lt hstep
              · rw [hbdl'_out a hap]
          have hB_feas : G3PAFeasible v k B := by
            constructor
            · intro a
              by_cases hai : a = i
              · subst hai; right; change (bdl' a).card = k + 1; rw [hbdl'_last]; exact hY_card
              · change (bdl' a).card = 1 ∨ (bdl' a).card = k + 1
                rw [hsrc_bdl a hai]; exact hD_feas.1 (src a)
            · intro a b x hx hbk
              by_cases hbi : b = i
              · subst hbi
                have hxY : x ∈ Y := by simpa [B, hbdl'_last] using hx
                rcases Finset.mem_union.mp (hY_sub hxY) with hxs | hxP
                · exact le_trans (hD_feas.2 a s x hxs hs_card) (hpx_ge a)
                · exact le_trans (hpool_bound a x hxP) (hpx_ge a)
              · have hx' : x ∈ D.bundle (src b) := by simpa [B, hsrc_bdl b hbi] using hx
                have hbk' : (D.bundle (src b)).card = k + 1 := by simpa [B, hsrc_bdl b hbi] using hbk
                exact le_trans (hD_feas.2 a (src b) x hx' hbk') (hpx_ge a)
          have hsum_lt : ∑ a : ι, proxyVal v k a (D.bundle a) <
              ∑ a : ι, proxyVal v k a (B.bundle a) :=
            Finset.sum_lt_sum (fun a _ => hpx_ge a) ⟨i, Finset.mem_univ i, by
              change proxyVal v k i (D.bundle i) < proxyVal v k i (bdl' i)
              rw [hbdl'_last]; exact hlt⟩
          exact hnot_gt B hB_feas (Prod.Lex.toLex_lt_toLex.mpr (Or.inl hsum_lt))
        exact ⟨D, ⟨hk, hpool, hD_feas.1, hD_feas.2, hpool_bound, hstep4, hstep3, hD_acyc,
          hsource_size, hprpa⟩⟩
    · -- `D.pool = ∅`: already complete `α-EFkX0`!
      left
      rw [Finset.not_nonempty_iff_eq_empty] at hpool
      exact ⟨D, hpool, hD_feas.isAlphaEFkX0 hv hk⟩
  · -- `Fintype.card γ < Fintype.card ι`: complete exact `EFX0` (every bundle size `≤ 1`)!
    left
    have hle : Fintype.card γ ≤ Fintype.card ι := by omega
    obtain ⟨B, hB_comp, hB_efx⟩ := exists_complete_isEFX0_of_card_le (monotoneVal_bundleVal hv) hle
    refine ⟨B, hB_comp, ?_⟩
    intro i j S hS hScard
    have hS_ne : S.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨g, hgS⟩ := hS_ne
    have hsub : B.bundle j \ S ⊆ B.bundle j \ {g} := by
      intro x hx
      rw [Finset.mem_sdiff] at hx ⊢
      exact ⟨hx.1, fun hxg => hx.2 (by rwa [Finset.mem_singleton.mp hxg])⟩
    calc
      (((k : R) + 1) / ((k : R) + 2)) * bundleVal v i (B.bundle j \ S)
          ≤ 1 * bundleVal v i (B.bundle j \ S) :=
            mul_le_mul_of_nonneg_right hα_le1 (bundleVal_nonneg hv i _)
      _ = bundleVal v i (B.bundle j \ S) := one_mul _
      _ ≤ bundleVal v i (B.bundle j \ {g}) := bundleVal_mono hv i hsub
      _ ≤ bundleVal v i (B.bundle i) := hB_efx i j g (hS hgS)

/-- **Filos-Ratsikas–Kalantzis–Wang (2026) `AEC` Algorithm (`k ≥ 2`)**:
Given a `G3PA+(k)` state `D` with `k ≥ 2`, iteratively augments every agent who still has a
`(1 / (k + 1))`-critical good by at most `k - 1` critical goods, producing a partial
`((k + 1) / (k + 2))`-`EFkX0` allocation with ZERO `(1 / (k + 1))`-critical goods remaining. -/
theorem aec_eliminate_critical
    [Fintype ι] [DecidableEq ι]
    [Fintype γ] [DecidableEq γ]
    [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    {v : ι → γ → R} (hv : NonnegVal v) {k : ℕ} (hk2 : 2 ≤ k)
    {D : PartialAlloc ι γ} (hD : G3PAPlusState v k D) :
    ∃ E : PartialAlloc ι γ,
      E.pool ⊆ D.pool ∧
      (∀ i, bundleVal v i (D.bundle i) ≤ bundleVal v i (E.bundle i)) ∧
      IsAlphaEFkX0 (bundleVal v) (((k : R) + 1) / ((k : R) + 2)) k E ∧
      (∀ i, ∀ g ∈ E.pool, v i g ≤ (1 / ((k : R) + 1)) * bundleVal v i (E.bundle i)) := by
  classical
  have hk1_pos : (0 : R) < (k : R) + 1 := by positivity
  have hk2_pos : (0 : R) < (k : R) + 2 := by positivity
  have hk_pos : (0 : R) < (k : R) := by exact_mod_cast (by omega : 0 < k)
  let β : R := 1 / ((k : R) + 1)
  let α : R := ((k : R) + 1) / ((k : R) + 2)
  -- Key arithmetic inequality for `k ≥ 2`: `(k + 1) / (k * (k + 2)) ≤ (2 * k) / ((k + 1) * (k + 1))`
  have hkey_ineq : ((k : R) + 1) / ((k : R) * ((k : R) + 2)) ≤
      (2 * (k : R)) / (((k : R) + 1) * ((k : R) + 1)) := by
    rw [div_le_div_iff₀ (mul_pos hk_pos hk2_pos) (mul_pos hk1_pos hk1_pos)]
    have hk_ge2 : (2 : R) ≤ (k : R) := by exact_mod_cast hk2
    nlinarith
  let critAgents : PartialAlloc ι γ → Finset ι :=
    fun C => Finset.univ.filter (fun i => ∃ g ∈ C.pool, β * bundleVal v i (C.bundle i) < v i g)
  have hloop : ∀ m : ℕ, ∀ C : PartialAlloc ι γ,
      (critAgents C).card ≤ m →
      C.pool ⊆ D.pool →
      (∀ i, bundleVal v i (D.bundle i) ≤ bundleVal v i (C.bundle i)) →
      (∀ i, C.bundle i = D.bundle i ∨ (C.bundle i).card ≤ k) →
      (∀ i, C.bundle i ≠ D.bundle i → ∀ g ∈ C.pool, v i g ≤ β * bundleVal v i (C.bundle i)) →
      ∃ E : PartialAlloc ι γ,
        E.pool ⊆ D.pool ∧
        (∀ i, bundleVal v i (D.bundle i) ≤ bundleVal v i (E.bundle i)) ∧
        IsAlphaEFkX0 (bundleVal v) α k E ∧
        (∀ i, ∀ g ∈ E.pool, v i g ≤ β * bundleVal v i (E.bundle i)) := by
    intro m
    induction m with
    | zero =>
      intro C hcard hpool_sub hge hshape _
      have hno_crit : ∀ i, ∀ g ∈ C.pool, v i g ≤ β * bundleVal v i (C.bundle i) := by
        intro i g hg
        by_contra hlt
        push Not at hlt
        have hi_mem : i ∈ critAgents C :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ i, g, hg, hlt⟩
        have hpos : 0 < (critAgents C).card := Finset.card_pos.mpr ⟨i, hi_mem⟩
        omega
      have hC_efkx : IsAlphaEFkX0 (bundleVal v) α k C := by
        intro i j S hS hScard
        rcases hshape j with heq | hle_k
        · rw [heq] at hS ⊢
          exact le_trans (hD.isAlphaEFkX0 hv i j S hS hScard) (hge i)
        · have hrem0 : (C.bundle j \ S).card = 0 := by
            rw [Finset.card_sdiff_of_subset hS]; omega
          rw [Finset.card_eq_zero.mp hrem0, bundleVal_empty, mul_zero]
          exact bundleVal_nonneg hv i _
      exact ⟨C, hpool_sub, hge, hC_efkx, hno_crit⟩
    | succ m ih =>
      intro C hcard hpool_sub hge hshape haug_clean
      by_cases hne : (critAgents C).Nonempty
      · obtain ⟨i, hi_crit⟩ := hne
        obtain ⟨g₀, hg₀_pool, hg₀_lt⟩ := (Finset.mem_filter.mp hi_crit).2
        have hCi_eq : C.bundle i = D.bundle i := by
          by_contra hne_eq
          exact not_lt_of_ge (haug_clean i hne_eq g₀ hg₀_pool) hg₀_lt
        have hDi1 : (D.bundle i).card = 1 := by
          rcases hD.size i with h1 | hk1
          · exact h1
          · exfalso
            have hle := hD.size_succ_no_crit hk1 (hpool_sub hg₀_pool)
            rw [hCi_eq] at hg₀_lt
            exact not_lt_of_ge hle hg₀_lt
        let Yc : Finset γ := C.pool.filter (fun g => β * bundleVal v i (C.bundle i) < v i g)
        have hYc_sub_D : Yc ⊆ D.pool.filter (fun g => β * bundleVal v i (D.bundle i) < v i g) := by
          intro g hg
          obtain ⟨hgC, hglt⟩ := Finset.mem_filter.mp hg
          exact Finset.mem_filter.mpr ⟨hpool_sub hgC, by rwa [← hCi_eq]⟩
        have hYc_card_le : Yc.card ≤ k :=
          le_trans (Finset.card_le_card hYc_sub_D) (hD.crit_card_le hv hDi1)
        have hYc_sum_le : bundleVal v i Yc ≤ α * bundleVal v i (D.bundle i) :=
          le_trans (bundleVal_mono hv i hYc_sub_D) (hD.crit_sum_le hv hDi1)
        have hYc_ne : Yc.Nonempty := ⟨g₀, Finset.mem_filter.mpr ⟨hg₀_pool, hg₀_lt⟩⟩
        have hex_Z : ∃ Z : Finset γ, Z ⊆ Yc ∧ Z.card ≤ k - 1 ∧
            ∀ g ∈ C.pool \ Z, v i g ≤ β * bundleVal v i (C.bundle i ∪ Z) := by
          by_cases hlt_k : Yc.card ≤ k - 1
          · refine ⟨Yc, Finset.Subset.refl _, hlt_k, ?_⟩
            intro g hg
            obtain ⟨hgC, hg_notY⟩ := Finset.mem_sdiff.mp hg
            have hnot_crit : v i g ≤ β * bundleVal v i (C.bundle i) := by
              by_contra hlt'
              push Not at hlt'
              exact hg_notY (Finset.mem_filter.mpr ⟨hgC, hlt'⟩)
            exact le_trans hnot_crit
              (mul_le_mul_of_nonneg_left (bundleVal_mono hv i Finset.subset_union_left)
                (div_nonneg zero_le_one (le_of_lt hk1_pos)))
          · have hYc_eq_k : Yc.card = k := by omega
            obtain ⟨gmin, hgmin_mem, hgmin_min⟩ := Finset.exists_min_image Yc (v i) hYc_ne
            let Z := Yc.erase gmin
            have hZ_sub : Z ⊆ Yc := Finset.erase_subset _ _
            have hZ_card : Z.card = k - 1 := by
              have := Finset.card_erase_add_one hgmin_mem
              change (Yc.erase gmin).card = k - 1
              omega
            refine ⟨Z, hZ_sub, le_of_eq hZ_card, ?_⟩
            have hdisj_CZ : Disjoint (C.bundle i) Z := by
              rw [Finset.disjoint_right]
              intro x hx
              exact C.not_mem_bundle_of_mem_pool ((Finset.mem_filter.mp (hZ_sub hx)).1) i
            have hval_union : bundleVal v i (C.bundle i ∪ Z) =
                bundleVal v i (D.bundle i) + bundleVal v i Z := by
              rw [bundleVal_union_of_disjoint v i hdisj_CZ, hCi_eq]
            have hZ_lower : (((k : R) - 1) / ((k : R) + 1)) * bundleVal v i (D.bundle i) ≤
                bundleVal v i Z := by
              have h1 : ∑ _g ∈ Z, β * bundleVal v i (D.bundle i) ≤ ∑ g ∈ Z, v i g := by
                refine Finset.sum_le_sum ?_
                intro g hg
                have hglt := (Finset.mem_filter.mp (hZ_sub hg)).2
                rw [hCi_eq] at hglt
                exact le_of_lt hglt
              rw [Finset.sum_const, hZ_card, nsmul_eq_mul] at h1
              have hcast : ((k - 1 : ℕ) : R) = (k : R) - 1 := by
                rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
              rw [hcast] at h1
              have hrew : (((k : R) - 1) / ((k : R) + 1)) * bundleVal v i (D.bundle i) =
                  ((k : R) - 1) * (β * bundleVal v i (D.bundle i)) := by
                change (((k : R) - 1) / ((k : R) + 1)) * bundleVal v i (D.bundle i) =
                  ((k : R) - 1) * ((1 / ((k : R) + 1)) * bundleVal v i (D.bundle i))
                ring
              rw [hrew]
              exact h1
            have hgmin_upper : v i gmin ≤ (((k : R) + 1) / ((k : R) * ((k : R) + 2))) * bundleVal v i (D.bundle i) := by
              have hsum_min : (k : R) * v i gmin ≤ bundleVal v i Yc := by
                have hcast : (k : R) = (Yc.card : R) := by rw [hYc_eq_k]
                rw [hcast]
                calc
                  (Yc.card : R) * v i gmin = ∑ _g ∈ Yc, v i gmin := by
                    rw [Finset.sum_const, nsmul_eq_mul]
                  _ ≤ ∑ g ∈ Yc, v i g := Finset.sum_le_sum (fun g hg => hgmin_min g hg)
              have h2 : (k : R) * v i gmin ≤ α * bundleVal v i (D.bundle i) :=
                le_trans hsum_min hYc_sum_le
              have h3 : (k : R) * v i gmin ≤
                  (k : R) * ((((k : R) + 1) / ((k : R) * ((k : R) + 2))) * bundleVal v i (D.bundle i)) := by
                have hsimp : (k : R) * (((k : R) + 1) / ((k : R) * ((k : R) + 2))) = α := by
                  change (k : R) * (((k : R) + 1) / ((k : R) * ((k : R) + 2))) =
                    ((k : R) + 1) / ((k : R) + 2)
                  field_simp [ne_of_gt hk_pos, ne_of_gt hk2_pos]
                rw [← mul_assoc, hsimp]
                exact h2
              exact le_of_mul_le_mul_left h3 hk_pos
            have hnew_lower : ((2 * (k : R)) / (((k : R) + 1) * ((k : R) + 1))) * bundleVal v i (D.bundle i) ≤
                β * bundleVal v i (C.bundle i ∪ Z) := by
              rw [hval_union]
              have hsum_lower : ((2 * (k : R)) / ((k : R) + 1)) * bundleVal v i (D.bundle i) ≤
                  bundleVal v i (D.bundle i) + bundleVal v i Z := by
                have hcoeff : (1 : R) + ((k : R) - 1) / ((k : R) + 1) = (2 * (k : R)) / ((k : R) + 1) := by
                  field_simp [ne_of_gt hk1_pos]; ring
                calc
                  ((2 * (k : R)) / ((k : R) + 1)) * bundleVal v i (D.bundle i)
                      = (1 + ((k : R) - 1) / ((k : R) + 1)) * bundleVal v i (D.bundle i) := by rw [hcoeff]
                  _ = bundleVal v i (D.bundle i) + (((k : R) - 1) / ((k : R) + 1)) * bundleVal v i (D.bundle i) := by
                        rw [add_mul, one_mul]
                  _ ≤ bundleVal v i (D.bundle i) + bundleVal v i Z := add_le_add (le_refl _) hZ_lower
              have hmul := mul_le_mul_of_nonneg_left hsum_lower (div_nonneg zero_le_one (le_of_lt hk1_pos))
              have hcoeff2 : (1 / ((k : R) + 1)) * ((2 * (k : R)) / ((k : R) + 1)) =
                  (2 * (k : R)) / (((k : R) + 1) * ((k : R) + 1)) := by
                field_simp [ne_of_gt hk1_pos]
              rw [← mul_assoc, hcoeff2] at hmul
              exact hmul
            intro g hg
            obtain ⟨hgC, hg_notZ⟩ := Finset.mem_sdiff.mp hg
            by_cases hgg : g = gmin
            · subst hgg
              exact le_trans hgmin_upper
                (le_trans (mul_le_mul_of_nonneg_right hkey_ineq (bundleVal_nonneg hv i _)) hnew_lower)
            · have hg_notY : g ∉ Yc := fun hm => hg_notZ (Finset.mem_erase.mpr ⟨hgg, hm⟩)
              have hnot_crit : v i g ≤ β * bundleVal v i (C.bundle i) := by
                by_contra hlt'
                push Not at hlt'
                exact hg_notY (Finset.mem_filter.mpr ⟨hgC, hlt'⟩)
              exact le_trans hnot_crit
                (mul_le_mul_of_nonneg_left (bundleVal_mono hv i Finset.subset_union_left)
                  (div_nonneg zero_le_one (le_of_lt hk1_pos)))
        obtain ⟨Z, hZ_subY, hZ_card, hZ_clean⟩ := hex_Z
        have hZ_pool : Z ⊆ C.pool := hZ_subY.trans (Finset.filter_subset _ _)
        let bdl' : ι → Finset γ := Function.update C.bundle i (C.bundle i ∪ Z)
        have hdisj' : Pairwise (fun a b => Disjoint (bdl' a) (bdl' b)) := by
          intro a b hab
          by_cases hai : a = i
          · subst hai
            have hbi : b ≠ a := hab.symm
            simp only [bdl', Function.update_self, Function.update_of_ne hbi]
            rw [Finset.disjoint_left]
            intro x hx hxb
            rcases Finset.mem_union.mp hx with hxa | hxZ
            · exact Finset.disjoint_left.mp (C.pairwise_disjoint hab) hxa hxb
            · exact C.not_mem_bundle_of_mem_pool (hZ_pool hxZ) b hxb
          · by_cases hbi : b = i
            · subst hbi
              simp only [bdl', Function.update_self, Function.update_of_ne hai]
              rw [Finset.disjoint_right]
              intro x hx hxa
              rcases Finset.mem_union.mp hx with hxb | hxZ
              · exact Finset.disjoint_left.mp (C.pairwise_disjoint hab) hxa hxb
              · exact C.not_mem_bundle_of_mem_pool (hZ_pool hxZ) a hxa
            · simp only [bdl', Function.update_of_ne hai, Function.update_of_ne hbi]
              exact C.pairwise_disjoint hab
        let C' : PartialAlloc ι γ := ⟨bdl', hdisj'⟩
        have hC'_pool : C'.pool = C.pool \ Z := by
          ext x
          simp only [PartialAlloc.pool, PartialAlloc.allocated, Finset.mem_sdiff, Finset.mem_univ,
            true_and, Finset.mem_biUnion, not_exists]
          constructor
          · intro hx
            refine ⟨fun a => ?_, fun hxZ => hx i (by change x ∈ bdl' i; simp [bdl', hxZ])⟩
            by_cases hai : a = i
            · subst hai; intro hxa; exact hx a (by change x ∈ bdl' a; simp [bdl', hxa])
            · intro hxa; exact hx a (by change x ∈ bdl' a; simp [bdl', hai, hxa])
          · rintro ⟨hxC, hx_notZ⟩ a hxa
            by_cases hai : a = i
            · subst hai
              rcases Finset.mem_union.mp (by simpa [C', bdl'] using hxa) with hxi | hxZ
              · exact hxC a hxi
              · exact hx_notZ hxZ
            · exact hxC a (by simpa [C', bdl', hai] using hxa)
        have hC'_pool_sub_C : C'.pool ⊆ C.pool := hC'_pool ▸ Finset.sdiff_subset
        have hC'_ge_C : ∀ a, bundleVal v a (C.bundle a) ≤ bundleVal v a (C'.bundle a) := by
          intro a
          by_cases hai : a = i
          · subst hai; exact bundleVal_mono hv a (by change C.bundle a ⊆ bdl' a; simp [bdl'])
          · simp [C', bdl', hai]
        have hcrit_sub : critAgents C' ⊆ (critAgents C).erase i := by
          intro a ha
          obtain ⟨g, hgC', hglt⟩ := (Finset.mem_filter.mp ha).2
          have hai : a ≠ i := by
            intro heq; subst heq
            have hle := hZ_clean g (hC'_pool ▸ hgC')
            have hCa' : C'.bundle a = C.bundle a ∪ Z := by simp [C', bdl']
            rw [hCa'] at hglt
            exact not_lt_of_ge hle hglt
          refine Finset.mem_erase.mpr ⟨hai, Finset.mem_filter.mpr ⟨Finset.mem_univ a, g,
            hC'_pool_sub_C hgC', ?_⟩⟩
          exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (hC'_ge_C a) (div_nonneg zero_le_one (le_of_lt hk1_pos))) hglt
        have hcrit_card_le : (critAgents C').card ≤ m := by
          have h1 := Finset.card_le_card hcrit_sub
          have h2 := Finset.card_erase_add_one hi_crit
          omega
        have hC'_shape : ∀ a, C'.bundle a = D.bundle a ∨ (C'.bundle a).card ≤ k := by
          intro a
          by_cases hai : a = i
          · subst hai
            right
            change (bdl' a).card ≤ k
            simp only [bdl', Function.update_self]
            calc
              (C.bundle a ∪ Z).card ≤ (C.bundle a).card + Z.card := Finset.card_union_le _ _
              _ = 1 + Z.card := by rw [hCi_eq, hDi1]
              _ ≤ k := by omega
          · simpa [C', bdl', hai] using hshape a
        have hC'_aug_clean : ∀ a, C'.bundle a ≠ D.bundle a →
            ∀ g ∈ C'.pool, v a g ≤ β * bundleVal v a (C'.bundle a) := by
          intro a ha_ne g hg
          by_cases hai : a = i
          · subst hai
            have hCa' : C'.bundle a = C.bundle a ∪ Z := by simp [C', bdl']
            rw [hCa']
            exact hZ_clean g (hC'_pool ▸ hg)
          · have hCa_eq : C'.bundle a = C.bundle a := by simp [C', bdl', hai]
            rw [hCa_eq] at ha_ne ⊢
            exact haug_clean a ha_ne g (hC'_pool_sub_C hg)
        exact ih C' hcrit_card_le (hC'_pool_sub_C.trans hpool_sub)
          (fun a => le_trans (hge a) (hC'_ge_C a)) hC'_shape hC'_aug_clean
      · have hcard0 : (critAgents C).card ≤ m := by
          rw [Finset.not_nonempty_iff_eq_empty] at hne
          rw [hne, Finset.card_empty]
          exact Nat.zero_le m
        exact ih C hcard0 hpool_sub hge hshape haug_clean
  exact hloop (critAgents D).card D le_rfl (Finset.Subset.refl _) (fun _ => le_rfl)
    (fun _ => Or.inl rfl) (fun _ hne => absurd rfl hne)

/-- **Filos-Ratsikas–Kalantzis–Wang (2026) Main Theorem (`k ≥ 2`, ALL `n ≥ 1, m ≥ 0`)**:
For every `k ≥ 2` and every nonnegative additive instance, a complete `((k + 1) / (k + 2))`-`EFkX0`
allocation always exists. -/
theorem exists_complete_efkx_approx
    [Fintype ι] [Nonempty ι] [DecidableEq ι]
    [Fintype γ] [DecidableEq γ]
    [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    {v : ι → γ → R} (hv : NonnegVal v) {k : ℕ} (hk2 : 2 ≤ k) :
    ∃ A : PartialAlloc ι γ,
      A.IsComplete ∧ IsAlphaEFkX0 (bundleVal v) (((k : R) + 1) / ((k : R) + 2)) k A := by
  have hk1 : 1 ≤ k := by omega
  rcases exists_g3pa_plus hv hk1 with hcomp | ⟨D, hD⟩
  · exact hcomp
  · obtain ⟨E, _, _, hE_efkx, hE_nocrit⟩ := aec_eliminate_critical hv hk2 hD
    have hk1_pos : (0 : R) < (k : R) + 1 := by positivity
    have hk2_pos : (0 : R) < (k : R) + 2 := by positivity
    have hα0 : (0 : R) ≤ ((k : R) + 1) / ((k : R) + 2) :=
      div_nonneg (le_of_lt hk1_pos) (le_of_lt hk2_pos)
    have hβ0 : (0 : R) ≤ 1 / ((k : R) + 1) := div_nonneg zero_le_one (le_of_lt hk1_pos)
    have hαβ : (((k : R) + 1) / ((k : R) + 2)) * (1 + 1 / ((k : R) + 1)) ≤ 1 := by
      have h1 : (1 : R) + 1 / ((k : R) + 1) = ((k : R) + 2) / ((k : R) + 1) := by
        field_simp [ne_of_gt hk1_pos]; ring
      rw [h1, div_mul_div_cancel₀ (ne_of_gt hk2_pos), div_self (ne_of_gt hk1_pos)]
    obtain ⟨B, hB_comp, _, hB_efkx, _⟩ :=
      p2fa_isAlphaEFkX0_complete hv hα0 hβ0 hαβ hE_efkx hE_nocrit
    exact ⟨B, hB_comp, hB_efkx⟩

/-- **Filos-Ratsikas–Kalantzis–Wang (2026) Corollary (`k = 2`)**:
For EVERY nonnegative additive instance (`n ≥ 1, m ≥ 0`), a complete `3/4`-`EF2X0` allocation
always exists. -/
theorem exists_complete_three_fourths_EF2X0
    [Fintype ι] [Nonempty ι] [DecidableEq ι]
    [Fintype γ] [DecidableEq γ]
    [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    {v : ι → γ → R} (hv : NonnegVal v) :
    ∃ A : PartialAlloc ι γ,
      A.IsComplete ∧ IsAlphaEFkX0 (bundleVal v) ((3 : R) / 4) 2 A := by
  have h := exists_complete_efkx_approx hv (le_refl 2)
  have hα : (((2 : ℕ) : R) + 1) / (((2 : ℕ) : R) + 2) = (3 : R) / 4 := by norm_num
  rwa [hα] at h

/-- Multigraph additive valuations (Christodoulou–Fiat–Koutsoupias–Sgouritsa 2023 /
Amanatidis–Filos-Ratsikas–Sgouritsa 2024): every good is valued strictly positively by at most
two distinct agents (each good corresponds to an edge between at most two agents). -/
def IsMultigraphVal [Zero R] [LT R] (v : ι → γ → R) : Prop :=
  ∀ g : γ, ∀ i j k : ι, 0 < v i g → 0 < v j g → 0 < v k g → i = j ∨ i = k ∨ j = k

/-- **Amanatidis–Filos-Ratsikas–Sgouritsa (2024/2026) Multigraph Theorem**:
Every multigraph nonnegative additive instance (`n ≥ 1, m ≥ 0`) admits a complete `2/3`-`EFX0`
allocation (proved directly on top of `exists_g3pa_plus` (`k = 1`) + `UCG` + `P2FA`). -/
theorem exists_complete_two_thirds_EFX0_multigraph
    [Fintype ι] [Nonempty ι] [DecidableEq ι]
    [Fintype γ] [DecidableEq γ]
    [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    {v : ι → γ → R} (hv : NonnegVal v) (hmg : IsMultigraphVal v) :
    ∃ A : PartialAlloc ι γ,
      A.IsComplete ∧ IsAlphaEFX0 (bundleVal v) ((2 : R) / 3) A := by
  classical
  have hα_eq : (((1 : ℕ) : R) + 1) / (((1 : ℕ) : R) + 2) = (2 : R) / 3 := by norm_num
  rcases exists_g3pa_plus hv (le_refl 1) with ⟨B, hB_comp, hB_efkx⟩ | ⟨D, hD⟩
  · rw [hα_eq] at hB_efkx
    exact ⟨B, hB_comp, (isAlphaEFkX0_one_iff (bundleVal v) ((2 : R) / 3) B).mp hB_efkx⟩
  · -- Contested `1/2`-critical goods in `D.pool`
    let Mc : Finset γ :=
      D.pool.filter (fun g => ∃ i j : ι, i ≠ j ∧
        ((1 : R) / 2) * bundleVal v i (D.bundle i) < v i g ∧
        ((1 : R) / 2) * bundleVal v j (D.bundle j) < v j g)
    have hMc_sub : Mc ⊆ D.pool := Finset.filter_subset _ _
    obtain ⟨s, hs_unenv⟩ := exists_unenvied_of_envyAcyclic hD.acyc
    have hs_card : (D.bundle s).card = 2 := hD.source_size s hs_unenv
    -- Give all of `Mc` directly to the single source `s`
    let bdl' : ι → Finset γ := Function.update D.bundle s (D.bundle s ∪ Mc)
    have hdisj' : Pairwise (fun a b => Disjoint (bdl' a) (bdl' b)) := by
      intro a b hab
      by_cases has : a = s
      · subst has
        have hbs : b ≠ a := hab.symm
        simp only [bdl', Function.update_self, Function.update_of_ne hbs]
        rw [Finset.disjoint_left]
        intro x hx hxb
        rcases Finset.mem_union.mp hx with hxs | hxMc
        · exact Finset.disjoint_left.mp (D.pairwise_disjoint hab) hxs hxb
        · exact D.not_mem_bundle_of_mem_pool (hMc_sub hxMc) b hxb
      · by_cases hbs : b = s
        · subst hbs
          simp only [bdl', Function.update_self, Function.update_of_ne has]
          rw [Finset.disjoint_right]
          intro x hx hxa
          rcases Finset.mem_union.mp hx with hxs | hxMc
          · exact Finset.disjoint_left.mp (D.pairwise_disjoint hab) hxa hxs
          · exact D.not_mem_bundle_of_mem_pool (hMc_sub hxMc) a hxa
        · simp only [bdl', Function.update_of_ne has, Function.update_of_ne hbs]
          exact D.pairwise_disjoint hab
    let D' : PartialAlloc ι γ := ⟨bdl', hdisj'⟩
    have hD'_ge : ∀ i, bundleVal v i (D.bundle i) ≤ bundleVal v i (D'.bundle i) := by
      intro i
      by_cases his : i = s
      · subst his; exact bundleVal_mono hv i (by change D.bundle i ⊆ bdl' i; simp [bdl'])
      · simp [D', bdl', his]
    have hD'_pool : D'.pool = D.pool \ Mc := by
      ext x
      simp only [PartialAlloc.pool, PartialAlloc.allocated, Finset.mem_sdiff, Finset.mem_univ,
        true_and, Finset.mem_biUnion, not_exists]
      constructor
      · intro hx
        refine ⟨fun a => ?_, fun hxMc => hx s (by change x ∈ bdl' s; simp [bdl', hxMc])⟩
        by_cases has : a = s
        · subst has; intro hxa; exact hx a (by change x ∈ bdl' a; simp [bdl', hxa])
        · intro hxa; exact hx a (by change x ∈ bdl' a; simp [bdl', has, hxa])
      · rintro ⟨hxD, hx_notMc⟩ a hxa
        by_cases has : a = s
        · subst has
          rcases Finset.mem_union.mp (by simpa [D', bdl'] using hxa) with hxs | hxMc
          · exact hxD a hxs
          · exact hx_notMc hxMc
        · exact hxD a (by simpa [D', bdl', has] using hxa)
    -- Key multigraph property: any `g ∈ Mc` valued `> 0` by `i` MUST be `1/2`-critical for `i`!
    have hmg_crit : ∀ i, ∀ g ∈ Mc, 0 < v i g → ((1 : R) / 2) * bundleVal v i (D.bundle i) < v i g := by
      intro i g hg hpos
      obtain ⟨_, a, b, hab, ha_lt, hb_lt⟩ := Finset.mem_filter.mp hg
      have ha_pos : 0 < v a g := lt_of_le_of_lt (mul_nonneg (by norm_num) (bundleVal_nonneg hv a _)) ha_lt
      have hb_pos : 0 < v b g := lt_of_le_of_lt (mul_nonneg (by norm_num) (bundleVal_nonneg hv b _)) hb_lt
      rcases hmg g i a b hpos ha_pos hb_pos with rfl | rfl | heq
      · exact ha_lt
      · exact hb_lt
      · exact absurd heq hab
    have hD_efx : IsAlphaEFX0 (bundleVal v) ((2 : R) / 3) D := by
      have h := hD.isAlphaEFkX0 hv
      rw [hα_eq] at h
      exact (isAlphaEFkX0_one_iff (bundleVal v) ((2 : R) / 3) D).mp h
    have hD'_efx : IsAlphaEFX0 (bundleVal v) ((2 : R) / 3) D' := by
      intro i j h hh
      by_cases hjs : j = s
      · subst hjs
        have hsub : bundleVal v i (D'.bundle j \ {h}) ≤ bundleVal v i (D.bundle j ∪ Mc) := by
          change bundleVal v i (bdl' j \ {h}) ≤ _
          simp only [bdl', Function.update_self]
          exact bundleVal_mono hv i Finset.sdiff_subset
        have hdisj_sMc : Disjoint (D.bundle j) Mc := by
          rw [Finset.disjoint_right]
          intro x hx; exact D.not_mem_bundle_of_mem_pool (hMc_sub hx) j
        have hval_union : bundleVal v i (D.bundle j ∪ Mc) =
            bundleVal v i (D.bundle j) + bundleVal v i Mc :=
          bundleVal_union_of_disjoint v i hdisj_sMc
        have hunenv := (isUnenvied_iff (proxyVal v 1) D j).mp hs_unenv i
        rw [proxyVal_card_ne_one v 1 i (by omega)] at hunenv
        have h32 : (((1 : ℕ) : R) + 2) / (((1 : ℕ) : R) + 1) = (3 : R) / 2 := by norm_num
        rw [h32] at hunenv
        have hbound_union : ((2 : R) / 3) * bundleVal v i (D.bundle j ∪ Mc) ≤ bundleVal v i (D.bundle i) := by
          rw [hval_union]
          rcases hD.size i with hi1 | hi2
          · -- `|D.bundle i| = 1`: `v_i(D_s) ≤ (2/3) v_i(D_i)` and `v_i(Mc) ≤ (2/3) v_i(D_i)`
            rw [proxyVal_card_one v 1 i hi1] at hunenv
            have hMc_val : bundleVal v i Mc ≤ ((2 : R) / 3) * bundleVal v i (D.bundle i) := by
              let Yc := D.pool.filter (fun g => (1 / (((1 : ℕ) : R) + 1)) * bundleVal v i (D.bundle i) < v i g)
              have hhalf_eq : (1 : R) / (((1 : ℕ) : R) + 1) = (1 : R) / 2 := by norm_num
              have hsum_le : bundleVal v i Mc ≤ bundleVal v i Yc := by
                have hMc_eq : bundleVal v i Mc = bundleVal v i (Mc.filter (fun g => 0 < v i g)) := by
                  simp only [bundleVal]
                  symm
                  refine Finset.sum_subset (Finset.filter_subset _ _) ?_
                  intro g hg hnot
                  have hle0 : v i g ≤ 0 := by
                    by_contra hlt; push Not at hlt
                    exact hnot (Finset.mem_filter.mpr ⟨hg, hlt⟩)
                  exact le_antisymm hle0 (hv i g)
                rw [hMc_eq]
                refine bundleVal_mono hv i ?_
                intro g hg
                obtain ⟨hgMc, hpos⟩ := Finset.mem_filter.mp hg
                refine Finset.mem_filter.mpr ⟨hMc_sub hgMc, ?_⟩
                rw [hhalf_eq]
                exact hmg_crit i g hgMc hpos
              have hcrit_le := hD.crit_sum_le hv hi1
              rw [hα_eq] at hcrit_le
              exact le_trans hsum_le hcrit_le
            have hv_nonneg := bundleVal_nonneg hv i (D.bundle i)
            linarith
          · -- `|D.bundle i| = 2`: `v_i(D_s) ≤ v_i(D_i)` and `v_i(Mc) = 0`!
            rw [proxyVal_card_ne_one v 1 i (by omega), h32] at hunenv
            have hMc_zero : bundleVal v i Mc = 0 := by
              simp only [bundleVal]
              refine Finset.sum_eq_zero ?_
              intro g hg
              have hle0 : v i g ≤ 0 := by
                by_contra hpos
                push Not at hpos
                have hcrit := hmg_crit i g hg hpos
                have hnocrit := hD.size_succ_no_crit hi2 (hMc_sub hg)
                have hhalf_eq : (1 : R) / (((1 : ℕ) : R) + 1) = (1 : R) / 2 := by norm_num
                rw [hhalf_eq] at hnocrit
                exact not_lt_of_ge hnocrit hcrit
              exact le_antisymm hle0 (hv i g)
            have hv_nonneg := bundleVal_nonneg hv i (D.bundle i)
            linarith
        exact le_trans (le_trans (mul_le_mul_of_nonneg_left hsub (by norm_num)) hbound_union) (hD'_ge i)
      · have hBj : D'.bundle j = D.bundle j := by simp [D', bdl', hjs]
        rw [hBj] at hh ⊢
        exact le_trans (hD_efx i j h hh) (hD'_ge i)
    -- No contested `1/2`-critical goods remain in `D'.pool`!
    have hD'_unc : ∀ g ∈ D'.pool, ∀ i j : ι,
        ((1 : R) / 2) * bundleVal v i (D'.bundle i) < v i g →
        ((1 : R) / 2) * bundleVal v j (D'.bundle j) < v j g → i = j := by
      intro g hg i j hi hj
      by_contra hij
      rw [hD'_pool] at hg
      obtain ⟨hgD, hg_notMc⟩ := Finset.mem_sdiff.mp hg
      have hiD : ((1 : R) / 2) * bundleVal v i (D.bundle i) < v i g :=
        lt_of_le_of_lt (mul_le_mul_of_nonneg_left (hD'_ge i) (by norm_num)) hi
      have hjD : ((1 : R) / 2) * bundleVal v j (D.bundle j) < v j g :=
        lt_of_le_of_lt (mul_le_mul_of_nonneg_left (hD'_ge j) (by norm_num)) hj
      exact hg_notMc (Finset.mem_filter.mpr ⟨hgD, i, j, hij, hiD, hjD⟩)
    obtain ⟨E, _, _, hE_efx, hE_nocrit⟩ :=
      ucg_eliminate_critical hv (α := (2 : R) / 3) (β := (1 : R) / 2)
        (by norm_num) (by norm_num) (by norm_num) hD'_efx hD'_unc
    obtain ⟨B, hB_comp, _, hB_efx, _⟩ :=
      p2fa_isAlphaEFX0_complete hv (α := (2 : R) / 3) (β := (1 : R) / 2)
        (by norm_num) (by norm_num) (by norm_num) hE_efx hE_nocrit
    exact ⟨B, hB_comp, hB_efx⟩

/-! ### `G3PA+` (`k = 1`) Helpers, Original General-`n` `2/3`-`EFX0` Extensions `(3a)–(3c)`, and `n ≤ 8` -/

/-- The set of source (unenvied) agents in the `G3PA+(k = 1)` modified envy graph `G_r(D)`. -/
noncomputable def g3paSources [Fintype ι] [DecidableEq ι] [Fintype γ] [DecidableEq γ]
    [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    (v : ι → γ → R) (D : PartialAlloc ι γ) : Finset ι := by
  classical
  exact Finset.univ.filter (fun s => IsUnenvied (proxyVal v 1) D s)

/-- The set of contested `1/2`-critical goods in `D.pool` (each `1/2`-critical for at least two
distinct agents). -/
noncomputable def g3paContested [Fintype ι] [DecidableEq ι] [Fintype γ] [DecidableEq γ]
    [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    (v : ι → γ → R) (D : PartialAlloc ι γ) : Finset γ := by
  classical
  exact D.pool.filter (fun g => ∃ i j : ι, i ≠ j ∧
    ((1 : R) / 2) * bundleVal v i (D.bundle i) < v i g ∧
    ((1 : R) / 2) * bundleVal v j (D.bundle j) < v j g)

lemma mem_g3paSources_iff [Fintype ι] [DecidableEq ι] [Fintype γ] [DecidableEq γ]
    [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    {v : ι → γ → R} {D : PartialAlloc ι γ} {s : ι} :
    s ∈ g3paSources v D ↔ IsUnenvied (proxyVal v 1) D s := by
  classical
  simp [g3paSources]

lemma mem_g3paContested_iff [Fintype ι] [DecidableEq ι] [Fintype γ] [DecidableEq γ]
    [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    {v : ι → γ → R} {D : PartialAlloc ι γ} {g : γ} :
    g ∈ g3paContested v D ↔ g ∈ D.pool ∧ ∃ i j : ι, i ≠ j ∧
      ((1 : R) / 2) * bundleVal v i (D.bundle i) < v i g ∧
      ((1 : R) / 2) * bundleVal v j (D.bundle j) < v j g := by
  classical
  simp [g3paContested]

lemma g3paContested_subset_pool [Fintype ι] [DecidableEq ι] [Fintype γ] [DecidableEq γ]
    [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    (v : ι → γ → R) (D : PartialAlloc ι γ) : g3paContested v D ⊆ D.pool := by
  intro g hg
  exact (mem_g3paContested_iff.mp hg).1

lemma g3pa1_isTwoThirdsEFX0 [Fintype ι] [DecidableEq ι] [Fintype γ] [DecidableEq γ]
    [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    {v : ι → γ → R} (hv : NonnegVal v) {D : PartialAlloc ι γ} (hD : G3PAPlusState v 1 D) :
    IsAlphaEFX0 (bundleVal v) ((2 : R) / 3) D := by
  have h := hD.isAlphaEFkX0 hv
  have hα : (((1 : ℕ) : R) + 1) / (((1 : ℕ) : R) + 2) = (2 : R) / 3 := by norm_num
  rw [hα] at h
  exact (isAlphaEFkX0_one_iff (bundleVal v) ((2 : R) / 3) D).mp h

lemma g3pa1_size2_no_crit [Fintype ι] [DecidableEq ι] [Fintype γ] [DecidableEq γ]
    [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    {v : ι → γ → R} {D : PartialAlloc ι γ} (hD : G3PAPlusState v 1 D)
    {i : ι} (hi2 : (D.bundle i).card = 2) {g : γ} (hg : g ∈ D.pool) :
    v i g ≤ ((1 : R) / 2) * bundleVal v i (D.bundle i) := by
  have h := hD.size_succ_no_crit hi2 hg
  have hhalf : (1 : R) / (((1 : ℕ) : R) + 1) = (1 : R) / 2 := by norm_num
  rwa [hhalf] at h

lemma g3pa1_pool_le_bundle [Fintype ι] [DecidableEq ι] [Fintype γ] [DecidableEq γ]
    [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    {v : ι → γ → R} (hv : NonnegVal v) {D : PartialAlloc ι γ} (hD : G3PAPlusState v 1 D)
    (i : ι) {g : γ} (hg : g ∈ D.pool) :
    v i g ≤ bundleVal v i (D.bundle i) := by
  rcases hD.size i with hi1 | hi2
  · have h := hD.pool_bound i g hg
    rwa [proxyVal_card_one v 1 i hi1] at h
  · have h := g3pa1_size2_no_crit hD hi2 hg
    have hv_nn := bundleVal_nonneg hv i (D.bundle i)
    linarith

lemma g3pa1_source_val_size1 [Fintype ι] [DecidableEq ι] [Fintype γ] [DecidableEq γ]
    [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    {v : ι → γ → R} {D : PartialAlloc ι γ} (hD : G3PAPlusState v 1 D)
    {s : ι} (hs : IsUnenvied (proxyVal v 1) D s)
    {i : ι} (hi1 : (D.bundle i).card = 1) :
    bundleVal v i (D.bundle s) ≤ ((2 : R) / 3) * bundleVal v i (D.bundle i) := by
  have hs2 : (D.bundle s).card = 2 := hD.source_size s hs
  have hunenv := (isUnenvied_iff (proxyVal v 1) D s).mp hs i
  rw [proxyVal_card_ne_one v 1 i (by omega), proxyVal_card_one v 1 i hi1] at hunenv
  have h32 : (((1 : ℕ) : R) + 2) / (((1 : ℕ) : R) + 1) = (3 : R) / 2 := by norm_num
  rw [h32] at hunenv
  linarith

lemma g3pa1_source_val_size2 [Fintype ι] [DecidableEq ι] [Fintype γ] [DecidableEq γ]
    [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    {v : ι → γ → R} {D : PartialAlloc ι γ} (hD : G3PAPlusState v 1 D)
    {s : ι} (hs : IsUnenvied (proxyVal v 1) D s)
    {i : ι} (hi2 : (D.bundle i).card = 2) :
    bundleVal v i (D.bundle s) ≤ bundleVal v i (D.bundle i) := by
  have hs2 : (D.bundle s).card = 2 := hD.source_size s hs
  have hunenv := (isUnenvied_iff (proxyVal v 1) D s).mp hs i
  rw [proxyVal_card_ne_one v 1 i (by omega), proxyVal_card_ne_one v 1 i (by omega)] at hunenv
  have h32 : (((1 : ℕ) : R) + 2) / (((1 : ℕ) : R) + 1) = (3 : R) / 2 := by norm_num
  rw [h32] at hunenv
  linarith

lemma g3pa1_size1_pair_pool [Fintype ι] [DecidableEq ι] [Fintype γ] [DecidableEq γ]
    [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    {v : ι → γ → R} {D : PartialAlloc ι γ} (hD : G3PAPlusState v 1 D)
    {i : ι} (hi1 : (D.bundle i).card = 1) {Y : Finset γ} (hY_sub : Y ⊆ D.pool) (hY_card : Y.card = 2) :
    bundleVal v i Y ≤ ((2 : R) / 3) * bundleVal v i (D.bundle i) := by
  have h := hD.step3 i hi1 Y hY_sub hY_card
  rw [proxyVal_card_ne_one v 1 i (by omega), proxyVal_card_one v 1 i hi1] at h
  have h32 : (((1 : ℕ) : R) + 2) / (((1 : ℕ) : R) + 1) = (3 : R) / 2 := by norm_num
  rw [h32] at h
  linarith

lemma g3pa1_size1_pair_src_pool [Fintype ι] [DecidableEq ι] [Fintype γ] [DecidableEq γ]
    [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    {v : ι → γ → R} (hv : NonnegVal v) {D : PartialAlloc ι γ} (hD : G3PAPlusState v 1 D)
    {s i : ι} (hs : IsUnenvied (proxyVal v 1) D s)
    (hreach : Relation.ReflTransGen (Envies (proxyVal v 1) D) s i)
    (hi1 : (D.bundle i).card = 1)
    {Y : Finset γ} (hY_sub : Y ⊆ D.bundle s ∪ D.pool) (hY_card : Y.card ≤ 2) :
    bundleVal v i Y ≤ ((2 : R) / 3) * bundleVal v i (D.bundle i) := by
  have hs2 : (D.bundle s).card = 2 := hD.source_size s hs
  have hU_card : 2 ≤ (D.bundle s ∪ D.pool).card := by
    calc 2 = (D.bundle s).card := hs2.symm
      _ ≤ (D.bundle s ∪ D.pool).card := Finset.card_le_card Finset.subset_union_left
  obtain ⟨Z, hZ_sub, hZ_card⟩ := Finset.exists_subset_card_eq (show 2 - Y.card ≤ ((D.bundle s ∪ D.pool) \ Y).card by
    rw [Finset.card_sdiff_of_subset hY_sub]; omega)
  have hdisj : Disjoint Y Z := Finset.disjoint_sdiff.mono_right hZ_sub
  let Y' := Y ∪ Z
  have hY'_sub : Y' ⊆ D.bundle s ∪ D.pool :=
    Finset.union_subset hY_sub (hZ_sub.trans Finset.sdiff_subset)
  have hY'_card : Y'.card = 2 := by rw [Finset.card_union_of_disjoint hdisj, hZ_card]; omega
  have hpr := hD.prpa s hs i hreach Y' hY'_sub hY'_card
  rw [proxyVal_card_ne_one v 1 i (by omega), proxyVal_card_one v 1 i hi1] at hpr
  have h32 : (((1 : ℕ) : R) + 2) / (((1 : ℕ) : R) + 1) = (3 : R) / 2 := by norm_num
  rw [h32] at hpr
  have hmono : bundleVal v i Y ≤ bundleVal v i Y' := bundleVal_mono hv i Finset.subset_union_left
  linarith

lemma g3pa1_size2_pair_src_pool [Fintype ι] [DecidableEq ι] [Fintype γ] [DecidableEq γ]
    [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    {v : ι → γ → R} (hv : NonnegVal v) {D : PartialAlloc ι γ} (hD : G3PAPlusState v 1 D)
    {s i : ι} (hs : IsUnenvied (proxyVal v 1) D s)
    (hreach : Relation.ReflTransGen (Envies (proxyVal v 1) D) s i)
    (hi2 : (D.bundle i).card = 2)
    {Y : Finset γ} (hY_sub : Y ⊆ D.bundle s ∪ D.pool) (hY_card : Y.card ≤ 2) :
    bundleVal v i Y ≤ bundleVal v i (D.bundle i) := by
  have hs2 : (D.bundle s).card = 2 := hD.source_size s hs
  have hU_card : 2 ≤ (D.bundle s ∪ D.pool).card := by
    calc 2 = (D.bundle s).card := hs2.symm
      _ ≤ (D.bundle s ∪ D.pool).card := Finset.card_le_card Finset.subset_union_left
  obtain ⟨Z, hZ_sub, hZ_card⟩ := Finset.exists_subset_card_eq (show 2 - Y.card ≤ ((D.bundle s ∪ D.pool) \ Y).card by
    rw [Finset.card_sdiff_of_subset hY_sub]; omega)
  have hdisj : Disjoint Y Z := Finset.disjoint_sdiff.mono_right hZ_sub
  let Y' := Y ∪ Z
  have hY'_sub : Y' ⊆ D.bundle s ∪ D.pool :=
    Finset.union_subset hY_sub (hZ_sub.trans Finset.sdiff_subset)
  have hY'_card : Y'.card = 2 := by rw [Finset.card_union_of_disjoint hdisj, hZ_card]; omega
  have hpr := hD.prpa s hs i hreach Y' hY'_sub hY'_card
  rw [proxyVal_card_ne_one v 1 i (by omega), proxyVal_card_ne_one v 1 i (by omega)] at hpr
  have h32 : (((1 : ℕ) : R) + 2) / (((1 : ℕ) : R) + 1) = (3 : R) / 2 := by norm_num
  rw [h32] at hpr
  have hmono : bundleVal v i Y ≤ bundleVal v i Y' := bundleVal_mono hv i Finset.subset_union_left
  linarith

lemma g3pa1_size1_good_le [Fintype ι] [Nonempty ι] [DecidableEq ι] [Fintype γ] [DecidableEq γ]
    [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    {v : ι → γ → R} (hv : NonnegVal v) {D : PartialAlloc ι γ} (hD : G3PAPlusState v 1 D)
    {i : ι} (hi1 : (D.bundle i).card = 1) {g : γ} (hg : g ∈ D.pool) :
    v i g ≤ ((2 : R) / 3) * bundleVal v i (D.bundle i) := by
  obtain ⟨s, hs, hreach⟩ := exists_unenvied_reaching_of_envyAcyclic hD.acyc i
  have h := g3pa1_size1_pair_src_pool hv hD hs hreach hi1 (Y := {g})
    (Finset.singleton_subset_iff.mpr (Finset.mem_union_right _ hg)) (by simp)
  simpa [bundleVal_singleton] using h

lemma g3pa1_add_one_to_source_efx [Fintype ι] [Nonempty ι] [DecidableEq ι]
    [Fintype γ] [DecidableEq γ]
    [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    {v : ι → γ → R} (hv : NonnegVal v) {D : PartialAlloc ι γ} (hD : G3PAPlusState v 1 D)
    {s : ι} (hs : IsUnenvied (proxyVal v 1) D s)
    {g : γ} (hg : g ∈ D.pool) (i : ι) :
    ((2 : R) / 3) * bundleVal v i (insert g (D.bundle s)) ≤ bundleVal v i (D.bundle i) := by
  have hg_not : g ∉ D.bundle s := D.not_mem_bundle_of_mem_pool hg s
  rw [bundleVal_insert v i hg_not]
  have hv_nn := bundleVal_nonneg hv i (D.bundle i)
  rcases hD.size i with hi1 | hi2
  · have h1 := g3pa1_source_val_size1 hD hs hi1
    have h2 := g3pa1_size1_good_le hv hD hi1 hg
    linarith
  · have h1 := g3pa1_source_val_size2 hD hs hi2
    have h2 := g3pa1_size2_no_crit hD hi2 hg
    linarith

lemma g3pa1_dump_pair_to_source_efx [Fintype ι] [Nonempty ι] [DecidableEq ι]
    [Fintype γ] [DecidableEq γ]
    [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    {v : ι → γ → R} (hv : NonnegVal v) {D : PartialAlloc ι γ} (hD : G3PAPlusState v 1 D)
    {s : ι} (hs : IsUnenvied (proxyVal v 1) D s)
    {Y : Finset γ} (hY_sub : Y ⊆ D.pool) (hY_card : Y.card = 2)
    (i : ι) (hreach_if_size2 : (D.bundle i).card = 2 → Relation.ReflTransGen (Envies (proxyVal v 1) D) s i)
    {h : γ} (hh : h ∈ D.bundle s ∪ Y) :
    ((2 : R) / 3) * bundleVal v i ((D.bundle s ∪ Y) \ {h}) ≤ bundleVal v i (D.bundle i) := by
  have hdisj : Disjoint (D.bundle s) Y := by
    rw [Finset.disjoint_right]; intro x hx; exact D.not_mem_bundle_of_mem_pool (hY_sub hx) s
  have hv_nn := bundleVal_nonneg hv i (D.bundle i)
  rcases hD.size i with hi1 | hi2
  · have hsub : bundleVal v i ((D.bundle s ∪ Y) \ {h}) ≤ bundleVal v i (D.bundle s ∪ Y) :=
      bundleVal_mono hv i Finset.sdiff_subset
    rw [bundleVal_union_of_disjoint v i hdisj] at hsub
    have h1 := g3pa1_source_val_size1 hD hs hi1
    have h2 := g3pa1_size1_pair_pool hD hi1 hY_sub hY_card
    linarith
  · have hreach := hreach_if_size2 hi2
    have hs2 : (D.bundle s).card = 2 := hD.source_size s hs
    have hU_card : (D.bundle s ∪ Y).card = 4 := by
      rw [Finset.card_union_of_disjoint hdisj, hs2, hY_card]
    have hrem_card : ((D.bundle s ∪ Y) \ {h}).card = 3 := by
      rw [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr hh), Finset.card_singleton, hU_card]
    have hYh_ne : (Y.erase h).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hemp
      have hle : Y.card ≤ 1 := by
        by_cases hmem : h ∈ Y
        · have := Finset.card_erase_add_one hmem; rw [hemp, Finset.card_empty] at this; omega
        · rw [Finset.erase_eq_of_notMem hmem] at hemp; rw [hemp]; simp
      omega
    obtain ⟨z, hz⟩ := hYh_ne
    have hz_ne_h : z ≠ h := (Finset.mem_erase.mp hz).1
    have hz_Y : z ∈ Y := (Finset.mem_erase.mp hz).2
    have hz_rem : z ∈ (D.bundle s ∪ Y) \ {h} :=
      Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ hz_Y, by simp [hz_ne_h]⟩
    let P := ((D.bundle s ∪ Y) \ {h}).erase z
    have hP_sub : P ⊆ D.bundle s ∪ D.pool := by
      intro x hx
      have hx' := Finset.sdiff_subset (Finset.mem_of_mem_erase hx)
      rcases Finset.mem_union.mp hx' with hxs | hxY
      · exact Finset.mem_union_left _ hxs
      · exact Finset.mem_union_right _ (hY_sub hxY)
    have hP_card : P.card = 2 := by
      have := Finset.card_erase_add_one hz_rem
      change (((D.bundle s ∪ Y) \ {h}).erase z).card = 2
      omega
    have hsplit : bundleVal v i ((D.bundle s ∪ Y) \ {h}) = v i z + bundleVal v i P := by
      simp only [bundleVal, P]; exact (Finset.add_sum_erase _ _ hz_rem).symm
    have hP_le := g3pa1_size2_pair_src_pool hv hD hs hreach hi2 hP_sub (le_of_eq hP_card)
    have hz_le := g3pa1_size2_no_crit hD hi2 (hY_sub hz_Y)
    linarith

lemma g3pa1_unique_source_reaches [Fintype ι] [Nonempty ι] [DecidableEq ι]
    [Fintype γ] [DecidableEq γ]
    [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    {v : ι → γ → R} {D : PartialAlloc ι γ} (hD : G3PAPlusState v 1 D)
    {s : ι} (huniq : ∀ s', IsUnenvied (proxyVal v 1) D s' → s' = s) (i : ι) :
    Relation.ReflTransGen (Envies (proxyVal v 1) D) s i := by
  obtain ⟨s', hs', hreach⟩ := exists_unenvied_reaching_of_envyAcyclic hD.acyc i
  rwa [huniq s' hs'] at hreach

/-- Master completion helper after contested `1/2`-critical goods have been eliminated:
runs `UCG` (`α = 2/3, β = 1/2`) followed by `P2FA` to produce a complete `2/3`-`EFX0` allocation. -/
lemma g3pa1_complete_of_no_contested [Fintype ι] [Nonempty ι] [DecidableEq ι]
    [Fintype γ] [DecidableEq γ]
    [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    {v : ι → γ → R} (hv : NonnegVal v) {D D' : PartialAlloc ι γ}
    (hpool_sub : D'.pool ⊆ D.pool \ g3paContested v D)
    (hge : ∀ i, bundleVal v i (D.bundle i) ≤ bundleVal v i (D'.bundle i))
    (hEFX : IsAlphaEFX0 (bundleVal v) ((2 : R) / 3) D') :
    ∃ B : PartialAlloc ι γ, B.IsComplete ∧ IsAlphaEFX0 (bundleVal v) ((2 : R) / 3) B := by
  have hUnc : ∀ g ∈ D'.pool, ∀ i j : ι,
      ((1 : R) / 2) * bundleVal v i (D'.bundle i) < v i g →
      ((1 : R) / 2) * bundleVal v j (D'.bundle j) < v j g → i = j := by
    intro g hg i j hi hj
    by_contra hij
    obtain ⟨hgD, hg_notMc⟩ := Finset.mem_sdiff.mp (hpool_sub hg)
    have hiD : ((1 : R) / 2) * bundleVal v i (D.bundle i) < v i g :=
      lt_of_le_of_lt (mul_le_mul_of_nonneg_left (hge i) (by norm_num)) hi
    have hjD : ((1 : R) / 2) * bundleVal v j (D.bundle j) < v j g :=
      lt_of_le_of_lt (mul_le_mul_of_nonneg_left (hge j) (by norm_num)) hj
    exact hg_notMc (mem_g3paContested_iff.mpr ⟨hgD, i, j, hij, hiD, hjD⟩)
  obtain ⟨E, _, _, hE_efx, hE_nocrit⟩ :=
    ucg_eliminate_critical hv (α := (2 : R) / 3) (β := (1 : R) / 2)
      (by norm_num) (by norm_num) (by norm_num) hEFX hUnc
  obtain ⟨B, hB_comp, _, hB_efx, _⟩ :=
    p2fa_isAlphaEFX0_complete hv (α := (2 : R) / 3) (β := (1 : R) / 2)
      (by norm_num) (by norm_num) (by norm_num) hE_efx hE_nocrit
  exact ⟨B, hB_comp, hB_efx⟩

lemma g3pa1_size1_crit_unique [Fintype ι] [DecidableEq ι] [Fintype γ] [DecidableEq γ]
    [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    {v : ι → γ → R} (hv : NonnegVal v) {D : PartialAlloc ι γ} (hD : G3PAPlusState v 1 D)
    {i : ι} (hi1 : (D.bundle i).card = 1) {g₁ g₂ : γ}
    (hg₁ : g₁ ∈ D.pool) (hg₂ : g₂ ∈ D.pool)
    (h1 : ((1 : R) / 2) * bundleVal v i (D.bundle i) < v i g₁)
    (h2 : ((1 : R) / 2) * bundleVal v i (D.bundle i) < v i g₂) :
    g₁ = g₂ := by
  have hle := hD.crit_card_le hv hi1
  have hhalf : (1 : R) / (((1 : ℕ) : R) + 1) = (1 : R) / 2 := by norm_num
  let Yc := D.pool.filter (fun g => (1 / (((1 : ℕ) : R) + 1)) * bundleVal v i (D.bundle i) < v i g)
  have hm1 : g₁ ∈ Yc := Finset.mem_filter.mpr ⟨hg₁, by rwa [hhalf]⟩
  have hm2 : g₂ ∈ Yc := Finset.mem_filter.mpr ⟨hg₂, by rwa [hhalf]⟩
  exact Finset.card_le_one.mp hle g₁ hm1 g₂ hm2

lemma g3pa1_contested_card_le_size1 [Fintype ι] [DecidableEq ι] [Fintype γ] [DecidableEq γ]
    [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    {v : ι → γ → R} (hv : NonnegVal v) {D : PartialAlloc ι γ} (hD : G3PAPlusState v 1 D) :
    2 * (g3paContested v D).card ≤ (Finset.univ.filter (fun i => (D.bundle i).card = 1)).card := by
  classical
  let Size1 : Finset ι := Finset.univ.filter (fun i => (D.bundle i).card = 1)
  let fiber : γ → Finset ι :=
    fun g => Size1.filter (fun i => ((1 : R) / 2) * bundleVal v i (D.bundle i) < v i g)
  have hfib_ge2 : ∀ g ∈ g3paContested v D, 2 ≤ (fiber g).card := by
    intro g hg
    obtain ⟨hgD, a, b, hab, ha_lt, hb_lt⟩ := mem_g3paContested_iff.mp hg
    have ha1 : (D.bundle a).card = 1 := by
      rcases hD.size a with h1 | h2
      · exact h1
      · exact absurd ha_lt (not_lt_of_ge (g3pa1_size2_no_crit hD h2 hgD))
    have hb1 : (D.bundle b).card = 1 := by
      rcases hD.size b with h1 | h2
      · exact h1
      · exact absurd hb_lt (not_lt_of_ge (g3pa1_size2_no_crit hD h2 hgD))
    have ha_mem : a ∈ fiber g := Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ a, ha1⟩, ha_lt⟩
    have hb_mem : b ∈ fiber g := Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ b, hb1⟩, hb_lt⟩
    have hsub : ({a, b} : Finset ι) ⊆ fiber g := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hxb
      · exact ha_mem
      · rwa [Finset.mem_singleton.mp hxb]
    calc
      2 = ({a, b} : Finset ι).card := (Finset.card_pair hab).symm
      _ ≤ (fiber g).card := Finset.card_le_card hsub
  have hfib_disj : Set.PairwiseDisjoint (↑(g3paContested v D) : Set γ) fiber := by
    intro g₁ hg₁ g₂ hg₂ hne
    change Disjoint (fiber g₁) (fiber g₂)
    rw [Finset.disjoint_left]
    intro i hi₁ hi₂
    have hi1 : (D.bundle i).card = 1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hi₁).1).2
    have h1 := (Finset.mem_filter.mp hi₁).2
    have h2 := (Finset.mem_filter.mp hi₂).2
    exact hne (g3pa1_size1_crit_unique hv hD hi1
      (g3paContested_subset_pool v D hg₁) (g3paContested_subset_pool v D hg₂) h1 h2)
  have hbiU_sub : (g3paContested v D).biUnion fiber ⊆ Size1 := by
    intro i hi
    obtain ⟨g, _, hgi⟩ := Finset.mem_biUnion.mp hi
    exact (Finset.mem_filter.mp hgi).1
  calc
    2 * (g3paContested v D).card = ∑ _g ∈ g3paContested v D, 2 := by
      rw [Finset.sum_const, smul_eq_mul, mul_comm]
    _ ≤ ∑ g ∈ g3paContested v D, (fiber g).card := Finset.sum_le_sum hfib_ge2
    _ = ((g3paContested v D).biUnion fiber).card := (Finset.card_biUnion hfib_disj).symm
    _ ≤ Size1.card := Finset.card_le_card hbiU_sub

/-- **Case 1 (All `n`)**: If the number of contested `1/2`-critical goods is at most the number of
sources in `G_r(D)`, injecting `M_c` one-to-one into sources produces a complete `2/3`-`EFX0`
allocation. -/
theorem g3pa_complete_of_contested_le_sources
    [Fintype ι] [Nonempty ι] [DecidableEq ι]
    [Fintype γ] [DecidableEq γ]
    [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    {v : ι → γ → R} (hv : NonnegVal v) {D : PartialAlloc ι γ} (hD : G3PAPlusState v 1 D)
    (hle : (g3paContested v D).card ≤ (g3paSources v D).card) :
    ∃ B : PartialAlloc ι γ, B.IsComplete ∧ IsAlphaEFX0 (bundleVal v) ((2 : R) / 3) B := by
  classical
  let Mc := g3paContested v D
  let Src := g3paSources v D
  obtain ⟨Src', hSrc'_sub, hSrc'_card⟩ := Finset.exists_subset_card_eq hle
  let e : {s // s ∈ Src'} ≃ {g // g ∈ Mc} := Fintype.equivOfCardEq (by simp [hSrc'_card, Mc])
  let bdl' : ι → Finset γ := fun i =>
    if hi : i ∈ Src' then insert (e ⟨i, hi⟩).1 (D.bundle i) else D.bundle i
  have hdisj' : Pairwise (fun a b => Disjoint (bdl' a) (bdl' b)) := by
    intro a b hab
    rw [Finset.disjoint_left]
    intro x hxa hxb
    by_cases ha : a ∈ Src' <;> by_cases hb : b ∈ Src'
    · simp only [bdl', ha, hb, ↓reduceDIte, Finset.mem_insert] at hxa hxb
      rcases hxa with rfl | hxa' <;> rcases hxb with heq | hxb'
      · have hsub : (⟨a, ha⟩ : {s // s ∈ Src'}) = ⟨b, hb⟩ := e.injective (Subtype.ext heq)
        exact hab (congrArg Subtype.val hsub)
      · exact D.not_mem_bundle_of_mem_pool (g3paContested_subset_pool v D (e ⟨a, ha⟩).2) b hxb'
      · exact D.not_mem_bundle_of_mem_pool (g3paContested_subset_pool v D (e ⟨b, hb⟩).2) a (heq ▸ hxa')
      · exact Finset.disjoint_left.mp (D.pairwise_disjoint hab) hxa' hxb'
    · simp only [bdl', ha, hb, ↓reduceDIte, Finset.mem_insert] at hxa hxb
      rcases hxa with rfl | hxa'
      · exact D.not_mem_bundle_of_mem_pool (g3paContested_subset_pool v D (e ⟨a, ha⟩).2) b hxb
      · exact Finset.disjoint_left.mp (D.pairwise_disjoint hab) hxa' hxb
    · simp only [bdl', ha, hb, ↓reduceDIte, Finset.mem_insert] at hxa hxb
      rcases hxb with rfl | hxb'
      · exact D.not_mem_bundle_of_mem_pool (g3paContested_subset_pool v D (e ⟨b, hb⟩).2) a hxa
      · exact Finset.disjoint_left.mp (D.pairwise_disjoint hab) hxa hxb'
    · simp only [bdl', ha, hb, ↓reduceDIte] at hxa hxb
      exact Finset.disjoint_left.mp (D.pairwise_disjoint hab) hxa hxb
  let D' : PartialAlloc ι γ := ⟨bdl', hdisj'⟩
  have hge : ∀ i, bundleVal v i (D.bundle i) ≤ bundleVal v i (D'.bundle i) := by
    intro i
    by_cases hi : i ∈ Src'
    · exact bundleVal_mono hv i (by change D.bundle i ⊆ bdl' i; simp [bdl', hi])
    · change bundleVal v i (D.bundle i) ≤ bundleVal v i (bdl' i); simp [bdl', hi]
  have hpool_sub : D'.pool ⊆ D.pool \ Mc := by
    intro g hg
    obtain ⟨_, hnot_alloc⟩ := Finset.mem_sdiff.mp hg
    have hgD : g ∈ D.pool := by
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ g, fun halloc => hnot_alloc ?_⟩
      obtain ⟨i, _, hgi⟩ := Finset.mem_biUnion.mp halloc
      refine Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, ?_⟩
      change g ∈ bdl' i
      by_cases hi : i ∈ Src'
      · simp [bdl', hi, hgi]
      · simp [bdl', hi, hgi]
    refine Finset.mem_sdiff.mpr ⟨hgD, fun hgMc => hnot_alloc ?_⟩
    let s_sub := e.symm ⟨g, hgMc⟩
    refine Finset.mem_biUnion.mpr ⟨s_sub.1, Finset.mem_univ _, ?_⟩
    change g ∈ bdl' s_sub.1
    simp only [bdl', s_sub.2, ↓reduceDIte, Finset.mem_insert]
    left
    exact (congrArg Subtype.val (e.apply_symm_apply ⟨g, hgMc⟩)).symm
  have hD'_efx : IsAlphaEFX0 (bundleVal v) ((2 : R) / 3) D' := by
    intro i j h hh
    by_cases hj : j ∈ Src'
    · have hBj : D'.bundle j = insert (e ⟨j, hj⟩).1 (D.bundle j) := by
        change bdl' j = _; simp [bdl', hj]
      rw [hBj]
      have hsub := bundleVal_mono hv i (Finset.sdiff_subset : insert (e ⟨j, hj⟩).1 (D.bundle j) \ {h} ⊆ _)
      have h1 := g3pa1_add_one_to_source_efx hv hD (mem_g3paSources_iff.mp (hSrc'_sub hj))
        (g3paContested_subset_pool v D (e ⟨j, hj⟩).2) i
      exact le_trans (le_trans (mul_le_mul_of_nonneg_left hsub (by norm_num)) h1) (hge i)
    · have hBj : D'.bundle j = D.bundle j := by change bdl' j = _; simp [bdl', hj]
      rw [hBj] at hh ⊢
      exact le_trans (g3pa1_isTwoThirdsEFX0 hv hD i j h hh) (hge i)
  exact g3pa1_complete_of_no_contested hv hpool_sub hge hD'_efx

/-- **Case 2 (All `n`)**: Unique source `s` and `|M_c| = 2`: giving both goods of `M_c` to `s`
eliminates all contested critical goods and yields a complete `2/3`-`EFX0` allocation. -/
theorem g3pa_complete_of_unique_source_two_contested
    [Fintype ι] [Nonempty ι] [DecidableEq ι]
    [Fintype γ] [DecidableEq γ]
    [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    {v : ι → γ → R} (hv : NonnegVal v) {D : PartialAlloc ι γ} (hD : G3PAPlusState v 1 D)
    {s : ι} (hs : IsUnenvied (proxyVal v 1) D s)
    (huniq : ∀ s', IsUnenvied (proxyVal v 1) D s' → s' = s)
    (hmc : (g3paContested v D).card = 2) :
    ∃ B : PartialAlloc ι γ, B.IsComplete ∧ IsAlphaEFX0 (bundleVal v) ((2 : R) / 3) B := by
  classical
  let Mc := g3paContested v D
  have hMc_sub : Mc ⊆ D.pool := g3paContested_subset_pool v D
  let bdl' : ι → Finset γ := Function.update D.bundle s (D.bundle s ∪ Mc)
  have hdisj' : Pairwise (fun a b => Disjoint (bdl' a) (bdl' b)) := by
    intro a b hab
    by_cases has : a = s
    · subst has
      simp only [bdl', Function.update_self, Function.update_of_ne hab.symm]
      rw [Finset.disjoint_left]; intro x hx hxb
      rcases Finset.mem_union.mp hx with hxs | hxMc
      · exact Finset.disjoint_left.mp (D.pairwise_disjoint hab) hxs hxb
      · exact D.not_mem_bundle_of_mem_pool (hMc_sub hxMc) b hxb
    · by_cases hbs : b = s
      · subst hbs
        simp only [bdl', Function.update_self, Function.update_of_ne has]
        rw [Finset.disjoint_right]; intro x hx hxa
        rcases Finset.mem_union.mp hx with hxs | hxMc
        · exact Finset.disjoint_left.mp (D.pairwise_disjoint hab) hxa hxs
        · exact D.not_mem_bundle_of_mem_pool (hMc_sub hxMc) a hxa
      · simp only [bdl', Function.update_of_ne has, Function.update_of_ne hbs]
        exact D.pairwise_disjoint hab
  let D' : PartialAlloc ι γ := ⟨bdl', hdisj'⟩
  have hge : ∀ i, bundleVal v i (D.bundle i) ≤ bundleVal v i (D'.bundle i) := by
    intro i
    by_cases his : i = s
    · subst his; exact bundleVal_mono hv i (by change D.bundle i ⊆ bdl' i; simp [bdl'])
    · simp [D', bdl', his]
  have hpool_sub : D'.pool ⊆ D.pool \ Mc := by
    intro g hg
    obtain ⟨_, hnot_alloc⟩ := Finset.mem_sdiff.mp hg
    have hgD : g ∈ D.pool := by
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ g, fun halloc => hnot_alloc ?_⟩
      obtain ⟨i, _, hgi⟩ := Finset.mem_biUnion.mp halloc
      refine Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, ?_⟩
      by_cases his : i = s
      · subst his; change g ∈ bdl' i; simp [bdl', hgi]
      · change g ∈ bdl' i; simp [bdl', his, hgi]
    exact Finset.mem_sdiff.mpr ⟨hgD, fun hgMc => hnot_alloc
      (Finset.mem_biUnion.mpr ⟨s, Finset.mem_univ s, by change g ∈ bdl' s; simp [bdl', hgMc]⟩)⟩
  have hD'_efx : IsAlphaEFX0 (bundleVal v) ((2 : R) / 3) D' := by
    intro i j h hh
    by_cases hjs : j = s
    · subst hjs
      have hBj : D'.bundle j = D.bundle j ∪ Mc := by simp [D', bdl']
      rw [hBj] at hh ⊢
      exact le_trans (g3pa1_dump_pair_to_source_efx hv hD hs hMc_sub hmc i
        (fun _ => g3pa1_unique_source_reaches hD huniq i) hh) (hge i)
    · have hBj : D'.bundle j = D.bundle j := by simp [D', bdl', hjs]
      rw [hBj] at hh ⊢
      exact le_trans (g3pa1_isTwoThirdsEFX0 hv hD i j h hh) (hge i)
  exact g3pa1_complete_of_no_contested hv hpool_sub hge hD'_efx

/-- **Original Theorem (3a) — Pure-Singleton High-Contention `2/3`-`EFX0` (All `n`)**:
If `s` is the unique source of `G_r(D)`, every `i ≠ s` has `(D.bundle i).card = 1`, `|M_c| ≤ 6`,
and either `|M_c| ≤ 3` or every `i ≠ s` has a `1/2`-critical good in `M_c`, then giving ALL of
`M_c` directly to `s` eliminates all contested critical goods and produces a complete `2/3`-`EFX0`
allocation (covering up to `n = 13, n_s = 1, m_c = 6`, and in particular FKW26 Case 4). -/
theorem g3pa_complete_of_unique_source_pure_singleton
    [Fintype ι] [Nonempty ι] [DecidableEq ι]
    [Fintype γ] [DecidableEq γ]
    [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    {v : ι → γ → R} (hv : NonnegVal v) {D : PartialAlloc ι γ} (hD : G3PAPlusState v 1 D)
    {s : ι} (hs : IsUnenvied (proxyVal v 1) D s)
    (huniq : ∀ s', IsUnenvied (proxyVal v 1) D s' → s' = s)
    (hsingle : ∀ i, i ≠ s → (D.bundle i).card = 1)
    (hmc_le6 : (g3paContested v D).card ≤ 6)
    (hregime : (g3paContested v D).card ≤ 3 ∨
      ∀ i, i ≠ s → ∃ g ∈ g3paContested v D, ((1 : R) / 2) * bundleVal v i (D.bundle i) < v i g) :
    ∃ B : PartialAlloc ι γ, B.IsComplete ∧ IsAlphaEFX0 (bundleVal v) ((2 : R) / 3) B := by
  classical
  let Mc := g3paContested v D
  have hMc_sub : Mc ⊆ D.pool := g3paContested_subset_pool v D
  have hdisj_sMc : Disjoint (D.bundle s) Mc := by
    rw [Finset.disjoint_right]; intro x hx; exact D.not_mem_bundle_of_mem_pool (hMc_sub hx) s
  let bdl' : ι → Finset γ := Function.update D.bundle s (D.bundle s ∪ Mc)
  have hdisj' : Pairwise (fun a b => Disjoint (bdl' a) (bdl' b)) := by
    intro a b hab
    by_cases has : a = s
    · subst has
      simp only [bdl', Function.update_self, Function.update_of_ne hab.symm]
      rw [Finset.disjoint_left]; intro x hx hxb
      rcases Finset.mem_union.mp hx with hxs | hxMc
      · exact Finset.disjoint_left.mp (D.pairwise_disjoint hab) hxs hxb
      · exact D.not_mem_bundle_of_mem_pool (hMc_sub hxMc) b hxb
    · by_cases hbs : b = s
      · subst hbs
        simp only [bdl', Function.update_self, Function.update_of_ne has]
        rw [Finset.disjoint_right]; intro x hx hxa
        rcases Finset.mem_union.mp hx with hxs | hxMc
        · exact Finset.disjoint_left.mp (D.pairwise_disjoint hab) hxa hxs
        · exact D.not_mem_bundle_of_mem_pool (hMc_sub hxMc) a hxa
      · simp only [bdl', Function.update_of_ne has, Function.update_of_ne hbs]
        exact D.pairwise_disjoint hab
  let D' : PartialAlloc ι γ := ⟨bdl', hdisj'⟩
  have hge : ∀ i, bundleVal v i (D.bundle i) ≤ bundleVal v i (D'.bundle i) := by
    intro i
    by_cases his : i = s
    · subst his; exact bundleVal_mono hv i (by change D.bundle i ⊆ bdl' i; simp [bdl'])
    · simp [D', bdl', his]
  have hpool_sub : D'.pool ⊆ D.pool \ Mc := by
    intro g hg
    obtain ⟨_, hnot_alloc⟩ := Finset.mem_sdiff.mp hg
    have hgD : g ∈ D.pool := by
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ g, fun halloc => hnot_alloc ?_⟩
      obtain ⟨i, _, hgi⟩ := Finset.mem_biUnion.mp halloc
      refine Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, ?_⟩
      by_cases his : i = s
      · subst his; change g ∈ bdl' i; simp [bdl', hgi]
      · change g ∈ bdl' i; simp [bdl', his, hgi]
    exact Finset.mem_sdiff.mpr ⟨hgD, fun hgMc => hnot_alloc
      (Finset.mem_biUnion.mpr ⟨s, Finset.mem_univ s, by change g ∈ bdl' s; simp [bdl', hgMc]⟩)⟩
  have hD'_efx : IsAlphaEFX0 (bundleVal v) ((2 : R) / 3) D' := by
    intro i j h hh
    by_cases hjs : j = s
    · subst hjs
      by_cases his : i = j
      · subst his
        have hsub := bundleVal_mono hv i (Finset.sdiff_subset : D'.bundle i \ {h} ⊆ D'.bundle i)
        have hv_nn := bundleVal_nonneg hv i (D'.bundle i)
        linarith
      · have hi1 : (D.bundle i).card = 1 := hsingle i his
        have hreach := g3pa1_unique_source_reaches hD huniq i
        have hBj : D'.bundle j = D.bundle j ∪ Mc := by simp [D', bdl']
        rw [hBj] at hh ⊢
        have hrem_sub : (D.bundle j ∪ Mc) \ {h} ⊆ D.bundle j ∪ D.pool := by
          intro x hx
          rcases Finset.mem_union.mp (Finset.sdiff_subset hx) with hxs | hxMc
          · exact Finset.mem_union_left _ hxs
          · exact Finset.mem_union_right _ (hMc_sub hxMc)
        have hDi_eq : D'.bundle i = D.bundle i := by simp [D', bdl', his]
        rw [hDi_eq]
        have hs2 : (D.bundle j).card = 2 := hD.source_size j hs
        have hU_card : (D.bundle j ∪ Mc).card = 2 + Mc.card := by
          rw [Finset.card_union_of_disjoint hdisj_sMc, hs2]
        have hrem_card : ((D.bundle j ∪ Mc) \ {h}).card = 1 + Mc.card := by
          rw [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr hh), Finset.card_singleton, hU_card]
          omega
        have hv_nn := bundleVal_nonneg hv i (D.bundle i)
        rcases hregime with hle3 | hall_crit
        · -- `|Mc| ≤ 3`: `rem` has `≤ 4` elements, split into `≤ 2` + `≤ 2`, each `≤ (2/3) v_i(D_i)`!
          let rem := (D.bundle j ∪ Mc) \ {h}
          have hMc_le3 : Mc.card ≤ 3 := hle3
          have hrem_le4 : rem.card ≤ 4 := by change ((D.bundle j ∪ Mc) \ {h}).card ≤ 4; omega
          by_cases hle2 : rem.card ≤ 2
          · have h1 := g3pa1_size1_pair_src_pool hv hD hs hreach hi1 hrem_sub hle2
            linarith
          · obtain ⟨P, hP_sub, hP_card⟩ := Finset.exists_subset_card_eq (show 2 ≤ rem.card by omega)
            let Q := rem \ P
            have hQ_card : Q.card ≤ 2 := by rw [Finset.card_sdiff_of_subset hP_sub]; omega
            have hdisj_PQ : Disjoint P Q := Finset.disjoint_sdiff
            have hunion_PQ : P ∪ Q = rem := Finset.union_sdiff_of_subset hP_sub
            have hsum_eq : bundleVal v i rem = bundleVal v i P + bundleVal v i Q := by
              rw [← hunion_PQ, bundleVal_union_of_disjoint v i hdisj_PQ]
            have hP_le := g3pa1_size1_pair_src_pool hv hD hs hreach hi1 (hP_sub.trans hrem_sub) (le_of_eq hP_card)
            have hQ_le := g3pa1_size1_pair_src_pool hv hD hs hreach hi1 (Finset.sdiff_subset.trans hrem_sub) hQ_card
            linarith
        · -- Every `i ≠ s` has a `1/2`-critical good `gᵢ ∈ Mc`; every other `x ∈ D_s ∪ Mc` has `v_i(x) < (1/6) v_i(D_i)`!
          obtain ⟨gᵢ, hgᵢ_Mc, hgᵢ_crit⟩ := hall_crit i his
          have hMc_le6 : Mc.card ≤ 6 := hmc_le6
          have hother_sixth : ∀ x ∈ D.bundle j ∪ Mc, x ≠ gᵢ →
              v i x ≤ ((1 : R) / 6) * bundleVal v i (D.bundle i) := by
            intro x hx hne
            have hpair_sub : ({gᵢ, x} : Finset γ) ⊆ D.bundle j ∪ D.pool := by
              intro y hy
              rcases Finset.mem_insert.mp hy with rfl | hyx
              · exact Finset.mem_union_right _ (hMc_sub hgᵢ_Mc)
              · rw [Finset.mem_singleton.mp hyx]
                rcases Finset.mem_union.mp hx with hxs | hxMc
                · exact Finset.mem_union_left _ hxs
                · exact Finset.mem_union_right _ (hMc_sub hxMc)
            have hpair_le := g3pa1_size1_pair_src_pool hv hD hs hreach hi1 hpair_sub (by
              rw [Finset.card_pair hne.symm])
            rw [bundleVal_insert v i (by simp [hne.symm]), bundleVal_singleton] at hpair_le
            linarith
          let rem := (D.bundle j ∪ Mc) \ {h}
          have hrem_le7 : rem.card ≤ 7 := by change ((D.bundle j ∪ Mc) \ {h}).card ≤ 7; omega
          by_cases hgᵢ_in : gᵢ ∈ rem
          · let rest := rem.erase gᵢ
            have hrest_le6 : rest.card ≤ 6 := by
              have := Finset.card_erase_add_one hgᵢ_in
              change (rem.erase gᵢ).card ≤ 6; omega
            have hsplit : bundleVal v i rem = v i gᵢ + bundleVal v i rest := by
              simp only [bundleVal, rest]; exact (Finset.add_sum_erase _ _ hgᵢ_in).symm
            by_cases hrest_ne : rest.Nonempty
            · obtain ⟨y, hy⟩ := hrest_ne
              have hy_ne : y ≠ gᵢ := (Finset.mem_erase.mp hy).1
              have hy_U : y ∈ D.bundle j ∪ Mc := Finset.sdiff_subset (Finset.mem_of_mem_erase hy)
              let rest2 := rest.erase y
              have hrest2_le5 : rest2.card ≤ 5 := by
                have := Finset.card_erase_add_one hy
                change (rest.erase y).card ≤ 5; omega
              have hsplit2 : bundleVal v i rest = v i y + bundleVal v i rest2 := by
                simp only [bundleVal, rest2]; exact (Finset.add_sum_erase _ _ hy).symm
              have hpair_le : v i gᵢ + v i y ≤ ((2 : R) / 3) * bundleVal v i (D.bundle i) := by
                have hpair_sub : ({gᵢ, y} : Finset γ) ⊆ D.bundle j ∪ D.pool := by
                  intro z hz
                  rcases Finset.mem_insert.mp hz with rfl | hzy
                  · exact Finset.mem_union_right _ (hMc_sub hgᵢ_Mc)
                  · rw [Finset.mem_singleton.mp hzy]
                    rcases Finset.mem_union.mp hy_U with hxs | hxMc
                    · exact Finset.mem_union_left _ hxs
                    · exact Finset.mem_union_right _ (hMc_sub hxMc)
                have h1 := g3pa1_size1_pair_src_pool hv hD hs hreach hi1 hpair_sub (by
                  rw [Finset.card_pair hy_ne.symm])
                rw [bundleVal_insert v i (by simp [hy_ne.symm]), bundleVal_singleton] at h1
                exact h1
              have hrest2_le : bundleVal v i rest2 ≤ ((5 : R) / 6) * bundleVal v i (D.bundle i) := by
                have h1 : bundleVal v i rest2 ≤ (rest2.card : R) * (((1 : R) / 6) * bundleVal v i (D.bundle i)) := by
                  calc
                    bundleVal v i rest2 = ∑ x ∈ rest2, v i x := rfl
                    _ ≤ ∑ _x ∈ rest2, (((1 : R) / 6) * bundleVal v i (D.bundle i)) := by
                          refine Finset.sum_le_sum ?_
                          intro x hx
                          have hx_rest := Finset.mem_of_mem_erase hx
                          exact hother_sixth x (Finset.sdiff_subset (Finset.mem_of_mem_erase hx_rest))
                            (Finset.mem_erase.mp hx_rest).1
                    _ = (rest2.card : R) * (((1 : R) / 6) * bundleVal v i (D.bundle i)) := by
                          rw [Finset.sum_const, nsmul_eq_mul]
                have hcard_cast : (rest2.card : R) ≤ 5 := by exact_mod_cast hrest2_le5
                have h2 : (rest2.card : R) * (((1 : R) / 6) * bundleVal v i (D.bundle i)) ≤
                    5 * (((1 : R) / 6) * bundleVal v i (D.bundle i)) :=
                  mul_le_mul_of_nonneg_right hcard_cast (by linarith)
                linarith
              linarith
            · rw [Finset.not_nonempty_iff_eq_empty] at hrest_ne
              rw [hsplit, hrest_ne, bundleVal_empty, add_zero]
              have h1 := g3pa1_size1_good_le hv hD hi1 (hMc_sub hgᵢ_Mc)
              linarith
          · -- `gᵢ ∉ rem`: all `≤ 7` elements of `rem` are `≠ gᵢ`, so each `≤ (1/6) v_i(D_i)`, sum `≤ (7/6) ≤ 3/2`!
            have hrem_le : bundleVal v i rem ≤ (rem.card : R) * (((1 : R) / 6) * bundleVal v i (D.bundle i)) := by
              calc
                bundleVal v i rem = ∑ x ∈ rem, v i x := rfl
                _ ≤ ∑ _x ∈ rem, (((1 : R) / 6) * bundleVal v i (D.bundle i)) := by
                      refine Finset.sum_le_sum ?_
                      intro x hx
                      exact hother_sixth x (Finset.sdiff_subset hx) (fun heq => hgᵢ_in (heq ▸ hx))
                _ = (rem.card : R) * (((1 : R) / 6) * bundleVal v i (D.bundle i)) := by
                      rw [Finset.sum_const, nsmul_eq_mul]
            have hcard_cast : (rem.card : R) ≤ 7 := by exact_mod_cast hrem_le7
            have h2 : (rem.card : R) * (((1 : R) / 6) * bundleVal v i (D.bundle i)) ≤
                7 * (((1 : R) / 6) * bundleVal v i (D.bundle i)) :=
              mul_le_mul_of_nonneg_right hcard_cast (by linarith)
            linarith
    · have hBj : D'.bundle j = D.bundle j := by simp [D', bdl', hjs]
      rw [hBj] at hh ⊢
      exact le_trans (g3pa1_isTwoThirdsEFX0 hv hD i j h hh) (hge i)
  exact g3pa1_complete_of_no_contested hv hpool_sub hge hD'_efx

/-- **Original Theorem (3b) — Cycle-Free Two-Source `argmax` Split `2/3`-`EFX0` (All `n`)**:
If `s₀ ≠ s₁` are two sources of `G_r(D)`, `|M_c| = 3`, and every non-source agent `i ∉ {s₀, s₁}`
with `(D.bundle i).card = 2` is reachable from `s₀` in `G_r(D)`, then picking
`c* = argmax_{c ∈ M_c} v_{s₁}(c)` and giving `M_c \ {c*}` to `s₀` and `{c*}` to `s₁` eliminates
all contested critical goods without any cycle resolution (covering all `n ≤ 9, n_s = 2, m_c = 3`
and strictly simplifying FKW26 Case 3). -/
theorem g3pa_complete_of_two_sources_three_contested
    [Fintype ι] [Nonempty ι] [DecidableEq ι]
    [Fintype γ] [DecidableEq γ]
    [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    {v : ι → γ → R} (hv : NonnegVal v) {D : PartialAlloc ι γ} (hD : G3PAPlusState v 1 D)
    {s₀ s₁ : ι} (hne : s₀ ≠ s₁)
    (hs₀ : IsUnenvied (proxyVal v 1) D s₀)
    (hs₁ : IsUnenvied (proxyVal v 1) D s₁)
    (hmc : (g3paContested v D).card = 3)
    (hreach_s₀ : ∀ i, i ≠ s₀ → i ≠ s₁ → (D.bundle i).card = 2 →
      Relation.ReflTransGen (Envies (proxyVal v 1) D) s₀ i) :
    ∃ B : PartialAlloc ι γ, B.IsComplete ∧ IsAlphaEFX0 (bundleVal v) ((2 : R) / 3) B := by
  classical
  let Mc := g3paContested v D
  have hMc_card : Mc.card = 3 := hmc
  have hMc_sub : Mc ⊆ D.pool := g3paContested_subset_pool v D
  have hMc_ne : Mc.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨cstar, hcstar_mem, hcstar_max⟩ := Finset.exists_max_image Mc (v s₁) hMc_ne
  let Y := Mc.erase cstar
  have hY_sub : Y ⊆ D.pool := (Finset.erase_subset _ _).trans hMc_sub
  have hY_card : Y.card = 2 := by
    have := Finset.card_erase_add_one hcstar_mem
    change (Mc.erase cstar).card = 2; omega
  let bdl' : ι → Finset γ :=
    Function.update (Function.update D.bundle s₀ (D.bundle s₀ ∪ Y)) s₁ (insert cstar (D.bundle s₁))
  have hbdl'_s₁ : bdl' s₁ = insert cstar (D.bundle s₁) := by simp [bdl']
  have hbdl'_s₀ : bdl' s₀ = D.bundle s₀ ∪ Y := by simp [bdl', hne]
  have hbdl'_other : ∀ i, i ≠ s₀ → i ≠ s₁ → bdl' i = D.bundle i := by
    intro i h0 h1; simp [bdl', h0, h1]
  have hdisj' : Pairwise (fun a b => Disjoint (bdl' a) (bdl' b)) := by
    intro a b hab
    rw [Finset.disjoint_left]
    intro x hxa hxb
    have hmem_src : ∀ i, x ∈ bdl' i →
        (i = s₁ ∧ (x = cstar ∨ x ∈ D.bundle s₁)) ∨
        (i = s₀ ∧ (x ∈ D.bundle s₀ ∨ x ∈ Y)) ∨
        (i ≠ s₀ ∧ i ≠ s₁ ∧ x ∈ D.bundle i) := by
      intro i hxi
      by_cases h1 : i = s₁
      · subst h1; left; rw [hbdl'_s₁] at hxi; exact ⟨rfl, Finset.mem_insert.mp hxi⟩
      · by_cases h0 : i = s₀
        · subst h0; right; left; rw [hbdl'_s₀] at hxi; exact ⟨rfl, Finset.mem_union.mp hxi⟩
        · right; right; rw [hbdl'_other i h0 h1] at hxi; exact ⟨h0, h1, hxi⟩
    rcases hmem_src a hxa with ⟨haeq, hxc | ha⟩ | ⟨haeq, ha | ha⟩ | ⟨ha0, ha1, ha⟩ <;>
      rcases hmem_src b hxb with ⟨hbeq, hb | hb⟩ | ⟨hbeq, hb | hb⟩ | ⟨hb0, hb1, hb⟩
    · exact hab (haeq.trans hbeq.symm)
    · exact hab (haeq.trans hbeq.symm)
    · exact D.not_mem_bundle_of_mem_pool (hMc_sub hcstar_mem) s₀ (hxc ▸ hb)
    · exact (Finset.mem_erase.mp hb).1 hxc
    · exact D.not_mem_bundle_of_mem_pool (hMc_sub hcstar_mem) b (hxc ▸ hb)
    · exact hab (haeq.trans hbeq.symm)
    · exact hab (haeq.trans hbeq.symm)
    · exact Finset.disjoint_left.mp (D.pairwise_disjoint (haeq ▸ hbeq ▸ hab)) ha hb
    · exact D.not_mem_bundle_of_mem_pool (hY_sub hb) s₁ ha
    · exact Finset.disjoint_left.mp (D.pairwise_disjoint (haeq ▸ hab)) ha hb
    · exact D.not_mem_bundle_of_mem_pool (hMc_sub hcstar_mem) s₀ (hb ▸ ha)
    · exact Finset.disjoint_left.mp (D.pairwise_disjoint (haeq ▸ hbeq ▸ hab)) ha hb
    · exact hab (haeq.trans hbeq.symm)
    · exact hab (haeq.trans hbeq.symm)
    · exact Finset.disjoint_left.mp (D.pairwise_disjoint (haeq ▸ hab)) ha hb
    · exact (Finset.mem_erase.mp ha).1 hb
    · exact D.not_mem_bundle_of_mem_pool (hY_sub ha) s₁ hb
    · exact hab (haeq.trans hbeq.symm)
    · exact hab (haeq.trans hbeq.symm)
    · exact D.not_mem_bundle_of_mem_pool (hY_sub ha) b hb
    · exact D.not_mem_bundle_of_mem_pool (hMc_sub hcstar_mem) a (hb ▸ ha)
    · exact Finset.disjoint_left.mp (D.pairwise_disjoint (hbeq ▸ hab)) ha hb
    · exact Finset.disjoint_left.mp (D.pairwise_disjoint (hbeq ▸ hab)) ha hb
    · exact D.not_mem_bundle_of_mem_pool (hY_sub hb) a ha
    · exact Finset.disjoint_left.mp (D.pairwise_disjoint hab) ha hb
  let D' : PartialAlloc ι γ := ⟨bdl', hdisj'⟩
  have hge : ∀ i, bundleVal v i (D.bundle i) ≤ bundleVal v i (D'.bundle i) := by
    intro i
    by_cases h1 : i = s₁
    · subst h1; exact bundleVal_mono hv i (by change D.bundle i ⊆ bdl' i; rw [hbdl'_s₁]; exact Finset.subset_insert _ _)
    · by_cases h0 : i = s₀
      · subst h0; exact bundleVal_mono hv i (by change D.bundle i ⊆ bdl' i; rw [hbdl'_s₀]; exact Finset.subset_union_left)
      · change bundleVal v i (D.bundle i) ≤ bundleVal v i (bdl' i); rw [hbdl'_other i h0 h1]
  have hpool_sub : D'.pool ⊆ D.pool \ Mc := by
    intro g hg
    obtain ⟨_, hnot_alloc⟩ := Finset.mem_sdiff.mp hg
    have hgD : g ∈ D.pool := by
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ g, fun halloc => hnot_alloc ?_⟩
      obtain ⟨i, _, hgi⟩ := Finset.mem_biUnion.mp halloc
      refine Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, ?_⟩
      change g ∈ bdl' i
      by_cases h1 : i = s₁
      · subst h1; rw [hbdl'_s₁]; exact Finset.mem_insert_of_mem hgi
      · by_cases h0 : i = s₀
        · subst h0; rw [hbdl'_s₀]; exact Finset.mem_union_left _ hgi
        · rw [hbdl'_other i h0 h1]; exact hgi
    refine Finset.mem_sdiff.mpr ⟨hgD, fun hgMc => hnot_alloc ?_⟩
    by_cases hgc : g = cstar
    · subst hgc
      exact Finset.mem_biUnion.mpr ⟨s₁, Finset.mem_univ s₁, by change g ∈ bdl' s₁; rw [hbdl'_s₁]; simp⟩
    · exact Finset.mem_biUnion.mpr ⟨s₀, Finset.mem_univ s₀,
        by change g ∈ bdl' s₀; rw [hbdl'_s₀]; exact Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hgc, hgMc⟩)⟩
  have hD'_efx : IsAlphaEFX0 (bundleVal v) ((2 : R) / 3) D' := by
    intro i j h hh
    by_cases hj1 : j = s₁
    · subst hj1
      have hBj : D'.bundle j = insert cstar (D.bundle j) := hbdl'_s₁
      rw [hBj]
      have hsub := bundleVal_mono hv i (Finset.sdiff_subset : insert cstar (D.bundle j) \ {h} ⊆ _)
      exact le_trans (le_trans (mul_le_mul_of_nonneg_left hsub (by norm_num))
        (g3pa1_add_one_to_source_efx hv hD hs₁ (hMc_sub hcstar_mem) i)) (hge i)
    · by_cases hj0 : j = s₀
      · subst hj0
        have hBj : D'.bundle j = D.bundle j ∪ Y := hbdl'_s₀
        rw [hBj] at hh ⊢
        by_cases hi0 : i = j
        · subst hi0
          have hsub := bundleVal_mono hv i (Finset.sdiff_subset : (D.bundle i ∪ Y) \ {h} ⊆ D.bundle i ∪ Y)
          have hBi : D'.bundle i = D.bundle i ∪ Y := hbdl'_s₀
          rw [hBi]
          have hv_nn := bundleVal_nonneg hv i (D.bundle i ∪ Y)
          linarith
        · by_cases hi1 : i = s₁
          · subst hi1
            -- Key `argmax` bound for `s₁`: `v_{s₁}(D_{s₀} ∪ Y) ≤ v_{s₁}(D_{s₁}) + 2 v_{s₁}(c*) ≤ (3/2)(v_{s₁}(D_{s₁}) + v_{s₁}(c*))`!
            have hdisj_s₀Y : Disjoint (D.bundle j) Y := by
              rw [Finset.disjoint_right]; intro x hx; exact D.not_mem_bundle_of_mem_pool (hY_sub hx) j
            have hsub := bundleVal_mono hv i (Finset.sdiff_subset : (D.bundle j ∪ Y) \ {h} ⊆ D.bundle j ∪ Y)
            rw [bundleVal_union_of_disjoint v i hdisj_s₀Y] at hsub
            have hY_le : bundleVal v i Y ≤ 2 * v i cstar := by
              calc
                bundleVal v i Y = ∑ c ∈ Y, v i c := rfl
                _ ≤ ∑ _c ∈ Y, v i cstar := Finset.sum_le_sum (fun c hc => hcstar_max c (Finset.mem_of_mem_erase hc))
                _ = (Y.card : R) * v i cstar := by rw [Finset.sum_const, nsmul_eq_mul]
                _ = 2 * v i cstar := by rw [hY_card]; norm_num
            have hs₁_card : (D.bundle i).card = 2 := hD.source_size i hs₁
            have hs₀_le := g3pa1_source_val_size2 hD hs₀ hs₁_card
            have hcstar_le := g3pa1_size2_no_crit hD hs₁_card (hMc_sub hcstar_mem)
            have hBi : D'.bundle i = insert cstar (D.bundle i) := hbdl'_s₁
            rw [hBi, bundleVal_insert v i (D.not_mem_bundle_of_mem_pool (hMc_sub hcstar_mem) i)]
            have hv_nn := bundleVal_nonneg hv i (D.bundle i)
            linarith
          · exact le_trans (g3pa1_dump_pair_to_source_efx hv hD hs₀ hY_sub hY_card i
              (hreach_s₀ i hi0 hi1) hh) (hge i)
      · have hBj : D'.bundle j = D.bundle j := hbdl'_other j hj0 hj1
        rw [hBj] at hh ⊢
        exact le_trans (g3pa1_isTwoThirdsEFX0 hv hD i j h hh) (hge i)
  exact g3pa1_complete_of_no_contested hv hpool_sub hge hD'_efx

/-- Induced-subgraph source lemma: in any finite acyclic digraph `R`, for any subset `S` and any
`k₀ ∈ S`, there exists a source `u₀ ∈ S` of the induced subgraph on `S` (`∀ a ∈ S, ¬R a u₀`)
and a nodup directed path from `u₀` to `k₀` lying entirely inside `S`. -/
lemma exists_subset_source_reaching [Fintype ι] [DecidableEq ι]
    {R : ι → ι → Prop} (hacyc : ∀ x, ¬Relation.TransGen R x x)
    {S : Finset ι} {k₀ : ι} (hk₀ : k₀ ∈ S) :
    ∃ (u₀ : ι) (p : List ι) (hp_pos : 0 < p.length),
      u₀ ∈ S ∧
      (∀ a ∈ S, ¬R a u₀) ∧
      p.Nodup ∧
      p[0]'hp_pos = u₀ ∧
      p[p.length - 1]'(Nat.sub_lt hp_pos Nat.one_pos) = k₀ ∧
      (∀ (r : ℕ) (hr : r < p.length), p[r] ∈ S) ∧
      (∀ (r : ℕ) (hr : r + 1 < p.length), R p[r] p[r + 1]) := by
  classical
  let RS : ι → ι → Prop := fun a b => a ∈ S ∧ b ∈ S ∧ R a b
  have hRS_sub : ∀ a b, Relation.TransGen RS a b → Relation.TransGen R a b := by
    intro a b h
    induction h with
    | single hab => exact Relation.TransGen.single hab.2.2
    | tail _ hbc ih => exact Relation.TransGen.tail ih hbc.2.2
  let Anc : Finset ι := S.filter (fun a => Relation.ReflTransGen RS a k₀)
  have hAnc_ne : Anc.Nonempty := ⟨k₀, Finset.mem_filter.mpr ⟨hk₀, Relation.ReflTransGen.refl⟩⟩
  let f : ι → ℕ := fun a => (S.filter (fun b => Relation.ReflTransGen RS b a)).card
  obtain ⟨u₀, hu₀_anc, hu₀_min⟩ := Finset.exists_min_image Anc f hAnc_ne
  obtain ⟨hu₀_S, hu₀_reach⟩ := Finset.mem_filter.mp hu₀_anc
  have hu₀_src : ∀ a ∈ S, ¬R a u₀ := by
    intro a haS hRau
    have hRSau : RS a u₀ := ⟨haS, hu₀_S, hRau⟩
    have ha_anc : a ∈ Anc :=
      Finset.mem_filter.mpr ⟨haS, Relation.ReflTransGen.head hRSau hu₀_reach⟩
    have hsub : S.filter (fun b => Relation.ReflTransGen RS b a) ⊂
        S.filter (fun b => Relation.ReflTransGen RS b u₀) := by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨?_, ?_⟩
      · intro b hb
        obtain ⟨hbS, hba⟩ := Finset.mem_filter.mp hb
        exact Finset.mem_filter.mpr ⟨hbS, Relation.ReflTransGen.tail hba hRSau⟩
      · intro heq
        have hu₀_in : u₀ ∈ S.filter (fun b => Relation.ReflTransGen RS b a) := by
          rw [heq]; exact Finset.mem_filter.mpr ⟨hu₀_S, Relation.ReflTransGen.refl⟩
        have hreach_ua := (Finset.mem_filter.mp hu₀_in).2
        have hcycle : Relation.TransGen RS u₀ u₀ :=
          Relation.TransGen.tail' hreach_ua hRSau
        exact hacyc u₀ (hRS_sub u₀ u₀ hcycle)
    have hlt : f a < f u₀ := Finset.card_lt_card hsub
    exact not_lt_of_ge (hu₀_min a ha_anc) hlt
  obtain ⟨p, hp_nodup, hp_pos, hp_head, hp_last, hp_edges⟩ :=
    exists_nodup_path_of_reflTransGen hu₀_reach
  have hp_in_S : ∀ (r : ℕ) (hr : r < p.length), p[r] ∈ S := by
    intro r hr
    by_cases hr1 : r + 1 < p.length
    · exact (hp_edges r hr1).1
    · have hrt : r = p.length - 1 := by omega
      have h1 : p[r]'hr = p[p.length - 1]'(Nat.sub_lt hp_pos Nat.one_pos) := by congr 1
      rw [h1, hp_last]
      exact hk₀
  exact ⟨u₀, p, hp_pos, hu₀_S, hu₀_src, hp_nodup, hp_head, hp_last, hp_in_S,
    fun r hr => (hp_edges r hr).2.2⟩

/-- **Original Theorem (3c) — Arbitrary-Extra-Singletons Path-Shift Swap `2/3`-`EFX0` (All `n ≥ 8`)**:
If `s` is the unique source of `G_r(D)`, `|M_c| = 3`, and there is a unique non-source size-2
agent `j` (every other `a ∉ {s, j}` has `(D.bundle a).card = 1`, for arbitrary total `n ≥ 8`),
then a complete `2/3`-`EFX0` allocation always exists (strictly generalizing and simplifying
Filos-Ratsikas–Kalantzis–Wang Nov 2026 Case 5 to arbitrary extra singletons, eliminating Case 5.2
and the loop over pairs in Case 5.1). -/
theorem g3pa_complete_of_unique_source_one_size2
    [Fintype ι] [Nonempty ι] [DecidableEq ι]
    [Fintype γ] [DecidableEq γ]
    [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    {v : ι → γ → R} (hv : NonnegVal v) {D : PartialAlloc ι γ} (hD : G3PAPlusState v 1 D)
    {s j : ι} (hs : IsUnenvied (proxyVal v 1) D s)
    (huniq : ∀ s', IsUnenvied (proxyVal v 1) D s' → s' = s)
    (hjs : j ≠ s) (hj2 : (D.bundle j).card = 2)
    (hsingle : ∀ a, a ≠ s → a ≠ j → (D.bundle a).card = 1)
    (hmc : (g3paContested v D).card = 3) :
    ∃ B : PartialAlloc ι γ, B.IsComplete ∧ IsAlphaEFX0 (bundleVal v) ((2 : R) / 3) B := by
  classical
  let Mc := g3paContested v D
  have hMc_card : Mc.card = 3 := hmc
  have hMc_sub : Mc ⊆ D.pool := g3paContested_subset_pool v D
  have hMc_ne : Mc.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨g₀, hg₀_Mc⟩ := hMc_ne
  let Y := Mc.erase g₀
  have hY_sub : Y ⊆ D.pool := (Finset.erase_subset _ _).trans hMc_sub
  have hY_card : Y.card = 2 := by
    have := Finset.card_erase_add_one hg₀_Mc
    change (Mc.erase g₀).card = 2; omega
  have hg₀_pool : g₀ ∈ D.pool := hMc_sub hg₀_Mc
  have hreach_all : ∀ a, Relation.ReflTransGen (Envies (proxyVal v 1) D) s a :=
    g3pa1_unique_source_reaches hD huniq
  -- Step 1: Give `Y` to `s` (`D₁`), then run `envyCycleElimination` (`D₂`)
  let bdl₁ : ι → Finset γ := Function.update D.bundle s (D.bundle s ∪ Y)
  have hdisj₁ : Pairwise (fun a b => Disjoint (bdl₁ a) (bdl₁ b)) := by
    intro a b hab
    by_cases has : a = s
    · subst has
      simp only [bdl₁, Function.update_self, Function.update_of_ne hab.symm]
      rw [Finset.disjoint_left]; intro x hx hxb
      rcases Finset.mem_union.mp hx with hxs | hxY
      · exact Finset.disjoint_left.mp (D.pairwise_disjoint hab) hxs hxb
      · exact D.not_mem_bundle_of_mem_pool (hY_sub hxY) b hxb
    · by_cases hbs : b = s
      · subst hbs
        simp only [bdl₁, Function.update_self, Function.update_of_ne has]
        rw [Finset.disjoint_right]; intro x hx hxa
        rcases Finset.mem_union.mp hx with hxs | hxY
        · exact Finset.disjoint_left.mp (D.pairwise_disjoint hab) hxa hxs
        · exact D.not_mem_bundle_of_mem_pool (hY_sub hxY) a hxa
      · simp only [bdl₁, Function.update_of_ne has, Function.update_of_ne hbs]
        exact D.pairwise_disjoint hab
  let D₁ : PartialAlloc ι γ := ⟨bdl₁, hdisj₁⟩
  have hD₁_ge : ∀ a, bundleVal v a (D.bundle a) ≤ bundleVal v a (D₁.bundle a) := by
    intro a
    by_cases has : a = s
    · subst has; exact bundleVal_mono hv a (by change D.bundle a ⊆ bdl₁ a; simp [bdl₁])
    · simp [D₁, bdl₁, has]
  have hD₁_efx : IsAlphaEFX0 (bundleVal v) ((2 : R) / 3) D₁ := by
    intro a b h hh
    by_cases hbs : b = s
    · subst hbs
      have hBb : D₁.bundle b = D.bundle b ∪ Y := by simp [D₁, bdl₁]
      rw [hBb] at hh ⊢
      exact le_trans (g3pa1_dump_pair_to_source_efx hv hD hs hY_sub hY_card a
        (fun _ => hreach_all a) hh) (hD₁_ge a)
    · have hBb : D₁.bundle b = D.bundle b := by simp [D₁, bdl₁, hbs]
      rw [hBb] at hh ⊢
      exact le_trans (g3pa1_isTwoThirdsEFX0 hv hD a b h hh) (hD₁_ge a)
  have hD₁_pool : D₁.pool = D.pool \ Y := by
    ext x
    simp only [PartialAlloc.pool, PartialAlloc.allocated, Finset.mem_sdiff, Finset.mem_univ,
      true_and, Finset.mem_biUnion, not_exists]
    constructor
    · intro hx
      refine ⟨fun a => ?_, fun hxY => hx s (by change x ∈ bdl₁ s; simp [bdl₁, hxY])⟩
      by_cases has : a = s
      · subst has; intro hxa; exact hx a (by change x ∈ bdl₁ a; simp [bdl₁, hxa])
      · intro hxa; exact hx a (by change x ∈ bdl₁ a; simp [bdl₁, has, hxa])
    · rintro ⟨hxD, hx_notY⟩ a hxa
      by_cases has : a = s
      · subst has
        rcases Finset.mem_union.mp (by simpa [D₁, bdl₁] using hxa) with hxs | hxY
        · exact hxD a hxs
        · exact hx_notY hxY
      · exact hxD a (by simpa [D₁, bdl₁, has] using hxa)
  obtain ⟨σ, hσ_imp, hD₂_acyc⟩ := envyCycleElimination (bundleVal v) D₁
  let D₂ : PartialAlloc ι γ := D₁.permute σ
  have hD₂_ge_D : ∀ a, bundleVal v a (D.bundle a) ≤ bundleVal v a (D₂.bundle a) :=
    fun a => le_trans (hD₁_ge a) (hσ_imp a)
  have hD₂_efx : IsAlphaEFX0 (bundleVal v) ((2 : R) / 3) D₂ := hD₁_efx.permute hσ_imp
  have hD₂_pool : D₂.pool = D.pool \ Y := by rw [D₁.pool_permute σ, hD₁_pool]
  have hg₀_D₂_pool : g₀ ∈ D₂.pool := by
    rw [hD₂_pool]; exact Finset.mem_sdiff.mpr ⟨hg₀_pool, Finset.notMem_erase _ _⟩
  obtain ⟨q, hq_unenv⟩ := exists_unenvied_of_envyAcyclic hD₂_acyc
  -- Helper: if `D₂.give q g₀ hg₀_D₂_pool` is `2/3`-EFX0, we immediately finish!
  have hgive_q_done :
      (∀ a : ι, ∀ h ∈ insert g₀ (D₂.bundle q),
        ((2 : R) / 3) * bundleVal v a (insert g₀ (D₂.bundle q) \ {h}) ≤ bundleVal v a (D₂.bundle a)) →
      ∃ B : PartialAlloc ι γ, B.IsComplete ∧ IsAlphaEFX0 (bundleVal v) ((2 : R) / 3) B := by
    intro hq_ok
    let D₃ := D₂.give q g₀ hg₀_D₂_pool
    have hD₃_ge_D₂ : ∀ a, bundleVal v a (D₂.bundle a) ≤ bundleVal v a (D₃.bundle a) := by
      intro a
      by_cases haq : a = q
      · subst haq; exact bundleVal_mono hv a (by simp [D₃])
      · simp [D₃, haq]
    have hD₃_pool_sub : D₃.pool ⊆ D.pool \ Mc := by
      intro x hx
      have hx' : x ∈ D₂.pool.erase g₀ := by simpa [D₃] using hx
      obtain ⟨hxne, hxD₂⟩ := Finset.mem_erase.mp hx'
      rw [hD₂_pool] at hxD₂
      obtain ⟨hxD, hx_notY⟩ := Finset.mem_sdiff.mp hxD₂
      exact Finset.mem_sdiff.mpr ⟨hxD, fun hxMc => hx_notY (Finset.mem_erase.mpr ⟨hxne, hxMc⟩)⟩
    have hD₃_efx : IsAlphaEFX0 (bundleVal v) ((2 : R) / 3) D₃ := by
      intro a b h hh
      by_cases hbq : b = q
      · subst hbq
        have hBb : D₃.bundle b = insert g₀ (D₂.bundle b) := by simp [D₃]
        rw [hBb] at hh ⊢
        exact le_trans (hq_ok a h hh) (hD₃_ge_D₂ a)
      · have hBb : D₃.bundle b = D₂.bundle b := by simp [D₃, hbq]
        rw [hBb] at hh ⊢
        exact le_trans (hD₂_efx a b h hh) (hD₃_ge_D₂ a)
    exact g3pa1_complete_of_no_contested hv hD₃_pool_sub
      (fun a => le_trans (hD₂_ge_D a) (hD₃_ge_D₂ a)) hD₃_efx
  -- Check which bundle `q` holds in `D₂` (`σ q = s`, `σ q = j`, or `σ q ∈ S₁`)
  by_cases hσq_s : σ q = s
  · -- Subcase A (5.1a): `D₂.bundle q = D.bundle s ∪ Y` (size 4)
    apply hgive_q_done
    intro a h hh
    have hDq : D₂.bundle q = D.bundle s ∪ Y := by
      change D₁.bundle (σ q) = _; rw [hσq_s]; simp [D₁, bdl₁]
    have hins_eq : insert g₀ (D₂.bundle q) = D.bundle s ∪ Mc := by
      rw [hDq]
      ext x
      simp only [Y, Finset.mem_insert, Finset.mem_union, Finset.mem_erase]
      constructor
      · rintro (rfl | hxs | ⟨_, hxMc⟩)
        · exact Or.inr hg₀_Mc
        · exact Or.inl hxs
        · exact Or.inr hxMc
      · rintro (hxs | hxMc)
        · exact Or.inr (Or.inl hxs)
        · by_cases hxg : x = g₀
          · exact Or.inl hxg
          · exact Or.inr (Or.inr ⟨hxg, hxMc⟩)
    rcases hD.size a with ha1 | ha2
    · -- `|D_a| = 1`: `(D_s ∪ Mc) \ {h}` has 4 goods = 2 pairs in `D_s ∪ D.pool`
      rw [hins_eq] at hh ⊢
      have hs2 : (D.bundle s).card = 2 := hD.source_size s hs
      have hdisj_sMc : Disjoint (D.bundle s) Mc := by
        rw [Finset.disjoint_right]; intro x hx; exact D.not_mem_bundle_of_mem_pool (hMc_sub hx) s
      let rem := (D.bundle s ∪ Mc) \ {h}
      have hrem_card : rem.card = 4 := by
        rw [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr hh), Finset.card_singleton,
          Finset.card_union_of_disjoint hdisj_sMc, hs2, hmc]
      have hrem_sub : rem ⊆ D.bundle s ∪ D.pool := by
        intro x hx
        rcases Finset.mem_union.mp (Finset.sdiff_subset hx) with hxs | hxMc
        · exact Finset.mem_union_left _ hxs
        · exact Finset.mem_union_right _ (hMc_sub hxMc)
      obtain ⟨P, hP_sub, hP_card⟩ := Finset.exists_subset_card_eq (show 2 ≤ rem.card by omega)
      let Q := rem \ P
      have hQ_card : Q.card = 2 := by rw [Finset.card_sdiff_of_subset hP_sub]; omega
      have hsum_eq : bundleVal v a rem = bundleVal v a P + bundleVal v a Q := by
        rw [← Finset.union_sdiff_of_subset hP_sub, bundleVal_union_of_disjoint v a Finset.disjoint_sdiff]
      have hP_le := g3pa1_size1_pair_src_pool hv hD hs (hreach_all a) ha1 (hP_sub.trans hrem_sub) (le_of_eq hP_card)
      have hQ_le := g3pa1_size1_pair_src_pool hv hD hs (hreach_all a) ha1 (Finset.sdiff_subset.trans hrem_sub) (le_of_eq hQ_card)
      have hge_a := hD₂_ge_D a
      have hv_nn := bundleVal_nonneg hv a (D.bundle a)
      linarith
    · -- `|D_a| = 2`: `q` is unenvied in `D₂` and `v_a(g₀) ≤ (1/2) v_a(D_a)`
      have hsub := bundleVal_mono hv a (Finset.sdiff_subset : insert g₀ (D₂.bundle q) \ {h} ⊆ insert g₀ (D₂.bundle q))
      rw [bundleVal_insert v a (D₂.not_mem_bundle_of_mem_pool hg₀_D₂_pool q)] at hsub
      have hunenv := (isUnenvied_iff (bundleVal v) D₂ q).mp hq_unenv a
      have hcrit := g3pa1_size2_no_crit hD ha2 hg₀_pool
      have hge_a := hD₂_ge_D a
      linarith
  · by_cases hσq_j : σ q = j
    · -- Subcase C: `D₂.bundle q = D.bundle j`!
      have hDq : D₂.bundle q = D.bundle j := by
        change D₁.bundle (σ q) = _; rw [hσq_j]; simp [D₁, bdl₁, hjs]
      by_cases hall_ok : ∀ a : ι, ∀ h ∈ insert g₀ (D₂.bundle q),
          ((2 : R) / 3) * bundleVal v a (insert g₀ (D₂.bundle q) \ {h}) ≤ bundleVal v a (D₂.bundle a)
      · exact hgive_q_done hall_ok
      · -- There exists `k₀` failing `2/3`-EFX0 toward `insert g₀ (D.bundle j)` in `D₂`!
        push Not at hall_ok
        obtain ⟨k₀, h₀, hh₀_mem, hk₀_fail_D₂⟩ := hall_ok
        have hk₀_crit : ((1 : R) / 2) * bundleVal v k₀ (D.bundle k₀) < v k₀ g₀ := by
          by_contra hle
          push Not at hle
          have hsub := bundleVal_mono hv k₀ (Finset.sdiff_subset : insert g₀ (D₂.bundle q) \ {h₀} ⊆ insert g₀ (D₂.bundle q))
          rw [bundleVal_insert v k₀ (D₂.not_mem_bundle_of_mem_pool hg₀_D₂_pool q)] at hsub
          have hunenv := (isUnenvied_iff (bundleVal v) D₂ q).mp hq_unenv k₀
          have hge_k := hD₂_ge_D k₀
          linarith
        have hk₀_1 : (D.bundle k₀).card = 1 := by
          rcases hD.size k₀ with h1 | h2
          · exact h1
          · exact absurd hk₀_crit (not_lt_of_ge (g3pa1_size2_no_crit hD h2 hg₀_pool))
        have hk₀_ne_s : k₀ ≠ s := fun heq => by
          have := hD.source_size s hs; rw [← heq] at this; omega
        have hk₀_ne_j : k₀ ≠ j := fun heq => by rw [heq] at hk₀_1; omega
        rw [hDq] at hh₀_mem hk₀_fail_D₂
        have hk₀_fail_D : bundleVal v k₀ (D.bundle k₀) <
            ((2 : R) / 3) * bundleVal v k₀ (insert g₀ (D.bundle j) \ {h₀}) :=
          lt_of_le_of_lt (hD₂_ge_D k₀) hk₀_fail_D₂
        -- Deduce `k₀ → j` in `G_r(D)`!
        have hk₀_env_j : Envies (proxyVal v 1) D k₀ j := by
          change proxyVal v 1 k₀ (D.bundle k₀) < proxyVal v 1 k₀ (D.bundle j)
          rw [proxyVal_card_one v 1 k₀ hk₀_1, proxyVal_card_ne_one v 1 k₀ (by omega)]
          have h32 : (((1 : ℕ) : R) + 2) / (((1 : ℕ) : R) + 1) = (3 : R) / 2 := by norm_num
          rw [h32]
          have hsub := bundleVal_mono hv k₀ (Finset.sdiff_subset : insert g₀ (D.bundle j) \ {h₀} ⊆ insert g₀ (D.bundle j))
          rw [bundleVal_insert v k₀ (D.not_mem_bundle_of_mem_pool hg₀_pool j)] at hsub
          have hg₀_le := g3pa1_size1_good_le hv hD hk₀_1 hg₀_pool
          have hv_nn := bundleVal_nonneg hv k₀ (D.bundle k₀)
          linarith
        -- Apply `exists_subset_source_reaching` on `S₁ = N \ {s, j}` to get `(u₀, p)` reaching `k₀`!
        let S₁ : Finset ι := Finset.univ.filter (fun a => a ≠ s ∧ a ≠ j)
        have hk₀_S₁ : k₀ ∈ S₁ := Finset.mem_filter.mpr ⟨Finset.mem_univ k₀, hk₀_ne_s, hk₀_ne_j⟩
        obtain ⟨u₀, p, hp_pos, hu₀_S₁, hu₀_src, hp_nodup, hp_head, hp_last, hp_S₁, hp_edges⟩ :=
          exists_subset_source_reaching hD.acyc hk₀_S₁
        have hu₀_ne_s : u₀ ≠ s := (Finset.mem_filter.mp hu₀_S₁).2.1
        have hu₀_ne_j : u₀ ≠ j := (Finset.mem_filter.mp hu₀_S₁).2.2
        have hu₀_1 : (D.bundle u₀).card = 1 := hsingle u₀ hu₀_ne_s hu₀_ne_j
        -- `u₀ →* k₀ → j` in `G_r(D)`, so `¬(j → u₀)` by `hD.acyc`!
        have hu₀_reach_k₀ : Relation.ReflTransGen (Envies (proxyVal v 1) D) u₀ k₀ := by
          have hwalk : ∀ (m : ℕ) (hm : m < p.length),
              Relation.ReflTransGen (Envies (proxyVal v 1) D) p[0] p[m] := by
            intro m
            induction m with
            | zero => intro _; exact Relation.ReflTransGen.refl
            | succ m ih =>
              intro hm
              exact Relation.ReflTransGen.tail (ih (Nat.lt_of_succ_lt hm)) (hp_edges m hm)
          have hlast := hwalk (p.length - 1) (Nat.sub_lt hp_pos Nat.one_pos)
          rwa [hp_head, hp_last] at hlast
        have hj_not_env_u₀ : ¬Envies (proxyVal v 1) D j u₀ := by
          intro hj_env
          have htrans : Relation.TransGen (Envies (proxyVal v 1) D) j j :=
            Relation.TransGen.head hj_env (Relation.TransGen.tail' hu₀_reach_k₀ hk₀_env_j)
          exact hD.acyc j htrans
        have hj_u₀_le : bundleVal v j (D.bundle u₀) ≤ ((3 : R) / 2) * bundleVal v j (D.bundle j) := by
          have hnot := hj_not_env_u₀
          change ¬(proxyVal v 1 j (D.bundle j) < proxyVal v 1 j (D.bundle u₀)) at hnot
          push Not at hnot
          rw [proxyVal_card_one v 1 j hu₀_1, proxyVal_card_ne_one v 1 j (by omega)] at hnot
          have h32 : (((1 : ℕ) : R) + 2) / (((1 : ℕ) : R) + 1) = (3 : R) / 2 := by norm_num
          rwa [h32] at hnot
        have hS₁_u₀_le : ∀ a ∈ S₁, bundleVal v a (D.bundle u₀) ≤ bundleVal v a (D.bundle a) := by
          intro a haS₁
          have hnot := hu₀_src a haS₁
          change ¬(proxyVal v 1 a (D.bundle a) < proxyVal v 1 a (D.bundle u₀)) at hnot
          push Not at hnot
          have ha1 : (D.bundle a).card = 1 :=
            hsingle a (Finset.mem_filter.mp haS₁).2.1 (Finset.mem_filter.mp haS₁).2.2
          rwa [proxyVal_card_one v 1 a ha1, proxyVal_card_one v 1 a hu₀_1] at hnot
        -- **Case 5.3**: Check if `v_s(D_{u₀}) ≤ (3/2) * v_s(D_s ∪ Y)`
        by_cases h53 : bundleVal v s (D.bundle u₀) ≤ ((3 : R) / 2) * bundleVal v s (D.bundle s ∪ Y)
        · -- Give `D_s ∪ Y` to `s` and `insert g₀ (D_{u₀})` to `u₀`!
          let bdl3 : ι → Finset γ :=
            Function.update (Function.update D.bundle s (D.bundle s ∪ Y)) u₀ (insert g₀ (D.bundle u₀))
          have hbdl3_u₀ : bdl3 u₀ = insert g₀ (D.bundle u₀) := by simp [bdl3]
          have hbdl3_s : bdl3 s = D.bundle s ∪ Y := by simp [bdl3, hu₀_ne_s.symm]
          have hbdl3_other : ∀ a, a ≠ s → a ≠ u₀ → bdl3 a = D.bundle a := by
            intro a h1 h2; simp [bdl3, h1, h2]
          have hdisj3 : Pairwise (fun a b => Disjoint (bdl3 a) (bdl3 b)) := by
            intro a b hab
            rw [Finset.disjoint_left]; intro x hxa hxb
            have hsrc : ∀ c, x ∈ bdl3 c →
                (c = u₀ ∧ (x = g₀ ∨ x ∈ D.bundle u₀)) ∨
                (c = s ∧ (x ∈ D.bundle s ∨ x ∈ Y)) ∨
                (c ≠ s ∧ c ≠ u₀ ∧ x ∈ D.bundle c) := by
              intro c hxc
              by_cases hcu : c = u₀
              · subst hcu; left; rw [hbdl3_u₀] at hxc; exact ⟨rfl, Finset.mem_insert.mp hxc⟩
              · by_cases hcs : c = s
                · subst hcs; right; left; rw [hbdl3_s] at hxc; exact ⟨rfl, Finset.mem_union.mp hxc⟩
                · right; right; rw [hbdl3_other c hcs hcu] at hxc; exact ⟨hcs, hcu, hxc⟩
            rcases hsrc a hxa with ⟨haeq, hxg | ha⟩ | ⟨haeq, ha | ha⟩ | ⟨has, hau, ha⟩ <;>
              rcases hsrc b hxb with ⟨hbeq, hb | hb⟩ | ⟨hbeq, hb | hb⟩ | ⟨hbs, hbu, hb⟩
            · exact hab (haeq.trans hbeq.symm)
            · exact hab (haeq.trans hbeq.symm)
            · exact D.not_mem_bundle_of_mem_pool hg₀_pool s (hxg ▸ hb)
            · exact (Finset.mem_erase.mp hb).1 hxg
            · exact D.not_mem_bundle_of_mem_pool hg₀_pool b (hxg ▸ hb)
            · exact hab (haeq.trans hbeq.symm)
            · exact hab (haeq.trans hbeq.symm)
            · exact Finset.disjoint_left.mp (D.pairwise_disjoint (haeq ▸ hbeq ▸ hab)) ha hb
            · exact D.not_mem_bundle_of_mem_pool (hY_sub hb) u₀ ha
            · exact Finset.disjoint_left.mp (D.pairwise_disjoint (haeq ▸ hab)) ha hb
            · exact D.not_mem_bundle_of_mem_pool hg₀_pool s (hb ▸ ha)
            · exact Finset.disjoint_left.mp (D.pairwise_disjoint (haeq ▸ hbeq ▸ hab)) ha hb
            · exact hab (haeq.trans hbeq.symm)
            · exact hab (haeq.trans hbeq.symm)
            · exact Finset.disjoint_left.mp (D.pairwise_disjoint (haeq ▸ hab)) ha hb
            · exact (Finset.mem_erase.mp ha).1 hb
            · exact D.not_mem_bundle_of_mem_pool (hY_sub ha) u₀ hb
            · exact hab (haeq.trans hbeq.symm)
            · exact hab (haeq.trans hbeq.symm)
            · exact D.not_mem_bundle_of_mem_pool (hY_sub ha) b hb
            · exact D.not_mem_bundle_of_mem_pool hg₀_pool a (hb ▸ ha)
            · exact Finset.disjoint_left.mp (D.pairwise_disjoint (hbeq ▸ hab)) ha hb
            · exact Finset.disjoint_left.mp (D.pairwise_disjoint (hbeq ▸ hab)) ha hb
            · exact D.not_mem_bundle_of_mem_pool (hY_sub hb) a ha
            · exact Finset.disjoint_left.mp (D.pairwise_disjoint hab) ha hb
          let D3 : PartialAlloc ι γ := ⟨bdl3, hdisj3⟩
          have hge3 : ∀ a, bundleVal v a (D.bundle a) ≤ bundleVal v a (D3.bundle a) := by
            intro a
            by_cases hau : a = u₀
            · subst hau; exact bundleVal_mono hv a (by change D.bundle a ⊆ bdl3 a; rw [hbdl3_u₀]; exact Finset.subset_insert _ _)
            · by_cases has : a = s
              · subst has; exact bundleVal_mono hv a (by change D.bundle a ⊆ bdl3 a; rw [hbdl3_s]; exact Finset.subset_union_left)
              · change bundleVal v a (D.bundle a) ≤ bundleVal v a (bdl3 a); rw [hbdl3_other a has hau]
          have hpool3 : D3.pool ⊆ D.pool \ Mc := by
            intro x hx
            obtain ⟨_, hnot_alloc⟩ := Finset.mem_sdiff.mp hx
            have hxD : x ∈ D.pool := by
              refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, fun halloc => hnot_alloc ?_⟩
              obtain ⟨a, _, hxa⟩ := Finset.mem_biUnion.mp halloc
              refine Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ a, ?_⟩
              change x ∈ bdl3 a
              by_cases hau : a = u₀
              · subst hau; rw [hbdl3_u₀]; exact Finset.mem_insert_of_mem hxa
              · by_cases has : a = s
                · subst has; rw [hbdl3_s]; exact Finset.mem_union_left _ hxa
                · rw [hbdl3_other a has hau]; exact hxa
            refine Finset.mem_sdiff.mpr ⟨hxD, fun hxMc => hnot_alloc ?_⟩
            by_cases hxg : x = g₀
            · subst hxg; exact Finset.mem_biUnion.mpr ⟨u₀, Finset.mem_univ u₀, by change x ∈ bdl3 u₀; rw [hbdl3_u₀]; simp⟩
            · exact Finset.mem_biUnion.mpr ⟨s, Finset.mem_univ s,
                by change x ∈ bdl3 s; rw [hbdl3_s]; exact Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hxg, hxMc⟩)⟩
          have hD3_efx : IsAlphaEFX0 (bundleVal v) ((2 : R) / 3) D3 := by
            intro a b h hh
            by_cases hbu : b = u₀
            · subst hbu
              have hBb : D3.bundle b = insert g₀ (D.bundle b) := hbdl3_u₀
              rw [hBb] at hh ⊢
              obtain ⟨g_u, hg_u⟩ := Finset.card_eq_one.mp hu₀_1
              have hne_gu : g₀ ≠ g_u := fun heq =>
                D.not_mem_bundle_of_mem_pool hg₀_pool b (hg_u ▸ heq ▸ Finset.mem_singleton_self g_u)
              have hrem_cases : insert g₀ (D.bundle b) \ {h} = D.bundle b ∨
                  insert g₀ (D.bundle b) \ {h} = {g₀} := by
                rw [hg_u] at hh ⊢
                rcases Finset.mem_insert.mp hh with rfl | hh2
                · left; ext x
                  simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
                  constructor
                  · rintro ⟨rfl | rfl, hne⟩; exact absurd rfl hne; rfl
                  · rintro rfl; exact ⟨Or.inr rfl, hne_gu.symm⟩
                · rw [Finset.mem_singleton.mp hh2]; right; ext x
                  simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
                  constructor
                  · rintro ⟨rfl | rfl, hne⟩; rfl; exact absurd rfl hne
                  · rintro rfl; exact ⟨Or.inl rfl, hne_gu⟩
              rcases hrem_cases with hrem | hrem
              · rw [hrem]
                by_cases has : a = s
                · subst has
                  have hBa : D3.bundle a = D.bundle a ∪ Y := hbdl3_s
                  rw [hBa]; linarith
                · by_cases haj : a = j
                  · subst haj
                    have hge_j := hge3 a
                    linarith
                  · have h1 := hS₁_u₀_le a (Finset.mem_filter.mpr ⟨Finset.mem_univ a, has, haj⟩)
                    have hge_a := hge3 a
                    have hv_nn := bundleVal_nonneg hv a (D.bundle a)
                    linarith
              · rw [hrem, bundleVal_singleton]
                have h1 := g3pa1_pool_le_bundle hv hD a hg₀_pool
                have hge_a := hge3 a
                have hv_nn := bundleVal_nonneg hv a (D.bundle a)
                linarith
            · by_cases hbs : b = s
              · subst hbs
                have hBb : D3.bundle b = D.bundle b ∪ Y := hbdl3_s
                rw [hBb] at hh ⊢
                exact le_trans (g3pa1_dump_pair_to_source_efx hv hD hs hY_sub hY_card a
                  (fun _ => hreach_all a) hh) (hge3 a)
              · have hBb : D3.bundle b = D.bundle b := hbdl3_other b hbs hbu
                rw [hBb] at hh ⊢
                exact le_trans (g3pa1_isTwoThirdsEFX0 hv hD a b h hh) (hge3 a)
          exact g3pa1_complete_of_no_contested hv hpool3 hge3 hD3_efx
        · -- Case 5.3 failed: `((3 : R) / 2) * v_s(D_s ∪ Y) < v_s(D_{u₀})`
          push Not at h53
          -- **Case 5.4**: Check if `v_j(D_s ∪ Y) ≤ v_j(D_j)`
          by_cases h54 : bundleVal v j (D.bundle s ∪ Y) ≤ bundleVal v j (D.bundle j)
          · -- Give ALL of `Mc` to `s`!
            let bdl4 : ι → Finset γ := Function.update D.bundle s (D.bundle s ∪ Mc)
            have hdisj4 : Pairwise (fun a b => Disjoint (bdl4 a) (bdl4 b)) := by
              intro a b hab
              by_cases has : a = s
              · subst has
                simp only [bdl4, Function.update_self, Function.update_of_ne hab.symm]
                rw [Finset.disjoint_left]; intro x hx hxb
                rcases Finset.mem_union.mp hx with hxs | hxMc
                · exact Finset.disjoint_left.mp (D.pairwise_disjoint hab) hxs hxb
                · exact D.not_mem_bundle_of_mem_pool (hMc_sub hxMc) b hxb
              · by_cases hbs : b = s
                · subst hbs
                  simp only [bdl4, Function.update_self, Function.update_of_ne has]
                  rw [Finset.disjoint_right]; intro x hx hxa
                  rcases Finset.mem_union.mp hx with hxs | hxMc
                  · exact Finset.disjoint_left.mp (D.pairwise_disjoint hab) hxa hxs
                  · exact D.not_mem_bundle_of_mem_pool (hMc_sub hxMc) a hxa
                · simp only [bdl4, Function.update_of_ne has, Function.update_of_ne hbs]
                  exact D.pairwise_disjoint hab
            let D4 : PartialAlloc ι γ := ⟨bdl4, hdisj4⟩
            have hge4 : ∀ a, bundleVal v a (D.bundle a) ≤ bundleVal v a (D4.bundle a) := by
              intro a
              by_cases has : a = s
              · subst has; exact bundleVal_mono hv a (by change D.bundle a ⊆ bdl4 a; simp [bdl4])
              · simp [D4, bdl4, has]
            have hpool4 : D4.pool ⊆ D.pool \ Mc := by
              intro x hx
              obtain ⟨_, hnot_alloc⟩ := Finset.mem_sdiff.mp hx
              have hxD : x ∈ D.pool := by
                refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, fun halloc => hnot_alloc ?_⟩
                obtain ⟨a, _, hxa⟩ := Finset.mem_biUnion.mp halloc
                refine Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ a, ?_⟩
                by_cases has : a = s
                · subst has; change x ∈ bdl4 a; simp [bdl4, hxa]
                · change x ∈ bdl4 a; simp [bdl4, has, hxa]
              exact Finset.mem_sdiff.mpr ⟨hxD, fun hxMc => hnot_alloc
                (Finset.mem_biUnion.mpr ⟨s, Finset.mem_univ s, by change x ∈ bdl4 s; simp [bdl4, hxMc]⟩)⟩
            have hD4_efx : IsAlphaEFX0 (bundleVal v) ((2 : R) / 3) D4 := by
              intro a b h hh
              by_cases hbs : b = s
              · subst hbs
                have hBb : D4.bundle b = D.bundle b ∪ Mc := by simp [D4, bdl4]
                rw [hBb] at hh ⊢
                by_cases has : a = b
                · subst has
                  have hsub := bundleVal_mono hv a (Finset.sdiff_subset : (D.bundle a ∪ Mc) \ {h} ⊆ D.bundle a ∪ Mc)
                  rw [hBb]; have hv_nn := bundleVal_nonneg hv a (D.bundle a ∪ Mc); linarith
                · by_cases haj : a = j
                  · subst haj
                    have hsub := bundleVal_mono hv a (Finset.sdiff_subset : (D.bundle b ∪ Mc) \ {h} ⊆ D.bundle b ∪ Mc)
                    have hunion_eq : D.bundle b ∪ Mc = insert g₀ (D.bundle b ∪ Y) := by
                      ext x; simp only [Y, Finset.mem_union, Finset.mem_insert, Finset.mem_erase]
                      constructor
                      · rintro (hxs | hxMc)
                        · exact Or.inr (Or.inl hxs)
                        · by_cases hxg : x = g₀
                          · exact Or.inl hxg
                          · exact Or.inr (Or.inr ⟨hxg, hxMc⟩)
                      · rintro (rfl | hxs | ⟨_, hxMc⟩)
                        · exact Or.inr hg₀_Mc
                        · exact Or.inl hxs
                        · exact Or.inr hxMc
                    have hg₀_not_UY : g₀ ∉ D.bundle b ∪ Y := by
                      intro hm
                      rcases Finset.mem_union.mp hm with hxs | hxY
                      · exact D.not_mem_bundle_of_mem_pool hg₀_pool b hxs
                      · exact (Finset.mem_erase.mp hxY).1 rfl
                    rw [hunion_eq, bundleVal_insert v a hg₀_not_UY] at hsub
                    rw [hunion_eq]
                    have hg₀_crit_j := g3pa1_size2_no_crit hD hj2 hg₀_pool
                    have hge_a := hge4 a
                    linarith
                  · -- `a ∈ S₁`: `(D_s ∪ Mc) \ {h}` has 4 goods = 2 pairs in `D_s ∪ D.pool`
                    have ha1 : (D.bundle a).card = 1 := hsingle a has haj
                    have hs2 : (D.bundle b).card = 2 := hD.source_size b hs
                    have hdisj_sMc : Disjoint (D.bundle b) Mc := by
                      rw [Finset.disjoint_right]; intro x hx; exact D.not_mem_bundle_of_mem_pool (hMc_sub hx) b
                    let rem := (D.bundle b ∪ Mc) \ {h}
                    have hrem_card : rem.card = 4 := by
                      rw [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr hh), Finset.card_singleton,
                        Finset.card_union_of_disjoint hdisj_sMc, hs2, hmc]
                    have hrem_sub : rem ⊆ D.bundle b ∪ D.pool := by
                      intro x hx
                      rcases Finset.mem_union.mp (Finset.sdiff_subset hx) with hxs | hxMc
                      · exact Finset.mem_union_left _ hxs
                      · exact Finset.mem_union_right _ (hMc_sub hxMc)
                    obtain ⟨P, hP_sub, hP_card⟩ := Finset.exists_subset_card_eq (show 2 ≤ rem.card by omega)
                    let Q := rem \ P
                    have hQ_card : Q.card = 2 := by rw [Finset.card_sdiff_of_subset hP_sub]; omega
                    have hsum_eq : bundleVal v a rem = bundleVal v a P + bundleVal v a Q := by
                      rw [← Finset.union_sdiff_of_subset hP_sub, bundleVal_union_of_disjoint v a Finset.disjoint_sdiff]
                    have hP_le := g3pa1_size1_pair_src_pool hv hD hs (hreach_all a) ha1 (hP_sub.trans hrem_sub) (le_of_eq hP_card)
                    have hQ_le := g3pa1_size1_pair_src_pool hv hD hs (hreach_all a) ha1 (Finset.sdiff_subset.trans hrem_sub) (le_of_eq hQ_card)
                    have hge_a := hge4 a
                    have hv_nn := bundleVal_nonneg hv a (D.bundle a)
                    linarith
              · have hBb : D4.bundle b = D.bundle b := by simp [D4, bdl4, hbs]
                rw [hBb] at hh ⊢
                exact le_trans (g3pa1_isTwoThirdsEFX0 hv hD a b h hh) (hge4 a)
            exact g3pa1_complete_of_no_contested hv hpool4 hge4 hD4_efx
          · -- **Case 5.5 (Generalized Path-Shift Swap!)**:
            -- `v_j(D_j) < v_j(D_s ∪ Y)` and `(3/2) * v_s(D_s ∪ Y) < v_s(D_{u₀})`!
            push Not at h54
            obtain ⟨x₁, x₂, hx_ne, hDj_eq⟩ := Finset.card_eq_two.mp hj2
            -- Order `D.bundle j = {b₁, b₂}` so `v k₀ b₂ ≤ v k₀ b₁`
            have hex_ord : ∃ b₁ b₂ : γ, b₁ ≠ b₂ ∧ D.bundle j = {b₁, b₂} ∧ v k₀ b₂ ≤ v k₀ b₁ := by
              rcases le_total (v k₀ x₂) (v k₀ x₁) with hle | hle
              · exact ⟨x₁, x₂, hx_ne, hDj_eq, hle⟩
              · exact ⟨x₂, x₁, hx_ne.symm, by rw [hDj_eq, Finset.pair_comm], hle⟩
            obtain ⟨b₁, b₂, hb_ne, hDj_pair, hb_ord⟩ := hex_ord
            have hb₁_j : b₁ ∈ D.bundle j := by rw [hDj_pair]; simp
            have hb₂_j : b₂ ∈ D.bundle j := by rw [hDj_pair]; simp
            have hg₀_ne_b₁ : g₀ ≠ b₁ := fun heq => D.not_mem_bundle_of_mem_pool hg₀_pool j (heq ▸ hb₁_j)
            have hg₀_ne_b₂ : g₀ ≠ b₂ := fun heq => D.not_mem_bundle_of_mem_pool hg₀_pool j (heq ▸ hb₂_j)
            -- Key improvement for `k₀`: `v_{k₀}(D_{k₀}) ≤ v_{k₀}({b₁, g₀})`!
            have hk₀_imp : bundleVal v k₀ (D.bundle k₀) ≤ bundleVal v k₀ {b₁, g₀} := by
              have hval_b1g : bundleVal v k₀ {b₁, g₀} = v k₀ b₁ + v k₀ g₀ := by
                rw [bundleVal_insert v k₀ (by simp [hg₀_ne_b₁.symm]), bundleVal_singleton]
              rw [hval_b1g]
              have hins_eq : insert g₀ (D.bundle j) = {g₀, b₁, b₂} := by rw [hDj_pair]
              rw [hins_eq] at hh₀_mem hk₀_fail_D
              have hrem_bound : bundleVal v k₀ ({g₀, b₁, b₂} \ {h₀}) ≤ v k₀ b₁ + v k₀ b₂ ∨
                  bundleVal v k₀ ({g₀, b₁, b₂} \ {h₀}) ≤ v k₀ b₁ + v k₀ g₀ := by
                rcases Finset.mem_insert.mp hh₀_mem with hh0g | hh1
                · rw [hh0g]; left
                  have hsub : ({g₀, b₁, b₂} : Finset γ) \ {g₀} ⊆ {b₁, b₂} := by
                    intro x hx; obtain ⟨hx1, hx2⟩ := Finset.mem_sdiff.mp hx
                    rcases Finset.mem_insert.mp hx1 with hxg | hrest
                    · exact absurd (by rw [hxg]; exact Finset.mem_singleton_self _) hx2
                    · exact hrest
                  calc
                    bundleVal v k₀ ({g₀, b₁, b₂} \ {g₀}) ≤ bundleVal v k₀ {b₁, b₂} := bundleVal_mono hv k₀ hsub
                    _ = v k₀ b₁ + v k₀ b₂ := by rw [bundleVal_insert v k₀ (by simp [hb_ne]), bundleVal_singleton]
                · rcases Finset.mem_insert.mp hh1 with hh0b1 | hh2
                  · rw [hh0b1]; right
                    have hsub : ({g₀, b₁, b₂} : Finset γ) \ {b₁} ⊆ {g₀, b₂} := by
                      intro x hx; obtain ⟨hx1, hx2⟩ := Finset.mem_sdiff.mp hx
                      rcases Finset.mem_insert.mp hx1 with hxg | hrest
                      · rw [hxg]; exact Finset.mem_insert_self _ _
                      · rcases Finset.mem_insert.mp hrest with hxb1 | h2
                        · exact absurd (by rw [hxb1]; exact Finset.mem_singleton_self _) hx2
                        · exact Finset.mem_insert_of_mem h2
                    calc
                      bundleVal v k₀ ({g₀, b₁, b₂} \ {b₁}) ≤ bundleVal v k₀ {g₀, b₂} := bundleVal_mono hv k₀ hsub
                      _ = v k₀ g₀ + v k₀ b₂ := by rw [bundleVal_insert v k₀ (by simp [hg₀_ne_b₂]), bundleVal_singleton]
                      _ ≤ v k₀ b₁ + v k₀ g₀ := by linarith
                  · rw [Finset.mem_singleton.mp hh2]; right
                    have hsub : ({g₀, b₁, b₂} : Finset γ) \ {b₂} ⊆ {g₀, b₁} := by
                      intro x hx; obtain ⟨hx1, hx2⟩ := Finset.mem_sdiff.mp hx
                      rcases Finset.mem_insert.mp hx1 with hxg | hrest
                      · rw [hxg]; exact Finset.mem_insert_self _ _
                      · rcases Finset.mem_insert.mp hrest with hxb1 | h2
                        · rw [hxb1]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
                        · exact absurd h2 hx2
                    calc
                      bundleVal v k₀ ({g₀, b₁, b₂} \ {b₂}) ≤ bundleVal v k₀ {g₀, b₁} := bundleVal_mono hv k₀ hsub
                      _ = v k₀ g₀ + v k₀ b₁ := by rw [bundleVal_insert v k₀ (by simp [hg₀_ne_b₁]), bundleVal_singleton]
                      _ = v k₀ b₁ + v k₀ g₀ := add_comm _ _
              have hv_nn := bundleVal_nonneg hv k₀ (D.bundle k₀)
              rcases hrem_bound with h1 | h2 <;> linarith
            -- Define the Case 5.5 allocation `D5`:
            -- `j ↦ D_s ∪ Y`, `s ↦ insert b₂ D_{u₀}`, `p[r] ↦ D_{p[r+1]}` (`r < t`), `k₀ = p[t] ↦ {b₁, g₀}`, others unchanged!
            let t : ℕ := p.length - 1
            have ht_lt : t < p.length := Nat.sub_lt hp_pos Nat.one_pos
            have hp_last' : p[t] = k₀ := hp_last
            have hget_idx : ∀ a (ha : a ∈ p), p[p.idxOf a]'(List.idxOf_lt_length_of_mem ha) = a :=
              fun a ha => List.getElem_idxOf (List.idxOf_lt_length_of_mem ha)
            have hidx_succ_lt : ∀ a, a ≠ k₀ → ∀ (ha : a ∈ p), p.idxOf a + 1 < p.length := by
              intro a hak ha
              have hlt_a := List.idxOf_lt_length_of_mem ha
              by_contra hge
              have hrt : p.idxOf a = t := by omega
              have h1 : p[p.idxOf a]'hlt_a = p[t]'ht_lt := by congr 1
              rw [hget_idx a ha, hp_last'] at h1
              exact hak h1
            have hs_not_p : s ∉ p := by
              intro hsp
              have hmem := hp_S₁ (p.idxOf s) (List.idxOf_lt_length_of_mem hsp)
              rw [hget_idx s hsp] at hmem
              exact (Finset.mem_filter.mp hmem).2.1 rfl
            have hj_not_p : j ∉ p := by
              intro hjp
              have hmem := hp_S₁ (p.idxOf j) (List.idxOf_lt_length_of_mem hjp)
              rw [hget_idx j hjp] at hmem
              exact (Finset.mem_filter.mp hmem).2.2 rfl
            let bdl5 : ι → Finset γ := fun a =>
              if a = j then D.bundle s ∪ Y
              else if a = s then insert b₂ (D.bundle u₀)
              else if a = k₀ then {b₁, g₀}
              else if ha : a ∈ p then
                if hr1 : p.idxOf a + 1 < p.length then D.bundle p[p.idxOf a + 1] else D.bundle a
              else D.bundle a
            -- Source index for regular/shifted agents `a ∉ {j, s, k₀}`
            let src5 : ι → ι := fun a =>
              if ha : a ∈ p then
                if hr1 : p.idxOf a + 1 < p.length then p[p.idxOf a + 1] else a
              else a
            have hbdl5_j : bdl5 j = D.bundle s ∪ Y := by simp [bdl5]
            have hbdl5_s : bdl5 s = insert b₂ (D.bundle u₀) := by simp [bdl5, hjs.symm]
            have hbdl5_k : bdl5 k₀ = {b₁, g₀} := by simp [bdl5, hk₀_ne_j, hk₀_ne_s]
            have hbdl5_reg : ∀ a, a ≠ j → a ≠ s → a ≠ k₀ → bdl5 a = D.bundle (src5 a) := by
              intro a haj has hak
              by_cases hap : a ∈ p
              · have hr1 := hidx_succ_lt a hak hap
                simp only [bdl5, src5, haj, has, hak, ↓reduceIte, hap, ↓reduceDIte, hr1]
              · simp only [bdl5, src5, haj, has, hak, ↓reduceIte, hap, ↓reduceDIte]
            have hsrc5_ne : ∀ a, a ≠ j → a ≠ s → a ≠ k₀ →
                src5 a ≠ s ∧ src5 a ≠ j ∧ src5 a ≠ u₀ := by
              intro a haj has hak
              by_cases hap : a ∈ p
              · have hr1 := hidx_succ_lt a hak hap
                simp only [src5, hap, ↓reduceDIte, hr1]
                have hmem := hp_S₁ (p.idxOf a + 1) hr1
                refine ⟨(Finset.mem_filter.mp hmem).2.1, (Finset.mem_filter.mp hmem).2.2, ?_⟩
                intro heq
                rw [← hp_head] at heq
                have hfin := (List.nodup_iff_injective_getElem.mp hp_nodup)
                  (a₁ := ⟨p.idxOf a + 1, hr1⟩) (a₂ := ⟨0, hp_pos⟩) heq
                have : p.idxOf a + 1 = 0 := congrArg Fin.val hfin
                omega
              · simp only [src5, hap, ↓reduceDIte]
                exact ⟨has, haj, fun heq => hap (heq ▸ hp_head ▸ List.getElem_mem hp_pos)⟩
            have hsrc5_inj : ∀ a b, a ≠ j → a ≠ s → a ≠ k₀ → b ≠ j → b ≠ s → b ≠ k₀ →
                src5 a = src5 b → a = b := by
              intro a b _ _ hak _ _ hbk heq
              by_cases hap : a ∈ p <;> by_cases hbp : b ∈ p
              · have hra := hidx_succ_lt a hak hap
                have hrb := hidx_succ_lt b hbk hbp
                simp only [src5, hap, hbp, ↓reduceDIte, hra, hrb] at heq
                have hfin := (List.nodup_iff_injective_getElem.mp hp_nodup)
                  (a₁ := ⟨p.idxOf a + 1, hra⟩) (a₂ := ⟨p.idxOf b + 1, hrb⟩) heq
                have hval : p.idxOf a + 1 = p.idxOf b + 1 := congrArg Fin.val hfin
                have hidx_eq : p.idxOf a = p.idxOf b := by omega
                rw [← hget_idx a hap, ← hget_idx b hbp]
                congr 1
              · have hra := hidx_succ_lt a hak hap
                simp only [src5, hap, hbp, ↓reduceDIte, hra] at heq
                exact absurd (heq ▸ List.getElem_mem hra) hbp
              · have hrb := hidx_succ_lt b hbk hbp
                simp only [src5, hap, hbp, ↓reduceDIte, hrb] at heq
                exact absurd (heq.symm ▸ List.getElem_mem hrb) hap
              · simpa [src5, hap, hbp] using heq
            have hdisj5 : Pairwise (fun a b => Disjoint (bdl5 a) (bdl5 b)) := by
              intro a b hab
              rw [Finset.disjoint_left]; intro x hxa hxb
              have hcls : ∀ c, x ∈ bdl5 c →
                  (c = j ∧ (x ∈ D.bundle s ∨ x ∈ Y)) ∨
                  (c = s ∧ (x = b₂ ∨ x ∈ D.bundle u₀)) ∨
                  (c = k₀ ∧ (x = b₁ ∨ x = g₀)) ∨
                  (c ≠ j ∧ c ≠ s ∧ c ≠ k₀ ∧ x ∈ D.bundle (src5 c)) := by
                intro c hxc
                by_cases hcj : c = j
                · subst hcj; left; rw [hbdl5_j] at hxc; exact ⟨rfl, Finset.mem_union.mp hxc⟩
                · by_cases hcs : c = s
                  · subst hcs; right; left; rw [hbdl5_s] at hxc; exact ⟨rfl, Finset.mem_insert.mp hxc⟩
                  · by_cases hck : c = k₀
                    · subst hck; right; right; left; rw [hbdl5_k] at hxc
                      exact ⟨rfl, by simpa only [Finset.mem_insert, Finset.mem_singleton] using hxc⟩
                    · right; right; right; rw [hbdl5_reg c hcj hcs hck] at hxc; exact ⟨hcj, hcs, hck, hxc⟩
              rcases hcls a hxa with ⟨haeq, ha | ha⟩ | ⟨haeq, hxb2 | ha⟩ | ⟨haeq, hxb1 | hxg0⟩ | ⟨haj, has, hak, ha⟩ <;>
                rcases hcls b hxb with ⟨hbeq, hb | hb⟩ | ⟨hbeq, hb | hb⟩ | ⟨hbeq, hb | hb⟩ | ⟨hbj, hbs, hbk, hb⟩
              · exact hab (haeq.trans hbeq.symm)
              · exact hab (haeq.trans hbeq.symm)
              · exact Finset.disjoint_left.mp (D.pairwise_disjoint hjs.symm) ha (hb ▸ hb₂_j)
              · exact Finset.disjoint_left.mp (D.pairwise_disjoint hu₀_ne_s.symm) ha hb
              · exact Finset.disjoint_left.mp (D.pairwise_disjoint hjs.symm) ha (hb ▸ hb₁_j)
              · exact D.not_mem_bundle_of_mem_pool hg₀_pool s (hb ▸ ha)
              · exact Finset.disjoint_left.mp (D.pairwise_disjoint (hsrc5_ne b hbj hbs hbk).1.symm) ha hb
              · exact hab (haeq.trans hbeq.symm)
              · exact hab (haeq.trans hbeq.symm)
              · exact D.not_mem_bundle_of_mem_pool (hY_sub ha) j (hb ▸ hb₂_j)
              · exact D.not_mem_bundle_of_mem_pool (hY_sub ha) u₀ hb
              · exact D.not_mem_bundle_of_mem_pool (hY_sub ha) j (hb ▸ hb₁_j)
              · exact (Finset.mem_erase.mp ha).1 hb
              · exact D.not_mem_bundle_of_mem_pool (hY_sub ha) (src5 b) hb
              · exact Finset.disjoint_left.mp (D.pairwise_disjoint hjs) hb₂_j (hxb2 ▸ hb)
              · exact D.not_mem_bundle_of_mem_pool (hY_sub hb) j (hxb2 ▸ hb₂_j)
              · exact hab (haeq.trans hbeq.symm)
              · exact hab (haeq.trans hbeq.symm)
              · exact hb_ne (hxb2.symm.trans hb).symm
              · exact hg₀_ne_b₂ (hxb2.symm.trans hb).symm
              · exact Finset.disjoint_left.mp (D.pairwise_disjoint (hsrc5_ne b hbj hbs hbk).2.1.symm) hb₂_j (hxb2 ▸ hb)
              · exact Finset.disjoint_left.mp (D.pairwise_disjoint hu₀_ne_s) ha hb
              · exact D.not_mem_bundle_of_mem_pool (hY_sub hb) u₀ ha
              · exact hab (haeq.trans hbeq.symm)
              · exact hab (haeq.trans hbeq.symm)
              · exact Finset.disjoint_left.mp (D.pairwise_disjoint hu₀_ne_j) ha (hb ▸ hb₁_j)
              · exact D.not_mem_bundle_of_mem_pool hg₀_pool u₀ (hb ▸ ha)
              · exact Finset.disjoint_left.mp (D.pairwise_disjoint (hsrc5_ne b hbj hbs hbk).2.2.symm) ha hb
              · exact Finset.disjoint_left.mp (D.pairwise_disjoint hjs) hb₁_j (hxb1 ▸ hb)
              · exact D.not_mem_bundle_of_mem_pool (hY_sub hb) j (hxb1 ▸ hb₁_j)
              · exact hb_ne (hxb1.symm.trans hb)
              · exact Finset.disjoint_left.mp (D.pairwise_disjoint hu₀_ne_j.symm) hb₁_j (hxb1 ▸ hb)
              · exact hab (haeq.trans hbeq.symm)
              · exact hab (haeq.trans hbeq.symm)
              · exact Finset.disjoint_left.mp (D.pairwise_disjoint (hsrc5_ne b hbj hbs hbk).2.1.symm) hb₁_j (hxb1 ▸ hb)
              · exact D.not_mem_bundle_of_mem_pool hg₀_pool s (hxg0 ▸ hb)
              · exact (Finset.mem_erase.mp hb).1 hxg0
              · exact hg₀_ne_b₂ (hxg0.symm.trans hb)
              · exact D.not_mem_bundle_of_mem_pool hg₀_pool u₀ (hxg0 ▸ hb)
              · exact hab (haeq.trans hbeq.symm)
              · exact hab (haeq.trans hbeq.symm)
              · exact D.not_mem_bundle_of_mem_pool hg₀_pool (src5 b) (hxg0 ▸ hb)
              · exact Finset.disjoint_left.mp (D.pairwise_disjoint (hsrc5_ne a haj has hak).1) ha hb
              · exact D.not_mem_bundle_of_mem_pool (hY_sub hb) (src5 a) ha
              · exact Finset.disjoint_left.mp (D.pairwise_disjoint (hsrc5_ne a haj has hak).2.1) ha (hb ▸ hb₂_j)
              · exact Finset.disjoint_left.mp (D.pairwise_disjoint (hsrc5_ne a haj has hak).2.2) ha hb
              · exact Finset.disjoint_left.mp (D.pairwise_disjoint (hsrc5_ne a haj has hak).2.1) ha (hb ▸ hb₁_j)
              · exact D.not_mem_bundle_of_mem_pool hg₀_pool (src5 a) (hb ▸ ha)
              · exact Finset.disjoint_left.mp
                  (D.pairwise_disjoint (fun heq => hab (hsrc5_inj a b haj has hak hbj hbs hbk heq))) ha hb
            let D5 : PartialAlloc ι γ := ⟨bdl5, hdisj5⟩
            have hge5 : ∀ a, bundleVal v a (D.bundle a) ≤ bundleVal v a (D5.bundle a) := by
              intro a
              by_cases haj : a = j
              · subst haj; change bundleVal v a (D.bundle a) ≤ bundleVal v a (bdl5 a)
                rw [hbdl5_j]; exact le_of_lt h54
              · by_cases has : a = s
                · subst has; change bundleVal v a (D.bundle a) ≤ bundleVal v a (bdl5 a)
                  rw [hbdl5_s]
                  have hsub1 : bundleVal v a (D.bundle a) ≤ bundleVal v a (D.bundle a ∪ Y) :=
                    bundleVal_mono hv a Finset.subset_union_left
                  have hsub2 : bundleVal v a (D.bundle u₀) ≤ bundleVal v a (insert b₂ (D.bundle u₀)) :=
                    bundleVal_mono hv a (Finset.subset_insert _ _)
                  have hv_nn := bundleVal_nonneg hv a (D.bundle a)
                  linarith
                · by_cases hak : a = k₀
                  · subst hak; change bundleVal v a (D.bundle a) ≤ bundleVal v a (bdl5 a)
                    rw [hbdl5_k]; exact hk₀_imp
                  · change bundleVal v a (D.bundle a) ≤ bundleVal v a (bdl5 a)
                    rw [hbdl5_reg a haj has hak]
                    by_cases hap : a ∈ p
                    · have hra := hidx_succ_lt a hak hap
                      have hstep := hp_edges (p.idxOf a) hra
                      rw [hget_idx a hap] at hstep
                      have ha1 : (D.bundle a).card = 1 := hsingle a has haj
                      have hnext_S₁ := hp_S₁ (p.idxOf a + 1) hra
                      have hnext1 : (D.bundle p[p.idxOf a + 1]).card = 1 :=
                        hsingle _ (Finset.mem_filter.mp hnext_S₁).2.1 (Finset.mem_filter.mp hnext_S₁).2.2
                      change proxyVal v 1 a (D.bundle a) < proxyVal v 1 a (D.bundle p[p.idxOf a + 1]) at hstep
                      rw [proxyVal_card_one v 1 a ha1, proxyVal_card_one v 1 a hnext1] at hstep
                      simp only [src5, hap, ↓reduceDIte, hra]
                      exact le_of_lt hstep
                    · simp only [src5, hap, ↓reduceDIte]; exact le_rfl
            have hpool5 : D5.pool ⊆ D.pool \ Mc := by
              intro x hx
              obtain ⟨_, hnot_alloc⟩ := Finset.mem_sdiff.mp hx
              have hxD : x ∈ D.pool := by
                refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, fun halloc => hnot_alloc ?_⟩
                obtain ⟨c, _, hxc⟩ := Finset.mem_biUnion.mp halloc
                by_cases hcs : c = s
                · subst hcs
                  exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j,
                    by change x ∈ bdl5 j; rw [hbdl5_j]; exact Finset.mem_union_left _ hxc⟩
                · by_cases hcj : c = j
                  · subst hcj
                    rw [hDj_pair] at hxc
                    rcases Finset.mem_insert.mp hxc with hxb1 | hx2
                    · exact Finset.mem_biUnion.mpr ⟨k₀, Finset.mem_univ k₀,
                        by change x ∈ bdl5 k₀; rw [hbdl5_k, hxb1]; simp⟩
                    · exact Finset.mem_biUnion.mpr ⟨s, Finset.mem_univ s,
                        by change x ∈ bdl5 s; rw [hbdl5_s, Finset.mem_singleton.mp hx2]; simp⟩
                  · by_cases hcu : c = u₀
                    · subst hcu
                      exact Finset.mem_biUnion.mpr ⟨s, Finset.mem_univ s,
                        by change x ∈ bdl5 s; rw [hbdl5_s]; exact Finset.mem_insert_of_mem hxc⟩
                    · by_cases hcp : c ∈ p
                      · have hidx_pos : 0 < p.idxOf c := by
                          by_contra h0
                          have hidx0 : p.idxOf c = 0 := by omega
                          have h1 : p[p.idxOf c]'(List.idxOf_lt_length_of_mem hcp) = p[0]'hp_pos := by congr 1
                          rw [hget_idx c hcp, hp_head] at h1
                          exact hcu h1
                        let prev := p[p.idxOf c - 1]'(by have := List.idxOf_lt_length_of_mem hcp; omega)
                        have hprev_S₁ := hp_S₁ (p.idxOf c - 1) (by have := List.idxOf_lt_length_of_mem hcp; omega)
                        have hprev_ne_s : prev ≠ s := (Finset.mem_filter.mp hprev_S₁).2.1
                        have hprev_ne_j : prev ≠ j := (Finset.mem_filter.mp hprev_S₁).2.2
                        have hprev_idx : p.idxOf prev = p.idxOf c - 1 :=
                          List.Nodup.idxOf_getElem hp_nodup (p.idxOf c - 1) (by have := List.idxOf_lt_length_of_mem hcp; omega)
                        have hprev_ne_k : prev ≠ k₀ := by
                          intro heq
                          rw [← hp_last'] at heq
                          have hfin := (List.nodup_iff_injective_getElem.mp hp_nodup)
                            (a₁ := ⟨p.idxOf c - 1, by have := List.idxOf_lt_length_of_mem hcp; omega⟩)
                            (a₂ := ⟨t, ht_lt⟩) heq
                          have : p.idxOf c - 1 = t := congrArg Fin.val hfin
                          have := List.idxOf_lt_length_of_mem hcp
                          omega
                        have hprev_mem : prev ∈ p := List.getElem_mem (by have := List.idxOf_lt_length_of_mem hcp; omega)
                        have hprev_bdl : bdl5 prev = D.bundle c := by
                          rw [hbdl5_reg prev hprev_ne_j hprev_ne_s hprev_ne_k]
                          have hr1 := hidx_succ_lt prev hprev_ne_k hprev_mem
                          simp only [src5, hprev_mem, ↓reduceDIte, hr1]
                          have heq_idx : p.idxOf prev + 1 = p.idxOf c := by omega
                          have h1 : p[p.idxOf prev + 1]'hr1 = p[p.idxOf c]'(List.idxOf_lt_length_of_mem hcp) := by congr 1
                          rw [h1, hget_idx c hcp]
                        exact Finset.mem_biUnion.mpr ⟨prev, Finset.mem_univ prev, by change x ∈ bdl5 prev; rw [hprev_bdl]; exact hxc⟩
                      · have hck : c ≠ k₀ := fun heq => hcp (heq ▸ hp_last ▸ List.getElem_mem ht_lt)
                        exact Finset.mem_biUnion.mpr ⟨c, Finset.mem_univ c, by
                          change x ∈ bdl5 c; rw [hbdl5_reg c hcj hcs hck]
                          simp only [src5, hcp, ↓reduceDIte]; exact hxc⟩
              refine Finset.mem_sdiff.mpr ⟨hxD, fun hxMc => hnot_alloc ?_⟩
              by_cases hxg : x = g₀
              · subst hxg
                exact Finset.mem_biUnion.mpr ⟨k₀, Finset.mem_univ k₀, by change x ∈ bdl5 k₀; rw [hbdl5_k]; simp⟩
              · exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j,
                  by change x ∈ bdl5 j; rw [hbdl5_j]; exact Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hxg, hxMc⟩)⟩
            have hD5_efx : IsAlphaEFX0 (bundleVal v) ((2 : R) / 3) D5 := by
              intro a b h hh
              by_cases hbj : b = j
              · subst hbj
                have hBb : D5.bundle b = D.bundle s ∪ Y := hbdl5_j
                rw [hBb] at hh ⊢
                by_cases haj : a = b
                · subst haj
                  have hsub := bundleVal_mono hv a (Finset.sdiff_subset : (D.bundle s ∪ Y) \ {h} ⊆ D.bundle s ∪ Y)
                  rw [hBb]; have hv_nn := bundleVal_nonneg hv a (D.bundle s ∪ Y); linarith
                · by_cases has : a = s
                  · subst has
                    have hsub := bundleVal_mono hv a (Finset.sdiff_subset : (D.bundle a ∪ Y) \ {h} ⊆ D.bundle a ∪ Y)
                    have hBa : D5.bundle a = insert b₂ (D.bundle u₀) := hbdl5_s
                    rw [hBa]
                    have hsub_u₀ := bundleVal_mono hv a (Finset.subset_insert b₂ (D.bundle u₀))
                    have hv_nn := bundleVal_nonneg hv a (D.bundle a ∪ Y)
                    linarith
                  · exact le_trans (g3pa1_dump_pair_to_source_efx hv hD hs hY_sub hY_card a
                      (fun _ => hreach_all a) hh) (hge5 a)
              · by_cases hbs : b = s
                · subst hbs
                  have hBb : D5.bundle b = insert b₂ (D.bundle u₀) := hbdl5_s
                  rw [hBb] at hh ⊢
                  by_cases has : a = b
                  · subst has
                    have hsub := bundleVal_mono hv a (Finset.sdiff_subset : insert b₂ (D.bundle u₀) \ {h} ⊆ insert b₂ (D.bundle u₀))
                    rw [hBb]; have hv_nn := bundleVal_nonneg hv a (insert b₂ (D.bundle u₀)); linarith
                  · obtain ⟨g_u, hg_u⟩ := Finset.card_eq_one.mp hu₀_1
                    have hne_b₂ : b₂ ≠ g_u := fun heq =>
                      Finset.disjoint_left.mp (D.pairwise_disjoint hu₀_ne_j.symm) hb₂_j (hg_u ▸ heq ▸ Finset.mem_singleton_self g_u)
                    have hrem_cases : insert b₂ (D.bundle u₀) \ {h} = D.bundle u₀ ∨
                        insert b₂ (D.bundle u₀) \ {h} = {b₂} := by
                      rw [hg_u] at hh ⊢
                      rcases Finset.mem_insert.mp hh with rfl | hh2
                      · left; ext x
                        simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
                        constructor
                        · rintro ⟨rfl | rfl, hne⟩; exact absurd rfl hne; rfl
                        · rintro rfl; exact ⟨Or.inr rfl, hne_b₂.symm⟩
                      · rw [Finset.mem_singleton.mp hh2]; right; ext x
                        simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
                        constructor
                        · rintro ⟨rfl | rfl, hne⟩; rfl; exact absurd rfl hne
                        · rintro rfl; exact ⟨Or.inl rfl, hne_b₂⟩
                    rcases hrem_cases with hrem | hrem
                    · rw [hrem]
                      by_cases haj : a = j
                      · subst haj; have hge_j := hge5 a; linarith
                      · have h1 := hS₁_u₀_le a (Finset.mem_filter.mpr ⟨Finset.mem_univ a, has, haj⟩)
                        have hge_a := hge5 a; have hv_nn := bundleVal_nonneg hv a (D.bundle a); linarith
                    · rw [hrem, bundleVal_singleton]
                      have hpx := hD.proxy_bound a j b₂ hb₂_j hj2
                      have hsc := proxyVal_le_scale_bundleVal hv 1 a (D.bundle a)
                      have h32 : (((1 : ℕ) : R) + 2) / (((1 : ℕ) : R) + 1) = (3 : R) / 2 := by norm_num
                      rw [h32] at hsc
                      have hge_a := hge5 a; linarith
                · by_cases hbk : b = k₀
                  · subst hbk
                    have hBb : D5.bundle b = {b₁, g₀} := hbdl5_k
                    rw [hBb] at hh ⊢
                    have hrem_cases : ({b₁, g₀} : Finset γ) \ {h} = {g₀} ∨ ({b₁, g₀} : Finset γ) \ {h} = {b₁} := by
                      rcases Finset.mem_insert.mp hh with rfl | hh2
                      · left; ext x
                        simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
                        constructor
                        · rintro ⟨rfl | rfl, hne⟩; exact absurd rfl hne; rfl
                        · rintro rfl; exact ⟨Or.inr rfl, hg₀_ne_b₁⟩
                      · rw [Finset.mem_singleton.mp hh2]; right; ext x
                        simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
                        constructor
                        · rintro ⟨rfl | rfl, hne⟩; rfl; exact absurd rfl hne
                        · rintro rfl; exact ⟨Or.inl rfl, hg₀_ne_b₁.symm⟩
                    have h32 : (((1 : ℕ) : R) + 2) / (((1 : ℕ) : R) + 1) = (3 : R) / 2 := by norm_num
                    have hsc := proxyVal_le_scale_bundleVal hv 1 a (D.bundle a)
                    rw [h32] at hsc
                    have hge_a := hge5 a
                    rcases hrem_cases with hrem | hrem
                    · rw [hrem, bundleVal_singleton]
                      have hpx := hD.pool_bound a g₀ hg₀_pool; linarith
                    · rw [hrem, bundleVal_singleton]
                      have hpx := hD.proxy_bound a j b₁ hb₁_j hj2; linarith
                  · -- Regular / shifted size-1 agent: `(D5.bundle b).card = 1`, trivial!
                    have hBb : D5.bundle b = D.bundle (src5 b) := hbdl5_reg b hbj hbs hbk
                    have hne := hsrc5_ne b hbj hbs hbk
                    have hcard1 : (D5.bundle b).card = 1 := by
                      rw [hBb]; exact hsingle (src5 b) hne.1 hne.2.1
                    obtain ⟨x₀, hx₀⟩ := Finset.card_eq_one.mp hcard1
                    have hhx : h = x₀ := Finset.mem_singleton.mp (hx₀ ▸ hh)
                    rw [hx₀, hhx, Finset.sdiff_self, bundleVal_empty, mul_zero]
                    exact bundleVal_nonneg hv a _
            exact g3pa1_complete_of_no_contested hv hpool5 hge5 hD5_efx
    · -- Subcase B (5.1b): `σ q ∈ S₁`, so `(D₂.bundle q).card = 1`!
      apply hgive_q_done
      intro a h hh
      have hDq_eq : D₂.bundle q = D.bundle (σ q) := by
        change D₁.bundle (σ q) = _; simp [D₁, bdl₁, hσq_s]
      have hDq1 : (D₂.bundle q).card = 1 := by
        rw [hDq_eq]; exact hsingle (σ q) hσq_s hσq_j
      obtain ⟨x₀, hx₀⟩ := Finset.card_eq_one.mp hDq1
      have hne_x₀ : g₀ ≠ x₀ := fun heq =>
        D₂.not_mem_bundle_of_mem_pool hg₀_D₂_pool q (hx₀ ▸ heq ▸ Finset.mem_singleton_self x₀)
      have hrem_cases : insert g₀ (D₂.bundle q) \ {h} = D₂.bundle q ∨
          insert g₀ (D₂.bundle q) \ {h} = {g₀} := by
        rw [hx₀] at hh ⊢
        rcases Finset.mem_insert.mp hh with rfl | hh2
        · left; ext x
          simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨rfl | rfl, hne⟩; exact absurd rfl hne; rfl
          · rintro rfl; exact ⟨Or.inr rfl, hne_x₀.symm⟩
        · rw [Finset.mem_singleton.mp hh2]; right; ext x
          simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨rfl | rfl, hne⟩; rfl; exact absurd rfl hne
          · rintro rfl; exact ⟨Or.inl rfl, hne_x₀⟩
      have hv_nn := bundleVal_nonneg hv a (D₂.bundle a)
      rcases hrem_cases with hrem | hrem
      · rw [hrem]
        have hunenv := (isUnenvied_iff (bundleVal v) D₂ q).mp hq_unenv a
        linarith
      · rw [hrem, bundleVal_singleton]
        have h1 := g3pa1_pool_le_bundle hv hD a hg₀_pool
        have hge_a := hD₂_ge_D a
        linarith

/-- **Filos-Ratsikas–Kalantzis–Wang (Nov 2026) Theorem — `2/3`-`EFX0` for `n ≤ 8` Agents**:
Every nonnegative additive instance with at most `8` agents admits a complete `2/3`-`EFX0`
allocation (derived directly from `exists_g3pa_plus` + Case 1, Case 2, and our original
general-`n` extensions `(3a)`, `(3b)`, `(3c)`). -/
theorem exists_complete_two_thirds_EFX0_eight_agents
    [Fintype ι] [Nonempty ι] [DecidableEq ι]
    [Fintype γ] [DecidableEq γ]
    [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    {v : ι → γ → R} (hv : NonnegVal v) (hcard : Fintype.card ι ≤ 8) :
    ∃ A : PartialAlloc ι γ, A.IsComplete ∧ IsAlphaEFX0 (bundleVal v) ((2 : R) / 3) A := by
  classical
  have hα_eq : (((1 : ℕ) : R) + 1) / (((1 : ℕ) : R) + 2) = (2 : R) / 3 := by norm_num
  rcases exists_g3pa_plus hv (le_refl 1) with ⟨B, hB_comp, hB_efkx⟩ | ⟨D, hD⟩
  · rw [hα_eq] at hB_efkx
    exact ⟨B, hB_comp, (isAlphaEFkX0_one_iff (bundleVal v) ((2 : R) / 3) B).mp hB_efkx⟩
  · let Src := g3paSources v D
    let Mc := g3paContested v D
    let Size1 : Finset ι := Finset.univ.filter (fun i => (D.bundle i).card = 1)
    let Size2 : Finset ι := Finset.univ.filter (fun i => (D.bundle i).card = 2)
    have hSrc_sub_Size2 : Src ⊆ Size2 := fun s hs =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ s, hD.source_size s (mem_g3paSources_iff.mp hs)⟩
    have hdisj_12 : Disjoint Size1 Size2 := by
      rw [Finset.disjoint_left]; intro i h1 h2
      have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
    have hunion_12 : Size1 ∪ Size2 = Finset.univ := by
      ext i; simp only [Size1, Size2, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact hD.size i
    have hsum_12 : Size1.card + Size2.card = Fintype.card ι := by
      rw [← Finset.card_union_of_disjoint hdisj_12, hunion_12, Finset.card_univ]
    have hSrc_pos : 1 ≤ Src.card := by
      obtain ⟨s, hs⟩ := exists_unenvied_of_envyAcyclic hD.acyc
      exact Finset.card_pos.mpr ⟨s, mem_g3paSources_iff.mpr hs⟩
    have hSrc_le_Size2 : Src.card ≤ Size2.card := Finset.card_le_card hSrc_sub_Size2
    have h2Mc_le_Size1 : 2 * Mc.card ≤ Size1.card := g3pa1_contested_card_le_size1 hv hD
    by_cases hle : Mc.card ≤ Src.card
    · exact g3pa_complete_of_contested_le_sources hv hD hle
    · -- `Src.card < Mc.card` and `2 * Mc.card + Src.card ≤ 8` ⇒ `Src.card ∈ {1, 2}`
      by_cases hSrc2 : Src.card = 2
      · have hMc3 : Mc.card = 3 := by omega
        have hSize2_eq2 : Size2.card = 2 := by omega
        have hSrc_eq_Size2 : Src = Size2 := Finset.eq_of_subset_of_card_le hSrc_sub_Size2 (by omega)
        obtain ⟨s₀, s₁, hne, hSrc_pair⟩ := Finset.card_eq_two.mp hSrc2
        have hs₀ : IsUnenvied (proxyVal v 1) D s₀ := mem_g3paSources_iff.mp (by change s₀ ∈ Src; rw [hSrc_pair]; simp)
        have hs₁ : IsUnenvied (proxyVal v 1) D s₁ := mem_g3paSources_iff.mp (by change s₁ ∈ Src; rw [hSrc_pair]; simp)
        refine g3pa_complete_of_two_sources_three_contested hv hD hne hs₀ hs₁ hMc3 ?_
        intro i hi0 hi1 hi2
        exfalso
        have hi_Src : i ∈ Src := by rw [hSrc_eq_Size2]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi2⟩
        rw [hSrc_pair] at hi_Src
        rcases Finset.mem_insert.mp hi_Src with rfl | h1
        · exact hi0 rfl
        · exact hi1 (Finset.mem_singleton.mp h1)
      · have hSrc1 : Src.card = 1 := by omega
        obtain ⟨s, hSrc_eq⟩ := Finset.card_eq_one.mp hSrc1
        have hs : IsUnenvied (proxyVal v 1) D s := mem_g3paSources_iff.mp (by change s ∈ Src; rw [hSrc_eq]; simp)
        have huniq : ∀ s', IsUnenvied (proxyVal v 1) D s' → s' = s := fun s' hs' => by
          have : s' ∈ Src := mem_g3paSources_iff.mpr hs'
          rw [hSrc_eq] at this; exact Finset.mem_singleton.mp this
        by_cases hMc2 : Mc.card = 2
        · exact g3pa_complete_of_unique_source_two_contested hv hD hs huniq hMc2
        · have hMc3 : Mc.card = 3 := by omega
          -- `Size2.card ∈ {1, 2}` since `s ∈ Size2` and `Size1.card ≥ 6`
          let J : Finset ι := Size2.erase s
          have hs_Size2 : s ∈ Size2 := hSrc_sub_Size2 (by rw [hSrc_eq]; simp)
          have hJ_card : J.card + 1 = Size2.card := Finset.card_erase_add_one hs_Size2
          by_cases hJ0 : J.card = 0
          · have hJ_emp : J = ∅ := Finset.card_eq_zero.mp hJ0
            refine g3pa_complete_of_unique_source_pure_singleton hv hD hs huniq ?_
              (show (g3paContested v D).card ≤ 6 by change Mc.card ≤ 6; omega)
              (Or.inl (show (g3paContested v D).card ≤ 3 by change Mc.card ≤ 3; omega))
            intro i his
            rcases hD.size i with h1 | h2
            · exact h1
            · exfalso
              have hiJ : i ∈ J := Finset.mem_erase.mpr ⟨his, Finset.mem_filter.mpr ⟨Finset.mem_univ i, h2⟩⟩
              rw [hJ_emp] at hiJ; simp at hiJ
          · have hJ1 : J.card = 1 := by omega
            obtain ⟨j, hJ_eq⟩ := Finset.card_eq_one.mp hJ1
            have hj_mem : j ∈ J := by rw [hJ_eq]; simp
            have hjs : j ≠ s := (Finset.mem_erase.mp hj_mem).1
            have hj2 : (D.bundle j).card = 2 := (Finset.mem_filter.mp (Finset.mem_erase.mp hj_mem).2).2
            refine g3pa_complete_of_unique_source_one_size2 hv hD hs huniq hjs hj2 ?_ hMc3
            intro a has haj
            rcases hD.size a with h1 | h2
            · exact h1
            · exfalso
              have haJ : a ∈ J := Finset.mem_erase.mpr ⟨has, Finset.mem_filter.mpr ⟨Finset.mem_univ a, h2⟩⟩
              rw [hJ_eq] at haJ; exact haj (Finset.mem_singleton.mp haJ)

/-- **Amanatidis–Filos-Ratsikas–Sgouritsa (2024/2026) Corollary — `2/3`-`EFX0` for `n ≤ 7` Agents**:
Immediate corollary of `exists_complete_two_thirds_EFX0_eight_agents`. -/
theorem exists_complete_two_thirds_EFX0_seven_agents
    [Fintype ι] [Nonempty ι] [DecidableEq ι]
    [Fintype γ] [DecidableEq γ]
    [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    {v : ι → γ → R} (hv : NonnegVal v) (hcard : Fintype.card ι ≤ 7) :
    ∃ A : PartialAlloc ι γ, A.IsComplete ∧ IsAlphaEFX0 (bundleVal v) ((2 : R) / 3) A :=
  exists_complete_two_thirds_EFX0_eight_agents hv (by omega)

end G3PAEngine

/-! ## Section 5: Concrete Nontrivial Non-Vacuity & Separation Witnesses

Every valuation-class predicate introduced in this module (`BoundedRatioVal`,
`HasDistinctTopKGoods`, `HasCommonTopNSet`, `HasCommonTopRanking`, `IsMultigraphVal`) is
accompanied by an explicit heterogeneous finite `ℚ`-valued witness proving both non-vacuity and
strict separation from Identical-Order (`IsIDO`) valuations.
-/

section ConcreteWitnesses

/-- Helper lemma: if two agents strictly invert the comparison between two goods `g₁` and `g₂`,
the valuation profile is not `IsIDO`. -/
lemma not_isIDO_of_inversion {ι γ R : Type*} [Fintype γ] [LinearOrder R]
    {v : ι → γ → R} {i j : ι} {g₁ g₂ : γ}
    (h1 : v i g₂ < v i g₁) (h2 : v j g₁ < v j g₂) : ¬IsIDO v := by
  rintro ⟨σ, hσ⟩
  rcases le_total (σ.symm g₁) (σ.symm g₂) with hle | hle
  · have := hσ j (σ.symm g₁) (σ.symm g₂) hle
    simp only [Equiv.apply_symm_apply] at this
    exact not_lt_of_ge this h2
  · have := hσ i (σ.symm g₂) (σ.symm g₁) hle
    simp only [Equiv.apply_symm_apply] at this
    exact not_lt_of_ge this h1

/-- Concrete 3-agent, 4-good heterogeneous `3`-bounded-ratio profile (personalized scales,
3+ distinct values per agent, non-IDO). -/
def witnessBoundedRatio3 : Fin 3 → Fin 4 → ℚ
  | 0, 0 => 1 | 0, 1 => 2 | 0, 2 => 3 | 0, 3 => 2
  | 1, 0 => 6 | 1, 1 => 4 | 1, 2 => 2 | 1, 3 => 3
  | 2, 0 => 2 | 2, 1 => 5 | 2, 2 => 4 | 2, 3 => 6

lemma witnessBoundedRatio3_nonneg : NonnegVal witnessBoundedRatio3 := by
  decide

lemma witnessBoundedRatio3_spec : BoundedRatioVal (3 : ℚ) witnessBoundedRatio3 := by
  let lo : Fin 3 → ℚ | 0 => 1 | 1 => 2 | 2 => 2
  let hi : Fin 3 → ℚ | 0 => 3 | 1 => 6 | 2 => 6
  have hlo : ∀ i g, lo i ≤ witnessBoundedRatio3 i g := by decide
  have hhi : ∀ i g, witnessBoundedRatio3 i g ≤ hi i := by decide
  have hrat : ∀ i, hi i = 3 * lo i := by
    rintro ⟨i, hi_lt⟩
    match i, hi_lt with
    | 0, _ => norm_num [hi, lo]
    | 1, _ => norm_num [hi, lo]
    | 2, _ => norm_num [hi, lo]
  intro i g₁ g₂
  have h1 := hhi i g₁
  have h2 := hlo i g₂
  have h3 := hrat i
  linarith

lemma witnessBoundedRatio3_not_isIDO : ¬IsIDO witnessBoundedRatio3 :=
  not_isIDO_of_inversion (i := 0) (j := 1) (g₁ := 2) (g₂ := 0)
    (by decide) (by decide)

theorem witnessBoundedRatio3_three_fourths_EFX0 :
    ∃ A : PartialAlloc (Fin 3) (Fin 4),
      A.IsComplete ∧ IsAlphaEFX0 (bundleVal witnessBoundedRatio3) (3 / 4) A ∧
      IsEF1 (bundleVal witnessBoundedRatio3) A ∧ EnvyAcyclic (bundleVal witnessBoundedRatio3) A :=
  exists_complete_three_fourths_EFX0_of_boundedRatio_three
    witnessBoundedRatio3_nonneg witnessBoundedRatio3_spec

/-- Concrete 3-agent, 4-good heterogeneous `9`-bounded-ratio profile (exact ratio `9`, fails `r = 8`,
personalized scales `[1,9]` and `[2,18]`, non-IDO). -/
def witnessBoundedRatio9 : Fin 3 → Fin 4 → ℚ
  | 0, 0 => 1 | 0, 1 => 4  | 0, 2 => 9 | 0, 3 => 3
  | 1, 0 => 9 | 1, 1 => 5  | 1, 2 => 1 | 1, 3 => 2
  | 2, 0 => 2 | 2, 1 => 18 | 2, 2 => 6 | 2, 3 => 3

lemma witnessBoundedRatio9_nonneg : NonnegVal witnessBoundedRatio9 := by
  decide

lemma witnessBoundedRatio9_spec : BoundedRatioVal (9 : ℚ) witnessBoundedRatio9 := by
  let lo : Fin 3 → ℚ | 0 => 1 | 1 => 1 | 2 => 2
  let hi : Fin 3 → ℚ | 0 => 9 | 1 => 9 | 2 => 18
  have hlo : ∀ i g, lo i ≤ witnessBoundedRatio9 i g := by decide
  have hhi : ∀ i g, witnessBoundedRatio9 i g ≤ hi i := by decide
  have hrat : ∀ i, hi i = 9 * lo i := by
    rintro ⟨i, hi_lt⟩
    match i, hi_lt with
    | 0, _ => norm_num [hi, lo]
    | 1, _ => norm_num [hi, lo]
    | 2, _ => norm_num [hi, lo]
  intro i g₁ g₂
  have h1 := hhi i g₁
  have h2 := hlo i g₂
  have h3 := hrat i
  linarith

lemma witnessBoundedRatio9_not_ratio8 : ¬BoundedRatioVal (8 : ℚ) witnessBoundedRatio9 := by
  intro h
  have := h 0 2 0
  norm_num [witnessBoundedRatio9] at this

lemma witnessBoundedRatio9_not_isIDO : ¬IsIDO witnessBoundedRatio9 :=
  not_isIDO_of_inversion (i := 0) (j := 1) (g₁ := 2) (g₂ := 0)
    (by decide) (by decide)

theorem witnessBoundedRatio9_two_thirds_EFX0 :
    ∃ A : PartialAlloc (Fin 3) (Fin 4),
      A.IsComplete ∧ IsAlphaEFX0 (bundleVal witnessBoundedRatio9) (2 / 3) A ∧
      IsEF1 (bundleVal witnessBoundedRatio9) A ∧ EnvyAcyclic (bundleVal witnessBoundedRatio9) A :=
  exists_complete_two_thirds_EFX0_of_boundedRatio_nine
    witnessBoundedRatio9_nonneg witnessBoundedRatio9_spec

/-- Concrete 3-agent, 7-good witness for `HasDistinctTopKGoods 2` (pairwise disjoint top-2 sets,
non-IDO). -/
def witnessDistinctTop2 : Fin 3 → Fin 7 → ℚ
  | 0, 0 => 10 | 0, 1 => 9  | 0, 2 => 1  | 0, 3 => 2  | 0, 4 => 3  | 0, 5 => 4  | 0, 6 => 5
  | 1, 0 => 1  | 1, 1 => 2  | 1, 2 => 12 | 1, 3 => 11 | 1, 4 => 3  | 1, 5 => 4  | 1, 6 => 5
  | 2, 0 => 1  | 2, 1 => 2  | 2, 2 => 3  | 2, 3 => 4  | 2, 4 => 15 | 2, 5 => 14 | 2, 6 => 5

lemma witnessDistinctTop2_nonneg : NonnegVal witnessDistinctTop2 := by
  decide

lemma witnessDistinctTop2_spec : HasDistinctTopKGoods 2 witnessDistinctTop2 := by
  let T : Fin 3 → Finset (Fin 7)
    | 0 => {0, 1}
    | 1 => {2, 3}
    | 2 => {4, 5}
  refine ⟨T, by decide, ?_, by decide⟩
  intro i j hij
  revert i j hij
  decide

lemma witnessDistinctTop2_not_isIDO : ¬IsIDO witnessDistinctTop2 :=
  not_isIDO_of_inversion (i := 0) (j := 1) (g₁ := 0) (g₂ := 2)
    (by decide) (by decide)

theorem witnessDistinctTop2_three_fourths_EFX0 :
    ∃ A : PartialAlloc (Fin 3) (Fin 7),
      A.IsComplete ∧ IsAlphaEFX0 (bundleVal witnessDistinctTop2) (3 / 4) A ∧
      IsEF1 (bundleVal witnessDistinctTop2) A :=
  exists_complete_three_fourths_EFX0_distinctTopTwo
    witnessDistinctTop2_nonneg witnessDistinctTop2_spec

/-- Concrete 3-agent, 5-good witness for `HasCommonTopNSet` (common top-3 set `{0, 1, 2}`,
cyclic disagreement inside the top set ⇒ non-IDO). -/
def witnessCommonTopN : Fin 3 → Fin 5 → ℚ
  | 0, 0 => 10 | 0, 1 => 8  | 0, 2 => 6  | 0, 3 => 3 | 0, 4 => 1
  | 1, 0 => 6  | 1, 1 => 10 | 1, 2 => 8  | 1, 3 => 2 | 1, 4 => 1
  | 2, 0 => 8  | 2, 1 => 6  | 2, 2 => 10 | 2, 3 => 1 | 2, 4 => 3

lemma witnessCommonTopN_nonneg : NonnegVal witnessCommonTopN := by
  decide

lemma witnessCommonTopN_spec : HasCommonTopNSet witnessCommonTopN := by
  exact ⟨{0, 1, 2}, by decide, by decide⟩

lemma witnessCommonTopN_not_isIDO : ¬IsIDO witnessCommonTopN :=
  not_isIDO_of_inversion (i := 0) (j := 1) (g₁ := 0) (g₂ := 1)
    (by decide) (by decide)

theorem witnessCommonTopN_two_thirds_EFX0 :
    ∃ A : PartialAlloc (Fin 3) (Fin 5),
      A.IsComplete ∧ IsAlphaEFX0 (bundleVal witnessCommonTopN) (2 / 3) A ∧
      IsEF1 (bundleVal witnessCommonTopN) A :=
  exists_complete_two_thirds_EFX0_commonTopNSet
    witnessCommonTopN_nonneg witnessCommonTopN_spec

/-- Concrete 3-agent, 8-good witness for `HasCommonTopRanking (2 * 3)` (identical ranking on top 6
goods `{0..5}`, inverted ranking on bottom goods `{6, 7}` ⇒ non-IDO). -/
def witnessCommonTop2N : Fin 3 → Fin 8 → ℚ
  | 0, 0 => 20 | 0, 1 => 18 | 0, 2 => 16 | 0, 3 => 14 | 0, 4 => 12 | 0, 5 => 10 | 0, 6 => 5 | 0, 7 => 1
  | 1, 0 => 25 | 1, 1 => 22 | 1, 2 => 19 | 1, 3 => 15 | 1, 4 => 13 | 1, 5 => 11 | 1, 6 => 1 | 1, 7 => 5
  | 2, 0 => 30 | 2, 1 => 24 | 2, 2 => 21 | 2, 3 => 17 | 2, 4 => 14 | 2, 5 => 12 | 2, 6 => 3 | 2, 7 => 4

lemma witnessCommonTop2N_nonneg : NonnegVal witnessCommonTop2N := by
  decide

lemma witnessCommonTop2N_spec :
    HasCommonTopRanking (2 * Fintype.card (Fin 3)) witnessCommonTop2N := by
  let S : Finset (Fin 8) := {0, 1, 2, 3, 4, 5}
  have hScard : S.card = 6 := by decide
  refine ⟨S, by simp [hScard], ?_, by decide⟩
  have hcard_sub : Fintype.card {x : Fin 8 // x ∈ S} = 6 := by simp [hScard]
  have hmem_to : ∀ a : Fin 6, (⟨a.1, by omega⟩ : Fin 8) ∈ S := by decide
  have hlt_inv : ∀ x : {x : Fin 8 // x ∈ S}, x.1.1 < 6 := by
    rintro ⟨g, hg⟩
    revert g hg
    decide
  let e6 : Fin 6 ≃ {x : Fin 8 // x ∈ S} :=
    { toFun := fun a => ⟨⟨a.1, by omega⟩, hmem_to a⟩
      invFun := fun x => ⟨x.1.1, hlt_inv x⟩
      left_inv := fun a => by ext; rfl
      right_inv := fun x => by ext; rfl }
  have hmono6 : ∀ (i : Fin 3) (a b : Fin 6), a ≤ b →
      witnessCommonTop2N i ⟨b.1, by omega⟩ ≤ witnessCommonTop2N i ⟨a.1, by omega⟩ := by
    decide
  refine ⟨(Fin.castOrderIso hcard_sub).toEquiv.trans e6, ?_⟩
  intro i a b hab
  exact hmono6 i ⟨a.1, by omega⟩ ⟨b.1, by omega⟩ hab

lemma witnessCommonTop2N_not_isIDO : ¬IsIDO witnessCommonTop2N :=
  not_isIDO_of_inversion (i := 0) (j := 1) (g₁ := 6) (g₂ := 7)
    (by decide) (by decide)

theorem witnessCommonTop2N_two_thirds_EFX0 :
    ∃ A : PartialAlloc (Fin 3) (Fin 8),
      A.IsComplete ∧ IsAlphaEFX0 (bundleVal witnessCommonTop2N) (2 / 3) A ∧
      IsEF1 (bundleVal witnessCommonTop2N) A :=
  exists_complete_two_thirds_EFX0_commonTopTwoN
    witnessCommonTop2N_nonneg witnessCommonTop2N_spec

/-- Concrete 4-agent, 5-good multigraph valuation profile (each good valued positively by exactly
two agents with asymmetric edge weights, non-IDO). -/
def witnessMultigraph : Fin 4 → Fin 5 → ℚ
  | 0, 0 => 5 | 0, 1 => 0 | 0, 2 => 0 | 0, 3 => 8 | 0, 4 => 1
  | 1, 0 => 3 | 1, 1 => 7 | 1, 2 => 0 | 1, 3 => 0 | 1, 4 => 0
  | 2, 0 => 0 | 2, 1 => 4 | 2, 2 => 6 | 2, 3 => 0 | 2, 4 => 11
  | 3, 0 => 0 | 3, 1 => 0 | 3, 2 => 2 | 3, 3 => 9 | 3, 4 => 0

lemma witnessMultigraph_nonneg : NonnegVal witnessMultigraph := by
  decide

lemma witnessMultigraph_spec : IsMultigraphVal witnessMultigraph := by
  unfold IsMultigraphVal; decide

lemma witnessMultigraph_not_isIDO : ¬IsIDO witnessMultigraph :=
  not_isIDO_of_inversion (i := 0) (j := 1) (g₁ := 0) (g₂ := 1)
    (by decide) (by decide)

theorem witnessMultigraph_two_thirds_EFX0 :
    ∃ A : PartialAlloc (Fin 4) (Fin 5),
      A.IsComplete ∧ IsAlphaEFX0 (bundleVal witnessMultigraph) (2 / 3) A :=
  exists_complete_two_thirds_EFX0_multigraph
    witnessMultigraph_nonneg witnessMultigraph_spec

end ConcreteWitnesses

end EfxGoods
