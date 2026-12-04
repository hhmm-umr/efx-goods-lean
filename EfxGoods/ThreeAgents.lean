/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import EfxGoods.Basic
public import EfxGoods.Classical
public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.Fintype.EquivFin

/-!
# Complete Exact EFX0 Allocations for Three Agents

This module proves the landmark **3-agent EFX theorem** (Chaudhury–Garg–Mehlhorn 2020;
Akrami–Alon–Chaudhury–Garg–Mehlhorn–Mehta 2023):

* **Generalized 3-Agent Theorem** (`exists_complete_isEFX0_three_agents_mmsFeasible`):
  For any three agents where two agents have arbitrary monotone valuations and one agent has a
  monotone **MMS-feasible** valuation (`IsMMSFeasible`), a complete exact `IsEFX0` allocation
  always exists.
* **Cancelable Corollary** (`exists_complete_isEFX0_three_agents_cancelable`):
  Every monotone cancelable valuation (including additive, budget-additive, unit-demand, and
  multiplicative valuations) is MMS-feasible (`isMMSFeasible_of_cancelable`), so two arbitrary
  monotone agents plus one cancelable agent always admit a complete exact `IsEFX0` allocation.
* **Landmark Additive Theorem** (`exists_complete_isEFX0_three_agents_additive`,
  `exists_complete_isEFX0_three_agents_fin3`, `exists_complete_isEFX_three_agents_additive`):
  Every 3-agent nonnegative additive goods instance admits a complete exact `IsEFX0` (and `IsEFX`)
  allocation.

## Proof Architecture
Following Akrami et al. (2023), the proof works entirely within the finite space of complete
3-partitions without champion graphs or half-bundles. Only agent 0's valuation is infinitesimally
perturbed via `pertMonotone` into `R ×ₗ ℕ`; agents 1 and 2 remain completely unperturbed, so
arbitrary `IsMMSFeasible` valuations work directly without needing perturbation preservation.
-/

@[expose] public section

namespace EfxGoods

section MMSFeasible

variable {γ R : Type*}

/-- A set valuation `u : Finset γ → R` is **MMS-feasible** (Akrami et al. 2023) if for every
subset `S` and any two 2-partitions `(A₁, A₂)` and `(B₁, B₂)` of `S`,
`min (u A₁) (u A₂) ≤ max (u B₁) (u B₂)`. -/
def IsMMSFeasible [DecidableEq γ] [LinearOrder R] (u : Finset γ → R) : Prop :=
  ∀ (S A₁ A₂ B₁ B₂ : Finset γ),
    Disjoint A₁ A₂ → A₁ ∪ A₂ = S →
    Disjoint B₁ B₂ → B₁ ∪ B₂ = S →
    min (u A₁) (u A₂) ≤ max (u B₁) (u B₂)

/-- Multi-element cancellation for a single cancelable valuation function. -/
private lemma cancelable_union_lt [DecidableEq γ] [Preorder R] {u : Finset γ → R}
    (hcan : ∀ (S T : Finset γ) (g : γ), g ∉ S → g ∉ T → u (insert g S) < u (insert g T) → u S < u T)
    (Z : Finset γ) :
    ∀ (S T : Finset γ), Disjoint Z S → Disjoint Z T → u (Z ∪ S) < u (Z ∪ T) → u S < u T := by
  induction Z using Finset.induction_on with
  | empty =>
    intro S T _ _ hlt
    simpa using hlt
  | @insert g Z hg ih =>
    intro S T hZS hZT hlt
    have hdisj_S : Disjoint Z S := hZS.mono_left (Finset.subset_insert g Z)
    have hdisj_T : Disjoint Z T := hZT.mono_left (Finset.subset_insert g Z)
    have hgS : g ∉ Z ∪ S := by
      rw [Finset.mem_union]
      push Not
      exact ⟨hg, Finset.disjoint_left.mp hZS (Finset.mem_insert_self g Z)⟩
    have hgT : g ∉ Z ∪ T := by
      rw [Finset.mem_union]
      push Not
      exact ⟨hg, Finset.disjoint_left.mp hZT (Finset.mem_insert_self g Z)⟩
    rw [Finset.insert_union, Finset.insert_union] at hlt
    exact ih S T hdisj_S hdisj_T (hcan (Z ∪ S) (Z ∪ T) g hgS hgT hlt)

/-- Every cancelable valuation is MMS-feasible (Akrami et al. 2023, Lemma 2). -/
lemma isMMSFeasible_of_cancelable [DecidableEq γ] [LinearOrder R] {u : Finset γ → R}
    (hcan : ∀ (S T : Finset γ) (g : γ), g ∉ S → g ∉ T → u (insert g S) < u (insert g T) → u S < u T) :
    IsMMSFeasible u := by
  intro S A₁ A₂ B₁ B₂ hA_disj hA_union hB_disj hB_union
  by_contra hlt
  push Not at hlt
  have h1 : u B₁ < u A₁ := lt_of_le_of_lt (le_max_left _ _) (lt_of_lt_of_le hlt (min_le_left _ _))
  have h2 : u B₂ < u A₂ := lt_of_le_of_lt (le_max_right _ _) (lt_of_lt_of_le hlt (min_le_right _ _))
  have hB₁_eq : B₁ = (B₁ ∩ A₁) ∪ (B₁ ∩ A₂) := by
    ext x
    simp only [Finset.mem_union, Finset.mem_inter]
    constructor
    · intro hx
      have hxS : x ∈ A₁ ∪ A₂ := by
        rw [hA_union, ← hB_union]
        exact Finset.mem_union_left _ hx
      rcases Finset.mem_union.mp hxS with h | h
      · exact Or.inl ⟨hx, h⟩
      · exact Or.inr ⟨hx, h⟩
    · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
  have hA₁_eq : A₁ = (B₁ ∩ A₁) ∪ (B₂ ∩ A₁) := by
    ext x
    simp only [Finset.mem_union, Finset.mem_inter]
    constructor
    · intro hx
      have hxS : x ∈ B₁ ∪ B₂ := by
        rw [hB_union, ← hA_union]
        exact Finset.mem_union_left _ hx
      rcases Finset.mem_union.mp hxS with h | h
      · exact Or.inl ⟨h, hx⟩
      · exact Or.inr ⟨h, hx⟩
    · rintro (⟨_, hx⟩ | ⟨_, hx⟩) <;> exact hx
  have hB₂_eq : B₂ = (B₂ ∩ A₂) ∪ (B₂ ∩ A₁) := by
    ext x
    simp only [Finset.mem_union, Finset.mem_inter]
    constructor
    · intro hx
      have hxS : x ∈ A₁ ∪ A₂ := by
        rw [hA_union, ← hB_union]
        exact Finset.mem_union_right _ hx
      rcases Finset.mem_union.mp hxS with h | h
      · exact Or.inr ⟨hx, h⟩
      · exact Or.inl ⟨hx, h⟩
    · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
  have hA₂_eq : A₂ = (B₂ ∩ A₂) ∪ (B₁ ∩ A₂) := by
    ext x
    simp only [Finset.mem_union, Finset.mem_inter]
    constructor
    · intro hx
      have hxS : x ∈ B₁ ∪ B₂ := by
        rw [hB_union, ← hA_union]
        exact Finset.mem_union_right _ hx
      rcases Finset.mem_union.mp hxS with h | h
      · exact Or.inr ⟨h, hx⟩
      · exact Or.inl ⟨h, hx⟩
    · rintro (⟨_, hx⟩ | ⟨_, hx⟩) <;> exact hx
  conv at h1 => lhs; rw [hB₁_eq]
  conv at h1 => rhs; rw [hA₁_eq]
  conv at h2 => lhs; rw [hB₂_eq]
  conv at h2 => rhs; rw [hA₂_eq]
  have hd1 : Disjoint (B₁ ∩ A₁) (B₁ ∩ A₂) := hA_disj.mono Finset.inter_subset_right Finset.inter_subset_right
  have hd2 : Disjoint (B₁ ∩ A₁) (B₂ ∩ A₁) := hB_disj.mono Finset.inter_subset_left Finset.inter_subset_left
  have hd3 : Disjoint (B₂ ∩ A₂) (B₂ ∩ A₁) := hA_disj.symm.mono Finset.inter_subset_right Finset.inter_subset_right
  have hd4 : Disjoint (B₂ ∩ A₂) (B₁ ∩ A₂) := hB_disj.symm.mono Finset.inter_subset_left Finset.inter_subset_left
  have hlt1 : u (B₁ ∩ A₂) < u (B₂ ∩ A₁) := cancelable_union_lt hcan (B₁ ∩ A₁) _ _ hd1 hd2 h1
  have hlt2 : u (B₂ ∩ A₁) < u (B₁ ∩ A₂) := cancelable_union_lt hcan (B₂ ∩ A₂) _ _ hd3 hd4 h2
  exact lt_asymm hlt1 hlt2

/-- Every additive valuation (over an ordered cancelable commutative add-monoid) is MMS-feasible. -/
lemma isMMSFeasible_bundleVal [DecidableEq γ]
    [AddCommMonoid R] [LinearOrder R] [IsOrderedCancelAddMonoid R]
    {ι : Type*} (v : ι → γ → R) (i : ι) :
    IsMMSFeasible (bundleVal v i) :=
  isMMSFeasible_of_cancelable (fun S T g hS hT hlt => cancelableVal_bundleVal v i S T g hS hT hlt)

end MMSFeasible

/-! ## Core Akrami et al. (2023) 3-Agent Complete-Allocation Potential Proof -/

section ThreeAgentsCore

variable {γ R₀ R : Type*}

/-- Bundle `k` of a 3-partition `X` is EFX0-feasible for a valuation `u` iff `u (X.bundle k)`
is at least `u (X.bundle j \ {g})` for every `j` and `g ∈ X.bundle j`. -/
def EFX0Feasible [DecidableEq γ] [Preorder R]
    (u : Finset γ → R) (X : PartialAlloc (Fin 3) γ) (k : Fin 3) : Prop :=
  ∀ (j : Fin 3), ∀ g ∈ X.bundle j, u (X.bundle j \ {g}) ≤ u (X.bundle k)

/-- Build a complete 3-allocation from three pairwise disjoint bundles covering `Finset.univ`. -/
private def mkAlloc3 [DecidableEq γ] (B₀ B₁ B₂ : Finset γ)
    (h01 : Disjoint B₀ B₁) (h02 : Disjoint B₀ B₂) (h12 : Disjoint B₁ B₂) :
    PartialAlloc (Fin 3) γ where
  bundle
    | 0 => B₀
    | 1 => B₁
    | 2 => B₂
  pairwise_disjoint i j hij := by
    match i, j with
    | 0, 0 => exact absurd rfl hij
    | 0, 1 => exact h01
    | 0, 2 => exact h02
    | 1, 0 => exact h01.symm
    | 1, 1 => exact absurd rfl hij
    | 1, 2 => exact h12
    | 2, 0 => exact h02.symm
    | 2, 1 => exact h12.symm
    | 2, 2 => exact absurd rfl hij

private lemma mkAlloc3_isComplete [Fintype γ] [DecidableEq γ] (B₀ B₁ B₂ : Finset γ)
    (h01 : Disjoint B₀ B₁) (h02 : Disjoint B₀ B₂) (h12 : Disjoint B₁ B₂)
    (hcov : B₀ ∪ B₁ ∪ B₂ = Finset.univ) :
    (mkAlloc3 B₀ B₁ B₂ h01 h02 h12).IsComplete := by
  rw [PartialAlloc.isComplete_iff]
  intro g
  have hg : g ∈ B₀ ∪ B₁ ∪ B₂ := by rw [hcov]; exact Finset.mem_univ g
  rcases Finset.mem_union.mp hg with h01' | h2
  · rcases Finset.mem_union.mp h01' with h0 | h1
    · exact ⟨0, h0⟩
    · exact ⟨1, h1⟩
  · exact ⟨2, h2⟩

private lemma fin3_cases (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by
  match i with
  | ⟨0, _⟩ => exact Or.inl rfl
  | ⟨1, _⟩ => exact Or.inr (Or.inl rfl)
  | ⟨2, _⟩ => exact Or.inr (Or.inr rfl)

private lemma efx0Feasible_of_max [DecidableEq γ] [LinearOrder R]
    {u : Finset γ → R} (hmono : ∀ ⦃S T : Finset γ⦄, S ⊆ T → u S ≤ u T)
    {X : PartialAlloc (Fin 3) γ} {k : Fin 3}
    (hmax : ∀ j : Fin 3, u (X.bundle j) ≤ u (X.bundle k)) :
    EFX0Feasible u X k :=
  fun j _ _ => le_trans (hmono Finset.sdiff_subset) (hmax j)

/-- Helper: given any complete 3-allocation `A₀` under `u₀`, run Plaut–Roughgarden (`leximin++`)
for `u₀` and permute so that agent 1's (`u₁`'s) favorite bundle sits in slot `2`. -/
private lemma pr_and_reinit [Fintype γ] [DecidableEq γ] [LinearOrder R₀] [LinearOrder R]
    {u₀ : Finset γ → R₀} (hmono₀ : ∀ ⦃S T : Finset γ⦄, S ⊆ T → u₀ S ≤ u₀ T)
    {u₁ : Finset γ → R} (hmono₁ : ∀ ⦃S T : Finset γ⦄, S ⊆ T → u₁ S ≤ u₁ T)
    (A₀ : PartialAlloc (Fin 3) γ) (hA₀ : A₀.IsComplete) :
    ∃ Z : PartialAlloc (Fin 3) γ,
      Z.IsComplete ∧
      EFX0Feasible u₀ Z 0 ∧ EFX0Feasible u₀ Z 1 ∧ EFX0Feasible u₁ Z 2 ∧
      minBundleVal (fun (_ : Fin 3) => u₀) 0 A₀ ≤ min (u₀ (Z.bundle 0)) (u₀ (Z.bundle 1)) := by
  obtain ⟨Y, hY_comp, hY_efx0, hY_min⟩ :=
    exists_complete_isEFX0_identical_ge_min u₀ hmono₀ A₀ hA₀
  obtain ⟨kmax, _, hkmax⟩ :=
    Finset.univ.exists_max_image (fun k : Fin 3 => u₁ (Y.bundle k)) Finset.univ_nonempty
  let σ : Equiv.Perm (Fin 3) := Equiv.swap (2 : Fin 3) kmax
  let Z := Y.permute σ
  have hZ_comp : Z.IsComplete := (PartialAlloc.isComplete_permute Y σ).mpr hY_comp
  have hZ_efx0 : ∀ i : Fin 3, EFX0Feasible u₀ Z i := fun i j g hg =>
    hY_efx0 (σ i) (σ j) g hg
  have hZ_2 : EFX0Feasible u₁ Z 2 := by
    apply efx0Feasible_of_max hmono₁
    intro j
    simpa [Z, σ] using hkmax (σ j) (Finset.mem_univ _)
  have hZ_phi : minBundleVal (fun (_ : Fin 3) => u₀) 0 A₀ ≤ min (u₀ (Z.bundle 0)) (u₀ (Z.bundle 1)) := by
    refine le_min ?_ ?_
    · exact le_trans hY_min (minBundleVal_le (fun (_ : Fin 3) => u₀) 0 Y (σ 0))
    · exact le_trans hY_min (minBundleVal_le (fun (_ : Fin 3) => u₀) 0 Y (σ 1))
  exact ⟨Z, hZ_comp, hZ_efx0 0, hZ_efx0 1, hZ_2, hZ_phi⟩

/-- Helper: run 2-agent Plaut–Roughgarden (`leximin++`) on a subset `S : Finset γ` starting from
a 2-partition `(A, B)` of `S`, producing an `EFX0` 2-partition `(Y₀, Y₁)` of `S` with
`min (u A) (u B) ≤ min (u Y₀) (u Y₁)`. -/
private lemma pr_two_on_subset [Fintype γ] [DecidableEq γ] [LinearOrder R]
    {u : Finset γ → R} (hmono : ∀ ⦃S T : Finset γ⦄, S ⊆ T → u S ≤ u T)
    {S A B : Finset γ} (hdisj : Disjoint A B) (hcov : A ∪ B = S) :
    ∃ Y₀ Y₁ : Finset γ,
      Disjoint Y₀ Y₁ ∧ Y₀ ∪ Y₁ = S ∧
      (∀ g ∈ Y₁, u (Y₁ \ {g}) ≤ u Y₀) ∧
      (∀ g ∈ Y₀, u (Y₀ \ {g}) ≤ u Y₁) ∧
      min (u A) (u B) ≤ min (u Y₀) (u Y₁) := by
  let lift : Finset {x : γ // x ∈ S} → Finset γ :=
    fun T => T.map ⟨Subtype.val, Subtype.val_injective⟩
  have hlift_mono : ∀ ⦃T₁ T₂ : Finset {x : γ // x ∈ S}⦄, T₁ ⊆ T₂ → u (lift T₁) ≤ u (lift T₂) := by
    intro T₁ T₂ hsub
    apply hmono
    intro x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hx
    exact Finset.mem_map.mpr ⟨y, hsub hy, rfl⟩
  let A_sub : Finset {x : γ // x ∈ S} := Finset.univ.filter (fun x => x.1 ∈ A)
  let B_sub : Finset {x : γ // x ∈ S} := Finset.univ.filter (fun x => x.1 ∈ B)
  have hlift_A : lift A_sub = A := by
    ext x
    simp only [lift, A_sub, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨⟨y, _⟩, hy, rfl⟩; exact hy
    · intro hx
      have hxS : x ∈ S := by rw [← hcov]; exact Finset.mem_union_left _ hx
      exact ⟨⟨x, hxS⟩, hx, rfl⟩
  have hlift_B : lift B_sub = B := by
    ext x
    simp only [lift, B_sub, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨⟨y, _⟩, hy, rfl⟩; exact hy
    · intro hx
      have hxS : x ∈ S := by rw [← hcov]; exact Finset.mem_union_right _ hx
      exact ⟨⟨x, hxS⟩, hx, rfl⟩
  let P₀ : PartialAlloc (Fin 2) {x : γ // x ∈ S} := {
    bundle := fun i => if i = 0 then A_sub else B_sub
    pairwise_disjoint := fun i j hij => by
      dsimp only
      match i, j with
      | 0, 0 => exact absurd rfl hij
      | 1, 1 => exact absurd rfl hij
      | 0, 1 =>
        rw [Finset.disjoint_left]
        intro x hxA hxB
        simp only [A_sub, B_sub, Finset.mem_filter, Finset.mem_univ, true_and,
          ite_true, show (1 : Fin 2) ≠ 0 by decide, ite_false] at hxA hxB
        exact Finset.disjoint_left.mp hdisj hxA hxB
      | 1, 0 =>
        rw [Finset.disjoint_left]
        intro x hxB hxA
        simp only [A_sub, B_sub, Finset.mem_filter, Finset.mem_univ, true_and,
          ite_true, show (1 : Fin 2) ≠ 0 by decide, ite_false] at hxA hxB
        exact Finset.disjoint_left.mp hdisj hxA hxB
  }
  have hP₀_comp : P₀.IsComplete := by
    rw [PartialAlloc.isComplete_iff]
    intro ⟨x, hxS⟩
    rw [← hcov] at hxS
    rcases Finset.mem_union.mp hxS with hxA | hxB
    · exact ⟨0, by simp [P₀, A_sub, hxA]⟩
    · exact ⟨1, by simp [P₀, B_sub, hxB]⟩
  obtain ⟨P, hP_comp, hP_efx0, hP_min⟩ :=
    exists_complete_isEFX0_identical_ge_min (fun T => u (lift T)) hlift_mono P₀ hP₀_comp
  let Y₀ := lift (P.bundle 0)
  let Y₁ := lift (P.bundle 1)
  have hY_disj : Disjoint Y₀ Y₁ := by
    rw [Finset.disjoint_left]
    intro x hx0 hx1
    obtain ⟨y₀, hy₀, rfl⟩ := Finset.mem_map.mp hx0
    obtain ⟨y₁, hy₁, heq⟩ := Finset.mem_map.mp hx1
    have hy : y₁ = y₀ := Subtype.ext heq
    exact Finset.disjoint_left.mp (P.pairwise_disjoint (by decide : (0 : Fin 2) ≠ 1)) hy₀ (hy ▸ hy₁)
  have hY_cov : Y₀ ∪ Y₁ = S := by
    ext x
    simp only [Finset.mem_union, Y₀, Y₁, lift, Finset.mem_map, Function.Embedding.coeFn_mk]
    constructor
    · rintro (⟨⟨y, hyS⟩, _, rfl⟩ | ⟨⟨y, hyS⟩, _, rfl⟩) <;> exact hyS
    · intro hxS
      obtain ⟨i, hi⟩ := (P.isComplete_iff).mp hP_comp ⟨x, hxS⟩
      match i with
      | 0 => exact Or.inl ⟨⟨x, hxS⟩, hi, rfl⟩
      | 1 => exact Or.inr ⟨⟨x, hxS⟩, hi, rfl⟩
  have hlift_sdiff : ∀ (T : Finset {x : γ // x ∈ S}) (y : {x : γ // x ∈ S}),
      lift (T \ {y}) = lift T \ {y.1} := by
    intro T y
    ext x
    simp only [lift, Finset.mem_map, Finset.mem_sdiff, Finset.mem_singleton,
      Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨z, ⟨hzT, hzy⟩, rfl⟩
      exact ⟨⟨z, hzT, rfl⟩, fun h => hzy (Subtype.ext h)⟩
    · rintro ⟨⟨z, hzT, rfl⟩, hzy⟩
      exact ⟨z, ⟨hzT, fun h => hzy (congrArg Subtype.val h)⟩, rfl⟩
  have hY0_efx : ∀ g ∈ Y₁, u (Y₁ \ {g}) ≤ u Y₀ := by
    intro g hg
    obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hg
    dsimp only [Function.Embedding.coeFn_mk]
    rw [← hlift_sdiff]
    exact hP_efx0 0 1 y hy
  have hY1_efx : ∀ g ∈ Y₀, u (Y₀ \ {g}) ≤ u Y₁ := by
    intro g hg
    obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hg
    dsimp only [Function.Embedding.coeFn_mk]
    rw [← hlift_sdiff]
    exact hP_efx0 1 0 y hy
  have hmin0 : min (u A) (u B) ≤
      minBundleVal (fun (_ : Fin 2) => fun T => u (lift T)) (Classical.arbitrary (Fin 2)) P₀ := by
    unfold minBundleVal
    rw [Finset.le_inf'_iff]
    intro i _
    match i with
    | 0 => simp [P₀, hlift_A]
    | 1 => simp [P₀, hlift_B]
  have hmin_Y : min (u A) (u B) ≤ min (u Y₀) (u Y₁) := by
    refine le_min ?_ ?_
    · exact le_trans hmin0 (le_trans hP_min (minBundleVal_le _ (Classical.arbitrary (Fin 2)) P 0))
    · exact le_trans hmin0 (le_trans hP_min (minBundleVal_le _ (Classical.arbitrary (Fin 2)) P 1))
  exact ⟨Y₀, Y₁, hY_disj, hY_cov, hY0_efx, hY1_efx, hmin_Y⟩

/-- Core non-degenerate potential step (Akrami et al. 2023):
Given `u₀` (strictly monotone and non-degenerate), `u₁` (monotone), and `u₂` (monotone and
MMS-feasible), for any complete 3-partition `X` satisfying the Akrami invariants
(`EFX0Feasible u₀ X 0`, `EFX0Feasible u₀ X 1`, and `EFX0Feasible u₁ X 2 ∨ EFX0Feasible u₂ X 2`)
when `4 ≤ Fintype.card γ`, either there exists a complete allocation satisfying `EFX0` for all
three agents `(u₀, u₁, u₂)`, OR there exists another complete 3-partition `Z` satisfying the
invariants with strictly larger potential `min (u₀ (X.bundle 0)) (u₀ (X.bundle 1)) <
min (u₀ (Z.bundle 0)) (u₀ (Z.bundle 1))`. -/
private lemma akrami_three_agents_step [Fintype γ] [DecidableEq γ]
    [LinearOrder R₀] [LinearOrder R]
    {u₀ : Finset γ → R₀}
    (hmono₀ : ∀ ⦃S T : Finset γ⦄, S ⊆ T → u₀ S ≤ u₀ T)
    (hsmono₀ : ∀ (S : Finset γ) (g : γ), g ∉ S → u₀ S < u₀ (insert g S))
    (hnd₀ : ∀ ⦃S T : Finset γ⦄, S ≠ T → u₀ S ≠ u₀ T)
    {u₁ u₂ : Finset γ → R}
    (hmono₁ : ∀ ⦃S T : Finset γ⦄, S ⊆ T → u₁ S ≤ u₁ T)
    (hmono₂ : ∀ ⦃S T : Finset γ⦄, S ⊆ T → u₂ S ≤ u₂ T)
    (hmms₂ : IsMMSFeasible u₂)
    (hcard4 : 4 ≤ Fintype.card γ)
    (X : PartialAlloc (Fin 3) γ) (hX_comp : X.IsComplete)
    (hinv0 : EFX0Feasible u₀ X 0) (hinv1 : EFX0Feasible u₀ X 1)
    (hinv2 : EFX0Feasible u₁ X 2 ∨ EFX0Feasible u₂ X 2) :
    (∃ A : PartialAlloc (Fin 3) γ, A.IsComplete ∧
      EFX0Feasible u₀ A 0 ∧ EFX0Feasible u₁ A 1 ∧ EFX0Feasible u₂ A 2) ∨
    (∃ Z : PartialAlloc (Fin 3) γ, Z.IsComplete ∧
      EFX0Feasible u₀ Z 0 ∧ EFX0Feasible u₀ Z 1 ∧
      (EFX0Feasible u₁ Z 2 ∨ EFX0Feasible u₂ Z 2) ∧
      min (u₀ (X.bundle 0)) (u₀ (X.bundle 1)) < min (u₀ (Z.bundle 0)) (u₀ (Z.bundle 1))) := by
  classical
  -- Step 1: If either agent 1 (`u₁`) or agent 2 (`u₂`) finds bundle 0 or bundle 1 EFX0-feasible,
  -- we immediately obtain a complete EFX0 allocation by permuting the bundles of `X`.
  have hperm_sol : ∀ σ : Equiv.Perm (Fin 3),
      EFX0Feasible u₀ X (σ 0) → EFX0Feasible u₁ X (σ 1) → EFX0Feasible u₂ X (σ 2) →
      ∃ A : PartialAlloc (Fin 3) γ, A.IsComplete ∧
        EFX0Feasible u₀ A 0 ∧ EFX0Feasible u₁ A 1 ∧ EFX0Feasible u₂ A 2 := by
    intro σ h0 h1 h2
    refine ⟨X.permute σ, (PartialAlloc.isComplete_permute X σ).mpr hX_comp, ?_, ?_, ?_⟩
    · intro j g hg; exact h0 (σ j) g hg
    · intro j g hg; exact h1 (σ j) g hg
    · intro j g hg; exact h2 (σ j) g hg
  -- Explicit 3-element permutations for readability:
  let σ012 : Equiv.Perm (Fin 3) := Equiv.refl (Fin 3)
  let σ102 : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  let σ021 : Equiv.Perm (Fin 3) := Equiv.swap 1 2
  let σ120 : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2
  have hσ102 : σ102 0 = 1 ∧ σ102 1 = 0 ∧ σ102 2 = 2 := by decide
  have hσ021 : σ021 0 = 0 ∧ σ021 1 = 2 ∧ σ021 2 = 1 := by decide
  have hσ120 : σ120 0 = 1 ∧ σ120 1 = 2 ∧ σ120 2 = 0 := by decide
  by_cases h1_0 : EFX0Feasible u₁ X 0
  · left
    rcases hinv2 with h1_2 | h2_2
    · obtain ⟨k, _, hk⟩ :=
        Finset.univ.exists_max_image (fun j : Fin 3 => u₂ (X.bundle j)) Finset.univ_nonempty
      have hk_feas : EFX0Feasible u₂ X k := efx0Feasible_of_max hmono₂ (fun j => hk j (Finset.mem_univ j))
      rcases fin3_cases k with rfl | rfl | rfl
      · exact hperm_sol σ120 (hσ120.1 ▸ hinv1) (hσ120.2.1 ▸ h1_2) (hσ120.2.2 ▸ hk_feas)
      · exact hperm_sol σ021 (hσ021.1 ▸ hinv0) (hσ021.2.1 ▸ h1_2) (hσ021.2.2 ▸ hk_feas)
      · exact hperm_sol σ102 (hσ102.1 ▸ hinv1) (hσ102.2.1 ▸ h1_0) (hσ102.2.2 ▸ hk_feas)
    · exact hperm_sol σ102 (hσ102.1 ▸ hinv1) (hσ102.2.1 ▸ h1_0) (hσ102.2.2 ▸ h2_2)
  by_cases h1_1 : EFX0Feasible u₁ X 1
  · left
    rcases hinv2 with h1_2 | h2_2
    · obtain ⟨k, _, hk⟩ :=
        Finset.univ.exists_max_image (fun j : Fin 3 => u₂ (X.bundle j)) Finset.univ_nonempty
      have hk_feas : EFX0Feasible u₂ X k := efx0Feasible_of_max hmono₂ (fun j => hk j (Finset.mem_univ j))
      rcases fin3_cases k with rfl | rfl | rfl
      · exact hperm_sol σ120 (hσ120.1 ▸ hinv1) (hσ120.2.1 ▸ h1_2) (hσ120.2.2 ▸ hk_feas)
      · exact hperm_sol σ021 (hσ021.1 ▸ hinv0) (hσ021.2.1 ▸ h1_2) (hσ021.2.2 ▸ hk_feas)
      · exact hperm_sol σ012 hinv0 h1_1 hk_feas
    · exact hperm_sol σ012 hinv0 h1_1 h2_2
  by_cases h2_0 : EFX0Feasible u₂ X 0
  · left
    rcases hinv2 with h1_2 | h2_2
    · exact hperm_sol σ120 (hσ120.1 ▸ hinv1) (hσ120.2.1 ▸ h1_2) (hσ120.2.2 ▸ h2_0)
    · obtain ⟨k, _, hk⟩ :=
        Finset.univ.exists_max_image (fun j : Fin 3 => u₁ (X.bundle j)) Finset.univ_nonempty
      have hk_feas : EFX0Feasible u₁ X k := efx0Feasible_of_max hmono₁ (fun j => hk j (Finset.mem_univ j))
      rcases fin3_cases k with rfl | rfl | rfl
      · exact hperm_sol σ102 (hσ102.1 ▸ hinv1) (hσ102.2.1 ▸ hk_feas) (hσ102.2.2 ▸ h2_2)
      · exact hperm_sol σ012 hinv0 hk_feas h2_2
      · exact hperm_sol σ120 (hσ120.1 ▸ hinv1) (hσ120.2.1 ▸ hk_feas) (hσ120.2.2 ▸ h2_0)
  by_cases h2_1 : EFX0Feasible u₂ X 1
  · left
    rcases hinv2 with h1_2 | h2_2
    · exact hperm_sol σ021 (hσ021.1 ▸ hinv0) (hσ021.2.1 ▸ h1_2) (hσ021.2.2 ▸ h2_1)
    · obtain ⟨k, _, hk⟩ :=
        Finset.univ.exists_max_image (fun j : Fin 3 => u₁ (X.bundle j)) Finset.univ_nonempty
      have hk_feas : EFX0Feasible u₁ X k := efx0Feasible_of_max hmono₁ (fun j => hk j (Finset.mem_univ j))
      rcases fin3_cases k with rfl | rfl | rfl
      · exact hperm_sol σ102 (hσ102.1 ▸ hinv1) (hσ102.2.1 ▸ hk_feas) (hσ102.2.2 ▸ h2_2)
      · exact hperm_sol σ012 hinv0 hk_feas h2_2
      · exact hperm_sol σ021 (hσ021.1 ▸ hinv0) (hσ021.2.1 ▸ hk_feas) (hσ021.2.2 ▸ h2_1)
  -- Now neither agent 1 nor agent 2 finds bundle 0 or bundle 1 EFX0-feasible!
  -- Step 2: Prove Observation 1 (`noEFXfeasibility`) for BOTH `u₁` and `u₂`:
  -- `X.bundle 2` is nonempty, and there exist `g₁, g₂ ∈ X.bundle 2` maximizing `u_i (X.bundle 2 \ {g})`
  -- with `max (u_i (X.bundle 0)) (u_i (X.bundle 1)) < u_i (X.bundle 2 \ {g_i})`.
  have hobs1 : ∀ (u : Finset γ → R), (∀ ⦃S T : Finset γ⦄, S ⊆ T → u S ≤ u T) →
      ¬ EFX0Feasible u X 0 → ¬ EFX0Feasible u X 1 →
      ∃ g ∈ X.bundle 2, max (u (X.bundle 0)) (u (X.bundle 1)) < u (X.bundle 2 \ {g}) := by
    intro u hmono hnot0 hnot1
    have hX2_ne : (X.bundle 2).Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty] at hemp
      rcases le_total (u (X.bundle 0)) (u (X.bundle 1)) with h01 | h10
      · apply hnot1
        intro j g hg
        rcases fin3_cases j with rfl | rfl | rfl
        · exact le_trans (hmono Finset.sdiff_subset) h01
        · exact hmono Finset.sdiff_subset
        · rw [hemp] at hg; exact absurd hg (Finset.notMem_empty g)
      · apply hnot0
        intro j g hg
        rcases fin3_cases j with rfl | rfl | rfl
        · exact hmono Finset.sdiff_subset
        · exact le_trans (hmono Finset.sdiff_subset) h10
        · rw [hemp] at hg; exact absurd hg (Finset.notMem_empty g)
    obtain ⟨g, hg, hg_max⟩ := (X.bundle 2).exists_max_image (fun x => u (X.bundle 2 \ {x})) hX2_ne
    refine ⟨g, hg, max_lt ?_ ?_⟩
    · by_contra hge
      push Not at hge
      have hex : ∃ j : Fin 3, ∃ h ∈ X.bundle j, u (X.bundle 0) < u (X.bundle j \ {h}) := by
        unfold EFX0Feasible at hnot0; push Not at hnot0; exact hnot0
      obtain ⟨j, h, hh, hlt⟩ := hex
      rcases fin3_cases j with rfl | rfl | rfl
      · exact not_lt_of_ge (hmono Finset.sdiff_subset) hlt
      · have h0lt1 : u (X.bundle 0) < u (X.bundle 1) := lt_of_lt_of_le hlt (hmono Finset.sdiff_subset)
        apply hnot1
        intro k x hx
        rcases fin3_cases k with rfl | rfl | rfl
        · exact le_trans (hmono Finset.sdiff_subset) (le_of_lt h0lt1)
        · exact hmono Finset.sdiff_subset
        · exact le_trans (hg_max x hx) (le_trans hge (le_of_lt h0lt1))
      · exact not_lt_of_ge (le_trans (hg_max h hh) hge) hlt
    · by_contra hge
      push Not at hge
      have hex : ∃ j : Fin 3, ∃ h ∈ X.bundle j, u (X.bundle 1) < u (X.bundle j \ {h}) := by
        unfold EFX0Feasible at hnot1; push Not at hnot1; exact hnot1
      obtain ⟨j, h, hh, hlt⟩ := hex
      rcases fin3_cases j with rfl | rfl | rfl
      · have h1lt0 : u (X.bundle 1) < u (X.bundle 0) := lt_of_lt_of_le hlt (hmono Finset.sdiff_subset)
        apply hnot0
        intro k x hx
        rcases fin3_cases k with rfl | rfl | rfl
        · exact hmono Finset.sdiff_subset
        · exact le_trans (hmono Finset.sdiff_subset) (le_of_lt h1lt0)
        · exact le_trans (hg_max x hx) (le_trans hge (le_of_lt h1lt0))
      · exact not_lt_of_ge (hmono Finset.sdiff_subset) hlt
      · exact not_lt_of_ge (le_trans (hg_max h hh) hge) hlt
  obtain ⟨g₁, hg₁_mem, hg₁_gt⟩ := hobs1 u₁ hmono₁ h1_0 h1_1
  obtain ⟨g₂, hg₂_mem, hg₂_gt⟩ := hobs1 u₂ hmono₂ h2_0 h2_1
  -- Step 3: Prove `u₀ (X.bundle 0) ≠ u₀ (X.bundle 1)` (using `4 ≤ |γ|` + non-degeneracy of `u₀`).
  have h01_neq : u₀ (X.bundle 0) ≠ u₀ (X.bundle 1) := by
    apply hnd₀
    intro heq
    have h0_emp : X.bundle 0 = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro x hx
      exact Finset.disjoint_left.mp (X.pairwise_disjoint (by decide : (0 : Fin 3) ≠ 1)) hx (heq ▸ hx)
    have h1_emp : X.bundle 1 = ∅ := heq.symm.trans h0_emp
    have h2_univ : X.bundle 2 = Finset.univ := by
      ext x
      simp only [Finset.mem_univ, iff_true]
      obtain ⟨j, hj⟩ := (X.isComplete_iff).mp hX_comp x
      rcases fin3_cases j with rfl | rfl | rfl
      · rw [h0_emp] at hj; exact absurd hj (Finset.notMem_empty x)
      · rw [h1_emp] at hj; exact absurd hj (Finset.notMem_empty x)
      · exact hj
    have hcard_sdiff : 1 ≤ (X.bundle 2 \ {g₁}).card := by
      rw [Finset.sdiff_singleton_eq_erase]
      have h1 := Finset.card_erase_add_one hg₁_mem
      have h2 : (X.bundle 2).card = Fintype.card γ := by rw [h2_univ, Finset.card_univ]
      omega
    obtain ⟨h, hh⟩ := Finset.card_pos.mp (by omega : 0 < (X.bundle 2 \ {g₁}).card)
    have hlt_emp : u₀ ∅ < u₀ (X.bundle 2 \ {g₁}) := by
      have h1 := hsmono₀ ∅ h (Finset.notMem_empty h)
      have hsub : insert h ∅ ⊆ X.bundle 2 \ {g₁} := by
        intro x hx
        have hxh : x = h := by simpa using hx
        exact hxh ▸ hh
      exact lt_of_lt_of_le h1 (hmono₀ hsub)
    have hfeas := hinv0 2 g₁ hg₁_mem
    rw [h0_emp] at hfeas
    exact not_lt_of_ge hfeas hlt_emp
  -- Let `(a, b)` be `(0, 1)` or `(1, 0)` so that `u₀ (X.bundle a) < u₀ (X.bundle b)`.
  -- Then `φ(X) = u₀ (X.bundle a)`.
  let a : Fin 3 := if u₀ (X.bundle 0) < u₀ (X.bundle 1) then 0 else 1
  let b : Fin 3 := if u₀ (X.bundle 0) < u₀ (X.bundle 1) then 1 else 0
  have hab_lt : u₀ (X.bundle a) < u₀ (X.bundle b) := by
    dsimp only [a, b]
    split_ifs with h
    · exact h
    · exact lt_of_le_of_ne (le_of_not_gt h) h01_neq.symm
  have hphi_eq : min (u₀ (X.bundle 0)) (u₀ (X.bundle 1)) = u₀ (X.bundle a) := by
    dsimp only [a]
    split_ifs with h
    · exact min_eq_left (le_of_lt h)
    · exact min_eq_right (le_of_not_gt h)
  have hinv_a : EFX0Feasible u₀ X a := by dsimp only [a]; split_ifs <;> assumption
  have hdisj_ab : Disjoint (X.bundle a) (X.bundle b) := by
    dsimp only [a, b]; split_ifs
    · exact X.pairwise_disjoint (by decide)
    · exact X.pairwise_disjoint (by decide)
  have hdisj_a2 : Disjoint (X.bundle a) (X.bundle 2) := by
    dsimp only [a]; split_ifs
    · exact X.pairwise_disjoint (by decide)
    · exact X.pairwise_disjoint (by decide)
  have hdisj_b2 : Disjoint (X.bundle b) (X.bundle 2) := by
    dsimp only [b]; split_ifs
    · exact X.pairwise_disjoint (by decide)
    · exact X.pairwise_disjoint (by decide)
  have hcov_ab2 : X.bundle a ∪ X.bundle b ∪ X.bundle 2 = Finset.univ := by
    ext x
    simp only [Finset.mem_univ, iff_true, Finset.mem_union]
    obtain ⟨j, hj⟩ := (X.isComplete_iff).mp hX_comp x
    dsimp only [a, b]
    split_ifs <;> rcases fin3_cases j with rfl | rfl | rfl <;> tauto
  have hg₁_gt_b : u₁ (X.bundle b) < u₁ (X.bundle 2 \ {g₁}) := by
    dsimp only [b]; split_ifs
    · exact lt_of_le_of_lt (le_max_right _ _) hg₁_gt
    · exact lt_of_le_of_lt (le_max_left _ _) hg₁_gt
  have hg₂_gt_b : u₂ (X.bundle b) < u₂ (X.bundle 2 \ {g₂}) := by
    dsimp only [b]; split_ifs
    · exact lt_of_le_of_lt (le_max_right _ _) hg₂_gt
    · exact lt_of_le_of_lt (le_max_left _ _) hg₂_gt
  -- Reusable Case-1 helper: given `g ∈ X.bundle 2` and an agent `u ∈ {u₁, u₂}` with
  -- `u (insert g (X.bundle a)) ≤ u (X.bundle 2 \ {g})` and `u (X.bundle b) < u (X.bundle 2 \ {g})`,
  -- produce a complete 3-partition `Z` satisfying the invariants with `u₀ (X.bundle a) < min(Z₀, Z₁)`.
  have hcase1_helper : ∀ (g : γ) (hg : g ∈ X.bundle 2) (isU1 : Bool),
      (if isU1 then u₁ (insert g (X.bundle a)) ≤ u₁ (X.bundle 2 \ {g}) ∧
          u₁ (X.bundle b) < u₁ (X.bundle 2 \ {g})
       else u₂ (insert g (X.bundle a)) ≤ u₂ (X.bundle 2 \ {g}) ∧
          u₂ (X.bundle b) < u₂ (X.bundle 2 \ {g})) →
      ∃ Z : PartialAlloc (Fin 3) γ, Z.IsComplete ∧
        EFX0Feasible u₀ Z 0 ∧ EFX0Feasible u₀ Z 1 ∧
        (EFX0Feasible u₁ Z 2 ∨ EFX0Feasible u₂ Z 2) ∧
        u₀ (X.bundle a) < min (u₀ (Z.bundle 0)) (u₀ (Z.bundle 1)) := by
    intro g hg isU1 hu_cond
    have hg_not_a : g ∉ X.bundle a := Finset.disjoint_right.mp hdisj_a2 hg
    have hg_not_b : g ∉ X.bundle b := Finset.disjoint_right.mp hdisj_b2 hg
    let Tset : Finset (Finset γ) :=
      (insert g (X.bundle a)).powerset.filter (fun T => u₀ (X.bundle a) < u₀ T)
    have hTset_ne : Tset.Nonempty :=
      ⟨insert g (X.bundle a), Finset.mem_filter.mpr
        ⟨Finset.mem_powerset_self _, hsmono₀ (X.bundle a) g hg_not_a⟩⟩
    obtain ⟨X'₀, hX'₀_mem, hX'₀_min⟩ := Tset.exists_min_image Finset.card hTset_ne
    have hX'₀_sub : X'₀ ⊆ insert g (X.bundle a) := Finset.mem_powerset.mp (Finset.mem_filter.mp hX'₀_mem).1
    have hX'₀_gt : u₀ (X.bundle a) < u₀ X'₀ := (Finset.mem_filter.mp hX'₀_mem).2
    let X'₁ := X.bundle b
    let X'₂ := (X.bundle 2 \ {g}) ∪ ((insert g (X.bundle a)) \ X'₀)
    have hd_ins_2g : Disjoint (insert g (X.bundle a)) (X.bundle 2 \ {g}) := by
      rw [Finset.disjoint_insert_left]
      exact ⟨by simp, hdisj_a2.mono_right Finset.sdiff_subset⟩
    have hd_ins_b : Disjoint (insert g (X.bundle a)) X'₁ := by
      rw [Finset.disjoint_insert_left]
      exact ⟨hg_not_b, hdisj_ab⟩
    have h01' : Disjoint X'₀ X'₁ := hd_ins_b.mono_left hX'₀_sub
    have h02' : Disjoint X'₀ X'₂ := by
      rw [Finset.disjoint_union_right]
      exact ⟨hd_ins_2g.mono_left hX'₀_sub, Finset.disjoint_sdiff⟩
    have h12' : Disjoint X'₁ X'₂ := by
      rw [Finset.disjoint_union_right]
      exact ⟨hdisj_b2.mono_right Finset.sdiff_subset,
        hd_ins_b.symm.mono_right Finset.sdiff_subset⟩
    have hcov' : X'₀ ∪ X'₁ ∪ X'₂ = Finset.univ := by
      ext x
      simp only [Finset.mem_univ, iff_true, Finset.mem_union, Finset.mem_sdiff,
        Finset.mem_singleton, X'₁, X'₂]
      have hx : x ∈ X.bundle a ∪ X.bundle b ∪ X.bundle 2 := by rw [hcov_ab2]; exact Finset.mem_univ x
      by_cases hx0 : x ∈ X'₀
      · exact Or.inl (Or.inl hx0)
      · rcases Finset.mem_union.mp hx with hxab | hx2
        · rcases Finset.mem_union.mp hxab with hxa | hxb
          · exact Or.inr (Or.inr ⟨Finset.mem_insert_of_mem hxa, hx0⟩)
          · exact Or.inl (Or.inr hxb)
        · by_cases hxg : x = g
          · exact Or.inr (Or.inr ⟨by rw [hxg]; exact Finset.mem_insert_self g _, hx0⟩)
          · exact Or.inr (Or.inl ⟨hx2, hxg⟩)
    let X' := mkAlloc3 X'₀ X'₁ X'₂ h01' h02' h12'
    have hX'_comp : X'.IsComplete := mkAlloc3_isComplete X'₀ X'₁ X'₂ h01' h02' h12' hcov'
    have hX'_inv2 : EFX0Feasible u₁ X' 2 ∨ EFX0Feasible u₂ X' 2 := by
      cases isU1
      · right
        simp only [Bool.false_eq_true, ite_false] at hu_cond
        apply efx0Feasible_of_max hmono₂
        intro j
        rcases fin3_cases j with rfl | rfl | rfl
        · exact le_trans (hmono₂ hX'₀_sub) (le_trans hu_cond.1 (hmono₂ Finset.subset_union_left))
        · exact le_trans (le_of_lt hu_cond.2) (hmono₂ Finset.subset_union_left)
        · exact le_rfl
      · left
        simp only [ite_true] at hu_cond
        apply efx0Feasible_of_max hmono₁
        intro j
        rcases fin3_cases j with rfl | rfl | rfl
        · exact le_trans (hmono₁ hX'₀_sub) (le_trans hu_cond.1 (hmono₁ Finset.subset_union_left))
        · exact le_trans (le_of_lt hu_cond.2) (hmono₁ Finset.subset_union_left)
        · exact le_rfl
    have hX'_phi_gt : u₀ (X.bundle a) < min (u₀ (X'.bundle 0)) (u₀ (X'.bundle 1)) :=
      lt_min hX'₀_gt hab_lt
    by_cases hX'_feas : EFX0Feasible u₀ X' 0 ∧ EFX0Feasible u₀ X' 1
    · exact ⟨X', hX'_comp, hX'_feas.1, hX'_feas.2, hX'_inv2, hX'_phi_gt⟩
    · -- Otherwise, by Observation 2, `X'₀` and `X'₁` don't strongly envy each other, so `X'₂` must be larger than `min(X'₀, X'₁)`.
      have h0_no_1 : ∀ x ∈ X'₁, u₀ (X'₁ \ {x}) ≤ u₀ X'₀ := fun x hx =>
        le_trans (hinv_a b x hx) (le_of_lt hX'₀_gt)
      have h1_no_0 : ∀ x ∈ X'₀, u₀ (X'₀ \ {x}) ≤ u₀ X'₁ := by
        intro x hx
        have hle_a : u₀ (X'₀ \ {x}) ≤ u₀ (X.bundle a) := by
          by_contra hbad
          push Not at hbad
          have hsub : X'₀ \ {x} ⊆ insert g (X.bundle a) := Finset.sdiff_subset.trans hX'₀_sub
          have hmem : X'₀ \ {x} ∈ Tset :=
            Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hsub, hbad⟩
          have hcard_le := hX'₀_min (X'₀ \ {x}) hmem
          rw [Finset.sdiff_singleton_eq_erase] at hcard_le
          have := Finset.card_erase_add_one hx
          omega
        exact le_trans hle_a (le_of_lt hab_lt)
      have hX'2_gt : min (u₀ X'₀) (u₀ X'₁) < u₀ X'₂ := by
        by_contra hle
        push Not at hle
        apply hX'_feas
        constructor
        · intro j x hx
          rcases fin3_cases j with rfl | rfl | rfl
          · exact hmono₀ Finset.sdiff_subset
          · exact h0_no_1 x hx
          · exact le_trans (hmono₀ Finset.sdiff_subset) (le_trans hle (min_le_left _ _))
        · intro j x hx
          rcases fin3_cases j with rfl | rfl | rfl
          · exact h1_no_0 x hx
          · exact hmono₀ Finset.sdiff_subset
          · exact le_trans (hmono₀ Finset.sdiff_subset) (le_trans hle (min_le_right _ _))
      have hmin3_eq : min (u₀ X'₀) (u₀ X'₁) ≤ minBundleVal (fun (_ : Fin 3) => u₀) 0 X' := by
        unfold minBundleVal
        rw [Finset.le_inf'_iff]
        intro j _
        rcases fin3_cases j with rfl | rfl | rfl
        · exact min_le_left _ _
        · exact min_le_right _ _
        · exact le_of_lt hX'2_gt
      obtain ⟨Z, hZ_comp, hZ0, hZ1, hZ2, hZ_min⟩ := pr_and_reinit hmono₀ hmono₁ X' hX'_comp
      exact ⟨Z, hZ_comp, hZ0, hZ1, Or.inl hZ2, lt_of_lt_of_le hX'_phi_gt (le_trans hmin3_eq hZ_min)⟩
  -- Step 4: Case split on Case 1 vs Case 2!
  by_cases hcase1_1 : u₁ (insert g₁ (X.bundle a)) ≤ u₁ (X.bundle 2 \ {g₁})
  · exact Or.inr (by
      rw [hphi_eq]
      exact hcase1_helper g₁ hg₁_mem true ⟨hcase1_1, hg₁_gt_b⟩)
  by_cases hcase1_2 : u₂ (insert g₂ (X.bundle a)) ≤ u₂ (X.bundle 2 \ {g₂})
  · exact Or.inr (by
      rw [hphi_eq]
      exact hcase1_helper g₂ hg₂_mem false ⟨hcase1_2, hg₂_gt_b⟩)
  -- Case 2: Both `u₁ (X.bundle 2 \ {g₁}) < u₁ (insert g₁ (X.bundle a))`
  -- and `u₂ (X.bundle 2 \ {g₂}) < u₂ (insert g₂ (X.bundle a))`.
  push Not at hcase1_1 hcase1_2
  let S := X.bundle a ∪ X.bundle 2
  have hpart1_disj : Disjoint (insert g₁ (X.bundle a)) (X.bundle 2 \ {g₁}) := by
    rw [Finset.disjoint_insert_left]
    exact ⟨by simp, hdisj_a2.mono_right Finset.sdiff_subset⟩
  have hpart1_cov : insert g₁ (X.bundle a) ∪ (X.bundle 2 \ {g₁}) = S := by
    ext x
    simp only [S, Finset.mem_union, Finset.mem_insert, Finset.mem_sdiff, Finset.mem_singleton]
    constructor
    · rintro ((rfl | hxa) | ⟨hx2, _⟩)
      · exact Or.inr hg₁_mem
      · exact Or.inl hxa
      · exact Or.inr hx2
    · rintro (hxa | hx2)
      · exact Or.inl (Or.inr hxa)
      · by_cases hxg : x = g₁
        · exact Or.inl (Or.inl hxg)
        · exact Or.inr ⟨hx2, hxg⟩
  have hpart2_disj : Disjoint (insert g₂ (X.bundle a)) (X.bundle 2 \ {g₂}) := by
    rw [Finset.disjoint_insert_left]
    exact ⟨by simp, hdisj_a2.mono_right Finset.sdiff_subset⟩
  have hpart2_cov : insert g₂ (X.bundle a) ∪ (X.bundle 2 \ {g₂}) = S := by
    ext x
    simp only [S, Finset.mem_union, Finset.mem_insert, Finset.mem_sdiff, Finset.mem_singleton]
    constructor
    · rintro ((rfl | hxa) | ⟨hx2, _⟩)
      · exact Or.inr hg₂_mem
      · exact Or.inl hxa
      · exact Or.inr hx2
    · rintro (hxa | hx2)
      · exact Or.inl (Or.inr hxa)
      · by_cases hxg : x = g₂
        · exact Or.inl (Or.inl hxg)
        · exact Or.inr ⟨hx2, hxg⟩
  -- Run 2-agent PR on `S = X_a ∪ X_2` for agent 1 (`u₁`).
  obtain ⟨Ya, Yb, hYab_disj, hYab_cov, hYa_efx, hYb_efx, hYab_min⟩ :=
    pr_two_on_subset hmono₁ hpart1_disj hpart1_cov
  -- Let agent 2 (`u₂`) choose her favorite bundle among `Ya, Yb` as `Y₂` (and the other as `Y₁`).
  let Y₁ : Finset γ := if u₂ Ya ≤ u₂ Yb then Ya else Yb
  let Y₂ : Finset γ := if u₂ Ya ≤ u₂ Yb then Yb else Ya
  have hY12_disj : Disjoint Y₁ Y₂ := by
    dsimp only [Y₁, Y₂]; split_ifs
    · exact hYab_disj
    · exact hYab_disj.symm
  have hY12_cov : Y₁ ∪ Y₂ = S := by
    dsimp only [Y₁, Y₂]; split_ifs
    · exact hYab_cov
    · rw [Finset.union_comm]; exact hYab_cov
  have hY1_efx_Y2 : ∀ g ∈ Y₂, u₁ (Y₂ \ {g}) ≤ u₁ Y₁ := by
    dsimp only [Y₁, Y₂]; split_ifs
    · exact hYa_efx
    · exact hYb_efx
  have hY1_gt_b : u₁ (X.bundle b) < u₁ Y₁ := by
    have h1 : u₁ (X.bundle 2 \ {g₁}) ≤ min (u₁ Ya) (u₁ Yb) := by
      have hmin_eq : min (u₁ (insert g₁ (X.bundle a))) (u₁ (X.bundle 2 \ {g₁})) =
          u₁ (X.bundle 2 \ {g₁}) := min_eq_right (le_of_lt hcase1_1)
      rwa [hmin_eq] at hYab_min
    have h2 : min (u₁ Ya) (u₁ Yb) ≤ u₁ Y₁ := by
      dsimp only [Y₁]; split_ifs
      · exact min_le_left _ _
      · exact min_le_right _ _
    exact lt_of_lt_of_le hg₁_gt_b (le_trans h1 h2)
  have hY2_ge_Y1 : u₂ Y₁ ≤ u₂ Y₂ := by
    dsimp only [Y₁, Y₂]; split_ifs with h
    · exact h
    · exact le_of_not_ge h
  have hY2_gt_b : u₂ (X.bundle b) < u₂ Y₂ := by
    have hmms_bound := hmms₂ S (insert g₂ (X.bundle a)) (X.bundle 2 \ {g₂}) Y₁ Y₂
      hpart2_disj hpart2_cov hY12_disj hY12_cov
    rw [min_eq_right (le_of_lt hcase1_2), max_eq_right hY2_ge_Y1] at hmms_bound
    exact lt_of_lt_of_le hg₂_gt_b hmms_bound
  have hdisj_bS : Disjoint (X.bundle b) S := by
    rw [Finset.disjoint_union_right]
    exact ⟨hdisj_ab.symm, hdisj_b2⟩
  have hdisj_bY1 : Disjoint (X.bundle b) Y₁ := hdisj_bS.mono_right (hY12_cov ▸ Finset.subset_union_left)
  have hdisj_bY2 : Disjoint (X.bundle b) Y₂ := hdisj_bS.mono_right (hY12_cov ▸ Finset.subset_union_right)
  have hcov_bY12 : X.bundle b ∪ Y₁ ∪ Y₂ = Finset.univ := by
    rw [Finset.union_assoc, hY12_cov]
    ext x
    simp only [S, Finset.mem_univ, iff_true, Finset.mem_union]
    have hx : x ∈ X.bundle a ∪ X.bundle b ∪ X.bundle 2 := by rw [hcov_ab2]; exact Finset.mem_univ x
    rcases Finset.mem_union.mp hx with hxab | hx2
    · rcases Finset.mem_union.mp hxab with hxa | hxb <;> tauto
    · tauto
  let P' := mkAlloc3 (X.bundle b) Y₁ Y₂ hdisj_bY1 hdisj_bY2 hY12_disj
  have hP'_comp : P'.IsComplete := mkAlloc3_isComplete (X.bundle b) Y₁ Y₂ hdisj_bY1 hdisj_bY2 hY12_disj hcov_bY12
  have hP'_feas1 : EFX0Feasible u₁ P' 1 := by
    intro j g hg
    rcases fin3_cases j with rfl | rfl | rfl
    · exact le_trans (hmono₁ Finset.sdiff_subset) (le_of_lt hY1_gt_b)
    · exact hmono₁ Finset.sdiff_subset
    · exact hY1_efx_Y2 g hg
  have hP'_feas2 : EFX0Feasible u₂ P' 2 := by
    intro j g hg
    rcases fin3_cases j with rfl | rfl | rfl
    · exact le_trans (hmono₂ Finset.sdiff_subset) (le_of_lt hY2_gt_b)
    · exact le_trans (hmono₂ Finset.sdiff_subset) hY2_ge_Y1
    · exact hmono₂ Finset.sdiff_subset
  -- Now check agent 0 (`u₀`) on `P' = (X.bundle b, Y₁, Y₂)`!
  by_cases hP'_feas0 : EFX0Feasible u₀ P' 0
  · exact Or.inl ⟨P', hP'_comp, hP'_feas0, hP'_feas1, hP'_feas2⟩
  -- Agent 0 strongly envies `Y₁` or `Y₂` (or both).
  right
  rw [hphi_eq]
  by_cases hboth : u₀ (X.bundle b) < u₀ Y₁ ∧ u₀ (X.bundle b) < u₀ Y₂
  · -- Subcase 2b: `u₀ (X.bundle b) < min (u₀ Y₁) (u₀ Y₂)` — run PR on `P'` under `u₀`!
    obtain ⟨Z, hZ_comp, hZ0, hZ1, hZ2, hZ_min⟩ := pr_and_reinit hmono₀ hmono₁ P' hP'_comp
    have hmin_P' : u₀ (X.bundle b) ≤ minBundleVal (fun (_ : Fin 3) => u₀) 0 P' := by
      unfold minBundleVal
      rw [Finset.le_inf'_iff]
      intro j _
      rcases fin3_cases j with rfl | rfl | rfl
      · exact le_rfl
      · exact le_of_lt hboth.1
      · exact le_of_lt hboth.2
    exact ⟨Z, hZ_comp, hZ0, hZ1, Or.inl hZ2, lt_of_lt_of_le hab_lt (le_trans hmin_P' hZ_min)⟩
  · -- Subcase 2c/2d: Agent 0 strongly envies at least one of `Y₁, Y₂` — compress that bundle!
    have hex_env : (u₀ (X.bundle b) < u₀ Y₁) ∨ (u₀ (X.bundle b) < u₀ Y₂) := by
      unfold EFX0Feasible at hP'_feas0
      push Not at hP'_feas0
      obtain ⟨j, g, _, hlt⟩ := hP'_feas0
      rcases fin3_cases j with rfl | rfl | rfl
      · exact absurd hlt (not_lt_of_ge (hmono₀ Finset.sdiff_subset))
      · exact Or.inl (lt_of_lt_of_le hlt (hmono₀ Finset.sdiff_subset))
      · exact Or.inr (lt_of_lt_of_le hlt (hmono₀ Finset.sdiff_subset))
    -- Reusable compression helper for compressing `Yenv` into `Ȳ` and merging `Yenv \ Ȳ` into `Ykeep`.
    have hcompress : ∀ (Yenv Ykeep : Finset γ)
        (hd_be : Disjoint (X.bundle b) Yenv) (hd_bk : Disjoint (X.bundle b) Ykeep)
        (hd_ek : Disjoint Yenv Ykeep),
        X.bundle b ∪ Yenv ∪ Ykeep = Finset.univ →
        u₀ (X.bundle b) < u₀ Yenv →
        (EFX0Feasible u₁ (mkAlloc3 (X.bundle b) Yenv Ykeep hd_be hd_bk hd_ek) 2 ∨
          EFX0Feasible u₂ (mkAlloc3 (X.bundle b) Yenv Ykeep hd_be hd_bk hd_ek) 2) →
        ∃ Z : PartialAlloc (Fin 3) γ, Z.IsComplete ∧
          EFX0Feasible u₀ Z 0 ∧ EFX0Feasible u₀ Z 1 ∧
          (EFX0Feasible u₁ Z 2 ∨ EFX0Feasible u₂ Z 2) ∧
          u₀ (X.bundle a) < min (u₀ (Z.bundle 0)) (u₀ (Z.bundle 1)) := by
      intro Yenv Ykeep hd_be hd_bk hd_ek hcov_bek hlt_env hfeas_keep
      let Tset : Finset (Finset γ) := Yenv.powerset.filter (fun T => u₀ (X.bundle b) < u₀ T)
      have hTne : Tset.Nonempty := ⟨Yenv, Finset.mem_filter.mpr ⟨Finset.mem_powerset_self _, hlt_env⟩⟩
      obtain ⟨Ybar, hYbar_mem, hYbar_min⟩ := Tset.exists_min_image Finset.card hTne
      have hYbar_sub : Ybar ⊆ Yenv := Finset.mem_powerset.mp (Finset.mem_filter.mp hYbar_mem).1
      have hYbar_gt : u₀ (X.bundle b) < u₀ Ybar := (Finset.mem_filter.mp hYbar_mem).2
      let X''₂ := Ykeep ∪ (Yenv \ Ybar)
      have hd01'' : Disjoint (X.bundle b) Ybar := hd_be.mono_right hYbar_sub
      have hd02'' : Disjoint (X.bundle b) X''₂ :=
        Finset.disjoint_union_right.mpr ⟨hd_bk, hd_be.mono_right Finset.sdiff_subset⟩
      have hd12'' : Disjoint Ybar X''₂ :=
        Finset.disjoint_union_right.mpr ⟨hd_ek.mono_left hYbar_sub, Finset.disjoint_sdiff⟩
      have hcov'' : X.bundle b ∪ Ybar ∪ X''₂ = Finset.univ := by
        ext x
        simp only [X''₂, Finset.mem_univ, iff_true, Finset.mem_union, Finset.mem_sdiff]
        have hx : x ∈ X.bundle b ∪ Yenv ∪ Ykeep := by rw [hcov_bek]; exact Finset.mem_univ x
        by_cases hxb : x ∈ Ybar
        · exact Or.inl (Or.inr hxb)
        · rcases Finset.mem_union.mp hx with h12 | h3
          · rcases Finset.mem_union.mp h12 with h1 | h2
            · exact Or.inl (Or.inl h1)
            · exact Or.inr (Or.inr ⟨h2, hxb⟩)
          · exact Or.inr (Or.inl h3)
      let X'' := mkAlloc3 (X.bundle b) Ybar X''₂ hd01'' hd02'' hd12''
      have hX''_comp : X''.IsComplete := mkAlloc3_isComplete _ _ _ hd01'' hd02'' hd12'' hcov''
      have hX''_inv2 : EFX0Feasible u₁ X'' 2 ∨ EFX0Feasible u₂ X'' 2 := by
        rcases hfeas_keep with hf1 | hf2
        · left
          intro j g hg
          rcases fin3_cases j with rfl | rfl | rfl
          · exact le_trans (hf1 0 g hg) (hmono₁ Finset.subset_union_left)
          · exact le_trans (hmono₁ (Finset.sdiff_subset_sdiff hYbar_sub Finset.Subset.rfl))
              (le_trans (hf1 1 g (hYbar_sub hg)) (hmono₁ Finset.subset_union_left))
          · exact hmono₁ Finset.sdiff_subset
        · right
          intro j g hg
          rcases fin3_cases j with rfl | rfl | rfl
          · exact le_trans (hf2 0 g hg) (hmono₂ Finset.subset_union_left)
          · exact le_trans (hmono₂ (Finset.sdiff_subset_sdiff hYbar_sub Finset.Subset.rfl))
              (le_trans (hf2 1 g (hYbar_sub hg)) (hmono₂ Finset.subset_union_left))
          · exact hmono₂ Finset.sdiff_subset
      have hmin''_eq : min (u₀ (X''.bundle 0)) (u₀ (X''.bundle 1)) = u₀ (X.bundle b) :=
        min_eq_left (le_of_lt hYbar_gt)
      by_cases hX''_feas : EFX0Feasible u₀ X'' 0 ∧ EFX0Feasible u₀ X'' 1
      · exact ⟨X'', hX''_comp, hX''_feas.1, hX''_feas.2, hX''_inv2, by rw [hmin''_eq]; exact hab_lt⟩
      · have h0_no_1 : ∀ g ∈ Ybar, u₀ (Ybar \ {g}) ≤ u₀ (X.bundle b) := by
          intro g hg
          by_contra hbad
          push Not at hbad
          have hsub : Ybar \ {g} ⊆ Yenv := Finset.sdiff_subset.trans hYbar_sub
          have hmem : Ybar \ {g} ∈ Tset :=
            Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hsub, hbad⟩
          have hcard_le := hYbar_min (Ybar \ {g}) hmem
          rw [Finset.sdiff_singleton_eq_erase] at hcard_le
          have := Finset.card_erase_add_one hg
          omega
        have hX''2_gt : u₀ (X.bundle b) < u₀ X''₂ := by
          by_contra hle
          push Not at hle
          apply hX''_feas
          constructor
          · intro j g hg
            rcases fin3_cases j with rfl | rfl | rfl
            · exact hmono₀ Finset.sdiff_subset
            · exact h0_no_1 g hg
            · exact le_trans (hmono₀ Finset.sdiff_subset) hle
          · intro j g hg
            rcases fin3_cases j with rfl | rfl | rfl
            · exact le_trans (hmono₀ Finset.sdiff_subset) (le_of_lt hYbar_gt)
            · exact hmono₀ Finset.sdiff_subset
            · exact le_trans (hmono₀ Finset.sdiff_subset) (le_trans hle (le_of_lt hYbar_gt))
        have hmin3_X'' : u₀ (X.bundle b) ≤ minBundleVal (fun (_ : Fin 3) => u₀) 0 X'' := by
          unfold minBundleVal
          rw [Finset.le_inf'_iff]
          intro j _
          rcases fin3_cases j with rfl | rfl | rfl
          · exact le_rfl
          · exact le_of_lt hYbar_gt
          · exact le_of_lt hX''2_gt
        obtain ⟨Z, hZ_comp, hZ0, hZ1, hZ2, hZ_min⟩ := pr_and_reinit hmono₀ hmono₁ X'' hX''_comp
        exact ⟨Z, hZ_comp, hZ0, hZ1, Or.inl hZ2, lt_of_lt_of_le hab_lt (le_trans hmin3_X'' hZ_min)⟩
    rcases hex_env with hlt1 | hlt2
    · exact hcompress Y₁ Y₂ hdisj_bY1 hdisj_bY2 hY12_disj hcov_bY12 hlt1 (Or.inr hP'_feas2)
    · have hcov_swap : X.bundle b ∪ Y₂ ∪ Y₁ = Finset.univ := by
        rw [Finset.union_assoc, Finset.union_comm Y₂ Y₁, ← Finset.union_assoc]
        exact hcov_bY12
      have hf1_swap : EFX0Feasible u₁ (mkAlloc3 (X.bundle b) Y₂ Y₁ hdisj_bY2 hdisj_bY1 hY12_disj.symm) 2 := by
        intro j g hg
        rcases fin3_cases j with rfl | rfl | rfl
        · exact le_trans (hmono₁ Finset.sdiff_subset) (le_of_lt hY1_gt_b)
        · exact hY1_efx_Y2 g hg
        · exact hmono₁ Finset.sdiff_subset
      exact hcompress Y₂ Y₁ hdisj_bY2 hdisj_bY1 hY12_disj.symm hcov_swap hlt2 (Or.inl hf1_swap)

end ThreeAgentsCore

/-! ## Public Landmark 3-Agent Existence Theorems -/

section ThreeAgentsTheorems

variable {ι γ R : Type*}

/-- **Generalized 3-Agent EFX0 Theorem** (Akrami–Alon–Chaudhury–Garg–Mehlhorn–Mehta 2023):
For any three agents (`Fin 3`) where agents `0` and `1` have arbitrary monotone valuations and
agent `2` has a monotone MMS-feasible valuation, a complete exact `IsEFX0` allocation always exists. -/
theorem exists_complete_isEFX0_three_agents_fin3_mmsFeasible [Fintype γ] [DecidableEq γ]
    [LinearOrder R]
    {val : Fin 3 → Finset γ → R}
    (hmono : MonotoneVal val)
    (hmms : IsMMSFeasible (val 2)) :
    ∃ A : PartialAlloc (Fin 3) γ, A.IsComplete ∧ IsEFX0 val A := by
  classical
  by_cases hcard : Fintype.card γ ≤ 3
  · exact exists_complete_isEFX0_of_card_le hmono (by simpa using hcard)
  · push Not at hcard
    have hcard4 : 4 ≤ Fintype.card γ := hcard
    let e : Fin (Fintype.card γ) ≃ γ := (Fintype.equivFin γ).symm
    let u₀ : Finset γ → R ×ₗ ℕ := pertMonotone val e 0
    have hmono₀ : ∀ ⦃S T : Finset γ⦄, S ⊆ T → u₀ S ≤ u₀ T := fun _ _ h =>
      monotoneVal_pertMonotone hmono e 0 h
    have hsmono₀ : ∀ (S : Finset γ) (g : γ), g ∉ S → u₀ S < u₀ (insert g S) := fun S g hg =>
      strictMono_insert_pertMonotone hmono e 0 S g hg
    have hnd₀ : ∀ ⦃S T : Finset γ⦄, S ≠ T → u₀ S ≠ u₀ T := fun _ _ h =>
      nondegenerate_pertMonotone val e 0 h
    let Good : Finset (PartialAlloc (Fin 3) γ) :=
      Finset.univ.filter (fun X =>
        X.IsComplete ∧ EFX0Feasible u₀ X 0 ∧ EFX0Feasible u₀ X 1 ∧
        (EFX0Feasible (val 1) X 2 ∨ EFX0Feasible (val 2) X 2))
    have hGood_ne : Good.Nonempty := by
      obtain ⟨A₀, hA₀⟩ := PartialAlloc.exists_complete (ι := Fin 3) (γ := γ)
      obtain ⟨Z, hZ_comp, hZ0, hZ1, hZ2, _⟩ :=
        pr_and_reinit hmono₀ (fun _ _ h => hmono 1 h) A₀ hA₀
      exact ⟨Z, Finset.mem_filter.mpr ⟨Finset.mem_univ Z, hZ_comp, hZ0, hZ1, Or.inl hZ2⟩⟩
    let phi : PartialAlloc (Fin 3) γ → R ×ₗ ℕ := fun X => min (u₀ (X.bundle 0)) (u₀ (X.bundle 1))
    obtain ⟨X, hX_mem, hX_max⟩ := Good.exists_max_image phi hGood_ne
    obtain ⟨hX_comp, hinv0, hinv1, hinv2⟩ := (Finset.mem_filter.mp hX_mem).2
    rcases akrami_three_agents_step hmono₀ hsmono₀ hnd₀ (fun _ _ h => hmono 1 h)
      (fun _ _ h => hmono 2 h) hmms hcard4 X hX_comp hinv0 hinv1 hinv2 with
      ⟨A, hA_comp, hA0, hA1, hA2⟩ | ⟨Z, hZ_comp, hZ0, hZ1, hZ2, hZ_lt⟩
    · refine ⟨A, hA_comp, fun i j g hg => ?_⟩
      rcases fin3_cases i with rfl | rfl | rfl
      · have hlex := hA0 j g hg
        rcases Prod.Lex.le_iff.mp hlex with hlt | ⟨heq, _⟩
        · exact le_of_lt hlt
        · exact le_of_eq heq
      · exact hA1 j g hg
      · exact hA2 j g hg
    · have hZ_mem : Z ∈ Good := Finset.mem_filter.mpr ⟨Finset.mem_univ Z, hZ_comp, hZ0, hZ1, hZ2⟩
      exact absurd hZ_lt (not_lt_of_ge (hX_max Z hZ_mem))

/-- Generalized 3-agent theorem for an arbitrary finite agent type `ι` with `Fintype.card ι = 3`,
where some distinguished agent `i₂` has a monotone MMS-feasible valuation and the other two have
arbitrary monotone valuations. -/
theorem exists_complete_isEFX0_three_agents_mmsFeasible [Fintype ι] [DecidableEq ι]
    [Fintype γ] [DecidableEq γ] [LinearOrder R]
    {val : ι → Finset γ → R} (hcard : Fintype.card ι = 3)
    (hmono : MonotoneVal val)
    {i₂ : ι} (hmms : IsMMSFeasible (val i₂)) :
    ∃ A : PartialAlloc ι γ, A.IsComplete ∧ IsEFX0 val A := by
  let e₀ : Fin 3 ≃ ι := (Fintype.equivFinOfCardEq hcard).symm
  let e : Fin 3 ≃ ι := (Equiv.swap (2 : Fin 3) (e₀.symm i₂)).trans e₀
  have he2 : e 2 = i₂ := by simp [e]
  let val' : Fin 3 → Finset γ → R := fun i => val (e i)
  have hmono' : MonotoneVal val' := fun i _ _ h => hmono (e i) h
  have hmms' : IsMMSFeasible (val' 2) := by simpa [val', he2] using hmms
  obtain ⟨A', hA'_comp, hA'_efx0⟩ := exists_complete_isEFX0_three_agents_fin3_mmsFeasible hmono' hmms'
  let A : PartialAlloc ι γ := {
    bundle := fun i => A'.bundle (e.symm i)
    pairwise_disjoint := fun i j hij => A'.pairwise_disjoint (fun h => hij (e.symm.injective h))
  }
  refine ⟨A, ?_, ?_⟩
  · rw [PartialAlloc.isComplete_iff]
    intro g
    obtain ⟨k, hk⟩ := (A'.isComplete_iff).mp hA'_comp g
    exact ⟨e k, by simpa [A] using hk⟩
  · intro i j g hg
    have h := hA'_efx0 (e.symm i) (e.symm j) g hg
    simpa [A, val'] using h

/-- 3-agent EFX0 when two agents are arbitrary monotone and one is monotone cancelable. -/
theorem exists_complete_isEFX0_three_agents_cancelable [Fintype ι] [DecidableEq ι]
    [Fintype γ] [DecidableEq γ] [LinearOrder R]
    {val : ι → Finset γ → R} (hcard : Fintype.card ι = 3)
    (hmono : MonotoneVal val)
    {i₂ : ι} (hcan : ∀ (S T : Finset γ) (g : γ),
      g ∉ S → g ∉ T → val i₂ (insert g S) < val i₂ (insert g T) → val i₂ S < val i₂ T) :
    ∃ A : PartialAlloc ι γ, A.IsComplete ∧ IsEFX0 val A :=
  exists_complete_isEFX0_three_agents_mmsFeasible hcard hmono (isMMSFeasible_of_cancelable hcan)

/-- **Landmark Theorem — 3-Agent Additive Exact EFX0**
(Chaudhury–Garg–Mehlhorn 2020; Akrami–Alon–Chaudhury–Garg–Mehlhorn–Mehta 2023):
Every 3-agent nonnegative additive goods instance admits a complete exact `IsEFX0` allocation. -/
theorem exists_complete_isEFX0_three_agents_additive [Fintype ι] [DecidableEq ι]
    [Fintype γ] [DecidableEq γ]
    [AddCommMonoid R] [LinearOrder R] [IsOrderedCancelAddMonoid R]
    {v : ι → γ → R} (hv : NonnegVal v) (hcard : Fintype.card ι = 3) :
    ∃ A : PartialAlloc ι γ, A.IsComplete ∧ IsEFX0 (bundleVal v) A := by
  have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  let i₂ : ι := Classical.arbitrary ι
  exact exists_complete_isEFX0_three_agents_mmsFeasible hcard (monotoneVal_bundleVal hv)
    (isMMSFeasible_bundleVal v i₂)

/-- Specialization of `exists_complete_isEFX0_three_agents_additive` to `Fin 3`. -/
theorem exists_complete_isEFX0_three_agents_fin3 [Fintype γ] [DecidableEq γ]
    [AddCommMonoid R] [LinearOrder R] [IsOrderedCancelAddMonoid R]
    {v : Fin 3 → γ → R} (hv : NonnegVal v) :
    ∃ A : PartialAlloc (Fin 3) γ, A.IsComplete ∧ IsEFX0 (bundleVal v) A :=
  exists_complete_isEFX0_three_agents_additive hv (Fintype.card_fin 3)

/-- Corollary: Every 3-agent nonnegative additive goods instance admits a complete exact standard
`IsEFX` allocation. -/
theorem exists_complete_isEFX_three_agents_additive [Fintype ι] [DecidableEq ι]
    [Fintype γ] [DecidableEq γ]
    [AddCommMonoid R] [LinearOrder R] [IsOrderedCancelAddMonoid R]
    {v : ι → γ → R} (hv : NonnegVal v) (hcard : Fintype.card ι = 3) :
    ∃ A : PartialAlloc ι γ, A.IsComplete ∧ IsEFX (bundleVal v) A := by
  obtain ⟨A, hcomp, hEFX0⟩ := exists_complete_isEFX0_three_agents_additive hv hcard
  exact ⟨A, hcomp, hEFX0.toIsEFX⟩

end ThreeAgentsTheorems

/-! ## Non-Vacuity Witnesses -/

section NonVacuityWitnesses

/-- Concrete non-additive unit-demand valuation on `Fin 3` goods that is `IsMMSFeasible`. -/
lemma witness_isMMSFeasible_unitDemand :
    ∃ u : Finset (Fin 3) → ℕ,
      (∀ ⦃S T : Finset (Fin 3)⦄, S ⊆ T → u S ≤ u T) ∧
      IsMMSFeasible u ∧
      u ({0, 1} : Finset (Fin 3)) ≠ u {0} + u {1} := by
  let w : Fin 3 → ℕ := fun g => g.1 + 1
  let u : Finset (Fin 3) → ℕ := fun S => S.sup w
  refine ⟨u, fun _ _ h => Finset.sup_mono h, ?_, by decide⟩
  intro S A₁ A₂ B₁ B₂ _ hA _ hB
  by_cases hS : S = ∅
  · have hA1 : A₁ = ∅ := by
      have : A₁ ∪ A₂ = ∅ := hA.trans hS
      exact (Finset.union_eq_empty.mp this).1
    simp [u, hA1]
  · have hSne : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr hS
    obtain ⟨g, hgS, hg_max⟩ := S.exists_max_image w hSne
    have hgu_le : ∀ T ⊆ S, u T ≤ w g := fun T hTS =>
      Finset.sup_le (fun x hx => hg_max x (hTS hx))
    have hA_le : min (u A₁) (u A₂) ≤ w g :=
      le_trans (min_le_left _ _) (hgu_le A₁ (hA ▸ Finset.subset_union_left))
    have hgB : g ∈ B₁ ∪ B₂ := hB.symm ▸ hgS
    have hB_ge : w g ≤ max (u B₁) (u B₂) := by
      rcases Finset.mem_union.mp hgB with hg1 | hg2
      · exact le_trans (Finset.le_sup (f := w) hg1) (le_max_left _ _)
      · exact le_trans (Finset.le_sup (f := w) hg2) (le_max_right _ _)
    exact le_trans hA_le hB_ge

end NonVacuityWitnesses

end EfxGoods
