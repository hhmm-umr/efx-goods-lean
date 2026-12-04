/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Ring.Defs
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.GroupTheory.Perm.List
public import Mathlib.Logic.Relation

/-!
# Core Definitions and Envy-Cycle Elimination for EFX with Indivisible Goods

This module provides the foundational framework for fair division of indivisible goods:

1. **Valuations**: general set valuations (`val : ι → Finset γ → R`) with `NormalizedVal`,
   `MonotoneVal`, `SubadditiveVal`, and `CancelableVal`, together with additive valuations
   (`v : ι → γ → R`, `NonnegVal`, `PosVal`, `bundleVal`).
2. **Allocations**: `PartialAlloc ι γ` (pairwise disjoint bundles, `pool` of unallocated goods,
   `IsComplete`, bundle permutation, item insertion/removal/replacement, and `Fintype` instance).
3. **Fairness & Efficiency Notions**:
   - `IsEF` (exact envy-freeness)
   - `IsEFX0` (strong, zero-tolerant EFX) and `IsEFX` (standard, positive-marginal-value EFX)
   - `IsAlphaEFX0` and `IsAlphaEFX` (multiplicative `α`-approximate EFX)
   - `IsEF1` (envy-free up to one good)
   - `IsEFkX0`, `IsEFkX`, `IsEF2X0`, `IsEF2X` (envy-free up to any `k` goods)
   - `IsPO` (Pareto optimality), `IsMMS`, `IsAlphaMMS`, `mms` (maximin share), `NoPoolEnvy`
4. **Envy-Cycle Elimination Engine** (Lipton–Markakis–Mossel–Saberi 2004):
   - Single-step cycle rotation (`rotateCycle`) and full decycling (`envyCycleElimination`),
     preserving every agent's utility, all fairness notions, pool, and completeness.
   - Existence of unenvied agents (sources) in any acyclic envy graph.
   - Immediate corollary: existence of complete `EF1` allocations for all finite monotone
     (and nonnegative additive) instances (`exists_complete_isEF1`, `exists_complete_isEF1_additive`).
-/

@[expose] public section

namespace EfxGoods

section Valuations

variable {ι γ R : Type*}

/-- Nonnegativity of an additive valuation profile `v : ι → γ → R`. -/
abbrev NonnegVal [LE R] [Zero R] (v : ι → γ → R) : Prop :=
  ∀ i g, 0 ≤ v i g

/-- Strict positivity of an additive valuation profile `v : ι → γ → R`. -/
abbrev PosVal [LT R] [Zero R] (v : ι → γ → R) : Prop :=
  ∀ i g, 0 < v i g

lemma PosVal.nonneg [Preorder R] [Zero R] {v : ι → γ → R} (hv : PosVal v) : NonnegVal v :=
  fun i g => le_of_lt (hv i g)

/-- Additive bundle valuation induced by item values `v : ι → γ → R`. -/
def bundleVal [AddCommMonoid R] (v : ι → γ → R) (i : ι) (S : Finset γ) : R :=
  ∑ g ∈ S, v i g

/-- A set valuation is normalized if every agent values the empty bundle at `0`. -/
def NormalizedVal [Zero R] (val : ι → Finset γ → R) : Prop :=
  ∀ i, val i ∅ = 0

/-- A set valuation is monotone if larger bundles never have smaller value. -/
def MonotoneVal [Preorder R] (val : ι → Finset γ → R) : Prop :=
  ∀ i ⦃S T : Finset γ⦄, S ⊆ T → val i S ≤ val i T

/-- A set valuation is subadditive if `val i (S ∪ T) ≤ val i S + val i T`. -/
def SubadditiveVal [DecidableEq γ] [Add R] [LE R] (val : ι → Finset γ → R) : Prop :=
  ∀ i (S T : Finset γ), val i (S ∪ T) ≤ val i S + val i T

/-- A set valuation is cancelable (Berger et al. 2022) if adding a common item outside `S ∪ T`
never reverses a strict preference. -/
def CancelableVal [DecidableEq γ] [Preorder R] (val : ι → Finset γ → R) : Prop :=
  ∀ i (S T : Finset γ) (g : γ),
    g ∉ S → g ∉ T → val i (insert g S) < val i (insert g T) → val i S < val i T

@[simp]
lemma bundleVal_empty [AddCommMonoid R] (v : ι → γ → R) (i : ι) :
    bundleVal v i ∅ = 0 := by
  simp [bundleVal]

@[simp]
lemma bundleVal_singleton [AddCommMonoid R] (v : ι → γ → R) (i : ι) (g : γ) :
    bundleVal v i {g} = v i g := by
  simp [bundleVal]

lemma bundleVal_insert [DecidableEq γ] [AddCommMonoid R] (v : ι → γ → R) (i : ι)
    {g : γ} {S : Finset γ} (hg : g ∉ S) :
    bundleVal v i (insert g S) = v i g + bundleVal v i S := by
  simp [bundleVal, Finset.sum_insert hg]

lemma bundleVal_erase_add [DecidableEq γ] [AddCommMonoid R] (v : ι → γ → R) (i : ι)
    {g : γ} {S : Finset γ} (hg : g ∈ S) :
    bundleVal v i (S.erase g) + v i g = bundleVal v i S := by
  simpa [bundleVal, add_comm] using Finset.add_sum_erase S (v i) hg

lemma bundleVal_sdiff_singleton_add [DecidableEq γ] [AddCommMonoid R] (v : ι → γ → R) (i : ι)
    {g : γ} {S : Finset γ} (hg : g ∈ S) :
    bundleVal v i (S \ {g}) + v i g = bundleVal v i S := by
  rw [Finset.sdiff_singleton_eq_erase]
  exact bundleVal_erase_add v i hg

lemma bundleVal_union_of_disjoint [DecidableEq γ] [AddCommMonoid R] (v : ι → γ → R) (i : ι)
    {S T : Finset γ} (h : Disjoint S T) :
    bundleVal v i (S ∪ T) = bundleVal v i S + bundleVal v i T := by
  simp [bundleVal, Finset.sum_union h]

lemma bundleVal_sdiff_add_of_subset [DecidableEq γ] [AddCommMonoid R] (v : ι → γ → R) (i : ι)
    {S T : Finset γ} (h : S ⊆ T) :
    bundleVal v i (T \ S) + bundleVal v i S = bundleVal v i T := by
  simpa [bundleVal] using Finset.sum_sdiff h (f := v i)

lemma bundleVal_nonneg [AddCommMonoid R] [PartialOrder R] [IsOrderedAddMonoid R]
    {v : ι → γ → R} (hv : NonnegVal v) (i : ι) (S : Finset γ) :
    0 ≤ bundleVal v i S :=
  Finset.sum_nonneg (fun g _ => hv i g)

lemma bundleVal_mono [AddCommMonoid R] [PartialOrder R] [IsOrderedAddMonoid R]
    {v : ι → γ → R} (hv : NonnegVal v) (i : ι) {S T : Finset γ} (h : S ⊆ T) :
    bundleVal v i S ≤ bundleVal v i T :=
  Finset.sum_le_sum_of_subset_of_nonneg h (fun g _ _ => hv i g)

lemma normalizedVal_bundleVal [AddCommMonoid R] (v : ι → γ → R) :
    NormalizedVal (bundleVal v) :=
  fun i => bundleVal_empty v i

lemma monotoneVal_bundleVal [AddCommMonoid R] [PartialOrder R] [IsOrderedAddMonoid R]
    {v : ι → γ → R} (hv : NonnegVal v) :
    MonotoneVal (bundleVal v) :=
  fun i _ _ h => bundleVal_mono hv i h

lemma subadditiveVal_bundleVal [DecidableEq γ] [AddCommMonoid R] [PartialOrder R]
    [IsOrderedAddMonoid R] {v : ι → γ → R} (hv : NonnegVal v) :
    SubadditiveVal (bundleVal v) := by
  intro i S T
  have hdisj : Disjoint S (T \ S) := Finset.disjoint_sdiff
  have hunion : S ∪ T = S ∪ (T \ S) := (Finset.union_sdiff_self_eq_union).symm
  rw [hunion, bundleVal_union_of_disjoint v i hdisj]
  exact add_le_add_right (bundleVal_mono hv i Finset.sdiff_subset) _

lemma cancelableVal_bundleVal [DecidableEq γ] [AddCommMonoid R] [PartialOrder R]
    [IsOrderedCancelAddMonoid R] (v : ι → γ → R) :
    CancelableVal (bundleVal v) := by
  intro i S T g hS hT hlt
  rw [bundleVal_insert v i hS, bundleVal_insert v i hT] at hlt
  exact lt_of_add_lt_add_left hlt

lemma bundleVal_erase_lt_iff [DecidableEq γ] [AddCommMonoid R] [PartialOrder R]
    [IsOrderedCancelAddMonoid R] (v : ι → γ → R) (i : ι) {g : γ} {S : Finset γ} (hg : g ∈ S) :
    bundleVal v i (S.erase g) < bundleVal v i S ↔ 0 < v i g := by
  have hadd := bundleVal_erase_add v i hg
  constructor
  · intro hlt
    rw [← hadd] at hlt
    exact (lt_add_iff_pos_right _).mp hlt
  · intro hpos
    rw [← hadd]
    exact lt_add_of_pos_right _ hpos

lemma bundleVal_sdiff_singleton_lt_iff [DecidableEq γ] [AddCommMonoid R] [PartialOrder R]
    [IsOrderedCancelAddMonoid R] (v : ι → γ → R) (i : ι) {g : γ} {S : Finset γ} (hg : g ∈ S) :
    bundleVal v i (S \ {g}) < bundleVal v i S ↔ 0 < v i g := by
  rw [Finset.sdiff_singleton_eq_erase]
  exact bundleVal_erase_lt_iff v i hg

lemma val_nonneg_of_normalized_monotone [Preorder R] [Zero R] {val : ι → Finset γ → R}
    (hnorm : NormalizedVal val) (hmono : MonotoneVal val) (i : ι) (S : Finset γ) :
    0 ≤ val i S := by
  rw [← hnorm i]
  exact hmono i (Finset.empty_subset S)

end Valuations

section PartialAlloc

variable {ι γ : Type*}

/-- A partial allocation of goods `γ` to agents `ι`: pairwise disjoint bundles.
The unallocated goods (charity pool) are given by `A.pool`. -/
@[ext]
structure PartialAlloc (ι γ : Type*) where
  bundle : ι → Finset γ
  pairwise_disjoint : Pairwise (fun i j => Disjoint (bundle i) (bundle j))

namespace PartialAlloc

lemma bundle_injective : Function.Injective (PartialAlloc.bundle (ι := ι) (γ := γ)) := by
  intro A B h
  exact PartialAlloc.ext h

instance [Fintype ι] [DecidableEq γ] : DecidableEq (PartialAlloc ι γ) :=
  fun A B => decidable_of_iff (A.bundle = B.bundle) ⟨fun h => bundle_injective h, fun h => by rw [h]⟩

/-- Equivalence between `PartialAlloc ι γ` and pairwise-disjoint bundle functions. -/
def equivSubtype :
    PartialAlloc ι γ ≃ {f : ι → Finset γ // Pairwise (fun i j => Disjoint (f i) (f j))} where
  toFun A := ⟨A.bundle, A.pairwise_disjoint⟩
  invFun f := ⟨f.1, f.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance [Fintype ι] [Fintype γ] [DecidableEq ι] [DecidableEq γ] : Fintype (PartialAlloc ι γ) :=
  letI : DecidablePred (fun f : ι → Finset γ => Pairwise (fun i j => Disjoint (f i) (f j))) :=
    fun f => by
      change Decidable (∀ i j, i ≠ j → Disjoint (f i) (f j))
      infer_instance
  Fintype.ofEquiv _ equivSubtype.symm

/-- The empty partial allocation in which every agent receives `∅` and all goods lie in the pool. -/
def empty : PartialAlloc ι γ where
  bundle := fun _ => ∅
  pairwise_disjoint := fun _ _ _ => Finset.disjoint_empty_left _

instance : Inhabited (PartialAlloc ι γ) := ⟨empty⟩

@[simp]
lemma bundle_empty (i : ι) : (empty : PartialAlloc ι γ).bundle i = ∅ := rfl

/-- The set of all goods currently allocated to some agent. -/
def allocated [Fintype ι] [DecidableEq γ] (A : PartialAlloc ι γ) : Finset γ :=
  Finset.univ.biUnion A.bundle

/-- The pool of unallocated goods (charity pool). -/
def pool [Fintype ι] [Fintype γ] [DecidableEq γ] (A : PartialAlloc ι γ) : Finset γ :=
  Finset.univ \ A.allocated

/-- A partial allocation is complete iff no goods remain unallocated (`pool = ∅`). -/
def IsComplete [Fintype ι] [Fintype γ] [DecidableEq γ] (A : PartialAlloc ι γ) : Prop :=
  A.pool = ∅

instance [Fintype ι] [Fintype γ] [DecidableEq γ] (A : PartialAlloc ι γ) :
    Decidable A.IsComplete := by
  unfold IsComplete
  infer_instance

lemma mem_allocated_iff [Fintype ι] [DecidableEq γ] (A : PartialAlloc ι γ) (g : γ) :
    g ∈ A.allocated ↔ ∃ i, g ∈ A.bundle i := by
  simp [allocated]

lemma mem_pool_iff [Fintype ι] [Fintype γ] [DecidableEq γ] (A : PartialAlloc ι γ) (g : γ) :
    g ∈ A.pool ↔ ∀ i, g ∉ A.bundle i := by
  simp [pool, allocated]

lemma not_mem_bundle_of_mem_pool [Fintype ι] [Fintype γ] [DecidableEq γ]
    (A : PartialAlloc ι γ) {g : γ} (hg : g ∈ A.pool) (i : ι) :
    g ∉ A.bundle i :=
  (A.mem_pool_iff g).mp hg i

lemma disjoint_bundle_pool [Fintype ι] [Fintype γ] [DecidableEq γ]
    (A : PartialAlloc ι γ) (i : ι) :
    Disjoint (A.bundle i) A.pool := by
  rw [Finset.disjoint_left]
  intro g hgi hgp
  exact A.not_mem_bundle_of_mem_pool hgp i hgi

lemma disjoint_allocated_pool [Fintype ι] [Fintype γ] [DecidableEq γ]
    (A : PartialAlloc ι γ) :
    Disjoint A.allocated A.pool :=
  Finset.disjoint_sdiff

lemma allocated_union_pool [Fintype ι] [Fintype γ] [DecidableEq γ]
    (A : PartialAlloc ι γ) :
    A.allocated ∪ A.pool = Finset.univ := by
  simp [pool]

lemma bundle_subset_allocated [Fintype ι] [DecidableEq γ] (A : PartialAlloc ι γ) (i : ι) :
    A.bundle i ⊆ A.allocated :=
  Finset.subset_biUnion_of_mem A.bundle (Finset.mem_univ i)

lemma sum_card_allocated [Fintype ι] [DecidableEq γ] (A : PartialAlloc ι γ) :
    ∑ i, (A.bundle i).card = A.allocated.card := by
  unfold allocated
  rw [Finset.card_biUnion]
  intro i _ j _ hij
  exact A.pairwise_disjoint hij

lemma sum_card_add_pool [Fintype ι] [Fintype γ] [DecidableEq γ] (A : PartialAlloc ι γ) :
    (∑ i, (A.bundle i).card) + A.pool.card = Fintype.card γ := by
  rw [A.sum_card_allocated, ← Finset.card_union_of_disjoint A.disjoint_allocated_pool,
    A.allocated_union_pool, Finset.card_univ]

lemma isComplete_iff [Fintype ι] [Fintype γ] [DecidableEq γ] (A : PartialAlloc ι γ) :
    A.IsComplete ↔ ∀ g : γ, ∃ i : ι, g ∈ A.bundle i := by
  unfold IsComplete
  rw [Finset.eq_empty_iff_forall_notMem]
  simp [mem_pool_iff]

lemma exists_unique_owner_of_isComplete [Fintype ι] [Fintype γ] [DecidableEq γ]
    {A : PartialAlloc ι γ} (hA : A.IsComplete) (g : γ) :
    ∃! i : ι, g ∈ A.bundle i := by
  obtain ⟨i, hi⟩ := (A.isComplete_iff).mp hA g
  refine ⟨i, hi, ?_⟩
  intro j hj
  by_contra hji
  exact Finset.disjoint_left.mp (A.pairwise_disjoint hji) hj hi

lemma sum_card_eq_of_isComplete [Fintype ι] [Fintype γ] [DecidableEq γ]
    {A : PartialAlloc ι γ} (hA : A.IsComplete) :
    ∑ i, (A.bundle i).card = Fintype.card γ := by
  have h := A.sum_card_add_pool
  rw [show A.pool = ∅ from hA, Finset.card_empty, add_zero] at h
  exact h

@[simp]
lemma allocated_empty [Fintype ι] [DecidableEq γ] :
    (empty : PartialAlloc ι γ).allocated = ∅ := by
  ext g
  simp [mem_allocated_iff]

@[simp]
lemma pool_empty [Fintype ι] [Fintype γ] [DecidableEq γ] :
    (empty : PartialAlloc ι γ).pool = Finset.univ := by
  simp [pool]

/-- Construct a complete allocation by assigning an owner `owner g : ι` to every good `g`. -/
def ofOwner [Fintype γ] [DecidableEq ι] (owner : γ → ι) : PartialAlloc ι γ where
  bundle i := Finset.univ.filter (fun g => owner g = i)
  pairwise_disjoint i j hij := by
    dsimp only
    rw [Finset.disjoint_left]
    intro g hgi hgj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hgi hgj
    exact hij (hgi.symm.trans hgj)

@[simp]
lemma mem_bundle_ofOwner [Fintype γ] [DecidableEq ι] (owner : γ → ι) (i : ι) (g : γ) :
    g ∈ (ofOwner owner).bundle i ↔ owner g = i := by
  simp [ofOwner]

lemma isComplete_ofOwner [Fintype ι] [Fintype γ] [DecidableEq ι] [DecidableEq γ]
    (owner : γ → ι) :
    (ofOwner owner).IsComplete := by
  rw [isComplete_iff]
  intro g
  exact ⟨owner g, by simp⟩

lemma exists_complete [Fintype ι] [Nonempty ι] [Fintype γ] [DecidableEq ι] [DecidableEq γ] :
    ∃ A : PartialAlloc ι γ, A.IsComplete :=
  ⟨ofOwner (fun _ => Classical.arbitrary ι), isComplete_ofOwner _⟩

/-- Permute the bundles of `A` by `σ : Equiv.Perm ι`: agent `i` receives `A.bundle (σ i)`. -/
def permute (A : PartialAlloc ι γ) (σ : Equiv.Perm ι) : PartialAlloc ι γ where
  bundle i := A.bundle (σ i)
  pairwise_disjoint _ _ hij := A.pairwise_disjoint (fun h => hij (σ.injective h))

@[simp]
lemma bundle_permute (A : PartialAlloc ι γ) (σ : Equiv.Perm ι) (i : ι) :
    (A.permute σ).bundle i = A.bundle (σ i) := rfl

@[simp]
lemma permute_refl (A : PartialAlloc ι γ) :
    A.permute (Equiv.refl ι) = A := by
  ext i g
  rfl

lemma permute_mul (A : PartialAlloc ι γ) (σ τ : Equiv.Perm ι) :
    (A.permute σ).permute τ = A.permute (σ * τ) := by
  ext i g
  rfl

@[simp]
lemma allocated_permute [Fintype ι] [DecidableEq γ] (A : PartialAlloc ι γ) (σ : Equiv.Perm ι) :
    (A.permute σ).allocated = A.allocated := by
  ext g
  simp only [mem_allocated_iff, bundle_permute]
  exact ⟨fun ⟨i, hi⟩ => ⟨σ i, hi⟩, fun ⟨i, hi⟩ => ⟨σ.symm i, by simpa using hi⟩⟩

@[simp]
lemma pool_permute [Fintype ι] [Fintype γ] [DecidableEq γ]
    (A : PartialAlloc ι γ) (σ : Equiv.Perm ι) :
    (A.permute σ).pool = A.pool := by
  simp [pool]

@[simp]
lemma isComplete_permute [Fintype ι] [Fintype γ] [DecidableEq γ]
    (A : PartialAlloc ι γ) (σ : Equiv.Perm ι) :
    (A.permute σ).IsComplete ↔ A.IsComplete := by
  simp [IsComplete]

/-- Replace agent `i`'s bundle with `S`, given that `S` is disjoint from all other bundles. -/
def replaceBundle [DecidableEq ι] (A : PartialAlloc ι γ) (i : ι) (S : Finset γ)
    (hS : ∀ j, j ≠ i → Disjoint S (A.bundle j)) : PartialAlloc ι γ where
  bundle j := if j = i then S else A.bundle j
  pairwise_disjoint j k hjk := by
    by_cases hj : j = i
    · subst hj
      have hk : k ≠ j := Ne.symm hjk
      simpa [hk] using hS k hk
    · by_cases hk : k = i
      · subst hk
        simpa [hj] using (hS j hj).symm
      · simpa [hj, hk] using A.pairwise_disjoint hjk

@[simp]
lemma bundle_replaceBundle_self [DecidableEq ι] (A : PartialAlloc ι γ) (i : ι) (S : Finset γ)
    (hS : ∀ j, j ≠ i → Disjoint S (A.bundle j)) :
    (A.replaceBundle i S hS).bundle i = S := by
  simp [replaceBundle]

@[simp]
lemma bundle_replaceBundle_ne [DecidableEq ι] (A : PartialAlloc ι γ) (i : ι) (S : Finset γ)
    (hS : ∀ j, j ≠ i → Disjoint S (A.bundle j)) {j : ι} (hji : j ≠ i) :
    (A.replaceBundle i S hS).bundle j = A.bundle j := by
  simp [replaceBundle, hji]

/-- Give an unallocated good `g ∈ A.pool` to agent `i`. -/
def give [Fintype ι] [Fintype γ] [DecidableEq ι] [DecidableEq γ]
    (A : PartialAlloc ι γ) (i : ι) (g : γ) (hg : g ∈ A.pool) : PartialAlloc ι γ :=
  A.replaceBundle i (insert g (A.bundle i)) (fun j hji => by
    rw [Finset.disjoint_insert_left]
    exact ⟨A.not_mem_bundle_of_mem_pool hg j, A.pairwise_disjoint (Ne.symm hji)⟩)

@[simp]
lemma bundle_give_self [Fintype ι] [Fintype γ] [DecidableEq ι] [DecidableEq γ]
    (A : PartialAlloc ι γ) (i : ι) (g : γ) (hg : g ∈ A.pool) :
    (A.give i g hg).bundle i = insert g (A.bundle i) := by
  simp [give]

@[simp]
lemma bundle_give_ne [Fintype ι] [Fintype γ] [DecidableEq ι] [DecidableEq γ]
    (A : PartialAlloc ι γ) (i : ι) (g : γ) (hg : g ∈ A.pool) {j : ι} (hji : j ≠ i) :
    (A.give i g hg).bundle j = A.bundle j := by
  simp [give, hji]

@[simp]
lemma pool_give [Fintype ι] [Fintype γ] [DecidableEq ι] [DecidableEq γ]
    (A : PartialAlloc ι γ) (i : ι) (g : γ) (hg : g ∈ A.pool) :
    (A.give i g hg).pool = A.pool.erase g := by
  ext x
  simp only [mem_pool_iff, Finset.mem_erase]
  constructor
  · intro hx
    refine ⟨?_, ?_⟩
    · intro hxg
      subst hxg
      exact hx i (by simp)
    · intro j
      by_cases hji : j = i
      · subst hji
        intro hmem
        exact hx j (by simp [hmem])
      · simpa [hji] using hx j
  · rintro ⟨hxg, hx⟩ j
    by_cases hji : j = i
    · subst hji
      simp [hxg, hx j]
    · simp [hji, hx j]

lemma card_pool_give [Fintype ι] [Fintype γ] [DecidableEq ι] [DecidableEq γ]
    (A : PartialAlloc ι γ) (i : ι) (g : γ) (hg : g ∈ A.pool) :
    (A.give i g hg).pool.card + 1 = A.pool.card := by
  rw [pool_give]
  exact Finset.card_erase_add_one hg

/-- Remove good `g` from agent `i`'s bundle (returning it to the pool if it was in `A.bundle i`). -/
def removeGood [DecidableEq ι] [DecidableEq γ]
    (A : PartialAlloc ι γ) (i : ι) (g : γ) : PartialAlloc ι γ :=
  A.replaceBundle i ((A.bundle i).erase g) (fun _ hji =>
    (A.pairwise_disjoint (Ne.symm hji)).mono_left (Finset.erase_subset g _))

@[simp]
lemma bundle_removeGood_self [DecidableEq ι] [DecidableEq γ]
    (A : PartialAlloc ι γ) (i : ι) (g : γ) :
    (A.removeGood i g).bundle i = (A.bundle i).erase g := by
  simp [removeGood]

@[simp]
lemma bundle_removeGood_ne [DecidableEq ι] [DecidableEq γ]
    (A : PartialAlloc ι γ) (i : ι) (g : γ) {j : ι} (hji : j ≠ i) :
    (A.removeGood i g).bundle j = A.bundle j := by
  simp [removeGood, hji]

lemma pool_removeGood [Fintype ι] [Fintype γ] [DecidableEq ι] [DecidableEq γ]
    (A : PartialAlloc ι γ) (i : ι) {g : γ} (hg : g ∈ A.bundle i) :
    (A.removeGood i g).pool = insert g A.pool := by
  ext x
  simp only [mem_pool_iff, Finset.mem_insert]
  constructor
  · intro hx
    by_cases hxg : x = g
    · exact Or.inl hxg
    · refine Or.inr (fun j => ?_)
      by_cases hji : j = i
      · subst hji
        simpa [hxg] using hx j
      · simpa [hji] using hx j
  · rintro (rfl | hx) j
    · by_cases hji : j = i
      · subst hji
        simp
      · rw [bundle_removeGood_ne _ _ _ hji]
        exact Finset.disjoint_left.mp (A.pairwise_disjoint (Ne.symm hji)) hg
    · by_cases hji : j = i
      · subst hji
        simp [hx j]
      · simp [hji, hx j]

end PartialAlloc

end PartialAlloc

section FairnessDefinitions

variable {ι γ R : Type*}

/-- Exact envy-freeness (`EF`): no agent prefers another agent's bundle to their own. -/
def IsEF [Preorder R] (val : ι → Finset γ → R) (A : PartialAlloc ι γ) : Prop :=
  ∀ i j, val i (A.bundle j) ≤ val i (A.bundle i)

/-- Strong (zero-tolerant) envy-freeness up to any good (`EFX0`): for every `i, j` and every
`g ∈ A.bundle j`, removing `g` eliminates any envy `i` has toward `j`. -/
def IsEFX0 [DecidableEq γ] [Preorder R] (val : ι → Finset γ → R) (A : PartialAlloc ι γ) : Prop :=
  ∀ i j, ∀ g ∈ A.bundle j, val i (A.bundle j \ {g}) ≤ val i (A.bundle i)

/-- Standard (positive-marginal-value) envy-freeness up to any good (`EFX`): for every `i, j` and
every `g ∈ A.bundle j` with strictly positive marginal value to `i`, removing `g` eliminates
any envy `i` has toward `j`. For additive valuations, `val i (S \ {g}) < val i S ↔ 0 < v i g`. -/
def IsEFX [DecidableEq γ] [Preorder R] (val : ι → Finset γ → R) (A : PartialAlloc ι γ) : Prop :=
  ∀ i j, ∀ g ∈ A.bundle j,
    val i (A.bundle j \ {g}) < val i (A.bundle j) →
    val i (A.bundle j \ {g}) ≤ val i (A.bundle i)

/-- Multiplicative `α`-approximate strong EFX (`α-EFX0`). -/
def IsAlphaEFX0 [DecidableEq γ] [Mul R] [Preorder R]
    (val : ι → Finset γ → R) (α : R) (A : PartialAlloc ι γ) : Prop :=
  ∀ i j, ∀ g ∈ A.bundle j, α * val i (A.bundle j \ {g}) ≤ val i (A.bundle i)

/-- Multiplicative `α`-approximate standard EFX (`α-EFX`). -/
def IsAlphaEFX [DecidableEq γ] [Mul R] [Preorder R]
    (val : ι → Finset γ → R) (α : R) (A : PartialAlloc ι γ) : Prop :=
  ∀ i j, ∀ g ∈ A.bundle j,
    val i (A.bundle j \ {g}) < val i (A.bundle j) →
    α * val i (A.bundle j \ {g}) ≤ val i (A.bundle i)

/-- Envy-freeness up to one good (`EF1`): for every `i, j` with `A.bundle j` nonempty, there exists
some `g ∈ A.bundle j` whose removal eliminates any envy `i` has toward `j`. -/
def IsEF1 [DecidableEq γ] [Preorder R] (val : ι → Finset γ → R) (A : PartialAlloc ι γ) : Prop :=
  ∀ i j, (A.bundle j).Nonempty → ∃ g ∈ A.bundle j, val i (A.bundle j \ {g}) ≤ val i (A.bundle i)

/-- Strong envy-freeness up to any `k` goods (`EFkX0`): removing any `k`-element subset of
`A.bundle j` eliminates any envy `i` has toward `j`. -/
def IsEFkX0 [DecidableEq γ] [Preorder R]
    (val : ι → Finset γ → R) (k : ℕ) (A : PartialAlloc ι γ) : Prop :=
  ∀ i j, ∀ S ⊆ A.bundle j, S.card = k → val i (A.bundle j \ S) ≤ val i (A.bundle i)

/-- Standard (positive-marginal-value) envy-freeness up to any `k` goods (`EFkX`). -/
def IsEFkX [DecidableEq γ] [Preorder R]
    (val : ι → Finset γ → R) (k : ℕ) (A : PartialAlloc ι γ) : Prop :=
  ∀ i j, ∀ S ⊆ A.bundle j, S.card = k →
    (∀ g ∈ S, val i (A.bundle j \ {g}) < val i (A.bundle j)) →
    val i (A.bundle j \ S) ≤ val i (A.bundle i)

/-- Strong envy-freeness up to any two goods (`EF2X0`). -/
abbrev IsEF2X0 [DecidableEq γ] [Preorder R]
    (val : ι → Finset γ → R) (A : PartialAlloc ι γ) : Prop :=
  IsEFkX0 val 2 A

/-- Standard envy-freeness up to any two goods (`EF2X`). -/
abbrev IsEF2X [DecidableEq γ] [Preorder R]
    (val : ι → Finset γ → R) (A : PartialAlloc ι γ) : Prop :=
  IsEFkX val 2 A

/-- `B` Pareto-dominates `A`: every agent weakly prefers `B`, and at least one strictly prefers `B`. -/
def ParetoDominates [Preorder R] (val : ι → Finset γ → R) (A B : PartialAlloc ι γ) : Prop :=
  (∀ i, val i (A.bundle i) ≤ val i (B.bundle i)) ∧ ∃ i, val i (A.bundle i) < val i (B.bundle i)

/-- Pareto optimality (`PO`) over complete allocations. -/
def IsPO [Fintype ι] [Fintype γ] [DecidableEq γ] [Preorder R]
    (val : ι → Finset γ → R) (A : PartialAlloc ι γ) : Prop :=
  A.IsComplete ∧ ∀ B : PartialAlloc ι γ, B.IsComplete → ¬ ParetoDominates val A B

/-- Alias matching standard fair-division naming. -/
abbrev IsParetoOptimal [Fintype ι] [Fintype γ] [DecidableEq γ] [Preorder R]
    (val : ι → Finset γ → R) (A : PartialAlloc ι γ) : Prop :=
  IsPO val A

/-- Multiplicative `α`-maximin share fairness (`α-MMS`). -/
def IsAlphaMMS [Fintype ι] [Fintype γ] [DecidableEq γ] [Mul R] [Preorder R]
    (val : ι → Finset γ → R) (α : R) (A : PartialAlloc ι γ) : Prop :=
  ∀ i, ∀ P : PartialAlloc ι γ, P.IsComplete → ∃ j, α * val i (P.bundle j) ≤ val i (A.bundle i)

/-- Exact maximin share fairness (`MMS`). -/
def IsMMS [Fintype ι] [Fintype γ] [DecidableEq γ] [Preorder R]
    (val : ι → Finset γ → R) (A : PartialAlloc ι γ) : Prop :=
  ∀ i, ∀ P : PartialAlloc ι γ, P.IsComplete → ∃ j, val i (P.bundle j) ≤ val i (A.bundle i)

/-- Minimum bundle value of a partition `P` according to agent `i`. -/
def minBundleVal [Fintype ι] [Nonempty ι] [LinearOrder R]
    (val : ι → Finset γ → R) (i : ι) (P : PartialAlloc ι γ) : R :=
  Finset.univ.inf' Finset.univ_nonempty (fun j => val i (P.bundle j))

/-- The exact maximin share value `MMS_i` of agent `i` across all complete allocations. -/
def mms [Fintype ι] [Nonempty ι] [Fintype γ] [DecidableEq ι] [DecidableEq γ] [LinearOrder R]
    (val : ι → Finset γ → R) (i : ι) : R :=
  (Finset.univ.filter PartialAlloc.IsComplete).sup'
    (by
      obtain ⟨P, hP⟩ := PartialAlloc.exists_complete (ι := ι) (γ := γ)
      exact ⟨P, Finset.mem_filter.mpr ⟨Finset.mem_univ P, hP⟩⟩)
    (fun P => minBundleVal val i P)

/-- No agent envies the unallocated charity pool. -/
def NoPoolEnvy [Fintype ι] [Fintype γ] [DecidableEq γ] [Preorder R]
    (val : ι → Finset γ → R) (A : PartialAlloc ι γ) : Prop :=
  ∀ i, val i A.pool ≤ val i (A.bundle i)

/-- The directed envy graph: `Envies val A i j` iff agent `i` strictly prefers `A.bundle j`
to `A.bundle i`. -/
def Envies [LT R] (val : ι → Finset γ → R) (A : PartialAlloc ι γ) (i j : ι) : Prop :=
  val i (A.bundle i) < val i (A.bundle j)

/-- Alias for the envy graph relation. -/
abbrev EnvyGraph [LT R] (val : ι → Finset γ → R) (A : PartialAlloc ι γ) : ι → ι → Prop :=
  Envies val A

/-- The envy graph of `A` is acyclic (contains no directed cycle). -/
def EnvyAcyclic [LT R] (val : ι → Finset γ → R) (A : PartialAlloc ι γ) : Prop :=
  ∀ i, ¬ Relation.TransGen (Envies val A) i i

/-- Agent `s` is a source in the envy graph (no agent envies `s`). -/
def IsUnenvied [LT R] (val : ι → Finset γ → R) (A : PartialAlloc ι γ) (s : ι) : Prop :=
  ∀ i, ¬ Envies val A i s

/-- Social welfare (sum of agents' utilities) of an allocation `A`. -/
def socialWelfare [Fintype ι] [AddCommMonoid R]
    (val : ι → Finset γ → R) (A : PartialAlloc ι γ) : R :=
  ∑ i, val i (A.bundle i)

end FairnessDefinitions

section FairnessLemmas

variable {ι γ R : Type*}

lemma isEFX0_iff_erase [DecidableEq γ] [Preorder R]
    (val : ι → Finset γ → R) (A : PartialAlloc ι γ) :
    IsEFX0 val A ↔ ∀ i j, ∀ g ∈ A.bundle j, val i ((A.bundle j).erase g) ≤ val i (A.bundle i) := by
  simp only [IsEFX0, Finset.sdiff_singleton_eq_erase]

lemma isEFX_iff_erase [DecidableEq γ] [Preorder R]
    (val : ι → Finset γ → R) (A : PartialAlloc ι γ) :
    IsEFX val A ↔
      ∀ i j, ∀ g ∈ A.bundle j,
        val i ((A.bundle j).erase g) < val i (A.bundle j) →
        val i ((A.bundle j).erase g) ≤ val i (A.bundle i) := by
  simp only [IsEFX, Finset.sdiff_singleton_eq_erase]

lemma isEFX_bundleVal_iff [DecidableEq γ] [AddCommMonoid R] [PartialOrder R]
    [IsOrderedCancelAddMonoid R] (v : ι → γ → R) (A : PartialAlloc ι γ) :
    IsEFX (bundleVal v) A ↔
      ∀ i j, ∀ g ∈ A.bundle j, 0 < v i g →
        bundleVal v i (A.bundle j \ {g}) ≤ bundleVal v i (A.bundle i) := by
  constructor
  · intro h i j g hg hpos
    exact h i j g hg ((bundleVal_sdiff_singleton_lt_iff v i hg).mpr hpos)
  · intro h i j g hg hlt
    exact h i j g hg ((bundleVal_sdiff_singleton_lt_iff v i hg).mp hlt)

lemma isAlphaEFX_bundleVal_iff [DecidableEq γ] [CommSemiring R] [PartialOrder R]
    [IsOrderedCancelAddMonoid R] (v : ι → γ → R) (α : R) (A : PartialAlloc ι γ) :
    IsAlphaEFX (bundleVal v) α A ↔
      ∀ i j, ∀ g ∈ A.bundle j, 0 < v i g →
        α * bundleVal v i (A.bundle j \ {g}) ≤ bundleVal v i (A.bundle i) := by
  constructor
  · intro h i j g hg hpos
    exact h i j g hg ((bundleVal_sdiff_singleton_lt_iff v i hg).mpr hpos)
  · intro h i j g hg hlt
    exact h i j g hg ((bundleVal_sdiff_singleton_lt_iff v i hg).mp hlt)

lemma isEFkX_bundleVal_iff [DecidableEq γ] [AddCommMonoid R] [PartialOrder R]
    [IsOrderedCancelAddMonoid R] (v : ι → γ → R) (k : ℕ) (A : PartialAlloc ι γ) :
    IsEFkX (bundleVal v) k A ↔
      ∀ i j, ∀ S ⊆ A.bundle j, S.card = k → (∀ g ∈ S, 0 < v i g) →
        bundleVal v i (A.bundle j \ S) ≤ bundleVal v i (A.bundle i) := by
  constructor
  · intro h i j S hS hcard hpos
    exact h i j S hS hcard (fun g hg =>
      (bundleVal_sdiff_singleton_lt_iff v i (hS hg)).mpr (hpos g hg))
  · intro h i j S hS hcard hlt
    exact h i j S hS hcard (fun g hg =>
      (bundleVal_sdiff_singleton_lt_iff v i (hS hg)).mp (hlt g hg))

lemma IsEFX0.toIsEFX [DecidableEq γ] [Preorder R] {val : ι → Finset γ → R} {A : PartialAlloc ι γ}
    (h : IsEFX0 val A) : IsEFX val A :=
  fun i j g hg _ => h i j g hg

lemma isEFX0_iff_isEFX_of_pos [DecidableEq γ] [AddCommMonoid R] [PartialOrder R]
    [IsOrderedCancelAddMonoid R] {v : ι → γ → R} (hv : PosVal v) (A : PartialAlloc ι γ) :
    IsEFX0 (bundleVal v) A ↔ IsEFX (bundleVal v) A := by
  rw [isEFX_bundleVal_iff]
  exact ⟨fun h i j g hg _ => h i j g hg, fun h i j g hg => h i j g hg (hv i g)⟩

lemma IsAlphaEFX0.toIsAlphaEFX [DecidableEq γ] [Mul R] [Preorder R]
    {val : ι → Finset γ → R} {α : R} {A : PartialAlloc ι γ}
    (h : IsAlphaEFX0 val α A) : IsAlphaEFX val α A :=
  fun i j g hg _ => h i j g hg

@[simp]
lemma isAlphaEFX0_one_iff [DecidableEq γ] [Monoid R] [Preorder R]
    (val : ι → Finset γ → R) (A : PartialAlloc ι γ) :
    IsAlphaEFX0 val 1 A ↔ IsEFX0 val A := by
  simp [IsAlphaEFX0, IsEFX0]

@[simp]
lemma isAlphaEFX_one_iff [DecidableEq γ] [Monoid R] [Preorder R]
    (val : ι → Finset γ → R) (A : PartialAlloc ι γ) :
    IsAlphaEFX val 1 A ↔ IsEFX val A := by
  simp [IsAlphaEFX, IsEFX]

lemma IsAlphaEFX0.mono_alpha [DecidableEq γ] [Semiring R] [PartialOrder R] [IsOrderedRing R]
    {val : ι → Finset γ → R} {α β : R} {A : PartialAlloc ι γ}
    (hnonneg : ∀ i S, 0 ≤ val i S) (hαβ : α ≤ β) (h : IsAlphaEFX0 val β A) :
    IsAlphaEFX0 val α A :=
  fun i j g hg =>
    le_trans (mul_le_mul_of_nonneg_right hαβ (hnonneg i _)) (h i j g hg)

lemma IsAlphaEFX.mono_alpha [DecidableEq γ] [Semiring R] [PartialOrder R] [IsOrderedRing R]
    {val : ι → Finset γ → R} {α β : R} {A : PartialAlloc ι γ}
    (hnonneg : ∀ i S, 0 ≤ val i S) (hαβ : α ≤ β) (h : IsAlphaEFX val β A) :
    IsAlphaEFX val α A :=
  fun i j g hg hpos =>
    le_trans (mul_le_mul_of_nonneg_right hαβ (hnonneg i _)) (h i j g hg hpos)

lemma IsEF.toIsEFX0 [DecidableEq γ] [Preorder R] {val : ι → Finset γ → R} {A : PartialAlloc ι γ}
    (hmono : MonotoneVal val) (h : IsEF val A) : IsEFX0 val A :=
  fun i j _ _ => le_trans (hmono i Finset.sdiff_subset) (h i j)

lemma IsEFX0.toIsEF1 [DecidableEq γ] [Preorder R] {val : ι → Finset γ → R} {A : PartialAlloc ι γ}
    (h : IsEFX0 val A) : IsEF1 val A :=
  fun i j ⟨g, hg⟩ => ⟨g, hg, h i j g hg⟩

lemma IsEFX.toIsEF1_additive [DecidableEq γ] [AddCommMonoid R] [LinearOrder R]
    [IsOrderedCancelAddMonoid R] {v : ι → γ → R} (hv : NonnegVal v) {A : PartialAlloc ι γ}
    (h : IsEFX (bundleVal v) A) : IsEF1 (bundleVal v) A := by
  rw [isEFX_bundleVal_iff] at h
  intro i j ⟨g, hg⟩
  by_cases hpos : ∃ g' ∈ A.bundle j, 0 < v i g'
  · obtain ⟨g', hg', hvg'⟩ := hpos
    exact ⟨g', hg', h i j g' hg' hvg'⟩
  · push Not at hpos
    refine ⟨g, hg, ?_⟩
    have hzero : bundleVal v i (A.bundle j \ {g}) = 0 := by
      unfold bundleVal
      apply Finset.sum_eq_zero
      intro x hx
      have hx' : x ∈ A.bundle j := Finset.sdiff_subset hx
      exact le_antisymm (hpos x hx') (hv i x)
    rw [hzero]
    exact bundleVal_nonneg hv i (A.bundle i)

lemma isEF1_iff_not_envies_or_exists [DecidableEq γ] [LinearOrder R] {val : ι → Finset γ → R}
    (hmono : MonotoneVal val) (A : PartialAlloc ι γ) :
    IsEF1 val A ↔
      ∀ i j, val i (A.bundle j) ≤ val i (A.bundle i) ∨
        ∃ g ∈ A.bundle j, val i (A.bundle j \ {g}) ≤ val i (A.bundle i) := by
  constructor
  · intro h i j
    rcases (A.bundle j).eq_empty_or_nonempty with hemp | hne
    · left
      rw [hemp]
      exact hmono i (Finset.empty_subset _)
    · exact Or.inr (h i j hne)
  · intro h i j ⟨g, hg⟩
    rcases h i j with hle | hex
    · exact ⟨g, hg, le_trans (hmono i Finset.sdiff_subset) hle⟩
    · exact hex

lemma isEFkX0_zero_iff_isEF [DecidableEq γ] [Preorder R]
    (val : ι → Finset γ → R) (A : PartialAlloc ι γ) :
    IsEFkX0 val 0 A ↔ IsEF val A := by
  constructor
  · intro h i j
    simpa using h i j ∅ (Finset.empty_subset _) rfl
  · intro h i j S _ hcard
    rw [Finset.card_eq_zero.mp hcard, Finset.sdiff_empty]
    exact h i j

lemma isEFkX0_one_iff_isEFX0 [DecidableEq γ] [Preorder R]
    (val : ι → Finset γ → R) (A : PartialAlloc ι γ) :
    IsEFkX0 val 1 A ↔ IsEFX0 val A := by
  constructor
  · intro h i j g hg
    exact h i j {g} (Finset.singleton_subset_iff.mpr hg) (Finset.card_singleton g)
  · intro h i j S hS hcard
    obtain ⟨g, rfl⟩ := Finset.card_eq_one.mp hcard
    exact h i j g (Finset.singleton_subset_iff.mp hS)

lemma isEFkX_one_iff_isEFX [DecidableEq γ] [Preorder R]
    (val : ι → Finset γ → R) (A : PartialAlloc ι γ) :
    IsEFkX val 1 A ↔ IsEFX val A := by
  constructor
  · intro h i j g hg hlt
    refine h i j {g} (Finset.singleton_subset_iff.mpr hg) (Finset.card_singleton g) ?_
    intro x hx
    rw [Finset.mem_singleton.mp hx]
    exact hlt
  · intro h i j S hS hcard hpos
    obtain ⟨g, rfl⟩ := Finset.card_eq_one.mp hcard
    exact h i j g (Finset.singleton_subset_iff.mp hS) (hpos g (Finset.mem_singleton_self g))

lemma IsEFkX0.toIsEFkX [DecidableEq γ] [Preorder R]
    {val : ι → Finset γ → R} {k : ℕ} {A : PartialAlloc ι γ}
    (h : IsEFkX0 val k A) : IsEFkX val k A :=
  fun i j S hS hcard _ => h i j S hS hcard

lemma IsEFkX0.mono_k [DecidableEq γ] [Preorder R]
    {val : ι → Finset γ → R} {k : ℕ} {A : PartialAlloc ι γ}
    (hmono : MonotoneVal val) (h : IsEFkX0 val k A) :
    IsEFkX0 val (k + 1) A := by
  intro i j S hS hcard
  have hne : S.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨g, hg⟩ := hne
  have hS' : S.erase g ⊆ A.bundle j := (Finset.erase_subset g S).trans hS
  have hcard' : (S.erase g).card = k := by
    have := Finset.card_erase_add_one hg
    omega
  have hsub : A.bundle j \ S ⊆ A.bundle j \ S.erase g :=
    Finset.sdiff_subset_sdiff Finset.Subset.rfl (Finset.erase_subset g S)
  exact le_trans (hmono i hsub) (h i j (S.erase g) hS' hcard')

lemma isEFX0_iff_ne [DecidableEq γ] [Preorder R] {val : ι → Finset γ → R}
    (hmono : MonotoneVal val) (A : PartialAlloc ι γ) :
    IsEFX0 val A ↔
      ∀ i j, i ≠ j → ∀ g ∈ A.bundle j, val i (A.bundle j \ {g}) ≤ val i (A.bundle i) := by
  constructor
  · intro h i j _ g hg
    exact h i j g hg
  · intro h i j g hg
    by_cases hij : i = j
    · subst hij
      exact hmono i Finset.sdiff_subset
    · exact h i j hij g hg

lemma isEFX_iff_ne [DecidableEq γ] [Preorder R] {val : ι → Finset γ → R}
    (hmono : MonotoneVal val) (A : PartialAlloc ι γ) :
    IsEFX val A ↔
      ∀ i j, i ≠ j → ∀ g ∈ A.bundle j,
        val i (A.bundle j \ {g}) < val i (A.bundle j) →
        val i (A.bundle j \ {g}) ≤ val i (A.bundle i) := by
  constructor
  · intro h i j _ g hg hlt
    exact h i j g hg hlt
  · intro h i j g hg hlt
    by_cases hij : i = j
    · subst hij
      exact hmono i Finset.sdiff_subset
    · exact h i j hij g hg hlt

lemma isEFX0_empty [DecidableEq γ] [Preorder R] (val : ι → Finset γ → R) :
    IsEFX0 val (PartialAlloc.empty : PartialAlloc ι γ) := by
  intro i j g hg
  simp at hg

lemma isEFX_empty [DecidableEq γ] [Preorder R] (val : ι → Finset γ → R) :
    IsEFX val (PartialAlloc.empty : PartialAlloc ι γ) :=
  (isEFX0_empty val).toIsEFX

lemma isEF1_empty [DecidableEq γ] [Preorder R] (val : ι → Finset γ → R) :
    IsEF1 val (PartialAlloc.empty : PartialAlloc ι γ) :=
  (isEFX0_empty val).toIsEF1

lemma isAlphaEFX0_empty [DecidableEq γ] [Mul R] [Preorder R] (val : ι → Finset γ → R) (α : R) :
    IsAlphaEFX0 val α (PartialAlloc.empty : PartialAlloc ι γ) := by
  intro i j g hg
  simp at hg

lemma isAlphaEFX_empty [DecidableEq γ] [Mul R] [Preorder R] (val : ι → Finset γ → R) (α : R) :
    IsAlphaEFX val α (PartialAlloc.empty : PartialAlloc ι γ) :=
  (isAlphaEFX0_empty val α).toIsAlphaEFX

lemma minBundleVal_le [Fintype ι] [Nonempty ι] [LinearOrder R]
    (val : ι → Finset γ → R) (i : ι) (P : PartialAlloc ι γ) (j : ι) :
    minBundleVal val i P ≤ val i (P.bundle j) :=
  Finset.inf'_le (f := fun j => val i (P.bundle j)) (Finset.mem_univ j)

lemma exists_eq_minBundleVal [Fintype ι] [Nonempty ι] [LinearOrder R]
    (val : ι → Finset γ → R) (i : ι) (P : PartialAlloc ι γ) :
    ∃ j : ι, val i (P.bundle j) = minBundleVal val i P := by
  obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun j => val i (P.bundle j))
  exact ⟨j, hj.symm⟩

lemma isMMS_iff_mms_le [Fintype ι] [Nonempty ι] [Fintype γ] [DecidableEq ι] [DecidableEq γ]
    [LinearOrder R] (val : ι → Finset γ → R) (A : PartialAlloc ι γ) :
    IsMMS val A ↔ ∀ i, mms val i ≤ val i (A.bundle i) := by
  constructor
  · intro h i
    unfold mms
    rw [Finset.sup'_le_iff]
    intro P hP
    obtain ⟨j, hj⟩ := h i P (Finset.mem_filter.mp hP).2
    exact le_trans (minBundleVal_le val i P j) hj
  · intro h i P hP
    obtain ⟨j, hj⟩ := exists_eq_minBundleVal val i P
    refine ⟨j, ?_⟩
    rw [hj]
    have hle : minBundleVal val i P ≤ mms val i :=
      Finset.le_sup' (f := fun Q => minBundleVal val i Q)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ P, hP⟩)
    exact le_trans hle (h i)

lemma isAlphaMMS_iff_mul_mms_le [Fintype ι] [Nonempty ι] [Fintype γ] [DecidableEq ι]
    [DecidableEq γ] [Semiring R] [LinearOrder R] [IsOrderedRing R]
    (val : ι → Finset γ → R) {α : R} (hα : 0 ≤ α) (A : PartialAlloc ι γ) :
    IsAlphaMMS val α A ↔ ∀ i, α * mms val i ≤ val i (A.bundle i) := by
  constructor
  · intro h i
    have hex : ∃ P ∈ Finset.univ.filter PartialAlloc.IsComplete,
        mms val i = minBundleVal val i P := by
      unfold mms
      obtain ⟨P, hP, hEq⟩ := Finset.exists_mem_eq_sup'
        (by
          obtain ⟨Q, hQ⟩ := PartialAlloc.exists_complete (ι := ι) (γ := γ)
          exact ⟨Q, Finset.mem_filter.mpr ⟨Finset.mem_univ Q, hQ⟩⟩)
        (fun Q => minBundleVal val i Q)
      exact ⟨P, hP, hEq⟩
    obtain ⟨P, hP, hEq⟩ := hex
    obtain ⟨j, hj⟩ := h i P (Finset.mem_filter.mp hP).2
    rw [hEq]
    exact le_trans (mul_le_mul_of_nonneg_left (minBundleVal_le val i P j) hα) hj
  · intro h i P hP
    obtain ⟨j, hj⟩ := exists_eq_minBundleVal val i P
    refine ⟨j, ?_⟩
    rw [hj]
    have hle : minBundleVal val i P ≤ mms val i :=
      Finset.le_sup' (f := fun Q => minBundleVal val i Q)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ P, hP⟩)
    exact le_trans (mul_le_mul_of_nonneg_left hle hα) (h i)

lemma isUnenvied_iff [LinearOrder R] (val : ι → Finset γ → R) (A : PartialAlloc ι γ) (s : ι) :
    IsUnenvied val A s ↔ ∀ i, val i (A.bundle s) ≤ val i (A.bundle i) := by
  simp [IsUnenvied, Envies]

lemma envies_irrefl [Preorder R] (val : ι → Finset γ → R) (A : PartialAlloc ι γ) :
    ∀ i, ¬ Envies val A i i :=
  fun _ h => lt_irrefl _ h

lemma isPO_iff_eq [Fintype ι] [Fintype γ] [DecidableEq γ] [PartialOrder R]
    (val : ι → Finset γ → R) (A : PartialAlloc ι γ) :
    IsPO val A ↔
      A.IsComplete ∧ ∀ B : PartialAlloc ι γ, B.IsComplete →
        (∀ i, val i (A.bundle i) ≤ val i (B.bundle i)) →
        ∀ i, val i (B.bundle i) = val i (A.bundle i) := by
  constructor
  · rintro ⟨hcomp, hpo⟩
    refine ⟨hcomp, fun B hB hle i => ?_⟩
    by_contra hne
    have hlt : val i (A.bundle i) < val i (B.bundle i) := lt_of_le_of_ne (hle i) (Ne.symm hne)
    exact hpo B hB ⟨hle, i, hlt⟩
  · rintro ⟨hcomp, heq⟩
    refine ⟨hcomp, fun B hB ⟨hle, i, hlt⟩ => ?_⟩
    exact ne_of_gt hlt (heq B hB hle i)

end FairnessLemmas

section ValuationTransfer

variable {ι γ R S : Type*}

/-- Lifting a fairness property along a strictly monotone map `f : R → S` (e.g. `ℚ → ℝ`). -/
lemma isEFX0_comp_strictMono [DecidableEq γ] [LinearOrder R] [Preorder S]
    {val : ι → Finset γ → R} {f : R → S} (hf : StrictMono f) {A : PartialAlloc ι γ} :
    IsEFX0 (fun i T => f (val i T)) A ↔ IsEFX0 val A := by
  simp only [IsEFX0, hf.le_iff_le]

lemma isEFX_comp_strictMono [DecidableEq γ] [LinearOrder R] [Preorder S]
    {val : ι → Finset γ → R} {f : R → S} (hf : StrictMono f) {A : PartialAlloc ι γ} :
    IsEFX (fun i T => f (val i T)) A ↔ IsEFX val A := by
  simp only [IsEFX, hf.lt_iff_lt, hf.le_iff_le]

lemma isEF1_comp_strictMono [DecidableEq γ] [LinearOrder R] [Preorder S]
    {val : ι → Finset γ → R} {f : R → S} (hf : StrictMono f) {A : PartialAlloc ι γ} :
    IsEF1 (fun i T => f (val i T)) A ↔ IsEF1 val A := by
  simp only [IsEF1, hf.le_iff_le]

lemma isEFkX0_comp_strictMono [DecidableEq γ] [LinearOrder R] [Preorder S]
    {val : ι → Finset γ → R} {f : R → S} (hf : StrictMono f) {k : ℕ} {A : PartialAlloc ι γ} :
    IsEFkX0 (fun i T => f (val i T)) k A ↔ IsEFkX0 val k A := by
  simp only [IsEFkX0, hf.le_iff_le]

lemma isEFkX_comp_strictMono [DecidableEq γ] [LinearOrder R] [Preorder S]
    {val : ι → Finset γ → R} {f : R → S} (hf : StrictMono f) {k : ℕ} {A : PartialAlloc ι γ} :
    IsEFkX (fun i T => f (val i T)) k A ↔ IsEFkX val k A := by
  simp only [IsEFkX, hf.lt_iff_lt, hf.le_iff_le]

lemma isPO_comp_strictMono [Fintype ι] [Fintype γ] [DecidableEq γ] [LinearOrder R] [Preorder S]
    {val : ι → Finset γ → R} {f : R → S} (hf : StrictMono f) {A : PartialAlloc ι γ} :
    IsPO (fun i T => f (val i T)) A ↔ IsPO val A := by
  simp only [IsPO, ParetoDominates, hf.le_iff_le, hf.lt_iff_lt]

lemma bundleVal_map [AddCommMonoid R] [AddCommMonoid S]
    (f : R →+ S) (v : ι → γ → R) (i : ι) (T : Finset γ) :
    bundleVal (fun j g => f (v j g)) i T = f (bundleVal v i T) := by
  simp [bundleVal, map_sum]

end ValuationTransfer

section PermutationPreservation

variable {ι γ R : Type*}

/-! ### Preservation of Fairness Properties Under Weakly-Improving Bundle Permutations -/

lemma IsEF.permute [Preorder R] {val : ι → Finset γ → R} {A : PartialAlloc ι γ}
    {σ : Equiv.Perm ι} (h : IsEF val A)
    (himp : ∀ i, val i (A.bundle i) ≤ val i ((A.permute σ).bundle i)) :
    IsEF val (A.permute σ) :=
  fun i j => le_trans (h i (σ j)) (himp i)

lemma IsEFX0.permute [DecidableEq γ] [Preorder R] {val : ι → Finset γ → R} {A : PartialAlloc ι γ}
    {σ : Equiv.Perm ι} (h : IsEFX0 val A)
    (himp : ∀ i, val i (A.bundle i) ≤ val i ((A.permute σ).bundle i)) :
    IsEFX0 val (A.permute σ) :=
  fun i j g hg => le_trans (h i (σ j) g hg) (himp i)

lemma IsEFX.permute [DecidableEq γ] [Preorder R] {val : ι → Finset γ → R} {A : PartialAlloc ι γ}
    {σ : Equiv.Perm ι} (h : IsEFX val A)
    (himp : ∀ i, val i (A.bundle i) ≤ val i ((A.permute σ).bundle i)) :
    IsEFX val (A.permute σ) :=
  fun i j g hg hlt => le_trans (h i (σ j) g hg hlt) (himp i)

lemma IsAlphaEFX0.permute [DecidableEq γ] [Mul R] [Preorder R]
    {val : ι → Finset γ → R} {α : R} {A : PartialAlloc ι γ}
    {σ : Equiv.Perm ι} (h : IsAlphaEFX0 val α A)
    (himp : ∀ i, val i (A.bundle i) ≤ val i ((A.permute σ).bundle i)) :
    IsAlphaEFX0 val α (A.permute σ) :=
  fun i j g hg => le_trans (h i (σ j) g hg) (himp i)

lemma IsAlphaEFX.permute [DecidableEq γ] [Mul R] [Preorder R]
    {val : ι → Finset γ → R} {α : R} {A : PartialAlloc ι γ}
    {σ : Equiv.Perm ι} (h : IsAlphaEFX val α A)
    (himp : ∀ i, val i (A.bundle i) ≤ val i ((A.permute σ).bundle i)) :
    IsAlphaEFX val α (A.permute σ) :=
  fun i j g hg hlt => le_trans (h i (σ j) g hg hlt) (himp i)

lemma IsEF1.permute [DecidableEq γ] [Preorder R] {val : ι → Finset γ → R} {A : PartialAlloc ι γ}
    {σ : Equiv.Perm ι} (h : IsEF1 val A)
    (himp : ∀ i, val i (A.bundle i) ≤ val i ((A.permute σ).bundle i)) :
    IsEF1 val (A.permute σ) := by
  intro i j hne
  obtain ⟨g, hg, hle⟩ := h i (σ j) hne
  exact ⟨g, hg, le_trans hle (himp i)⟩

lemma IsEFkX0.permute [DecidableEq γ] [Preorder R]
    {val : ι → Finset γ → R} {k : ℕ} {A : PartialAlloc ι γ}
    {σ : Equiv.Perm ι} (h : IsEFkX0 val k A)
    (himp : ∀ i, val i (A.bundle i) ≤ val i ((A.permute σ).bundle i)) :
    IsEFkX0 val k (A.permute σ) :=
  fun i j S hS hcard => le_trans (h i (σ j) S hS hcard) (himp i)

lemma IsEFkX.permute [DecidableEq γ] [Preorder R]
    {val : ι → Finset γ → R} {k : ℕ} {A : PartialAlloc ι γ}
    {σ : Equiv.Perm ι} (h : IsEFkX val k A)
    (himp : ∀ i, val i (A.bundle i) ≤ val i ((A.permute σ).bundle i)) :
    IsEFkX val k (A.permute σ) :=
  fun i j S hS hcard hpos => le_trans (h i (σ j) S hS hcard hpos) (himp i)

lemma IsMMS.permute [Fintype ι] [Fintype γ] [DecidableEq γ] [Preorder R]
    {val : ι → Finset γ → R} {A : PartialAlloc ι γ}
    {σ : Equiv.Perm ι} (h : IsMMS val A)
    (himp : ∀ i, val i (A.bundle i) ≤ val i ((A.permute σ).bundle i)) :
    IsMMS val (A.permute σ) := by
  intro i P hP
  obtain ⟨j, hj⟩ := h i P hP
  exact ⟨j, le_trans hj (himp i)⟩

lemma IsAlphaMMS.permute [Fintype ι] [Fintype γ] [DecidableEq γ] [Mul R] [Preorder R]
    {val : ι → Finset γ → R} {α : R} {A : PartialAlloc ι γ}
    {σ : Equiv.Perm ι} (h : IsAlphaMMS val α A)
    (himp : ∀ i, val i (A.bundle i) ≤ val i ((A.permute σ).bundle i)) :
    IsAlphaMMS val α (A.permute σ) := by
  intro i P hP
  obtain ⟨j, hj⟩ := h i P hP
  exact ⟨j, le_trans hj (himp i)⟩

lemma NoPoolEnvy.permute [Fintype ι] [Fintype γ] [DecidableEq γ] [Preorder R]
    {val : ι → Finset γ → R} {A : PartialAlloc ι γ}
    {σ : Equiv.Perm ι} (h : NoPoolEnvy val A)
    (himp : ∀ i, val i (A.bundle i) ≤ val i ((A.permute σ).bundle i)) :
    NoPoolEnvy val (A.permute σ) := by
  intro i
  rw [PartialAlloc.pool_permute]
  exact le_trans (h i) (himp i)

end PermutationPreservation

section DirectedGraphHelpers

variable {ι : Type*}

/-- A closed directed walk in relation `r`: nonempty list `l` with `r l[k] l[(k + 1) % l.length]`
for all `k < l.length`. -/
def IsDirectedCycle (r : ι → ι → Prop) (l : List ι) : Prop :=
  0 < l.length ∧
    ∀ k (hk : k < l.length),
      r l[k] (l[(k + 1) % l.length]'(Nat.mod_lt _ (Nat.zero_le k |>.trans_lt hk)))

/-- Extract a closed directed walk from `Relation.TransGen r x x`. -/
private lemma exists_directedCycle_of_transGen {r : ι → ι → Prop} {x : ι}
    (h : Relation.TransGen r x x) :
    ∃ l : List ι, IsDirectedCycle r l := by
  have hpath : ∀ a b, Relation.TransGen r a b →
      ∃ l : List ι, ∃ hlen : 0 < l.length,
        l[0]'hlen = a ∧
        (∀ k (hk : k + 1 < l.length), r l[k] l[k + 1]) ∧
        r (l[l.length - 1]'(Nat.sub_lt hlen Nat.zero_lt_one)) b := by
    intro a b hab
    induction hab with
    | single hstep =>
      exact ⟨[a], by simp, rfl, fun k hk => by simp at hk, by simpa using hstep⟩
    | @tail b c _ hbc ih =>
      obtain ⟨l, hlen, h0, hsteps, hlast⟩ := ih
      refine ⟨l ++ [b], by simp, ?_, ?_, ?_⟩
      · rw [List.getElem_append_left hlen]
        exact h0
      · intro k hk
        simp only [List.length_append, List.length_singleton] at hk
        by_cases hk' : k + 1 < l.length
        · rw [List.getElem_append_left (by omega), List.getElem_append_left hk']
          exact hsteps k hk'
        · have hkeq : k = l.length - 1 := by omega
          subst hkeq
          rw [List.getElem_append_left (by omega)]
          have hidx : l.length - 1 + 1 = l.length := by omega
          simp only [hidx, List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_singleton]
          exact hlast
      · simp only [List.length_append, List.length_singleton, Nat.add_sub_cancel]
        rw [List.getElem_append_right le_rfl]
        simpa using hbc
  obtain ⟨l, hlen, h0, hsteps, hlast⟩ := hpath x x h
  refine ⟨l, hlen, ?_⟩
  intro k hk
  by_cases hk' : k + 1 < l.length
  · have hmod : (k + 1) % l.length = k + 1 := Nat.mod_eq_of_lt hk'
    simp only [hmod]
    exact hsteps k hk'
  · have hkeq : k = l.length - 1 := by omega
    have hmod : (k + 1) % l.length = 0 := by
      have : k + 1 = l.length := by omega
      rw [this, Nat.mod_self]
    simp only [hmod, h0]
    simpa [hkeq] using hlast

/-- Any directed cycle in an irreflexive relation contains a simple (`Nodup`) directed cycle
of length at least `2`. -/
lemma exists_simple_cycle_of_transGen {r : ι → ι → Prop} (hirr : ∀ i, ¬ r i i) {x : ι}
    (h : Relation.TransGen r x x) :
    ∃ l : List ι, l.Nodup ∧ 2 ≤ l.length ∧ IsDirectedCycle r l := by
  classical
  have hex : ∃ n : ℕ, ∃ l : List ι, l.length = n ∧ IsDirectedCycle r l := by
    obtain ⟨l, hl⟩ := exists_directedCycle_of_transGen h
    exact ⟨l.length, l, rfl, hl⟩
  let n := Nat.find hex
  obtain ⟨l, hlen, hpos, hcyc⟩ := Nat.find_spec hex
  have hmin : ∀ l' : List ι, IsDirectedCycle r l' → l.length ≤ l'.length := by
    intro l' hl'
    rw [hlen]
    exact Nat.find_min' hex ⟨l', rfl, hl'⟩
  have hnodup : l.Nodup := by
    rw [List.nodup_iff_injective_getElem]
    intro ⟨a, ha⟩ ⟨b, hb⟩ hab
    dsimp only at hab
    by_contra hne
    have hab_ne : a ≠ b := fun h => hne (Fin.ext h)
    wlog hlt : a < b generalizing a b
    · exact this b hb a ha hab.symm (fun h => hne h.symm) (Ne.symm hab_ne) (by omega)
    let sub : List ι := (l.drop a).take (b - a)
    have hsub_len : sub.length = b - a := by
      simp only [sub, List.length_take, List.length_drop]
      omega
    have hsub_get : ∀ k (hk : k < sub.length), sub[k] = l[a + k]'(by omega) := by
      intro k hk
      simp [sub]
    have hsub_cyc : IsDirectedCycle r sub := by
      refine ⟨by omega, ?_⟩
      intro k hk
      rw [hsub_get k hk]
      by_cases hk1 : k + 1 < sub.length
      · have hmod : (k + 1) % sub.length = k + 1 := Nat.mod_eq_of_lt hk1
        simp only [hmod]
        rw [hsub_get (k + 1) hk1]
        have hstep := hcyc (a + k) (by omega)
        have heq_el :
            l[(a + k + 1) % l.length]'(Nat.mod_lt _ (by omega)) = l[a + (k + 1)]'(by omega) := by
          congr 1
          rw [Nat.mod_eq_of_lt (by omega)]
          omega
        rwa [heq_el] at hstep
      · have hkeq : k + 1 = sub.length := by omega
        have hmod : (k + 1) % sub.length = 0 := by rw [hkeq, Nat.mod_self]
        simp only [hmod]
        rw [hsub_get 0 (by omega)]
        have hstep := hcyc (a + k) (by omega)
        have hak1 : a + k + 1 = b := by omega
        have hmodl : (a + k + 1) % l.length = b := by
          rw [hak1]
          exact Nat.mod_eq_of_lt hb
        simp only [hmodl] at hstep
        simpa [hab] using hstep
    have := hmin sub hsub_cyc
    omega
  have hge2 : 2 ≤ l.length := by
    by_contra hlt2
    have hl1 : l.length = 1 := by omega
    have hself := hcyc 0 (by omega)
    have hmod : (0 + 1) % l.length = 0 := by rw [hl1]
    simp only [hmod] at hself
    exact hirr _ hself
  exact ⟨l, hnodup, hge2, hpos, hcyc⟩

/-- In a finite acyclic directed graph, every vertex `x` is reachable from some source `s`
(a vertex with in-degree `0`). -/
lemma exists_source_reaching_of_acyclic [Fintype ι] {r : ι → ι → Prop}
    (hacyc : ∀ i, ¬ Relation.TransGen r i i) (x : ι) :
    ∃ s : ι, (∀ i, ¬ r i s) ∧ Relation.ReflTransGen r s x := by
  classical
  let reach : Finset ι := Finset.univ.filter (fun y => Relation.ReflTransGen r y x)
  have hreach_ne : reach.Nonempty := ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, .refl⟩⟩
  let anc : ι → Finset ι := fun y => Finset.univ.filter (fun z => Relation.ReflTransGen r z y)
  obtain ⟨s, hs_mem, hs_min⟩ := reach.exists_min_image (fun y => (anc y).card) hreach_ne
  have hsx : Relation.ReflTransGen r s x := (Finset.mem_filter.mp hs_mem).2
  refine ⟨s, ?_, hsx⟩
  intro i his
  have hix : Relation.ReflTransGen r i x := Relation.ReflTransGen.head his hsx
  have hi_mem : i ∈ reach := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hix⟩
  have hsub : anc i ⊂ anc s := by
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨?_, ?_⟩
    · intro z hz
      simp only [anc, Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
      exact hz.tail his
    · intro heq
      have hs_in_ancs : s ∈ anc s :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ s, .refl⟩
      rw [← heq] at hs_in_ancs
      have hsi : Relation.ReflTransGen r s i := (Finset.mem_filter.mp hs_in_ancs).2
      exact hacyc s (Relation.TransGen.tail' hsi his)
  have hcard_lt : (anc i).card < (anc s).card := Finset.card_lt_card hsub
  exact not_lt_of_ge (hs_min i hi_mem) hcard_lt

/-- Every nonempty finite acyclic directed graph has a source (a vertex with no incoming edges). -/
lemma exists_source_of_acyclic [Fintype ι] [Nonempty ι] {r : ι → ι → Prop}
    (hacyc : ∀ i, ¬ Relation.TransGen r i i) :
    ∃ s : ι, ∀ i, ¬ r i s := by
  obtain ⟨s, hs, _⟩ := exists_source_reaching_of_acyclic hacyc (Classical.arbitrary ι)
  exact ⟨s, hs⟩

end DirectedGraphHelpers

section EnvyCycleElimination

variable {ι γ R : Type*}

/-- Rotating bundles along a simple envy cycle `c` (each `c[k]` receives the bundle of
`c[(k + 1) % c.length]`) leaves all off-cycle agents unchanged, strictly improves every agent on
the cycle, and strictly increases social welfare. -/
def rotateCycle [DecidableEq ι] (A : PartialAlloc ι γ) (c : List ι) : PartialAlloc ι γ :=
  A.permute c.formPerm

lemma rotateCycle_le [DecidableEq ι] [Preorder R] {val : ι → Finset γ → R}
    {A : PartialAlloc ι γ} {c : List ι}
    (hnodup : c.Nodup) (hcyc : IsDirectedCycle (Envies val A) c) (i : ι) :
    val i (A.bundle i) ≤ val i ((rotateCycle A c).bundle i) := by
  by_cases hi : i ∈ c
  · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hi
    have hfp := List.formPerm_apply_getElem c hnodup k hk
    have hstep := hcyc.2 k hk
    unfold rotateCycle
    rw [PartialAlloc.bundle_permute, hfp]
    exact le_of_lt hstep
  · unfold rotateCycle
    rw [PartialAlloc.bundle_permute, List.formPerm_apply_of_notMem hi]

lemma rotateCycle_lt_of_mem [DecidableEq ι] [Preorder R] {val : ι → Finset γ → R}
    {A : PartialAlloc ι γ} {c : List ι}
    (hnodup : c.Nodup) (hcyc : IsDirectedCycle (Envies val A) c) {i : ι} (hi : i ∈ c) :
    val i (A.bundle i) < val i ((rotateCycle A c).bundle i) := by
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hi
  have hfp := List.formPerm_apply_getElem c hnodup k hk
  have hstep := hcyc.2 k hk
  unfold rotateCycle
  rw [PartialAlloc.bundle_permute, hfp]
  exact hstep

lemma socialWelfare_lt_rotateCycle [Fintype ι] [DecidableEq ι]
    [AddCommMonoid R] [PartialOrder R] [IsOrderedCancelAddMonoid R]
    {val : ι → Finset γ → R} {A : PartialAlloc ι γ} {c : List ι}
    (hnodup : c.Nodup) (hcyc : IsDirectedCycle (Envies val A) c) :
    socialWelfare val A < socialWelfare val (rotateCycle A c) := by
  unfold socialWelfare
  apply Finset.sum_lt_sum
  · intro i _
    exact rotateCycle_le hnodup hcyc i
  · have hc0 : c[0]'hcyc.1 ∈ c := List.getElem_mem hcyc.1
    exact ⟨c[0]'hcyc.1, Finset.mem_univ _, rotateCycle_lt_of_mem hnodup hcyc hc0⟩

/-- **Envy-Cycle Elimination Engine** (Lipton–Markakis–Mossel–Saberi 2004):
For any finite set of agents and any partial allocation `A`, there exists a permutation
`σ : Equiv.Perm ι` of the bundles such that every agent weakly improves their utility and the
resulting envy graph is acyclic. -/
theorem envyCycleElimination [Fintype ι] [DecidableEq ι]
    [AddCommMonoid R] [LinearOrder R] [IsOrderedCancelAddMonoid R]
    (val : ι → Finset γ → R) (A : PartialAlloc ι γ) :
    ∃ σ : Equiv.Perm ι,
      (∀ i, val i (A.bundle i) ≤ val i ((A.permute σ).bundle i)) ∧
      EnvyAcyclic val (A.permute σ) := by
  classical
  let feasible : Finset (Equiv.Perm ι) :=
    Finset.univ.filter (fun σ => ∀ i, val i (A.bundle i) ≤ val i ((A.permute σ).bundle i))
  have hne : feasible.Nonempty := by
    refine ⟨Equiv.refl ι, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i => ?_⟩⟩
    simp
  obtain ⟨σ, hσ_mem, hσ_max⟩ :=
    feasible.exists_max_image (fun σ => socialWelfare val (A.permute σ)) hne
  have hσ_imp : ∀ i, val i (A.bundle i) ≤ val i ((A.permute σ).bundle i) :=
    (Finset.mem_filter.mp hσ_mem).2
  refine ⟨σ, hσ_imp, ?_⟩
  intro x hloop
  obtain ⟨c, hnodup, _, hcyc⟩ :=
    exists_simple_cycle_of_transGen (envies_irrefl val (A.permute σ)) hloop
  let σ' : Equiv.Perm ι := σ * c.formPerm
  have hperm_eq : A.permute σ' = rotateCycle (A.permute σ) c := by
    unfold rotateCycle
    rw [PartialAlloc.permute_mul]
  have hσ'_imp : ∀ i, val i (A.bundle i) ≤ val i ((A.permute σ').bundle i) := by
    intro i
    rw [hperm_eq]
    exact le_trans (hσ_imp i) (rotateCycle_le hnodup hcyc i)
  have hσ'_mem : σ' ∈ feasible := Finset.mem_filter.mpr ⟨Finset.mem_univ σ', hσ'_imp⟩
  have hlt : socialWelfare val (A.permute σ) < socialWelfare val (A.permute σ') := by
    rw [hperm_eq]
    exact socialWelfare_lt_rotateCycle hnodup hcyc
  exact not_lt_of_ge (hσ_max σ' hσ'_mem) hlt

/-- Every nonempty acyclic envy graph has an unenvied agent (source). -/
lemma exists_unenvied_of_envyAcyclic [Fintype ι] [Nonempty ι] [LT R]
    {val : ι → Finset γ → R} {A : PartialAlloc ι γ} (hacyc : EnvyAcyclic val A) :
    ∃ s : ι, IsUnenvied val A s :=
  exists_source_of_acyclic hacyc

/-- In any acyclic envy graph, every agent `x` is reachable via a directed envy path from some
unenvied agent `s`. -/
lemma exists_unenvied_reaching_of_envyAcyclic [Fintype ι] [LT R]
    {val : ι → Finset γ → R} {A : PartialAlloc ι γ} (hacyc : EnvyAcyclic val A) (x : ι) :
    ∃ s : ι, IsUnenvied val A s ∧ Relation.ReflTransGen (Envies val A) s x :=
  exists_source_reaching_of_acyclic hacyc x

/-- **EF1 Existence for Arbitrary Monotone Valuations** (Lipton–Markakis–Mossel–Saberi 2004):
Every finite instance with at least one agent and monotone valuations admits a complete `EF1`
allocation with an acyclic envy graph. -/
theorem exists_complete_isEF1 [Fintype ι] [Nonempty ι] [DecidableEq ι]
    [Fintype γ] [DecidableEq γ]
    [AddCommMonoid R] [LinearOrder R] [IsOrderedCancelAddMonoid R]
    {val : ι → Finset γ → R} (hmono : MonotoneVal val) :
    ∃ A : PartialAlloc ι γ, A.IsComplete ∧ IsEF1 val A ∧ EnvyAcyclic val A := by
  have hstep : ∀ k : ℕ, ∀ A : PartialAlloc ι γ, A.pool.card = k → IsEF1 val A →
      ∃ B : PartialAlloc ι γ, B.IsComplete ∧ IsEF1 val B ∧ EnvyAcyclic val B := by
    intro k
    induction k with
    | zero =>
      intro A hcard hEF1
      obtain ⟨σ, himp, hacyc⟩ := envyCycleElimination val A
      refine ⟨A.permute σ, ?_, hEF1.permute himp, hacyc⟩
      unfold PartialAlloc.IsComplete
      rw [PartialAlloc.pool_permute]
      exact Finset.card_eq_zero.mp hcard
    | succ k ih =>
      intro A hcard hEF1
      obtain ⟨σ, himp, hacyc⟩ := envyCycleElimination val A
      let B := A.permute σ
      have hB_EF1 : IsEF1 val B := hEF1.permute himp
      have hB_pool : B.pool.card = k + 1 := by
        simpa [B] using hcard
      obtain ⟨s, hs⟩ := exists_unenvied_of_envyAcyclic hacyc
      have hne_pool : B.pool.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨g, hg⟩ := hne_pool
      let C := B.give s g hg
      have hC_card : C.pool.card = k := by
        have h := B.card_pool_give s g hg
        change C.pool.card + 1 = B.pool.card at h
        omega
      have hC_ge : ∀ i, val i (B.bundle i) ≤ val i (C.bundle i) := by
        intro i
        by_cases his : i = s
        · subst his
          exact hmono i (by simp [C])
        · simp [C, his]
      have hC_EF1 : IsEF1 val C := by
        intro i j hjne
        by_cases hjs : j = s
        · subst hjs
          refine ⟨g, by simp [C], ?_⟩
          have hg_not : g ∉ B.bundle j := B.not_mem_bundle_of_mem_pool hg j
          have hsdiff : C.bundle j \ {g} = B.bundle j := by
            rw [Finset.sdiff_singleton_eq_erase]
            simp [C, Finset.erase_insert hg_not]
          rw [hsdiff]
          have hunenv : val i (B.bundle j) ≤ val i (B.bundle i) :=
            (isUnenvied_iff val B j).mp hs i
          exact le_trans hunenv (hC_ge i)
        · have hjne' : (B.bundle j).Nonempty := by simpa [C, hjs] using hjne
          obtain ⟨h, hh, hle⟩ := hB_EF1 i j hjne'
          refine ⟨h, by simpa [C, hjs] using hh, ?_⟩
          rw [PartialAlloc.bundle_give_ne B s g hg hjs]
          exact le_trans hle (hC_ge i)
      exact ih C hC_card hC_EF1
  exact hstep _ PartialAlloc.empty rfl (isEF1_empty val)

/-- **EF1 Existence for Nonnegative Additive Valuations**: immediate corollary of
`exists_complete_isEF1`. -/
theorem exists_complete_isEF1_additive [Fintype ι] [Nonempty ι] [DecidableEq ι]
    [Fintype γ] [DecidableEq γ]
    [AddCommMonoid R] [LinearOrder R] [IsOrderedCancelAddMonoid R]
    {v : ι → γ → R} (hv : NonnegVal v) :
    ∃ A : PartialAlloc ι γ,
      A.IsComplete ∧ IsEF1 (bundleVal v) A ∧ EnvyAcyclic (bundleVal v) A :=
  exists_complete_isEF1 (monotoneVal_bundleVal hv)

end EnvyCycleElimination

end EfxGoods
