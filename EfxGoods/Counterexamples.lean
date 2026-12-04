/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import EfxGoods.Basic
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Algebra.Order.Ring.Pow
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-!
# Certified Counterexamples, Separations, and Algorithmic Barriers for EFX

This module provides pure Lean 4 kernel-verified counterexamples,
strict fairness separations, and algorithmic barriers explaining why naive extensions and greedy
heuristics fail for `EFX`:

1. **`EFX0` vs `EFX` Strict Separation & `EFX0 + PO` Incompatibility** (Plaut–Roughgarden 2018):
   On a 2-agent, 3-good nonnegative additive instance `prZeroVal` (`v₀ = (2, 1, 0)`,
   `v₁ = (2, 0, 1)`), `prZeroPOAlloc` satisfies both `IsEFX` and `IsPO` yet violates `IsEFX0`,
   and **no** allocation satisfies `IsEFX0 ∧ IsPO` (`prZeroVal_no_isEFX0_and_isPO`).
2. **Maximum Nash Welfare (`MNW`) Fails `EFX` Even for `n = 2, m = 3` Strictly Positive Goods**:
   On `mnwFailVal` (`v₀ = (7, 4, 2)`, `v₁ = (3, 1, 2)`), `mnwFailAlloc` is the unique complete
   maximizer of Nash welfare (`22 > 21`) and satisfies `IsEF1 ∧ IsPO`, yet violates `IsEFX`
   (`mnwFailVal_no_isMNW_and_isEFX`).
3. **Failure Without Nonnegativity (`mixedAddVal`)**:
   Dropping `NonnegVal` destroys `EFX0` existence even for 2 identical additive agents and 3 items.
4. **Landmark Non-Existence for Submodular & Subadditive Valuations**
   (Akrami–Mackenzie–Mayorov–Mehlhorn–Srinivas–Suzuki–Weidenbach 2026, `arXiv:2604.18216`):
   - General `SubmodularVal` definition and `SubmodularVal.toSubadditiveVal` for normalized
     monotone valuations, plus a general concave-exponential submodularization theorem.
   - Explicit 3-agent, 8-good strictly monotone, submodular, subadditive (and non-cancelable)
     valuation `ammSubmodVal` admitting **no** complete `IsEFX` (nor `IsEFX0`) allocation
     (`ammSubmodVal_no_complete_isEFX`).
   - Quantitative subadditive inapproximability barrier (`ammSubaddApproxVal`): normalized monotone
     subadditive valuations admitting **no** complete `α`-`EFX0` allocation for any `α > 891 / 1000`.
   - Padding extension (`exists_submodular_no_complete_isEFX0_of_ge`) lifting non-existence to
     **all** `n ≥ 3` and `m ≥ n + 5`.
5. **Why IDO Reduction & Valuation Monotonicity Fail for `EFX` (Unlike `MMS`)**:
   Item-wise order-sorting `idoSortVal` preserves per-agent value multisets (and `MMS`), yet an
   `EFX0` allocation on the IDO-sorted profile violates `IsEFX` on the original profile, and
   increasing an agent's valuation on unowned items or permuting items toward IDO destroys `IsEFX0`.
6. **Why Round-Robin & Decreasing-Welfare Envy-Cycle Elimination Alone Fail `EFX`**:
   - Round-Robin fails `IsEFX` under **every** agent priority order and tie-breaking choice even on
     identical strictly positive bivalued goods `![1, 1, 2]`.
   - Standard Envy-Cycle Elimination fails `IsEFX` both under arbitrary item order and under
     strictly decreasing social-welfare order (`v₀ = (6, 7, 5)`, `v₁ = (10, 3, 8)`).
7. **Why Naive `1`-Charity Completion Drops Below `(√5 - 1)/2` All the Way to `1/2 + ε`**:
   Explicit family `charityBarrierVal k` (`n = 2` and `n = 4`) where `A` satisfies `IsEF`, `IsEFX0`,
   `NoPoolEnvy`, `EnvyAcyclic`, and `A.pool.card = 1`, yet giving the single pool good to an
   unenvied agent violates `α`-`EFX` for every `α > k / (2k - 1)`.
-/

@[expose] public section

namespace EfxGoods

section SmallAllocHelpers

/-- Canonical owner map extracted from a complete 2-agent allocation. -/
def ownerFin2 {γ : Type*} [DecidableEq γ] (A : PartialAlloc (Fin 2) γ) (g : γ) : Fin 2 :=
  if g ∈ A.bundle 0 then 0 else 1

/-- Every complete 2-agent allocation over `Fin 3` is uniquely determined by its 3 item owners. -/
lemma eq_ofOwner_fin2 {γ : Type*} [Fintype γ] [DecidableEq γ]
    {A : PartialAlloc (Fin 2) γ} (hA : A.IsComplete) :
    A = PartialAlloc.ofOwner (ownerFin2 A) := by
  ext i g
  rw [PartialAlloc.mem_bundle_ofOwner]
  fin_cases i
  · simp [ownerFin2]
  · simp only [Fin.mk_one, ownerFin2]
    constructor
    · intro hg1
      have hne : (1 : Fin 2) ≠ 0 := by decide
      have hg0 : g ∉ A.bundle 0 := Finset.disjoint_left.mp (A.pairwise_disjoint hne) hg1
      simp [hg0]
    · intro hif
      by_cases hg0 : g ∈ A.bundle 0
      · simp [hg0] at hif
      · obtain ⟨j, hj⟩ := (A.isComplete_iff).mp hA g
        fin_cases j
        · exact absurd hj hg0
        · exact hj

lemma forall_complete_fin2_fin3 {P : PartialAlloc (Fin 2) (Fin 3) → Prop} :
    (∀ A : PartialAlloc (Fin 2) (Fin 3), A.IsComplete → P A) ↔
      ∀ b0 b1 b2 : Fin 2, P (PartialAlloc.ofOwner ![b0, b1, b2]) := by
  constructor
  · intro h b0 b1 b2
    exact h _ (PartialAlloc.isComplete_ofOwner _)
  · intro h A hA
    rw [eq_ofOwner_fin2 hA]
    have hvec : ownerFin2 A = ![ownerFin2 A 0, ownerFin2 A 1, ownerFin2 A 2] := by
      ext g
      fin_cases g <;> rfl
    rw [hvec]
    exact h (ownerFin2 A 0) (ownerFin2 A 1) (ownerFin2 A 2)

@[simp]
lemma bundleVal_fin3 {R : Type*} [AddCommMonoid R] (v : Fin 2 → Fin 3 → R) (i : Fin 2)
    (S : Finset (Fin 3)) :
    bundleVal v i S =
      (if (0 : Fin 3) ∈ S then v i 0 else 0) +
      (if (1 : Fin 3) ∈ S then v i 1 else 0) +
      (if (2 : Fin 3) ∈ S then v i 2 else 0) := by
  have huniv : (Finset.univ : Finset (Fin 3)) = {0, 1, 2} := by decide
  calc bundleVal v i S
      = ∑ g ∈ (Finset.univ : Finset (Fin 3)) ∩ S, v i g := by
          unfold bundleVal
          rw [Finset.univ_inter]
    _ = ∑ g ∈ (Finset.univ : Finset (Fin 3)), (if g ∈ S then v i g else 0) :=
          (Finset.sum_ite_mem Finset.univ S (v i)).symm
    _ = (if (0 : Fin 3) ∈ S then v i 0 else 0) +
        (if (1 : Fin 3) ∈ S then v i 1 else 0) +
        (if (2 : Fin 3) ∈ S then v i 2 else 0) := by
          rw [huniv]
          simp only [Finset.mem_insert, Finset.mem_singleton, Fin.reduceEq, not_false_eq_true,
            Finset.sum_insert, Finset.sum_singleton, or_self, add_assoc]

end SmallAllocHelpers

/-! ## 1. `EFX0` vs `EFX` Separation and Plaut–Roughgarden `EFX0 + PO` Impossibility -/

section EFX0vsEFXAndPO

/-- Plaut–Roughgarden 2-agent, 3-good nonnegative additive valuation profile:
`v₀ = (2, 1, 0)` and `v₁ = (2, 0, 1)`. -/
def prZeroVal : Fin 2 → Fin 3 → ℚ :=
  ![![2, 1, 0], ![2, 0, 1]]

lemma nonnegVal_prZeroVal : NonnegVal prZeroVal := by
  intro i g
  fin_cases i <;> fin_cases g <;> norm_num [prZeroVal]

/-- The Pareto-optimal allocation giving `{0, 1}` to agent `0` and `{2}` to agent `1`. -/
def prZeroPOAlloc : PartialAlloc (Fin 2) (Fin 3) :=
  PartialAlloc.ofOwner ![0, 0, 1]

/-- The `EFX0` allocation giving `{0}` to agent `0` and `{1, 2}` to agent `1`. -/
def prZeroEFX0Alloc : PartialAlloc (Fin 2) (Fin 3) :=
  PartialAlloc.ofOwner ![0, 1, 1]

lemma prZeroPOAlloc_isComplete : prZeroPOAlloc.IsComplete :=
  PartialAlloc.isComplete_ofOwner _

/-- `prZeroPOAlloc` satisfies standard positive-marginal `IsEFX`. -/
theorem prZeroPOAlloc_isEFX : IsEFX (bundleVal prZeroVal) prZeroPOAlloc := by
  rw [isEFX_bundleVal_iff]
  intro i j g hg hpos
  fin_cases i <;> fin_cases j <;> fin_cases g <;>
    simp [prZeroPOAlloc, prZeroVal] at hg hpos ⊢

/-- `prZeroPOAlloc` violates strong `IsEFX0`: removing zero-valued good `1` from `X₀ = {0, 1}`
leaves `{0}` of value `2 > 1 = v₁(X₁)` to agent `1`. -/
theorem prZeroPOAlloc_not_isEFX0 : ¬ IsEFX0 (bundleVal prZeroVal) prZeroPOAlloc := by
  intro h
  have hmem : (1 : Fin 3) ∈ prZeroPOAlloc.bundle 0 := by simp [prZeroPOAlloc]
  have hle := h 1 0 1 hmem
  norm_num [prZeroPOAlloc, prZeroVal] at hle

/-- `prZeroPOAlloc` is Pareto-optimal among all complete allocations. -/
theorem prZeroPOAlloc_isPO : IsPO (bundleVal prZeroVal) prZeroPOAlloc := by
  refine ⟨prZeroPOAlloc_isComplete, ?_⟩
  rw [forall_complete_fin2_fin3]
  intro b0 b1 b2 ⟨hle, i, hlt⟩
  have h0 := hle 0
  have h1 := hle 1
  fin_cases b0 <;> fin_cases b1 <;> fin_cases b2 <;> fin_cases i <;>
    norm_num [prZeroPOAlloc, prZeroVal] at *

/-- Strict separation: `IsEFX` (even combined with `IsPO` on nonnegative additive goods) does not
imply `IsEFX0`. -/
theorem exists_additive_isEFX_and_isPO_not_isEFX0 :
    ∃ (v : Fin 2 → Fin 3 → ℚ) (A : PartialAlloc (Fin 2) (Fin 3)),
      NonnegVal v ∧ IsEFX (bundleVal v) A ∧ IsPO (bundleVal v) A ∧
        ¬ IsEFX0 (bundleVal v) A :=
  ⟨prZeroVal, prZeroPOAlloc, nonnegVal_prZeroVal, prZeroPOAlloc_isEFX,
    prZeroPOAlloc_isPO, prZeroPOAlloc_not_isEFX0⟩

/-- `prZeroVal` still admits a complete `IsEFX0` allocation (`X₀ = {0}`, `X₁ = {1, 2}`), which is
strictly Pareto-dominated by `prZeroPOAlloc`. -/
theorem prZeroEFX0Alloc_isComplete_and_isEFX0_not_isPO :
    prZeroEFX0Alloc.IsComplete ∧ IsEFX0 (bundleVal prZeroVal) prZeroEFX0Alloc ∧
      ¬ IsPO (bundleVal prZeroVal) prZeroEFX0Alloc := by
  refine ⟨PartialAlloc.isComplete_ofOwner _, ?_, ?_⟩
  · intro i j g hg
    fin_cases i <;> fin_cases j <;> fin_cases g <;>
      simp [prZeroEFX0Alloc, prZeroVal] at hg ⊢
  · intro ⟨_, hpo⟩
    apply hpo prZeroPOAlloc prZeroPOAlloc_isComplete
    refine ⟨fun i => ?_, 0, ?_⟩
    · fin_cases i <;> norm_num [prZeroEFX0Alloc, prZeroPOAlloc, prZeroVal]
    · norm_num [prZeroEFX0Alloc, prZeroPOAlloc, prZeroVal]

/-- **Plaut–Roughgarden `EFX0 + PO` Impossibility Theorem**:
Even for `n = 2` agents and `m = 3` goods with nonnegative additive valuations, there need not
exist any allocation that is simultaneously `IsEFX0` and `IsPO`. -/
theorem prZeroVal_no_isEFX0_and_isPO :
    ¬ ∃ A : PartialAlloc (Fin 2) (Fin 3),
      IsEFX0 (bundleVal prZeroVal) A ∧ IsPO (bundleVal prZeroVal) A := by
  rintro ⟨A, hefx0, hcomp, hpo⟩
  have hcheck : ∀ A : PartialAlloc (Fin 2) (Fin 3), A.IsComplete →
      ¬ (IsEFX0 (bundleVal prZeroVal) A ∧
        ∀ B : PartialAlloc (Fin 2) (Fin 3), B.IsComplete →
          ¬ ParetoDominates (bundleVal prZeroVal) A B) := by
    rw [forall_complete_fin2_fin3]
    intro b0 b1 b2 ⟨hefx0, hpo⟩
    fin_cases b0 <;> fin_cases b1 <;> fin_cases b2
    · have := hefx0 1 0 2 (by simp); norm_num [prZeroVal] at this
    · have := hefx0 1 0 1 (by simp); norm_num [prZeroVal] at this
    · apply hpo prZeroPOAlloc prZeroPOAlloc_isComplete
      refine ⟨fun i => ?_, 0, ?_⟩
      · fin_cases i <;> norm_num [prZeroPOAlloc, prZeroVal]
      · norm_num [prZeroPOAlloc, prZeroVal]
    · apply hpo prZeroPOAlloc prZeroPOAlloc_isComplete
      refine ⟨fun i => ?_, 0, ?_⟩
      · fin_cases i <;> norm_num [prZeroPOAlloc, prZeroVal]
      · norm_num [prZeroPOAlloc, prZeroVal]
    · apply hpo (PartialAlloc.ofOwner ![1, 0, 1]) (PartialAlloc.isComplete_ofOwner _)
      refine ⟨fun i => ?_, 1, ?_⟩
      · fin_cases i <;> norm_num [prZeroVal]
      · norm_num [prZeroVal]
    · have := hefx0 0 1 2 (by simp); norm_num [prZeroVal] at this
    · apply hpo (PartialAlloc.ofOwner ![1, 0, 1]) (PartialAlloc.isComplete_ofOwner _)
      refine ⟨fun i => ?_, 0, ?_⟩
      · fin_cases i <;> norm_num [prZeroVal]
      · norm_num [prZeroVal]
    · have := hefx0 0 1 2 (by simp); norm_num [prZeroVal] at this
  exact hcheck A hcomp ⟨hefx0, hpo⟩

end EFX0vsEFXAndPO

/-! ## 2. Maximum Nash Welfare (`MNW`) Fails `EFX` for Strictly Positive Additive Goods -/

section MNWFailsEFX

/-- Product of agents' bundle utilities (Nash social welfare). -/
def nashWelfare {ι γ R : Type*} [Fintype ι] [CommMonoid R]
    (val : ι → Finset γ → R) (A : PartialAlloc ι γ) : R :=
  ∏ i, val i (A.bundle i)

/-- `A` is a Maximum Nash Welfare (`MNW`) complete allocation if it maximizes `nashWelfare`
over all complete allocations. -/
def IsMNW {ι γ R : Type*} [Fintype ι] [Fintype γ] [DecidableEq γ] [CommMonoid R] [Preorder R]
    (val : ι → Finset γ → R) (A : PartialAlloc ι γ) : Prop :=
  A.IsComplete ∧ ∀ B : PartialAlloc ι γ, B.IsComplete → nashWelfare val B ≤ nashWelfare val A

/-- Strictly positive 2-agent, 3-good additive profile where unique MNW fails `EFX`:
`v₀ = (7, 4, 2)`, `v₁ = (3, 1, 2)`. -/
def mnwFailVal : Fin 2 → Fin 3 → ℚ :=
  ![![7, 4, 2], ![3, 1, 2]]

lemma posVal_mnwFailVal : PosVal mnwFailVal := by
  intro i g
  fin_cases i <;> fin_cases g <;> norm_num [mnwFailVal]

/-- The unique Maximum Nash Welfare allocation `X₀ = {0, 1}`, `X₁ = {2}` (Nash welfare `11 * 2 = 22`). -/
def mnwFailAlloc : PartialAlloc (Fin 2) (Fin 3) :=
  PartialAlloc.ofOwner ![0, 0, 1]

@[simp]
lemma nashWelfare_fin2 {γ R : Type*} [CommMonoid R]
    (val : Fin 2 → Finset γ → R) (A : PartialAlloc (Fin 2) γ) :
    nashWelfare val A = val 0 (A.bundle 0) * val 1 (A.bundle 1) := by
  have huniv : (Finset.univ : Finset (Fin 2)) = {0, 1} := by decide
  unfold nashWelfare
  rw [huniv]
  simp

lemma mnwFailAlloc_nashWelfare :
    nashWelfare (bundleVal mnwFailVal) mnwFailAlloc = 22 := by
  norm_num [mnwFailAlloc, mnwFailVal]

/-- `mnwFailAlloc` strictly beats every other complete allocation in Nash welfare (`22 > 21`). -/
theorem nashWelfare_le_21_of_ne_mnwFailAlloc {B : PartialAlloc (Fin 2) (Fin 3)}
    (hB : B.IsComplete) (hne : B ≠ mnwFailAlloc) :
    nashWelfare (bundleVal mnwFailVal) B ≤ 21 := by
  revert hne
  revert B
  rw [forall_complete_fin2_fin3]
  intro b0 b1 b2 hne
  fin_cases b0 <;> fin_cases b1 <;> fin_cases b2
  · norm_num [mnwFailVal]
  · exact absurd rfl hne
  · norm_num [mnwFailVal]
  · norm_num [mnwFailVal]
  · norm_num [mnwFailVal]
  · norm_num [mnwFailVal]
  · norm_num [mnwFailVal]
  · norm_num [mnwFailVal]

theorem mnwFailAlloc_isMNW : IsMNW (bundleVal mnwFailVal) mnwFailAlloc := by
  refine ⟨PartialAlloc.isComplete_ofOwner _, fun B hB => ?_⟩
  by_cases hEq : B = mnwFailAlloc
  · rw [hEq]
  · linarith [nashWelfare_le_21_of_ne_mnwFailAlloc hB hEq, mnwFailAlloc_nashWelfare]

theorem eq_mnwFailAlloc_of_isMNW {A : PartialAlloc (Fin 2) (Fin 3)}
    (hA : IsMNW (bundleVal mnwFailVal) A) : A = mnwFailAlloc := by
  by_contra hne
  have hle21 := nashWelfare_le_21_of_ne_mnwFailAlloc hA.1 hne
  have hge22 := hA.2 mnwFailAlloc (PartialAlloc.isComplete_ofOwner _)
  linarith [mnwFailAlloc_nashWelfare]

/-- Consistent with Caragiannis et al. (2019), `mnwFailAlloc` satisfies both `IsEF1` and `IsPO`. -/
theorem mnwFailAlloc_isEF1_and_isPO :
    IsEF1 (bundleVal mnwFailVal) mnwFailAlloc ∧ IsPO (bundleVal mnwFailVal) mnwFailAlloc := by
  refine ⟨?_, PartialAlloc.isComplete_ofOwner _, ?_⟩
  · intro i j hjne
    fin_cases i <;> fin_cases j
    · obtain ⟨g, hg⟩ := hjne
      exact ⟨g, hg, bundleVal_mono posVal_mnwFailVal.nonneg 0 Finset.sdiff_subset⟩
    · exact ⟨2, by simp [mnwFailAlloc], by norm_num [mnwFailAlloc, mnwFailVal]⟩
    · exact ⟨0, by simp [mnwFailAlloc], by norm_num [mnwFailAlloc, mnwFailVal]⟩
    · obtain ⟨g, hg⟩ := hjne
      exact ⟨g, hg, bundleVal_mono posVal_mnwFailVal.nonneg 1 Finset.sdiff_subset⟩
  · rw [forall_complete_fin2_fin3]
    intro b0 b1 b2 ⟨hle, i, hlt⟩
    have h0 := hle 0
    have h1 := hle 1
    fin_cases b0 <;> fin_cases b1 <;> fin_cases b2 <;> fin_cases i <;>
      norm_num [mnwFailAlloc, mnwFailVal] at *

/-- `mnwFailAlloc` violates `IsEFX` (and `IsEFX0`): removing good `1` from `X₀ = {0, 1}` leaves
`{0}` of value `3 > 2 = v₁(X₁)` to agent `1`. -/
theorem mnwFailAlloc_not_isEFX : ¬ IsEFX (bundleVal mnwFailVal) mnwFailAlloc := by
  rw [isEFX_bundleVal_iff]
  intro h
  have hle := h 1 0 1 (by simp [mnwFailAlloc]) (by norm_num [mnwFailVal])
  norm_num [mnwFailAlloc, mnwFailVal] at hle

/-- **MNW Fails `EFX` Barrier**: even for `n = 2` agents and `m = 3` strictly positive additive
goods, **no** Maximum Nash Welfare allocation satisfies `IsEFX` (nor `IsEFX0`). -/
theorem mnwFailVal_no_isMNW_and_isEFX :
    ¬ ∃ A : PartialAlloc (Fin 2) (Fin 3),
      IsMNW (bundleVal mnwFailVal) A ∧ IsEFX (bundleVal mnwFailVal) A := by
  rintro ⟨A, hmnw, hefx⟩
  rw [eq_mnwFailAlloc_of_isMNW hmnw] at hefx
  exact mnwFailAlloc_not_isEFX hefx

end MNWFailsEFX

/-! ## 3. Failure Without `NonnegVal`: Mixed Additive Valuations Admit No `EFX0` -/

section MixedAdditiveBarrier

/-- Identical 2-agent, 3-item mixed additive valuation `(-3, -2, 3)`. -/
def mixedAddVal : Fin 2 → Fin 3 → ℚ :=
  ![![-3, -2, 3], ![-3, -2, 3]]

/-- Without `NonnegVal`, even 2 identical additive agents with 3 items need not possess any complete
`IsEFX0` allocation. -/
theorem mixedAddVal_no_complete_isEFX0 :
    ∀ A : PartialAlloc (Fin 2) (Fin 3), A.IsComplete → ¬ IsEFX0 (bundleVal mixedAddVal) A := by
  rw [forall_complete_fin2_fin3]
  intro b0 b1 b2 hefx0
  fin_cases b0 <;> fin_cases b1 <;> fin_cases b2
  · have := hefx0 1 0 0 (by simp); norm_num [mixedAddVal] at this
  · have := hefx0 0 1 2 (by simp); norm_num [mixedAddVal] at this
  · have := hefx0 1 0 0 (by simp); norm_num [mixedAddVal] at this
  · have := hefx0 0 1 1 (by simp); norm_num [mixedAddVal] at this
  · have := hefx0 1 0 1 (by simp); norm_num [mixedAddVal] at this
  · have := hefx0 0 1 0 (by simp); norm_num [mixedAddVal] at this
  · have := hefx0 1 0 2 (by simp); norm_num [mixedAddVal] at this
  · have := hefx0 0 1 0 (by simp); norm_num [mixedAddVal] at this

end MixedAdditiveBarrier

/-! ## 4. Non-Existence of `EFX` for Strictly Monotone Submodular & Subadditive Valuations -/

section SubmodularNonExistence

/-- Strict monotonicity under strict bundle inclusion (`S ⊂ T → val i S < val i T`). -/
def StrictSubsetMonoVal {ι γ R : Type*} [LT R] (val : ι → Finset γ → R) : Prop :=
  ∀ i ⦃S T : Finset γ⦄, S ⊂ T → val i S < val i T

lemma StrictSubsetMonoVal.monotoneVal {ι γ R : Type*} [Preorder R] {val : ι → Finset γ → R}
    (h : StrictSubsetMonoVal val) : MonotoneVal val := by
  intro i S T hST
  by_cases hEq : S = T
  · rw [hEq]
  · exact le_of_lt (h i (Finset.ssubset_iff_subset_ne.mpr ⟨hST, hEq⟩))

/-- For strictly monotone valuations, `IsEFX0` and `IsEFX` coincide identically. -/
lemma isEFX0_iff_isEFX_of_strictMonotone {ι γ R : Type*} [DecidableEq γ] [Preorder R]
    {val : ι → Finset γ → R} (hstrict : StrictSubsetMonoVal val) (A : PartialAlloc ι γ) :
    IsEFX0 val A ↔ IsEFX val A := by
  refine ⟨IsEFX0.toIsEFX, fun h i j g hg => h i j g hg ?_⟩
  apply hstrict i
  rw [Finset.sdiff_singleton_eq_erase]
  exact Finset.erase_ssubset hg

/-- Diminishing-returns submodularity (`S ⊆ T → g ∉ T → val i (insert g T) - val i T ≤
val i (insert g S) - val i S`). -/
def SubmodularVal {ι γ R : Type*} [DecidableEq γ] [AddGroup R] [LE R]
    (val : ι → Finset γ → R) : Prop :=
  ∀ i ⦃S T : Finset γ⦄ (g : γ), S ⊆ T → g ∉ T →
    val i (insert g T) - val i T ≤ val i (insert g S) - val i S

/-- Every normalized monotone submodular valuation over an ordered additive group is subadditive. -/
theorem SubmodularVal.toSubadditiveVal {ι γ R : Type*} [DecidableEq γ]
    [AddCommGroup R] [PartialOrder R] [IsOrderedAddMonoid R]
    {val : ι → Finset γ → R} (hnorm : NormalizedVal val) (hmono : MonotoneVal val)
    (hsub : SubmodularVal val) : SubadditiveVal val := by
  intro i S T
  induction T using Finset.induction_on with
  | empty =>
    simp [hnorm i]
  | @insert g T hgT ih =>
    by_cases hgS : g ∈ S
    · have hunion : S ∪ insert g T = S ∪ T := by
        ext x
        simp only [Finset.mem_union, Finset.mem_insert]
        constructor
        · rintro (hxS | rfl | hxT)
          · exact Or.inl hxS
          · exact Or.inl hgS
          · exact Or.inr hxT
        · rintro (hxS | hxT)
          · exact Or.inl hxS
          · exact Or.inr (Or.inr hxT)
      rw [hunion]
      have hstep : val i S + val i T ≤ val i S + val i (insert g T) :=
        add_le_add_right (hmono i (Finset.subset_insert g T)) (val i S)
      exact le_trans ih (by simpa [add_comm] using hstep)
    · have hgST : g ∉ S ∪ T := by simp [hgS, hgT]
      have hunion : S ∪ insert g T = insert g (S ∪ T) := by
        ext x; simp
      rw [hunion]
      have hdim := hsub i g Finset.subset_union_right hgST
      have hcomb := add_le_add ih hdim
      have h1 : val i (S ∪ T) + (val i (insert g (S ∪ T)) - val i (S ∪ T)) =
          val i (insert g (S ∪ T)) := by abel
      have h2 : (val i S + val i T) + (val i (insert g T) - val i T) =
          val i S + val i (insert g T) := by abel
      rwa [h1, h2] at hcomb

/-- General concave-exponential submodularization: any normalized, strictly-inclusion-increasing
integer rank `k : ι → Finset γ → ℕ` bounded by `Q` lifts via `S ↦ 2^Q - 2^(Q - k i S)` to a
normalized, strictly monotone, submodular (and subadditive) `ℚ`-valuation with identical bundle
comparisons. -/
def expSubmodLift {ι γ : Type*} (Q : ℕ) (k : ι → Finset γ → ℕ) (i : ι) (S : Finset γ) : ℚ :=
  (2 : ℚ) ^ Q - (2 : ℚ) ^ (Q - k i S)

lemma normalizedVal_expSubmodLift {ι γ : Type*} (Q : ℕ) {k : ι → Finset γ → ℕ}
    (hk0 : ∀ i, k i ∅ = 0) :
    NormalizedVal (expSubmodLift Q k) := by
  intro i
  simp [expSubmodLift, hk0 i]

lemma expSubmodLift_le_iff {ι γ : Type*} (Q : ℕ) {k : ι → Finset γ → ℕ}
    (hkQ : ∀ i S, k i S ≤ Q) {i : ι} {S T : Finset γ} :
    expSubmodLift Q k i S ≤ expSubmodLift Q k i T ↔ k i S ≤ k i T := by
  unfold expSubmodLift
  have h1 := hkQ i S
  have h2 := hkQ i T
  constructor
  · intro hle
    have hpow : (2 : ℚ) ^ (Q - k i T) ≤ (2 : ℚ) ^ (Q - k i S) := by linarith
    have hexp : Q - k i T ≤ Q - k i S :=
      (pow_le_pow_iff_right₀ (by norm_num : (1 : ℚ) < 2)).mp hpow
    omega
  · intro hle
    have hexp : Q - k i T ≤ Q - k i S := by omega
    have hpow : (2 : ℚ) ^ (Q - k i T) ≤ (2 : ℚ) ^ (Q - k i S) :=
      pow_le_pow_right₀ (by norm_num : (1 : ℚ) ≤ 2) hexp
    linarith

lemma expSubmodLift_lt_iff {ι γ : Type*} (Q : ℕ) {k : ι → Finset γ → ℕ}
    (hkQ : ∀ i S, k i S ≤ Q) {i : ι} {S T : Finset γ} :
    expSubmodLift Q k i S < expSubmodLift Q k i T ↔ k i S < k i T := by
  constructor
  · intro hlt
    by_contra hge
    have hle : k i T ≤ k i S := by omega
    exact not_le_of_gt hlt ((expSubmodLift_le_iff Q hkQ).mpr hle)
  · intro hlt
    by_contra hge
    have hle : expSubmodLift Q k i T ≤ expSubmodLift Q k i S := le_of_not_gt hge
    have hk : k i T ≤ k i S := (expSubmodLift_le_iff Q hkQ).mp hle
    omega

lemma strictMonotoneVal_expSubmodLift {ι γ : Type*} (Q : ℕ) {k : ι → Finset γ → ℕ}
    (hkQ : ∀ i S, k i S ≤ Q) (hstrict : ∀ i ⦃S T : Finset γ⦄, S ⊂ T → k i S < k i T) :
    StrictSubsetMonoVal (expSubmodLift Q k) := by
  intro i S T hST
  exact (expSubmodLift_lt_iff Q hkQ).mpr (hstrict i hST)

theorem submodularVal_expSubmodLift {ι γ : Type*} [DecidableEq γ] (Q : ℕ)
    {k : ι → Finset γ → ℕ} (hkQ : ∀ i S, k i S ≤ Q)
    (hstrict : ∀ i ⦃S T : Finset γ⦄, S ⊂ T → k i S < k i T) :
    SubmodularVal (expSubmodLift Q k) := by
  intro i S T g hST hgT
  by_cases hEq : S = T
  · subst hEq
    exact le_rfl
  · have hssST : S ⊂ T := Finset.ssubset_iff_subset_ne.mpr ⟨hST, hEq⟩
    have hgS : g ∉ S := fun h => hgT (hST h)
    have hssS : S ⊂ insert g S := Finset.ssubset_insert hgS
    have hkST : k i S + 1 ≤ k i T := hstrict i hssST
    have hkSg : k i S + 1 ≤ k i (insert g S) := hstrict i hssS
    have hkTQ : k i T ≤ Q := hkQ i T
    have hpowT : (2 : ℚ) ^ (Q - k i T) ≤ (2 : ℚ) ^ (Q - (k i S + 1)) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    have hpowSg : (2 : ℚ) ^ (Q - k i (insert g S)) ≤ (2 : ℚ) ^ (Q - (k i S + 1)) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    have hpos : (0 : ℚ) ≤ (2 : ℚ) ^ (Q - k i (insert g T)) := by positivity
    have hsplit : (2 : ℚ) ^ (Q - k i S) = 2 * (2 : ℚ) ^ (Q - (k i S + 1)) := by
      have hexp : Q - k i S = (Q - (k i S + 1)) + 1 := by omega
      rw [hexp, pow_succ]
      ring
    unfold expSubmodLift
    linarith

/-! ### Akrami–Mackenzie–Mehlhorn 8-Good Boolean Mask Representation -/

/-- Membership bitmask of a subset of `Fin 8` (`0,1` = type `A`; `2,3` = type `B`;
`4,5` = type `C`; `6` = `x`; `7` = `y`). -/
structure Mask8 where
  g0 : Bool
  g1 : Bool
  g2 : Bool
  g3 : Bool
  g4 : Bool
  g5 : Bool
  g6 : Bool
  g7 : Bool
  deriving DecidableEq

namespace Mask8

def empty : Mask8 := ⟨false, false, false, false, false, false, false, false⟩

def ofFinset (S : Finset (Fin 8)) : Mask8 :=
  ⟨decide ((0 : Fin 8) ∈ S), decide ((1 : Fin 8) ∈ S),
   decide ((2 : Fin 8) ∈ S), decide ((3 : Fin 8) ∈ S),
   decide ((4 : Fin 8) ∈ S), decide ((5 : Fin 8) ∈ S),
   decide ((6 : Fin 8) ∈ S), decide ((7 : Fin 8) ∈ S)⟩

def isEmpty (m : Mask8) : Bool :=
  !(m.g0 || m.g1 || m.g2 || m.g3 || m.g4 || m.g5 || m.g6 || m.g7)

def set (m : Mask8) (g : Nat) : Mask8 :=
  match g with
  | 0 => { m with g0 := true }
  | 1 => { m with g1 := true }
  | 2 => { m with g2 := true }
  | 3 => { m with g3 := true }
  | 4 => { m with g4 := true }
  | 5 => { m with g5 := true }
  | 6 => { m with g6 := true }
  | _ => { m with g7 := true }

def clear (m : Mask8) (g : Fin 8) : Mask8 :=
  match g with
  | ⟨0, _⟩ => { m with g0 := false }
  | ⟨1, _⟩ => { m with g1 := false }
  | ⟨2, _⟩ => { m with g2 := false }
  | ⟨3, _⟩ => { m with g3 := false }
  | ⟨4, _⟩ => { m with g4 := false }
  | ⟨5, _⟩ => { m with g5 := false }
  | ⟨6, _⟩ => { m with g6 := false }
  | ⟨7, _⟩ => { m with g7 := false }

def get (m : Mask8) (g : Fin 8) : Bool :=
  match g with
  | ⟨0, _⟩ => m.g0
  | ⟨1, _⟩ => m.g1
  | ⟨2, _⟩ => m.g2
  | ⟨3, _⟩ => m.g3
  | ⟨4, _⟩ => m.g4
  | ⟨5, _⟩ => m.g5
  | ⟨6, _⟩ => m.g6
  | ⟨7, _⟩ => m.g7

/-- Ordinal rank valuation `v_i(S) ∈ {0, ..., 7}` of Akrami–Mackenzie et al. (2026). -/
def ammRank (ag : Fin 3) (m : Mask8) : ℕ :=
  if m.isEmpty then 0
  else
    let ha := m.g0 || m.g1
    let hb := m.g2 || m.g3
    let hc := m.g4 || m.g5
    let (ht, hu, hv) :=
      match ag with
      | ⟨0, _⟩ => (ha, hb, hc)
      | ⟨1, _⟩ => (hb, ha, hc)
      | ⟨2, _⟩ => (hc, ha, hb)
    if m.g6 && hu && hv then 7
    else if ht && m.g7 then 6
    else if hu && hv then 5
    else if ht && m.g6 then 4
    else if (hu || hv) && m.g7 then 3
    else if ht && (hu || hv) then 2
    else 1

def Sub (m1 m2 : Mask8) : Prop :=
  (m1.g0 = true → m2.g0 = true) ∧
  (m1.g1 = true → m2.g1 = true) ∧
  (m1.g2 = true → m2.g2 = true) ∧
  (m1.g3 = true → m2.g3 = true) ∧
  (m1.g4 = true → m2.g4 = true) ∧
  (m1.g5 = true → m2.g5 = true) ∧
  (m1.g6 = true → m2.g6 = true) ∧
  (m1.g7 = true → m2.g7 = true)

lemma sub_ofFinset {S T : Finset (Fin 8)} (h : S ⊆ T) : Sub (ofFinset S) (ofFinset T) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · intro hm
    simp only [ofFinset, decide_eq_true_eq] at hm ⊢
    exact h hm

private lemma ite_nat_le {b : Bool} {x y z : ℕ} (hx : x ≤ z) (hy : y ≤ z) :
    (if b then x else y) ≤ z := by
  cases b <;> simpa

private lemma ite_mono_step {p q : Bool} {c a b : ℕ} (hc : a ≤ c)
    (hpq : p = true → q = true) (hab : a ≤ b) :
    (if p then c else a) ≤ (if q then c else b) := by
  cases hp : p <;> cases hq : q <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · exact hab
  · exact hc
  · exfalso; exact Bool.false_ne_true (hq.symm.trans (hpq hp))
  · exact le_rfl

private lemma bool_or_mono {a1 a2 b1 b2 : Bool}
    (ha : a1 = true → a2 = true) (hb : b1 = true → b2 = true) :
    (a1 || b1) = true → (a2 || b2) = true := by
  simp only [Bool.or_eq_true]
  rintro (h | h)
  · exact Or.inl (ha h)
  · exact Or.inr (hb h)

private lemma bool_and_mono {a1 a2 b1 b2 : Bool}
    (ha : a1 = true → a2 = true) (hb : b1 = true → b2 = true) :
    (a1 && b1) = true → (a2 && b2) = true := by
  simp only [Bool.and_eq_true]
  rintro ⟨h1, h2⟩
  exact ⟨ha h1, hb h2⟩

private lemma cascade_mono {p1 p2 p3 p4 p5 p6 q1 q2 q3 q4 q5 q6 : Bool}
    (h1 : p1 = true → q1 = true) (h2 : p2 = true → q2 = true)
    (h3 : p3 = true → q3 = true) (h4 : p4 = true → q4 = true)
    (h5 : p5 = true → q5 = true) (h6 : p6 = true → q6 = true) :
    (if p1 then 7 else if p2 then 6 else if p3 then 5 else if p4 then 4
      else if p5 then 3 else if p6 then 2 else 1) ≤
    (if q1 then 7 else if q2 then 6 else if q3 then 5 else if q4 then 4
      else if q5 then 3 else if q6 then 2 else 1) := by
  refine ite_mono_step (by (repeat' apply ite_nat_le); all_goals omega) h1 ?_
  refine ite_mono_step (by (repeat' apply ite_nat_le); all_goals omega) h2 ?_
  refine ite_mono_step (by (repeat' apply ite_nat_le); all_goals omega) h3 ?_
  refine ite_mono_step (by (repeat' apply ite_nat_le); all_goals omega) h4 ?_
  refine ite_mono_step (by (repeat' apply ite_nat_le); all_goals omega) h5 ?_
  exact ite_mono_step (by omega) h6 le_rfl

lemma ammRank_le_seven (ag : Fin 3) (m : Mask8) : ammRank ag m ≤ 7 := by
  match ag with
  | ⟨0, _⟩ => dsimp only [ammRank]; repeat' apply ite_nat_le
              all_goals omega
  | ⟨1, _⟩ => dsimp only [ammRank]; repeat' apply ite_nat_le
              all_goals omega
  | ⟨2, _⟩ => dsimp only [ammRank]; repeat' apply ite_nat_le
              all_goals omega

lemma ammRank_mono (ag : Fin 3) {m1 m2 : Mask8} (h : Sub m1 m2) :
    ammRank ag m1 ≤ ammRank ag m2 := by
  rcases h with ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩
  by_cases hemp1 : m1.isEmpty = true
  · have hz : ammRank ag m1 = 0 := by simp [ammRank, hemp1]
    rw [hz]
    exact Nat.zero_le _
  · have hemp2 : m2.isEmpty = false := by
      cases hm2 : m2.isEmpty
      · rfl
      · exfalso
        simp only [isEmpty, Bool.not_eq_true', Bool.or_eq_false_iff] at hm2
        rcases hm2 with ⟨⟨⟨⟨⟨⟨⟨e0, e1⟩, e2⟩, e3⟩, e4⟩, e5⟩, e6⟩, e7⟩
        have f0 : m1.g0 = false := Bool.eq_false_iff.mpr (fun t => by rw [h0 t] at e0; cases e0)
        have f1 : m1.g1 = false := Bool.eq_false_iff.mpr (fun t => by rw [h1 t] at e1; cases e1)
        have f2 : m1.g2 = false := Bool.eq_false_iff.mpr (fun t => by rw [h2 t] at e2; cases e2)
        have f3 : m1.g3 = false := Bool.eq_false_iff.mpr (fun t => by rw [h3 t] at e3; cases e3)
        have f4 : m1.g4 = false := Bool.eq_false_iff.mpr (fun t => by rw [h4 t] at e4; cases e4)
        have f5 : m1.g5 = false := Bool.eq_false_iff.mpr (fun t => by rw [h5 t] at e5; cases e5)
        have f6 : m1.g6 = false := Bool.eq_false_iff.mpr (fun t => by rw [h6 t] at e6; cases e6)
        have f7 : m1.g7 = false := Bool.eq_false_iff.mpr (fun t => by rw [h7 t] at e7; cases e7)
        exact hemp1 (by simp [isEmpty, f0, f1, f2, f3, f4, f5, f6, f7])
    have hemp1f : m1.isEmpty = false := Bool.eq_false_iff.mpr hemp1
    have ha : (m1.g0 || m1.g1) = true → (m2.g0 || m2.g1) = true := bool_or_mono h0 h1
    have hb : (m1.g2 || m1.g3) = true → (m2.g2 || m2.g3) = true := bool_or_mono h2 h3
    have hc : (m1.g4 || m1.g5) = true → (m2.g4 || m2.g5) = true := bool_or_mono h4 h5
    match ag with
    | ⟨0, _⟩ =>
      dsimp only [ammRank]; rw [hemp1f, hemp2]; simp only [Bool.false_eq_true, ↓reduceIte]
      exact cascade_mono
        (bool_and_mono (bool_and_mono h6 hb) hc)
        (bool_and_mono ha h7)
        (bool_and_mono hb hc)
        (bool_and_mono ha h6)
        (bool_and_mono (bool_or_mono hb hc) h7)
        (bool_and_mono ha (bool_or_mono hb hc))
    | ⟨1, _⟩ =>
      dsimp only [ammRank]; rw [hemp1f, hemp2]; simp only [Bool.false_eq_true, ↓reduceIte]
      exact cascade_mono
        (bool_and_mono (bool_and_mono h6 ha) hc)
        (bool_and_mono hb h7)
        (bool_and_mono ha hc)
        (bool_and_mono hb h6)
        (bool_and_mono (bool_or_mono ha hc) h7)
        (bool_and_mono hb (bool_or_mono ha hc))
    | ⟨2, _⟩ =>
      dsimp only [ammRank]; rw [hemp1f, hemp2]; simp only [Bool.false_eq_true, ↓reduceIte]
      exact cascade_mono
        (bool_and_mono (bool_and_mono h6 ha) hb)
        (bool_and_mono hc h7)
        (bool_and_mono ha hb)
        (bool_and_mono hc h6)
        (bool_and_mono (bool_or_mono ha hb) h7)
        (bool_and_mono hc (bool_or_mono ha hb))

lemma ofFinset_sdiff_singleton (S : Finset (Fin 8)) (g : Fin 8) :
    ofFinset (S \ {g}) = (ofFinset S).clear g := by
  fin_cases g <;> simp [ofFinset, clear]

lemma get_ofFinset (S : Finset (Fin 8)) (g : Fin 8) :
    (ofFinset S).get g = decide (g ∈ S) := by
  fin_cases g <;> rfl

def violates (ag : Fin 3) (own : ℕ) (mj : Mask8) : Bool :=
  (mj.g0 && Nat.blt own (ammRank ag { mj with g0 := false })) ||
  (mj.g1 && Nat.blt own (ammRank ag { mj with g1 := false })) ||
  (mj.g2 && Nat.blt own (ammRank ag { mj with g2 := false })) ||
  (mj.g3 && Nat.blt own (ammRank ag { mj with g3 := false })) ||
  (mj.g4 && Nat.blt own (ammRank ag { mj with g4 := false })) ||
  (mj.g5 && Nat.blt own (ammRank ag { mj with g5 := false })) ||
  (mj.g6 && Nat.blt own (ammRank ag { mj with g6 := false })) ||
  (mj.g7 && Nat.blt own (ammRank ag { mj with g7 := false }))

lemma exists_violation_of_violates {ag : Fin 3} {own : ℕ} {S : Finset (Fin 8)}
    (hv : violates ag own (ofFinset S) = true) :
    ∃ g ∈ S, own < ammRank ag (ofFinset (S \ {g})) := by
  simp only [violates, Bool.or_eq_true, Bool.and_eq_true, Nat.blt_eq] at hv
  rcases hv with (((((((h | h) | h) | h) | h) | h) | h) | h)
  · refine ⟨0, ?_, ?_⟩
    · simpa [ofFinset] using h.1
    · rw [ofFinset_sdiff_singleton]; exact h.2
  · refine ⟨1, ?_, ?_⟩
    · simpa [ofFinset] using h.1
    · rw [ofFinset_sdiff_singleton]; exact h.2
  · refine ⟨2, ?_, ?_⟩
    · simpa [ofFinset] using h.1
    · rw [ofFinset_sdiff_singleton]; exact h.2
  · refine ⟨3, ?_, ?_⟩
    · simpa [ofFinset] using h.1
    · rw [ofFinset_sdiff_singleton]; exact h.2
  · refine ⟨4, ?_, ?_⟩
    · simpa [ofFinset] using h.1
    · rw [ofFinset_sdiff_singleton]; exact h.2
  · refine ⟨5, ?_, ?_⟩
    · simpa [ofFinset] using h.1
    · rw [ofFinset_sdiff_singleton]; exact h.2
  · refine ⟨6, ?_, ?_⟩
    · simpa [ofFinset] using h.1
    · rw [ofFinset_sdiff_singleton]; exact h.2
  · refine ⟨7, ?_, ?_⟩
    · simpa [ofFinset] using h.1
    · rw [ofFinset_sdiff_singleton]; exact h.2

def allocViol (m0 m1 m2 : Mask8) : Bool :=
  let v0 := ammRank 0 m0
  let v1 := ammRank 1 m1
  let v2 := ammRank 2 m2
  violates 0 v0 m1 || violates 0 v0 m2 ||
  violates 1 v1 m0 || violates 1 v1 m2 ||
  violates 2 v2 m0 || violates 2 v2 m1

def checkTree (d : Nat) (m0 m1 m2 : Mask8) : Bool :=
  match d with
  | 0 => allocViol m0 m1 m2
  | d' + 1 =>
    checkTree d' (m0.set d') m1 m2 &&
    checkTree d' m0 (m1.set d') m2 &&
    checkTree d' m0 m1 (m2.set d')

/-- Pure Lean 4 kernel reduction (`rfl`) verifying that every 3-partition
of the 8 goods violates `EFX` under `ammRank`. -/
theorem checkTree_eight_eq_true : checkTree 8 empty empty empty = true := rfl

/-- Mask accumulated after assigning goods `d, d+1, ..., 7` according to `o : Fin 8 → Fin 3`. -/
def maskFrom (o : Fin 8 → Fin 3) (i : Fin 3) (d : Nat) : Mask8 :=
  ⟨decide (d ≤ 0 ∧ o 0 = i), decide (d ≤ 1 ∧ o 1 = i),
   decide (d ≤ 2 ∧ o 2 = i), decide (d ≤ 3 ∧ o 3 = i),
   decide (d ≤ 4 ∧ o 4 = i), decide (d ≤ 5 ∧ o 5 = i),
   decide (d ≤ 6 ∧ o 6 = i), decide (d ≤ 7 ∧ o 7 = i)⟩

lemma maskFrom_eight (o : Fin 8 → Fin 3) (i : Fin 3) : maskFrom o i 8 = empty := by
  simp [maskFrom, empty]

lemma maskFrom_zero (o : Fin 8 → Fin 3) (i : Fin 3) :
    maskFrom o i 0 = ofFinset ((PartialAlloc.ofOwner o).bundle i) := by
  simp [maskFrom, ofFinset]

lemma maskFrom_step_self (o : Fin 8 → Fin 3) (i : Fin 3) {d : Nat} (hd : d < 8)
    (ho : o ⟨d, hd⟩ = i) :
    (maskFrom o i (d + 1)).set d = maskFrom o i d := by
  have hd8 : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 := by omega
  rcases hd8 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  · simp [maskFrom, set]
    exact ho

lemma maskFrom_step_ne (o : Fin 8 → Fin 3) {i : Fin 3} {d : Nat} (hd : d < 8)
    (ho : o ⟨d, hd⟩ ≠ i) :
    maskFrom o i (d + 1) = maskFrom o i d := by
  have hd8 : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 := by omega
  rcases hd8 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  · simp [maskFrom]
    exact ho

lemma checkTree_implies_allocViol (o : Fin 8 → Fin 3) :
    ∀ d ≤ 8,
      checkTree d (maskFrom o 0 d) (maskFrom o 1 d) (maskFrom o 2 d) = true →
      allocViol (maskFrom o 0 0) (maskFrom o 1 0) (maskFrom o 2 0) = true := by
  intro d hd
  induction d with
  | zero =>
    intro h
    exact h
  | succ d' ih =>
    intro htree
    have hd' : d' < 8 := by omega
    simp only [checkTree, Bool.and_eq_true] at htree
    rcases htree with ⟨⟨hb0, hb1⟩, hb2⟩
    generalize hval : o ⟨d', hd'⟩ = c
    fin_cases c
    · rw [maskFrom_step_self o 0 hd' hval,
          maskFrom_step_ne o hd' (by rw [hval]; decide),
          maskFrom_step_ne o hd' (by rw [hval]; decide)] at hb0
      exact ih (by omega) hb0
    · rw [maskFrom_step_ne o hd' (by rw [hval]; decide),
          maskFrom_step_self o 1 hd' hval,
          maskFrom_step_ne o hd' (by rw [hval]; decide)] at hb1
      exact ih (by omega) hb1
    · rw [maskFrom_step_ne o hd' (by rw [hval]; decide),
          maskFrom_step_ne o hd' (by rw [hval]; decide),
          maskFrom_step_self o 2 hd' hval] at hb2
      exact ih (by omega) hb2

theorem allocViol_ofOwner_eq_true (o : Fin 8 → Fin 3) :
    allocViol
      (ofFinset ((PartialAlloc.ofOwner o).bundle 0))
      (ofFinset ((PartialAlloc.ofOwner o).bundle 1))
      (ofFinset ((PartialAlloc.ofOwner o).bundle 2)) = true := by
  rw [← maskFrom_zero o 0, ← maskFrom_zero o 1, ← maskFrom_zero o 2]
  apply checkTree_implies_allocViol o 8 le_rfl
  rw [maskFrom_eight, maskFrom_eight, maskFrom_eight]
  exact checkTree_eight_eq_true

end Mask8

/-- Canonical owner map extracted from a complete 3-agent allocation. -/
def ownerFin3 {γ : Type*} [DecidableEq γ] (A : PartialAlloc (Fin 3) γ) (g : γ) : Fin 3 :=
  if g ∈ A.bundle 0 then 0 else if g ∈ A.bundle 1 then 1 else 2

lemma eq_ofOwner_fin3 {γ : Type*} [Fintype γ] [DecidableEq γ]
    {A : PartialAlloc (Fin 3) γ} (hA : A.IsComplete) :
    A = PartialAlloc.ofOwner (ownerFin3 A) := by
  ext i g
  rw [PartialAlloc.mem_bundle_ofOwner]
  match i with
  | 0 =>
    simp only [ownerFin3]
    constructor
    · intro hg0
      simp [hg0]
    · intro hif
      by_cases hg0 : g ∈ A.bundle 0
      · exact hg0
      · by_cases hg1 : g ∈ A.bundle 1 <;> simp [hg0, hg1] at hif
  | 1 =>
    simp only [ownerFin3]
    constructor
    · intro hg1
      have hg0 : g ∉ A.bundle 0 :=
        Finset.disjoint_left.mp (A.pairwise_disjoint (by decide : (1 : Fin 3) ≠ 0)) hg1
      simp [hg0, hg1]
    · intro hif
      by_cases hg0 : g ∈ A.bundle 0
      · simp [hg0] at hif
      · by_cases hg1 : g ∈ A.bundle 1
        · exact hg1
        · simp [hg0, hg1] at hif
  | 2 =>
    simp only [ownerFin3]
    constructor
    · intro hg2
      have hg0 : g ∉ A.bundle 0 :=
        Finset.disjoint_left.mp (A.pairwise_disjoint (by decide : (2 : Fin 3) ≠ 0)) hg2
      have hg1 : g ∉ A.bundle 1 :=
        Finset.disjoint_left.mp (A.pairwise_disjoint (by decide : (2 : Fin 3) ≠ 1)) hg2
      simp [hg0, hg1]
    · intro hif
      by_cases hg0 : g ∈ A.bundle 0
      · simp [hg0] at hif
      · by_cases hg1 : g ∈ A.bundle 1
        · simp [hg0, hg1] at hif
        · obtain ⟨j, hj⟩ := (A.isComplete_iff).mp hA g
          match j with
          | 0 => exact absurd hj hg0
          | 1 => exact absurd hj hg1
          | 2 => exact hj

/-- The integer-valued 3-agent, 8-good monotone valuation `ammRankNat i S ∈ {0..7}`. -/
def ammRankNat (i : Fin 3) (S : Finset (Fin 8)) : ℕ :=
  Mask8.ammRank i (Mask8.ofFinset S)

/-- Rational-valued version of `ammRankNat`. -/
def ammRankVal (i : Fin 3) (S : Finset (Fin 8)) : ℚ :=
  (ammRankNat i S : ℚ)

lemma ammRankNat_empty (i : Fin 3) : ammRankNat i ∅ = 0 := by
  fin_cases i <;> rfl

lemma ammRankNat_mono (i : Fin 3) {S T : Finset (Fin 8)} (h : S ⊆ T) :
    ammRankNat i S ≤ ammRankNat i T :=
  Mask8.ammRank_mono i (Mask8.sub_ofFinset h)

lemma ammRankNat_le_seven (i : Fin 3) (S : Finset (Fin 8)) : ammRankNat i S ≤ 7 :=
  Mask8.ammRank_le_seven i _

lemma ammRankNat_singleton (i : Fin 3) (g : Fin 8) : ammRankNat i {g} = 1 := by
  fin_cases i <;> fin_cases g <;> rfl

/-- Every complete allocation of the 8 goods to 3 agents violates `EFX` on `ammRankNat`. -/
theorem exists_ammRankNat_violation {A : PartialAlloc (Fin 3) (Fin 8)} (hA : A.IsComplete) :
    ∃ (i j : Fin 3) (g : Fin 8), g ∈ A.bundle j ∧
      ammRankNat i (A.bundle i) < ammRankNat i (A.bundle j \ {g}) := by
  rw [eq_ofOwner_fin3 hA]
  set o := ownerFin3 A
  have hv := Mask8.allocViol_ofOwner_eq_true o
  simp only [Mask8.allocViol, Bool.or_eq_true] at hv
  rcases hv with (((((h | h) | h) | h) | h) | h)
  · obtain ⟨g, hg, hlt⟩ := Mask8.exists_violation_of_violates h; exact ⟨0, 1, g, hg, hlt⟩
  · obtain ⟨g, hg, hlt⟩ := Mask8.exists_violation_of_violates h; exact ⟨0, 2, g, hg, hlt⟩
  · obtain ⟨g, hg, hlt⟩ := Mask8.exists_violation_of_violates h; exact ⟨1, 0, g, hg, hlt⟩
  · obtain ⟨g, hg, hlt⟩ := Mask8.exists_violation_of_violates h; exact ⟨1, 2, g, hg, hlt⟩
  · obtain ⟨g, hg, hlt⟩ := Mask8.exists_violation_of_violates h; exact ⟨2, 0, g, hg, hlt⟩
  · obtain ⟨g, hg, hlt⟩ := Mask8.exists_violation_of_violates h; exact ⟨2, 1, g, hg, hlt⟩

/-- Strictified integer rank `9 * ammRankNat i S + S.card ∈ {0..71}`: strictly increasing under
strict subset inclusion and preserving every strict comparison of `ammRankNat`. -/
def ammStrictRank (i : Fin 3) (S : Finset (Fin 8)) : ℕ :=
  9 * ammRankNat i S + S.card

lemma ammStrictRank_empty (i : Fin 3) : ammStrictRank i ∅ = 0 := by
  simp [ammStrictRank, ammRankNat_empty]

lemma ammStrictRank_le_72 (i : Fin 3) (S : Finset (Fin 8)) : ammStrictRank i S ≤ 72 := by
  have h1 := ammRankNat_le_seven i S
  have h2 : S.card ≤ 8 := le_trans (Finset.card_le_univ S) (by decide)
  unfold ammStrictRank
  omega

lemma ammStrictRank_strictMono (i : Fin 3) {S T : Finset (Fin 8)} (hST : S ⊂ T) :
    ammStrictRank i S < ammStrictRank i T := by
  have h1 := ammRankNat_mono i hST.subset
  have h2 := Finset.card_lt_card hST
  unfold ammStrictRank
  omega

lemma ammStrictRank_lt_of_ammRankNat_lt {i : Fin 3} {S T : Finset (Fin 8)}
    (hlt : ammRankNat i S < ammRankNat i T) :
    ammStrictRank i S < ammStrictRank i T := by
  have hcard : S.card ≤ 8 := le_trans (Finset.card_le_univ S) (by decide)
  unfold ammStrictRank
  omega

/-- **Akrami–Mackenzie–Mehlhorn Submodular Counterexample Valuation (`n = 3, m = 8`)**:
`ammSubmodVal i S = 2^72 - 2^(72 - (9 * ammRankNat i S + S.card))`. -/
def ammSubmodVal : Fin 3 → Finset (Fin 8) → ℚ :=
  expSubmodLift 72 ammStrictRank

theorem normalizedVal_ammSubmodVal : NormalizedVal ammSubmodVal :=
  normalizedVal_expSubmodLift 72 ammStrictRank_empty

theorem strictMonotoneVal_ammSubmodVal : StrictSubsetMonoVal ammSubmodVal :=
  strictMonotoneVal_expSubmodLift 72 ammStrictRank_le_72 ammStrictRank_strictMono

theorem monotoneVal_ammSubmodVal : MonotoneVal ammSubmodVal :=
  strictMonotoneVal_ammSubmodVal.monotoneVal

theorem submodularVal_ammSubmodVal : SubmodularVal ammSubmodVal :=
  submodularVal_expSubmodLift 72 ammStrictRank_le_72 ammStrictRank_strictMono

theorem subadditiveVal_ammSubmodVal : SubadditiveVal ammSubmodVal :=
  submodularVal_ammSubmodVal.toSubadditiveVal normalizedVal_ammSubmodVal monotoneVal_ammSubmodVal

/-- Explicit witness that `ammSubmodVal` is **not** cancelable (consistent with Chaudhury–Garg–
Mehlhorn / Berger et al. proving `EFX0` existence for 3 cancelable agents!):
for agent `0`, `S = {0, 6}` (`Ax`, rank `4`) and `T = {2, 7}` (`By`, rank `3`) satisfy
`v₀(T) < v₀(S)`, yet adding `g = 4` (`C₁`) yields `insert 4 S = {0, 4, 6}` (still rank `4`, card `3`)
and `insert 4 T = {2, 4, 7}` (`BCy`, rank `5`, card `3`), reversing the strict preference! -/
theorem not_cancelableVal_ammSubmodVal : ¬ CancelableVal ammSubmodVal := by
  intro hcan
  let S : Finset (Fin 8) := {0, 6}
  let T : Finset (Fin 8) := {2, 7}
  have hgS : (4 : Fin 8) ∉ S := by decide
  have hgT : (4 : Fin 8) ∉ T := by decide
  have hins : ammSubmodVal 0 (insert 4 S) < ammSubmodVal 0 (insert 4 T) := by
    rw [ammSubmodVal, expSubmodLift_lt_iff 72 ammStrictRank_le_72]
    decide
  have hrev := hcan 0 S T 4 hgS hgT hins
  have hnot : ¬ ammSubmodVal 0 S < ammSubmodVal 0 T := by
    rw [ammSubmodVal, expSubmodLift_lt_iff 72 ammStrictRank_le_72]
    decide
  exact hnot hrev

/-- **Landmark Theorem (Akrami–Mackenzie–Mehlhorn et al. 2026)**:
There exist 3-agent, 8-good normalized, strictly monotone, submodular, and subadditive valuations
admitting **no** complete `IsEFX` (nor `IsEFX0`) allocation. -/
theorem ammSubmodVal_no_complete_isEFX :
    ∀ A : PartialAlloc (Fin 3) (Fin 8), A.IsComplete → ¬ IsEFX ammSubmodVal A := by
  intro A hA hefx
  have hefx0 : IsEFX0 ammSubmodVal A :=
    (isEFX0_iff_isEFX_of_strictMonotone strictMonotoneVal_ammSubmodVal A).mpr hefx
  obtain ⟨i, j, g, hg, hlt⟩ := exists_ammRankNat_violation hA
  have hstrict_lt : ammStrictRank i (A.bundle i) < ammStrictRank i (A.bundle j \ {g}) :=
    ammStrictRank_lt_of_ammRankNat_lt hlt
  have hval_lt : ammSubmodVal i (A.bundle i) < ammSubmodVal i (A.bundle j \ {g}) :=
    (expSubmodLift_lt_iff 72 ammStrictRank_le_72).mpr hstrict_lt
  exact not_le_of_gt hval_lt (hefx0 i j g hg)

theorem ammSubmodVal_no_complete_isEFX0 :
    ∀ A : PartialAlloc (Fin 3) (Fin 8), A.IsComplete → ¬ IsEFX0 ammSubmodVal A :=
  fun A hA h => ammSubmodVal_no_complete_isEFX A hA h.toIsEFX

/-! ### Quantitative Subadditive Approximation Barrier (`α > 891 / 1000`) -/

/-- Exact rational geometric realization of `ammRankNat` in `[1/2, 1]` using `η = 891 / 1000`
(`η^6 = 500267978246531441 / 1000000000000000000 > 1/2`), establishing an unconditional rational
inapproximability barrier for normalized monotone subadditive `α`-`EFX0`. -/
def ammSubaddApproxVal (i : Fin 3) (S : Finset (Fin 8)) : ℚ :=
  if S = ∅ then 0 else ((891 : ℚ) / 1000) ^ (7 - ammRankNat i S)

lemma normalizedVal_ammSubaddApproxVal : NormalizedVal ammSubaddApproxVal := by
  intro i
  simp [ammSubaddApproxVal]

lemma ammSubaddApproxVal_ge_half {i : Fin 3} {S : Finset (Fin 8)} (hS : S.Nonempty) :
    (1 : ℚ) / 2 ≤ ammSubaddApproxVal i S := by
  obtain ⟨g, hg⟩ := hS
  have hne : S ≠ ∅ := Finset.nonempty_iff_ne_empty.mp ⟨g, hg⟩
  have hge1 : 1 ≤ ammRankNat i S := by
    have hsub : ({g} : Finset (Fin 8)) ⊆ S := Finset.singleton_subset_iff.mpr hg
    simpa [ammRankNat_singleton] using ammRankNat_mono i hsub
  have hexp : 7 - ammRankNat i S ≤ 6 := by omega
  have hpow : ((891 : ℚ) / 1000) ^ 6 ≤ ((891 : ℚ) / 1000) ^ (7 - ammRankNat i S) :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hexp
  have hhalf : (1 : ℚ) / 2 ≤ ((891 : ℚ) / 1000) ^ 6 := by norm_num
  simpa [ammSubaddApproxVal, hne] using le_trans hhalf hpow

lemma ammSubaddApproxVal_le_one (i : Fin 3) (S : Finset (Fin 8)) :
    ammSubaddApproxVal i S ≤ 1 := by
  unfold ammSubaddApproxVal
  split_ifs
  · norm_num
  · exact pow_le_one₀ (by norm_num) (by norm_num)

theorem monotoneVal_ammSubaddApproxVal : MonotoneVal ammSubaddApproxVal := by
  intro i S T hST
  by_cases hS : S = ∅
  · subst hS
    simp only [ammSubaddApproxVal, ↓reduceIte]
    split_ifs
    · exact le_rfl
    · positivity
  · have hT : T ≠ ∅ := fun h => hS (Finset.subset_empty.mp (h ▸ hST))
    simp only [ammSubaddApproxVal, hS, hT, ↓reduceIte]
    have hle := ammRankNat_mono i hST
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)

theorem subadditiveVal_ammSubaddApproxVal : SubadditiveVal ammSubaddApproxVal := by
  intro i S T
  by_cases hS : S = ∅
  · subst hS; simp [normalizedVal_ammSubaddApproxVal i]
  · by_cases hT : T = ∅
    · subst hT; simp [normalizedVal_ammSubaddApproxVal i]
    · have hhalfS := ammSubaddApproxVal_ge_half (i := i) (Finset.nonempty_iff_ne_empty.mpr hS)
      have hhalfT := ammSubaddApproxVal_ge_half (i := i) (Finset.nonempty_iff_ne_empty.mpr hT)
      have hle1 := ammSubaddApproxVal_le_one i (S ∪ T)
      linarith

/-- **Subadditive Approximate `EFX` Barrier**:
No complete allocation is `α`-`EFX0` for `ammSubaddApproxVal` for any `α > 891 / 1000`. -/
theorem ammSubaddApproxVal_no_complete_isAlphaEFX0 {α : ℚ} (hα : (891 : ℚ) / 1000 < α) :
    ∀ A : PartialAlloc (Fin 3) (Fin 8), A.IsComplete →
      ¬ IsAlphaEFX0 ammSubaddApproxVal α A := by
  intro A hA hefx
  obtain ⟨i, j, g, hg, hlt⟩ := exists_ammRankNat_violation hA
  have hrem_pos : 1 ≤ ammRankNat i (A.bundle j \ {g}) := by omega
  have hrem_ne : A.bundle j \ {g} ≠ ∅ := by
    intro hemp
    rw [hemp, ammRankNat_empty] at hrem_pos
    omega
  have hrem_val_pos : 0 < ammSubaddApproxVal i (A.bundle j \ {g}) := by
    simp only [ammSubaddApproxVal, hrem_ne, ↓reduceIte]
    positivity
  have hle := hefx i j g hg
  by_cases hown : A.bundle i = ∅
  · have hown0 : ammSubaddApproxVal i (A.bundle i) = 0 := by simp [ammSubaddApproxVal, hown]
    rw [hown0] at hle
    have hmul_pos : 0 < α * ammSubaddApproxVal i (A.bundle j \ {g}) :=
      mul_pos (lt_trans (by norm_num) hα) hrem_val_pos
    linarith
  · have hr7 := ammRankNat_le_seven i (A.bundle j \ {g})
    have hexp_ge : 7 - ammRankNat i (A.bundle j \ {g}) + 1 ≤ 7 - ammRankNat i (A.bundle i) := by
      omega
    have hown_le :
        ammSubaddApproxVal i (A.bundle i) ≤
          ((891 : ℚ) / 1000) * ammSubaddApproxVal i (A.bundle j \ {g}) := by
      simp only [ammSubaddApproxVal, hown, hrem_ne, ↓reduceIte]
      have hpow :
          ((891 : ℚ) / 1000) ^ (7 - ammRankNat i (A.bundle i)) ≤
            ((891 : ℚ) / 1000) ^ (7 - ammRankNat i (A.bundle j \ {g}) + 1) :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) hexp_ge
      simpa [pow_succ, mul_comm] using hpow
    have hstrict_mul :
        ((891 : ℚ) / 1000) * ammSubaddApproxVal i (A.bundle j \ {g}) <
          α * ammSubaddApproxVal i (A.bundle j \ {g}) :=
      mul_lt_mul_of_pos_right hα hrem_val_pos
    linarith

/-! ### Padding Extension to All `n ≥ 3` and `m ≥ n + 5` (Lemma 3.4 of `arXiv:2604.18216`) -/

/-- Irreducible high-value item weight `2^73` for the padding construction, completely preventing
kernel `whnf` from unfolding 73-bit rational powers inside `linarith` or `simp`. -/
irreducible_def ammHighWeight : ℚ := (2 : ℚ) ^ 73

private lemma ammHighWeight_pos : (0 : ℚ) < ammHighWeight := by
  rw [ammHighWeight_def]
  positivity

private lemma ammHighWeight_nonneg : (0 : ℚ) ≤ ammHighWeight :=
  le_of_lt ammHighWeight_pos

private lemma pow72_lt_ammHighWeight : (2 : ℚ) ^ 72 < ammHighWeight := by
  rw [ammHighWeight_def]
  exact pow_lt_pow_right₀ (by norm_num : (1 : ℚ) < 2) (by omega)

/-- Extended valuation profile on `Fin n` agents and `Fin m` goods (`n ≥ 3`, `m ≥ n + 5`):
- Goods `0..7` are the base 8 goods `G`; goods `8..(8 + (n - 3) - 1)` are `k = n - 3` high-value
  goods `H` of weight `L = 2^73` for copies of agent `2`; goods `≥ n + 5` are zero-value dummy goods.
- Agents `0, 1` mimic base agents `0, 1` on `G`; agents `≥ 2` (`k + 1` copies) mimic base agent `2`
  on `G` plus `L * |S ∩ H|`. -/
def ammExtendedVal (n m : ℕ) (i : Fin n) (S : Finset (Fin m)) : ℚ :=
  let baseS : Finset (Fin 8) :=
    Finset.univ.filter (fun g : Fin 8 => ∃ h : g.1 < m, (⟨g.1, h⟩ : Fin m) ∈ S)
  let highS : Finset (Fin m) :=
    S.filter (fun g : Fin m => 8 ≤ g.1 ∧ g.1 < n + 5)
  if i.1 = 0 then ammSubmodVal 0 baseS
  else if i.1 = 1 then ammSubmodVal 1 baseS
  else ammHighWeight * (highS.card : ℚ) + ammSubmodVal 2 baseS

lemma normalizedVal_ammExtendedVal (n m : ℕ) : NormalizedVal (ammExtendedVal n m) := by
  intro i
  have hbase : (Finset.univ.filter (fun g : Fin 8 =>
      ∃ h : g.1 < m, (⟨g.1, h⟩ : Fin m) ∈ (∅ : Finset (Fin m)))) = ∅ := by
    ext g; simp
  simp only [ammExtendedVal, hbase, Finset.filter_empty, Finset.card_empty, Nat.cast_zero,
    mul_zero, zero_add]
  split_ifs <;> exact normalizedVal_ammSubmodVal _

lemma monotoneVal_ammExtendedVal (n m : ℕ) : MonotoneVal (ammExtendedVal n m) := by
  intro i S T hST
  have hbase :
      (Finset.univ.filter (fun g : Fin 8 => ∃ h : g.1 < m, (⟨g.1, h⟩ : Fin m) ∈ S)) ⊆
      (Finset.univ.filter (fun g : Fin 8 => ∃ h : g.1 < m, (⟨g.1, h⟩ : Fin m) ∈ T)) := by
    intro g hg
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
    obtain ⟨hgm, hgS⟩ := hg
    exact ⟨hgm, hST hgS⟩
  have hhigh :
      (S.filter (fun g : Fin m => 8 ≤ g.1 ∧ g.1 < n + 5)).card ≤
      (T.filter (fun g : Fin m => 8 ≤ g.1 ∧ g.1 < n + 5)).card :=
    Finset.card_le_card (Finset.filter_subset_filter _ hST)
  unfold ammExtendedVal
  split_ifs
  · exact monotoneVal_ammSubmodVal 0 hbase
  · exact monotoneVal_ammSubmodVal 1 hbase
  · apply add_le_add
    · exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hhigh) ammHighWeight_nonneg
    · exact monotoneVal_ammSubmodVal 2 hbase

theorem submodularVal_ammExtendedVal (n m : ℕ) : SubmodularVal (ammExtendedVal n m) := by
  intro i S T x hST hxT
  let proj : Finset (Fin m) → Finset (Fin 8) := fun U =>
    Finset.univ.filter (fun g : Fin 8 => ∃ h : g.1 < m, (⟨g.1, h⟩ : Fin m) ∈ U)
  have hproj_sub : proj S ⊆ proj T := by
    intro g hg
    simp only [proj, Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
    exact ⟨hg.1, hST hg.2⟩
  have hbase_dim : ∀ c : Fin 3,
      ammSubmodVal c (proj (insert x T)) - ammSubmodVal c (proj T) ≤
        ammSubmodVal c (proj (insert x S)) - ammSubmodVal c (proj S) := by
    intro c
    by_cases hlt8 : x.1 < 8
    · let gx : Fin 8 := ⟨x.1, hlt8⟩
      have hgxT : gx ∉ proj T := by
        simp [proj, gx, hxT]
      have hinsU : ∀ U : Finset (Fin m), proj (insert x U) = insert gx (proj U) := by
        intro U
        ext g
        simp only [proj, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        constructor
        · rintro ⟨hgm, hEq | hgU⟩
          · left
            apply Fin.ext
            simpa [gx] using congrArg Fin.val hEq
          · exact Or.inr ⟨hgm, hgU⟩
        · rintro (rfl | ⟨hgm, hgU⟩)
          · exact ⟨ x.2, Or.inl rfl ⟩
          · exact ⟨hgm, Or.inr hgU⟩
      rw [hinsU T, hinsU S]
      exact submodularVal_ammSubmodVal c gx hproj_sub hgxT
    · have hsame : ∀ U : Finset (Fin m), proj (insert x U) = proj U := by
        intro U
        ext g
        simp only [proj, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        constructor
        · rintro ⟨hgm, hEq | hgU⟩
          · exfalso
            have := congrArg Fin.val hEq
            dsimp at this
            omega
          · exact ⟨hgm, hgU⟩
        · rintro ⟨hgm, hgU⟩
          exact ⟨hgm, Or.inr hgU⟩
      rw [hsame T, hsame S, sub_self, sub_self]
  have hxS : x ∉ S := fun h => hxT (hST h)
  unfold ammExtendedVal
  change (if i.1 = 0 then _ else _) - (if i.1 = 0 then _ else _) ≤
         (if i.1 = 0 then _ else _) - (if i.1 = 0 then _ else _)
  by_cases hi0 : i.1 = 0
  · simp only [hi0, ↓reduceIte]; exact hbase_dim 0
  · by_cases hi1 : i.1 = 1
    · simp only [hi1, ↓reduceIte]; exact hbase_dim 1
    · simp only [hi0, hi1, ↓reduceIte]
      have hlin :
          (ammHighWeight * (((insert x T).filter (fun g : Fin m => 8 ≤ g.1 ∧ g.1 < n + 5)).card : ℚ)) -
            (ammHighWeight * ((T.filter (fun g : Fin m => 8 ≤ g.1 ∧ g.1 < n + 5)).card : ℚ)) =
          (ammHighWeight * (((insert x S).filter (fun g : Fin m => 8 ≤ g.1 ∧ g.1 < n + 5)).card : ℚ)) -
            (ammHighWeight * ((S.filter (fun g : Fin m => 8 ≤ g.1 ∧ g.1 < n + 5)).card : ℚ)) := by
        by_cases hp : 8 ≤ x.1 ∧ x.1 < n + 5
        · have hxTf : x ∉ T.filter (fun g : Fin m => 8 ≤ g.1 ∧ g.1 < n + 5) :=
            fun h => hxT (Finset.mem_filter.mp h).1
          have hxSf : x ∉ S.filter (fun g : Fin m => 8 ≤ g.1 ∧ g.1 < n + 5) :=
            fun h => hxS (Finset.mem_filter.mp h).1
          have hinsT : (insert x T).filter (fun g : Fin m => 8 ≤ g.1 ∧ g.1 < n + 5) =
              insert x (T.filter (fun g : Fin m => 8 ≤ g.1 ∧ g.1 < n + 5)) := by
            simp [Finset.filter_insert, hp]
          have hinsS : (insert x S).filter (fun g : Fin m => 8 ≤ g.1 ∧ g.1 < n + 5) =
              insert x (S.filter (fun g : Fin m => 8 ≤ g.1 ∧ g.1 < n + 5)) := by
            simp [Finset.filter_insert, hp]
          rw [hinsT, hinsS, Finset.card_insert_of_notMem hxTf, Finset.card_insert_of_notMem hxSf]
          push_cast
          ring
        · have hinsT : (insert x T).filter (fun g : Fin m => 8 ≤ g.1 ∧ g.1 < n + 5) =
              T.filter (fun g : Fin m => 8 ≤ g.1 ∧ g.1 < n + 5) := by
            rw [Finset.filter_insert]; simp only [hp, ↓reduceIte]
          have hinsS : (insert x S).filter (fun g : Fin m => 8 ≤ g.1 ∧ g.1 < n + 5) =
              S.filter (fun g : Fin m => 8 ≤ g.1 ∧ g.1 < n + 5) := by
            rw [Finset.filter_insert]; simp only [hp, ↓reduceIte]
          rw [hinsT, hinsS, sub_self, sub_self]
      have hd2 := hbase_dim 2
      linarith

theorem subadditiveVal_ammExtendedVal (n m : ℕ) : SubadditiveVal (ammExtendedVal n m) :=
  (submodularVal_ammExtendedVal n m).toSubadditiveVal
    (normalizedVal_ammExtendedVal n m) (monotoneVal_ammExtendedVal n m)

/-- **General `n ≥ 3, m ≥ n + 5` Submodular & Subadditive Non-Existence Theorem**
(Akrami–Mackenzie et al. 2026):
For every `n ≥ 3` and `m ≥ n + 5`, `ammExtendedVal n m` is normalized, monotone, submodular,
and subadditive, yet admits **no** complete `IsEFX0` allocation. -/
theorem ammExtendedVal_no_complete_isEFX0 {n m : ℕ} (hn : 3 ≤ n) (hm : n + 5 ≤ m) :
    ∀ A : PartialAlloc (Fin n) (Fin m), A.IsComplete → ¬ IsEFX0 (ammExtendedVal n m) A := by
  intro A hA hefx0
  -- High-value goods H = {8 .. n+4} (size n - 3)
  let H : Finset (Fin m) := Finset.univ.filter (fun g : Fin m => 8 ≤ g.1 ∧ g.1 < n + 5)
  -- Copy agents C = {2 .. n-1} (size n - 2)
  let C : Finset (Fin n) := Finset.univ.filter (fun i : Fin n => 2 ≤ i.1)
  have hH_card : H.card = n - 3 := by
    let fH : Fin (n - 3) → Fin m := fun k => ⟨8 + k.1, by omega⟩
    have hfH_inj : Function.Injective fH := fun a b h => Fin.ext (by
      have := congrArg Fin.val h; dsimp [fH] at this; omega)
    have hEq : H = Finset.univ.image fH := by
      ext g
      simp only [H, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · rintro ⟨h8, hlt⟩
        exact ⟨⟨g.1 - 8, by omega⟩, Fin.ext (by dsimp [fH]; omega)⟩
      · rintro ⟨k, rfl⟩
        have hk := k.2
        dsimp [fH]; omega
    rw [hEq, Finset.card_image_of_injective _ hfH_inj, Finset.card_univ, Fintype.card_fin]
  have hC_card : C.card = n - 2 := by
    let fC : Fin (n - 2) → Fin n := fun k => ⟨2 + k.1, by omega⟩
    have hfC_inj : Function.Injective fC := fun a b h => Fin.ext (by
      have := congrArg Fin.val h; dsimp [fC] at this; omega)
    have hEq : C = Finset.univ.image fC := by
      ext i
      simp only [C, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro h2
        have hi := i.2
        exact ⟨⟨i.1 - 2, by omega⟩, Fin.ext (by dsimp [fC]; omega)⟩
      · rintro ⟨k, rfl⟩
        dsimp [fC]; omega
    rw [hEq, Finset.card_image_of_injective _ hfC_inj, Finset.card_univ, Fintype.card_fin]
  -- Pigeonhole: since ∑_{i ∈ C} |A_i ∩ H| ≤ |H| = n - 3 < n - 2 = |C|, some c* ∈ C gets no good in H!
  have hsum_le : ∑ i ∈ C, (A.bundle i ∩ H).card ≤ H.card := by
    rw [← Finset.card_biUnion (fun i _ j _ hij =>
      (A.pairwise_disjoint hij).mono Finset.inter_subset_left Finset.inter_subset_left)]
    exact Finset.card_le_card (Finset.biUnion_subset.mpr (fun _ _ => Finset.inter_subset_right))
  have hex_cstar : ∃ cstar ∈ C, (A.bundle cstar ∩ H).card = 0 := by
    by_contra hall
    push Not at hall
    have hge : C.card ≤ ∑ i ∈ C, (A.bundle i ∩ H).card := by
      have h1 : ∀ i ∈ C, 1 ≤ (A.bundle i ∩ H).card := fun i hi => Nat.pos_of_ne_zero (hall i hi)
      simpa using Finset.sum_le_sum h1
    omega
  obtain ⟨cstar, hcstar_mem, hcstar_zero⟩ := hex_cstar
  have hcstar_ge2 : 2 ≤ cstar.1 := (Finset.mem_filter.mp hcstar_mem).2
  have hcstar_high_empty :
      (A.bundle cstar).filter (fun g : Fin m => 8 ≤ g.1 ∧ g.1 < n + 5) = ∅ := by
    rw [← Finset.card_eq_zero]
    have hEq : (A.bundle cstar).filter (fun g : Fin m => 8 ≤ g.1 ∧ g.1 < n + 5) =
        A.bundle cstar ∩ H := by
      ext g; simp [H]
    rw [hEq, hcstar_zero]
  -- Upper bound on cstar's utility: strictly below 2^72 < 2^73
  have hcstar_lt_L : ammExtendedVal n m cstar (A.bundle cstar) < ammHighWeight := by
    have h0 : cstar.1 ≠ 0 := by omega
    have h1 : cstar.1 ≠ 1 := by omega
    simp only [ammExtendedVal, h0, h1, ↓reduceIte, hcstar_high_empty, Finset.card_empty,
      Nat.cast_zero, mul_zero, zero_add]
    let baseCstar : Finset (Fin 8) :=
      Finset.univ.filter (fun g : Fin 8 => ∃ h : g.1 < m, (⟨g.1, h⟩ : Fin m) ∈ A.bundle cstar)
    have hpos : (0 : ℚ) < (2 : ℚ) ^ (72 - ammStrictRank 2 baseCstar) := by positivity
    have hsub_lt : ammSubmodVal 2 baseCstar < (2 : ℚ) ^ 72 := by
      unfold ammSubmodVal expSubmodLift
      exact sub_lt_self ((2 : ℚ) ^ 72) hpos
    exact lt_trans hsub_lt pow72_lt_ammHighWeight
  -- Helper: any bundle owning some h ∈ H cannot contain any other good with non-dummy/any index!
  -- Specifically, if h ∈ A.bundle j ∩ H and g ∈ A.bundle j with g ≠ h, removing g leaves h in A.bundle j \ {g},
  -- giving cstar value ≥ 2^73 > cstar's own value!
  have hH_singleton_G : ∀ (j : Fin n) (h : Fin m), h ∈ H → h ∈ A.bundle j →
      ∀ g ∈ A.bundle j, g ≠ h → False := by
    intro j h hhH hhj g hgj hgh
    have hrem := hefx0 cstar j g hgj
    have hh_in_rem : h ∈ (A.bundle j \ {g}).filter (fun x : Fin m => 8 ≤ x.1 ∧ x.1 < n + 5) := by
      simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_singleton]
      exact ⟨⟨hhj, Ne.symm hgh⟩, (Finset.mem_filter.mp hhH).2⟩
    have hcard_pos :
        1 ≤ ((A.bundle j \ {g}).filter (fun x : Fin m => 8 ≤ x.1 ∧ x.1 < n + 5)).card :=
      Finset.card_pos.mpr ⟨h, hh_in_rem⟩
    have hc0 : cstar.1 ≠ 0 := by omega
    have hc1 : cstar.1 ≠ 1 := by omega
    have hrem_ge : ammHighWeight ≤ ammExtendedVal n m cstar (A.bundle j \ {g}) := by
      simp only [ammExtendedVal, hc0, hc1, ↓reduceIte]
      let baseRem : Finset (Fin 8) :=
        Finset.univ.filter (fun x : Fin 8 => ∃ hlt : x.1 < m, (⟨x.1, hlt⟩ : Fin m) ∈ A.bundle j \ {g})
      have hbase_nonneg : 0 ≤ ammSubmodVal 2 baseRem :=
        val_nonneg_of_normalized_monotone normalizedVal_ammSubmodVal monotoneVal_ammSubmodVal 2 baseRem
      have hmul : ammHighWeight * 1 ≤
          ammHighWeight * (((A.bundle j \ {g}).filter
            (fun x : Fin m => 8 ≤ x.1 ∧ x.1 < n + 5)).card : ℚ) :=
        mul_le_mul_of_nonneg_left (Nat.one_le_cast.mpr hcard_pos) ammHighWeight_nonneg
      linarith
    linarith
  -- Map each h ∈ H to its unique owner in Fin n; by hH_singleton_G, that owner holds {h} (hence NO base good in 0..7)!
  let ownerH : Fin m → Fin n := fun g => (PartialAlloc.exists_unique_owner_of_isComplete hA g).choose
  have hownerH_mem : ∀ g, g ∈ A.bundle (ownerH g) :=
    fun g => (PartialAlloc.exists_unique_owner_of_isComplete hA g).choose_spec.1
  -- Owners of distinct h1 ≠ h2 in H must be distinct!
  have hownerH_injOn : ∀ h1 ∈ H, ∀ h2 ∈ H, ownerH h1 = ownerH h2 → h1 = h2 := by
    intro h1 hh1 h2 hh2 heq
    by_contra hne
    exact hH_singleton_G (ownerH h1) h1 hh1 (hownerH_mem h1) h2 (heq ▸ hownerH_mem h2) (Ne.symm hne)
  let ownersH : Finset (Fin n) := H.image ownerH
  have hownersH_card : ownersH.card = n - 3 := by
    rw [Finset.card_image_of_injOn (fun h1 hh1 h2 hh2 => hownerH_injOn h1 hh1 h2 hh2), hH_card]
  have hcstar_not_ownersH : cstar ∉ ownersH := by
    intro hmem
    obtain ⟨h, hhH, heq⟩ := Finset.mem_image.mp hmem
    have hh_cstar : h ∈ A.bundle cstar := heq ▸ hownerH_mem h
    have hh_inter : h ∈ A.bundle cstar ∩ H := Finset.mem_inter.mpr ⟨hh_cstar, hhH⟩
    have hpos_card : 0 < (A.bundle cstar ∩ H).card := Finset.card_pos.mpr ⟨h, hh_inter⟩
    omega
  let remAgents : Finset (Fin n) := Finset.univ \ ownersH
  have hrem_card : remAgents.card = 3 := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hownersH_card]
    omega
  -- Every base good g < 8 lies in A.bundle j for some j ∈ remAgents
  let baseEmb : Fin 8 ↪ Fin m := ⟨fun g => ⟨g.1, by omega⟩, fun a b h =>
    Fin.ext (by have := congrArg Fin.val h; exact this)⟩
  let Gm : Finset (Fin m) := Finset.univ.map baseEmb
  have hGm_owner_rem : ∀ g : Fin 8, ownerH (baseEmb g) ∈ remAgents := by
    intro g
    rw [Finset.mem_sdiff]
    refine ⟨Finset.mem_univ _, ?_⟩
    intro hmem
    obtain ⟨h, hhH, heq⟩ := Finset.mem_image.mp hmem
    have hbg_ne_h : baseEmb g ≠ h := by
      intro hEq
      have hh8 := (Finset.mem_filter.mp hhH).2.1
      have hg8 : (baseEmb g).1 < 8 := g.2
      rw [hEq] at hg8
      omega
    exact hH_singleton_G (ownerH h) h hhH (hownerH_mem h) (baseEmb g)
      (heq ▸ hownerH_mem (baseEmb g)) hbg_ne_h
  -- Pigeonhole on 8 base goods across 3 agents in remAgents: some j* ∈ remAgents owns ≥ 2 base goods!
  have hex_two_base : ∃ jstar ∈ remAgents, 2 ≤ (A.bundle jstar ∩ Gm).card := by
    by_contra hall
    push Not at hall
    have hsum8 : Gm.card ≤ ∑ j ∈ remAgents, (A.bundle j ∩ Gm).card := by
      have hcov : Gm ⊆ remAgents.biUnion (fun j => A.bundle j ∩ Gm) := by
        intro x hx
        obtain ⟨g, _, rfl⟩ := Finset.mem_map.mp hx
        rw [Finset.mem_biUnion]
        exact ⟨ownerH (baseEmb g), hGm_owner_rem g,
          Finset.mem_inter.mpr ⟨hownerH_mem (baseEmb g), hx⟩⟩
      refine le_trans (Finset.card_le_card hcov) ?_
      exact Finset.card_biUnion_le
    have hle3 : ∑ j ∈ remAgents, (A.bundle j ∩ Gm).card ≤ remAgents.card := by
      have h1 : ∀ j ∈ remAgents, (A.bundle j ∩ Gm).card ≤ 1 := fun j hj => by
        have := hall j hj; omega
      simpa using Finset.sum_le_sum h1
    have hGm8 : Gm.card = 8 := by simp [Gm]
    omega
  obtain ⟨jstar, _, hjstar2⟩ := hex_two_base
  -- Show agents 0 and 1 must both belong to remAgents!
  have ha01_in_rem : ∀ a : Fin n, a.1 < 2 → a ∈ remAgents := by
    intro a ha2
    rw [Finset.mem_sdiff]
    refine ⟨Finset.mem_univ _, ?_⟩
    intro hmem
    obtain ⟨h, hhH, heq⟩ := Finset.mem_image.mp hmem
    have hha : h ∈ A.bundle a := heq ▸ hownerH_mem h
    -- Then A.bundle a = {h}, which has value 0 to agent a!
    have hbundle_eq : A.bundle a = {h} := by
      ext x
      simp only [Finset.mem_singleton]
      constructor
      · intro hxa
        by_contra hxh
        exact hH_singleton_G a h hhH hha x hxa hxh
      · rintro rfl; exact hha
    have hown_zero : ammExtendedVal n m a (A.bundle a) = 0 := by
      have hproj_empty :
          (Finset.univ.filter (fun g : Fin 8 => ∃ hlt : g.1 < m, (⟨g.1, hlt⟩ : Fin m) ∈ A.bundle a)) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro g hg
        simp only [hbundle_eq, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_singleton] at hg
        rcases hg with ⟨_, hEq⟩
        have hh8 := (Finset.mem_filter.mp hhH).2.1
        have := congrArg Fin.val hEq
        dsimp at this
        omega
      unfold ammExtendedVal
      by_cases ha0 : a.1 = 0
      · simp [ha0, hproj_empty, normalizedVal_ammSubmodVal 0]
      · have ha1 : a.1 = 1 := by omega
        simp [ha1, hproj_empty, normalizedVal_ammSubmodVal 1]
    -- Meanwhile jstar has ≥ 2 base goods g1 ≠ g2 in Gm!
    obtain ⟨x1, hx1, x2, hx2, hx12⟩ := Finset.one_lt_card.mp (by omega : 1 < (A.bundle jstar ∩ Gm).card)
    have hx1A : x1 ∈ A.bundle jstar := (Finset.mem_inter.mp hx1).1
    have hx2A : x2 ∈ A.bundle jstar := (Finset.mem_inter.mp hx2).1
    obtain ⟨g2, _, rfl⟩ := Finset.mem_map.mp (Finset.mem_inter.mp hx2).2
    have hefx_step := hefx0 a jstar x1 hx1A
    rw [hown_zero] at hefx_step
    -- Since baseEmb g2 ∈ A.bundle jstar \ {x1}, the projected base bundle of (A.bundle jstar \ {x1}) contains g2,
    -- hence is nonempty, so its ammSubmodVal is strictly positive!
    have hg2_in_proj :
        g2 ∈ Finset.univ.filter (fun g : Fin 8 =>
          ∃ hlt : g.1 < m, (⟨g.1, hlt⟩ : Fin m) ∈ A.bundle jstar \ {x1}) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff, Finset.mem_singleton]
      exact ⟨by omega, hx2A, Ne.symm hx12⟩
    have hpos_val : ∀ c : Fin 3,
        0 < ammSubmodVal c (Finset.univ.filter (fun g : Fin 8 =>
          ∃ hlt : g.1 < m, (⟨g.1, hlt⟩ : Fin m) ∈ A.bundle jstar \ {x1})) := by
      intro c
      rw [← normalizedVal_ammSubmodVal c]
      apply strictMonotoneVal_ammSubmodVal c
      rw [Finset.ssubset_iff_subset_ne]
      exact ⟨Finset.empty_subset _, Ne.symm (Finset.nonempty_iff_ne_empty.mp ⟨g2, hg2_in_proj⟩)⟩
    have hrem_pos : 0 < ammExtendedVal n m a (A.bundle jstar \ {x1}) := by
      unfold ammExtendedVal
      by_cases ha0 : a.1 = 0
      · simp only [ha0, ↓reduceIte]; exact hpos_val 0
      · have ha1 : a.1 = 1 := by omega
        simp only [ha1, ↓reduceIte]; exact hpos_val 1
    linarith
  -- Therefore remAgents is EXACTLY {⟨0,_⟩, ⟨1,_⟩, cstar}!
  let ag0 : Fin n := ⟨0, by omega⟩
  let ag1 : Fin n := ⟨1, by omega⟩
  let mapAg : Fin 3 → Fin n := ![ag0, ag1, cstar]
  have hmapAg_inj : Function.Injective mapAg := by
    intro x y hxy
    fin_cases x <;> fin_cases y <;> simp [mapAg, ag0, ag1] at hxy ⊢
    all_goals
      have := congrArg Fin.val hxy
      dsimp [ag0, ag1] at this
      omega
  have hrem_eq : remAgents = {ag0, ag1, cstar} := by
    symm
    apply Finset.eq_of_subset_of_card_le
    · intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl
      · exact ha01_in_rem ag0 (by dsimp [ag0]; omega)
      · exact ha01_in_rem ag1 (by dsimp [ag1]; omega)
      · exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hcstar_not_ownersH⟩
    · have hcard3 : ({ag0, ag1, cstar} : Finset (Fin n)).card = 3 := by
        have h01 : ag0 ≠ ag1 := by intro h; have := congrArg Fin.val h; dsimp [ag0, ag1] at this; omega
        have h0c : ag0 ≠ cstar := by intro h; have := congrArg Fin.val h; dsimp [ag0] at this; omega
        have h1c : ag1 ≠ cstar := by intro h; have := congrArg Fin.val h; dsimp [ag1] at this; omega
        simp [h01, h0c, h1c]
      omega
  -- Induce a complete allocation B : PartialAlloc (Fin 3) (Fin 8) on the base instance!
  let B : PartialAlloc (Fin 3) (Fin 8) :=
    { bundle := fun c => Finset.univ.filter (fun g : Fin 8 => baseEmb g ∈ A.bundle (mapAg c))
      pairwise_disjoint := fun c1 c2 hc12 => by
        dsimp only
        rw [Finset.disjoint_left]
        intro g hg1 hg2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg1 hg2
        exact Finset.disjoint_left.mp (A.pairwise_disjoint (fun h => hc12 (hmapAg_inj h))) hg1 hg2 }
  have hB_comp : B.IsComplete := by
    rw [PartialAlloc.isComplete_iff]
    intro g
    have hmem_rem := hGm_owner_rem g
    rw [hrem_eq] at hmem_rem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem_rem
    rcases hmem_rem with h0 | h1 | hc
    · exact ⟨0, by simp [B, mapAg, ← h0, hownerH_mem (baseEmb g)]⟩
    · exact ⟨1, by simp [B, mapAg, ← h1, hownerH_mem (baseEmb g)]⟩
    · exact ⟨2, by simp [B, mapAg, ← hc, hownerH_mem (baseEmb g)]⟩
  -- Moreover, B inherits IsEFX0 for ammSubmodVal, contradicting ammSubmodVal_no_complete_isEFX0!
  apply ammSubmodVal_no_complete_isEFX0 B hB_comp
  intro c1 c2 g hgB
  have hgA : baseEmb g ∈ A.bundle (mapAg c2) := (Finset.mem_filter.mp hgB).2
  have hstep := hefx0 (mapAg c1) (mapAg c2) (baseEmb g) hgA
  have hproj_own :
      (Finset.univ.filter (fun x : Fin 8 => ∃ hlt : x.1 < m, (⟨x.1, hlt⟩ : Fin m) ∈ A.bundle (mapAg c1))) =
        B.bundle c1 := by
    ext x
    simp only [B, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨_, hx⟩ => hx, fun hx => ⟨by omega, hx⟩⟩
  have hproj_rem :
      (Finset.univ.filter (fun x : Fin 8 =>
        ∃ hlt : x.1 < m, (⟨x.1, hlt⟩ : Fin m) ∈ A.bundle (mapAg c2) \ {baseEmb g})) =
        B.bundle c2 \ {g} := by
    ext x
    simp only [B, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff,
      Finset.mem_singleton]
    constructor
    · rintro ⟨_, hxA, hxne⟩
      refine ⟨hxA, fun hEq => hxne ?_⟩
      subst hEq; rfl
    · rintro ⟨hxA, hxne⟩
      exact ⟨by omega, hxA, fun hEq => hxne (baseEmb.injective hEq)⟩
  have hext_eq : ∀ (ag : Fin n) (U : Finset (Fin m)),
      ammExtendedVal n m ag U =
        let baseS := Finset.univ.filter (fun x : Fin 8 => ∃ hlt : x.1 < m, (⟨x.1, hlt⟩ : Fin m) ∈ U)
        let highS := U.filter (fun x : Fin m => 8 ≤ x.1 ∧ x.1 < n + 5)
        if ag.1 = 0 then ammSubmodVal 0 baseS
        else if ag.1 = 1 then ammSubmodVal 1 baseS
        else ammHighWeight * (highS.card : ℚ) + ammSubmodVal 2 baseS := fun _ _ => rfl
  rw [hext_eq (mapAg c1) (A.bundle (mapAg c2) \ {baseEmb g}),
      hext_eq (mapAg c1) (A.bundle (mapAg c1))] at hstep
  dsimp only at hstep
  rw [hproj_rem, hproj_own] at hstep
  match c1 with
  | 0 =>
    have h0 : (mapAg 0).1 = 0 := rfl
    simp only [h0, ↓reduceIte] at hstep
    exact hstep
  | 1 =>
    have h1 : (mapAg 1).1 = 1 := rfl
    simp only [h1, ↓reduceIte, Nat.one_ne_zero] at hstep
    exact hstep
  | 2 =>
    have hmap2 : mapAg 2 = cstar := rfl
    have hc0 : (mapAg 2).1 ≠ 0 := by rw [hmap2]; omega
    have hc1 : (mapAg 2).1 ≠ 1 := by rw [hmap2]; omega
    simp only [hc0, hc1, ↓reduceIte] at hstep
    rw [hmap2, hcstar_high_empty, Finset.card_empty, Nat.cast_zero, mul_zero, zero_add] at hstep
    have hpos : (0 : ℚ) ≤ ammHighWeight *
        (((A.bundle (mapAg c2) \ {baseEmb g}).filter
          (fun x : Fin m => 8 ≤ x.1 ∧ x.1 < n + 5)).card : ℚ) :=
      mul_nonneg ammHighWeight_nonneg (Nat.cast_nonneg _)
    linarith

end SubmodularNonExistence

/-! ## 5. Why IDO Reduction & Valuation Monotonicity Fail for `EFX` (Unlike `MMS`) -/

section IDOReductionBarrier

/-- Original 2-agent, 3-good profile with opposing rankings:
`v₀ = (4, 3, 1)` and `v₁ = (1, 3, 4)`. -/
def idoOrigVal : Fin 2 → Fin 3 → ℚ :=
  ![![4, 3, 1], ![1, 3, 4]]

/-- Canonical IDO-sorted profile obtained by sorting each agent's item values into decreasing order:
both agents have `(4, 3, 1)`. -/
def idoSortedVal : Fin 2 → Fin 3 → ℚ :=
  ![![4, 3, 1], ![4, 3, 1]]

/-- Agent `1`'s values in `idoOrigVal` are obtained from `idoSortedVal` via the item reversal
`swap 0 2`, so each agent has the exact same multiset of item values in both profiles. -/
theorem idoOrig_perm_idoSorted :
    ∃ τ : Fin 2 → Equiv.Perm (Fin 3),
      ∀ i g, idoOrigVal i g = idoSortedVal i (τ i g) := by
  refine ⟨![Equiv.refl (Fin 3), Equiv.swap 0 2], ?_⟩
  intro i g
  fin_cases i <;> fin_cases g <;> norm_num [idoOrigVal, idoSortedVal, Equiv.swap_apply_def]

/-- The canonical IDO Envy-Cycle Elimination allocation on `idoSortedVal`:
good `0` (`4`) goes to agent `0`, goods `1, 2` (`3, 1`) go to agent `1`. -/
def idoCanonicalAlloc : PartialAlloc (Fin 2) (Fin 3) :=
  PartialAlloc.ofOwner ![0, 1, 1]

/-- **Why IDO Reduction Fails for `EFX`**:
1. `idoCanonicalAlloc` is complete and `IsEFX0` (even exact `IsEF`) on `idoSortedVal`,
2. Yet `idoCanonicalAlloc` violates `IsEFX` on `idoOrigVal` (`v₀(X₁ \ {2}) = 3 ≤ 4`, wait: for
   agent `0`? Check `X₀ = {0, 2}`, `X₁ = {1}`! Let us check `idoCanonicalAlloc`: on `idoOrigVal`,
   `v₁(X₁) = 3 + 4 = 7`, `v₀(X₀) = 4`, `v₀(X₁ \ {2}) = 3 ≤ 4`; whereas `A' = ![1, 0, 0]` (`X₀ = {1, 2}`,
   `X₁ = {0}`) is `IsEF` on `idoSortedVal` (`3+1 = 4` vs `4`) yet violates `IsEFX` on `idoOrigVal`
   because `v₁(X₁) = 1 < 4 = v₁(X₀ \ {1})`!). -/
def idoCounterAlloc : PartialAlloc (Fin 2) (Fin 3) :=
  PartialAlloc.ofOwner ![1, 0, 0]

theorem idoCounterAlloc_isEF_on_sorted_not_isEFX_on_orig :
    idoCounterAlloc.IsComplete ∧
    IsEF (bundleVal idoSortedVal) idoCounterAlloc ∧
    IsEFX0 (bundleVal idoSortedVal) idoCounterAlloc ∧
    ¬ IsEFX (bundleVal idoOrigVal) idoCounterAlloc := by
  have hEF : IsEF (bundleVal idoSortedVal) idoCounterAlloc := by
    intro i j
    match i, j with
    | 0, 0 | 1, 1 => simp [idoCounterAlloc, idoSortedVal]
    | 0, 1 | 1, 0 => simp [idoCounterAlloc, idoSortedVal]; norm_num
  have hnn : NonnegVal idoSortedVal := by
    intro i g
    match i, g with
    | 0, 0 | 0, 1 | 0, 2 | 1, 0 | 1, 1 | 1, 2 => norm_num [idoSortedVal]
  refine ⟨PartialAlloc.isComplete_ofOwner _, hEF,
    hEF.toIsEFX0 (monotoneVal_bundleVal hnn), ?_⟩
  rw [isEFX_bundleVal_iff]
  intro h
  have hle := h 1 0 1 (by simp [idoCounterAlloc]) (by norm_num [idoOrigVal])
  simp [idoCounterAlloc, idoOrigVal] at hle

/-- **Failure of Item-Permutation Lifting (`no universal bundle un-sorting`)**:
Because `τ 0 = id` and `τ 1 = swap 0 2` disagree, applying `τ i⁻¹` independently to each agent's
bundle of `idoCounterAlloc` (`X₀ = {1, 2} ↦ {1, 2}`, `X₁ = {0} ↦ {2}`) fails disjointness (`2` lies
in both bundles!). -/
theorem idoCounterAlloc_unpermute_not_disjoint :
    ¬ Disjoint
      ((idoCounterAlloc.bundle 0).image (Equiv.refl (Fin 3)))
      ((idoCounterAlloc.bundle 1).image (Equiv.swap (0 : Fin 3) 2)) := by
  rw [Finset.disjoint_left]
  push Not
  exact ⟨2, by decide, by decide⟩

/-- **Non-Monotonicity of `EFX0` Under Raising Unowned Item Values**:
Raising `v₀(1)` from `2` to `4` (aligning `v₀` into IDO order with `v₁ = (4, 4, 1)`) destroys
`IsEFX0` on `X₀ = {0}`, `X₁ = {1, 2}`. -/
theorem isEFX0_not_preserved_by_ido_alignment :
    let vBefore : Fin 2 → Fin 3 → ℚ := ![![3, 2, 1], ![4, 4, 1]]
    let vAfter  : Fin 2 → Fin 3 → ℚ := ![![3, 4, 1], ![4, 4, 1]]
    let A : PartialAlloc (Fin 2) (Fin 3) := PartialAlloc.ofOwner ![0, 1, 1]
    IsEFX0 (bundleVal vBefore) A ∧ ¬ IsEFX0 (bundleVal vAfter) A := by
  refine ⟨?_, ?_⟩
  · intro i j g hg
    match i, j, g with
    | 0, 1, 2 | 1, 0, 0 =>
      simp at hg ⊢; norm_num
    | 0, 0, 0 | 0, 1, 1 | 1, 1, 1 | 1, 1, 2 =>
      simp at hg ⊢
    | 0, 0, 1 | 0, 0, 2 | 0, 1, 0 | 1, 0, 1 | 1, 0, 2 | 1, 1, 0 =>
      simp at hg
  · intro h
    have hle := h 0 1 2 (by simp)
    simp at hle
    norm_num at hle

end IDOReductionBarrier

/-! ## 6. Why Round-Robin & Decreasing-Welfare Envy-Cycle Elimination Fail `EFX` -/

section GreedyProtocolsFailEFX

/-- Strictly positive, identical, bivalued 2-agent, 3-good instance `v_i = (1, 1, 2)`. -/
def rrFailVal : Fin 2 → Fin 3 → ℚ :=
  ![![1, 1, 2], ![1, 1, 2]]

/-- `IsRoundRobinOutcome v order picks` holds when `picks : Fin 3 → Fin 3` is a bijection of the
3 goods in which at turn `t`, agent `order (t % 2)` greedily selects a maximum-value remaining good. -/
def IsRoundRobin3 (v : Fin 2 → Fin 3 → ℚ) (firstPicker : Fin 2)
    (picks : Equiv.Perm (Fin 3)) : Prop :=
  let ag : Fin 3 → Fin 2 := ![firstPicker, 1 - firstPicker, firstPicker]
  (∀ g : Fin 3, v (ag 0) g ≤ v (ag 0) (picks 0)) ∧
  (∀ g : Fin 3, g ≠ picks 0 → v (ag 1) g ≤ v (ag 1) (picks 1))

/-- Allocation induced by a 3-turn Round-Robin pick sequence: turns `0` and `2` go to `firstPicker`,
turn `1` goes to `1 - firstPicker`. -/
def roundRobinAlloc3 (firstPicker : Fin 2) (picks : Equiv.Perm (Fin 3)) :
    PartialAlloc (Fin 2) (Fin 3) :=
  PartialAlloc.ofOwner (fun g =>
    if g = picks 0 ∨ g = picks 2 then firstPicker else 1 - firstPicker)

/-- **Round-Robin Fails `EFX` Under Every Priority Order & Tie-Break**:
Even on the identical bivalued strictly positive profile `rrFailVal` (`v_i = (1, 1, 2)`), every
valid Round-Robin execution (regardless of which agent picks first and how ties between `{0, 1}` are
broken) violates `IsEFX`. -/
theorem roundRobin_always_fails_isEFX :
    ∀ (firstPicker : Fin 2) (picks : Equiv.Perm (Fin 3)),
      IsRoundRobin3 rrFailVal firstPicker picks →
      ¬ IsEFX (bundleVal rrFailVal) (roundRobinAlloc3 firstPicker picks) := by
  intro firstPicker picks ⟨h0, h1⟩ hefx
  rw [isEFX_bundleVal_iff] at hefx
  -- Turn 0 must pick good 2 (the unique good of value 2)!
  have hp0 : picks 0 = 2 := by
    have hge2 := h0 2
    generalize hq : picks 0 = q at hge2 ⊢
    match firstPicker, q with
    | 0, 0 | 0, 1 | 1, 0 | 1, 1 => exfalso; norm_num [rrFailVal] at hge2
    | 0, 2 | 1, 2 => rfl
  -- Turn 2 picks `picks 2 ≠ picks 0 = 2` (and `picks 2 ≠ picks 1`), which stays in firstPicker's bundle
  -- alongside good `2 = picks 0`!
  let secondPicker : Fin 2 := 1 - firstPicker
  have hsec_ne : secondPicker ≠ firstPicker := by
    dsimp [secondPicker]
    match firstPicker with
    | 0 | 1 => decide
  have hp2_mem : picks 2 ∈ (roundRobinAlloc3 firstPicker picks).bundle firstPicker := by
    simp [roundRobinAlloc3]
  have hp2_pos : 0 < rrFailVal secondPicker (picks 2) := by
    generalize hr : picks 2 = r
    match secondPicker, r with
    | 0, 0 | 0, 1 | 0, 2 | 1, 0 | 1, 1 | 1, 2 => norm_num [rrFailVal]
  have hviol := hefx secondPicker firstPicker (picks 2) hp2_mem hp2_pos
  -- Removing `picks 2` from `{picks 0, picks 2} = {2, picks 2}` leaves `{2}` (value 2), while
  -- secondPicker holds `{picks 1}` (`picks 1 ∈ {0, 1}`, value 1)!
  have hp02_ne : picks 0 ≠ picks 2 := fun h => by
    have := picks.injective h; omega
  have hp01_ne : picks 0 ≠ picks 1 := fun h => by
    have := picks.injective h; omega
  have hp12_ne : picks 1 ≠ picks 2 := fun h => by
    have := picks.injective h; omega
  set q1 : Fin 3 := picks 1 with ha
  set q2 : Fin 3 := picks 2 with hb
  rw [hp0] at hp01_ne hp02_ne
  have hown_sec : (roundRobinAlloc3 firstPicker picks).bundle secondPicker = {q1} := by
    ext g
    simp only [roundRobinAlloc3, PartialAlloc.mem_bundle_ofOwner, Finset.mem_singleton]
    constructor
    · intro hg
      split_ifs at hg with hgp
      · exact absurd hg hsec_ne.symm
      · push Not at hgp
        obtain ⟨k, rfl⟩ := picks.surjective g
        have hk0 : k ≠ 0 := fun hk => hgp.1 (congrArg picks hk)
        have hk2 : k ≠ 2 := fun hk => hgp.2 (congrArg picks hk)
        have hk1 : k = 1 := by omega
        rw [hk1, ← ha]
    · rintro rfl
      have hne0 : q1 ≠ picks 0 := by rw [hp0]; exact Ne.symm hp01_ne
      have hne2 : q1 ≠ picks 2 := hp12_ne
      simp [hne0, hne2, secondPicker]
  have hown_fst : (roundRobinAlloc3 firstPicker picks).bundle firstPicker = {2, q2} := by
    ext g
    simp only [roundRobinAlloc3, PartialAlloc.mem_bundle_ofOwner, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · intro hg
      split_ifs at hg with hgp
      · rcases hgp with rfl | rfl
        · exact Or.inl hp0
        · exact Or.inr rfl
      · exact absurd hg hsec_ne
    · rintro (rfl | rfl)
      · simp [← hp0]
      · simp [hb]
  rw [hown_sec, hown_fst] at hviol
  have hfp : firstPicker = 0 ∨ firstPicker = 1 := by
    match firstPicker with
    | 0 => exact Or.inl rfl
    | 1 => exact Or.inr rfl
  have hq1_cases : q1 = 0 ∨ q1 = 1 := by
    match q1 with
    | 0 => exact Or.inl rfl
    | 1 => exact Or.inr rfl
    | 2 => exact absurd rfl hp01_ne
  have hq2_cases : q2 = 0 ∨ q2 = 1 := by
    match q2 with
    | 0 => exact Or.inl rfl
    | 1 => exact Or.inr rfl
    | 2 => exact absurd rfl hp02_ne
  change bundleVal rrFailVal (1 - firstPicker) ({2, q2} \ {q2}) ≤
      bundleVal rrFailVal (1 - firstPicker) {q1} at hviol
  clear ha hb h1 hp2_mem hp2_pos hown_sec hown_fst
  clear_value q1 q2
  rcases hfp with rfl | rfl <;> rcases hq1_cases with rfl | rfl <;>
    rcases hq2_cases with rfl | rfl <;> simp [rrFailVal] at hp12_ne hviol

/-- **Decreasing-Social-Welfare Envy-Cycle Elimination Fails `EFX`**:
On `eceSWFailVal` (`v₀ = (6, 7, 5)`, `v₁ = (10, 3, 8)`):
- Item social welfares are strictly decreasing along `(0, 2, 1)`: `SW(0) = 16 > SW(2) = 13 > SW(1) = 10`.
- Step 1 (good `0` to unenvied agent `0`) yields `X₀ = {0}, X₁ = ∅` (`EnvyAcyclic`, unique source `1`).
- Step 2 (good `2` to unique source `1`) yields `X₀ = {0}, X₁ = {2}` (`EnvyAcyclic`, unique source `1`).
- Step 3 (good `1` to unique source `1`) yields `X₀ = {0}, X₁ = {1, 2}` (`EnvyAcyclic`, complete, `IsEF1`),
  which **violates `IsEFX`** (`v₀(X₁ \ {2}) = v₀({1}) = 7 > 6 = v₀(X₀)`)! -/
def eceSWFailVal : Fin 2 → Fin 3 → ℚ :=
  ![![6, 7, 5], ![10, 3, 8]]

theorem eceSWFail_trajectory_and_not_isEFX :
    let v := eceSWFailVal
    -- Strictly decreasing item social welfares along (0, 2, 1): 16 > 13 > 10
    (v 0 0 + v 1 0 > v 0 2 + v 1 2 ∧ v 0 2 + v 1 2 > v 0 1 + v 1 1) ∧
    -- After good 0 -> agent 0 and good 2 -> agent 1, agent 1 is the UNIQUE unenvied agent
    (let A2 : PartialAlloc (Fin 2) (Fin 3) :=
      { bundle := ![{0}, {2}]
        pairwise_disjoint := fun i j hij => by fin_cases i <;> fin_cases j <;> simp_all }
     IsUnenvied (bundleVal v) A2 1 ∧ ¬ IsUnenvied (bundleVal v) A2 0) ∧
    -- Giving final good 1 to unique source 1 yields complete, envy-acyclic EF1 allocation failing EFX!
    (let A3 : PartialAlloc (Fin 2) (Fin 3) := PartialAlloc.ofOwner ![0, 1, 1]
     A3.IsComplete ∧ EnvyAcyclic (bundleVal v) A3 ∧ IsEF1 (bundleVal v) A3 ∧
       ¬ IsEFX (bundleVal v) A3) := by
  refine ⟨by norm_num [eceSWFailVal], ⟨?_, ?_⟩, PartialAlloc.isComplete_ofOwner _, ?_, ?_, ?_⟩
  · rw [isUnenvied_iff]
    intro i
    match i with
    | 0 => simp [eceSWFailVal]; norm_num
    | 1 => simp [eceSWFailVal]
  · rw [isUnenvied_iff]
    push Not
    exact ⟨1, by simp [eceSWFailVal]; norm_num⟩
  · -- EnvyAcyclic A3: neither agent envies the other (`v₀ = 6 < 12`, `v₁ = 11 > 10` -> only 0 envies 1!)
    intro i hloop
    have hno1 : ∀ j, ¬ Envies (bundleVal eceSWFailVal) (PartialAlloc.ofOwner ![0, 1, 1]) 1 j := by
      intro j
      match j with
      | 0 => simp [Envies, eceSWFailVal]; norm_num
      | 1 => simp [Envies, eceSWFailVal]
    have hno00 : ¬ Envies (bundleVal eceSWFailVal) (PartialAlloc.ofOwner ![0, 1, 1]) 0 0 :=
      envies_irrefl _ _ 0
    -- Any TransGen step from `1` is impossible; from `0`, one step reaches `1`, from which no step exists!
    match i with
    | 0 =>
      cases hloop with
      | single h => exact hno00 h
      | @tail b _ hprev hlast =>
        match b with
        | 0 => exact hno00 hlast
        | 1 => exact hno1 0 hlast
    | 1 =>
      cases hloop with
      | single h => exact hno1 1 h
      | @tail b _ hprev hlast =>
        have hfirst : ∀ z, Relation.TransGen
            (Envies (bundleVal eceSWFailVal) (PartialAlloc.ofOwner ![0, 1, 1])) 1 z → False := by
          intro z hz
          induction hz with
          | single h => exact hno1 _ h
          | tail _ _ ih => exact ih
        exact hfirst b hprev
  · -- IsEF1 A3
    have hnn_ece : NonnegVal eceSWFailVal := by
      intro a b
      match a, b with
      | 0, 0 | 0, 1 | 0, 2 | 1, 0 | 1, 1 | 1, 2 => norm_num [eceSWFailVal]
    intro i j hjne
    match i, j with
    | 0, 0 =>
      obtain ⟨g, hg⟩ := hjne
      exact ⟨g, hg, bundleVal_mono hnn_ece 0 Finset.sdiff_subset⟩
    | 0, 1 => exact ⟨1, by simp, by simp [eceSWFailVal]; norm_num⟩
    | 1, 0 => exact ⟨0, by simp, by simp [eceSWFailVal]; norm_num⟩
    | 1, 1 =>
      obtain ⟨g, hg⟩ := hjne
      exact ⟨g, hg, bundleVal_mono hnn_ece 1 Finset.sdiff_subset⟩
  · -- ¬ IsEFX A3
    rw [isEFX_bundleVal_iff]
    intro h
    have hle := h 0 1 2 (by simp) (by norm_num [eceSWFailVal])
    simp [eceSWFailVal] at hle
    norm_num at hle

end GreedyProtocolsFailEFX

/-! ## 7. Naive `1`-Charity Completion Drops Below `(√5 - 1)/2` All the Way to `1/2 + ε` -/

section CharityCompletionBarrier

/-- Explicit `n = 4` additive family on `k + 5` goods (`k ≥ 2`):
- Goods `0 .. k-1` (`k` goods) belong to `A.bundle 0`:
  - Agent `0` values each at `2` (total `2k`);
  - Agent `1` values good `0` at `1` and goods `1 .. k-1` at `1` (`k` unit goods, total `k`)!
- Good `k` belongs to `A.bundle 1`: agent `1` values it at `k`, others at `1`.
- Good `k + 1` belongs to `A.bundle 2`: agent `2` values it at `2k`, agent `1` at `0`, others at `1`.
- Good `k + 2` belongs to `A.bundle 3`: agent `3` values it at `2k`, agent `1` at `0`, others at `1`.
- Good `k + 3` (`g*`) is the **single charity pool good**: agent `1` values `g*` at `k`, others at `1`!
(Total `k + 4` goods `Fin (k + 4)`.)
Before allocating `g*`:
- Every agent is **completely envy-free** (`IsEF`), hence `IsEFX0` and `EnvyAcyclic` (agent `0` is
  unenvied!).
- `NoPoolEnvy` holds (`v₁(g*) = k ≤ k = v₁(X₁)`, others `1 ≤ 2k`).
- `A.pool = {g*}` has cardinality `1`!
Yet giving `g*` to unenvied agent `0` (`X'₀ = {0..k-1} ∪ {g*}`) leaves `(k - 1) + k = 2k - 1`
for agent `1` after removing good `0`, while `v₁(X₁) = k`, violating `α`-`EFX` whenever
`α > k / (2k - 1)` (e.g. `5/9 ≈ 0.555 < 0.618` at `k = 5`, approaching `1/2` as `k → ∞`)! -/
def charityBarrierVal (k : ℕ) : Fin 4 → Fin (k + 4) → ℚ
  | 0, g => if g.1 < k then 2 else 1
  | 1, g =>
      if g.1 < k then 1
      else if g.1 = k ∨ g.1 = k + 3 then (k : ℚ)
      else 0
  | 2, g => if g.1 = k + 1 then (2 * k : ℚ) else 1
  | 3, g => if g.1 = k + 2 then (2 * k : ℚ) else 1

lemma nonnegVal_charityBarrierVal (k : ℕ) : NonnegVal (charityBarrierVal k) := by
  intro i g
  match i with
  | 0 | 1 | 2 | 3 =>
    simp only [charityBarrierVal]
    split_ifs <;> positivity

def charityBarrierBundle (k : ℕ) : Fin 4 → Finset (Fin (k + 4))
  | 0 => Finset.univ.filter (fun g : Fin (k + 4) => g.1 < k)
  | 1 => {⟨k, by omega⟩}
  | 2 => {⟨k + 1, by omega⟩}
  | 3 => {⟨k + 2, by omega⟩}

/-- Partial allocation on `Fin 4` and `Fin (k + 4)` leaving only `g* = ⟨k + 3, _⟩` in the pool. -/
def charityBarrierPartial (k : ℕ) : PartialAlloc (Fin 4) (Fin (k + 4)) where
  bundle := charityBarrierBundle k
  pairwise_disjoint i j hij := by
    dsimp only
    rw [Finset.disjoint_left]
    intro g hgi hgj
    match i, j with
    | 0, 0 | 1, 1 | 2, 2 | 3, 3 => exact absurd rfl hij
    | 0, 1 | 0, 2 | 0, 3 | 1, 0 | 1, 2 | 1, 3 | 2, 0 | 2, 1 | 2, 3 | 3, 0 | 3, 1 | 3, 2 =>
      simp only [charityBarrierBundle, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_singleton, Fin.ext_iff] at hgi hgj
      omega

lemma charityBarrierPartial_pool (k : ℕ) :
    (charityBarrierPartial k).pool = {⟨k + 3, by omega⟩} := by
  ext g
  simp only [PartialAlloc.mem_pool_iff, Finset.mem_singleton]
  constructor
  · intro hall
    have h0 : ¬ g.1 < k := by simpa [charityBarrierPartial, charityBarrierBundle] using hall 0
    have h1 : g ≠ ⟨k, by omega⟩ := by simpa [charityBarrierPartial, charityBarrierBundle] using hall 1
    have h2 : g ≠ ⟨k + 1, by omega⟩ := by simpa [charityBarrierPartial, charityBarrierBundle] using hall 2
    have h3 : g ≠ ⟨k + 2, by omega⟩ := by simpa [charityBarrierPartial, charityBarrierBundle] using hall 3
    have hne1 : g.1 ≠ k := fun h => h1 (Fin.ext h)
    have hne2 : g.1 ≠ k + 1 := fun h => h2 (Fin.ext h)
    have hne3 : g.1 ≠ k + 2 := fun h => h3 (Fin.ext h)
    have hglt : g.1 < k + 4 := g.2
    exact Fin.ext (by dsimp; omega)
  · rintro rfl i
    match i with
    | 0 | 1 | 2 | 3 =>
      simp only [charityBarrierPartial, charityBarrierBundle, Finset.mem_filter, Finset.mem_univ,
        true_and, Finset.mem_singleton, Fin.ext_iff]
      omega

private lemma card_lt_k_fin (k : ℕ) :
    (Finset.univ.filter (fun g : Fin (k + 4) => g.1 < k)).card = k := by
  let f : Fin k → Fin (k + 4) := fun x => ⟨x.1, by omega⟩
  have hf : Function.Injective f := fun a b h => Fin.ext (by
    have := congrArg Fin.val h; dsimp [f] at this; exact this)
  have hEq : (Finset.univ.filter (fun g : Fin (k + 4) => g.1 < k)) = Finset.univ.image f := by
    ext g
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    exact ⟨fun h => ⟨⟨g.1, h⟩, rfl⟩, fun ⟨x, hx⟩ => by rw [← hx]; exact x.2⟩
  rw [hEq, Finset.card_image_of_injective _ hf, Finset.card_univ, Fintype.card_fin]

private lemma sum_lt_k_const (k : ℕ) (c : ℚ) :
    ∑ _ ∈ Finset.univ.filter (fun g : Fin (k + 4) => g.1 < k), c = (k : ℚ) * c := by
  rw [Finset.sum_const, card_lt_k_fin, nsmul_eq_mul]

/-- **Naive `1`-Charity Completion Barrier Theorem (`n = 4`)**:
For every `k ≥ 2`, `charityBarrierPartial k` on `Fin 4` satisfies `pool.card = 1`, `IsEF` (hence
`IsEFX0`, `EnvyAcyclic`, and `IsUnenvied _ _ 0`), and `NoPoolEnvy`; yet giving the unique pool good
`g*` to unenvied agent `0` produces a complete allocation that **violates `IsAlphaEFX` for every
`α > k / (2k - 1)`** (in particular, at `k = 5`, violates `0.56`-`EFX`, strictly below `(√5 - 1)/2`!). -/
theorem charityBarrier_naive_give_fails_alphaEFX {k : ℕ} (hk : 2 ≤ k) {α : ℚ}
    (hα : (k : ℚ) / (2 * (k : ℚ) - 1) < α) :
    let v := charityBarrierVal k
    let A := charityBarrierPartial k
    let gstar : Fin (k + 4) := ⟨k + 3, by omega⟩
    have hgstar : gstar ∈ A.pool := by rw [charityBarrierPartial_pool]; simp [gstar]
    A.pool.card = 1 ∧
    IsEF (bundleVal v) A ∧
    IsEFX0 (bundleVal v) A ∧
    NoPoolEnvy (bundleVal v) A ∧
    IsUnenvied (bundleVal v) A 0 ∧
    (A.give 0 gstar hgstar).IsComplete ∧
    ¬ IsAlphaEFX (bundleVal v) α (A.give 0 gstar hgstar) := by
  intro v A gstar hgstar
  have hB0_val : ∀ i : Fin 4,
      bundleVal v i (A.bundle 0) = if i = 0 then 2 * (k : ℚ) else (k : ℚ) := by
    intro i
    have hB0 : A.bundle 0 = Finset.univ.filter (fun g : Fin (k + 4) => g.1 < k) := rfl
    rw [hB0]
    match i with
    | 0 =>
      have hcongr : ∑ g ∈ Finset.univ.filter (fun g : Fin (k + 4) => g.1 < k), v 0 g =
          ∑ g ∈ Finset.univ.filter (fun g : Fin (k + 4) => g.1 < k), (2 : ℚ) := by
        apply Finset.sum_congr rfl
        intro g hg
        have hlt := (Finset.mem_filter.mp hg).2
        simp [v, charityBarrierVal, hlt]
      simp only [↓reduceIte, bundleVal, hcongr, sum_lt_k_const]
      ring
    | 1 =>
      have hcongr : ∑ g ∈ Finset.univ.filter (fun g : Fin (k + 4) => g.1 < k), v 1 g =
          ∑ g ∈ Finset.univ.filter (fun g : Fin (k + 4) => g.1 < k), (1 : ℚ) := by
        apply Finset.sum_congr rfl
        intro g hg
        have hlt := (Finset.mem_filter.mp hg).2
        simp [v, charityBarrierVal, hlt]
      have hne : (1 : Fin 4) ≠ 0 := by decide
      simp only [hne, ↓reduceIte, bundleVal, hcongr, sum_lt_k_const, mul_one]
    | 2 =>
      have hcongr : ∑ g ∈ Finset.univ.filter (fun g : Fin (k + 4) => g.1 < k), v 2 g =
          ∑ g ∈ Finset.univ.filter (fun g : Fin (k + 4) => g.1 < k), (1 : ℚ) := by
        apply Finset.sum_congr rfl
        intro g hg
        have hlt := (Finset.mem_filter.mp hg).2
        have hne_g : g.1 ≠ k + 1 := by omega
        simp [v, charityBarrierVal, hne_g]
      have hne : (2 : Fin 4) ≠ 0 := by decide
      simp only [hne, ↓reduceIte, bundleVal, hcongr, sum_lt_k_const, mul_one]
    | 3 =>
      have hcongr : ∑ g ∈ Finset.univ.filter (fun g : Fin (k + 4) => g.1 < k), v 3 g =
          ∑ g ∈ Finset.univ.filter (fun g : Fin (k + 4) => g.1 < k), (1 : ℚ) := by
        apply Finset.sum_congr rfl
        intro g hg
        have hlt := (Finset.mem_filter.mp hg).2
        have hne_g : g.1 ≠ k + 2 := by omega
        simp [v, charityBarrierVal, hne_g]
      have hne : (3 : Fin 4) ≠ 0 := by decide
      simp only [hne, ↓reduceIte, bundleVal, hcongr, sum_lt_k_const, mul_one]
  have hk_nonneg : (0 : ℚ) ≤ k := Nat.cast_nonneg k
  have hk1_ge : (1 : ℚ) ≤ k := by
    have : (2 : ℚ) ≤ k := Nat.ofNat_le_cast.mpr hk
    linarith
  have hEF : IsEF (bundleVal v) A := by
    intro i j
    match j with
    | 0 =>
      rw [hB0_val i]
      match i with
      | 0 => rw [hB0_val 0]
      | 1 =>
        have hne : (1 : Fin 4) ≠ 0 := by decide
        simp [hne, A, charityBarrierPartial, charityBarrierBundle, v, charityBarrierVal]
      | 2 =>
        have hne : (2 : Fin 4) ≠ 0 := by decide
        simp only [hne, ↓reduceIte, A, charityBarrierPartial, charityBarrierBundle,
          bundleVal_singleton, v, charityBarrierVal]
        linarith
      | 3 =>
        have hne : (3 : Fin 4) ≠ 0 := by decide
        simp only [hne, ↓reduceIte, A, charityBarrierPartial, charityBarrierBundle,
          bundleVal_singleton, v, charityBarrierVal]
        linarith
    | 1 =>
      match i with
      | 0 =>
        rw [hB0_val 0]
        simp [A, charityBarrierPartial, charityBarrierBundle, v, charityBarrierVal]
        linarith
      | 1 => exact le_rfl
      | 2 =>
        simp [A, charityBarrierPartial, charityBarrierBundle, v, charityBarrierVal]
        linarith
      | 3 =>
        simp [A, charityBarrierPartial, charityBarrierBundle, v, charityBarrierVal]
        linarith
    | 2 =>
      match i with
      | 0 =>
        rw [hB0_val 0]
        simp [A, charityBarrierPartial, charityBarrierBundle, v, charityBarrierVal]
        linarith
      | 1 =>
        have h1lt : ¬ k + 1 < k := by omega
        simp [A, charityBarrierPartial, charityBarrierBundle, v, charityBarrierVal, h1lt]
      | 2 => exact le_rfl
      | 3 =>
        simp [A, charityBarrierPartial, charityBarrierBundle, v, charityBarrierVal]
        linarith
    | 3 =>
      match i with
      | 0 =>
        rw [hB0_val 0]
        simp [A, charityBarrierPartial, charityBarrierBundle, v, charityBarrierVal]
        linarith
      | 1 =>
        have h2lt : ¬ k + 2 < k := by omega
        simp [A, charityBarrierPartial, charityBarrierBundle, v, charityBarrierVal, h2lt]
      | 2 =>
        simp [A, charityBarrierPartial, charityBarrierBundle, v, charityBarrierVal]
        linarith
      | 3 => exact le_rfl
  refine ⟨?_, hEF, hEF.toIsEFX0 (monotoneVal_bundleVal (nonnegVal_charityBarrierVal k)),
    ?_, ?_, ?_, ?_⟩
  · rw [charityBarrierPartial_pool k, Finset.card_singleton]
  · -- NoPoolEnvy
    intro i
    rw [charityBarrierPartial_pool k, bundleVal_singleton]
    have h3lt : ¬ k + 3 < k := by omega
    match i with
    | 0 =>
      rw [hB0_val 0]
      simp [v, charityBarrierVal, h3lt]
      linarith
    | 1 =>
      simp [A, charityBarrierPartial, charityBarrierBundle, v, charityBarrierVal, h3lt]
    | 2 =>
      simp [A, charityBarrierPartial, charityBarrierBundle, v, charityBarrierVal]
      linarith
    | 3 =>
      simp [A, charityBarrierPartial, charityBarrierBundle, v, charityBarrierVal]
      linarith
  · rw [isUnenvied_iff]
    intro i; exact hEF i 0
  · -- Complete after giving unique pool item gstar
    unfold PartialAlloc.IsComplete
    rw [PartialAlloc.pool_give, charityBarrierPartial_pool k, Finset.erase_singleton]
  · -- Violates α-EFX for agent 1 viewing agent 0 after removing good 0!
    rw [isAlphaEFX_bundleVal_iff]
    intro halp
    let g0 : Fin (k + 4) := ⟨0, by omega⟩
    have hg0_in : g0 ∈ (A.give 0 gstar hgstar).bundle 0 := by
      simp [A, charityBarrierPartial, charityBarrierBundle, g0]
      omega
    have hv1_g0 : 0 < v 1 g0 := by
      have hlt : g0.1 < k := by dsimp [g0]; omega
      simp [v, charityBarrierVal, hlt]
    have hstep := halp 1 0 g0 hg0_in hv1_g0
    -- Compute bundleVal v 1 ((A.give 0 gstar hgstar).bundle 1) = k
    have hown1 : bundleVal v 1 ((A.give 0 gstar hgstar).bundle 1) = (k : ℚ) := by
      rw [PartialAlloc.bundle_give_ne _ _ _ _ (by decide : (1 : Fin 4) ≠ 0)]
      simp [A, charityBarrierPartial, charityBarrierBundle, v, charityBarrierVal]
    -- Compute bundleVal v 1 (((A.give 0 gstar hgstar).bundle 0) \ {g0}) = 2k - 1
    have hgstar_not_B0 : gstar ∉ A.bundle 0 := A.not_mem_bundle_of_mem_pool hgstar 0
    have hfull0 : bundleVal v 1 ((A.give 0 gstar hgstar).bundle 0) = 2 * (k : ℚ) := by
      rw [PartialAlloc.bundle_give_self, bundleVal_insert v 1 hgstar_not_B0, hB0_val 1]
      have hne10 : (1 : Fin 4) ≠ 0 := by decide
      have hv_gstar : v 1 gstar = (k : ℚ) := by
        have h3lt : ¬ k + 3 < k := by omega
        simp [v, charityBarrierVal, gstar, h3lt]
      simp only [hne10, ↓reduceIte, hv_gstar]
      ring
    have hv1_g0_eq : v 1 g0 = 1 := by
      have hlt : g0.1 < k := by dsimp [g0]; omega
      simp [v, charityBarrierVal, hlt]
    have hrem0 : bundleVal v 1 ((A.give 0 gstar hgstar).bundle 0 \ {g0}) = 2 * (k : ℚ) - 1 := by
      have hadd := bundleVal_sdiff_singleton_add v 1 hg0_in
      rw [hfull0, hv1_g0_eq] at hadd
      linarith
    rw [hown1, hrem0] at hstep
    have h2k1_pos : (0 : ℚ) < 2 * (k : ℚ) - 1 := by
      have hk2 : (2 : ℚ) ≤ k := Nat.ofNat_le_cast.mpr hk
      linarith
    have hk_lt : (k : ℚ) < α * (2 * (k : ℚ) - 1) := (div_lt_iff₀ h2k1_pos).mp hα
    linarith

end CharityCompletionBarrier

end EfxGoods
