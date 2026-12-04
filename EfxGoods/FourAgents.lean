/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import EfxGoods.Basic
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Sort
public import Mathlib.Order.Prod.Lex.Basic
public import Mathlib.Tactic.FinCases

/-!
# Four Agents (`n = 4`), `EF2X0`, and Beyond-2026 Exact `EFX0`/`EFX` Subclasses

This module establishes:

1. **Cancelable Valuation Algebra & Lexicographic Bitmask Non-Degeneracy**:
   - Fundamental algebra for `CancelableVal` + `MonotoneVal`: disjoint-union preservation,
     cardinality-dominance (`le_of_card_le_forall_le`), 2-bundle MMS-feasibility
     (`mms_two_bundles`), best-`k`-value `bestKVal`, and `SwapOptimal` existence & stability.
   - Exact algebraic non-degeneracy (`bitmaskVal` into `R ×ₗ ℕ`) requiring no real analysis or
     `ε`-perturbation.

2. **Beyond-2026 Breakthrough I — All-But-One IDO + 1 Arbitrary Monotone Agent**:
   - `exists_complete_isEFX0_allButOneIDO`: For all `n ≥ 1` and all `m`, if `n - 1` agents have
     identical-ordering cancelable monotone valuations (in particular nonnegative additive IDO)
     and the remaining agent has an *arbitrary* monotone valuation (not necessarily additive or
     submodular), a complete exact `EFX0` allocation always exists.
   - `exists_complete_isEFX_allButOnePosIDO_additive` and
     `exists_complete_isEFX_restrictedAdditive_plusOne`: If `n - 1` agents have nonnegative
     additive positive-IDO valuations (strictly subsuming all restricted additive valuations
     `v i g ∈ {0, w g}` and scaled restricted additive valuations) and one agent is arbitrary
     monotone, a complete exact `EFX` allocation always exists.

3. **Beyond-2026 Breakthrough II — Two-Opposite-Orderings (Polarized 1D) & Two Types of Goods**:
   - `exists_complete_isEFX0_twoOppositeOrderings`: For all `n ≥ 1` and all `m`, if there is a
     linear ordering of goods along which every agent has either a forward-IDO or backward-IDO
     cancelable monotone valuation (in particular nonnegative additive), a complete exact `EFX0`
     allocation always exists via a two-end cardinality-balanced within-group envy-cycle engine.
   - `exists_complete_isEFX0_twoGoodTypes`: 10-line corollary proving complete exact `EFX0` for
     arbitrary `n` nonnegative additive agents and two types of goods.

4. **Four Agents (`n = 4`) Exact `EF2X0` (Ashuri–Gkatzelis–Sgouritsa, AAAI 2025 / arXiv:2412.00254)**
   and `n = 4` exact `EFX0` corollaries + explicit non-vacuity/separation witnesses.
-/

@[expose] public section

namespace EfxGoods

/-! ## Section 1: Cancelable Valuation Algebra & Bitmask Non-Degeneracy -/

section CancelableAlgebra

variable {ι γ R : Type*}

/-- Contrapositive of cancelability over a linear order: adding a fresh common item preserves `≤`. -/
lemma CancelableVal.le_insert [DecidableEq γ] [LinearOrder R]
    {val : ι → Finset γ → R} (hcancel : CancelableVal val)
    (i : ι) {S T : Finset γ} {g : γ} (hgS : g ∉ S) (hgT : g ∉ T)
    (hle : val i S ≤ val i T) :
    val i (insert g S) ≤ val i (insert g T) := by
  by_contra hnot
  have hlt : val i (insert g T) < val i (insert g S) := lt_of_not_ge hnot
  exact not_lt_of_ge hle (hcancel i T S g hgT hgS hlt)

/-- Strict inequality is also preserved by inserting a fresh common item when `val` is cancelable?
Careful: `val i S < val i T` does NOT automatically imply strict inequality after insertion in
general, only the reverse direction (the definition) and weak preservation `le_insert`.
However, adding any disjoint `U` preserves `≤`. -/
lemma CancelableVal.le_union_of_disjoint [DecidableEq γ] [LinearOrder R]
    {val : ι → Finset γ → R} (hcancel : CancelableVal val)
    (i : ι) {S T U : Finset γ} (hSU : Disjoint S U) (hTU : Disjoint T U)
    (hle : val i S ≤ val i T) :
    val i (S ∪ U) ≤ val i (T ∪ U) := by
  induction U using Finset.induction_on with
  | empty => simpa using hle
  | @insert g U hgU ih =>
    have hSU' : Disjoint S U := hSU.mono_right (Finset.subset_insert g U)
    have hTU' : Disjoint T U := hTU.mono_right (Finset.subset_insert g U)
    have hgS : g ∉ S := Finset.disjoint_right.mp hSU (Finset.mem_insert_self g U)
    have hgT : g ∉ T := Finset.disjoint_right.mp hTU (Finset.mem_insert_self g U)
    have hgSU : g ∉ S ∪ U := by simp [hgS, hgU]
    have hgTU : g ∉ T ∪ U := by simp [hgT, hgU]
    have h1 : val i (S ∪ U) ≤ val i (T ∪ U) := ih hSU' hTU'
    have h2 : val i (insert g (S ∪ U)) ≤ val i (insert g (T ∪ U)) :=
      hcancel.le_insert i hgSU hgTU h1
    simpa [Finset.union_insert] using h2

/-- Disjoint cancellation in the reverse direction: removing a common disjoint `U` preserves `<`. -/
lemma CancelableVal.lt_of_union_lt_union [DecidableEq γ] [LinearOrder R]
    {val : ι → Finset γ → R} (hcancel : CancelableVal val)
    (i : ι) {S T U : Finset γ} (hSU : Disjoint S U) (hTU : Disjoint T U)
    (hlt : val i (S ∪ U) < val i (T ∪ U)) :
    val i S < val i T := by
  by_contra hnot
  have hle : val i T ≤ val i S := le_of_not_gt hnot
  exact not_lt_of_ge (hcancel.le_union_of_disjoint i hTU hSU hle) hlt

/-- **Observation 1 (Cancelable Disjoint-Union Monotonicity)**: if `S ≤_i T`, `Q ≤_i R`, and
`S ∪ T` is disjoint from `Q ∪ R`, then `S ∪ Q ≤_i T ∪ R`. -/
lemma CancelableVal.union_le_union [DecidableEq γ] [LinearOrder R]
    {val : ι → Finset γ → R} (hcancel : CancelableVal val)
    (i : ι) {S T Q R : Finset γ}
    (hSQ : Disjoint S Q) (hTQ : Disjoint T Q) (hTR : Disjoint T R)
    (hST : val i S ≤ val i T) (hQR : val i Q ≤ val i R) :
    val i (S ∪ Q) ≤ val i (T ∪ R) := by
  have h1 : val i (S ∪ Q) ≤ val i (T ∪ Q) :=
    hcancel.le_union_of_disjoint i hSQ hTQ hST
  have h2 : val i (Q ∪ T) ≤ val i (R ∪ T) :=
    hcancel.le_union_of_disjoint i hTQ.symm hTR.symm hQR
  rw [Finset.union_comm Q T, Finset.union_comm R T] at h2
  exact le_trans h1 h2

/-- Replacing an element `f ∈ S` by a fresh element `g ∉ S` with `val i {g} ≤ val i {f}` weakly
decreases bundle value under cancelability. -/
lemma CancelableVal.insert_sdiff_singleton_le [DecidableEq γ] [LinearOrder R]
    {val : ι → Finset γ → R} (hcancel : CancelableVal val)
    (i : ι) {S : Finset γ} {f g : γ} (hf : f ∈ S) (hg : g ∉ S)
    (hgf : val i {g} ≤ val i {f}) :
    val i (insert g S \ {f}) ≤ val i S := by
  have hfg : f ≠ g := fun h => hg (h ▸ hf)
  have h1 : insert g S \ {f} = {g} ∪ (S.erase f) := by
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, Finset.mem_union,
      Finset.mem_erase]
    constructor
    · rintro ⟨rfl | hxS, hxf⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨hxf, hxS⟩
    · rintro (rfl | ⟨hxf, hxS⟩)
      · exact ⟨Or.inl rfl, hfg.symm⟩
      · exact ⟨Or.inr hxS, hxf⟩
  have h2 : S = {f} ∪ S.erase f := by
    ext x
    simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_erase]
    constructor
    · intro hx
      by_cases hxf : x = f
      · exact Or.inl hxf
      · exact Or.inr ⟨hxf, hx⟩
    · rintro (rfl | ⟨_, hxS⟩)
      · exact hf
      · exact hxS
  have hd1 : Disjoint ({g} : Finset γ) (S.erase f) := by
    rw [Finset.disjoint_singleton_left]
    exact fun h => hg (Finset.mem_of_mem_erase h)
  have hd2 : Disjoint ({f} : Finset γ) (S.erase f) := by
    rw [Finset.disjoint_singleton_left]
    exact Finset.notMem_erase f S
  calc val i (insert g S \ {f})
      = val i ({g} ∪ S.erase f) := by rw [h1]
    _ ≤ val i ({f} ∪ S.erase f) := hcancel.le_union_of_disjoint i hd1 hd2 hgf
    _ = val i S := by rw [← h2]

/-- **Cardinality-Dominance Lemma for Cancelable Monotone Valuations**:
If `S` and `T` are disjoint, `S.card ≤ T.card`, and every item of `S` has singleton value at most
every item of `T`, then `val i S ≤ val i T`. -/
lemma CancelableVal.le_of_card_le_forall_le [DecidableEq γ] [LinearOrder R]
    {val : ι → Finset γ → R} (hmono : MonotoneVal val) (hcancel : CancelableVal val)
    (i : ι) {S T : Finset γ} (hdisj : Disjoint S T) (hcard : S.card ≤ T.card)
    (hdom : ∀ x ∈ S, ∀ y ∈ T, val i {x} ≤ val i {y}) :
    val i S ≤ val i T := by
  induction S using Finset.induction_on generalizing T with
  | empty => exact hmono i (Finset.empty_subset T)
  | @insert x S hxS ih =>
    have hTne : T.Nonempty := by
      have : 0 < T.card := by
        rw [Finset.card_insert_of_notMem hxS] at hcard
        omega
      exact Finset.card_pos.mp this
    obtain ⟨y, hyT⟩ := hTne
    let T' := T.erase y
    have hdisj' : Disjoint S T' :=
      (hdisj.mono_left (Finset.subset_insert x S)).mono_right (Finset.erase_subset y T)
    have hcard' : S.card ≤ T'.card := by
      have h1 := Finset.card_insert_of_notMem hxS
      have h2 := Finset.card_erase_add_one hyT
      dsimp only [T']
      omega
    have hdom' : ∀ a ∈ S, ∀ b ∈ T', val i {a} ≤ val i {b} :=
      fun a ha b hb => hdom a (Finset.mem_insert_of_mem ha) b (Finset.mem_of_mem_erase hb)
    have hST' : val i S ≤ val i T' := ih hdisj' hcard' hdom'
    have hxy : val i {x} ≤ val i {y} := hdom x (Finset.mem_insert_self x S) y hyT
    have hSx : Disjoint S {x} := Finset.disjoint_singleton_right.mpr hxS
    have hT'x : Disjoint T' {x} := by
      rw [Finset.disjoint_singleton_right]
      intro hxT'
      exact Finset.disjoint_left.mp hdisj (Finset.mem_insert_self x S) (Finset.mem_of_mem_erase hxT')
    have hT'y : Disjoint T' {y} := Finset.disjoint_singleton_right.mpr (Finset.notMem_erase y T)
    have hcomb : val i (S ∪ {x}) ≤ val i (T' ∪ {y}) :=
      hcancel.union_le_union i hSx hT'x hT'y hST' hxy
    have hSeq : S ∪ {x} = insert x S := by
      ext a; simp
    have hTeq : T' ∪ {y} = T := by
      ext a
      simp only [T', Finset.mem_union, Finset.mem_erase, Finset.mem_singleton]
      constructor
      · rintro (⟨_, haT⟩ | rfl)
        · exact haT
        · exact hyT
      · intro haT
        by_cases hay : a = y
        · exact Or.inr hay
        · exact Or.inl ⟨hay, haT⟩
    rwa [hSeq, hTeq] at hcomb

/-- **2-Bundle MMS-Feasibility of Cancelable Valuations**:
If `Y₁ ⊔ Y₂ = Z₁ ⊔ Z₂`, then `min (val i Z₁) (val i Z₂) ≤ max (val i Y₁) (val i Y₂)`. -/
lemma CancelableVal.mms_two_bundles [DecidableEq γ] [LinearOrder R]
    {val : ι → Finset γ → R} (hcancel : CancelableVal val) (i : ι)
    {Y₁ Y₂ Z₁ Z₂ : Finset γ}
    (hY : Disjoint Y₁ Y₂) (hZ : Disjoint Z₁ Z₂) (heq : Y₁ ∪ Y₂ = Z₁ ∪ Z₂) :
    min (val i Z₁) (val i Z₂) ≤ max (val i Y₁) (val i Y₂) := by
  by_contra hnot
  have hlt : max (val i Y₁) (val i Y₂) < min (val i Z₁) (val i Z₂) := lt_of_not_ge hnot
  have h1 : val i Y₁ < val i Z₁ := lt_of_le_of_lt (le_max_left _ _) (lt_of_lt_of_le hlt (min_le_left _ _))
  have h2 : val i Y₂ < val i Z₂ := lt_of_le_of_lt (le_max_right _ _) (lt_of_lt_of_le hlt (min_le_right _ _))
  let A := Y₁ ∩ Z₁
  let B := Y₁ ∩ Z₂
  let C := Y₂ ∩ Z₁
  let D := Y₂ ∩ Z₂
  have hY1_eq : Y₁ = B ∪ A := by
    ext x
    simp only [A, B, Finset.mem_union, Finset.mem_inter]
    constructor
    · intro hx
      have hxz : x ∈ Z₁ ∪ Z₂ := heq ▸ Finset.mem_union_left Y₂ hx
      rcases Finset.mem_union.mp hxz with h1 | h2
      · exact Or.inr ⟨hx, h1⟩
      · exact Or.inl ⟨hx, h2⟩
    · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
  have hZ1_eq : Z₁ = C ∪ A := by
    ext x
    simp only [A, C, Finset.mem_union, Finset.mem_inter]
    constructor
    · intro hx
      have hxy : x ∈ Y₁ ∪ Y₂ := heq.symm ▸ Finset.mem_union_left Z₂ hx
      rcases Finset.mem_union.mp hxy with h1 | h2
      · exact Or.inr ⟨h1, hx⟩
      · exact Or.inl ⟨h2, hx⟩
    · rintro (⟨_, hx⟩ | ⟨_, hx⟩) <;> exact hx
  have hY2_eq : Y₂ = C ∪ D := by
    ext x
    simp only [C, D, Finset.mem_union, Finset.mem_inter]
    constructor
    · intro hx
      have hxz : x ∈ Z₁ ∪ Z₂ := heq ▸ Finset.mem_union_right Y₁ hx
      rcases Finset.mem_union.mp hxz with h1 | h2
      · exact Or.inl ⟨hx, h1⟩
      · exact Or.inr ⟨hx, h2⟩
    · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
  have hZ2_eq : Z₂ = B ∪ D := by
    ext x
    simp only [B, D, Finset.mem_union, Finset.mem_inter]
    constructor
    · intro hx
      have hxy : x ∈ Y₁ ∪ Y₂ := heq.symm ▸ Finset.mem_union_right Z₁ hx
      rcases Finset.mem_union.mp hxy with h1 | h2
      · exact Or.inl ⟨h1, hx⟩
      · exact Or.inr ⟨h2, hx⟩
    · rintro (⟨_, hx⟩ | ⟨_, hx⟩) <;> exact hx
  have hBA : Disjoint B A := (hZ.symm.mono_left Finset.inter_subset_right).mono_right Finset.inter_subset_right
  have hCA : Disjoint C A := (hY.symm.mono_left Finset.inter_subset_left).mono_right Finset.inter_subset_left
  have hCD : Disjoint C D := (hZ.mono_left Finset.inter_subset_right).mono_right Finset.inter_subset_right
  have hBD : Disjoint B D := (hY.mono_left Finset.inter_subset_left).mono_right Finset.inter_subset_left
  rw [hY1_eq, hZ1_eq] at h1
  rw [hY2_eq, hZ2_eq] at h2
  have hBC : val i B < val i C := hcancel.lt_of_union_lt_union i hBA hCA h1
  have hCB : val i C < val i B := hcancel.lt_of_union_lt_union i hCD hBD h2
  exact lt_asymm hBC hCB

end CancelableAlgebra

section BitmaskNonDegeneracy

variable {γ R : Type*}

private lemma sum_two_pow_lt (k : ℕ) : ∑ i ∈ Finset.range k, 2 ^ i < 2 ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, pow_succ]
    omega

/-- Binary bitmask of a subset `S : Finset γ` under an indexing `e : γ ≃ Fin (Fintype.card γ)`. -/
def bitmask [Fintype γ] (e : γ ≃ Fin (Fintype.card γ)) (S : Finset γ) : ℕ :=
  ∑ g ∈ S, 2 ^ (e g).val

lemma bitmask_empty [Fintype γ] (e : γ ≃ Fin (Fintype.card γ)) :
    bitmask e ∅ = 0 := by
  simp [bitmask]

lemma bitmask_mono [Fintype γ] (e : γ ≃ Fin (Fintype.card γ)) {S T : Finset γ} (h : S ⊆ T) :
    bitmask e S ≤ bitmask e T :=
  Finset.sum_le_sum_of_subset h

lemma bitmask_injective [Fintype γ] [DecidableEq γ] (e : γ ≃ Fin (Fintype.card γ)) :
    Function.Injective (bitmask e) := by
  intro S T heq
  by_contra hne
  have hsymm : ((S \ T) ∪ (T \ S)).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty, Finset.union_eq_empty] at hemp
    exact hne (Finset.Subset.antisymm (Finset.sdiff_eq_empty_iff_subset.mp hemp.1)
      (Finset.sdiff_eq_empty_iff_subset.mp hemp.2))
  obtain ⟨g₀, hg₀_mem, hg₀_max⟩ :=
    Finset.exists_max_image ((S \ T) ∪ (T \ S)) (fun g => (e g).val) hsymm
  have hsum_split : ∀ A B : Finset γ,
      bitmask e A = bitmask e (A \ B) + bitmask e (A ∩ B) := by
    intro A B
    unfold bitmask
    have hsub : A ∩ B ⊆ A := Finset.inter_subset_left
    have heq' : A \ (A ∩ B) = A \ B := by
      ext x; simp
    rw [← heq']
    exact (Finset.sum_sdiff hsub).symm
  have hST : bitmask e (S \ T) = bitmask e (T \ S) := by
    have h1 := hsum_split S T
    have h2 := hsum_split T S
    rw [Finset.inter_comm T S] at h2
    omega
  have hbound : ∀ (U : Finset γ) (k : ℕ), (∀ x ∈ U, (e x).val < k) → bitmask e U < 2 ^ k := by
    intro U k hk
    have hle : bitmask e U ≤ ∑ i ∈ Finset.range k, 2 ^ i := by
      unfold bitmask
      have h1 : ∑ x ∈ U, 2 ^ (e x).val = ∑ i ∈ U.image (fun x => (e x).val), 2 ^ i := by
        rw [Finset.sum_image]
        intro a _ b _ hab
        exact e.injective (Fin.ext hab)
      rw [h1]
      apply Finset.sum_le_sum_of_subset
      intro i hi
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hi
      exact Finset.mem_range.mpr (hk x hx)
    exact lt_of_le_of_lt hle (sum_two_pow_lt k)
  rcases Finset.mem_union.mp hg₀_mem with hg₀S | hg₀T
  · have hge : 2 ^ (e g₀).val ≤ bitmask e (S \ T) :=
      Finset.single_le_sum (f := fun g => 2 ^ (e g).val) (fun _ _ => Nat.zero_le _) hg₀S
    have hlt : bitmask e (T \ S) < 2 ^ (e g₀).val := by
      apply hbound (T \ S) (e g₀).val
      intro x hx
      have hle : (e x).val ≤ (e g₀).val := hg₀_max x (Finset.mem_union_right _ hx)
      have hne_xg : x ≠ g₀ := by
        intro h
        subst h
        exact (Finset.mem_sdiff.mp hx).2 (Finset.mem_sdiff.mp hg₀S).1
      have hne_val : (e x).val ≠ (e g₀).val := fun h => hne_xg (e.injective (Fin.ext h))
      omega
    omega
  · have hge : 2 ^ (e g₀).val ≤ bitmask e (T \ S) :=
      Finset.single_le_sum (f := fun g => 2 ^ (e g).val) (fun _ _ => Nat.zero_le _) hg₀T
    have hlt : bitmask e (S \ T) < 2 ^ (e g₀).val := by
      apply hbound (S \ T) (e g₀).val
      intro x hx
      have hle : (e x).val ≤ (e g₀).val := hg₀_max x (Finset.mem_union_left _ hx)
      have hne_xg : x ≠ g₀ := by
        intro h
        subst h
        exact (Finset.mem_sdiff.mp hx).2 (Finset.mem_sdiff.mp hg₀T).1
      have hne_val : (e x).val ≠ (e g₀).val := fun h => hne_xg (e.injective (Fin.ext h))
      omega
    omega

/-- Lexicographic non-degenerate lift of a single set valuation `v₀ : Finset γ → R` to `R ×ₗ ℕ`. -/
def bitmaskVal [Fintype γ] (e : γ ≃ Fin (Fintype.card γ)) (v₀ : Finset γ → R)
    (S : Finset γ) : R ×ₗ ℕ :=
  toLex (v₀ S, bitmask e S)

lemma bitmaskVal_injective [Fintype γ] [DecidableEq γ]
    (e : γ ≃ Fin (Fintype.card γ)) (v₀ : Finset γ → R) :
    Function.Injective (bitmaskVal e v₀) := by
  intro S T h
  have h2 : bitmask e S = bitmask e T := congrArg (fun p => (ofLex p).2) h
  exact bitmask_injective e h2

lemma bitmaskVal_mono [Fintype γ] [PartialOrder R]
    (e : γ ≃ Fin (Fintype.card γ)) {v₀ : Finset γ → R}
    (hmono : ∀ ⦃S T : Finset γ⦄, S ⊆ T → v₀ S ≤ v₀ T)
    {S T : Finset γ} (hST : S ⊆ T) :
    bitmaskVal e v₀ S ≤ bitmaskVal e v₀ T := by
  rw [bitmaskVal, bitmaskVal, Prod.Lex.le_iff]
  by_cases hEq : v₀ S = v₀ T
  · exact Or.inr ⟨hEq, bitmask_mono e hST⟩
  · exact Or.inl (lt_of_le_of_ne (hmono hST) hEq)

lemma bitmaskVal_le_fst [Fintype γ] [Preorder R]
    (e : γ ≃ Fin (Fintype.card γ)) {v₀ : Finset γ → R} {S T : Finset γ}
    (h : bitmaskVal e v₀ S ≤ bitmaskVal e v₀ T) :
    v₀ S ≤ v₀ T := by
  rw [bitmaskVal, bitmaskVal, Prod.Lex.le_iff] at h
  rcases h with hlt | ⟨heq, _⟩
  · exact le_of_lt hlt
  · exact le_of_eq heq

lemma bitmaskVal_ssubset_lt [Fintype γ] [DecidableEq γ] [LinearOrder R]
    (e : γ ≃ Fin (Fintype.card γ)) {v₀ : Finset γ → R}
    (hmono : ∀ ⦃S T : Finset γ⦄, S ⊆ T → v₀ S ≤ v₀ T)
    {S T : Finset γ} (hST : S ⊂ T) :
    bitmaskVal e v₀ S < bitmaskVal e v₀ T :=
  lt_of_le_of_ne (bitmaskVal_mono e hmono hST.subset)
    (fun h => hST.ne (bitmaskVal_injective e v₀ h))

end BitmaskNonDegeneracy

/-! ## Section 2: Breakthrough I — All-But-One IDO + 1 Arbitrary Monotone Agent -/

section AllButOneIDO

variable {ι γ R : Type*}

/-- Subset-restricted envy-cycle elimination: eliminate directed cycles in the envy graph
restricted to a subset of agents `S : ι → Prop` (edges `i → j` only when `S i` and `i` envies `j`).
Every agent outside `S` keeps their exact bundle, every agent in `S` weakly improves, and the
restricted envy graph becomes acyclic. -/
lemma restrictedEnvyCycleElimination [Fintype ι] [DecidableEq ι]
    [AddCommMonoid R] [LinearOrder R] [IsOrderedCancelAddMonoid R]
    (val : ι → Finset γ → R) (S : ι → Prop) [DecidablePred S] (A : PartialAlloc ι γ) :
    ∃ σ : Equiv.Perm ι,
      (∀ i, ¬ S i → σ i = i) ∧
      (∀ i, val i (A.bundle i) ≤ val i ((A.permute σ).bundle i)) ∧
      (∀ x, ¬ Relation.TransGen (fun i j => S i ∧ Envies val (A.permute σ) i j) x x) := by
  classical
  let feasible : Finset (Equiv.Perm ι) :=
    Finset.univ.filter (fun σ =>
      (∀ i, ¬ S i → σ i = i) ∧
      (∀ i, val i (A.bundle i) ≤ val i ((A.permute σ).bundle i)))
  have hne : feasible.Nonempty := by
    refine ⟨Equiv.refl ι, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ _ => rfl, fun i => ?_⟩⟩
    simp
  obtain ⟨σ, hσ_mem, hσ_max⟩ :=
    feasible.exists_max_image (fun σ => ∑ i ∈ Finset.univ.filter S, val i ((A.permute σ).bundle i)) hne
  obtain ⟨hσ_fix, hσ_imp⟩ := (Finset.mem_filter.mp hσ_mem).2
  refine ⟨σ, hσ_fix, hσ_imp, ?_⟩
  let B := A.permute σ
  let r : ι → ι → Prop := fun i j => S i ∧ Envies val B i j
  have hirr : ∀ i, ¬ r i i := fun i h => envies_irrefl val B i h.2
  intro x hloop
  obtain ⟨c, hnodup, _, hcyc⟩ := exists_simple_cycle_of_transGen hirr hloop
  have hc_in_S : ∀ i ∈ c, S i := by
    intro i hi
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hi
    exact (hcyc.2 k hk).1
  have hcyc_env : IsDirectedCycle (Envies val B) c :=
    ⟨hcyc.1, fun k hk => (hcyc.2 k hk).2⟩
  let σ' : Equiv.Perm ι := σ * c.formPerm
  have hperm_eq : A.permute σ' = rotateCycle B c := by
    unfold rotateCycle B
    rw [PartialAlloc.permute_mul]
  have hσ'_fix : ∀ i, ¬ S i → σ' i = i := by
    intro i hi
    have hi_not_c : i ∉ c := fun h => hi (hc_in_S i h)
    change σ (c.formPerm i) = i
    rw [List.formPerm_apply_of_notMem hi_not_c]
    exact hσ_fix i hi
  have hσ'_imp : ∀ i, val i (A.bundle i) ≤ val i ((A.permute σ').bundle i) := by
    intro i
    rw [hperm_eq]
    exact le_trans (hσ_imp i) (rotateCycle_le hnodup hcyc_env i)
  have hσ'_mem : σ' ∈ feasible :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ σ', hσ'_fix, hσ'_imp⟩
  have hlt :
      ∑ i ∈ Finset.univ.filter S, val i ((A.permute σ).bundle i) <
      ∑ i ∈ Finset.univ.filter S, val i ((A.permute σ').bundle i) := by
    rw [hperm_eq]
    apply Finset.sum_lt_sum
    · intro i _
      exact rotateCycle_le hnodup hcyc_env i
    · have hc0 : c[0]'hcyc.1 ∈ c := List.getElem_mem hcyc.1
      refine ⟨c[0]'hcyc.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc_in_S _ hc0⟩, ?_⟩
      exact rotateCycle_lt_of_mem hnodup hcyc_env hc0
  exact not_lt_of_ge (hσ_max σ' hσ'_mem) hlt

/-- Extract a simple (`Nodup`) directed path from `s` to `t` given `Relation.ReflTransGen r s t`
in an acyclic relation `r`. -/
private lemma exists_simple_path_of_reflTransGen {r : ι → ι → Prop}
    (hacyc : ∀ i, ¬ Relation.TransGen r i i) {s t : ι}
    (h : Relation.ReflTransGen r s t) :
    ∃ p : List ι, p.Nodup ∧ ∃ hlen : 0 < p.length,
      p[0]'hlen = s ∧
      p[p.length - 1]'(Nat.sub_lt hlen Nat.zero_lt_one) = t ∧
      ∀ k (hk : k + 1 < p.length), r p[k] p[k + 1] := by
  have hwalk : ∀ a b, Relation.ReflTransGen r a b →
      ∃ p : List ι, ∃ hlen : 0 < p.length,
        p[0]'hlen = a ∧
        p[p.length - 1]'(Nat.sub_lt hlen Nat.zero_lt_one) = b ∧
        ∀ k (hk : k + 1 < p.length), r p[k] p[k + 1] := by
    intro a b hab
    induction hab with
    | refl =>
      exact ⟨[a], by simp, rfl, rfl, fun k hk => by simp at hk⟩
    | @tail b c _ hbc ih =>
      obtain ⟨p, hlen, h0, hlast, hsteps⟩ := ih
      refine ⟨p ++ [c], by simp, ?_, ?_, ?_⟩
      · rw [List.getElem_append_left hlen]
        exact h0
      · simp only [List.length_append, List.length_singleton, Nat.add_sub_cancel]
        rw [List.getElem_append_right le_rfl]
        simp
      · intro k hk
        simp only [List.length_append, List.length_singleton] at hk
        by_cases hk' : k + 1 < p.length
        · rw [List.getElem_append_left (by omega), List.getElem_append_left hk']
          exact hsteps k hk'
        · have hkeq : k = p.length - 1 := by omega
          subst hkeq
          rw [List.getElem_append_left (by omega)]
          have hidx : p.length - 1 + 1 = p.length := by omega
          simp only [hidx, List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_singleton]
          rwa [hlast]
  obtain ⟨p, hlen, h0, hlast, hsteps⟩ := hwalk s t h
  have hnodup : p.Nodup := by
    rw [List.nodup_iff_injective_getElem]
    intro ⟨a, ha⟩ ⟨b, hb⟩ hab
    dsimp only at hab
    by_contra hne
    have hab_ne : a ≠ b := fun h' => hne (Fin.ext h')
    wlog hlt : a < b generalizing a b ha hb
    · exact this b hb a ha hab.symm (fun h' => hne h'.symm) (Ne.symm hab_ne) (by omega)
    have htrans : ∀ d, (hd : a + d ≤ b) → 0 < d →
        Relation.TransGen r (p[a]'ha) (p[a + d]'(by omega)) := by
      intro d
      induction d with
      | zero => intro _ hpos; omega
      | succ d ih =>
        intro hle _
        by_cases hd0 : d = 0
        · subst hd0
          exact Relation.TransGen.single (hsteps a (by omega))
        · have hprev := ih (by omega) (by omega)
          have hstep := hsteps (a + d) (by omega)
          exact Relation.TransGen.tail hprev hstep
    have hloop : Relation.TransGen r (p[a]'ha) (p[b]'hb) := by
      have h' := htrans (b - a) (by omega) (by omega)
      have hidx : a + (b - a) = b := by omega
      simpa [hidx] using h'
    rw [hab] at hloop
    exact hacyc p[b] hloop
  exact ⟨p, hnodup, hlen, h0, hlast, hsteps⟩

/-- **All-But-One IDO Predicate (Cancelable Monotone General Form)**:
With respect to an ordering `π : Fin m ≃ γ` of goods, every agent `i ≠ a₀` values singletons
non-increasingly along `π` (`p ≤ q → val i {π q} ≤ val i {π p}`). Agent `a₀` is completely
unconstrained beyond monotonicity! -/
def IsAllButOneIDO [Fintype γ] [Preorder R]
    (val : ι → Finset γ → R) (a₀ : ι) (π : Fin (Fintype.card γ) ≃ γ) : Prop :=
  ∀ i, i ≠ a₀ → ∀ p q : Fin (Fintype.card γ), p ≤ q → val i {π q} ≤ val i {π p}

/-- Additive version of `IsAllButOneIDO`: every agent `i ≠ a₀` orders items antitonely along `π`. -/
def IsAllButOneIDOAdditive [Fintype γ] [Preorder R]
    (v : ι → γ → R) (a₀ : ι) (π : Fin (Fintype.card γ) ≃ γ) : Prop :=
  ∀ i, i ≠ a₀ → ∀ p q : Fin (Fintype.card γ), p ≤ q → v i (π q) ≤ v i (π p)

/-- **All-But-One Positive-IDO Predicate (Additive)**:
Every agent `i ≠ a₀` orders their *positively valued* goods antitonely along `π`.
Strictly subsumes both IDO and all restricted additive (`v i g ∈ {0, w g}`) / scaled restricted
additive (`v i g ∈ {0, c i * w g}`) valuations. -/
def IsAllButOnePosIDO [Fintype γ] [Preorder R] [Zero R]
    (v : ι → γ → R) (a₀ : ι) (π : Fin (Fintype.card γ) ≃ γ) : Prop :=
  ∀ i, i ≠ a₀ → ∀ p q : Fin (Fintype.card γ), p ≤ q →
    0 < v i (π p) → 0 < v i (π q) → v i (π q) ≤ v i (π p)

/-- Restricted additive valuations: each good `g` has an intrinsic value `w g ≥ 0`, and every agent
`i` values `g` at either `0` or `w g`. -/
def IsRestrictedAdditive [Zero R] (v : ι → γ → R) : Prop :=
  ∃ w : γ → R, ∀ i g, v i g = 0 ∨ v i g = w g

/-- **Breakthrough Theorem I (General Cancelable + 1 Arbitrary Monotone → Exact `EFX0`)**:
For any finite set of agents `ι` with a distinguished agent `a₀`, if every `i ≠ a₀` has a
cancelable monotone IDO valuation along a common good ordering `π`, and `a₀` has an *arbitrary*
monotone valuation (not necessarily additive, submodular, or cancelable), then there exists a
complete exact `EFX0` allocation. -/
theorem exists_complete_isEFX0_allButOneIDO [Fintype ι] [DecidableEq ι]
    [Fintype γ] [DecidableEq γ]
    [AddCommMonoid R] [LinearOrder R] [IsOrderedCancelAddMonoid R]
    {val : ι → Finset γ → R} {a₀ : ι} {π : Fin (Fintype.card γ) ≃ γ}
    (hmono : MonotoneVal val)
    (hcancel : ∀ i, i ≠ a₀ → ∀ (S T : Finset γ) (g : γ),
      g ∉ S → g ∉ T → val i (insert g S) < val i (insert g T) → val i S < val i T)
    (hido : IsAllButOneIDO val a₀ π) :
    ∃ A : PartialAlloc ι γ, A.IsComplete ∧ IsEFX0 val A := by
  classical
  let m := Fintype.card γ
  -- Helper: cancelability for i ≠ a₀ implies insert_sdiff_singleton_le for i ≠ a₀
  have hcancel_swap : ∀ i, i ≠ a₀ → ∀ {S : Finset γ} {f g : γ},
      f ∈ S → g ∉ S → val i {g} ≤ val i {f} → val i (insert g S \ {f}) ≤ val i S := by
    intro i hi S f g hf hg hgf
    let val' : Unit → Finset γ → R := fun _ => val i
    have hc' : CancelableVal val' := fun _ S T x hS hT hlt => hcancel i hi S T x hS hT hlt
    exact hc'.insert_sdiff_singleton_le () hf hg hgf
  -- Inductive invariant: for every k ≤ m, there is an EFX0 partial allocation allocating
  -- exactly `{π t | t.val < k}`.
  have hstep : ∀ k : ℕ, k ≤ m →
      ∃ A : PartialAlloc ι γ,
        (∀ x, x ∈ A.allocated ↔ (π.symm x).val < k) ∧ IsEFX0 val A := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨PartialAlloc.empty, ?_, isEFX0_empty val⟩
      intro x
      simp
    | succ k ih =>
      intro hk
      obtain ⟨A, halloc, hEFX⟩ := ih (Nat.le_of_succ_le hk)
      -- Eliminate cycles in the restricted envy graph H (edges only from i ≠ a₀)
      obtain ⟨σ, hσ_fix, hσ_imp, hH_acyc⟩ :=
        restrictedEnvyCycleElimination val (fun i => i ≠ a₀) A
      let B := A.permute σ
      have hB_EFX : IsEFX0 val B := hEFX.permute hσ_imp
      have hB_alloc : ∀ x, x ∈ B.allocated ↔ (π.symm x).val < k := by
        intro x
        rw [PartialAlloc.allocated_permute]
        exact halloc x
      let g : γ := π ⟨k, hk⟩
      have hg_pool : g ∈ B.pool := by
        rw [PartialAlloc.mem_pool_iff]
        intro i hi
        have hmem : g ∈ B.allocated := B.bundle_subset_allocated i hi
        have hlt := (hB_alloc g).mp hmem
        simp [g] at hlt
      have hg_not_bundle : ∀ i, g ∉ B.bundle i := fun i => B.not_mem_bundle_of_mem_pool hg_pool i
      have hg_le_bundle : ∀ i, i ≠ a₀ → ∀ j, ∀ f ∈ B.bundle j, val i {g} ≤ val i {f} := by
        intro i hi j f hf
        have hfk : (π.symm f).val < k := (hB_alloc f).mp (B.bundle_subset_allocated j hf)
        have hle : π.symm f ≤ ⟨k, hk⟩ := Fin.le_def.mpr (Nat.le_of_lt hfk)
        simpa [g] using hido i hi (π.symm f) ⟨k, hk⟩ hle
      -- Helper: adding g to bundle of any agent s with no incoming H-edge preserves IDO EFX0 vs s
      have hido_ok : ∀ s, (∀ i, i ≠ a₀ → ¬ Envies val B i s) →
          ∀ i, i ≠ a₀ → ∀ f ∈ insert g (B.bundle s),
            val i (insert g (B.bundle s) \ {f}) ≤ val i (B.bundle i) := by
        intro s hs i hi f hf
        have hle_si : val i (B.bundle s) ≤ val i (B.bundle i) :=
          le_of_not_gt (hs i hi)
        by_cases hfg : f = g
        · subst hfg
          have hsd : insert g (B.bundle s) \ {g} = B.bundle s := by
            rw [Finset.sdiff_singleton_eq_erase, Finset.erase_insert (hg_not_bundle s)]
          rw [hsd]
          exact hle_si
        · have hfB : f ∈ B.bundle s := by
            rcases Finset.mem_insert.mp hf with rfl | h
            · exact absurd rfl hfg
            · exact h
          exact le_trans (hcancel_swap i hi hfB (hg_not_bundle s) (hg_le_bundle i hi s f hfB)) hle_si
      -- Helper: allocating g updates `allocated` to `< k + 1`
      have halloc_give : ∀ u, ∀ x, x ∈ (B.give u g hg_pool).allocated ↔ (π.symm x).val < k + 1 := by
        intro u x
        rw [PartialAlloc.mem_allocated_iff]
        constructor
        · rintro ⟨j, hj⟩
          by_cases hju : j = u
          · subst hju
            rw [PartialAlloc.bundle_give_self] at hj
            rcases Finset.mem_insert.mp hj with rfl | hxB
            · simp [g]
            · exact Nat.lt_succ_of_lt ((hB_alloc x).mp (B.bundle_subset_allocated j hxB))
          · rw [PartialAlloc.bundle_give_ne B u g hg_pool hju] at hj
            exact Nat.lt_succ_of_lt ((hB_alloc x).mp (B.bundle_subset_allocated j hj))
        · intro hxk
          by_cases hxeq : (π.symm x).val = k
          · have hxg : x = g := by
              have hfin : π.symm x = ⟨k, hk⟩ := Fin.ext hxeq
              simpa [g] using congrArg π hfin
            subst hxg
            exact ⟨u, by simp⟩
          · have hxlt : (π.symm x).val < k := by omega
            obtain ⟨j, hj⟩ := (B.mem_allocated_iff x).mp ((hB_alloc x).mpr hxlt)
            refine ⟨j, ?_⟩
            by_cases hju : j = u
            · subst hju
              simp [hj]
            · rw [PartialAlloc.bundle_give_ne B u g hg_pool hju]
              exact hj
      let H : ι → ι → Prop := fun i j => i ≠ a₀ ∧ Envies val B i j
      -- Case split on whether a₀ has in-degree 0 in H
      by_cases ha0_src : ∀ i, ¬ H i a₀
      · -- Case 1: a₀ is a source in H → give g to a₀
        refine ⟨B.give a₀ g hg_pool, halloc_give a₀, ?_⟩
        intro i j f hf
        by_cases hja : j = a₀
        · subst hja
          rw [PartialAlloc.bundle_give_self] at hf ⊢
          by_cases hia : i = j
          · subst hia
            rw [PartialAlloc.bundle_give_self]
            exact hmono i Finset.sdiff_subset
          · rw [PartialAlloc.bundle_give_ne B j g hg_pool hia]
            exact hido_ok j (fun u hu hE => ha0_src u ⟨hu, hE⟩) i hia f hf
        · rw [PartialAlloc.bundle_give_ne B a₀ g hg_pool hja] at hf ⊢
          have hge_i : val i (B.bundle i) ≤ val i ((B.give a₀ g hg_pool).bundle i) := by
            by_cases hia : i = a₀
            · subst hia; exact hmono i (by simp)
            · simp [hia]
          exact le_trans (hB_EFX i j f hf) hge_i
      · -- Case 2: a₀ has an incoming edge in H; find source s reaching a₀
        obtain ⟨s, hs_src, hs_reach⟩ := exists_source_reaching_of_acyclic hH_acyc a₀
        obtain ⟨p, hnodup, hplen, hp0, hplast, hpsteps⟩ :=
          exists_simple_path_of_reflTransGen hH_acyc hs_reach
        have hs_ne : s ≠ a₀ := by
          intro heq
          subst heq
          exact ha0_src hs_src
        have hs_unenv : ∀ i, i ≠ a₀ → ¬ Envies val B i s :=
          fun i hi hE => hs_src i ⟨hi, hE⟩
        by_cases h0_env : ∀ f ∈ insert g (B.bundle s),
            val a₀ (insert g (B.bundle s) \ {f}) ≤ val a₀ (B.bundle a₀)
        · -- Subcase 2a: a₀ does not EFX0-envy B_s ∪ {g} → give g to s
          refine ⟨B.give s g hg_pool, halloc_give s, ?_⟩
          intro i j f hf
          by_cases hjs : j = s
          · subst hjs
            rw [PartialAlloc.bundle_give_self] at hf ⊢
            by_cases hia : i = a₀
            · subst hia
              rw [PartialAlloc.bundle_give_ne B j g hg_pool (Ne.symm hs_ne)]
              exact h0_env f hf
            · have hge_i : val i (B.bundle i) ≤ val i ((B.give j g hg_pool).bundle i) := by
                by_cases hij : i = j
                · subst hij; exact hmono i (by simp)
                · simp [hij]
              exact le_trans (hido_ok j hs_unenv i hia f hf) hge_i
          · rw [PartialAlloc.bundle_give_ne B s g hg_pool hjs] at hf ⊢
            have hge_i : val i (B.bundle i) ≤ val i ((B.give s g hg_pool).bundle i) := by
              by_cases his : i = s
              · subst his; exact hmono i (by simp)
              · simp [his]
            exact le_trans (hB_EFX i j f hf) hge_i
        · -- Subcase 2b: a₀ EFX0-envies B_s ∪ {g}; rotate along path p and give B_s ∪ {g} to a₀!
          push Not at h0_env
          obtain ⟨f₀, hf₀, hf₀_lt⟩ := h0_env
          have h0_imp : val a₀ (B.bundle a₀) < val a₀ (insert g (B.bundle s)) :=
            lt_of_lt_of_le hf₀_lt (hmono a₀ Finset.sdiff_subset)
          let C := (B.give s g hg_pool).permute p.formPerm
          refine ⟨C, ?_, ?_⟩
          · intro x
            rw [PartialAlloc.allocated_permute]
            exact halloc_give s x
          · -- Key facts about p.formPerm
            have hplen2 : 2 ≤ p.length := by
              by_contra hlt2
              have hl1 : p.length = 1 := by omega
              have h0eq : p[0]'hplen = p[p.length - 1]'(Nat.sub_lt hplen Nat.zero_lt_one) := by
                congr 1; omega
              rw [hp0, hplast] at h0eq
              exact hs_ne h0eq
            have hfp_a0 : p.formPerm a₀ = s := by
              have hidx : p.length - 1 < p.length := Nat.sub_lt hplen Nat.zero_lt_one
              have hfp := List.formPerm_apply_getElem p hnodup (p.length - 1) hidx
              have hmod : (p.length - 1 + 1) % p.length = 0 := by
                have : p.length - 1 + 1 = p.length := by omega
                rw [this, Nat.mod_self]
              simp only [hmod, hp0, hplast] at hfp
              exact hfp
            have hC_a0 : C.bundle a₀ = insert g (B.bundle s) := by
              simp [C, hfp_a0]
            have hC_ge_ido : ∀ i, i ≠ a₀ → val i (B.bundle i) ≤ val i (C.bundle i) := by
              intro i hi
              by_cases himem : i ∈ p
              · obtain ⟨r, hr, rfl⟩ := List.getElem_of_mem himem
                have hr_ne : r ≠ p.length - 1 := by
                  intro hreq
                  have : p[r] = a₀ := by
                    simpa [hreq] using hplast
                  exact hi this
                have hr1 : r + 1 < p.length := by omega
                have hfp := List.formPerm_apply_getElem p hnodup r hr
                have hmod : (r + 1) % p.length = r + 1 := Nat.mod_eq_of_lt hr1
                simp only [hmod] at hfp
                have hnext_ne_s : p[r + 1] ≠ s := by
                  intro hEq
                  rw [← hp0] at hEq
                  have hinj := List.nodup_iff_injective_getElem.mp hnodup
                  have h0eq : (⟨r + 1, hr1⟩ : Fin p.length) = ⟨0, hplen⟩ := hinj hEq
                  have : r + 1 = 0 := congrArg Fin.val h0eq
                  omega
                have hcb : C.bundle p[r] = B.bundle p[r + 1] := by
                  change (B.give s g hg_pool).bundle (p.formPerm p[r]) = B.bundle p[r + 1]
                  rw [hfp, PartialAlloc.bundle_give_ne B s g hg_pool hnext_ne_s]
                rw [hcb]
                exact le_of_lt (hpsteps r hr1).2
              · have hfp := List.formPerm_apply_of_notMem himem
                have hine_s : i ≠ s := fun h => himem (h ▸ hp0 ▸ List.getElem_mem hplen)
                have hcb : C.bundle i = B.bundle i := by
                  change (B.give s g hg_pool).bundle (p.formPerm i) = B.bundle i
                  rw [hfp, PartialAlloc.bundle_give_ne B s g hg_pool hine_s]
                rw [hcb]
            -- Verify EFX0 of C!
            intro i j f hf
            by_cases hja : j = a₀
            · subst hja
              rw [hC_a0] at hf ⊢
              by_cases hia : i = j
              · subst hia
                rw [hC_a0]
                exact hmono i Finset.sdiff_subset
              · exact le_trans (hido_ok s hs_unenv i hia f hf) (hC_ge_ido i hia)
            · have hfp_ne_s : p.formPerm j ≠ s := by
                intro hEq
                exact hja (p.formPerm.injective (hEq.trans hfp_a0.symm))
              have hCj : C.bundle j = B.bundle (p.formPerm j) := by
                change (B.give s g hg_pool).bundle (p.formPerm j) = B.bundle (p.formPerm j)
                exact PartialAlloc.bundle_give_ne B s g hg_pool hfp_ne_s
              rw [hCj] at hf ⊢
              by_cases hia : i = a₀
              · subst hia
                rw [hC_a0]
                exact le_trans (hB_EFX i (p.formPerm j) f hf) (le_of_lt h0_imp)
              · exact le_trans (hB_EFX i (p.formPerm j) f hf) (hC_ge_ido i hia)
  obtain ⟨A, halloc, hEFX⟩ := hstep m le_rfl
  refine ⟨A, ?_, hEFX⟩
  rw [PartialAlloc.isComplete_iff]
  intro g
  exact (A.mem_allocated_iff g).mp ((halloc g).mpr (π.symm g).isLt)

/-- **Additive Corollary of Breakthrough I**:
For any `n ≥ 1`, any `m`, if `n - 1` agents have nonnegative additive IDO valuations along `π`
and agent `a₀` has an arbitrary nonnegative additive valuation, a complete exact `EFX0` allocation
always exists. -/
theorem exists_complete_isEFX0_allButOneIDO_additive [Fintype ι] [DecidableEq ι]
    [Fintype γ] [DecidableEq γ]
    [AddCommMonoid R] [LinearOrder R] [IsOrderedCancelAddMonoid R]
    {v : ι → γ → R} {a₀ : ι} {π : Fin (Fintype.card γ) ≃ γ}
    (hv : NonnegVal v) (hido : IsAllButOneIDOAdditive v a₀ π) :
    ∃ A : PartialAlloc ι γ, A.IsComplete ∧ IsEFX0 (bundleVal v) A :=
  exists_complete_isEFX0_allButOneIDO (monotoneVal_bundleVal hv)
    (fun i _ => cancelableVal_bundleVal v i)
    (fun i hi p q hpq => by simpa [bundleVal_singleton] using hido i hi p q hpq)

/-- **`n = 4` Corollary of Breakthrough I**:
Every 4-agent additive instance where 3 agents share a common item ordering and the 4th agent has
an arbitrary additive valuation admits a complete exact `EFX0` allocation. -/
theorem exists_complete_isEFX0_four_threeIDO_oneArbitrary
    [Fintype γ] [DecidableEq γ]
    [AddCommMonoid R] [LinearOrder R] [IsOrderedCancelAddMonoid R]
    {v : Fin 4 → γ → R} {a₀ : Fin 4} {π : Fin (Fintype.card γ) ≃ γ}
    (hv : NonnegVal v) (hido : IsAllButOneIDOAdditive v a₀ π) :
    ∃ A : PartialAlloc (Fin 4) γ, A.IsComplete ∧ IsEFX0 (bundleVal v) A :=
  exists_complete_isEFX0_allButOneIDO_additive hv hido

/-- **Breakthrough Theorem Ib (All-But-One Positive-IDO + 1 Arbitrary Monotone → Exact `IsEFX`)**:
If `n - 1` agents have nonnegative additive positive-IDO valuations along `π` (strictly subsuming
all restricted additive valuations `v i g ∈ {0, w g}` and scaled restricted additive valuations)
and agent `a₀` has an arbitrary nonnegative additive valuation, a complete exact `IsEFX`
(positive-item EFX) allocation always exists. -/
theorem exists_complete_isEFX_allButOnePosIDO_additive [Fintype ι] [DecidableEq ι]
    [Fintype γ] [DecidableEq γ]
    [AddCommMonoid R] [LinearOrder R] [IsOrderedCancelAddMonoid R]
    {v : ι → γ → R} {a₀ : ι} {π : Fin (Fintype.card γ) ≃ γ}
    (hv : NonnegVal v) (hpido : IsAllButOnePosIDO v a₀ π) :
    ∃ A : PartialAlloc ι γ, A.IsComplete ∧ IsEFX (bundleVal v) A := by
  classical
  let m := Fintype.card γ
  let val := bundleVal v
  have hmono : MonotoneVal val := monotoneVal_bundleVal hv
  have hstep : ∀ k : ℕ, k ≤ m →
      ∃ A : PartialAlloc ι γ,
        (∀ x, x ∈ A.allocated ↔ (π.symm x).val < k) ∧ IsEFX val A := by
    intro k
    induction k with
    | zero =>
      intro _
      exact ⟨PartialAlloc.empty, fun x => by simp, isEFX_empty val⟩
    | succ k ih =>
      intro hk
      obtain ⟨A, halloc, hEFX⟩ := ih (Nat.le_of_succ_le hk)
      obtain ⟨σ, _, hσ_imp, hH_acyc⟩ :=
        restrictedEnvyCycleElimination val (fun i => i ≠ a₀) A
      let B := A.permute σ
      have hB_EFX : IsEFX val B := hEFX.permute hσ_imp
      have hB_alloc : ∀ x, x ∈ B.allocated ↔ (π.symm x).val < k := by
        intro x; rw [PartialAlloc.allocated_permute]; exact halloc x
      let g : γ := π ⟨k, hk⟩
      have hg_pool : g ∈ B.pool := by
        rw [PartialAlloc.mem_pool_iff]
        intro i hi
        have hlt := (hB_alloc g).mp (B.bundle_subset_allocated i hi)
        simp [g] at hlt
      have hg_not_bundle : ∀ i, g ∉ B.bundle i := fun i => B.not_mem_bundle_of_mem_pool hg_pool i
      have hpos_ok : ∀ s, (∀ i, i ≠ a₀ → ¬ Envies val B i s) →
          ∀ i, i ≠ a₀ → ∀ f ∈ insert g (B.bundle s),
            val i (insert g (B.bundle s) \ {f}) < val i (insert g (B.bundle s)) →
            val i (insert g (B.bundle s) \ {f}) ≤ val i (B.bundle i) := by
        intro s hs i hi f hf hlt
        have hf_pos : 0 < v i f := (bundleVal_sdiff_singleton_lt_iff v i hf).mp hlt
        have hle_si : val i (B.bundle s) ≤ val i (B.bundle i) := le_of_not_gt (hs i hi)
        by_cases hfg : f = g
        · subst hfg
          have hsd : insert g (B.bundle s) \ {g} = B.bundle s := by
            rw [Finset.sdiff_singleton_eq_erase, Finset.erase_insert (hg_not_bundle s)]
          rw [hsd]
          exact hle_si
        · have hfB : f ∈ B.bundle s := by
            rcases Finset.mem_insert.mp hf with rfl | h
            · exact absurd rfl hfg
            · exact h
          by_cases hg_zero : v i g = 0
          · have hsub_eq : val i (insert g (B.bundle s) \ {f}) = val i (B.bundle s \ {f}) := by
              have h1 : insert g (B.bundle s) \ {f} = insert g (B.bundle s \ {f}) := by
                ext x
                simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
                constructor
                · rintro ⟨rfl | hx, hxf⟩
                  · exact Or.inl rfl
                  · exact Or.inr ⟨hx, hxf⟩
                · rintro (rfl | ⟨hx, hxf⟩)
                  · exact ⟨Or.inl rfl, Ne.symm hfg⟩
                  · exact ⟨Or.inr hx, hxf⟩
              rw [h1]
              have hg_not : g ∉ B.bundle s \ {f} := fun h => hg_not_bundle s (Finset.sdiff_subset h)
              change bundleVal v i (insert g (B.bundle s \ {f})) = bundleVal v i (B.bundle s \ {f})
              rw [bundleVal_insert v i hg_not, hg_zero, zero_add]
            rw [hsub_eq]
            exact le_trans (hmono i Finset.sdiff_subset) hle_si
          · have hg_pos : 0 < v i g := lt_of_le_of_ne (hv i g) (Ne.symm hg_zero)
            have hfk : (π.symm f).val < k := (hB_alloc f).mp (B.bundle_subset_allocated s hfB)
            have hle_fg : v i g ≤ v i f := by
              have h1 := hpido i hi (π.symm f) ⟨k, hk⟩ (Fin.le_def.mpr (Nat.le_of_lt hfk))
              simpa [g] using h1 (by simpa using hf_pos) (by simpa [g] using hg_pos)
            have hswap := (cancelableVal_bundleVal v).insert_sdiff_singleton_le i hfB (hg_not_bundle s)
              (by simpa [bundleVal_singleton] using hle_fg)
            exact le_trans hswap hle_si
      have halloc_give : ∀ u, ∀ x, x ∈ (B.give u g hg_pool).allocated ↔ (π.symm x).val < k + 1 := by
        intro u x
        rw [PartialAlloc.mem_allocated_iff]
        constructor
        · rintro ⟨j, hj⟩
          by_cases hju : j = u
          · subst hju
            rw [PartialAlloc.bundle_give_self] at hj
            rcases Finset.mem_insert.mp hj with rfl | hxB
            · simp [g]
            · exact Nat.lt_succ_of_lt ((hB_alloc x).mp (B.bundle_subset_allocated j hxB))
          · rw [PartialAlloc.bundle_give_ne B u g hg_pool hju] at hj
            exact Nat.lt_succ_of_lt ((hB_alloc x).mp (B.bundle_subset_allocated j hj))
        · intro hxk
          by_cases hxeq : (π.symm x).val = k
          · have hxg : x = g := by
              simpa [g] using congrArg π (Fin.ext hxeq : π.symm x = ⟨k, hk⟩)
            subst hxg
            exact ⟨u, by simp⟩
          · obtain ⟨j, hj⟩ := (B.mem_allocated_iff x).mp ((hB_alloc x).mpr (by omega))
            refine ⟨j, ?_⟩
            by_cases hju : j = u
            · subst hju; simp [hj]
            · rw [PartialAlloc.bundle_give_ne B u g hg_pool hju]; exact hj
      let H : ι → ι → Prop := fun i j => i ≠ a₀ ∧ Envies val B i j
      by_cases ha0_src : ∀ i, ¬ H i a₀
      · refine ⟨B.give a₀ g hg_pool, halloc_give a₀, ?_⟩
        intro i j f hf hlt
        by_cases hja : j = a₀
        · subst hja
          rw [PartialAlloc.bundle_give_self] at hf hlt ⊢
          by_cases hia : i = j
          · subst hia; rw [PartialAlloc.bundle_give_self]; exact hmono i Finset.sdiff_subset
          · rw [PartialAlloc.bundle_give_ne B j g hg_pool hia]
            exact hpos_ok j (fun u hu hE => ha0_src u ⟨hu, hE⟩) i hia f hf hlt
        · rw [PartialAlloc.bundle_give_ne B a₀ g hg_pool hja] at hf hlt ⊢
          have hge_i : val i (B.bundle i) ≤ val i ((B.give a₀ g hg_pool).bundle i) := by
            by_cases hia : i = a₀
            · subst hia; exact hmono i (by simp)
            · simp [hia]
          exact le_trans (hB_EFX i j f hf hlt) hge_i
      · obtain ⟨s, hs_src, hs_reach⟩ := exists_source_reaching_of_acyclic hH_acyc a₀
        obtain ⟨p, hnodup, hplen, hp0, hplast, hpsteps⟩ :=
          exists_simple_path_of_reflTransGen hH_acyc hs_reach
        have hs_ne : s ≠ a₀ := fun heq => ha0_src (heq ▸ hs_src)
        have hs_unenv : ∀ i, i ≠ a₀ → ¬ Envies val B i s := fun i hi hE => hs_src i ⟨hi, hE⟩
        by_cases h0_env : ∀ f ∈ insert g (B.bundle s),
            val a₀ (insert g (B.bundle s) \ {f}) < val a₀ (insert g (B.bundle s)) →
            val a₀ (insert g (B.bundle s) \ {f}) ≤ val a₀ (B.bundle a₀)
        · refine ⟨B.give s g hg_pool, halloc_give s, ?_⟩
          intro i j f hf hlt
          by_cases hjs : j = s
          · subst hjs
            rw [PartialAlloc.bundle_give_self] at hf hlt ⊢
            by_cases hia : i = a₀
            · subst hia
              rw [PartialAlloc.bundle_give_ne B j g hg_pool (Ne.symm hs_ne)]
              exact h0_env f hf hlt
            · have hge_i : val i (B.bundle i) ≤ val i ((B.give j g hg_pool).bundle i) := by
                by_cases hij : i = j
                · subst hij; exact hmono i (by simp)
                · simp [hij]
              exact le_trans (hpos_ok j hs_unenv i hia f hf hlt) hge_i
          · rw [PartialAlloc.bundle_give_ne B s g hg_pool hjs] at hf hlt ⊢
            have hge_i : val i (B.bundle i) ≤ val i ((B.give s g hg_pool).bundle i) := by
              by_cases his : i = s
              · subst his; exact hmono i (by simp)
              · simp [his]
            exact le_trans (hB_EFX i j f hf hlt) hge_i
        · push Not at h0_env
          obtain ⟨f₀, _, _, hf₀_lt⟩ := h0_env
          have h0_imp : val a₀ (B.bundle a₀) < val a₀ (insert g (B.bundle s)) :=
            lt_of_lt_of_le hf₀_lt (hmono a₀ Finset.sdiff_subset)
          let C := (B.give s g hg_pool).permute p.formPerm
          refine ⟨C, ?_, ?_⟩
          · intro x; rw [PartialAlloc.allocated_permute]; exact halloc_give s x
          · have hplen2 : 2 ≤ p.length := by
              by_contra hlt2
              have hl1 : p.length = 1 := by omega
              have h0eq : p[0]'hplen = p[p.length - 1]'(Nat.sub_lt hplen Nat.zero_lt_one) := by
                congr 1; omega
              rw [hp0, hplast] at h0eq
              exact hs_ne h0eq
            have hfp_a0 : p.formPerm a₀ = s := by
              have hidx : p.length - 1 < p.length := Nat.sub_lt hplen Nat.zero_lt_one
              have hfp := List.formPerm_apply_getElem p hnodup (p.length - 1) hidx
              have hmod : (p.length - 1 + 1) % p.length = 0 := by
                have : p.length - 1 + 1 = p.length := by omega
                rw [this, Nat.mod_self]
              simp only [hmod, hp0, hplast] at hfp
              exact hfp
            have hC_a0 : C.bundle a₀ = insert g (B.bundle s) := by simp [C, hfp_a0]
            have hC_ge_ido : ∀ i, i ≠ a₀ → val i (B.bundle i) ≤ val i (C.bundle i) := by
              intro i hi
              by_cases himem : i ∈ p
              · obtain ⟨r, hr, rfl⟩ := List.getElem_of_mem himem
                have hr_ne : r ≠ p.length - 1 := fun hreq => hi (by simpa [hreq] using hplast)
                have hr1 : r + 1 < p.length := by omega
                have hfp := List.formPerm_apply_getElem p hnodup r hr
                have hmod : (r + 1) % p.length = r + 1 := Nat.mod_eq_of_lt hr1
                simp only [hmod] at hfp
                have hnext_ne_s : p[r + 1] ≠ s := by
                  intro hEq
                  rw [← hp0] at hEq
                  have hinj := List.nodup_iff_injective_getElem.mp hnodup
                  have h0eq : (⟨r + 1, hr1⟩ : Fin p.length) = ⟨0, hplen⟩ := hinj hEq
                  have : r + 1 = 0 := congrArg Fin.val h0eq
                  omega
                have hcb : C.bundle p[r] = B.bundle p[r + 1] := by
                  change (B.give s g hg_pool).bundle (p.formPerm p[r]) = B.bundle p[r + 1]
                  rw [hfp, PartialAlloc.bundle_give_ne B s g hg_pool hnext_ne_s]
                rw [hcb]
                exact le_of_lt (hpsteps r hr1).2
              · have hfp := List.formPerm_apply_of_notMem himem
                have hine_s : i ≠ s := fun h => himem (h ▸ hp0 ▸ List.getElem_mem hplen)
                have hcb : C.bundle i = B.bundle i := by
                  change (B.give s g hg_pool).bundle (p.formPerm i) = B.bundle i
                  rw [hfp, PartialAlloc.bundle_give_ne B s g hg_pool hine_s]
                rw [hcb]
            intro i j f hf hlt
            by_cases hja : j = a₀
            · subst hja
              rw [hC_a0] at hf hlt ⊢
              by_cases hia : i = j
              · subst hia; rw [hC_a0]; exact hmono i Finset.sdiff_subset
              · exact le_trans (hpos_ok s hs_unenv i hia f hf hlt) (hC_ge_ido i hia)
            · have hfp_ne_s : p.formPerm j ≠ s :=
                fun hEq => hja (p.formPerm.injective (hEq.trans hfp_a0.symm))
              have hCj : C.bundle j = B.bundle (p.formPerm j) :=
                PartialAlloc.bundle_give_ne B s g hg_pool hfp_ne_s
              rw [hCj] at hf hlt ⊢
              by_cases hia : i = a₀
              · subst hia
                rw [hC_a0]
                exact le_trans (hB_EFX i (p.formPerm j) f hf hlt) (le_of_lt h0_imp)
              · exact le_trans (hB_EFX i (p.formPerm j) f hf hlt) (hC_ge_ido i hia)
  obtain ⟨A, halloc, hEFX⟩ := hstep m le_rfl
  refine ⟨A, ?_, hEFX⟩
  rw [PartialAlloc.isComplete_iff]
  intro g
  exact (A.mem_allocated_iff g).mp ((halloc g).mpr (π.symm g).isLt)

/-- Helper: any function `f : γ → α` into a linear order admits a numbering `π : Fin |γ| ≃ γ`
along which `f ∘ π` is antitone (`p ≤ q → f (π q) ≤ f (π p)`). -/
lemma exists_antitone_equiv {α : Type*} [Fintype γ] [LinearOrder α] (f : γ → α) :
    ∃ π : Fin (Fintype.card γ) ≃ γ, ∀ p q : Fin (Fintype.card γ), p ≤ q → f (π q) ≤ f (π p) := by
  classical
  let e : γ ≃ Fin (Fintype.card γ) := Fintype.equivFin γ
  let key : γ → α ×ₗ ℕ := fun x => toLex (f x, (e x).val)
  have hkey_inj : Function.Injective key := by
    intro x y h
    have h2 : (e x).val = (e y).val := congrArg (fun p => (ofLex p).2) h
    exact e.injective (Fin.ext h2)
  let r : γ → γ → Prop := fun x y => key y ≤ key x
  have : Std.Total r := ⟨fun x y => le_total (key y) (key x)⟩
  have : IsTrans γ r := ⟨fun _ _ _ h1 h2 => le_trans h2 h1⟩
  have : Std.Antisymm r := ⟨fun _ _ h1 h2 => hkey_inj (le_antisymm h2 h1)⟩
  let sorted : List γ := (Finset.univ : Finset γ).sort r
  have hnodup : sorted.Nodup := Finset.sort_nodup Finset.univ r
  have hlen : sorted.length = Fintype.card γ := Finset.length_sort r
  have hmem : ∀ g : γ, g ∈ sorted := fun g => (Finset.mem_sort r).mpr (Finset.mem_univ g)
  let π : Fin (Fintype.card γ) ≃ γ :=
    Equiv.ofBijective (fun k => sorted[k.val]'(by omega))
      ⟨fun a b hab => by
        have hinj := List.nodup_iff_injective_getElem.mp hnodup
        have h1 : (⟨a.val, by omega⟩ : Fin sorted.length) = ⟨b.val, by omega⟩ := hinj hab
        exact Fin.ext (by simpa using congrArg Fin.val h1),
       fun g => by
        obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem (hmem g)
        exact ⟨⟨k, by omega⟩, rfl⟩⟩
  have hpair : sorted.Pairwise r := Finset.pairwise_sort Finset.univ r
  refine ⟨π, fun p q hpq => ?_⟩
  by_cases hpq_eq : p = q
  · subst hpq_eq; exact le_rfl
  · have hpq_lt : p.val < q.val :=
      lt_of_le_of_ne (Fin.le_def.mp hpq) (fun h => hpq_eq (Fin.ext h))
    have hkey_le : key (π q) ≤ key (π p) :=
      (List.pairwise_iff_getElem.mp hpair) p.val q.val (by omega) (by omega) hpq_lt
    rw [Prod.Lex.le_iff] at hkey_le
    rcases hkey_le with hlt | ⟨heq, _⟩
    · exact le_of_lt hlt
    · exact le_of_eq heq

/-- **Corollary: Restricted Additive Valuations (even + 1 arbitrary agent) Admit Complete Exact
`IsEFX`**! -/
theorem exists_complete_isEFX_restrictedAdditive [Fintype ι] [Nonempty ι] [DecidableEq ι]
    [Fintype γ] [DecidableEq γ]
    [AddCommMonoid R] [LinearOrder R] [IsOrderedCancelAddMonoid R]
    {v : ι → γ → R} (hv : NonnegVal v) (hrest : IsRestrictedAdditive v) :
    ∃ A : PartialAlloc ι γ, A.IsComplete ∧ IsEFX (bundleVal v) A := by
  classical
  obtain ⟨w, hw⟩ := hrest
  let a₀ : ι := Classical.arbitrary ι
  obtain ⟨π, hπ⟩ := exists_antitone_equiv w
  have hpido : IsAllButOnePosIDO v a₀ π := by
    intro i _ p q hpq hp_pos hq_pos
    have hwp : v i (π p) = w (π p) := by
      rcases hw i (π p) with h0 | h1
      · exact absurd h0 (ne_of_gt hp_pos)
      · exact h1
    have hwq : v i (π q) = w (π q) := by
      rcases hw i (π q) with h0 | h1
      · exact absurd h0 (ne_of_gt hq_pos)
      · exact h1
    rw [hwp, hwq]
    exact hπ p q hpq
  exact exists_complete_isEFX_allButOnePosIDO_additive hv hpido

end AllButOneIDO

/-! ## Section 3: Breakthrough II — Two-Opposite-Orderings & Two Types of Goods -/

section TwoOppositeOrderings

variable {ι γ R : Type*}

/-- **Two-Opposite-Orderings Predicate (Cancelable General Form)**:
Along a common ordering `π : Fin m ≃ γ`, agents with `isFwd i = true` value singletons
non-increasingly (`p ≤ q → val i {π q} ≤ val i {π p}`), and agents with `isFwd j = false` value
singletons non-decreasingly (`p ≤ q → val j {π p} ≤ val j {π q}`). -/
def IsTwoOppositeOrderings [Fintype γ] [Preorder R]
    (val : ι → Finset γ → R) (isFwd : ι → Bool) (π : Fin (Fintype.card γ) ≃ γ) : Prop :=
  (∀ i, isFwd i = true → ∀ p q : Fin (Fintype.card γ), p ≤ q → val i {π q} ≤ val i {π p}) ∧
  (∀ j, isFwd j = false → ∀ p q : Fin (Fintype.card γ), p ≤ q → val j {π p} ≤ val j {π q})

/-- Additive version of `IsTwoOppositeOrderings`. -/
def IsTwoOppositeOrderingsAdditive [Fintype γ] [Preorder R]
    (v : ι → γ → R) (isFwd : ι → Bool) (π : Fin (Fintype.card γ) ≃ γ) : Prop :=
  (∀ i, isFwd i = true → ∀ p q : Fin (Fintype.card γ), p ≤ q → v i (π q) ≤ v i (π p)) ∧
  (∀ j, isFwd j = false → ∀ p q : Fin (Fintype.card γ), p ≤ q → v j (π p) ≤ v j (π q))

/-- **Two Types of Goods Predicate**: every good has a binary type `goodType : γ → Bool`, and
every agent values all goods of the same type identically. -/
def IsTwoGoodTypes (v : ι → γ → R) (goodType : γ → Bool) : Prop :=
  ∀ i g₁ g₂, goodType g₁ = goodType g₂ → v i g₁ = v i g₂

/-- **Breakthrough Theorem II (Two-Opposite-Orderings Cancelable Monotone → Exact `EFX0`)**:
For any `n ≥ 1`, any `m`, if there is a linear ordering `π` of goods and a bipartition
`isFwd : ι → Bool` of agents into forward-IDO and backward-IDO cancelable monotone valuations,
a complete exact `EFX0` allocation always exists. -/
theorem exists_complete_isEFX0_twoOppositeOrderings [Fintype ι] [Nonempty ι] [DecidableEq ι]
    [Fintype γ] [DecidableEq γ]
    [AddCommMonoid R] [LinearOrder R] [IsOrderedCancelAddMonoid R]
    {val : ι → Finset γ → R} {isFwd : ι → Bool} {π : Fin (Fintype.card γ) ≃ γ}
    (hmono : MonotoneVal val) (hcancel : CancelableVal val)
    (htwo : IsTwoOppositeOrderings val isFwd π) :
    ∃ A : PartialAlloc ι γ, A.IsComplete ∧ IsEFX0 val A := by
  classical
  let m := Fintype.card γ
  -- Induct on number of allocated goods `t ≤ m`, maintaining `l + r_cnt = t`,
  -- L = {0..l-1}, R = {m - r_cnt .. m - 1}, forward bundles ⊆ L, backward bundles ⊆ R!
  have hstep : ∀ t : ℕ, t ≤ m →
      ∃ (l r : ℕ) (A : PartialAlloc ι γ),
        l + r = t ∧
        (∀ i, isFwd i = true → ∀ x ∈ A.bundle i, (π.symm x).val < l) ∧
        (∀ j, isFwd j = false → ∀ x ∈ A.bundle j, m - r ≤ (π.symm x).val) ∧
        (∀ x, x ∈ A.allocated ↔ (π.symm x).val < l ∨ m - r ≤ (π.symm x).val) ∧
        IsEFX0 val A := by
    intro t
    induction t with
    | zero =>
      intro _
      refine ⟨0, 0, PartialAlloc.empty, rfl, ?_, ?_, ?_, isEFX0_empty val⟩
      · intro i _ x hx; simp at hx
      · intro j _ x hx; simp at hx
      · intro x
        simp only [PartialAlloc.allocated_empty, Finset.notMem_empty, Nat.not_lt_zero,
          Nat.sub_zero, false_or, false_iff, not_le]
        exact (π.symm x).isLt
    | succ t ih =>
      intro ht
      obtain ⟨l, r, A, hlr, hFL, hBR, halloc, hEFX⟩ := ih (Nat.le_of_succ_le ht)
      -- Eliminate envy cycles strictly within F, then strictly within B!
      obtain ⟨σF, hσF_fix, hσF_imp, hF_acyc⟩ :=
        restrictedEnvyCycleElimination val (fun i => isFwd i = true) A
      let A1 := A.permute σF
      have hA1_EFX : IsEFX0 val A1 := hEFX.permute hσF_imp
      have hA1_FL : ∀ i, isFwd i = true → ∀ x ∈ A1.bundle i, (π.symm x).val < l := by
        intro i hi x hx
        have hσi : isFwd (σF i) = true := by
          by_contra hfalse
          have hfix := hσF_fix (σF i) hfalse
          have : σF i = i := σF.injective hfix
          rw [this] at hfalse
          exact hfalse hi
        exact hFL (σF i) hσi x hx
      have hA1_BR : ∀ j, isFwd j = false → ∀ x ∈ A1.bundle j, m - r ≤ (π.symm x).val := by
        intro j hj x hx
        have hnot : ¬ (isFwd j = true) := by simp [hj]
        have hfix := hσF_fix j hnot
        have : A1.bundle j = A.bundle j := by simp [A1, hfix]
        rw [this] at hx
        exact hBR j hj x hx
      obtain ⟨σB, hσB_fix, hσB_imp, hB_acyc⟩ :=
        restrictedEnvyCycleElimination val (fun j => isFwd j = false) A1
      let B := A1.permute σB
      have hB_EFX : IsEFX0 val B := hA1_EFX.permute hσB_imp
      have hB_alloc : ∀ x, x ∈ B.allocated ↔ (π.symm x).val < l ∨ m - r ≤ (π.symm x).val := by
        intro x
        simp only [B, A1, PartialAlloc.allocated_permute]
        exact halloc x
      have hB_FL : ∀ i, isFwd i = true → ∀ x ∈ B.bundle i, (π.symm x).val < l := by
        intro i hi x hx
        have hnot : ¬ (isFwd i = false) := by simp [hi]
        have hfix := hσB_fix i hnot
        have : B.bundle i = A1.bundle i := by simp [B, hfix]
        rw [this] at hx
        exact hA1_FL i hi x hx
      have hB_BR : ∀ j, isFwd j = false → ∀ x ∈ B.bundle j, m - r ≤ (π.symm x).val := by
        intro j hj x hx
        have hσj : isFwd (σB j) = false := by
          by_contra hfalse
          have hfix := hσB_fix (σB j) hfalse
          have : σB j = j := σB.injective hfix
          rw [this] at hfalse
          exact hfalse hj
        exact hA1_BR (σB j) hσj x hx
      -- Note that F-bundles did not change under σB, so F's envy graph is STILL acyclic!
      have hB_F_eq : ∀ i, isFwd i = true → B.bundle i = A1.bundle i := by
        intro i hi
        have hfix := hσB_fix i (by simp [hi])
        simp [B, hfix]
      have hB_F_acyc : ∀ i, ¬ Relation.TransGen
          (fun a b => isFwd a = true ∧ isFwd b = true ∧ Envies val B a b) i i := by
        intro i hloop
        have hlift : ∀ x y,
            Relation.TransGen (fun a b => isFwd a = true ∧ isFwd b = true ∧ Envies val B a b) x y →
            Relation.TransGen (fun a b => isFwd a = true ∧ Envies val A1 a b) x y := by
          intro x y h
          induction h with
          | single hstep =>
            refine Relation.TransGen.single ⟨hstep.1, ?_⟩
            have hE := hstep.2.2
            unfold Envies at hE ⊢
            rwa [hB_F_eq _ hstep.1, hB_F_eq _ hstep.2.1] at hE
          | tail _ hstep ih =>
            refine Relation.TransGen.tail ih ⟨hstep.1, ?_⟩
            have hE := hstep.2.2
            unfold Envies at hE ⊢
            rwa [hB_F_eq _ hstep.1, hB_F_eq _ hstep.2.1] at hE
        exact hF_acyc i (hlift i i hloop)
      have hB_B_acyc : ∀ j, ¬ Relation.TransGen
          (fun a b => isFwd a = false ∧ isFwd b = false ∧ Envies val B a b) j j := by
        intro j hloop
        have hlift : ∀ x y,
            Relation.TransGen (fun a b => isFwd a = false ∧ isFwd b = false ∧ Envies val B a b) x y →
            Relation.TransGen (fun a b => isFwd a = false ∧ Envies val B a b) x y := by
          intro x y h
          induction h with
          | single hstep => exact Relation.TransGen.single ⟨hstep.1, hstep.2.2⟩
          | tail _ hstep ih => exact Relation.TransGen.tail ih ⟨hstep.1, hstep.2.2⟩
        exact hB_acyc j (hlift j j hloop)
      -- Indices of the next left good `gL = π l` and next right good `gR = π (m - r - 1)`
      have hl_lt : l < m := by omega
      have hr_pos : m - r - 1 < m := by omega
      have hlr_le : l ≤ m - r - 1 := by omega
      let gL : γ := π ⟨l, hl_lt⟩
      let gR : γ := π ⟨m - r - 1, hr_pos⟩
      have hgL_pool : gL ∈ B.pool := by
        rw [PartialAlloc.mem_pool_iff]
        intro i hi
        have hmem := (hB_alloc gL).mp (B.bundle_subset_allocated i hi)
        simp only [gL, Equiv.symm_apply_apply] at hmem
        omega
      have hgR_pool : gR ∈ B.pool := by
        rw [PartialAlloc.mem_pool_iff]
        intro i hi
        have hmem := (hB_alloc gR).mp (B.bundle_subset_allocated i hi)
        simp only [gR, Equiv.symm_apply_apply] at hmem
        omega
      -- Helper to give `gL` to a within-F source `sF` when either B is empty or `|B sF| ≤ |B sB|`
      have hgive_left : ∀ sF, isFwd sF = true →
          (∀ i, isFwd i = true → val i (B.bundle sF) ≤ val i (B.bundle i)) →
          (∀ j, isFwd j = false → ∃ sB, isFwd sB = false ∧
            (B.bundle sF).card ≤ (B.bundle sB).card ∧ val j (B.bundle sB) ≤ val j (B.bundle j)) →
          ∃ (l' r' : ℕ) (C : PartialAlloc ι γ),
            l' + r' = t + 1 ∧
            (∀ i, isFwd i = true → ∀ x ∈ C.bundle i, (π.symm x).val < l') ∧
            (∀ j, isFwd j = false → ∀ x ∈ C.bundle j, m - r' ≤ (π.symm x).val) ∧
            (∀ x, x ∈ C.allocated ↔ (π.symm x).val < l' ∨ m - r' ≤ (π.symm x).val) ∧
            IsEFX0 val C := by
        intro sF hsF_fwd hsF_src hB_dom
        let C := B.give sF gL hgL_pool
        refine ⟨l + 1, r, C, by omega, ?_, ?_, ?_, ?_⟩
        · intro i hi x hx
          by_cases his : i = sF
          · subst his
            rw [PartialAlloc.bundle_give_self] at hx
            rcases Finset.mem_insert.mp hx with rfl | hxB
            · simp [gL]
            · exact Nat.lt_succ_of_lt (hB_FL i hi x hxB)
          · rw [PartialAlloc.bundle_give_ne B sF gL hgL_pool his] at hx
            exact Nat.lt_succ_of_lt (hB_FL i hi x hx)
        · intro j hj x hx
          have hjs : j ≠ sF := fun h => by subst h; simp [hsF_fwd] at hj
          rw [PartialAlloc.bundle_give_ne B sF gL hgL_pool hjs] at hx
          exact hB_BR j hj x hx
        · intro x
          rw [PartialAlloc.mem_allocated_iff]
          constructor
          · rintro ⟨u, hu⟩
            by_cases hus : u = sF
            · subst hus
              rw [PartialAlloc.bundle_give_self] at hu
              rcases Finset.mem_insert.mp hu with rfl | hxB
              · left; simp [gL]
              · rcases (hB_alloc x).mp (B.bundle_subset_allocated u hxB) with h1 | h2
                · exact Or.inl (Nat.lt_succ_of_lt h1)
                · exact Or.inr h2
            · rw [PartialAlloc.bundle_give_ne B sF gL hgL_pool hus] at hu
              rcases (hB_alloc x).mp (B.bundle_subset_allocated u hu) with h1 | h2
              · exact Or.inl (Nat.lt_succ_of_lt h1)
              · exact Or.inr h2
          · rintro (h1 | h2)
            · by_cases hxeq : (π.symm x).val = l
              · have hxe : x = gL := by
                  simpa [gL] using congrArg π (Fin.ext hxeq : π.symm x = ⟨l, hl_lt⟩)
                subst hxe
                exact ⟨sF, by simp [C]⟩
              · obtain ⟨u, hu⟩ := (B.mem_allocated_iff x).mp ((hB_alloc x).mpr (Or.inl (by omega)))
                refine ⟨u, ?_⟩
                by_cases hus : u = sF
                · subst hus; simp [C, hu]
                · rw [PartialAlloc.bundle_give_ne B sF gL hgL_pool hus]; exact hu
            · obtain ⟨u, hu⟩ := (B.mem_allocated_iff x).mp ((hB_alloc x).mpr (Or.inr h2))
              refine ⟨u, ?_⟩
              by_cases hus : u = sF
              · subst hus; simp [C, hu]
              · rw [PartialAlloc.bundle_give_ne B sF gL hgL_pool hus]; exact hu
        · -- Verify EFX0 of C!
          intro i j f hf
          have hC_ge : val i (B.bundle i) ≤ val i (C.bundle i) := by
            by_cases his : i = sF
            · subst his; exact hmono i (by simp [C])
            · simp [C, his]
          by_cases hjs : j = sF
          · subst hjs
            rw [PartialAlloc.bundle_give_self] at hf ⊢
            by_cases hifwd : isFwd i = true
            · -- i ∈ F: gL is minimal in B.bundle sF ∪ {gL}
              by_cases hfg : f = gL
              · subst hfg
                have hsd : insert gL (B.bundle j) \ {gL} = B.bundle j := by
                  rw [Finset.sdiff_singleton_eq_erase,
                    Finset.erase_insert (B.not_mem_bundle_of_mem_pool hgL_pool j)]
                rw [hsd]
                exact le_trans (hsF_src i hifwd) hC_ge
              · have hfB : f ∈ B.bundle j := by
                  rcases Finset.mem_insert.mp hf with rfl | h
                  · exact absurd rfl hfg
                  · exact h
                have hfl : (π.symm f).val < l := hB_FL j hsF_fwd f hfB
                have hgL_le : val i {gL} ≤ val i {f} := by
                  simpa [gL] using htwo.1 i hifwd (π.symm f) ⟨l, hl_lt⟩ (Fin.le_def.mpr (Nat.le_of_lt hfl))
                have hswap := hcancel.insert_sdiff_singleton_le i hfB
                  (B.not_mem_bundle_of_mem_pool hgL_pool j) hgL_le
                exact le_trans (le_trans hswap (hsF_src i hifwd)) hC_ge
            · -- i ∈ B: cardinality-dominance miracle!
              have hibwd : isFwd i = false := Bool.eq_false_iff.mpr hifwd
              obtain ⟨sB, hsB_bwd, hcard_le, hsB_le⟩ := hB_dom i hibwd
              let S := insert gL (B.bundle j) \ {f}
              have hS_card : S.card = (B.bundle j).card := by
                have h1 : S.card + 1 = (insert gL (B.bundle j)).card := by
                  dsimp only [S]
                  rw [Finset.sdiff_singleton_eq_erase]
                  exact Finset.card_erase_add_one hf
                have h2 : (insert gL (B.bundle j)).card = (B.bundle j).card + 1 :=
                  Finset.card_insert_of_notMem (B.not_mem_bundle_of_mem_pool hgL_pool j)
                omega
              have hS_disj : Disjoint S (B.bundle sB) := by
                rw [Finset.disjoint_left]
                intro x hxS hxB
                have hx_le : (π.symm x).val ≤ l := by
                  have hxins : x ∈ insert gL (B.bundle j) := Finset.sdiff_subset hxS
                  rcases Finset.mem_insert.mp hxins with rfl | hxJ
                  · simp [gL]
                  · exact Nat.le_of_lt (hB_FL j hsF_fwd x hxJ)
                have hx_ge : m - r ≤ (π.symm x).val := hB_BR sB hsB_bwd x hxB
                omega
              have hS_dom : ∀ x ∈ S, ∀ y ∈ B.bundle sB, val i {x} ≤ val i {y} := by
                intro x hxS y hyB
                have hx_le : (π.symm x).val ≤ l := by
                  have hxins : x ∈ insert gL (B.bundle j) := Finset.sdiff_subset hxS
                  rcases Finset.mem_insert.mp hxins with rfl | hxJ
                  · simp [gL]
                  · exact Nat.le_of_lt (hB_FL j hsF_fwd x hxJ)
                have hy_ge : m - r ≤ (π.symm y).val := hB_BR sB hsB_bwd y hyB
                have hxy : π.symm x ≤ π.symm y := Fin.le_def.mpr (by omega)
                simpa using htwo.2 i hibwd (π.symm x) (π.symm y) hxy
              have hle_sB : val i S ≤ val i (B.bundle sB) :=
                hcancel.le_of_card_le_forall_le hmono i hS_disj (by omega) hS_dom
              exact le_trans (le_trans hle_sB hsB_le) hC_ge
          · rw [PartialAlloc.bundle_give_ne B sF gL hgL_pool hjs] at hf ⊢
            exact le_trans (hB_EFX i j f hf) hC_ge
      -- Symmetric helper to give `gR` to a within-B source `sB`
      have hgive_right : ∀ sB, isFwd sB = false →
          (∀ j, isFwd j = false → val j (B.bundle sB) ≤ val j (B.bundle j)) →
          (∀ i, isFwd i = true → ∃ sF, isFwd sF = true ∧
            (B.bundle sB).card ≤ (B.bundle sF).card ∧ val i (B.bundle sF) ≤ val i (B.bundle i)) →
          ∃ (l' r' : ℕ) (C : PartialAlloc ι γ),
            l' + r' = t + 1 ∧
            (∀ i, isFwd i = true → ∀ x ∈ C.bundle i, (π.symm x).val < l') ∧
            (∀ j, isFwd j = false → ∀ x ∈ C.bundle j, m - r' ≤ (π.symm x).val) ∧
            (∀ x, x ∈ C.allocated ↔ (π.symm x).val < l' ∨ m - r' ≤ (π.symm x).val) ∧
            IsEFX0 val C := by
        intro sB hsB_bwd hsB_src hF_dom
        let C := B.give sB gR hgR_pool
        refine ⟨l, r + 1, C, by omega, ?_, ?_, ?_, ?_⟩
        · intro i hi x hx
          have his : i ≠ sB := fun h => by subst h; simp [hsB_bwd] at hi
          rw [PartialAlloc.bundle_give_ne B sB gR hgR_pool his] at hx
          exact hB_FL i hi x hx
        · intro j hj x hx
          by_cases hjs : j = sB
          · subst hjs
            rw [PartialAlloc.bundle_give_self] at hx
            rcases Finset.mem_insert.mp hx with rfl | hxB
            · simp only [gR, Equiv.symm_apply_apply]; omega
            · have := hB_BR j hj x hxB; omega
          · rw [PartialAlloc.bundle_give_ne B sB gR hgR_pool hjs] at hx
            have := hB_BR j hj x hx; omega
        · intro x
          rw [PartialAlloc.mem_allocated_iff]
          constructor
          · rintro ⟨u, hu⟩
            by_cases hus : u = sB
            · subst hus
              rw [PartialAlloc.bundle_give_self] at hu
              rcases Finset.mem_insert.mp hu with rfl | hxB
              · right; simp only [gR, Equiv.symm_apply_apply]; omega
              · rcases (hB_alloc x).mp (B.bundle_subset_allocated u hxB) with h1 | h2
                · exact Or.inl h1
                · exact Or.inr (by omega)
            · rw [PartialAlloc.bundle_give_ne B sB gR hgR_pool hus] at hu
              rcases (hB_alloc x).mp (B.bundle_subset_allocated u hu) with h1 | h2
              · exact Or.inl h1
              · exact Or.inr (by omega)
          · rintro (h1 | h2)
            · obtain ⟨u, hu⟩ := (B.mem_allocated_iff x).mp ((hB_alloc x).mpr (Or.inl h1))
              refine ⟨u, ?_⟩
              by_cases hus : u = sB
              · subst hus; simp [C, hu]
              · rw [PartialAlloc.bundle_give_ne B sB gR hgR_pool hus]; exact hu
            · by_cases hxeq : (π.symm x).val = m - r - 1
              · have hxe : x = gR := by
                  simpa [gR] using congrArg π (Fin.ext hxeq : π.symm x = ⟨m - r - 1, hr_pos⟩)
                subst hxe
                exact ⟨sB, by simp [C]⟩
              · obtain ⟨u, hu⟩ := (B.mem_allocated_iff x).mp ((hB_alloc x).mpr (Or.inr (by omega)))
                refine ⟨u, ?_⟩
                by_cases hus : u = sB
                · subst hus; simp [C, hu]
                · rw [PartialAlloc.bundle_give_ne B sB gR hgR_pool hus]; exact hu
        · intro i j f hf
          have hC_ge : val i (B.bundle i) ≤ val i (C.bundle i) := by
            by_cases his : i = sB
            · subst his; exact hmono i (by simp [C])
            · simp [C, his]
          by_cases hjs : j = sB
          · subst hjs
            rw [PartialAlloc.bundle_give_self] at hf ⊢
            by_cases hibwd : isFwd i = false
            · by_cases hfg : f = gR
              · subst hfg
                have hsd : insert gR (B.bundle j) \ {gR} = B.bundle j := by
                  rw [Finset.sdiff_singleton_eq_erase,
                    Finset.erase_insert (B.not_mem_bundle_of_mem_pool hgR_pool j)]
                rw [hsd]
                exact le_trans (hsB_src i hibwd) hC_ge
              · have hfB : f ∈ B.bundle j := by
                  rcases Finset.mem_insert.mp hf with rfl | h
                  · exact absurd rfl hfg
                  · exact h
                have hfr : m - r ≤ (π.symm f).val := hB_BR j hsB_bwd f hfB
                have hgR_le : val i {gR} ≤ val i {f} := by
                  simpa [gR] using htwo.2 i hibwd ⟨m - r - 1, hr_pos⟩ (π.symm f)
                    (Fin.le_def.mpr (by dsimp only; omega))
                have hswap := hcancel.insert_sdiff_singleton_le i hfB
                  (B.not_mem_bundle_of_mem_pool hgR_pool j) hgR_le
                exact le_trans (le_trans hswap (hsB_src i hibwd)) hC_ge
            · have hifwd : isFwd i = true := by
                cases h : isFwd i
                · exact absurd h hibwd
                · rfl
              obtain ⟨sF, hsF_fwd, hcard_le, hsF_le⟩ := hF_dom i hifwd
              let S := insert gR (B.bundle j) \ {f}
              have hS_card : S.card = (B.bundle j).card := by
                have h1 : S.card + 1 = (insert gR (B.bundle j)).card := by
                  dsimp only [S]
                  rw [Finset.sdiff_singleton_eq_erase]
                  exact Finset.card_erase_add_one hf
                have h2 : (insert gR (B.bundle j)).card = (B.bundle j).card + 1 :=
                  Finset.card_insert_of_notMem (B.not_mem_bundle_of_mem_pool hgR_pool j)
                omega
              have hS_disj : Disjoint S (B.bundle sF) := by
                rw [Finset.disjoint_left]
                intro x hxS hxF
                have hx_ge : m - r - 1 ≤ (π.symm x).val := by
                  have hxins : x ∈ insert gR (B.bundle j) := Finset.sdiff_subset hxS
                  rcases Finset.mem_insert.mp hxins with rfl | hxJ
                  · simp [gR]
                  · have := hB_BR j hsB_bwd x hxJ; omega
                have hx_lt : (π.symm x).val < l := hB_FL sF hsF_fwd x hxF
                omega
              have hS_dom : ∀ x ∈ S, ∀ y ∈ B.bundle sF, val i {x} ≤ val i {y} := by
                intro x hxS y hyF
                have hx_ge : m - r - 1 ≤ (π.symm x).val := by
                  have hxins : x ∈ insert gR (B.bundle j) := Finset.sdiff_subset hxS
                  rcases Finset.mem_insert.mp hxins with rfl | hxJ
                  · simp [gR]
                  · have := hB_BR j hsB_bwd x hxJ; omega
                have hy_lt : (π.symm y).val < l := hB_FL sF hsF_fwd y hyF
                have hyx : π.symm y ≤ π.symm x := Fin.le_def.mpr (by omega)
                simpa using htwo.1 i hifwd (π.symm y) (π.symm x) hyx
              have hle_sF : val i S ≤ val i (B.bundle sF) :=
                hcancel.le_of_card_le_forall_le hmono i hS_disj (by omega) hS_dom
              exact le_trans (le_trans hle_sF hsF_le) hC_ge
          · rw [PartialAlloc.bundle_give_ne B sB gR hgR_pool hjs] at hf ⊢
            exact le_trans (hB_EFX i j f hf) hC_ge
      -- Now find sources in F (if nonempty) and B (if nonempty) and compare their cardinalities!
      by_cases hFne : ∃ i, isFwd i = true
      · obtain ⟨i₀, hi₀⟩ := hFne
        obtain ⟨sF, hsF_src, hsF_reach⟩ := exists_source_reaching_of_acyclic hB_F_acyc i₀
        have hsF_fwd : isFwd sF = true := by
          rcases Relation.ReflTransGen.cases_head hsF_reach with rfl | ⟨_, h, _⟩
          · exact hi₀
          · exact h.1
        have hsF_unenv : ∀ i, isFwd i = true → val i (B.bundle sF) ≤ val i (B.bundle i) :=
          fun i hi => le_of_not_gt (fun hE => hsF_src i ⟨hi, hsF_fwd, hE⟩)
        by_cases hBne : ∃ j, isFwd j = false
        · obtain ⟨j₀, hj₀⟩ := hBne
          obtain ⟨sB, hsB_src, hsB_reach⟩ := exists_source_reaching_of_acyclic hB_B_acyc j₀
          have hsB_bwd : isFwd sB = false := by
            rcases Relation.ReflTransGen.cases_head hsB_reach with rfl | ⟨_, h, _⟩
            · exact hj₀
            · exact h.1
          have hsB_unenv : ∀ j, isFwd j = false → val j (B.bundle sB) ≤ val j (B.bundle j) :=
            fun j hj => le_of_not_gt (fun hE => hsB_src j ⟨hj, hsB_bwd, hE⟩)
          by_cases hcmp : (B.bundle sF).card ≤ (B.bundle sB).card
          · exact hgive_left sF hsF_fwd hsF_unenv
              (fun j hj => ⟨sB, hsB_bwd, hcmp, hsB_unenv j hj⟩)
          · exact hgive_right sB hsB_bwd hsB_unenv
              (fun i hi => ⟨sF, hsF_fwd, by omega, hsF_unenv i hi⟩)
        · exact hgive_left sF hsF_fwd hsF_unenv (fun j hj => absurd ⟨j, hj⟩ hBne)
      · -- F is empty, so every agent is in B (nonempty since [Nonempty ι])
        let j₀ : ι := Classical.arbitrary ι
        have hj₀ : isFwd j₀ = false :=
          Bool.eq_false_iff.mpr (fun h => hFne ⟨j₀, h⟩)
        obtain ⟨sB, hsB_src, hsB_reach⟩ := exists_source_reaching_of_acyclic hB_B_acyc j₀
        have hsB_bwd : isFwd sB = false := by
          rcases Relation.ReflTransGen.cases_head hsB_reach with rfl | ⟨_, h, _⟩
          · exact hj₀
          · exact h.1
        have hsB_unenv : ∀ j, isFwd j = false → val j (B.bundle sB) ≤ val j (B.bundle j) :=
          fun j hj => le_of_not_gt (fun hE => hsB_src j ⟨hj, hsB_bwd, hE⟩)
        exact hgive_right sB hsB_bwd hsB_unenv (fun i hi => absurd ⟨i, hi⟩ hFne)
  obtain ⟨l, r, A, hlr, _, _, halloc, hEFX⟩ := hstep m le_rfl
  refine ⟨A, ?_, hEFX⟩
  rw [PartialAlloc.isComplete_iff]
  intro g
  exact (A.mem_allocated_iff g).mp ((halloc g).mpr (by omega))

/-- **Additive Corollary of Breakthrough II**:
For all `n ≥ 1`, all `m`, every nonnegative additive two-opposite-orderings instance admits a
complete exact `EFX0` allocation. -/
theorem exists_complete_isEFX0_twoOppositeOrderings_additive [Fintype ι] [Nonempty ι]
    [DecidableEq ι] [Fintype γ] [DecidableEq γ]
    [AddCommMonoid R] [LinearOrder R] [IsOrderedCancelAddMonoid R]
    {v : ι → γ → R} {isFwd : ι → Bool} {π : Fin (Fintype.card γ) ≃ γ}
    (hv : NonnegVal v) (htwo : IsTwoOppositeOrderingsAdditive v isFwd π) :
    ∃ A : PartialAlloc ι γ, A.IsComplete ∧ IsEFX0 (bundleVal v) A :=
  exists_complete_isEFX0_twoOppositeOrderings (monotoneVal_bundleVal hv)
    (cancelableVal_bundleVal v)
    ⟨fun i hi p q hpq => by simpa [bundleVal_singleton] using htwo.1 i hi p q hpq,
     fun j hj p q hpq => by simpa [bundleVal_singleton] using htwo.2 j hj p q hpq⟩

/-- **`n = 4` Corollary of Breakthrough II**:
Every 4-agent additive polarized 1D (two-opposite-orderings) instance admits complete exact `EFX0`. -/
theorem exists_complete_isEFX0_four_twoOpposite
    [Fintype γ] [DecidableEq γ]
    [AddCommMonoid R] [LinearOrder R] [IsOrderedCancelAddMonoid R]
    {v : Fin 4 → γ → R} {isFwd : Fin 4 → Bool} {π : Fin (Fintype.card γ) ≃ γ}
    (hv : NonnegVal v) (htwo : IsTwoOppositeOrderingsAdditive v isFwd π) :
    ∃ A : PartialAlloc (Fin 4) γ, A.IsComplete ∧ IsEFX0 (bundleVal v) A :=
  exists_complete_isEFX0_twoOppositeOrderings_additive hv htwo

/-- **Two Types of Goods Corollary (Gorantla–Marwaha–Velusamy 2023 / Davidiuk et al. AAAI 2026)**:
Every nonnegative additive instance with arbitrary `n ≥ 1` agents and at most two types of goods
admits a complete exact `EFX0` allocation — proved in 15 lines via `TwoOppositeOrderings`! -/
theorem exists_complete_isEFX0_twoGoodTypes [Fintype ι] [Nonempty ι] [DecidableEq ι]
    [Fintype γ] [DecidableEq γ]
    [AddCommMonoid R] [LinearOrder R] [IsOrderedCancelAddMonoid R]
    {v : ι → γ → R} {goodType : γ → Bool}
    (hv : NonnegVal v) (htypes : IsTwoGoodTypes v goodType) :
    ∃ A : PartialAlloc ι γ, A.IsComplete ∧ IsEFX0 (bundleVal v) A := by
  classical
  -- Order all `goodType = true` goods before all `goodType = false` goods!
  obtain ⟨π, hπ⟩ := exists_antitone_equiv goodType
  -- Check if both types occur; otherwise all goods have the same value per agent (trivially IDO!)
  by_cases hT : ∃ gT, goodType gT = true
  · by_cases hF : ∃ gF, goodType gF = false
    · obtain ⟨gT, hgT⟩ := hT
      obtain ⟨gF, hgF⟩ := hF
      let isFwd : ι → Bool := fun i => decide (v i gF ≤ v i gT)
      have htwo : IsTwoOppositeOrderingsAdditive v isFwd π := by
        constructor
        · intro i hi p q hpq
          have hle_TF : v i gF ≤ v i gT := of_decide_eq_true hi
          have htype_le : goodType (π q) ≤ goodType (π p) := hπ p q hpq
          cases hp : goodType (π p) <;> cases hq : goodType (π q)
          · rw [htypes i (π q) (π p) (hq.trans hp.symm)]
          · simp [hp, hq] at htype_le
            exact absurd htype_le (by decide)
          · rw [htypes i (π q) gF (hq.trans hgF.symm), htypes i (π p) gT (hp.trans hgT.symm)]
            exact hle_TF
          · rw [htypes i (π q) (π p) (hq.trans hp.symm)]
        · intro j hj p q hpq
          have hle_FT : v j gT ≤ v j gF := le_of_not_ge (of_decide_eq_false hj)
          have htype_le : goodType (π q) ≤ goodType (π p) := hπ p q hpq
          cases hp : goodType (π p) <;> cases hq : goodType (π q)
          · rw [htypes j (π p) (π q) (hp.trans hq.symm)]
          · simp [hp, hq] at htype_le
            exact absurd htype_le (by decide)
          · rw [htypes j (π p) gT (hp.trans hgT.symm), htypes j (π q) gF (hq.trans hgF.symm)]
            exact hle_FT
          · rw [htypes j (π p) (π q) (hp.trans hq.symm)]
      exact exists_complete_isEFX0_twoOppositeOrderings_additive hv htwo
    · -- All goods have goodType = true → identical item values for every agent!
      have hall : ∀ g, goodType g = true := by
        intro g
        cases hg : goodType g
        · exact absurd ⟨g, hg⟩ hF
        · rfl
      have htwo : IsTwoOppositeOrderingsAdditive v (fun _ => true) π :=
        ⟨fun i _ p q _ => le_of_eq (htypes i (π q) (π p) ((hall _).trans (hall _).symm)),
         fun _ h => by simp at h⟩
      exact exists_complete_isEFX0_twoOppositeOrderings_additive hv htwo
  · -- All goods have goodType = false → identical item values for every agent!
    have hall : ∀ g, goodType g = false := by
      intro g
      cases hg : goodType g
      · rfl
      · exact absurd ⟨g, hg⟩ hT
    have htwo : IsTwoOppositeOrderingsAdditive v (fun _ => true) π :=
      ⟨fun i _ p q _ => le_of_eq (htypes i (π q) (π p) ((hall _).trans (hall _).symm)),
       fun _ h => by simp at h⟩
    exact exists_complete_isEFX0_twoOppositeOrderings_additive hv htwo

end TwoOppositeOrderings

/-! ## Section 4: Complete Exact `EF2X0` for Four Agents (Ashuri–Gkatzelis–Sgouritsa, AAAI 2025) -/

section FourAgentsEF2X

variable {γ R₀ R : Type*}

/-! ### 4.1 Best-`k`-Value (`w^k`), Least Items, and Swap-Optimization -/

/-- The best-`k`-value `w^k_v(S)`: maximum value of `S \ T` over all `k`-element subsets `T ⊆ S`,
or `v ∅` if `|S| < k`. -/
def bestKVal [DecidableEq γ] [LinearOrder R] (v : Finset γ → R) (k : ℕ) (S : Finset γ) : R :=
  if h : (S.powersetCard k).Nonempty then
    (S.powersetCard k).sup' h (fun T => v (S \ T))
  else
    v ∅

lemma bestKVal_le_iff [DecidableEq γ] [LinearOrder R] {v : Finset γ → R}
    {k : ℕ} {S : Finset γ} {x : R} (hx0 : v ∅ ≤ x) :
    bestKVal v k S ≤ x ↔ ∀ T ⊆ S, T.card = k → v (S \ T) ≤ x := by
  unfold bestKVal
  split_ifs with h
  · rw [Finset.sup'_le_iff]
    constructor
    · intro hall T hTS hcard
      exact hall T (Finset.mem_powersetCard.mpr ⟨hTS, hcard⟩)
    · intro hall T hT
      obtain ⟨hTS, hcard⟩ := Finset.mem_powersetCard.mp hT
      exact hall T hTS hcard
  · constructor
    · intro _ T hTS hcard
      exfalso
      exact h ⟨T, Finset.mem_powersetCard.mpr ⟨hTS, hcard⟩⟩
    · intro _; exact hx0

lemma le_bestKVal_of_subset [DecidableEq γ] [LinearOrder R] (v : Finset γ → R)
    {k : ℕ} {S T : Finset γ} (hTS : T ⊆ S) (hcard : T.card = k) :
    v (S \ T) ≤ bestKVal v k S := by
  unfold bestKVal
  have hmem : T ∈ S.powersetCard k := Finset.mem_powersetCard.mpr ⟨hTS, hcard⟩
  have hne : (S.powersetCard k).Nonempty := ⟨T, hmem⟩
  simp only [hne, ↓reduceDIte]
  exact Finset.le_sup' (fun U => v (S \ U)) hmem

lemma bestKVal_nonneg [DecidableEq γ] [LinearOrder R] {v : Finset γ → R}
    (hmono : ∀ ⦃S T : Finset γ⦄, S ⊆ T → v S ≤ v T) (k : ℕ) (S : Finset γ) :
    v ∅ ≤ bestKVal v k S := by
  unfold bestKVal
  split_ifs with h
  · obtain ⟨T, hT⟩ := h
    exact le_trans (hmono (Finset.empty_subset _)) (Finset.le_sup' (fun U => v (S \ U)) hT)
  · exact le_rfl

lemma bestKVal_le_val [DecidableEq γ] [LinearOrder R] {v : Finset γ → R}
    (hmono : ∀ ⦃S T : Finset γ⦄, S ⊆ T → v S ≤ v T) (k : ℕ) (S : Finset γ) :
    bestKVal v k S ≤ v S := by
  rw [bestKVal_le_iff (hmono (Finset.empty_subset S))]
  intro T _ _
  exact hmono Finset.sdiff_subset

lemma bestKVal_zero [DecidableEq γ] [LinearOrder R] (v : Finset γ → R) (S : Finset γ) :
    bestKVal v 0 S = v S := by
  unfold bestKVal
  have hne : (S.powersetCard 0).Nonempty := ⟨∅, by simp⟩
  simp only [hne, ↓reduceDIte]
  simp

lemma bestKVal_one_le_iff [DecidableEq γ] [LinearOrder R] {v : Finset γ → R}
    {S : Finset γ} {x : R} (hx0 : v ∅ ≤ x) :
    bestKVal v 1 S ≤ x ↔ ∀ g ∈ S, v (S \ {g}) ≤ x := by
  rw [bestKVal_le_iff hx0]
  constructor
  · intro h g hg
    exact h {g} (Finset.singleton_subset_iff.mpr hg) (Finset.card_singleton g)
  · intro h T hTS hcard
    obtain ⟨g, rfl⟩ := Finset.card_eq_one.mp hcard
    exact h g (Finset.singleton_subset_iff.mp hTS)

lemma le_bestKVal_one [DecidableEq γ] [LinearOrder R] (v : Finset γ → R)
    {S : Finset γ} {g : γ} (hg : g ∈ S) :
    v (S \ {g}) ≤ bestKVal v 1 S :=
  le_bestKVal_of_subset v (Finset.singleton_subset_iff.mpr hg) (Finset.card_singleton g)

lemma le_bestKVal_two [DecidableEq γ] [LinearOrder R] (v : Finset γ → R)
    {S : Finset γ} {g₁ g₂ : γ} (hg₁ : g₁ ∈ S) (hg₂ : g₂ ∈ S) (hne : g₁ ≠ g₂) :
    v (S \ {g₁, g₂}) ≤ bestKVal v 2 S := by
  apply le_bestKVal_of_subset v
  · intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · exact hg₁
    · rw [Finset.mem_singleton.mp hx']; exact hg₂
  · exact Finset.card_pair hne

lemma bestKVal_succ_le [DecidableEq γ] [LinearOrder R] {v : Finset γ → R}
    (hmono : ∀ ⦃S T : Finset γ⦄, S ⊆ T → v S ≤ v T) (k : ℕ) (S : Finset γ) :
    bestKVal v (k + 1) S ≤ bestKVal v k S := by
  rw [bestKVal_le_iff (bestKVal_nonneg hmono k S)]
  intro T hTS hcard
  have hTne : T.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨g, hg⟩ := hTne
  have hT' : T.erase g ⊆ S := (Finset.erase_subset g T).trans hTS
  have hcard' : (T.erase g).card = k := by
    have := Finset.card_erase_add_one hg
    omega
  have hsub : S \ T ⊆ S \ T.erase g :=
    Finset.sdiff_subset_sdiff Finset.Subset.rfl (Finset.erase_subset g T)
  exact le_trans (hmono hsub) (le_bestKVal_of_subset v hT' hcard')

lemma bestKVal_mono_set [DecidableEq γ] [LinearOrder R] {v : Finset γ → R}
    (hmono : ∀ ⦃S T : Finset γ⦄, S ⊆ T → v S ≤ v T) (k : ℕ) {S S' : Finset γ} (hsub : S ⊆ S') :
    bestKVal v k S ≤ bestKVal v k S' := by
  rw [bestKVal_le_iff (bestKVal_nonneg hmono k S')]
  intro T hTS hcard
  have hTS' : T ⊆ S' := hTS.trans hsub
  exact le_trans (hmono (Finset.sdiff_subset_sdiff hsub Finset.Subset.rfl))
    (le_bestKVal_of_subset v hTS' hcard)

lemma bestKVal_eq_empty_of_card_le [DecidableEq γ] [LinearOrder R] {v : Finset γ → R}
    (hmono : ∀ ⦃S T : Finset γ⦄, S ⊆ T → v S ≤ v T) {k : ℕ} {S : Finset γ} (hcard : S.card ≤ k) :
    bestKVal v k S = v ∅ := by
  apply le_antisymm
  · rw [bestKVal_le_iff le_rfl]
    intro T hTS hTcard
    have heq : T = S := Finset.eq_of_subset_of_card_le hTS (by omega)
    rw [heq, Finset.sdiff_self]
  · exact bestKVal_nonneg hmono k S

lemma bestKVal_one_sdiff_le_two [DecidableEq γ] [LinearOrder R] {v : Finset γ → R}
    (hmono : ∀ ⦃S T : Finset γ⦄, S ⊆ T → v S ≤ v T) {S U : Finset γ}
    (hUS : U ⊆ S) (hU : U.Nonempty) :
    bestKVal v 1 (S \ U) ≤ bestKVal v 2 S := by
  obtain ⟨u, hu⟩ := hU
  rw [bestKVal_one_le_iff (bestKVal_nonneg hmono 2 S)]
  intro g hg
  have hgS : g ∈ S := (Finset.mem_sdiff.mp hg).1
  have hgu : g ≠ u := fun h => (Finset.mem_sdiff.mp hg).2 (h ▸ hu)
  have hsub : (S \ U) \ {g} ⊆ S \ {g, u} := by
    intro x hx
    simp only [Finset.mem_sdiff, Finset.mem_singleton, Finset.mem_insert] at hx ⊢
    refine ⟨hx.1.1, ?_⟩
    rintro (rfl | rfl)
    · exact hx.2 rfl
    · exact hx.1.2 hu
  exact le_trans (hmono hsub) (le_bestKVal_two v hgS (hUS hu) hgu)

/-- Single-agent cancelability helper predicate. -/
def SingleCancelable [DecidableEq γ] [Preorder R] (v : Finset γ → R) : Prop :=
  ∀ (S T : Finset γ) (g : γ), g ∉ S → g ∉ T → v (insert g S) < v (insert g T) → v S < v T

lemma SingleCancelable.le_insert [DecidableEq γ] [LinearOrder R] {v : Finset γ → R}
    (hc : SingleCancelable v) {S T : Finset γ} {g : γ} (hgS : g ∉ S) (hgT : g ∉ T)
    (hle : v S ≤ v T) : v (insert g S) ≤ v (insert g T) := by
  by_contra hnot
  exact not_lt_of_ge hle (hc T S g hgT hgS (lt_of_not_ge hnot))

lemma SingleCancelable.le_union [DecidableEq γ] [LinearOrder R] {v : Finset γ → R}
    (hc : SingleCancelable v) {S T U : Finset γ} (hSU : Disjoint S U) (hTU : Disjoint T U)
    (hle : v S ≤ v T) : v (S ∪ U) ≤ v (T ∪ U) := by
  let val' : Unit → Finset γ → R := fun _ => v
  have hcv : CancelableVal val' := fun _ => hc
  exact hcv.le_union_of_disjoint () hSU hTU hle

lemma SingleCancelable.lt_of_union_lt [DecidableEq γ] [LinearOrder R] {v : Finset γ → R}
    (hc : SingleCancelable v) {S T U : Finset γ} (hSU : Disjoint S U) (hTU : Disjoint T U)
    (hlt : v (S ∪ U) < v (T ∪ U)) : v S < v T := by
  by_contra hnot
  exact not_lt_of_ge (hc.le_union hTU hSU (le_of_not_gt hnot)) hlt

lemma SingleCancelable.union_le_union [DecidableEq γ] [LinearOrder R] {v : Finset γ → R}
    (hc : SingleCancelable v) {S T Q R_set : Finset γ}
    (hSQ : Disjoint S Q) (hTQ : Disjoint T Q) (hTR : Disjoint T R_set)
    (hST : v S ≤ v T) (hQR : v Q ≤ v R_set) : v (S ∪ Q) ≤ v (T ∪ R_set) := by
  let val' : Unit → Finset γ → R := fun _ => v
  have hcv : CancelableVal val' := fun _ => hc
  exact hcv.union_le_union () hSQ hTQ hTR hST hQR

lemma SingleCancelable.mms_two [DecidableEq γ] [LinearOrder R] {v : Finset γ → R}
    (hc : SingleCancelable v) {Y₁ Y₂ Z₁ Z₂ : Finset γ}
    (hY : Disjoint Y₁ Y₂) (hZ : Disjoint Z₁ Z₂) (heq : Y₁ ∪ Y₂ = Z₁ ∪ Z₂) :
    min (v Z₁) (v Z₂) ≤ max (v Y₁) (v Y₂) := by
  let val' : Unit → Finset γ → R := fun _ => v
  have hcv : CancelableVal val' := fun _ => hc
  exact hcv.mms_two_bundles () hY hZ heq

/-- For a cancelable valuation, if `g` minimizes `v {x}` in `S`, then `bestKVal v 1 S = v (S \ {g})`. -/
lemma bestKVal_one_eq_of_min [DecidableEq γ] [LinearOrder R] {v : Finset γ → R}
    (hc : SingleCancelable v) {S : Finset γ} {g : γ} (hg : g ∈ S)
    (hmin : ∀ x ∈ S, v {g} ≤ v {x}) :
    bestKVal v 1 S = v (S \ {g}) := by
  apply le_antisymm
  · unfold bestKVal
    have hne : (S.powersetCard 1).Nonempty :=
      ⟨{g}, Finset.mem_powersetCard.mpr ⟨Finset.singleton_subset_iff.mpr hg, Finset.card_singleton g⟩⟩
    simp only [hne, ↓reduceDIte, Finset.sup'_le_iff]
    intro T hT
    obtain ⟨hTS, hcard⟩ := Finset.mem_powersetCard.mp hT
    obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp hcard
    have hx : x ∈ S := Finset.singleton_subset_iff.mp hTS
    by_cases hxg : x = g
    · subst hxg; exact le_rfl
    · have h1 : S \ {x} = {g} ∪ (S \ {x, g}) := by
        ext a
        simp only [Finset.mem_sdiff, Finset.mem_singleton, Finset.mem_union, Finset.mem_insert]
        constructor
        · rintro ⟨haS, hax⟩
          by_cases hag : a = g
          · exact Or.inl hag
          · exact Or.inr ⟨haS, fun h => by rcases h with rfl | rfl <;> contradiction⟩
        · rintro (rfl | ⟨haS, ha⟩)
          · exact ⟨hg, Ne.symm hxg⟩
          · exact ⟨haS, fun h => ha (Or.inl h)⟩
      have h2 : S \ {g} = {x} ∪ (S \ {x, g}) := by
        ext a
        simp only [Finset.mem_sdiff, Finset.mem_singleton, Finset.mem_union, Finset.mem_insert]
        constructor
        · rintro ⟨haS, hag⟩
          by_cases hax : a = x
          · exact Or.inl hax
          · exact Or.inr ⟨haS, fun h => by rcases h with rfl | rfl <;> contradiction⟩
        · rintro (rfl | ⟨haS, ha⟩)
          · exact ⟨hx, hxg⟩
          · exact ⟨haS, fun h => ha (Or.inr h)⟩
      have hd1 : Disjoint ({g} : Finset γ) (S \ {x, g}) := by
        rw [Finset.disjoint_singleton_left]; simp
      have hd2 : Disjoint ({x} : Finset γ) (S \ {x, g}) := by
        rw [Finset.disjoint_singleton_left]; simp
      rw [h1, h2]
      exact hc.le_union hd1 hd2 (hmin x hx)
  · exact le_bestKVal_one v hg

/-- For a cancelable valuation, if `g₁ ∈ S` minimizes `v {x}` in `S` and `g₂ ∈ S \ {g₁}` minimizes
`v {x}` in `S \ {g₁}`, then `bestKVal v 2 S = v (S \ {g₁, g₂})`. -/
lemma bestKVal_two_eq_of_two_min [DecidableEq γ] [LinearOrder R] {v : Finset γ → R}
    (hc : SingleCancelable v) {S : Finset γ} {g₁ g₂ : γ}
    (hg₁ : g₁ ∈ S) (hg₂ : g₂ ∈ S \ {g₁})
    (hmin₁ : ∀ x ∈ S, v {g₁} ≤ v {x})
    (hmin₂ : ∀ x ∈ S \ {g₁}, v {g₂} ≤ v {x}) :
    bestKVal v 2 S = v (S \ {g₁, g₂}) := by
  have hg₂S : g₂ ∈ S := (Finset.mem_sdiff.mp hg₂).1
  have hg₁₂ : g₁ ≠ g₂ := fun h => (Finset.mem_sdiff.mp hg₂).2 (by simp [h])
  apply le_antisymm
  · unfold bestKVal
    have hpair_sub : ({g₁, g₂} : Finset γ) ⊆ S := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact hg₁
      · rw [Finset.mem_singleton.mp hx']; exact hg₂S
    have hne : (S.powersetCard 2).Nonempty :=
      ⟨{g₁, g₂}, Finset.mem_powersetCard.mpr ⟨hpair_sub, Finset.card_pair hg₁₂⟩⟩
    simp only [hne, ↓reduceDIte, Finset.sup'_le_iff]
    intro T hT
    obtain ⟨hTS, hcard⟩ := Finset.mem_powersetCard.mp hT
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hcard
    have haS : a ∈ S := hTS (Finset.mem_insert_self a {b})
    have hbS : b ∈ S := hTS (Finset.mem_insert_of_mem (Finset.mem_singleton_self b))
    wlog hle_ab : v {a} ≤ v {b} generalizing a b
    · have heq_pair : ({a, b} : Finset γ) = {b, a} := Finset.pair_comm a b
      rw [heq_pair]
      exact this b a hab.symm (by rwa [← heq_pair]) (by rwa [← heq_pair]) (Finset.card_pair hab.symm) hbS haS (le_of_not_ge hle_ab)
    have h1a : v {g₁} ≤ v {a} := hmin₁ a haS
    have h2b : v {g₂} ≤ v {b} := by
      by_cases hb1 : b = g₁
      · subst hb1
        have ha_mem : a ∈ S \ {b} := Finset.mem_sdiff.mpr ⟨haS, by simp [hab]⟩
        exact le_trans (hmin₂ a ha_mem) hle_ab
      · exact hmin₂ b (Finset.mem_sdiff.mpr ⟨hbS, by simp [hb1]⟩)
    let Q : Finset γ := {g₁, g₂}
    let P : Finset γ := {a, b}
    have hQP_le : v (Q \ P) ≤ v (P \ Q) := by
      by_cases ha1 : a = g₁
      · subst ha1
        by_cases hb2 : b = g₂
        · subst hb2; simp [Q, P]
        · have hqp : Q \ P = {g₂} := by
            ext x; simp only [Q, P, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨rfl | rfl, hnot⟩
              · exact absurd (Or.inl rfl) hnot
              · rfl
            · rintro rfl
              exact ⟨Or.inr rfl, fun h => by rcases h with h1 | h2; exact hg₁₂ h1.symm; exact hb2 h2.symm⟩
          have hpq : P \ Q = {b} := by
            ext x; simp only [Q, P, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨rfl | rfl, hnot⟩
              · exact absurd (Or.inl rfl) hnot
              · rfl
            · rintro rfl
              exact ⟨Or.inr rfl, fun h => by rcases h with h1 | h2; exact hab h1.symm; exact hb2 h2⟩
          rw [hqp, hpq]; exact h2b
      · by_cases ha2 : a = g₂
        · subst ha2
          by_cases hb1 : b = g₁
          · subst hb1
            have : Q = P := Finset.pair_comm b a
            rw [this, Finset.sdiff_self]
          · have hqp : Q \ P = {g₁} := by
              ext x; simp only [Q, P, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
              constructor
              · rintro ⟨rfl | rfl, hnot⟩
                · rfl
                · exact absurd (Or.inl rfl) hnot
              · rintro rfl
                exact ⟨Or.inl rfl, fun h => by rcases h with h1 | h2; exact hg₁₂ h1; exact hb1 h2.symm⟩
            have hpq : P \ Q = {b} := by
              ext x; simp only [Q, P, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
              constructor
              · rintro ⟨rfl | rfl, hnot⟩
                · exact absurd (Or.inr rfl) hnot
                · rfl
              · rintro rfl
                exact ⟨Or.inr rfl, fun h => by rcases h with h1 | h2; exact hb1 h1; exact hab h2.symm⟩
            rw [hqp, hpq]; exact hmin₁ b hbS
        · by_cases hb1 : b = g₁
          · subst hb1
            have hqp : Q \ P = {g₂} := by
              ext x; simp only [Q, P, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
              constructor
              · rintro ⟨rfl | rfl, hnot⟩
                · exact absurd (Or.inr rfl) hnot
                · rfl
              · rintro rfl
                exact ⟨Or.inr rfl, fun h => by rcases h with h1 | h2; exact ha2 h1.symm; exact hg₁₂ h2.symm⟩
            have hpq : P \ Q = {a} := by
              ext x; simp only [Q, P, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
              constructor
              · rintro ⟨rfl | rfl, hnot⟩
                · rfl
                · exact absurd (Or.inl rfl) hnot
              · rintro rfl
                exact ⟨Or.inl rfl, fun h => by rcases h with h1 | h2; exact hab h1; exact ha2 h2⟩
            rw [hqp, hpq]
            exact hmin₂ a (Finset.mem_sdiff.mpr ⟨haS, by simp [ha1]⟩)
          · by_cases hb2 : b = g₂
            · subst hb2
              have hqp : Q \ P = {g₁} := by
                ext x; simp only [Q, P, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
                constructor
                · rintro ⟨rfl | rfl, hnot⟩
                  · rfl
                  · exact absurd (Or.inr rfl) hnot
                · rintro rfl
                  exact ⟨Or.inl rfl, fun h => by rcases h with h1 | h2; exact ha1 h1.symm; exact hg₁₂ h2⟩
              have hpq : P \ Q = {a} := by
                ext x; simp only [Q, P, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
                constructor
                · rintro ⟨rfl | rfl, hnot⟩
                  · rfl
                  · exact absurd (Or.inr rfl) hnot
                · rintro rfl
                  exact ⟨Or.inl rfl, fun h => by rcases h with h1 | h2; exact ha1 h1; exact hab h2⟩
              rw [hqp, hpq]; exact h1a
            · have hqp : Q \ P = {g₁} ∪ {g₂} := by
                ext x; simp only [Q, P, Finset.mem_sdiff, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
                constructor
                · rintro ⟨rfl | rfl, _⟩
                  · exact Or.inl rfl
                  · exact Or.inr rfl
                · rintro (rfl | rfl)
                  · exact ⟨Or.inl rfl, fun h => by rcases h with h1 | h2; exact ha1 h1.symm; exact hb1 h2.symm⟩
                  · exact ⟨Or.inr rfl, fun h => by rcases h with h1 | h2; exact ha2 h1.symm; exact hb2 h2.symm⟩
              have hpq : P \ Q = {a} ∪ {b} := by
                ext x; simp only [Q, P, Finset.mem_sdiff, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
                constructor
                · rintro ⟨rfl | rfl, _⟩
                  · exact Or.inl rfl
                  · exact Or.inr rfl
                · rintro (rfl | rfl)
                  · exact ⟨Or.inl rfl, fun h => by rcases h with h1 | h2; exact ha1 h1; exact ha2 h2⟩
                  · exact ⟨Or.inr rfl, fun h => by rcases h with h1 | h2; exact hb1 h1; exact hb2 h2⟩
              rw [hqp, hpq]
              exact hc.union_le_union
                (Finset.disjoint_singleton.mpr hg₁₂)
                (Finset.disjoint_singleton.mpr ha2)
                (Finset.disjoint_singleton.mpr hab)
                h1a h2b
    have hSP : S \ P = (Q \ P) ∪ (S \ (Q ∪ P)) := by
      ext x
      simp only [Finset.mem_sdiff, Finset.mem_union]
      constructor
      · rintro ⟨hxS, hxP⟩
        by_cases hxQ : x ∈ Q
        · exact Or.inl ⟨hxQ, hxP⟩
        · exact Or.inr ⟨hxS, fun h => by rcases h with h1 | h2; exact hxQ h1; exact hxP h2⟩
      · rintro (⟨hxQ, hxP⟩ | ⟨hxS, hxQP⟩)
        · exact ⟨hpair_sub hxQ, hxP⟩
        · exact ⟨hxS, fun h => hxQP (Or.inr h)⟩
    have hSQ : S \ Q = (P \ Q) ∪ (S \ (Q ∪ P)) := by
      ext x
      simp only [Finset.mem_sdiff, Finset.mem_union]
      constructor
      · rintro ⟨hxS, hxQ⟩
        by_cases hxP : x ∈ P
        · exact Or.inl ⟨hxP, hxQ⟩
        · exact Or.inr ⟨hxS, fun h => by rcases h with h1 | h2; exact hxQ h1; exact hxP h2⟩
      · rintro (⟨hxP, hxQ⟩ | ⟨hxS, hxQP⟩)
        · exact ⟨hTS hxP, hxQ⟩
        · exact ⟨hxS, fun h => hxQP (Or.inl h)⟩
    have hd1 : Disjoint (Q \ P) (S \ (Q ∪ P)) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      exact (Finset.mem_sdiff.mp hx2).2 (Finset.mem_union_left P (Finset.mem_sdiff.mp hx1).1)
    have hd2 : Disjoint (P \ Q) (S \ (Q ∪ P)) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      exact (Finset.mem_sdiff.mp hx2).2 (Finset.mem_union_right Q (Finset.mem_sdiff.mp hx1).1)
    change v (S \ P) ≤ v (S \ Q)
    rw [hSP, hSQ]
    exact hc.le_union hd1 hd2 hQP_le
  · exact le_bestKVal_two v hg₁ hg₂S hg₁₂

/-- **Lemma `best-k-value prop` (arXiv:2412.00254)**:
Replacing `g ∈ S` by `h ∉ S \ {g}` with `v {g} ≤ v {h}` weakly increases `bestKVal v k` for
*every* `k : ℕ`. -/
lemma bestKVal_swap_le [DecidableEq γ] [LinearOrder R] {v : Finset γ → R}
    (hmono : ∀ ⦃S T : Finset γ⦄, S ⊆ T → v S ≤ v T)
    (hc : SingleCancelable v)
    {S : Finset γ} {g h : γ} (hg : g ∈ S) (hh : h ∉ S.erase g)
    (hgh : v {g} ≤ v {h}) (k : ℕ) :
    bestKVal v k S ≤ bestKVal v k (insert h (S.erase g)) := by
  let S' := insert h (S.erase g)
  rw [bestKVal_le_iff (bestKVal_nonneg hmono k S')]
  intro T hTS hcard
  rcases eq_or_ne g h with rfl | hgh_ne
  · have hSeq : insert g (S.erase g) = S := Finset.insert_erase hg
    rw [show S' = S from hSeq]
    exact le_bestKVal_of_subset v hTS hcard
  · have hh_not_S : h ∉ S := by
      intro hhS
      exact hh (Finset.mem_erase.mpr ⟨Ne.symm hgh_ne, hhS⟩)
    by_cases hgT : g ∈ T
    · let T' := insert h (T.erase g)
      have hh_not_T : h ∉ T.erase g := fun hx => hh_not_S (hTS (Finset.mem_of_mem_erase hx))
      have hT'_sub : T' ⊆ S' := by
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact Finset.mem_insert_self x _
        · exact Finset.mem_insert_of_mem
            (Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hx').1, hTS (Finset.mem_of_mem_erase hx')⟩)
      have hT'_card : T'.card = k := by
        have h1 := Finset.card_insert_of_notMem hh_not_T
        have h2 := Finset.card_erase_add_one hgT
        dsimp only [T']
        omega
      have hsdiff_eq : S' \ T' = S \ T := by
        ext x
        simp only [S', T', Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
        constructor
        · rintro ⟨rfl | ⟨hxg, hxS⟩, hnot⟩
          · exact absurd (Or.inl rfl) hnot
          · exact ⟨hxS, fun hxT => hnot (Or.inr ⟨hxg, hxT⟩)⟩
        · rintro ⟨hxS, hxT⟩
          have hxg : x ≠ g := fun h' => hxT (h' ▸ hgT)
          have hxh : x ≠ h := fun h' => hh_not_S (h' ▸ hxS)
          exact ⟨Or.inr ⟨hxg, hxS⟩, fun h' => by rcases h' with rfl | ⟨_, h2⟩; exact hxh rfl; exact hxT h2⟩
      rw [← hsdiff_eq]
      exact le_bestKVal_of_subset v hT'_sub hT'_card
    · have hT_sub : T ⊆ S' := fun x hx =>
        Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨fun h' => hgT (h' ▸ hx), hTS hx⟩)
      have h1 : S \ T = {g} ∪ (S \ T).erase g := by
        ext x; simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_erase, Finset.mem_sdiff]
        constructor
        · rintro ⟨hxS, hxT⟩
          by_cases hxg : x = g
          · exact Or.inl hxg
          · exact Or.inr ⟨hxg, hxS, hxT⟩
        · rintro (rfl | ⟨_, hxS, hxT⟩)
          · exact ⟨hg, hgT⟩
          · exact ⟨hxS, hxT⟩
      have h2 : S' \ T = {h} ∪ (S \ T).erase g := by
        ext x; simp only [S', Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase,
          Finset.mem_union, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | ⟨hxg, hxS⟩, hxT⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨hxg, hxS, hxT⟩
        · rintro (rfl | ⟨hxg, hxS, hxT⟩)
          · exact ⟨Or.inl rfl, fun h' => hh_not_S (hTS h')⟩
          · exact ⟨Or.inr ⟨hxg, hxS⟩, hxT⟩
      have hd1 : Disjoint ({g} : Finset γ) ((S \ T).erase g) :=
        Finset.disjoint_singleton_left.mpr (Finset.notMem_erase g _)
      have hd2 : Disjoint ({h} : Finset γ) ((S \ T).erase g) :=
        Finset.disjoint_singleton_left.mpr (fun hx => hh_not_S (Finset.mem_sdiff.mp (Finset.mem_of_mem_erase hx)).1)
      have hle_val : v (S \ T) ≤ v (S' \ T) := by
        calc v (S \ T) = v ({g} ∪ (S \ T).erase g) := congrArg v h1
          _ ≤ v ({h} ∪ (S \ T).erase g) := hc.le_union hd1 hd2 hgh
          _ = v (S' \ T) := (congrArg v h2).symm
      exact le_trans hle_val (le_bestKVal_of_subset v hT_sub hcard)

/-- Symmetric direction of `bestKVal_swap_le`. -/
lemma bestKVal_swap_ge [DecidableEq γ] [LinearOrder R] {v : Finset γ → R}
    (hmono : ∀ ⦃S T : Finset γ⦄, S ⊆ T → v S ≤ v T)
    (hc : SingleCancelable v)
    {S : Finset γ} {g h : γ} (hg : g ∈ S) (hh : h ∉ S.erase g)
    (hhg : v {h} ≤ v {g}) (k : ℕ) :
    bestKVal v k (insert h (S.erase g)) ≤ bestKVal v k S := by
  let S' := insert h (S.erase g)
  have hh' : h ∈ S' := Finset.mem_insert_self h _
  have hg' : g ∉ S'.erase h := by
    intro hx
    have hx' := Finset.mem_erase.mp hx
    rcases Finset.mem_insert.mp hx'.2 with hEq | hxS
    · exact hx'.1 hEq
    · exact (Finset.mem_erase.mp hxS).1 rfl
  have hback : insert g (S'.erase h) = S := by
    ext x
    simp only [S', Finset.mem_insert, Finset.mem_erase]
    constructor
    · rintro (rfl | ⟨hxh, hEq | ⟨_, hxS⟩⟩)
      · exact hg
      · exact absurd hEq hxh
      · exact hxS
    · intro hxS
      by_cases hxg : x = g
      · exact Or.inl hxg
      · refine Or.inr ⟨?_, Or.inr ⟨hxg, hxS⟩⟩
        intro hxh
        subst hxh
        exact hh (Finset.mem_erase.mpr ⟨hxg, hxS⟩)
  have hres := bestKVal_swap_le hmono hc hh' hg' hhg k
  rwa [hback] at hres

/-- **Swap-Optimality (Definition 6 of arXiv:2412.00254)**:
`(S, T)` are swap-optimal w.r.t. `(vᵢ, vⱼ)` if no swap `g ∈ S, h ∈ T` weakly improves both and
strictly improves at least one. -/
def SwapOptimal [Preorder R] (vᵢ vⱼ : Finset γ → R) (S T : Finset γ) : Prop :=
  ∀ g ∈ S, ∀ h ∈ T,
    ¬ ((vᵢ {g} ≤ vᵢ {h} ∧ vⱼ {h} ≤ vⱼ {g}) ∧ (vᵢ {g} < vᵢ {h} ∨ vⱼ {h} < vⱼ {g}))

lemma SwapOptimal.le_right_of_lt_left [LinearOrder R] {vᵢ vⱼ : Finset γ → R} {S T : Finset γ}
    (hopt : SwapOptimal vᵢ vⱼ S T) {g h : γ} (hg : g ∈ S) (hh : h ∈ T)
    (hlt : vᵢ {g} < vᵢ {h}) : vⱼ {g} < vⱼ {h} := by
  by_contra hnot
  exact hopt g hg h hh ⟨⟨le_of_lt hlt, le_of_not_gt hnot⟩, Or.inl hlt⟩

lemma SwapOptimal.le_right_of_le_left [LinearOrder R] {vᵢ vⱼ : Finset γ → R} {S T : Finset γ}
    (hopt : SwapOptimal vᵢ vⱼ S T) {g h : γ} (hg : g ∈ S) (hh : h ∈ T)
    (hle : vᵢ {g} ≤ vᵢ {h}) : vⱼ {g} ≤ vⱼ {h} := by
  by_contra hnot
  exact hopt g hg h hh ⟨⟨hle, le_of_lt (lt_of_not_ge hnot)⟩, Or.inr (lt_of_not_ge hnot)⟩

lemma SwapOptimal.le_left_of_lt_right [LinearOrder R] {vᵢ vⱼ : Finset γ → R} {S T : Finset γ}
    (hopt : SwapOptimal vᵢ vⱼ S T) {g h : γ} (hg : g ∈ S) (hh : h ∈ T)
    (hlt : vⱼ {h} < vⱼ {g}) : vᵢ {h} < vᵢ {g} := by
  by_contra hnot
  exact hopt g hg h hh ⟨⟨le_of_not_gt hnot, le_of_lt hlt⟩, Or.inr hlt⟩

lemma SwapOptimal.le_left_of_le_right [LinearOrder R] {vᵢ vⱼ : Finset γ → R} {S T : Finset γ}
    (hopt : SwapOptimal vᵢ vⱼ S T) {g h : γ} (hg : g ∈ S) (hh : h ∈ T)
    (hle : vⱼ {h} ≤ vⱼ {g}) : vᵢ {h} ≤ vᵢ {g} := by
  by_contra hnot
  exact hopt g hg h hh ⟨⟨le_of_lt (lt_of_not_ge hnot), hle⟩, Or.inl (lt_of_not_ge hnot)⟩

/-- **Existence & Stability of Swap-Optimization (Lemmas 9 & 10 of arXiv:2412.00254)**. -/
lemma exists_swapOptimal [DecidableEq γ] [LinearOrder R] {vᵢ vⱼ : Finset γ → R}
    (hmonoᵢ : ∀ ⦃A B : Finset γ⦄, A ⊆ B → vᵢ A ≤ vᵢ B)
    (hmonoⱼ : ∀ ⦃A B : Finset γ⦄, A ⊆ B → vⱼ A ≤ vⱼ B)
    (hcᵢ : SingleCancelable vᵢ) (hcⱼ : SingleCancelable vⱼ)
    {S T : Finset γ} (hdisj : Disjoint S T) :
    ∃ S' T' : Finset γ,
      Disjoint S' T' ∧ S' ∪ T' = S ∪ T ∧ S'.card = S.card ∧ T'.card = T.card ∧
      SwapOptimal vᵢ vⱼ S' T' ∧
      (∀ k, bestKVal vᵢ k S ≤ bestKVal vᵢ k S') ∧
      (∀ k, bestKVal vᵢ k T' ≤ bestKVal vᵢ k T) ∧
      (∀ k, bestKVal vⱼ k S' ≤ bestKVal vⱼ k S) ∧
      (∀ k, bestKVal vⱼ k T ≤ bestKVal vⱼ k T') := by
  classical
  let U := S ∪ T
  let rkᵢ : γ → ℕ := fun x => (U.filter (fun y => vᵢ {y} < vᵢ {x})).card
  let rkⱼ : γ → ℕ := fun x => (U.filter (fun y => vⱼ {y} < vⱼ {x})).card
  have hrkᵢ_le : ∀ x y, vᵢ {x} ≤ vᵢ {y} → rkᵢ x ≤ rkᵢ y := fun x y hxy =>
    Finset.card_le_card (fun z hz => by
      simp only [Finset.mem_filter] at hz ⊢
      exact ⟨hz.1, lt_of_lt_of_le hz.2 hxy⟩)
  have hrkᵢ_lt : ∀ x ∈ U, ∀ y ∈ U, vᵢ {x} < vᵢ {y} → rkᵢ x < rkᵢ y := fun x hx y _ hxy =>
    Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
      ⟨fun z hz => by
        simp only [Finset.mem_filter] at hz ⊢
        exact ⟨hz.1, lt_trans hz.2 hxy⟩,
       fun heq => by
        have hx_in : x ∈ U.filter (fun z => vᵢ {z} < vᵢ {y}) :=
          Finset.mem_filter.mpr ⟨hx, hxy⟩
        rw [← heq] at hx_in
        exact lt_irrefl _ (Finset.mem_filter.mp hx_in).2⟩)
  have hrkⱼ_le : ∀ x y, vⱼ {x} ≤ vⱼ {y} → rkⱼ x ≤ rkⱼ y := fun x y hxy =>
    Finset.card_le_card (fun z hz => by
      simp only [Finset.mem_filter] at hz ⊢
      exact ⟨hz.1, lt_of_lt_of_le hz.2 hxy⟩)
  have hrkⱼ_lt : ∀ x ∈ U, ∀ y ∈ U, vⱼ {x} < vⱼ {y} → rkⱼ x < rkⱼ y := fun x hx y _ hxy =>
    Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
      ⟨fun z hz => by
        simp only [Finset.mem_filter] at hz ⊢
        exact ⟨hz.1, lt_trans hz.2 hxy⟩,
       fun heq => by
        have hx_in : x ∈ U.filter (fun z => vⱼ {z} < vⱼ {y}) :=
          Finset.mem_filter.mpr ⟨hx, hxy⟩
        rw [← heq] at hx_in
        exact lt_irrefl _ (Finset.mem_filter.mp hx_in).2⟩)
  let pot : Finset γ → Finset γ → ℕ := fun A B => (∑ x ∈ A, rkᵢ x) + (∑ y ∈ B, rkⱼ y)
  have hpot_bound : ∀ A B, A ⊆ U → B ⊆ U → pot A B ≤ 2 * U.card * U.card := by
    intro A B hAU hBU
    have h1 : ∑ x ∈ A, rkᵢ x ≤ A.card * U.card := by
      calc ∑ x ∈ A, rkᵢ x ≤ ∑ _x ∈ A, U.card :=
            Finset.sum_le_sum (fun x _ => Finset.card_le_card (Finset.filter_subset _ U))
        _ = A.card * U.card := by simp
    have h2 : ∑ y ∈ B, rkⱼ y ≤ B.card * U.card := by
      calc ∑ y ∈ B, rkⱼ y ≤ ∑ _y ∈ B, U.card :=
            Finset.sum_le_sum (fun y _ => Finset.card_le_card (Finset.filter_subset _ U))
        _ = B.card * U.card := by simp
    have hA : A.card ≤ U.card := Finset.card_le_card hAU
    have hB : B.card ≤ U.card := Finset.card_le_card hBU
    have hm1 : A.card * U.card ≤ U.card * U.card := Nat.mul_le_mul_right U.card hA
    have hm2 : B.card * U.card ≤ U.card * U.card := Nat.mul_le_mul_right U.card hB
    have h2u : 2 * U.card * U.card = U.card * U.card + U.card * U.card := by
      rw [Nat.two_mul, Nat.add_mul]
    dsimp only [pot]
    omega
  let M := 2 * U.card * U.card
  have hrec : ∀ d : ℕ, ∀ A B : Finset γ,
      Disjoint A B → A ∪ B = U → M - pot A B = d →
      ∃ S' T' : Finset γ,
        Disjoint S' T' ∧ S' ∪ T' = U ∧ S'.card = A.card ∧ T'.card = B.card ∧
        SwapOptimal vᵢ vⱼ S' T' ∧
        (∀ k, bestKVal vᵢ k A ≤ bestKVal vᵢ k S') ∧
        (∀ k, bestKVal vᵢ k T' ≤ bestKVal vᵢ k B) ∧
        (∀ k, bestKVal vⱼ k S' ≤ bestKVal vⱼ k A) ∧
        (∀ k, bestKVal vⱼ k B ≤ bestKVal vⱼ k T') := by
    intro d
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro A B hAB hAB_U hd
      by_cases hopt : SwapOptimal vᵢ vⱼ A B
      · exact ⟨A, B, hAB, hAB_U, rfl, rfl, hopt,
          fun _ => le_rfl, fun _ => le_rfl, fun _ => le_rfl, fun _ => le_rfl⟩
      · unfold SwapOptimal at hopt
        push Not at hopt
        obtain ⟨g, hgA, h, hhB, ⟨hgi, hhj⟩, hstrict⟩ := hopt
        have hg_not_B : g ∉ B := Finset.disjoint_left.mp hAB hgA
        have hh_not_A : h ∉ A := Finset.disjoint_right.mp hAB hhB
        have hgh_ne : g ≠ h := fun h' => hh_not_A (h' ▸ hgA)
        let A' := insert h (A.erase g)
        let B' := insert g (B.erase h)
        have hA'B' : Disjoint A' B' := by
          rw [Finset.disjoint_left]
          intro x hxA hxB
          rcases Finset.mem_insert.mp hxA with rfl | hxA'
          · rcases Finset.mem_insert.mp hxB with hEq | hxB'
            · exact hgh_ne hEq.symm
            · exact (Finset.mem_erase.mp hxB').1 rfl
          · rcases Finset.mem_insert.mp hxB with rfl | hxB'
            · exact (Finset.mem_erase.mp hxA').1 rfl
            · exact Finset.disjoint_left.mp hAB (Finset.mem_of_mem_erase hxA') (Finset.mem_of_mem_erase hxB')
        have hA'B'_U : A' ∪ B' = U := by
          rw [← hAB_U]
          ext x
          simp only [A', B', Finset.mem_union, Finset.mem_insert, Finset.mem_erase]
          constructor
          · rintro ((rfl | ⟨_, hxA⟩) | (rfl | ⟨_, hxB⟩))
            · exact Or.inr hhB
            · exact Or.inl hxA
            · exact Or.inl hgA
            · exact Or.inr hxB
          · rintro (hxA | hxB)
            · by_cases hxg : x = g
              · exact Or.inr (Or.inl hxg)
              · exact Or.inl (Or.inr ⟨hxg, hxA⟩)
            · by_cases hxh : x = h
              · exact Or.inl (Or.inl hxh)
              · exact Or.inr (Or.inr ⟨hxh, hxB⟩)
        have hh_ne_A : h ∉ A.erase g := fun hx => hh_not_A (Finset.mem_of_mem_erase hx)
        have hg_ne_B : g ∉ B.erase h := fun hx => hg_not_B (Finset.mem_of_mem_erase hx)
        have hA'_card : A'.card = A.card := by
          have h1 := Finset.card_insert_of_notMem hh_ne_A
          have h2 := Finset.card_erase_add_one hgA
          dsimp only [A']; omega
        have hB'_card : B'.card = B.card := by
          have h1 := Finset.card_insert_of_notMem hg_ne_B
          have h2 := Finset.card_erase_add_one hhB
          dsimp only [B']; omega
        have hgU : g ∈ U := hAB_U ▸ Finset.mem_union_left B hgA
        have hhU : h ∈ U := hAB_U ▸ Finset.mem_union_right A hhB
        have hsumA : ∑ x ∈ A', rkᵢ x + rkᵢ g = ∑ x ∈ A, rkᵢ x + rkᵢ h := by
          dsimp only [A']
          rw [Finset.sum_insert hh_ne_A]
          have := Finset.add_sum_erase A rkᵢ hgA
          omega
        have hsumB : ∑ y ∈ B', rkⱼ y + rkⱼ h = ∑ y ∈ B, rkⱼ y + rkⱼ g := by
          dsimp only [B']
          rw [Finset.sum_insert hg_ne_B]
          have := Finset.add_sum_erase B rkⱼ hhB
          omega
        have hpot_lt : pot A B < pot A' B' := by
          have hle1 : rkᵢ g ≤ rkᵢ h := hrkᵢ_le g h hgi
          have hle2 : rkⱼ h ≤ rkⱼ g := hrkⱼ_le h g hhj
          dsimp only [pot]
          rcases hstrict with hlt_i | hlt_j
          · have := hrkᵢ_lt g hgU h hhU hlt_i
            omega
          · have := hrkⱼ_lt h hhU g hgU hlt_j
            omega
        have hpot_le_M : pot A' B' ≤ M :=
          hpot_bound A' B' (hA'B'_U ▸ Finset.subset_union_left) (hA'B'_U ▸ Finset.subset_union_right)
        have hd'_lt : M - pot A' B' < d := by omega
        obtain ⟨S', T', hST', hST'_U, hS'c, hT'c, hS'T'_opt, hbi1, hbi2, hbj1, hbj2⟩ :=
          ih (M - pot A' B') hd'_lt A' B' hA'B' hA'B'_U rfl
        refine ⟨S', T', hST', hST'_U, hS'c.trans hA'_card, hT'c.trans hB'_card, hS'T'_opt, ?_, ?_, ?_, ?_⟩
        · intro k; exact le_trans (bestKVal_swap_le hmonoᵢ hcᵢ hgA hh_ne_A hgi k) (hbi1 k)
        · intro k; exact le_trans (hbi2 k) (bestKVal_swap_ge hmonoᵢ hcᵢ hhB hg_ne_B hgi k)
        · intro k; exact le_trans (hbj1 k) (bestKVal_swap_ge hmonoⱼ hcⱼ hgA hh_ne_A hhj k)
        · intro k; exact le_trans (bestKVal_swap_le hmonoⱼ hcⱼ hhB hg_ne_B hhj k) (hbj2 k)
  exact hrec (M - pot S T) S T hdisj rfl rfl

/-! ### 4.2 Four-Agent `EF2X0` Instance, Feasibility, and PR Subroutines -/

/-- Bundled 4-agent instance for Ashuri–Gkatzelis–Sgouritsa (`arXiv:2412.00254`). -/
structure EF2X4Inst (γ R₀ R : Type*) [DecidableEq γ] [LinearOrder R₀] [LinearOrder R] where
  val₀ : Finset γ → R₀
  val : Fin 4 → Finset γ → R
  mono₀ : ∀ ⦃S T : Finset γ⦄, S ⊆ T → val₀ S ≤ val₀ T
  inj₀ : Function.Injective val₀
  mono : ∀ i : Fin 4, i ≠ 0 → ∀ ⦃S T : Finset γ⦄, S ⊆ T → val i S ≤ val i T
  cancel : ∀ i : Fin 4, i ≠ 0 → SingleCancelable (val i)

namespace EF2X4Inst

variable [DecidableEq γ] [LinearOrder R₀] [LinearOrder R]
variable (I : EF2X4Inst γ R₀ R)

lemma ssubset_lt₀ {S T : Finset γ} (h : S ⊂ T) : I.val₀ S < I.val₀ T :=
  lt_of_le_of_ne (I.mono₀ h.subset) (fun heq => h.ne (I.inj₀ heq))

lemma empty_lt_of_nonempty₀ {S : Finset γ} (h : S.Nonempty) : I.val₀ ∅ < I.val₀ S :=
  I.ssubset_lt₀ (Finset.empty_ssubset.mpr h)

lemma nonempty_of_empty_lt₀ {S : Finset γ} (h : I.val₀ ∅ < I.val₀ S) : S.Nonempty := by
  by_contra hemp
  rw [Finset.not_nonempty_iff_eq_empty] at hemp
  exact lt_irrefl _ (hemp ▸ h)

lemma ne_of_val₀_ne {S T : Finset γ} (h : S ≠ T) : I.val₀ S ≠ I.val₀ T :=
  fun heq => h (I.inj₀ heq)

lemma exists_least1 {i : Fin 4} (_hi : i ≠ 0) {S : Finset γ} (hS : S.Nonempty) :
    ∃ g ∈ S, ∀ x ∈ S, I.val i {g} ≤ I.val i {x} :=
  Finset.exists_min_image S (fun x => I.val i {x}) hS

lemma exists_least2 {i : Fin 4} (hi : i ≠ 0) {S : Finset γ} (hcard : 2 ≤ S.card) :
    ∃ g₁ ∈ S, ∃ g₂ ∈ S \ {g₁},
      (∀ x ∈ S, I.val i {g₁} ≤ I.val i {x}) ∧
      (∀ x ∈ S \ {g₁}, I.val i {g₂} ≤ I.val i {x}) ∧
      bestKVal (I.val i) 1 S = I.val i (S \ {g₁}) ∧
      bestKVal (I.val i) 2 S = I.val i (S \ {g₁, g₂}) := by
  have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨g₁, hg₁, hmin₁⟩ := I.exists_least1 hi hSne
  have hS1_ne : (S \ {g₁}).Nonempty := by
    have : 1 ≤ (S \ {g₁}).card := by
      rw [Finset.sdiff_singleton_eq_erase]
      have := Finset.card_erase_add_one hg₁
      omega
    exact Finset.card_pos.mp (by omega)
  obtain ⟨g₂, hg₂, hmin₂⟩ := I.exists_least1 hi hS1_ne
  exact ⟨g₁, hg₁, g₂, hg₂, hmin₁, hmin₂,
    bestKVal_one_eq_of_min (I.cancel i hi) hg₁ hmin₁,
    bestKVal_two_eq_of_two_min (I.cancel i hi) hg₁ hg₂ hmin₁ hmin₂⟩

def EFXFeas {α : Type*} [LinearOrder α] (v : Finset γ → α) (X : PartialAlloc (Fin 4) γ) (r : Fin 4) : Prop :=
  ∀ s : Fin 4, bestKVal v 1 (X.bundle s) ≤ v (X.bundle r)

def EF2XFeas {α : Type*} [LinearOrder α] (v : Finset γ → α) (X : PartialAlloc (Fin 4) γ) (r : Fin 4) : Prop :=
  ∀ s : Fin 4, bestKVal v 2 (X.bundle s) ≤ v (X.bundle r)

def EFXBest {α : Type*} [LinearOrder α] (v : Finset γ → α) (X : PartialAlloc (Fin 4) γ) (r : Fin 4) : Prop :=
  ∀ s : Fin 4, bestKVal v 1 (X.bundle s) ≤ bestKVal v 1 (X.bundle r)

def EF2XBest {α : Type*} [LinearOrder α] (v : Finset γ → α) (X : PartialAlloc (Fin 4) γ) (r : Fin 4) : Prop :=
  ∀ s : Fin 4, bestKVal v 2 (X.bundle s) ≤ bestKVal v 2 (X.bundle r)

def PartEF2X [Fintype γ] (X : PartialAlloc (Fin 4) γ) : Prop :=
  X.IsComplete ∧ ∃ π : Equiv.Perm (Fin 4),
    EF2XFeas I.val₀ X (π 0) ∧ ∀ a : Fin 4, a ≠ 0 → EF2XFeas (I.val a) X (π a)

lemma EFXFeas.toEF2XFeas {α : Type*} [LinearOrder α] {v : Finset γ → α}
    (hmono : ∀ ⦃S T : Finset γ⦄, S ⊆ T → v S ≤ v T) {X : PartialAlloc (Fin 4) γ} {r : Fin 4}
    (h : EFXFeas v X r) : EF2XFeas v X r :=
  fun s => le_trans (bestKVal_succ_le hmono 1 (X.bundle s)) (h s)

lemma EFXBest.toEFXFeas {α : Type*} [LinearOrder α] {v : Finset γ → α}
    (hmono : ∀ ⦃S T : Finset γ⦄, S ⊆ T → v S ≤ v T) {X : PartialAlloc (Fin 4) γ} {r : Fin 4}
    (h : EFXBest v X r) : EFXFeas v X r :=
  fun s => le_trans (h s) (bestKVal_le_val hmono 1 (X.bundle r))

lemma EF2XBest.toEF2XFeas {α : Type*} [LinearOrder α] {v : Finset γ → α}
    (hmono : ∀ ⦃S T : Finset γ⦄, S ⊆ T → v S ≤ v T) {X : PartialAlloc (Fin 4) γ} {r : Fin 4}
    (h : EF2XBest v X r) : EF2XFeas v X r :=
  fun s => le_trans (h s) (bestKVal_le_val hmono 2 (X.bundle r))

lemma exists_EFXBest {α : Type*} [LinearOrder α] (v : Finset γ → α) (X : PartialAlloc (Fin 4) γ) :
    ∃ r : Fin 4, EFXBest v X r := by
  obtain ⟨r, _, hr⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin 4))
    (fun s => bestKVal v 1 (X.bundle s)) Finset.univ_nonempty
  exact ⟨r, fun s => hr s (Finset.mem_univ s)⟩

lemma exists_EF2XBest {α : Type*} [LinearOrder α] (v : Finset γ → α) (X : PartialAlloc (Fin 4) γ) :
    ∃ r : Fin 4, EF2XBest v X r := by
  obtain ⟨r, _, hr⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin 4))
    (fun s => bestKVal v 2 (X.bundle s)) Finset.univ_nonempty
  exact ⟨r, fun s => hr s (Finset.mem_univ s)⟩

lemma EFXBest.efxFeas_iff {α : Type*} [LinearOrder α] {v : Finset γ → α}
    {X : PartialAlloc (Fin 4) γ} {r s : Fin 4} (hb : EFXBest v X r) :
    EFXFeas v X s ↔ bestKVal v 1 (X.bundle r) ≤ v (X.bundle s) :=
  ⟨fun hf => hf r, fun hle t => le_trans (hb t) hle⟩

lemma EF2XBest.ef2xFeas_iff {α : Type*} [LinearOrder α] {v : Finset γ → α}
    {X : PartialAlloc (Fin 4) γ} {r s : Fin 4} (hb : EF2XBest v X r) :
    EF2XFeas v X s ↔ bestKVal v 2 (X.bundle r) ≤ v (X.bundle s) :=
  ⟨fun hf => hf r, fun hle t => le_trans (hb t) hle⟩

def mkAlloc4 (B0 B1 B2 B3 : Finset γ)
    (h01 : Disjoint B0 B1) (h02 : Disjoint B0 B2) (h03 : Disjoint B0 B3)
    (h12 : Disjoint B1 B2) (h13 : Disjoint B1 B3) (h23 : Disjoint B2 B3) :
    PartialAlloc (Fin 4) γ where
  bundle r := match r with
    | ⟨0, _⟩ => B0
    | ⟨1, _⟩ => B1
    | ⟨2, _⟩ => B2
    | ⟨3, _⟩ => B3
  pairwise_disjoint r s hrs := by
    fin_cases r <;> fin_cases s <;> first | exact absurd rfl hrs | assumption | exact Disjoint.symm ‹_›

omit [DecidableEq γ] in
@[simp] lemma mkAlloc4_0 (B0 B1 B2 B3 : Finset γ) h01 h02 h03 h12 h13 h23 :
    (mkAlloc4 B0 B1 B2 B3 h01 h02 h03 h12 h13 h23).bundle 0 = B0 := rfl
omit [DecidableEq γ] in
@[simp] lemma mkAlloc4_1 (B0 B1 B2 B3 : Finset γ) h01 h02 h03 h12 h13 h23 :
    (mkAlloc4 B0 B1 B2 B3 h01 h02 h03 h12 h13 h23).bundle 1 = B1 := rfl
omit [DecidableEq γ] in
@[simp] lemma mkAlloc4_2 (B0 B1 B2 B3 : Finset γ) h01 h02 h03 h12 h13 h23 :
    (mkAlloc4 B0 B1 B2 B3 h01 h02 h03 h12 h13 h23).bundle 2 = B2 := rfl
omit [DecidableEq γ] in
@[simp] lemma mkAlloc4_3 (B0 B1 B2 B3 : Finset γ) h01 h02 h03 h12 h13 h23 :
    (mkAlloc4 B0 B1 B2 B3 h01 h02 h03 h12 h13 h23).bundle 3 = B3 := rfl

lemma mkAlloc4_isComplete [Fintype γ] {B0 B1 B2 B3 : Finset γ} {h01 h02 h03 h12 h13 h23}
    (hcov : ∀ g : γ, g ∈ B0 ∨ g ∈ B1 ∨ g ∈ B2 ∨ g ∈ B3) :
    (mkAlloc4 B0 B1 B2 B3 h01 h02 h03 h12 h13 h23).IsComplete := by
  rw [PartialAlloc.isComplete_iff]
  intro g
  rcases hcov g with h | h | h | h
  · exact ⟨0, h⟩
  · exact ⟨1, h⟩
  · exact ⟨2, h⟩
  · exact ⟨3, h⟩

lemma exists_other_agent {i j : Fin 4} (hi : i ≠ 0) (hj : j ≠ 0) (hij : i ≠ j) :
    ∃ u : Fin 4, u ≠ 0 ∧ u ≠ i ∧ u ≠ j ∧ ∀ a : Fin 4, a = 0 ∨ a = i ∨ a = j ∨ a = u := by
  fin_cases i <;> fin_cases j <;> simp_all
  · exact ⟨3, by decide, by decide, by decide, fun a => by fin_cases a <;> decide⟩
  · exact ⟨2, by decide, by decide, by decide, fun a => by fin_cases a <;> decide⟩
  · exact ⟨3, by decide, by decide, by decide, fun a => by fin_cases a <;> decide⟩
  · exact ⟨1, by decide, by decide, by decide, fun a => by fin_cases a <;> decide⟩
  · exact ⟨2, by decide, by decide, by decide, fun a => by fin_cases a <;> decide⟩
  · exact ⟨1, by decide, by decide, by decide, fun a => by fin_cases a <;> decide⟩

lemma partEF2X_of_inj [Fintype γ] {X : PartialAlloc (Fin 4) γ} (hX : X.IsComplete)
    (f : Fin 4 → Fin 4) (hinj : Function.Injective f)
    (h0 : EF2XFeas I.val₀ X (f 0))
    (hpos : ∀ a : Fin 4, a ≠ 0 → EF2XFeas (I.val a) X (f a)) :
    I.PartEF2X X :=
  ⟨hX, Equiv.ofBijective f (Finite.injective_iff_bijective.mp hinj), h0, hpos⟩

/-- **Lemma `bipartite graph` (arXiv:2412.00254)** — direct 6-case matching construction. -/
lemma lem_bipartite_ef2x [Fintype γ] {X : PartialAlloc (Fin 4) γ} (hX : X.IsComplete)
    {i j : Fin 4} (hi : i ≠ 0) (hj : j ≠ 0) (hij : i ≠ j)
    (h0_0 : EF2XFeas I.val₀ X 0) (h0_1 : EF2XFeas I.val₀ X 1)
    (hi_2 : EF2XFeas (I.val i) X 2) (hj_3 : EF2XFeas (I.val j) X 3)
    (hi_2nd : ∃ r : Fin 4, r ≠ 2 ∧ EF2XFeas (I.val i) X r)
    (hj_2nd : ∃ s : Fin 4, s ≠ 3 ∧ EF2XFeas (I.val j) X s)
    (h01_cov : (EF2XFeas (I.val i) X 0 ∨ EF2XFeas (I.val i) X 1) ∨
               (EF2XFeas (I.val j) X 0 ∨ EF2XFeas (I.val j) X 1)) :
    I.PartEF2X X := by
  obtain ⟨u, hu0, hui, huj, hall⟩ := exists_other_agent hi hj hij
  obtain ⟨c, hc_best⟩ := exists_EF2XBest (I.val u) X
  have hc_feas : EF2XFeas (I.val u) X c := hc_best.toEF2XFeas (I.mono u hu0)
  have mkMatch : ∀ b0 bi bj bu : Fin 4,
      b0 ≠ bi → b0 ≠ bj → b0 ≠ bu → bi ≠ bj → bi ≠ bu → bj ≠ bu →
      EF2XFeas I.val₀ X b0 → EF2XFeas (I.val i) X bi →
      EF2XFeas (I.val j) X bj → EF2XFeas (I.val u) X bu →
      I.PartEF2X X := by
    intro b0 bi bj bu h1 h2 h3 h4 h5 h6 f0 fi fj fu
    let f : Fin 4 → Fin 4 := fun a =>
      if a = 0 then b0 else if a = i then bi else if a = j then bj else bu
    refine I.partEF2X_of_inj hX f ?_ ?_ ?_
    · intro x y hxy
      rcases hall x with rfl | rfl | rfl | rfl <;>
        rcases hall y with rfl | rfl | rfl | rfl <;>
        simp [f, hi, hj, hij, hu0, hui, huj, hi.symm, hj.symm, hij.symm, hu0.symm, hui.symm, huj.symm] at hxy ⊢ <;>
        first | exact absurd hxy h1 | exact absurd hxy h2 | exact absurd hxy h3 |
                exact absurd hxy h4 | exact absurd hxy h5 | exact absurd hxy h6 |
                exact absurd hxy.symm h1 | exact absurd hxy.symm h2 | exact absurd hxy.symm h3 |
                exact absurd hxy.symm h4 | exact absurd hxy.symm h5 | exact absurd hxy.symm h6
    · simp [f, f0]
    · intro a ha
      rcases hall a with rfl | rfl | rfl | rfl
      · exact absurd rfl ha
      · simp [f, hi, fi]
      · simp [f, hj, hij.symm, fj]
      · simp [f, hu0, hui, huj, fu]
  fin_cases c
  · exact mkMatch 1 2 3 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      h0_1 hi_2 hj_3 hc_feas
  · exact mkMatch 0 2 3 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      h0_0 hi_2 hj_3 hc_feas
  · obtain ⟨r, hr2, hr_feas⟩ := hi_2nd
    fin_cases r
    · exact mkMatch 1 0 3 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        h0_1 hr_feas hj_3 hc_feas
    · exact mkMatch 0 1 3 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        h0_0 hr_feas hj_3 hc_feas
    · exact absurd rfl hr2
    · rcases h01_cov with (hi0 | hi1) | (hj0 | hj1)
      · exact mkMatch 1 0 3 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          h0_1 hi0 hj_3 hc_feas
      · exact mkMatch 0 1 3 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          h0_0 hi1 hj_3 hc_feas
      · exact mkMatch 1 3 0 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          h0_1 hr_feas hj0 hc_feas
      · exact mkMatch 0 3 1 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          h0_0 hr_feas hj1 hc_feas
  · obtain ⟨s, hs3, hs_feas⟩ := hj_2nd
    fin_cases s
    · exact mkMatch 1 2 0 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        h0_1 hi_2 hs_feas hc_feas
    · exact mkMatch 0 2 1 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        h0_0 hi_2 hs_feas hc_feas
    · rcases h01_cov with (hi0 | hi1) | (hj0 | hj1)
      · exact mkMatch 1 0 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          h0_1 hi0 hs_feas hc_feas
      · exact mkMatch 0 1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          h0_0 hi1 hs_feas hc_feas
      · exact mkMatch 1 2 0 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          h0_1 hi_2 hj0 hc_feas
      · exact mkMatch 0 2 1 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          h0_0 hi_2 hj1 hc_feas
    · exact absurd rfl hs3

def min4 (X : PartialAlloc (Fin 4) γ) : R₀ :=
  min (min (I.val₀ (X.bundle 0)) (I.val₀ (X.bundle 1)))
      (min (I.val₀ (X.bundle 2)) (I.val₀ (X.bundle 3)))

lemma min4_le (X : PartialAlloc (Fin 4) γ) (r : Fin 4) : I.min4 X ≤ I.val₀ (X.bundle r) := by
  unfold min4
  fin_cases r
  · exact le_trans (min_le_left _ _) (min_le_left _ _)
  · exact le_trans (min_le_left _ _) (min_le_right _ _)
  · exact le_trans (min_le_right _ _) (min_le_left _ _)
  · exact le_trans (min_le_right _ _) (min_le_right _ _)

lemma le_min4_iff (X : PartialAlloc (Fin 4) γ) (x : R₀) :
    x ≤ I.min4 X ↔ ∀ r : Fin 4, x ≤ I.val₀ (X.bundle r) := by
  constructor
  · intro h r; exact le_trans h (I.min4_le X r)
  · intro h
    unfold min4
    exact le_min (le_min (h 0) (h 1)) (le_min (h 2) (h 3))

lemma lt_min4_iff (X : PartialAlloc (Fin 4) γ) (x : R₀) :
    x < I.min4 X ↔ ∀ r : Fin 4, x < I.val₀ (X.bundle r) := by
  constructor
  · intro h r; exact lt_of_lt_of_le h (I.min4_le X r)
  · intro h
    unfold min4
    exact lt_min (lt_min (h 0) (h 1)) (lt_min (h 2) (h 3))

lemma exists_eq_min4 (X : PartialAlloc (Fin 4) γ) :
    ∃ r : Fin 4, I.val₀ (X.bundle r) = I.min4 X := by
  obtain ⟨r, _, hr⟩ := Finset.exists_min_image (Finset.univ : Finset (Fin 4))
    (fun s => I.val₀ (X.bundle s)) Finset.univ_nonempty
  refine ⟨r, le_antisymm ?_ (I.min4_le X r)⟩
  rw [I.le_min4_iff]
  exact fun s => hr s (Finset.mem_univ s)

/-- **Plaut–Roughgarden (`PR`) Algorithm for Non-Degenerate Agent `0`**. -/
lemma pr_agent0 [Fintype γ] {X : PartialAlloc (Fin 4) γ} (hX : X.IsComplete) (hpos : I.val₀ ∅ < I.min4 X) :
    ∃ Y : PartialAlloc (Fin 4) γ, Y.IsComplete ∧
      (∀ r : Fin 4, EFXFeas I.val₀ Y r) ∧
      I.min4 X ≤ I.min4 Y ∧
      ((∃ r : Fin 4, ¬ EFXFeas I.val₀ X r) → I.min4 X < I.min4 Y) := by
  classical
  let comp : Finset (PartialAlloc (Fin 4) γ) := Finset.univ.filter PartialAlloc.IsComplete
  have hX_mem : X ∈ comp := Finset.mem_filter.mpr ⟨Finset.mem_univ X, hX⟩
  obtain ⟨Y, hY_mem, hY_max⟩ := comp.exists_max_image (fun P => I.min4 P) ⟨X, hX_mem⟩
  have hY_comp : Y.IsComplete := (Finset.mem_filter.mp hY_mem).2
  have hXY : I.min4 X ≤ I.min4 Y := hY_max X hX_mem
  have hY_pos : I.val₀ ∅ < I.min4 Y := lt_of_lt_of_le hpos hXY
  have hstep : ∀ P : PartialAlloc (Fin 4) γ, P.IsComplete → I.val₀ ∅ < I.min4 P →
      (∃ r : Fin 4, ¬ EFXFeas I.val₀ P r) →
      ∃ P' : PartialAlloc (Fin 4) γ, P'.IsComplete ∧ I.min4 P < I.min4 P' := by
    intro P hP hPpos ⟨a, ha⟩
    obtain ⟨r₀, hr₀⟩ := I.exists_eq_min4 P
    unfold EFXFeas at ha
    push Not at ha
    obtain ⟨b, hb_lt⟩ := ha
    have hlt_min : I.val₀ (P.bundle r₀) < bestKVal I.val₀ 1 (P.bundle b) :=
      lt_of_le_of_lt (hr₀.symm ▸ I.min4_le P a) hb_lt
    have hex_g : ∃ g ∈ P.bundle b, I.val₀ (P.bundle r₀) < I.val₀ (P.bundle b \ {g}) := by
      by_contra hnone
      push Not at hnone
      have hle : bestKVal I.val₀ 1 (P.bundle b) ≤ I.val₀ (P.bundle r₀) :=
        (bestKVal_one_le_iff (I.mono₀ (Finset.empty_subset _))).mpr hnone
      exact not_lt_of_ge hle hlt_min
    obtain ⟨g, hg_b, hg_lt⟩ := hex_g
    have hb_ne_r0 : b ≠ r₀ := by
      intro heq
      subst heq
      exact not_lt_of_ge (I.mono₀ Finset.sdiff_subset) hg_lt
    have hg_not_r0 : g ∉ P.bundle r₀ :=
      Finset.disjoint_right.mp (P.pairwise_disjoint (Ne.symm hb_ne_r0)) hg_b
    let P' : PartialAlloc (Fin 4) γ :=
      { bundle := fun r =>
          if r = r₀ then insert g (P.bundle r₀)
          else if r = b then P.bundle b \ {g}
          else P.bundle r
        pairwise_disjoint := fun r s hrs => by
          dsimp only
          by_cases hr0 : r = r₀
          · subst hr0
            have hs0 : s ≠ r := Ne.symm hrs
            simp only [↓reduceIte, hs0]
            by_cases hsb : s = b
            · subst hsb
              simp only [↓reduceIte]
              rw [Finset.disjoint_insert_left]
              exact ⟨by simp, (P.pairwise_disjoint (Ne.symm hb_ne_r0)).mono_right Finset.sdiff_subset⟩
            · simp only [hsb, ↓reduceIte]
              rw [Finset.disjoint_insert_left]
              exact ⟨Finset.disjoint_left.mp (P.pairwise_disjoint (Ne.symm hsb)) hg_b,
                P.pairwise_disjoint hrs⟩
          · by_cases hs0 : s = r₀
            · subst hs0
              simp only [hr0, ↓reduceIte]
              by_cases hrb : r = b
              · subst hrb
                simp only [↓reduceIte]
                rw [Finset.disjoint_insert_right]
                exact ⟨by simp, (P.pairwise_disjoint hb_ne_r0).mono_left Finset.sdiff_subset⟩
              · simp only [hrb, ↓reduceIte]
                rw [Finset.disjoint_insert_right]
                exact ⟨Finset.disjoint_left.mp (P.pairwise_disjoint (Ne.symm hrb)) hg_b,
                  P.pairwise_disjoint hrs⟩
            · simp only [hr0, hs0, ↓reduceIte]
              by_cases hrb : r = b
              · subst hrb
                have hsb : s ≠ r := Ne.symm hrs
                simp only [↓reduceIte, hsb]
                exact (P.pairwise_disjoint hrs).mono_left Finset.sdiff_subset
              · by_cases hsb : s = b
                · subst hsb
                  simp only [hrb, ↓reduceIte]
                  exact (P.pairwise_disjoint hrs).mono_right Finset.sdiff_subset
                · simp only [hrb, hsb, ↓reduceIte]
                  exact P.pairwise_disjoint hrs }
    have hP'_comp : P'.IsComplete := by
      rw [PartialAlloc.isComplete_iff]
      intro x
      by_cases hxg : x = g
      · subst hxg; exact ⟨r₀, by simp [P']⟩
      · obtain ⟨r, hr⟩ := (P.isComplete_iff).mp hP x
        refine ⟨r, ?_⟩
        dsimp only [P']
        split_ifs with h1 h2
        · subst h1; exact Finset.mem_insert_of_mem hr
        · subst h2; exact Finset.mem_sdiff.mpr ⟨hr, by simp [hxg]⟩
        · exact hr
    have hP'_lt : I.min4 P < I.min4 P' := by
      rw [I.lt_min4_iff]
      intro r
      dsimp only [P']
      split_ifs with h1 h2
      · subst h1
        rw [← hr₀]
        exact I.ssubset_lt₀ (Finset.ssubset_insert hg_not_r0)
      · subst h2
        rwa [← hr₀]
      · have hne_sets : P.bundle r₀ ≠ P.bundle r := by
          intro hEq
          have hne_r0 : (P.bundle r₀).Nonempty :=
            I.nonempty_of_empty_lt₀ (lt_of_lt_of_le hPpos (I.min4_le P r₀))
          obtain ⟨x, hx⟩ := hne_r0
          exact Finset.disjoint_left.mp (P.pairwise_disjoint (Ne.symm h1)) hx (hEq ▸ hx)
        rw [← hr₀]
        exact lt_of_le_of_ne (hr₀.symm ▸ I.min4_le P r) (I.ne_of_val₀_ne hne_sets)
    exact ⟨P', hP'_comp, hP'_lt⟩
  refine ⟨Y, hY_comp, ?_, hXY, ?_⟩
  · intro r
    by_contra hnot
    obtain ⟨P', hP'_comp, hlt⟩ := hstep Y hY_comp hY_pos ⟨r, hnot⟩
    have hmem' : P' ∈ comp := Finset.mem_filter.mpr ⟨Finset.mem_univ P', hP'_comp⟩
    exact not_lt_of_ge (hY_max P' hmem') hlt
  · intro hbad
    obtain ⟨P', hP'_comp, hlt⟩ := hstep X hX hpos hbad
    have hmem' : P' ∈ comp := Finset.mem_filter.mpr ⟨Finset.mem_univ P', hP'_comp⟩
    exact lt_of_lt_of_le hlt (hY_max P' hmem')

/-- **2-Bundle `PR` Algorithm for a Cancelable Monotone Agent `i ≠ 0`**:
Uses a 100%-symmetric 3-component lexicographic potential `(min, tieBreak, minCard)`. -/
lemma pr_two_cancelable {i : Fin 4} (hi : i ≠ 0) {S T : Finset γ} (hST : Disjoint S T) :
    ∃ Y₁ Y₂ : Finset γ,
      Disjoint Y₁ Y₂ ∧ Y₁ ∪ Y₂ = S ∪ T ∧
      bestKVal (I.val i) 1 Y₂ ≤ I.val i Y₁ ∧
      bestKVal (I.val i) 1 Y₁ ≤ I.val i Y₂ ∧
      min (I.val i S) (I.val i T) ≤ min (I.val i Y₁) (I.val i Y₂) := by
  classical
  let U := S ∪ T
  let key : Finset γ → R ×ₗ (ℕ ×ₗ ℕ) := fun A =>
    toLex (min (I.val i A) (I.val i (U \ A)),
      toLex (if I.val i A = I.val i (U \ A) then 0 else 1,
        if I.val i A < I.val i (U \ A) then A.card
        else if I.val i (U \ A) < I.val i A then (U \ A).card else 0))
  let subs : Finset (Finset γ) := U.powerset
  have hS_mem : S ∈ subs := Finset.mem_powerset.mpr Finset.subset_union_left
  obtain ⟨A, hA_mem, hA_max⟩ := subs.exists_max_image key ⟨S, hS_mem⟩
  have hAU : A ⊆ U := Finset.mem_powerset.mp hA_mem
  let B := U \ A
  have hAB_disj : Disjoint A B := Finset.disjoint_sdiff
  have hAB_U : A ∪ B = U := Finset.union_sdiff_of_subset hAU
  have hS_sdiff : U \ S = T := by
    ext x
    simp only [U, Finset.mem_sdiff, Finset.mem_union]
    constructor
    · rintro ⟨hxS | hxT, hnot⟩
      · exact absurd hxS hnot
      · exact hxT
    · intro hxT
      exact ⟨Or.inr hxT, Finset.disjoint_right.mp hST hxT⟩
  have hmin_le : min (I.val i S) (I.val i T) ≤ min (I.val i A) (I.val i B) := by
    have hk := hA_max S hS_mem
    dsimp only [key] at hk
    rw [hS_sdiff, Prod.Lex.le_iff] at hk
    rcases hk with hlt | ⟨heq, _⟩
    · exact le_of_lt hlt
    · exact le_of_eq heq
  have hkey_symm : key B = key A := by
    have hA_eq : U \ B = A := Finset.sdiff_sdiff_eq_self hAU
    dsimp only [key]
    rw [hA_eq]
    change toLex (min (I.val i B) (I.val i A),
        toLex (if I.val i B = I.val i A then 0 else 1,
          if I.val i B < I.val i A then B.card
          else if I.val i A < I.val i B then A.card else 0)) =
      toLex (min (I.val i A) (I.val i B),
        toLex (if I.val i A = I.val i B then 0 else 1,
          if I.val i A < I.val i B then A.card
          else if I.val i B < I.val i A then B.card else 0))
    rw [min_comm]
    by_cases h1 : I.val i A = I.val i B
    · simp [h1]
    · by_cases h2 : I.val i A < I.val i B
      · have h3 : ¬ I.val i B < I.val i A := not_lt_of_gt h2
        have h4 : I.val i B ≠ I.val i A := Ne.symm h1
        simp [h1, h2, h3, h4]
      · have h3 : I.val i B < I.val i A := lt_of_le_of_ne (le_of_not_gt h2) (Ne.symm h1)
        have h4 : I.val i B ≠ I.val i A := Ne.symm h1
        simp [h1, h2, h3, h4]
  have hno_envy : ∀ P Q : Finset γ, P ⊆ U → Q = U \ P → key P = key A →
      I.val i P ≤ I.val i Q → bestKVal (I.val i) 1 Q ≤ I.val i P := by
    intro P Q hPU hQ hkey_eq hPQ
    rw [bestKVal_one_le_iff (I.mono i hi (Finset.empty_subset P))]
    intro g hgQ
    by_contra hnot
    have hlt : I.val i P < I.val i (Q \ {g}) := lt_of_not_ge hnot
    have hg_sdiff : g ∈ U \ P := hQ ▸ hgQ
    have hgU : g ∈ U := (Finset.mem_sdiff.mp hg_sdiff).1
    have hg_not_P : g ∉ P := (Finset.mem_sdiff.mp hg_sdiff).2
    let P' := insert g P
    have hP'_sub : P' ⊆ U := Finset.insert_subset_iff.mpr ⟨hgU, hPU⟩
    have hP'_mem : P' ∈ subs := Finset.mem_powerset.mpr hP'_sub
    have hQ'_eq : U \ P' = Q \ {g} := by
      rw [hQ]
      ext x
      simp only [P', Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
      tauto
    have hP_le_P' : I.val i P ≤ I.val i P' := I.mono i hi (Finset.subset_insert g P)
    have hmin_P : min (I.val i P) (I.val i Q) = I.val i P := min_eq_left hPQ
    have hkey_lt : key P < key P' := by
      dsimp only [key]
      rw [← hQ, hQ'_eq, hmin_P, Prod.Lex.lt_iff]
      by_cases hP_lt : I.val i P < I.val i P'
      · left; exact lt_min hP_lt hlt
      · have hP_eq : I.val i P' = I.val i P := le_antisymm (le_of_not_gt hP_lt) hP_le_P'
        right
        have hP'_lt_Q' : I.val i P' < I.val i (Q \ {g}) := hP_eq.symm ▸ hlt
        refine ⟨(min_eq_left (le_of_lt hP'_lt_Q')).trans hP_eq |>.symm, ?_⟩
        rw [Prod.Lex.lt_iff]
        by_cases hPQ_eq : I.val i P = I.val i Q
        · left
          simp [hPQ_eq, ne_of_lt hP'_lt_Q']
        · have hPQ_lt : I.val i P < I.val i Q := lt_of_le_of_ne hPQ hPQ_eq
          right
          refine ⟨by simp [hPQ_eq, ne_of_lt hP'_lt_Q'], ?_⟩
          simp only [ofLex_toLex, hPQ_lt, ↓reduceIte, hP'_lt_Q']
          dsimp only [P']
          rw [Finset.card_insert_of_notMem hg_not_P]
          omega
    rw [hkey_eq] at hkey_lt
    exact not_lt_of_ge (hA_max P' hP'_mem) hkey_lt
  refine ⟨A, B, hAB_disj, hAB_U, ?_, ?_, hmin_le⟩
  · by_cases hAB : I.val i A ≤ I.val i B
    · exact hno_envy A B hAU rfl rfl hAB
    · exact le_trans (bestKVal_le_val (I.mono i hi) 1 B) (le_of_lt (lt_of_not_ge hAB))
  · by_cases hBA : I.val i B ≤ I.val i A
    · exact hno_envy B A Finset.sdiff_subset (Finset.sdiff_sdiff_eq_self hAU).symm hkey_symm hBA
    · exact le_trans (bestKVal_le_val (I.mono i hi) 1 A) (le_of_lt (lt_of_not_ge hBA))

/-! ### 4.3 Stage Definitions, `ToGoodPart` Reductions, and Stages A / B / B1 -/

/-- Minimal subset of `S` strictly beating `A` under non-degenerate monotone `val₀`. -/
lemma exists_minimal_gt₀ {A S : Finset γ} (hlt : I.val₀ A < I.val₀ S) :
    ∃ S' ⊆ S, I.val₀ A < I.val₀ S' ∧ bestKVal I.val₀ 1 S' ≤ I.val₀ A := by
  classical
  let cands : Finset (Finset γ) := S.powerset.filter (fun T => I.val₀ A < I.val₀ T)
  have hS_mem : S ∈ cands := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Finset.Subset.rfl, hlt⟩
  obtain ⟨S', hS'_mem, hS'_min⟩ := cands.exists_min_image Finset.card ⟨S, hS_mem⟩
  obtain ⟨hS'_sub, hS'_gt⟩ := Finset.mem_filter.mp hS'_mem
  refine ⟨S', Finset.mem_powerset.mp hS'_sub, hS'_gt, ?_⟩
  rw [bestKVal_one_le_iff (I.mono₀ (Finset.empty_subset A))]
  intro g hg
  by_contra hnot
  have hg_lt : I.val₀ A < I.val₀ (S' \ {g}) := lt_of_not_ge hnot
  have hsub' : S' \ {g} ⊆ S := Finset.sdiff_subset.trans (Finset.mem_powerset.mp hS'_sub)
  have hmem' : S' \ {g} ∈ cands := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hsub', hg_lt⟩
  have hcard_lt : (S' \ {g}).card < S'.card := by
    rw [Finset.sdiff_singleton_eq_erase]
    have := Finset.card_erase_add_one hg
    omega
  exact not_lt_of_ge (hS'_min (S' \ {g}) hmem') hcard_lt

/-- **Observation `get item to bstf` (arXiv:2412.00254)**:
If `X_a` does not `EF2X`-envy `X_b`, does not `EFX`-envy any other bundle, and we move a nonempty
`U ⊆ X_b` to `X_a`, then `X_a ∪ U` is `EFXBest` in the resulting partition. -/
lemma get_item_to_EFXBest {i : Fin 4} (hi : i ≠ 0) {X X' : PartialAlloc (Fin 4) γ}
    {a b : Fin 4} (hab : a ≠ b) {U : Finset γ} (hUb : U ⊆ X.bundle b) (hUne : U.Nonempty)
    (hXa' : X'.bundle a = X.bundle a ∪ U) (hXb' : X'.bundle b = X.bundle b \ U)
    (hXother : ∀ r : Fin 4, r ≠ a → r ≠ b → X'.bundle r = X.bundle r)
    (hEF2Xb : bestKVal (I.val i) 2 (X.bundle b) ≤ I.val i (X.bundle a))
    (hEFXother : ∀ r : Fin 4, r ≠ a → r ≠ b → bestKVal (I.val i) 1 (X.bundle r) ≤ I.val i (X.bundle a)) :
    EFXBest (I.val i) X' a := by
  obtain ⟨u, huU⟩ := hUne
  have hu_not_a : u ∉ X.bundle a :=
    Finset.disjoint_right.mp (X.pairwise_disjoint hab) (hUb huU)
  have hsub_a : X.bundle a ⊆ X'.bundle a \ {u} := by
    rw [hXa']
    intro x hx
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_union_left U hx, fun h => hu_not_a (Finset.mem_singleton.mp h ▸ hx)⟩
  have hwa : I.val i (X.bundle a) ≤ bestKVal (I.val i) 1 (X'.bundle a) :=
    le_trans (I.mono i hi hsub_a)
      (le_bestKVal_one (I.val i) (hXa' ▸ Finset.mem_union_right (X.bundle a) huU))
  intro s
  by_cases hsa : s = a
  · subst hsa; exact le_rfl
  · by_cases hsb : s = b
    · subst hsb
      rw [hXb']
      exact le_trans (bestKVal_one_sdiff_le_two (I.mono i hi) hUb ⟨u, huU⟩) (le_trans hEF2Xb hwa)
    · rw [hXother s hsa hsb]
      exact le_trans (hEFXother s hsa hsb) hwa

/-- **Stage A (`stage A`, arXiv:2412.00254)** (with `val₀ ∅ < val₀ X_0` invariant). -/
def InStageA [Fintype γ] (X : PartialAlloc (Fin 4) γ) : Prop :=
  X.IsComplete ∧
  I.val₀ ∅ < I.val₀ (X.bundle 0) ∧
  I.val₀ (X.bundle 0) ≤ I.val₀ (X.bundle 1) ∧
  I.val₀ (X.bundle 0) ≤ I.val₀ (X.bundle 2) ∧
  EFXFeas I.val₀ X 0 ∧ EFXFeas I.val₀ X 1 ∧ EFXFeas I.val₀ X 2 ∧
  ((∃ j : Fin 4, j ≠ 0 ∧ EFXBest (I.val j) X 3 ∧
      ∃ h ∈ X.bundle 3, (∀ x ∈ X.bundle 3, I.val j {h} ≤ I.val j {x}) ∧
        I.val j (insert h (X.bundle 0)) ≤ I.val j (X.bundle 3 \ {h})) ∨
   (∃ i j : Fin 4, i ≠ 0 ∧ j ≠ 0 ∧ i ≠ j ∧ EFXBest (I.val i) X 3 ∧ EFXBest (I.val j) X 3))

/-- **Stage B (`stage B`, arXiv:2412.00254)** (with `val₀ ∅ < val₀ X_0` invariant). -/
def InStageB [Fintype γ] (X : PartialAlloc (Fin 4) γ) : Prop :=
  X.IsComplete ∧
  I.val₀ ∅ < I.val₀ (X.bundle 0) ∧
  I.val₀ (X.bundle 0) ≤ I.val₀ (X.bundle 1) ∧
  EFXFeas I.val₀ X 0 ∧ EFXFeas I.val₀ X 1 ∧
  ∃ i j : Fin 4, i ≠ 0 ∧ j ≠ 0 ∧ i ≠ j ∧ EFXFeas (I.val i) X 2 ∧ EFXFeas (I.val j) X 3

/-- **In-stage partition** (`InStageA ∨ InStageB`). -/
def InStage [Fintype γ] (X : PartialAlloc (Fin 4) γ) : Prop :=
  I.InStageA X ∨ I.InStageB X

/-- **Stage B1 (`stage B1`, arXiv:2412.00254)** parametrized by explicit `(i, j)`. -/
def InStageB1 [Fintype γ] (X : PartialAlloc (Fin 4) γ) (i j : Fin 4) : Prop :=
  X.IsComplete ∧ i ≠ 0 ∧ j ≠ 0 ∧ i ≠ j ∧
  I.val₀ ∅ < I.val₀ (X.bundle 0) ∧
  I.val₀ (X.bundle 0) ≤ I.val₀ (X.bundle 1) ∧
  EFXFeas I.val₀ X 0 ∧ EFXFeas I.val₀ X 1 ∧
  EFXFeas (I.val i) X 2 ∧ EFXBest (I.val j) X 3 ∧
  I.val j (X.bundle 0) < bestKVal (I.val j) 1 (X.bundle 3) ∧
  I.val j (X.bundle 1) < bestKVal (I.val j) 1 (X.bundle 3)

/-- **Stage B2 (`stage B2`, arXiv:2412.00254)**: Stage B1 + `(X_2, X_3)` swap-optimal w.r.t. `(i, j)`. -/
def InStageB2 [Fintype γ] (X : PartialAlloc (Fin 4) γ) (i j : Fin 4) : Prop :=
  I.InStageB1 X i j ∧ SwapOptimal (I.val i) (I.val j) (X.bundle 2) (X.bundle 3)

/-- **Stage B2i (`stage B2i`, arXiv:2412.00254)**. -/
def InStageB2i [Fintype γ] (X : PartialAlloc (Fin 4) γ) (i j : Fin 4) : Prop :=
  I.InStageB2 X i j ∧
  I.val i (X.bundle 0) < bestKVal (I.val i) 2 (X.bundle 3) ∧
  I.val i (X.bundle 1) < bestKVal (I.val i) 2 (X.bundle 3) ∧
  I.val j (X.bundle 0) < bestKVal (I.val j) 2 (X.bundle 3) ∧
  I.val j (X.bundle 1) < bestKVal (I.val j) 2 (X.bundle 3) ∧
  bestKVal (I.val i) 1 (X.bundle 2) ≤ max (I.val i (X.bundle 0)) (I.val i (X.bundle 1)) ∧
  ∃ h ∈ X.bundle 3, (∀ x ∈ X.bundle 3, I.val j {h} ≤ I.val j {x}) ∧
    I.val j (X.bundle 3 \ {h}) < bestKVal (I.val j) 1 (insert h (X.bundle 2))

/-- **Stage B2ii (`stage B2ii`, arXiv:2412.00254)**. -/
def InStageB2ii [Fintype γ] (X : PartialAlloc (Fin 4) γ) (i j : Fin 4) : Prop :=
  I.InStageB2 X i j ∧
  I.val i (X.bundle 0) < bestKVal (I.val i) 1 (X.bundle 2) ∧
  I.val i (X.bundle 1) < bestKVal (I.val i) 1 (X.bundle 2)

/-- Target disjunction: either a complete `EF2X0` allocation exists, or an `InStage` partition
with potential `≥ t` exists. -/
def DoneOrGe [Fintype γ] (t : R₀) : Prop :=
  (∃ X : PartialAlloc (Fin 4) γ, I.PartEF2X X) ∨
  (∃ X : PartialAlloc (Fin 4) γ, I.InStage X ∧ t ≤ I.val₀ (X.bundle 0))

/-- Strictly improving target: either `PartEF2X` exists, or `InStage` with potential `> t`. -/
def DoneOrBetter [Fintype γ] (t : R₀) : Prop :=
  (∃ X : PartialAlloc (Fin 4) γ, I.PartEF2X X) ∨
  (∃ X : PartialAlloc (Fin 4) γ, I.InStage X ∧ t < I.val₀ (X.bundle 0))

lemma DoneOrBetter.toDoneOrGe [Fintype γ] {t : R₀} (h : I.DoneOrBetter t) : I.DoneOrGe t := by
  rcases h with h1 | ⟨X, hX, hlt⟩
  · exact Or.inl h1
  · exact Or.inr ⟨X, hX, le_of_lt hlt⟩

lemma doneOrGe_of_le [Fintype γ] {t₁ t₂ : R₀} (hle : t₁ ≤ t₂) (h : I.DoneOrGe t₂) :
    I.DoneOrGe t₁ := by
  rcases h with h1 | ⟨X, hX, h2⟩
  · exact Or.inl h1
  · exact Or.inr ⟨X, hX, le_trans hle h2⟩

lemma doneOrBetter_of_lt [Fintype γ] {t₁ t₂ : R₀} (hlt : t₁ < t₂) (h : I.DoneOrGe t₂) :
    I.DoneOrBetter t₁ := by
  rcases h with h1 | ⟨X, hX, h2⟩
  · exact Or.inl h1
  · exact Or.inr ⟨X, hX, lt_of_lt_of_le hlt h2⟩

omit [DecidableEq γ] in
private lemma bundle_permute_eq (X : PartialAlloc (Fin 4) γ) (σ : Equiv.Perm (Fin 4)) (r : Fin 4) :
    (X.permute σ).bundle r = X.bundle (σ r) := rfl

private lemma swap23_0 : (Equiv.swap (2 : Fin 4) 3) 0 = 0 := by decide
private lemma swap23_1 : (Equiv.swap (2 : Fin 4) 3) 1 = 1 := by decide
private lemma swap23_2 : (Equiv.swap (2 : Fin 4) 3) 2 = 3 := by decide
private lemma swap23_3 : (Equiv.swap (2 : Fin 4) 3) 3 = 2 := by decide
private lemma swap01_0 : (Equiv.swap (0 : Fin 4) 1) 0 = 1 := by decide
private lemma swap01_1 : (Equiv.swap (0 : Fin 4) 1) 1 = 0 := by decide
private lemma swap01_2 : (Equiv.swap (0 : Fin 4) 1) 2 = 2 := by decide
private lemma swap01_3 : (Equiv.swap (0 : Fin 4) 1) 3 = 3 := by decide

lemma partEF2X_of_four [Fintype γ] {X : PartialAlloc (Fin 4) γ} (hX : X.IsComplete)
    {i j u : Fin 4} (hi : i ≠ 0) (hj : j ≠ 0) (hij : i ≠ j)
    (hu0 : u ≠ 0) (hui : u ≠ i) (huj : u ≠ j)
    (hall : ∀ a : Fin 4, a = 0 ∨ a = i ∨ a = j ∨ a = u)
    {b0 bi bj bu : Fin 4}
    (h1 : b0 ≠ bi) (h2 : b0 ≠ bj) (h3 : b0 ≠ bu)
    (h4 : bi ≠ bj) (h5 : bi ≠ bu) (h6 : bj ≠ bu)
    (f0 : EF2XFeas I.val₀ X b0) (fi : EF2XFeas (I.val i) X bi)
    (fj : EF2XFeas (I.val j) X bj) (fu : EF2XFeas (I.val u) X bu) :
    I.PartEF2X X := by
  let f : Fin 4 → Fin 4 := fun a =>
    if a = 0 then b0 else if a = i then bi else if a = j then bj else bu
  refine I.partEF2X_of_inj hX f ?_ ?_ ?_
  · intro x y hxy
    rcases hall x with rfl | rfl | rfl | rfl <;>
      rcases hall y with rfl | rfl | rfl | rfl <;>
      simp [f, hi, hj, hij, hu0, hui, huj, hi.symm, hj.symm, hij.symm, hu0.symm, hui.symm, huj.symm] at hxy ⊢ <;>
      first | exact absurd hxy h1 | exact absurd hxy h2 | exact absurd hxy h3 |
              exact absurd hxy h4 | exact absurd hxy h5 | exact absurd hxy h6 |
              exact absurd hxy.symm h1 | exact absurd hxy.symm h2 | exact absurd hxy.symm h3 |
              exact absurd hxy.symm h4 | exact absurd hxy.symm h5 | exact absurd hxy.symm h6
  · simp [f, f0]
  · intro a ha
    rcases hall a with rfl | rfl | rfl | rfl
    · exact absurd rfl ha
    · simp [f, hi, fi]
    · simp [f, hj, hij.symm, fj]
    · simp [f, hu0, hui, huj, fu]

/-- Helper: permute bundle indices of `X` while preserving completeness, `EFXFeas`, `EFXBest`,
`EF2XFeas`, `EF2XBest`. -/
lemma EFXFeas_permute {α : Type*} [LinearOrder α] {v : Finset γ → α} {X : PartialAlloc (Fin 4) γ}
    (σ : Equiv.Perm (Fin 4)) {r : Fin 4} :
    EFXFeas v (X.permute σ) r ↔ EFXFeas v X (σ r) := by
  constructor
  · intro h s
    have := h (σ.symm s)
    simpa using this
  · intro h s
    exact h (σ s)

lemma EFXBest_permute {α : Type*} [LinearOrder α] {v : Finset γ → α} {X : PartialAlloc (Fin 4) γ}
    (σ : Equiv.Perm (Fin 4)) {r : Fin 4} :
    EFXBest v (X.permute σ) r ↔ EFXBest v X (σ r) := by
  constructor
  · intro h s
    have := h (σ.symm s)
    simpa using this
  · intro h s
    exact h (σ s)

/-- Helper: rearrange a complete 4-partition so that a chosen bundle `r₃` becomes slot `3`, and
among the remaining 3 bundles, the minimum under `val₀` becomes slot `0`. -/
lemma exists_perm_slot3_min0 [Fintype γ] (X : PartialAlloc (Fin 4) γ) (r₃ : Fin 4) :
    ∃ σ : Equiv.Perm (Fin 4),
      σ 3 = r₃ ∧
      I.val₀ (X.bundle (σ 0)) ≤ I.val₀ (X.bundle (σ 1)) ∧
      I.val₀ (X.bundle (σ 0)) ≤ I.val₀ (X.bundle (σ 2)) := by
  -- Pick a permutation τ with τ 3 = r₃, then swap slot 0 with the minimizer in {0, 1, 2}!
  let τ : Equiv.Perm (Fin 4) := Equiv.swap 3 r₃
  have hτ3 : τ 3 = r₃ := Equiv.swap_apply_left 3 r₃
  let S : Finset (Fin 4) := {0, 1, 2}
  obtain ⟨k, hkS, hk_min⟩ := S.exists_min_image (fun r => I.val₀ (X.bundle (τ r))) ⟨0, by simp [S]⟩
  have hk3 : k ≠ 3 := by
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hkS
    rcases hkS with rfl | rfl | rfl <;> decide
  let σ : Equiv.Perm (Fin 4) := τ * Equiv.swap 0 k
  refine ⟨σ, ?_, ?_, ?_⟩
  · change τ (Equiv.swap 0 k 3) = r₃
    rw [Equiv.swap_apply_of_ne_of_ne (by decide) (Ne.symm hk3), hτ3]
  · change I.val₀ (X.bundle (τ (Equiv.swap 0 k 0))) ≤ I.val₀ (X.bundle (τ (Equiv.swap 0 k 1)))
    rw [Equiv.swap_apply_left]
    apply hk_min
    fin_cases k <;> simp [S, Equiv.swap_apply_def] at hk3 ⊢
  · change I.val₀ (X.bundle (τ (Equiv.swap 0 k 0))) ≤ I.val₀ (X.bundle (τ (Equiv.swap 0 k 2)))
    rw [Equiv.swap_apply_left]
    apply hk_min
    fin_cases k <;> simp [S, Equiv.swap_apply_def] at hk3 ⊢

/-- Helper: given distinct bundles `r₂, r₃`, rearrange `X` so `σ 2 = r₂`, `σ 3 = r₃`, and
`val₀ (σ 0) ≤ val₀ (σ 1)`. -/
lemma exists_perm_slots23_min0 [Fintype γ] (X : PartialAlloc (Fin 4) γ)
    {r₂ r₃ : Fin 4} (h23 : r₂ ≠ r₃) :
    ∃ σ : Equiv.Perm (Fin 4),
      σ 2 = r₂ ∧ σ 3 = r₃ ∧ I.val₀ (X.bundle (σ 0)) ≤ I.val₀ (X.bundle (σ 1)) := by
  let τ₁ : Equiv.Perm (Fin 4) := Equiv.swap 3 r₃
  have hτ1_3 : τ₁ 3 = r₃ := Equiv.swap_apply_left 3 r₃
  let a := τ₁.symm r₂
  have ha3 : a ≠ 3 := by
    intro h
    have : τ₁ 3 = r₂ := by rw [← h]; exact τ₁.apply_symm_apply r₂
    exact h23 (this.symm.trans hτ1_3)
  let τ : Equiv.Perm (Fin 4) := τ₁ * Equiv.swap 2 a
  have hτ3 : τ 3 = r₃ := by
    change τ₁ (Equiv.swap 2 a 3) = r₃
    rw [Equiv.swap_apply_of_ne_of_ne (by decide) (Ne.symm ha3), hτ1_3]
  have hτ2 : τ 2 = r₂ := by
    change τ₁ (Equiv.swap 2 a 2) = r₂
    rw [Equiv.swap_apply_left]; exact τ₁.apply_symm_apply r₂
  by_cases h01 : I.val₀ (X.bundle (τ 0)) ≤ I.val₀ (X.bundle (τ 1))
  · exact ⟨τ, hτ2, hτ3, h01⟩
  · let σ : Equiv.Perm (Fin 4) := τ * Equiv.swap 0 1
    refine ⟨σ, ?_, ?_, ?_⟩
    · change τ (Equiv.swap 0 1 2) = r₂
      rw [Equiv.swap_apply_of_ne_of_ne (by decide) (by decide), hτ2]
    · change τ (Equiv.swap 0 1 3) = r₃
      rw [Equiv.swap_apply_of_ne_of_ne (by decide) (by decide), hτ3]
    · change I.val₀ (X.bundle (τ (Equiv.swap 0 1 0))) ≤ I.val₀ (X.bundle (τ (Equiv.swap 0 1 1)))
      rw [Equiv.swap_apply_left, Equiv.swap_apply_right]
      exact le_of_not_ge h01

/-- **Lemma `toStage1` (arXiv:2412.00254)**:
Any complete partition in which all 4 bundles are `EFX`-feasible for agent `0` (and nonempty)
gives `DoneOrGe (min4 X)`. -/
lemma lem_toStage1 [Fintype γ] {X : PartialAlloc (Fin 4) γ} (hX : X.IsComplete)
    (hpos : I.val₀ ∅ < I.min4 X) (hall0 : ∀ r : Fin 4, EFXFeas I.val₀ X r) :
    I.DoneOrGe (I.min4 X) := by
  obtain ⟨b₁, hb₁⟩ := exists_EFXBest (I.val 1) X
  obtain ⟨b₂, hb₂⟩ := exists_EFXBest (I.val 2) X
  obtain ⟨b₃, hb₃⟩ := exists_EFXBest (I.val 3) X
  by_cases h12 : b₁ = b₂
  · -- Agents 1 and 2 share EFXBest bundle b₁! Put b₁ in slot 3!
    obtain ⟨σ, hσ3, h01, h02⟩ := I.exists_perm_slot3_min0 X b₁
    right
    refine ⟨X.permute σ, Or.inl ⟨(PartialAlloc.isComplete_permute X σ).mpr hX,
      lt_of_lt_of_le hpos (I.min4_le X (σ 0)), h01, h02,
      (EFXFeas_permute σ).mpr (hall0 (σ 0)), (EFXFeas_permute σ).mpr (hall0 (σ 1)),
      (EFXFeas_permute σ).mpr (hall0 (σ 2)),
      Or.inr ⟨1, 2, by decide, by decide, by decide,
        (EFXBest_permute σ).mpr (hσ3.symm ▸ hb₁),
        (EFXBest_permute σ).mpr (hσ3.symm ▸ h12 ▸ hb₂)⟩⟩, I.min4_le X (σ 0)⟩
  · by_cases h13 : b₁ = b₃
    · obtain ⟨σ, hσ3, h01, h02⟩ := I.exists_perm_slot3_min0 X b₁
      right
      refine ⟨X.permute σ, Or.inl ⟨(PartialAlloc.isComplete_permute X σ).mpr hX,
        lt_of_lt_of_le hpos (I.min4_le X (σ 0)), h01, h02,
        (EFXFeas_permute σ).mpr (hall0 (σ 0)), (EFXFeas_permute σ).mpr (hall0 (σ 1)),
        (EFXFeas_permute σ).mpr (hall0 (σ 2)),
        Or.inr ⟨1, 3, by decide, by decide, by decide,
          (EFXBest_permute σ).mpr (hσ3.symm ▸ hb₁),
          (EFXBest_permute σ).mpr (hσ3.symm ▸ h13 ▸ hb₃)⟩⟩, I.min4_le X (σ 0)⟩
    · by_cases h23 : b₂ = b₃
      · obtain ⟨σ, hσ3, h01, h02⟩ := I.exists_perm_slot3_min0 X b₂
        right
        refine ⟨X.permute σ, Or.inl ⟨(PartialAlloc.isComplete_permute X σ).mpr hX,
          lt_of_lt_of_le hpos (I.min4_le X (σ 0)), h01, h02,
          (EFXFeas_permute σ).mpr (hall0 (σ 0)), (EFXFeas_permute σ).mpr (hall0 (σ 1)),
          (EFXFeas_permute σ).mpr (hall0 (σ 2)),
          Or.inr ⟨2, 3, by decide, by decide, by decide,
            (EFXBest_permute σ).mpr (hσ3.symm ▸ hb₂),
            (EFXBest_permute σ).mpr (hσ3.symm ▸ h23 ▸ hb₃)⟩⟩, I.min4_le X (σ 0)⟩
      · -- All three b₁, b₂, b₃ are pairwise distinct! Give agent 0 the remaining bundle!
        have hex0 : ∃ b₀ : Fin 4, b₀ ≠ b₁ ∧ b₀ ≠ b₂ ∧ b₀ ≠ b₃ := by
          fin_cases b₁ <;> fin_cases b₂ <;> fin_cases b₃ <;> simp_all <;> decide
        obtain ⟨b₀, h01, h02, h03⟩ := hex0
        left
        refine ⟨X, I.partEF2X_of_inj hX
          (fun a => match a with | ⟨0, _⟩ => b₀ | ⟨1, _⟩ => b₁ | ⟨2, _⟩ => b₂ | ⟨3, _⟩ => b₃)
          ?_ ?_ ?_⟩
        · intro x y hxy
          fin_cases x <;> fin_cases y <;> simp_all
        · exact (hall0 b₀).toEF2XFeas I.mono₀
        · intro a ha
          fin_cases a
          · exact absurd rfl ha
          · exact (hb₁.toEFXFeas (I.mono 1 (by decide))).toEF2XFeas (I.mono 1 (by decide))
          · exact (hb₂.toEFXFeas (I.mono 2 (by decide))).toEF2XFeas (I.mono 2 (by decide))
          · exact (hb₃.toEFXFeas (I.mono 3 (by decide))).toEF2XFeas (I.mono 3 (by decide))

/-- **Lemma `ToGoodPart2` (arXiv:2412.00254)**:
Any complete partition with `val₀ ∅ < min4 X` yields `DoneOrGe (min4 X)`, and `DoneOrBetter (min4 X)`
if some bundle is not `EFX`-feasible for agent `0`. -/
lemma lem_toGoodPart2 [Fintype γ] {X : PartialAlloc (Fin 4) γ} (hX : X.IsComplete)
    (hpos : I.val₀ ∅ < I.min4 X) :
    I.DoneOrGe (I.min4 X) ∧
    ((∃ r : Fin 4, ¬ EFXFeas I.val₀ X r) → I.DoneOrBetter (I.min4 X)) := by
  obtain ⟨Y, hY, hall0, hle, hlt⟩ := I.pr_agent0 hX hpos
  have hYpos : I.val₀ ∅ < I.min4 Y := lt_of_lt_of_le hpos hle
  have hYres := I.lem_toStage1 hY hYpos hall0
  exact ⟨I.doneOrGe_of_le hle hYres, fun hbad => I.doneOrBetter_of_lt (hlt hbad) hYres⟩

/-- **Lemma `ToGoodPart0` (arXiv:2412.00254)**. -/
lemma lem_toGoodPart0 [Fintype γ] {X : PartialAlloc (Fin 4) γ} (hX : X.IsComplete)
    {j : Fin 4} (hj : j ≠ 0)
    (h0_0 : EFXFeas I.val₀ X 0) (h0_1 : EFXFeas I.val₀ X 1) (h0_2 : EFXFeas I.val₀ X 2)
    (hj_3 : EFXFeas (I.val j) X 3)
    (hpos : I.val₀ ∅ < min (min (I.val₀ (X.bundle 0)) (I.val₀ (X.bundle 1))) (I.val₀ (X.bundle 2))) :
    I.DoneOrGe (min (min (I.val₀ (X.bundle 0)) (I.val₀ (X.bundle 1))) (I.val₀ (X.bundle 2))) := by
  let m3 := min (min (I.val₀ (X.bundle 0)) (I.val₀ (X.bundle 1))) (I.val₀ (X.bundle 2))
  have hm3_le : ∀ r : Fin 4, r ≠ 3 → m3 ≤ I.val₀ (X.bundle r) := by
    intro r hr
    fin_cases r
    · exact le_trans (min_le_left _ _) (min_le_left _ _)
    · exact le_trans (min_le_left _ _) (min_le_right _ _)
    · exact min_le_right _ _
    · exact absurd rfl hr
  have h0_feas : ∀ r : Fin 4, r ≠ 3 → EFXFeas I.val₀ X r := by
    intro r hr; fin_cases r <;> first | exact h0_0 | exact h0_1 | exact h0_2 | exact absurd rfl hr
  by_cases htwo : ∃ a b : Fin 4, a ≠ 0 ∧ b ≠ 0 ∧ a ≠ b ∧ EFXBest (I.val a) X 3 ∧ EFXBest (I.val b) X 3
  · obtain ⟨a, b, ha, hb, hab, hba, hbb⟩ := htwo
    obtain ⟨σ, hσ3, h01, h02⟩ := I.exists_perm_slot3_min0 X 3
    have hne3 : ∀ r : Fin 4, r ≠ 3 → σ r ≠ 3 := fun r hr hEq => hr (σ.injective (hEq.trans hσ3.symm))
    right
    refine ⟨X.permute σ, Or.inl ⟨(PartialAlloc.isComplete_permute X σ).mpr hX,
      lt_of_lt_of_le hpos (hm3_le (σ 0) (hne3 0 (by decide))), h01, h02,
      (EFXFeas_permute σ).mpr (h0_feas (σ 0) (hne3 0 (by decide))),
      (EFXFeas_permute σ).mpr (h0_feas (σ 1) (hne3 1 (by decide))),
      (EFXFeas_permute σ).mpr (h0_feas (σ 2) (hne3 2 (by decide))),
      Or.inr ⟨a, b, ha, hb, hab,
        (EFXBest_permute σ).mpr (hσ3.symm ▸ hba),
        (EFXBest_permute σ).mpr (hσ3.symm ▸ hbb)⟩⟩, hm3_le (σ 0) (hne3 0 (by decide))⟩
  · -- At most one nonzero agent has 3 as EFXBest; so some i ∉ {0, j'} has EFXBest c ≠ 3!
    have hex_pair : ∃ j' i : Fin 4, j' ≠ 0 ∧ i ≠ 0 ∧ i ≠ j' ∧
        EFXFeas (I.val j') X 3 ∧ ∃ c : Fin 4, c ≠ 3 ∧ EFXFeas (I.val i) X c := by
      by_cases hone : ∃ a : Fin 4, a ≠ 0 ∧ EFXBest (I.val a) X 3
      · obtain ⟨a, ha, hba⟩ := hone
        have hex_i : ∃ i : Fin 4, i ≠ 0 ∧ i ≠ a := by
          fin_cases a <;> simp_all <;> decide
        obtain ⟨i, hi0, hia⟩ := hex_i
        obtain ⟨c, hc⟩ := exists_EFXBest (I.val i) X
        have hc3 : c ≠ 3 := by
          intro hEq; subst hEq
          exact htwo ⟨a, i, ha, hi0, Ne.symm hia, hba, hc⟩
        exact ⟨a, i, ha, hi0, hia, hba.toEFXFeas (I.mono a ha), c, hc3, hc.toEFXFeas (I.mono i hi0)⟩
      · have hex_i : ∃ i : Fin 4, i ≠ 0 ∧ i ≠ j := by
          fin_cases j <;> simp_all <;> decide
        obtain ⟨i, hi0, hij⟩ := hex_i
        obtain ⟨c, hc⟩ := exists_EFXBest (I.val i) X
        have hc3 : c ≠ 3 := fun hEq => hone ⟨i, hi0, hEq ▸ hc⟩
        exact ⟨j, i, hj, hi0, hij, hj_3, c, hc3, hc.toEFXFeas (I.mono i hi0)⟩
    obtain ⟨j', i, hj'0, hi0, hij', hj'3, c, hc3, hic⟩ := hex_pair
    obtain ⟨σ, hσ2, hσ3, h01⟩ := I.exists_perm_slots23_min0 X hc3
    have hne3 : ∀ r : Fin 4, r ≠ 3 → σ r ≠ 3 := fun r hr hEq => hr (σ.injective (hEq.trans hσ3.symm))
    right
    refine ⟨X.permute σ, Or.inr ⟨(PartialAlloc.isComplete_permute X σ).mpr hX,
      lt_of_lt_of_le hpos (hm3_le (σ 0) (hne3 0 (by decide))), h01,
      (EFXFeas_permute σ).mpr (h0_feas (σ 0) (hne3 0 (by decide))),
      (EFXFeas_permute σ).mpr (h0_feas (σ 1) (hne3 1 (by decide))),
      i, j', hi0, hj'0, hij',
      (EFXFeas_permute σ).mpr (hσ2.symm ▸ hic),
      (EFXFeas_permute σ).mpr (hσ3.symm ▸ hj'3)⟩, hm3_le (σ 0) (hne3 0 (by decide))⟩

/-- **Lemma `ToGoodPart1` (arXiv:2412.00254)**. -/
lemma lem_toGoodPart1 [Fintype γ] {X : PartialAlloc (Fin 4) γ} (hX : X.IsComplete)
    {j : Fin 4} (hj : j ≠ 0) (hj_3 : EFXFeas (I.val j) X 3)
    (hpos : I.val₀ ∅ < min (min (I.val₀ (X.bundle 0)) (I.val₀ (X.bundle 1))) (I.val₀ (X.bundle 2))) :
    I.DoneOrGe (min (min (I.val₀ (X.bundle 0)) (I.val₀ (X.bundle 1))) (I.val₀ (X.bundle 2))) := by
  -- Permute {0, 1, 2} so bundle 0 achieves min3 (slot 3 stays fixed!)
  obtain ⟨σ, hσ3, h01, h02⟩ := I.exists_perm_slot3_min0 X 3
  let Y := X.permute σ
  have hY : Y.IsComplete := (PartialAlloc.isComplete_permute X σ).mpr hX
  have hj_Y3 : EFXFeas (I.val j) Y 3 := (EFXFeas_permute σ).mpr (hσ3.symm ▸ hj_3)
  have hm3_eq : I.val₀ (Y.bundle 0) =
      min (min (I.val₀ (X.bundle 0)) (I.val₀ (X.bundle 1))) (I.val₀ (X.bundle 2)) := by
    have hle_m3 : I.val₀ (Y.bundle 0) ≤
        min (min (I.val₀ (X.bundle 0)) (I.val₀ (X.bundle 1))) (I.val₀ (X.bundle 2)) := by
      have hall : ∀ r : Fin 4, r ≠ 3 → I.val₀ (Y.bundle 0) ≤ I.val₀ (X.bundle r) := by
        intro r hr
        have hsr3 : σ.symm r ≠ 3 := fun hEq => hr (by rw [← hσ3, ← hEq]; simp)
        have hle_y : I.val₀ (Y.bundle 0) ≤ I.val₀ (Y.bundle (σ.symm r)) := by
          generalize hq : σ.symm r = q
          rw [hq] at hsr3
          fin_cases q
          · exact le_rfl
          · exact h01
          · exact h02
          · exact absurd rfl hsr3
        simpa [Y] using hle_y
      exact le_min (le_min (hall 0 (by decide)) (hall 1 (by decide))) (hall 2 (by decide))
    have hge_m3 : min (min (I.val₀ (X.bundle 0)) (I.val₀ (X.bundle 1))) (I.val₀ (X.bundle 2)) ≤
        I.val₀ (Y.bundle 0) := by
      have h0ne3 : σ 0 ≠ 3 := fun hEq => absurd (σ.injective (hEq.trans hσ3.symm)) (by decide)
      change min (min (I.val₀ (X.bundle 0)) (I.val₀ (X.bundle 1))) (I.val₀ (X.bundle 2)) ≤
        I.val₀ (X.bundle (σ 0))
      generalize hq : σ 0 = q
      rw [hq] at h0ne3
      fin_cases q
      · exact le_trans (min_le_left _ _) (min_le_left _ _)
      · exact le_trans (min_le_left _ _) (min_le_right _ _)
      · exact min_le_right _ _
      · exact absurd rfl h0ne3
    exact le_antisymm hle_m3 hge_m3
  rw [← hm3_eq] at hpos ⊢
  -- Note Y0, Y1, Y2 are nonempty disjoint, so Y0 < Y1 and Y0 < Y2!
  have hY0_ne : (Y.bundle 0).Nonempty := I.nonempty_of_empty_lt₀ hpos
  have hY0_lt_Y1 : I.val₀ (Y.bundle 0) < I.val₀ (Y.bundle 1) := by
    refine lt_of_le_of_ne h01 (I.ne_of_val₀_ne fun hEq => ?_)
    obtain ⟨x, hx⟩ := hY0_ne
    exact Finset.disjoint_left.mp (Y.pairwise_disjoint (by decide : (0 : Fin 4) ≠ 1)) hx (hEq ▸ hx)
  have hY0_lt_Y2 : I.val₀ (Y.bundle 0) < I.val₀ (Y.bundle 2) := by
    refine lt_of_le_of_ne h02 (I.ne_of_val₀_ne fun hEq => ?_)
    obtain ⟨x, hx⟩ := hY0_ne
    exact Finset.disjoint_left.mp (Y.pairwise_disjoint (by decide : (0 : Fin 4) ≠ 2)) hx (hEq ▸ hx)
  obtain ⟨B1, hB1_sub, hB1_gt, hB1_efx⟩ := I.exists_minimal_gt₀ hY0_lt_Y1
  obtain ⟨B2, hB2_sub, hB2_gt, hB2_efx⟩ := I.exists_minimal_gt₀ hY0_lt_Y2
  let B3 := Y.bundle 3 ∪ (Y.bundle 1 \ B1) ∪ (Y.bundle 2 \ B2)
  have h01' : Disjoint (Y.bundle 0) B1 :=
    (Y.pairwise_disjoint (by decide : (0 : Fin 4) ≠ 1)).mono_right hB1_sub
  have h02' : Disjoint (Y.bundle 0) B2 :=
    (Y.pairwise_disjoint (by decide : (0 : Fin 4) ≠ 2)).mono_right hB2_sub
  have h03' : Disjoint (Y.bundle 0) B3 := by
    refine Finset.disjoint_union_right.mpr ⟨Finset.disjoint_union_right.mpr
      ⟨Y.pairwise_disjoint (by decide : (0 : Fin 4) ≠ 3),
       (Y.pairwise_disjoint (by decide : (0 : Fin 4) ≠ 1)).mono_right Finset.sdiff_subset⟩,
      (Y.pairwise_disjoint (by decide : (0 : Fin 4) ≠ 2)).mono_right Finset.sdiff_subset⟩
  have h12' : Disjoint B1 B2 :=
    ((Y.pairwise_disjoint (by decide : (1 : Fin 4) ≠ 2)).mono_left hB1_sub).mono_right hB2_sub
  have h13' : Disjoint B1 B3 := by
    refine Finset.disjoint_union_right.mpr ⟨Finset.disjoint_union_right.mpr
      ⟨(Y.pairwise_disjoint (by decide : (1 : Fin 4) ≠ 3)).mono_left hB1_sub,
       Finset.disjoint_sdiff⟩,
      ((Y.pairwise_disjoint (by decide : (1 : Fin 4) ≠ 2)).mono_left hB1_sub).mono_right Finset.sdiff_subset⟩
  have h23' : Disjoint B2 B3 := by
    refine Finset.disjoint_union_right.mpr ⟨Finset.disjoint_union_right.mpr
      ⟨(Y.pairwise_disjoint (by decide : (2 : Fin 4) ≠ 3)).mono_left hB2_sub,
       ((Y.pairwise_disjoint (by decide : (2 : Fin 4) ≠ 1)).mono_left hB2_sub).mono_right Finset.sdiff_subset⟩,
      Finset.disjoint_sdiff⟩
  let Z := mkAlloc4 (Y.bundle 0) B1 B2 B3 h01' h02' h03' h12' h13' h23'
  have hZ : Z.IsComplete := mkAlloc4_isComplete (fun g => by
    obtain ⟨r, hr⟩ := (Y.isComplete_iff).mp hY g
    fin_cases r
    · exact Or.inl hr
    · by_cases hmem : g ∈ B1
      · exact Or.inr (Or.inl hmem)
      · exact Or.inr (Or.inr (Or.inr (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hr, hmem⟩)))))
    · by_cases hmem : g ∈ B2
      · exact Or.inr (Or.inr (Or.inl hmem))
      · exact Or.inr (Or.inr (Or.inr (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hr, hmem⟩))))
    · exact Or.inr (Or.inr (Or.inr (Finset.mem_union_left _ (Finset.mem_union_left _ hr)))))
  have hj_Z3 : EFXFeas (I.val j) Z 3 := by
    intro s
    have hsub3 : Y.bundle 3 ⊆ B3 := Finset.subset_union_left.trans Finset.subset_union_left
    have hle3 : I.val j (Y.bundle 3) ≤ I.val j B3 := I.mono j hj hsub3
    fin_cases s
    · exact le_trans (hj_Y3 0) hle3
    · exact le_trans (bestKVal_mono_set (I.mono j hj) 1 hB1_sub) (le_trans (hj_Y3 1) hle3)
    · exact le_trans (bestKVal_mono_set (I.mono j hj) 1 hB2_sub) (le_trans (hj_Y3 2) hle3)
    · exact bestKVal_le_val (I.mono j hj) 1 B3
  have hm3_Z : min (min (I.val₀ (Z.bundle 0)) (I.val₀ (Z.bundle 1))) (I.val₀ (Z.bundle 2)) = I.val₀ (Y.bundle 0) := by
    simp only [Z, mkAlloc4_0, mkAlloc4_1, mkAlloc4_2]
    rw [min_eq_left (le_of_lt hB1_gt), min_eq_left (le_of_lt hB2_gt)]
  by_cases h0_ok : EFXFeas I.val₀ Z 0
  · have h0_1 : EFXFeas I.val₀ Z 1 := fun s => le_trans (h0_ok s) (le_of_lt hB1_gt)
    have h0_2 : EFXFeas I.val₀ Z 2 := fun s => le_trans (h0_ok s) (le_of_lt hB2_gt)
    have hres := I.lem_toGoodPart0 hZ hj h0_ok h0_1 h0_2 hj_Z3 (by rwa [hm3_Z])
    rwa [hm3_Z] at hres
  · -- Agent 0 EFX-envies Z3 with Z0 (since Z0 does not EFX-envy Z0, Z1, Z2), so Z3 >₀ Z0!
    have hZ0_lt_Z3 : I.val₀ (Z.bundle 0) < I.val₀ (Z.bundle 3) := by
      unfold EFXFeas at h0_ok
      push Not at h0_ok
      obtain ⟨s, hs⟩ := h0_ok
      fin_cases s
      · exact absurd (bestKVal_le_val I.mono₀ 1 (Z.bundle 0)) (not_le_of_gt hs)
      · exact absurd hB1_efx (not_le_of_gt hs)
      · exact absurd hB2_efx (not_le_of_gt hs)
      · exact lt_of_lt_of_le hs (bestKVal_le_val I.mono₀ 1 (Z.bundle 3))
    have hmin4_Z : I.min4 Z = I.val₀ (Y.bundle 0) := by
      apply le_antisymm (I.min4_le Z 0)
      rw [I.le_min4_iff]
      intro r
      fin_cases r
      · exact le_rfl
      · exact le_of_lt hB1_gt
      · exact le_of_lt hB2_gt
      · exact le_of_lt hZ0_lt_Z3
    have hres := (I.lem_toGoodPart2 hZ (by rwa [hmin4_Z])).1
    rwa [hmin4_Z] at hres

/-- **Lemma `ToGoodPart4` (arXiv:2412.00254)**. -/
lemma lem_toGoodPart4 [Fintype γ] {X : PartialAlloc (Fin 4) γ} (hX : X.IsComplete)
    {i j : Fin 4} (hi : i ≠ 0) (hj : j ≠ 0) (hij : i ≠ j)
    (hi_2 : EFXFeas (I.val i) X 2) (hj_3 : EFXFeas (I.val j) X 3)
    (h01_efx : bestKVal I.val₀ 1 (X.bundle 1) ≤ I.val₀ (X.bundle 0))
    (h0_lt_1 : I.val₀ (X.bundle 0) < I.val₀ (X.bundle 1))
    (hpos : I.val₀ ∅ < I.val₀ (X.bundle 0)) :
    I.DoneOrGe (I.val₀ (X.bundle 0)) := by
  by_cases h0_ok : EFXFeas I.val₀ X 0
  · right
    exact ⟨X, Or.inr ⟨hX, hpos, le_of_lt h0_lt_1, h0_ok,
      fun s => le_trans (h0_ok s) (le_of_lt h0_lt_1), i, j, hi, hj, hij, hi_2, hj_3⟩, le_rfl⟩
  · unfold EFXFeas at h0_ok
    push Not at h0_ok
    obtain ⟨s, hs⟩ := h0_ok
    fin_cases s
    · exact absurd (bestKVal_le_val I.mono₀ 1 (X.bundle 0)) (not_le_of_gt hs)
    · exact absurd h01_efx (not_le_of_gt hs)
    · have h0_lt_2 : I.val₀ (X.bundle 0) < I.val₀ (X.bundle 2) :=
        lt_of_lt_of_le hs (bestKVal_le_val I.mono₀ 1 (X.bundle 2))
      have hm3 : min (min (I.val₀ (X.bundle 0)) (I.val₀ (X.bundle 1))) (I.val₀ (X.bundle 2)) =
          I.val₀ (X.bundle 0) := by
        rw [min_eq_left (le_of_lt h0_lt_1), min_eq_left (le_of_lt h0_lt_2)]
      have hres := I.lem_toGoodPart1 hX hj hj_3 (by rwa [hm3])
      rwa [hm3] at hres
    · -- Swap slots 2 and 3, apply ToGoodPart1 with agent i!
      have h0_lt_3 : I.val₀ (X.bundle 0) < I.val₀ (X.bundle 3) :=
        lt_of_lt_of_le hs (bestKVal_le_val I.mono₀ 1 (X.bundle 3))
      let σ : Equiv.Perm (Fin 4) := Equiv.swap 2 3
      let Y := X.permute σ
      have hY : Y.IsComplete := (PartialAlloc.isComplete_permute X σ).mpr hX
      have hi_Y3 : EFXFeas (I.val i) Y 3 :=
        (EFXFeas_permute σ).mpr (by simpa only [σ, swap23_3] using hi_2)
      have hm3 : min (min (I.val₀ (Y.bundle 0)) (I.val₀ (Y.bundle 1))) (I.val₀ (Y.bundle 2)) =
          I.val₀ (X.bundle 0) := by
        have hY0 : Y.bundle 0 = X.bundle 0 := by simp only [Y, bundle_permute_eq, σ, swap23_0]
        have hY1 : Y.bundle 1 = X.bundle 1 := by simp only [Y, bundle_permute_eq, σ, swap23_1]
        have hY2 : Y.bundle 2 = X.bundle 3 := by simp only [Y, bundle_permute_eq, σ, swap23_2]
        rw [hY0, hY1, hY2, min_eq_left (le_of_lt h0_lt_1), min_eq_left (le_of_lt h0_lt_3)]
      have hres := I.lem_toGoodPart1 hY hi hi_Y3 (by rwa [hm3])
      rwa [hm3] at hres

/-- **Lemma `ToGoodPart3` (arXiv:2412.00254)**:
For any (possibly incomplete!) partial 4-allocation `Y` where `Y.bundle 2` is `EFX`-feasible for `i`
and `Y.bundle 3` is `EFX`-feasible for `j` (`i ≠ j`, `i, j ≠ 0`), and `val₀ ∅ < min (Y 0) (Y 1)`,
we get `DoneOrGe (min (Y 0) (Y 1))` over *all* items! -/
lemma lem_toGoodPart3 [Fintype γ] {Y : PartialAlloc (Fin 4) γ}
    {i j : Fin 4} (hi : i ≠ 0) (hj : j ≠ 0) (hij : i ≠ j)
    (hi_2 : EFXFeas (I.val i) Y 2) (hj_3 : EFXFeas (I.val j) Y 3)
    (hpos : I.val₀ ∅ < min (I.val₀ (Y.bundle 0)) (I.val₀ (Y.bundle 1))) :
    I.DoneOrGe (min (I.val₀ (Y.bundle 0)) (I.val₀ (Y.bundle 1))) := by
  -- WLOG val₀ (Y 0) < val₀ (Y 1) by swapping slots 0 and 1 if needed
  wlog h01 : I.val₀ (Y.bundle 0) ≤ I.val₀ (Y.bundle 1) generalizing Y
  · let σ : Equiv.Perm (Fin 4) := Equiv.swap 0 1
    have hres := this (Y := Y.permute σ)
      ((EFXFeas_permute σ).mpr (by simpa only [σ, swap01_2] using hi_2))
      ((EFXFeas_permute σ).mpr (by simpa only [σ, swap01_3] using hj_3))
      (by simpa only [bundle_permute_eq, σ, swap01_0, swap01_1, min_comm] using hpos)
      (by simpa only [bundle_permute_eq, σ, swap01_0, swap01_1] using le_of_not_ge h01)
    simpa only [bundle_permute_eq, σ, swap01_0, swap01_1, min_comm] using hres
  have hY0_pos : I.val₀ ∅ < I.val₀ (Y.bundle 0) := lt_of_lt_of_le hpos (min_le_left _ _)
  have hY0_lt_Y1 : I.val₀ (Y.bundle 0) < I.val₀ (Y.bundle 1) := by
    refine lt_of_le_of_ne h01 (I.ne_of_val₀_ne fun hEq => ?_)
    obtain ⟨x, hx⟩ := I.nonempty_of_empty_lt₀ hY0_pos
    exact Finset.disjoint_left.mp (Y.pairwise_disjoint (by decide : (0 : Fin 4) ≠ 1)) hx (hEq ▸ hx)
  rw [min_eq_left h01]
  obtain ⟨B1, hB1_sub, hB1_gt, hB1_efx⟩ := I.exists_minimal_gt₀ hY0_lt_Y1
  let U := Y.pool ∪ (Y.bundle 1 \ B1)
  have hU_disj0 : Disjoint (Y.bundle 0) U :=
    Finset.disjoint_union_right.mpr ⟨Y.disjoint_bundle_pool 0,
      (Y.pairwise_disjoint (by decide : (0 : Fin 4) ≠ 1)).mono_right Finset.sdiff_subset⟩
  have hU_disjB1 : Disjoint B1 U :=
    Finset.disjoint_union_right.mpr ⟨(Y.disjoint_bundle_pool 1).mono_left hB1_sub, Finset.disjoint_sdiff⟩
  have hU_disj2 : Disjoint (Y.bundle 2) U :=
    Finset.disjoint_union_right.mpr ⟨Y.disjoint_bundle_pool 2,
      (Y.pairwise_disjoint (by decide : (2 : Fin 4) ≠ 1)).mono_right Finset.sdiff_subset⟩
  have hU_disj3 : Disjoint (Y.bundle 3) U :=
    Finset.disjoint_union_right.mpr ⟨Y.disjoint_bundle_pool 3,
      (Y.pairwise_disjoint (by decide : (3 : Fin 4) ≠ 1)).mono_right Finset.sdiff_subset⟩
  have h01' : Disjoint (Y.bundle 0) B1 :=
    (Y.pairwise_disjoint (by decide : (0 : Fin 4) ≠ 1)).mono_right hB1_sub
  -- Helper: finish once we split `Y2 ∪ Y3 ∪ U = C2 ⊔ C3` with EFXFeas for i, j!
  have hfinish : ∀ C2 C3 : Finset γ,
      Disjoint C2 C3 → C2 ∪ C3 = Y.bundle 2 ∪ Y.bundle 3 ∪ U →
      bestKVal (I.val i) 1 C3 ≤ I.val i C2 → I.val i (Y.bundle 2) ≤ I.val i C2 →
      bestKVal (I.val j) 1 C2 ≤ I.val j C3 → I.val j (Y.bundle 3) ≤ I.val j C3 →
      I.DoneOrGe (I.val₀ (Y.bundle 0)) := by
    intro C2 C3 h23 hUeq hiC3 hi_ge hjC2 hj_ge
    have hdisj_all : ∀ S, Disjoint S (Y.bundle 2) → Disjoint S (Y.bundle 3) → Disjoint S U →
        Disjoint S C2 ∧ Disjoint S C3 := by
      intro S h2 h3 hU
      have htot : Disjoint S (C2 ∪ C3) := by
        rw [hUeq]
        exact Finset.disjoint_union_right.mpr ⟨Finset.disjoint_union_right.mpr ⟨h2, h3⟩, hU⟩
      exact Finset.disjoint_union_right.mp htot
    obtain ⟨h02', h03'⟩ := hdisj_all (Y.bundle 0)
      (Y.pairwise_disjoint (by decide : (0 : Fin 4) ≠ 2))
      (Y.pairwise_disjoint (by decide : (0 : Fin 4) ≠ 3)) hU_disj0
    obtain ⟨h12', h13'⟩ := hdisj_all B1
      ((Y.pairwise_disjoint (by decide : (1 : Fin 4) ≠ 2)).mono_left hB1_sub)
      ((Y.pairwise_disjoint (by decide : (1 : Fin 4) ≠ 3)).mono_left hB1_sub) hU_disjB1
    let X := mkAlloc4 (Y.bundle 0) B1 C2 C3 h01' h02' h03' h12' h13' h23
    have hX : X.IsComplete := mkAlloc4_isComplete (fun g => by
      by_cases hp : g ∈ Y.pool
      · have : g ∈ C2 ∪ C3 := hUeq.symm ▸ Finset.mem_union_right _ (Finset.mem_union_left _ hp)
        rcases Finset.mem_union.mp this with h2 | h3
        · exact Or.inr (Or.inr (Or.inl h2))
        · exact Or.inr (Or.inr (Or.inr h3))
      · obtain ⟨r, hr⟩ := (Y.mem_allocated_iff g).mp (by
          have := Y.allocated_union_pool
          have hg : g ∈ Y.allocated ∪ Y.pool := this.symm ▸ Finset.mem_univ g
          exact (Finset.mem_union.mp hg).resolve_right hp)
        fin_cases r
        · exact Or.inl hr
        · by_cases hmem : g ∈ B1
          · exact Or.inr (Or.inl hmem)
          · have : g ∈ C2 ∪ C3 :=
              hUeq.symm ▸ Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hr, hmem⟩))
            rcases Finset.mem_union.mp this with h2 | h3
            · exact Or.inr (Or.inr (Or.inl h2))
            · exact Or.inr (Or.inr (Or.inr h3))
        · have : g ∈ C2 ∪ C3 := hUeq.symm ▸ Finset.mem_union_left _ (Finset.mem_union_left _ hr)
          rcases Finset.mem_union.mp this with h2 | h3
          · exact Or.inr (Or.inr (Or.inl h2))
          · exact Or.inr (Or.inr (Or.inr h3))
        · have : g ∈ C2 ∪ C3 := hUeq.symm ▸ Finset.mem_union_left _ (Finset.mem_union_right _ hr)
          rcases Finset.mem_union.mp this with h2 | h3
          · exact Or.inr (Or.inr (Or.inl h2))
          · exact Or.inr (Or.inr (Or.inr h3)))
    have hi_X2 : EFXFeas (I.val i) X 2 := by
      intro s
      fin_cases s
      · exact le_trans (hi_2 0) hi_ge
      · exact le_trans (bestKVal_mono_set (I.mono i hi) 1 hB1_sub) (le_trans (hi_2 1) hi_ge)
      · exact bestKVal_le_val (I.mono i hi) 1 C2
      · exact hiC3
    have hj_X3 : EFXFeas (I.val j) X 3 := by
      intro s
      fin_cases s
      · exact le_trans (hj_3 0) hj_ge
      · exact le_trans (bestKVal_mono_set (I.mono j hj) 1 hB1_sub) (le_trans (hj_3 1) hj_ge)
      · exact hjC2
      · exact bestKVal_le_val (I.mono j hj) 1 C3
    exact I.lem_toGoodPart4 (X := X) hX hi hj hij hi_X2 hj_X3 hB1_efx hB1_gt hY0_pos
  -- Case 1: j does not EFX-envy Y2 ∪ U with Y3
  by_cases hj_ok : bestKVal (I.val j) 1 (Y.bundle 2 ∪ U) ≤ I.val j (Y.bundle 3)
  · refine hfinish (Y.bundle 2 ∪ U) (Y.bundle 3)
      (Finset.disjoint_union_left.mpr ⟨Y.pairwise_disjoint (by decide : (2 : Fin 4) ≠ 3), hU_disj3.symm⟩)
      (by ext x; simp only [Finset.mem_union]; tauto)
      (le_trans (hi_2 3) (I.mono i hi Finset.subset_union_left))
      (I.mono i hi Finset.subset_union_left)
      hj_ok le_rfl
  · -- Case 2: i does not EFX-envy Y3 ∪ U with Y2
    by_cases hi_ok : bestKVal (I.val i) 1 (Y.bundle 3 ∪ U) ≤ I.val i (Y.bundle 2)
    · refine hfinish (Y.bundle 2) (Y.bundle 3 ∪ U)
        (Finset.disjoint_union_right.mpr ⟨Y.pairwise_disjoint (by decide : (2 : Fin 4) ≠ 3), hU_disj2⟩)
        (by ext x; simp only [Finset.mem_union]; tauto)
        hi_ok le_rfl
        (le_trans (hj_3 2) (I.mono j hj Finset.subset_union_left))
        (I.mono j hj Finset.subset_union_left)
    · -- Case 3: Both envy! Run 2-bundle PR for agent i on (Y2, Y3 ∪ U)!
      have hj_lt : I.val j (Y.bundle 3) < I.val j (Y.bundle 2 ∪ U) :=
        lt_of_lt_of_le (lt_of_not_ge hj_ok) (bestKVal_le_val (I.mono j hj) 1 _)
      have hi_lt : I.val i (Y.bundle 2) < I.val i (Y.bundle 3 ∪ U) :=
        lt_of_lt_of_le (lt_of_not_ge hi_ok) (bestKVal_le_val (I.mono i hi) 1 _)
      have hdisj_in : Disjoint (Y.bundle 2) (Y.bundle 3 ∪ U) :=
        Finset.disjoint_union_right.mpr ⟨Y.pairwise_disjoint (by decide : (2 : Fin 4) ≠ 3), hU_disj2⟩
      obtain ⟨P1, P2, hPdisj, hPU, hP1_efx, hP2_efx, hPmin⟩ := I.pr_two_cancelable hi hdisj_in
      have hi_P1 : I.val i (Y.bundle 2) ≤ I.val i P1 :=
        le_trans (le_of_eq (min_eq_left (le_of_lt hi_lt)).symm) (le_trans hPmin (min_le_left _ _))
      have hi_P2 : I.val i (Y.bundle 2) ≤ I.val i P2 :=
        le_trans (le_of_eq (min_eq_left (le_of_lt hi_lt)).symm) (le_trans hPmin (min_le_right _ _))
      have hdisj_j : Disjoint (Y.bundle 3) (Y.bundle 2 ∪ U) :=
        Finset.disjoint_union_right.mpr ⟨Y.pairwise_disjoint (by decide : (3 : Fin 4) ≠ 2), hU_disj3⟩
      have hUeq_j : P1 ∪ P2 = Y.bundle 3 ∪ (Y.bundle 2 ∪ U) := by
        rw [hPU, ← Finset.union_assoc, Finset.union_comm (Y.bundle 2) (Y.bundle 3), Finset.union_assoc]
      have hj_mms : I.val j (Y.bundle 3) ≤ max (I.val j P1) (I.val j P2) := by
        have h := (I.cancel j hj).mms_two hPdisj hdisj_j hUeq_j
        rwa [min_eq_left (le_of_lt hj_lt)] at h
      by_cases hP12_j : I.val j P1 ≤ I.val j P2
      · refine hfinish P1 P2 hPdisj (by rw [hPU, ← Finset.union_assoc])
          hP1_efx hi_P1
          (le_trans (bestKVal_le_val (I.mono j hj) 1 P1) hP12_j)
          (by rwa [max_eq_right hP12_j] at hj_mms)
      · have hP21_j : I.val j P2 ≤ I.val j P1 := le_of_not_ge hP12_j
        refine hfinish P2 P1 hPdisj.symm (by rw [Finset.union_comm, hPU, ← Finset.union_assoc])
          hP2_efx hi_P2
          (le_trans (bestKVal_le_val (I.mono j hj) 1 P2) hP21_j)
          (by rwa [max_eq_left hP21_j] at hj_mms)

/-- **Lemma `ToGoodPart from stage 2 case 1` (arXiv:2412.00254)**:
If `Y` has `Y 0 = insert g (X 0)` (`g ∉ X 0`), `Y 1 = X 1`, `X 0 <₀ X 1`, `EFXFeas i Y 2`,
`EFXFeas j Y 3`, then `DoneOrBetter (val₀ (X 0))`! -/
lemma lem_toGoodPart_step [Fintype γ] {Y : PartialAlloc (Fin 4) γ} {A0 : Finset γ}
    {i j : Fin 4} (hi : i ≠ 0) (hj : j ≠ 0) (hij : i ≠ j)
    (hpos : I.val₀ ∅ < I.val₀ A0)
    (h0_lt : I.val₀ A0 < I.val₀ (Y.bundle 0)) (h1_lt : I.val₀ A0 < I.val₀ (Y.bundle 1))
    (hi_2 : EFXFeas (I.val i) Y 2) (hj_3 : EFXFeas (I.val j) Y 3) :
    I.DoneOrBetter (I.val₀ A0) :=
  I.doneOrBetter_of_lt (lt_min h0_lt h1_lt)
    (I.lem_toGoodPart3 hi hj hij hi_2 hj_3 (lt_trans hpos (lt_min h0_lt h1_lt)))

/-- **Lemma `ToGoodPart5` (arXiv:2412.00254)**:
If `X` has `X 2 ⊔ X 3 = Y2 ⊔ Y3`, both `X 2, X 3` do not `EFX`-envy `(X 0, X 1)` for
agent `i`, and both `Y2, Y3` do not `EFX`-envy `(X 0, X 1)` for agent `j` (`i ≠ j`, `i, j ≠ 0`),
then `DoneOrGe (min (X 0) (X 1))`. -/
lemma lem_toGoodPart5 [Fintype γ] {X : PartialAlloc (Fin 4) γ}
    {Y2 Y3 : Finset γ} (hYdisj : Disjoint Y2 Y3) (hUeq : X.bundle 2 ∪ X.bundle 3 = Y2 ∪ Y3)
    {i j : Fin 4} (hi : i ≠ 0) (hj : j ≠ 0) (hij : i ≠ j)
    (hi_0 : bestKVal (I.val i) 1 (X.bundle 0) ≤ min (I.val i (X.bundle 2)) (I.val i (X.bundle 3)))
    (hi_1 : bestKVal (I.val i) 1 (X.bundle 1) ≤ min (I.val i (X.bundle 2)) (I.val i (X.bundle 3)))
    (hj_0 : bestKVal (I.val j) 1 (X.bundle 0) ≤ min (I.val j Y2) (I.val j Y3))
    (hj_1 : bestKVal (I.val j) 1 (X.bundle 1) ≤ min (I.val j Y2) (I.val j Y3))
    (hpos : I.val₀ ∅ < min (I.val₀ (X.bundle 0)) (I.val₀ (X.bundle 1))) :
    I.DoneOrGe (min (I.val₀ (X.bundle 0)) (I.val₀ (X.bundle 1))) := by
  obtain ⟨P1, P2, hPdisj, hPU, hP1_efx, hP2_efx, hPmin_i⟩ :=
    I.pr_two_cancelable hi (X.pairwise_disjoint (by decide : (2 : Fin 4) ≠ 3))
  have hj_mms : min (I.val j Y2) (I.val j Y3) ≤ max (I.val j P1) (I.val j P2) :=
    (I.cancel j hj).mms_two hPdisj hYdisj (hPU.trans hUeq)
  have hdisj_sub : ∀ S, Disjoint S (X.bundle 2) → Disjoint S (X.bundle 3) →
      Disjoint S P1 ∧ Disjoint S P2 := by
    intro S h2 h3
    exact Finset.disjoint_union_right.mp (hPU.symm ▸ Finset.disjoint_union_right.mpr ⟨h2, h3⟩)
  obtain ⟨h0P1, h0P2⟩ := hdisj_sub (X.bundle 0)
    (X.pairwise_disjoint (by decide : (0 : Fin 4) ≠ 2))
    (X.pairwise_disjoint (by decide : (0 : Fin 4) ≠ 3))
  obtain ⟨h1P1, h1P2⟩ := hdisj_sub (X.bundle 1)
    (X.pairwise_disjoint (by decide : (1 : Fin 4) ≠ 2))
    (X.pairwise_disjoint (by decide : (1 : Fin 4) ≠ 3))
  by_cases hP12_j : I.val j P1 ≤ I.val j P2
  · let Z := mkAlloc4 (X.bundle 0) (X.bundle 1) P1 P2
      (X.pairwise_disjoint (by decide : (0 : Fin 4) ≠ 1)) h0P1 h0P2 h1P1 h1P2 hPdisj
    have hi_Z2 : EFXFeas (I.val i) Z 2 := by
      intro s; fin_cases s
      · exact le_trans hi_0 (le_trans hPmin_i (min_le_left _ _))
      · exact le_trans hi_1 (le_trans hPmin_i (min_le_left _ _))
      · exact bestKVal_le_val (I.mono i hi) 1 P1
      · exact hP1_efx
    have hj_Z3 : EFXFeas (I.val j) Z 3 := by
      have hjP2 : min (I.val j Y2) (I.val j Y3) ≤ I.val j P2 := by rwa [max_eq_right hP12_j] at hj_mms
      intro s; fin_cases s
      · exact le_trans hj_0 hjP2
      · exact le_trans hj_1 hjP2
      · exact le_trans (bestKVal_le_val (I.mono j hj) 1 P1) hP12_j
      · exact bestKVal_le_val (I.mono j hj) 1 P2
    exact I.lem_toGoodPart3 (Y := Z) hi hj hij hi_Z2 hj_Z3 hpos
  · have hP21_j : I.val j P2 ≤ I.val j P1 := le_of_not_ge hP12_j
    let Z := mkAlloc4 (X.bundle 0) (X.bundle 1) P2 P1
      (X.pairwise_disjoint (by decide : (0 : Fin 4) ≠ 1)) h0P2 h0P1 h1P2 h1P1 hPdisj.symm
    have hi_Z2 : EFXFeas (I.val i) Z 2 := by
      intro s; fin_cases s
      · exact le_trans hi_0 (le_trans hPmin_i (min_le_right _ _))
      · exact le_trans hi_1 (le_trans hPmin_i (min_le_right _ _))
      · exact bestKVal_le_val (I.mono i hi) 1 P2
      · exact hP2_efx
    have hj_Z3 : EFXFeas (I.val j) Z 3 := by
      have hjP1 : min (I.val j Y2) (I.val j Y3) ≤ I.val j P1 := by rwa [max_eq_left hP21_j] at hj_mms
      intro s; fin_cases s
      · exact le_trans hj_0 hjP1
      · exact le_trans hj_1 hjP1
      · exact le_trans (bestKVal_le_val (I.mono j hj) 1 P2) hP21_j
      · exact bestKVal_le_val (I.mono j hj) 1 P1
    exact I.lem_toGoodPart3 (Y := Z) hi hj hij hi_Z2 hj_Z3 hpos

/-- **Theorem `Stage 1 Proceed` (arXiv:2412.00254)**:
From any `Stage A` partition `X`, we achieve `DoneOrBetter (val₀ (X 0))`. -/
theorem thm_stageA_proceed [Fintype γ] {X : PartialAlloc (Fin 4) γ} (hA : I.InStageA X) :
    I.DoneOrBetter (I.val₀ (X.bundle 0)) := by
  obtain ⟨hX, hpos, h01, h02, h0_0, h0_1, _, hcond⟩ := hA
  have hX0_ne : (X.bundle 0).Nonempty := I.nonempty_of_empty_lt₀ hpos
  have h0_lt_1 : I.val₀ (X.bundle 0) < I.val₀ (X.bundle 1) := by
    refine lt_of_le_of_ne h01 (I.ne_of_val₀_ne fun hEq => ?_)
    obtain ⟨x, hx⟩ := hX0_ne
    exact Finset.disjoint_left.mp (X.pairwise_disjoint (by decide : (0 : Fin 4) ≠ 1)) hx (hEq ▸ hx)
  have h0_lt_2 : I.val₀ (X.bundle 0) < I.val₀ (X.bundle 2) := by
    refine lt_of_le_of_ne h02 (I.ne_of_val₀_ne fun hEq => ?_)
    obtain ⟨x, hx⟩ := hX0_ne
    exact Finset.disjoint_left.mp (X.pairwise_disjoint (by decide : (0 : Fin 4) ≠ 2)) hx (hEq ▸ hx)
  -- Helper for Stage Ai
  have hstageAi : ∀ j : Fin 4, j ≠ 0 → EFXBest (I.val j) X 3 →
      ∀ h ∈ X.bundle 3, (∀ x ∈ X.bundle 3, I.val j {h} ≤ I.val j {x}) →
      I.val j (insert h (X.bundle 0)) ≤ I.val j (X.bundle 3 \ {h}) →
      I.DoneOrBetter (I.val₀ (X.bundle 0)) := by
    intro j hj hbst h hh hmin hle
    have hh_not0 : h ∉ X.bundle 0 :=
      Finset.disjoint_right.mp (X.pairwise_disjoint (by decide : (0 : Fin 4) ≠ 3)) hh
    have hh_not1 : h ∉ X.bundle 1 :=
      Finset.disjoint_right.mp (X.pairwise_disjoint (by decide : (1 : Fin 4) ≠ 3)) hh
    have hh_not2 : h ∉ X.bundle 2 :=
      Finset.disjoint_right.mp (X.pairwise_disjoint (by decide : (2 : Fin 4) ≠ 3)) hh
    let X' := mkAlloc4 (insert h (X.bundle 0)) (X.bundle 1) (X.bundle 2) (X.bundle 3 \ {h})
      (Finset.disjoint_insert_left.mpr ⟨hh_not1, X.pairwise_disjoint (by decide : (0 : Fin 4) ≠ 1)⟩)
      (Finset.disjoint_insert_left.mpr ⟨hh_not2, X.pairwise_disjoint (by decide : (0 : Fin 4) ≠ 2)⟩)
      (Finset.disjoint_insert_left.mpr ⟨by simp, (X.pairwise_disjoint (by decide : (0 : Fin 4) ≠ 3)).mono_right Finset.sdiff_subset⟩)
      (X.pairwise_disjoint (by decide : (1 : Fin 4) ≠ 2))
      ((X.pairwise_disjoint (by decide : (1 : Fin 4) ≠ 3)).mono_right Finset.sdiff_subset)
      ((X.pairwise_disjoint (by decide : (2 : Fin 4) ≠ 3)).mono_right Finset.sdiff_subset)
    have hX' : X'.IsComplete := mkAlloc4_isComplete (fun g => by
      by_cases hgh : g = h
      · subst hgh; exact Or.inl (Finset.mem_insert_self g _)
      · obtain ⟨r, hr⟩ := (X.isComplete_iff).mp hX g
        fin_cases r
        · exact Or.inl (Finset.mem_insert_of_mem hr)
        · exact Or.inr (Or.inl hr)
        · exact Or.inr (Or.inr (Or.inl hr))
        · exact Or.inr (Or.inr (Or.inr (Finset.mem_sdiff.mpr ⟨hr, by simp [hgh]⟩))))
    have hw3 : bestKVal (I.val j) 1 (X.bundle 3) = I.val j (X.bundle 3 \ {h}) :=
      bestKVal_one_eq_of_min (I.cancel j hj) hh hmin
    have hj_X'3 : EFXFeas (I.val j) X' 3 := by
      intro s; fin_cases s
      · exact le_trans (bestKVal_le_val (I.mono j hj) 1 _) hle
      · simp only [X', mkAlloc4_3]; rw [← hw3]; exact hbst 1
      · simp only [X', mkAlloc4_3]; rw [← hw3]; exact hbst 2
      · exact bestKVal_le_val (I.mono j hj) 1 _
    have h0_lt' : I.val₀ (X.bundle 0) < I.val₀ (insert h (X.bundle 0)) :=
      I.ssubset_lt₀ (Finset.ssubset_insert hh_not0)
    have hm3_gt : I.val₀ (X.bundle 0) <
        min (min (I.val₀ (X'.bundle 0)) (I.val₀ (X'.bundle 1))) (I.val₀ (X'.bundle 2)) :=
      lt_min (lt_min h0_lt' h0_lt_1) h0_lt_2
    exact I.doneOrBetter_of_lt hm3_gt (I.lem_toGoodPart1 hX' hj hj_X'3 (lt_trans hpos hm3_gt))
  rcases hcond with ⟨j, hj, hbst, h, hh, hmin, hle⟩ | ⟨i, j, hi, hj, hij, hbi, hbj⟩
  · exact hstageAi j hj hbst h hh hmin hle
  · -- Stage Aii: if X.bundle 3 = ∅ then X 3 is empty so bestKVal 1 (X 3) = val ∅ ≤ val X_0,
    -- which actually gives a Stage Ai or EFXFeas directly; handle empty X 3 cleanly!
    rcases (X.bundle 3).eq_empty_or_nonempty with hemp3 | hne3
    · -- Every bundle has bestKVal 1 ≤ val ∅ for both i and j, so ALL 4 bundles are EFXFeas for i & j!
      have hi_all : ∀ r : Fin 4, EFXFeas (I.val i) X r := fun r s => by
        have h1 : bestKVal (I.val i) 1 (X.bundle s) ≤ bestKVal (I.val i) 1 (X.bundle 3) := hbi s
        rw [hemp3, bestKVal_eq_empty_of_card_le (I.mono i hi) (by simp : (∅ : Finset γ).card ≤ 1)] at h1
        exact le_trans h1 (I.mono i hi (Finset.empty_subset _))
      have hj_all : ∀ r : Fin 4, EFXFeas (I.val j) X r := fun r s => by
        have h1 : bestKVal (I.val j) 1 (X.bundle s) ≤ bestKVal (I.val j) 1 (X.bundle 3) := hbj s
        rw [hemp3, bestKVal_eq_empty_of_card_le (I.mono j hj) (by simp : (∅ : Finset γ).card ≤ 1)] at h1
        exact le_trans h1 (I.mono j hj (Finset.empty_subset _))
      left
      exact ⟨X, I.lem_bipartite_ef2x hX hi hj hij
        (h0_0.toEF2XFeas I.mono₀) (h0_1.toEF2XFeas I.mono₀)
        ((hi_all 2).toEF2XFeas (I.mono i hi)) ((hj_all 3).toEF2XFeas (I.mono j hj))
        ⟨0, by decide, (hi_all 0).toEF2XFeas (I.mono i hi)⟩
        ⟨1, by decide, (hj_all 1).toEF2XFeas (I.mono j hj)⟩
        (Or.inl (Or.inl ((hi_all 0).toEF2XFeas (I.mono i hi))))⟩
    · obtain ⟨hi_item, hhi_mem, hhi_min⟩ := I.exists_least1 hi hne3
      obtain ⟨hj_item, hhj_mem, hhj_min⟩ := I.exists_least1 hj hne3
      by_cases hci : I.val i (insert hi_item (X.bundle 0)) ≤ I.val i (X.bundle 3 \ {hi_item})
      · exact hstageAi i hi hbi hi_item hhi_mem hhi_min hci
      · by_cases hcj : I.val j (insert hj_item (X.bundle 0)) ≤ I.val j (X.bundle 3 \ {hj_item})
        · exact hstageAi j hj hbj hj_item hhj_mem hhj_min hcj
        · -- Neither satisfies Stage Ai: use ToGoodPart5 on X' = (X1, X2, X0 ∪ {h_i}, X3 \ {h_i})!
          have hhi_not0 : hi_item ∉ X.bundle 0 :=
            Finset.disjoint_right.mp (X.pairwise_disjoint (by decide : (0 : Fin 4) ≠ 3)) hhi_mem
          have hhj_not0 : hj_item ∉ X.bundle 0 :=
            Finset.disjoint_right.mp (X.pairwise_disjoint (by decide : (0 : Fin 4) ≠ 3)) hhj_mem
          let C2 := insert hi_item (X.bundle 0)
          let C3 := X.bundle 3 \ {hi_item}
          let Y2 := insert hj_item (X.bundle 0)
          let Y3 := X.bundle 3 \ {hj_item}
          have hCdisj : Disjoint C2 C3 :=
            Finset.disjoint_insert_left.mpr ⟨by simp [C3],
              (X.pairwise_disjoint (by decide : (0 : Fin 4) ≠ 3)).mono_right Finset.sdiff_subset⟩
          have hYdisj : Disjoint Y2 Y3 :=
            Finset.disjoint_insert_left.mpr ⟨by simp [Y3],
              (X.pairwise_disjoint (by decide : (0 : Fin 4) ≠ 3)).mono_right Finset.sdiff_subset⟩
          have hUeq : C2 ∪ C3 = Y2 ∪ Y3 := by
            ext x
            simp only [C2, C3, Y2, Y3, Finset.mem_union, Finset.mem_insert, Finset.mem_sdiff, Finset.mem_singleton]
            constructor
            · rintro ((rfl | hx0) | ⟨hx3, _⟩)
              · by_cases hEq : x = hj_item
                · exact Or.inl (Or.inl hEq)
                · exact Or.inr ⟨hhi_mem, hEq⟩
              · exact Or.inl (Or.inr hx0)
              · by_cases hEq : x = hj_item
                · exact Or.inl (Or.inl hEq)
                · exact Or.inr ⟨hx3, hEq⟩
            · rintro ((rfl | hx0) | ⟨hx3, _⟩)
              · by_cases hEq : x = hi_item
                · exact Or.inl (Or.inl hEq)
                · exact Or.inr ⟨hhj_mem, hEq⟩
              · exact Or.inl (Or.inr hx0)
              · by_cases hEq : x = hi_item
                · exact Or.inl (Or.inl hEq)
                · exact Or.inr ⟨hx3, hEq⟩
          have hhi_not1 : hi_item ∉ X.bundle 1 :=
            Finset.disjoint_right.mp (X.pairwise_disjoint (by decide : (1 : Fin 4) ≠ 3)) hhi_mem
          have hhi_not2 : hi_item ∉ X.bundle 2 :=
            Finset.disjoint_right.mp (X.pairwise_disjoint (by decide : (2 : Fin 4) ≠ 3)) hhi_mem
          let X' := mkAlloc4 (X.bundle 1) (X.bundle 2) C2 C3
            (X.pairwise_disjoint (by decide : (1 : Fin 4) ≠ 2))
            (Finset.disjoint_insert_right.mpr ⟨hhi_not1, X.pairwise_disjoint (by decide : (1 : Fin 4) ≠ 0)⟩)
            ((X.pairwise_disjoint (by decide : (1 : Fin 4) ≠ 3)).mono_right Finset.sdiff_subset)
            (Finset.disjoint_insert_right.mpr ⟨hhi_not2, X.pairwise_disjoint (by decide : (2 : Fin 4) ≠ 0)⟩)
            ((X.pairwise_disjoint (by decide : (2 : Fin 4) ≠ 3)).mono_right Finset.sdiff_subset)
            hCdisj
          have hX' : X'.IsComplete := mkAlloc4_isComplete (fun g => by
            by_cases hEq : g = hi_item
            · subst hEq; exact Or.inr (Or.inr (Or.inl (Finset.mem_insert_self g _)))
            · obtain ⟨r, hr⟩ := (X.isComplete_iff).mp hX g
              fin_cases r
              · exact Or.inr (Or.inr (Or.inl (Finset.mem_insert_of_mem hr)))
              · exact Or.inl hr
              · exact Or.inr (Or.inl hr)
              · exact Or.inr (Or.inr (Or.inr (Finset.mem_sdiff.mpr ⟨hr, by simp [hEq]⟩))))
          have hwi3 : bestKVal (I.val i) 1 (X.bundle 3) = I.val i C3 :=
            bestKVal_one_eq_of_min (I.cancel i hi) hhi_mem hhi_min
          have hwj3 : bestKVal (I.val j) 1 (X.bundle 3) = I.val j Y3 :=
            bestKVal_one_eq_of_min (I.cancel j hj) hhj_mem hhj_min
          have hi_lt' : I.val i C3 < I.val i C2 := lt_of_not_ge hci
          have hj_lt' : I.val j Y3 < I.val j Y2 := lt_of_not_ge hcj
          have hi_0 : bestKVal (I.val i) 1 (X'.bundle 0) ≤ min (I.val i (X'.bundle 2)) (I.val i (X'.bundle 3)) := by
            simp only [X', mkAlloc4_0, mkAlloc4_2, mkAlloc4_3, min_eq_right (le_of_lt hi_lt')]
            rw [← hwi3]; exact hbi 1
          have hi_1 : bestKVal (I.val i) 1 (X'.bundle 1) ≤ min (I.val i (X'.bundle 2)) (I.val i (X'.bundle 3)) := by
            simp only [X', mkAlloc4_1, mkAlloc4_2, mkAlloc4_3, min_eq_right (le_of_lt hi_lt')]
            rw [← hwi3]; exact hbi 2
          have hj_0 : bestKVal (I.val j) 1 (X'.bundle 0) ≤ min (I.val j Y2) (I.val j Y3) := by
            simp only [X', mkAlloc4_0, min_eq_right (le_of_lt hj_lt')]
            rw [← hwj3]; exact hbj 1
          have hj_1 : bestKVal (I.val j) 1 (X'.bundle 1) ≤ min (I.val j Y2) (I.val j Y3) := by
            simp only [X', mkAlloc4_1, min_eq_right (le_of_lt hj_lt')]
            rw [← hwj3]; exact hbj 2
          have hm12_gt : I.val₀ (X.bundle 0) < min (I.val₀ (X'.bundle 0)) (I.val₀ (X'.bundle 1)) :=
            lt_min h0_lt_1 h0_lt_2
          exact I.doneOrBetter_of_lt hm12_gt
            (I.lem_toGoodPart5 (X := X') hYdisj hUeq hi hj hij hi_0 hi_1 hj_0 hj_1 (lt_trans hpos hm12_gt))

/-- **Theorem `ToPerfect1` (arXiv:2412.00254)**:
Any `Stage B` partition `X` is either `PartEF2X` or can be rearranged into `Stage B1` with the
exact same potential `val₀ (X 0)`. -/
theorem thm_stageB_to_B1 [Fintype γ] {X : PartialAlloc (Fin 4) γ} (hB : I.InStageB X) :
    I.PartEF2X X ∨ ∃ (X' : PartialAlloc (Fin 4) γ) (i j : Fin 4),
      I.InStageB1 X' i j ∧ I.val₀ (X'.bundle 0) = I.val₀ (X.bundle 0) := by
  obtain ⟨hX, hpos, h01, h0_0, h0_1, i, j, hi, hj, hij, hi_2, hj_3⟩ := hB
  obtain ⟨u, hu0, hui, huj, hall⟩ := exists_other_agent hi hj hij
  -- If either 0 or 1 is EFXFeas for u, then X is already EFX (hence PartEF2X)!
  by_cases hu_01 : EFXFeas (I.val u) X 0 ∨ EFXFeas (I.val u) X 1
  · left
    rcases hu_01 with hu0_f | hu1_f
    · exact I.partEF2X_of_four hX hi hj hij hu0 hui huj hall
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (h0_1.toEF2XFeas I.mono₀) (hi_2.toEF2XFeas (I.mono i hi))
        (hj_3.toEF2XFeas (I.mono j hj)) (hu0_f.toEF2XFeas (I.mono u hu0))
    · exact I.partEF2X_of_four hX hi hj hij hu0 hui huj hall
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (h0_0.toEF2XFeas I.mono₀) (hi_2.toEF2XFeas (I.mono i hi))
        (hj_3.toEF2XFeas (I.mono j hj)) (hu1_f.toEF2XFeas (I.mono u hu0))
  · push Not at hu_01
    obtain ⟨hnu0, hnu1⟩ := hu_01
    obtain ⟨b, hb⟩ := exists_EFXBest (I.val u) X
    fin_cases b
    · exact absurd (hb.toEFXFeas (I.mono u hu0)) hnu0
    · exact absurd (hb.toEFXFeas (I.mono u hu0)) hnu1
    · -- EFXBest for u is bundle 2! Swap slots 2 and 3, use (j, u)!
      right
      let σ : Equiv.Perm (Fin 4) := Equiv.swap 2 3
      refine ⟨X.permute σ, j, u, ?_, by simp only [bundle_permute_eq, σ, swap23_0]⟩
      have hlt0 : I.val u (X.bundle 0) < bestKVal (I.val u) 1 (X.bundle 2) :=
        lt_of_not_ge (fun hle => hnu0 (hb.efxFeas_iff.mpr hle))
      have hlt1 : I.val u (X.bundle 1) < bestKVal (I.val u) 1 (X.bundle 2) :=
        lt_of_not_ge (fun hle => hnu1 (hb.efxFeas_iff.mpr hle))
      exact ⟨(PartialAlloc.isComplete_permute X σ).mpr hX, hj, hu0, Ne.symm huj,
        by simpa only [bundle_permute_eq, σ, swap23_0] using hpos,
        by simpa only [bundle_permute_eq, σ, swap23_0, swap23_1] using h01,
        (EFXFeas_permute σ).mpr (by simpa only [σ, swap23_0] using h0_0),
        (EFXFeas_permute σ).mpr (by simpa only [σ, swap23_1] using h0_1),
        (EFXFeas_permute σ).mpr (by simpa only [σ, swap23_2] using hj_3),
        (EFXBest_permute σ).mpr (by rw [show σ 3 = 2 from swap23_3]; exact hb),
        by simpa only [bundle_permute_eq, σ, swap23_0, swap23_3] using hlt0,
        by simpa only [bundle_permute_eq, σ, swap23_1, swap23_3] using hlt1⟩
    · -- EFXBest for u is bundle 3! Keep slots, use (i, u)!
      right
      have hlt0 : I.val u (X.bundle 0) < bestKVal (I.val u) 1 (X.bundle 3) :=
        lt_of_not_ge (fun hle => hnu0 (hb.efxFeas_iff.mpr hle))
      have hlt1 : I.val u (X.bundle 1) < bestKVal (I.val u) 1 (X.bundle 3) :=
        lt_of_not_ge (fun hle => hnu1 (hb.efxFeas_iff.mpr hle))
      exact ⟨X, i, u, ⟨hX, hi, hu0, Ne.symm hui, hpos, h01, h0_0, h0_1, hi_2, hb, hlt0, hlt1⟩, rfl⟩

/-- **Lemma `AgentAEnvies0` (arXiv:2412.00254)** (using strict `val j (X 0) < bestKVal j 1 (X 3)`
which holds at all call sites and ensures `2 ≤ (X 3).card`). -/
lemma lem_agentAEnvies0 [Fintype γ] {X : PartialAlloc (Fin 4) γ} (hX : X.IsComplete)
    {j : Fin 4} (hj : j ≠ 0)
    (hpos : I.val₀ ∅ < I.val₀ (X.bundle 0))
    (h0_lt_1 : I.val₀ (X.bundle 0) < I.val₀ (X.bundle 1))
    (hj_2 : bestKVal (I.val j) 2 (X.bundle 2) ≤ I.val j (X.bundle 3))
    (hj_1 : bestKVal (I.val j) 1 (X.bundle 1) ≤ I.val j (X.bundle 3))
    (hj_0 : I.val j (X.bundle 0) < bestKVal (I.val j) 1 (X.bundle 3))
    (h0_env2 : I.val₀ (X.bundle 0) < bestKVal I.val₀ 1 (X.bundle 2)) :
    I.DoneOrBetter (I.val₀ (X.bundle 0)) := by
  have h0_lt_2 : I.val₀ (X.bundle 0) < I.val₀ (X.bundle 2) :=
    lt_of_lt_of_le h0_env2 (bestKVal_le_val I.mono₀ 1 (X.bundle 2))
  obtain ⟨B1, hB1_sub, hB1_gt, hB1_efx⟩ := I.exists_minimal_gt₀ h0_lt_1
  obtain ⟨B2, hB2_sub, hB2_gt, hB2_efx⟩ := I.exists_minimal_gt₀ h0_lt_2
  let S := (X.bundle 1 \ B1) ∪ (X.bundle 2 \ B2)
  have hSne : S.Nonempty := by
    have h2ne : (X.bundle 2 \ B2).Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hemp
      have hEq : B2 = X.bundle 2 := Finset.Subset.antisymm hB2_sub hemp
      rw [hEq] at hB2_efx
      exact not_lt_of_ge hB2_efx h0_env2
    exact h2ne.mono Finset.subset_union_right
  have hS_disj0 : Disjoint (X.bundle 0) S :=
    Finset.disjoint_union_right.mpr
      ⟨(X.pairwise_disjoint (by decide : (0 : Fin 4) ≠ 1)).mono_right Finset.sdiff_subset,
       (X.pairwise_disjoint (by decide : (0 : Fin 4) ≠ 2)).mono_right Finset.sdiff_subset⟩
  have hS_disjB1 : Disjoint B1 S :=
    Finset.disjoint_union_right.mpr
      ⟨Finset.disjoint_sdiff,
       ((X.pairwise_disjoint (by decide : (1 : Fin 4) ≠ 2)).mono_left hB1_sub).mono_right Finset.sdiff_subset⟩
  have hS_disjB2 : Disjoint B2 S :=
    Finset.disjoint_union_right.mpr
      ⟨((X.pairwise_disjoint (by decide : (2 : Fin 4) ≠ 1)).mono_left hB2_sub).mono_right Finset.sdiff_subset,
       Finset.disjoint_sdiff⟩
  let B3 := X.bundle 3 ∪ S
  let X' := mkAlloc4 (X.bundle 0) B1 B2 B3
    ((X.pairwise_disjoint (by decide : (0 : Fin 4) ≠ 1)).mono_right hB1_sub)
    ((X.pairwise_disjoint (by decide : (0 : Fin 4) ≠ 2)).mono_right hB2_sub)
    (Finset.disjoint_union_right.mpr ⟨X.pairwise_disjoint (by decide : (0 : Fin 4) ≠ 3), hS_disj0⟩)
    (((X.pairwise_disjoint (by decide : (1 : Fin 4) ≠ 2)).mono_left hB1_sub).mono_right hB2_sub)
    (Finset.disjoint_union_right.mpr
      ⟨(X.pairwise_disjoint (by decide : (1 : Fin 4) ≠ 3)).mono_left hB1_sub, hS_disjB1⟩)
    (Finset.disjoint_union_right.mpr
      ⟨(X.pairwise_disjoint (by decide : (2 : Fin 4) ≠ 3)).mono_left hB2_sub, hS_disjB2⟩)
  have hX' : X'.IsComplete := mkAlloc4_isComplete (fun g => by
    obtain ⟨r, hr⟩ := (X.isComplete_iff).mp hX g
    fin_cases r
    · exact Or.inl hr
    · by_cases hm : g ∈ B1
      · exact Or.inr (Or.inl hm)
      · exact Or.inr (Or.inr (Or.inr (Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hr, hm⟩)))))
    · by_cases hm : g ∈ B2
      · exact Or.inr (Or.inr (Or.inl hm))
      · exact Or.inr (Or.inr (Or.inr (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hr, hm⟩)))))
    · exact Or.inr (Or.inr (Or.inr (Finset.mem_union_left _ hr))))
  by_cases h0_ok : EFXFeas I.val₀ X' 0
  · -- X' is in Stage Ai with potential val₀ (X 0), so apply thm_stageA_proceed!
    -- Show B3 is EFXBest for j in X'!
    obtain ⟨s₀, hs₀⟩ := hSne
    have hs₀_not3 : s₀ ∉ X.bundle 3 := by
      rcases Finset.mem_union.mp hs₀ with h1 | h2
      · exact Finset.disjoint_left.mp (X.pairwise_disjoint (by decide : (1 : Fin 4) ≠ 3))
          (Finset.mem_sdiff.mp h1).1
      · exact Finset.disjoint_left.mp (X.pairwise_disjoint (by decide : (2 : Fin 4) ≠ 3))
          (Finset.mem_sdiff.mp h2).1
    have hX3_le_w1 : I.val j (X.bundle 3) ≤ bestKVal (I.val j) 1 B3 := by
      have hsub : X.bundle 3 ⊆ B3 \ {s₀} := by
        intro x hx
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_union_left S hx, fun h => hs₀_not3 (Finset.mem_singleton.mp h ▸ hx)⟩
      exact le_trans (I.mono j hj hsub) (le_bestKVal_one (I.val j) (Finset.mem_union_right _ hs₀))
    have hB3_bst : EFXBest (I.val j) X' 3 := by
      intro r; fin_cases r
      · exact le_trans (bestKVal_le_val (I.mono j hj) 1 _)
          (le_trans (le_of_lt hj_0) (le_trans (bestKVal_le_val (I.mono j hj) 1 _) hX3_le_w1))
      · exact le_trans (bestKVal_mono_set (I.mono j hj) 1 hB1_sub) (le_trans hj_1 hX3_le_w1)
      · have h2ne : (X.bundle 2 \ B2).Nonempty := by
          by_contra hemp
          rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hemp
          have hEq : B2 = X.bundle 2 := Finset.Subset.antisymm hB2_sub hemp
          rw [hEq] at hB2_efx
          exact not_lt_of_ge hB2_efx h0_env2
        have hB2_eq : B2 = X.bundle 2 \ (X.bundle 2 \ B2) := (Finset.sdiff_sdiff_eq_self hB2_sub).symm
        change bestKVal (I.val j) 1 B2 ≤ bestKVal (I.val j) 1 B3
        rw [hB2_eq]
        exact le_trans (bestKVal_one_sdiff_le_two (I.mono j hj) Finset.sdiff_subset h2ne)
          (le_trans hj_2 hX3_le_w1)
      · exact le_rfl
    -- Show 2 ≤ B3.card (in fact 3 ≤ B3.card since 2 ≤ (X 3).card and s₀ ∉ X 3)!
    have hX3_card : 2 ≤ (X.bundle 3).card := by
      by_contra hlt2
      have hle1 : (X.bundle 3).card ≤ 1 := by omega
      rw [bestKVal_eq_empty_of_card_le (I.mono j hj) hle1] at hj_0
      exact not_le_of_gt hj_0 (I.mono j hj (Finset.empty_subset _))
    have hB3_card : 2 ≤ B3.card :=
      le_trans hX3_card (Finset.card_le_card Finset.subset_union_left)
    obtain ⟨h₁, hh₁, h₂, hh₂, hmin₁, hmin₂, hw1_eq, hw2_eq⟩ := I.exists_least2 hj hB3_card
    have hX3_ne : (X.bundle 3).Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨g₃, hg₃, hg₃_min⟩ := I.exists_least1 hj hX3_ne
    have hX3_w1 : bestKVal (I.val j) 1 (X.bundle 3) = I.val j (X.bundle 3 \ {g₃}) :=
      bestKVal_one_eq_of_min (I.cancel j hj) hg₃ hg₃_min
    -- Remove {s₀, g₃} from B3 gives a superset of X 3 \ {g₃}, so bestKVal 2 B3 ≥ val j (X 0)!
    have hg₃_ne_s₀ : g₃ ≠ s₀ := fun h => hs₀_not3 (h ▸ hg₃)
    have hsub_2 : X.bundle 3 \ {g₃} ⊆ B3 \ {g₃, s₀} := by
      intro x hx
      obtain ⟨hx3, hxg⟩ := Finset.mem_sdiff.mp hx
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_union_left S hx3, ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rintro (rfl | rfl)
      · exact hxg (Finset.mem_singleton_self _)
      · exact hs₀_not3 hx3
    have hw2_ge_X0 : I.val j (X.bundle 0) ≤ I.val j (B3 \ {h₁, h₂}) := by
      rw [← hw2_eq]
      exact le_trans (le_of_lt hj_0) (le_trans (le_of_eq hX3_w1)
        (le_trans (I.mono j hj hsub_2)
          (le_bestKVal_two (I.val j) (Finset.mem_union_left S hg₃) (Finset.mem_union_right _ hs₀) hg₃_ne_s₀)))
    -- Add h₁ to X 0 and h₂ to B3 \ {h₁, h₂}, using h₁ ≤_j h₂!
    have hh₁_not0 : h₁ ∉ X.bundle 0 := Finset.disjoint_right.mp (X'.pairwise_disjoint (by decide : (0 : Fin 4) ≠ 3)) hh₁
    have hh₂_in : h₂ ∈ B3 := (Finset.mem_sdiff.mp hh₂).1
    have hh₁₂ : h₁ ≠ h₂ := fun h => (Finset.mem_sdiff.mp hh₂).2 (by simp [h])
    have hh₁_le_h₂ : I.val j {h₁} ≤ I.val j {h₂} := hmin₁ h₂ hh₂_in
    have hle_ins : I.val j (insert h₁ (X.bundle 0)) ≤ I.val j (B3 \ {h₁}) := by
      have h1 : insert h₁ (X.bundle 0) = X.bundle 0 ∪ {h₁} := by ext x; simp
      have h2 : B3 \ {h₁} = (B3 \ {h₁, h₂}) ∪ {h₂} := by
        ext x
        simp only [Finset.mem_sdiff, Finset.mem_singleton, Finset.mem_union, Finset.mem_insert]
        constructor
        · rintro ⟨hxB, hx1⟩
          by_cases hx2 : x = h₂
          · exact Or.inr hx2
          · exact Or.inl ⟨hxB, fun h => by rcases h with h' | h'; exact hx1 h'; exact hx2 h'⟩
        · rintro (⟨hxB, hx12⟩ | rfl)
          · exact ⟨hxB, fun h => hx12 (Or.inl h)⟩
          · exact ⟨hh₂_in, Ne.symm hh₁₂⟩
      rw [h1, h2]
      exact (I.cancel j hj).union_le_union
        (Finset.disjoint_singleton_right.mpr hh₁_not0)
        (Finset.disjoint_singleton_right.mpr (by simp))
        (Finset.disjoint_singleton_right.mpr (by simp))
        hw2_ge_X0 hh₁_le_h₂
    have hA' : I.InStageA X' :=
      ⟨hX', hpos, le_of_lt hB1_gt, le_of_lt hB2_gt, h0_ok,
        fun s => le_trans (h0_ok s) (le_of_lt hB1_gt),
        fun s => le_trans (h0_ok s) (le_of_lt hB2_gt),
        Or.inl ⟨j, hj, hB3_bst, h₁, hh₁, hmin₁, hle_ins⟩⟩
    exact I.thm_stageA_proceed (X := X') hA'
  · -- Agent 0 EFX-envies X'3 with X'0, so min4 X' = val₀ (X 0), and ToGoodPart2 strictly improves!
    have h0_lt_3 : I.val₀ (X'.bundle 0) < I.val₀ (X'.bundle 3) := by
      unfold EFXFeas at h0_ok
      push Not at h0_ok
      obtain ⟨s, hs⟩ := h0_ok
      fin_cases s
      · exact absurd (bestKVal_le_val I.mono₀ 1 (X'.bundle 0)) (not_le_of_gt hs)
      · exact absurd hB1_efx (not_le_of_gt hs)
      · exact absurd hB2_efx (not_le_of_gt hs)
      · exact lt_of_lt_of_le hs (bestKVal_le_val I.mono₀ 1 (X'.bundle 3))
    have hmin4_X' : I.min4 X' = I.val₀ (X.bundle 0) := by
      apply le_antisymm (I.min4_le X' 0)
      rw [I.le_min4_iff]
      intro r; fin_cases r
      · exact le_rfl
      · exact le_of_lt hB1_gt
      · exact le_of_lt hB2_gt
      · exact le_of_lt h0_lt_3
    have hres := (I.lem_toGoodPart2 hX' (by rwa [hmin4_X'])).2 ⟨0, h0_ok⟩
    rwa [hmin4_X'] at hres

/-- **Theorem `ToNormal` (arXiv:2412.00254)**:
From any `Stage B1` partition `X`, we either reach `DoneOrBetter (val₀ (X 0))` or reach a
`Stage B2` partition with potential `≥ val₀ (X 0)`. -/
theorem thm_stageB1_to_B2 [Fintype γ] {X₀ : PartialAlloc (Fin 4) γ} {i₀ j₀ : Fin 4}
    (hB1₀ : I.InStageB1 X₀ i₀ j₀) :
    I.DoneOrBetter (I.val₀ (X₀.bundle 0)) ∨
    ∃ (X : PartialAlloc (Fin 4) γ) (i j : Fin 4),
      I.InStageB2 X i j ∧ I.val₀ (X₀.bundle 0) ≤ I.val₀ (X.bundle 0) := by
  classical
  let t := I.val₀ (X₀.bundle 0)
  -- Take a Stage B1 partition with potential ≥ t maximizing `(X.bundle 2).card`!
  let cands : Finset (PartialAlloc (Fin 4) γ) :=
    Finset.univ.filter (fun X => (∃ i j, I.InStageB1 X i j) ∧ t ≤ I.val₀ (X.bundle 0))
  have hX0_mem : X₀ ∈ cands := Finset.mem_filter.mpr ⟨Finset.mem_univ X₀, ⟨i₀, j₀, hB1₀⟩, le_rfl⟩
  obtain ⟨X, hX_mem, hX_max⟩ := cands.exists_max_image (fun P => (P.bundle 2).card) ⟨X₀, hX0_mem⟩
  obtain ⟨⟨i, j, hB1⟩, ht_le⟩ := (Finset.mem_filter.mp hX_mem).2
  obtain ⟨hX, hi, hj, hij, hpos, h01, h0_0, h0_1, hi_2, hj_bst3, hj_lt0, hj_lt1⟩ := hB1
  have h0_lt_1 : I.val₀ (X.bundle 0) < I.val₀ (X.bundle 1) := by
    refine lt_of_le_of_ne h01 (I.ne_of_val₀_ne fun hEq => ?_)
    obtain ⟨x, hx⟩ := I.nonempty_of_empty_lt₀ hpos
    exact Finset.disjoint_left.mp (X.pairwise_disjoint (by decide : (0 : Fin 4) ≠ 1)) hx (hEq ▸ hx)
  -- Swap-optimize (X 2, X 3) w.r.t. (i, j)!
  obtain ⟨C2, C3, hCdisj, hCU, hC2c, _, hopt, hbi1, hbi2, hbj1, hbj2⟩ :=
    exists_swapOptimal (I.mono i hi) (I.mono j hj) (I.cancel i hi) (I.cancel j hj)
      (X.pairwise_disjoint (by decide : (2 : Fin 4) ≠ 3))
  have hdisj_sub : ∀ S, Disjoint S (X.bundle 2) → Disjoint S (X.bundle 3) →
      Disjoint S C2 ∧ Disjoint S C3 := fun S h2 h3 =>
    Finset.disjoint_union_right.mp (hCU.symm ▸ Finset.disjoint_union_right.mpr ⟨h2, h3⟩)
  obtain ⟨h0C2, h0C3⟩ := hdisj_sub (X.bundle 0)
    (X.pairwise_disjoint (by decide : (0 : Fin 4) ≠ 2))
    (X.pairwise_disjoint (by decide : (0 : Fin 4) ≠ 3))
  obtain ⟨h1C2, h1C3⟩ := hdisj_sub (X.bundle 1)
    (X.pairwise_disjoint (by decide : (1 : Fin 4) ≠ 2))
    (X.pairwise_disjoint (by decide : (1 : Fin 4) ≠ 3))
  let X' := mkAlloc4 (X.bundle 0) (X.bundle 1) C2 C3
    (X.pairwise_disjoint (by decide : (0 : Fin 4) ≠ 1)) h0C2 h0C3 h1C2 h1C3 hCdisj
  have hX' : X'.IsComplete := mkAlloc4_isComplete (fun g => by
    obtain ⟨r, hr⟩ := (X.isComplete_iff).mp hX g
    fin_cases r
    · exact Or.inl hr
    · exact Or.inr (Or.inl hr)
    · have : g ∈ C2 ∪ C3 := hCU.symm ▸ Finset.mem_union_left _ hr
      rcases Finset.mem_union.mp this with h2 | h3
      · exact Or.inr (Or.inr (Or.inl h2))
      · exact Or.inr (Or.inr (Or.inr h3))
    · have : g ∈ C2 ∪ C3 := hCU.symm ▸ Finset.mem_union_right _ hr
      rcases Finset.mem_union.mp this with h2 | h3
      · exact Or.inr (Or.inr (Or.inl h2))
      · exact Or.inr (Or.inr (Or.inr h3)))
  have hi_C2_ge : I.val i (X.bundle 2) ≤ I.val i C2 := by
    simpa [bestKVal_zero] using hbi1 0
  have hi_X'2 : EFXFeas (I.val i) X' 2 := by
    intro s; fin_cases s
    · exact le_trans (hi_2 0) hi_C2_ge
    · exact le_trans (hi_2 1) hi_C2_ge
    · exact bestKVal_le_val (I.mono i hi) 1 C2
    · exact le_trans (hbi2 1) (le_trans (hi_2 3) hi_C2_ge)
  have hj_X'3_bst : EFXBest (I.val j) X' 3 := by
    intro s; fin_cases s
    · exact le_trans (hj_bst3 0) (hbj2 1)
    · exact le_trans (hj_bst3 1) (hbj2 1)
    · exact le_trans (hbj1 1) (le_trans (hj_bst3 2) (hbj2 1))
    · exact le_rfl
  have hj_lt0' : I.val j (X'.bundle 0) < bestKVal (I.val j) 1 (X'.bundle 3) :=
    lt_of_lt_of_le hj_lt0 (hbj2 1)
  have hj_lt1' : I.val j (X'.bundle 1) < bestKVal (I.val j) 1 (X'.bundle 3) :=
    lt_of_lt_of_le hj_lt1 (hbj2 1)
  by_cases h0_ok : EFXFeas I.val₀ X' 0
  · -- X' is in Stage B2!
    right
    exact ⟨X', i, j, ⟨⟨hX', hi, hj, hij, hpos, h01, h0_ok,
      fun s => le_trans (h0_ok s) h01, hi_X'2, hj_X'3_bst, hj_lt0', hj_lt1'⟩, hopt⟩, ht_le⟩
  · -- Agent 0 EFX-envies C2 or C3 with X 0!
    have hj_X'3 : EFXFeas (I.val j) X' 3 := hj_X'3_bst.toEFXFeas (I.mono j hj)
    by_cases h0_env2 : I.val₀ (X'.bundle 0) < bestKVal I.val₀ 1 (X'.bundle 2)
    · left
      have hres := I.lem_agentAEnvies0 hX' hj hpos h0_lt_1
        (hj_X'3.toEF2XFeas (I.mono j hj) 2) (hj_X'3 1) hj_lt0' h0_env2
      rcases hres with h1 | ⟨Y, hY, hlt⟩
      · exact Or.inl h1
      · exact Or.inr ⟨Y, hY, lt_of_le_of_lt ht_le hlt⟩
    · -- Must have val₀ (X 0) < bestKVal 1 C3!
      have h0_env3 : I.val₀ (X'.bundle 0) < bestKVal I.val₀ 1 (X'.bundle 3) := by
        unfold EFXFeas at h0_ok; push Not at h0_ok
        obtain ⟨s, hs⟩ := h0_ok
        fin_cases s
        · exact absurd (bestKVal_le_val I.mono₀ 1 (X'.bundle 0)) (not_le_of_gt hs)
        · exact absurd (h0_0 1) (not_le_of_gt hs)
        · exact absurd (le_of_not_gt h0_env2) (not_le_of_gt hs)
        · exact hs
      have h0_lt_3 : I.val₀ (X'.bundle 0) < I.val₀ C3 :=
        lt_of_lt_of_le h0_env3 (bestKVal_le_val I.mono₀ 1 C3)
      obtain ⟨D3, hD3_sub, hD3_gt, hD3_efx⟩ := I.exists_minimal_gt₀ h0_lt_3
      let S := C3 \ D3
      have hSne : S.Nonempty := by
        by_contra hemp
        rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hemp
        have hEq : D3 = C3 := Finset.Subset.antisymm hD3_sub hemp
        rw [hEq] at hD3_efx
        exact not_lt_of_ge hD3_efx h0_env3
      let D2 := C2 ∪ S
      have hD2_card_gt : (X.bundle 2).card < D2.card := by
        have hdisj : Disjoint C2 S := hCdisj.mono_right Finset.sdiff_subset
        have hcard : D2.card = C2.card + S.card := Finset.card_union_of_disjoint hdisj
        have hSpos : 0 < S.card := Finset.card_pos.mpr hSne
        omega
      let X2 := mkAlloc4 (X.bundle 0) (X.bundle 1) D2 D3
        (X.pairwise_disjoint (by decide : (0 : Fin 4) ≠ 1))
        (Finset.disjoint_union_right.mpr ⟨h0C2, h0C3.mono_right Finset.sdiff_subset⟩)
        (h0C3.mono_right hD3_sub)
        (Finset.disjoint_union_right.mpr ⟨h1C2, h1C3.mono_right Finset.sdiff_subset⟩)
        (h1C3.mono_right hD3_sub)
        (Finset.disjoint_union_left.mpr ⟨hCdisj.mono_right hD3_sub, Finset.disjoint_sdiff.symm⟩)
      have hX2 : X2.IsComplete := mkAlloc4_isComplete (fun g => by
        obtain ⟨r, hr⟩ := (X'.isComplete_iff).mp hX' g
        fin_cases r
        · exact Or.inl hr
        · exact Or.inr (Or.inl hr)
        · exact Or.inr (Or.inr (Or.inl (Finset.mem_union_left S hr)))
        · by_cases hm : g ∈ D3
          · exact Or.inr (Or.inr (Or.inr hm))
          · exact Or.inr (Or.inr (Or.inl (Finset.mem_union_right C2 (Finset.mem_sdiff.mpr ⟨hr, hm⟩)))))
      have hi_X2_bst : EFXBest (I.val i) X2 2 :=
        I.get_item_to_EFXBest hi (X := X') (X' := X2) (a := 2) (b := 3) (by decide)
          Finset.sdiff_subset hSne rfl (Finset.sdiff_sdiff_eq_self hD3_sub).symm
          (fun r h2 h3 => by fin_cases r <;> first | rfl | exact absurd rfl h2 | exact absurd rfl h3)
          (hi_X'2.toEF2XFeas (I.mono i hi) 3)
          (fun r h2 h3 => by fin_cases r <;> first | exact hi_X'2 0 | exact hi_X'2 1 | exact absurd rfl h2 | exact absurd rfl h3)
      by_cases h0_env_D2 : I.val₀ (X2.bundle 0) < bestKVal I.val₀ 1 (X2.bundle 2)
      · left
        have hmin4_X2 : I.min4 X2 = I.val₀ (X.bundle 0) := by
          apply le_antisymm (I.min4_le X2 0)
          rw [I.le_min4_iff]
          intro r; fin_cases r
          · exact le_rfl
          · exact le_of_lt h0_lt_1
          · exact le_of_lt (lt_of_lt_of_le h0_env_D2 (bestKVal_le_val I.mono₀ 1 _))
          · exact le_of_lt hD3_gt
        have hnot0 : ¬ EFXFeas I.val₀ X2 0 := fun h => not_lt_of_ge (h 2) h0_env_D2
        have hres := (I.lem_toGoodPart2 hX2 (by rwa [hmin4_X2])).2 ⟨0, hnot0⟩
        rw [hmin4_X2] at hres
        rcases hres with h1 | ⟨Y, hY, hlt⟩
        · exact Or.inl h1
        · exact Or.inr ⟨Y, hY, lt_of_le_of_lt ht_le hlt⟩
      · -- All of X2 0, X2 1, X2 3 are EFXFeas for agent 0!
        have h0_X2_0 : EFXFeas I.val₀ X2 0 := by
          intro s; fin_cases s
          · exact bestKVal_le_val I.mono₀ 1 _
          · exact h0_0 1
          · exact le_of_not_gt h0_env_D2
          · exact hD3_efx
        have h0_X2_1 : EFXFeas I.val₀ X2 1 := fun s => le_trans (h0_X2_0 s) (le_of_lt h0_lt_1)
        have h0_X2_3 : EFXFeas I.val₀ X2 3 := fun s => le_trans (h0_X2_0 s) (le_of_lt hD3_gt)
        -- Check EFXBest bundles of the two agents u₁, u₂ ∉ {0, i}!
        obtain ⟨u, hu0, hui, huj, hall⟩ := exists_other_agent hi hj hij
        obtain ⟨bj, hbj⟩ := exists_EFXBest (I.val j) X2
        obtain ⟨bu, hbu⟩ := exists_EFXBest (I.val u) X2
        by_cases hshared2 : bj = 2 ∨ bu = 2
        · -- Stage Aii with bundle 2 as the shared EFXBest bundle (swap slots 2 and 3)!
          left
          let σ : Equiv.Perm (Fin 4) := Equiv.swap 2 3
          have hA_Z : I.InStageA (X2.permute σ) := by
            refine ⟨(PartialAlloc.isComplete_permute X2 σ).mpr hX2,
              by simpa only [bundle_permute_eq, σ, swap23_0, X2, mkAlloc4_0] using hpos,
              by simpa only [bundle_permute_eq, σ, swap23_0, swap23_1, X2, mkAlloc4_0, mkAlloc4_1] using h01,
              by simpa only [bundle_permute_eq, σ, swap23_0, swap23_2, X2, X', mkAlloc4_0, mkAlloc4_3] using le_of_lt hD3_gt,
              (EFXFeas_permute σ).mpr (by simpa only [σ, swap23_0] using h0_X2_0),
              (EFXFeas_permute σ).mpr (by simpa only [σ, swap23_1] using h0_X2_1),
              (EFXFeas_permute σ).mpr (by simpa only [σ, swap23_2] using h0_X2_3), ?_⟩
            rcases hshared2 with rfl | rfl
            · exact Or.inr ⟨i, j, hi, hj, hij,
                (EFXBest_permute σ).mpr (by simpa only [σ, swap23_3] using hi_X2_bst),
                (EFXBest_permute σ).mpr (by simpa only [σ, swap23_3] using hbj)⟩
            · exact Or.inr ⟨i, u, hi, hu0, Ne.symm hui,
                (EFXBest_permute σ).mpr (by simpa only [σ, swap23_3] using hi_X2_bst),
                (EFXBest_permute σ).mpr (by simpa only [σ, swap23_3] using hbu)⟩
          have hres := I.thm_stageA_proceed hA_Z
          rcases hres with h1 | ⟨Y, hY, hlt⟩
          · exact Or.inl h1
          · exact Or.inr ⟨Y, hY, lt_of_le_of_lt ht_le (by simpa only [bundle_permute_eq, σ, swap23_0, X2, mkAlloc4_0] using hlt)⟩
        · push Not at hshared2
          obtain ⟨hbj2, hbu2⟩ := hshared2
          by_cases hdiff : bj ≠ bu
          · -- Distinct EFXBest bundles for j, u, both ≠ 2! Gives PartEF2X immediately!
            left
            have hex0 : ∃ b₀ : Fin 4, b₀ ≠ 2 ∧ b₀ ≠ bj ∧ b₀ ≠ bu := by
              fin_cases bj <;> fin_cases bu <;> simp_all <;> decide
            obtain ⟨b₀, hb02, hb0j, hb0u⟩ := hex0
            have h0_b0 : EFXFeas I.val₀ X2 b₀ := by
              fin_cases b₀
              · exact h0_X2_0
              · exact h0_X2_1
              · exact absurd rfl hb02
              · exact h0_X2_3
            exact Or.inl ⟨X2, I.partEF2X_of_four hX2 hi hj hij hu0 hui huj hall
              hb02 hb0j hb0u (Ne.symm hbj2) (Ne.symm hbu2) hdiff
              (h0_b0.toEF2XFeas I.mono₀)
              ((hi_X2_bst.toEFXFeas (I.mono i hi)).toEF2XFeas (I.mono i hi))
              ((hbj.toEFXFeas (I.mono j hj)).toEF2XFeas (I.mono j hj))
              ((hbu.toEFXFeas (I.mono u hu0)).toEF2XFeas (I.mono u hu0))⟩
          · -- bj = bu ≠ 2! Put bj in slot 3, keep D2 in slot 2, order remaining two in slots 0, 1!
            -- Wait: if either of the remaining two is EFXFeas for j or u, we get PartEF2X;
            -- otherwise Z is in Stage B1 with |Z 2| = |D2| > |X 2|, contradicting maximality of X!
            push Not at hdiff
            subst hdiff
            obtain ⟨σ, hσ2, hσ3, hZ01⟩ := I.exists_perm_slots23_min0 X2 (Ne.symm hbj2)
            let Z := X2.permute σ
            have hZ : Z.IsComplete := (PartialAlloc.isComplete_permute X2 σ).mpr hX2
            have hσ0_ne2 : σ 0 ≠ 2 := fun hEq => absurd (σ.injective (hEq.trans hσ2.symm)) (by decide)
            have hσ1_ne2 : σ 1 ≠ 2 := fun hEq => absurd (σ.injective (hEq.trans hσ2.symm)) (by decide)
            have h0_Z0 : EFXFeas I.val₀ Z 0 := (EFXFeas_permute σ).mpr (by
              generalize hq : σ 0 = q
              rw [hq] at hσ0_ne2
              fin_cases q
              · exact h0_X2_0
              · exact h0_X2_1
              · exact absurd rfl hσ0_ne2
              · exact h0_X2_3)
            have h0_Z1 : EFXFeas I.val₀ Z 1 := (EFXFeas_permute σ).mpr (by
              generalize hq : σ 1 = q
              rw [hq] at hσ1_ne2
              fin_cases q
              · exact h0_X2_0
              · exact h0_X2_1
              · exact absurd rfl hσ1_ne2
              · exact h0_X2_3)
            have hZ0_ge : I.val₀ (X.bundle 0) ≤ I.val₀ (Z.bundle 0) := by
              change I.val₀ (X.bundle 0) ≤ I.val₀ (X2.bundle (σ 0))
              generalize hq : σ 0 = q
              rw [hq] at hσ0_ne2
              fin_cases q
              · exact le_rfl
              · exact le_of_lt h0_lt_1
              · exact absurd rfl hσ0_ne2
              · exact le_of_lt hD3_gt
            have hi_Z2 : EFXFeas (I.val i) Z 2 :=
              ((EFXBest_permute σ).mpr (hσ2.symm ▸ hi_X2_bst)).toEFXFeas (I.mono i hi)
            have hj_Z3 : EFXBest (I.val j) Z 3 := (EFXBest_permute σ).mpr (hσ3.symm ▸ hbj)
            have hu_Z3 : EFXBest (I.val u) Z 3 := (EFXBest_permute σ).mpr (hσ3.symm ▸ hbu)
            by_cases hj_01 : EFXFeas (I.val j) Z 0 ∨ EFXFeas (I.val j) Z 1
            · left
              rcases hj_01 with hj0 | hj1
              · exact Or.inl ⟨Z, I.partEF2X_of_four hZ hi hj hij hu0 hui huj hall
                  (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                  (h0_Z1.toEF2XFeas I.mono₀) (hi_Z2.toEF2XFeas (I.mono i hi))
                  (hj0.toEF2XFeas (I.mono j hj)) ((hu_Z3.toEFXFeas (I.mono u hu0)).toEF2XFeas (I.mono u hu0))⟩
              · exact Or.inl ⟨Z, I.partEF2X_of_four hZ hi hj hij hu0 hui huj hall
                  (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                  (h0_Z0.toEF2XFeas I.mono₀) (hi_Z2.toEF2XFeas (I.mono i hi))
                  (hj1.toEF2XFeas (I.mono j hj)) ((hu_Z3.toEFXFeas (I.mono u hu0)).toEF2XFeas (I.mono u hu0))⟩
            · push Not at hj_01
              have hZ_B1 : I.InStageB1 Z i j :=
                ⟨hZ, hi, hj, hij, lt_of_lt_of_le hpos hZ0_ge, hZ01, h0_Z0, h0_Z1, hi_Z2, hj_Z3,
                  lt_of_not_ge (fun hle => hj_01.1 (hj_Z3.efxFeas_iff.mpr hle)),
                  lt_of_not_ge (fun hle => hj_01.2 (hj_Z3.efxFeas_iff.mpr hle))⟩
              have hZ_mem : Z ∈ cands :=
                Finset.mem_filter.mpr ⟨Finset.mem_univ Z, ⟨i, j, hZ_B1⟩, le_trans ht_le hZ0_ge⟩
              have hZ2_eq : Z.bundle 2 = D2 := by
                change X2.bundle (σ 2) = D2
                rw [hσ2]; rfl
              exfalso
              exact not_lt_of_ge (hX_max Z hZ_mem) (hZ2_eq.symm ▸ hD2_card_gt)

/-! #### Section 4.4a: Stage B2 (`PerfectExists`) and Stage B2i (`Perfect`) -/

lemma EF2XFeas_permute {α : Type*} [LinearOrder α] {v : Finset γ → α} {X : PartialAlloc (Fin 4) γ}
    (σ : Equiv.Perm (Fin 4)) {r : Fin 4} :
    EF2XFeas v (X.permute σ) r ↔ EF2XFeas v X (σ r) := by
  constructor
  · intro h s; simpa using h (σ.symm s)
  · intro h s; exact h (σ s)

lemma EF2XBest_permute {α : Type*} [LinearOrder α] {v : Finset γ → α} {X : PartialAlloc (Fin 4) γ}
    (σ : Equiv.Perm (Fin 4)) {r : Fin 4} :
    EF2XBest v (X.permute σ) r ↔ EF2XBest v X (σ r) := by
  constructor
  · intro h s; simpa using h (σ.symm s)
  · intro h s; exact h (σ s)

omit [DecidableEq γ] in
lemma swapOptimal_symm {v1 v2 : Finset γ → R} {A B : Finset γ}
    (h : SwapOptimal v1 v2 A B) : SwapOptimal v2 v1 B A := by
  intro b hb a ha hbad
  exact h a ha b hb ⟨⟨hbad.1.2, hbad.1.1⟩, hbad.2.symm⟩

omit [DecidableEq γ] in
lemma swapOptimal_le_of_lt_left {v1 v2 : Finset γ → R} {A B : Finset γ}
    (h : SwapOptimal v1 v2 A B) {a b : γ} (ha : a ∈ A) (hb : b ∈ B)
    (hlt : v1 {a} < v1 {b}) : v2 {a} ≤ v2 {b} := by
  by_contra hnot
  exact h a ha b hb ⟨⟨le_of_lt hlt, le_of_lt (lt_of_not_ge hnot)⟩, Or.inl hlt⟩

omit [DecidableEq γ] in
lemma swapOptimal_le_of_lt_right {v1 v2 : Finset γ → R} {A B : Finset γ}
    (h : SwapOptimal v1 v2 A B) {a b : γ} (ha : a ∈ A) (hb : b ∈ B)
    (hlt : v2 {b} < v2 {a}) : v1 {b} ≤ v1 {a} := by
  by_contra hnot
  exact h a ha b hb ⟨⟨le_of_lt (lt_of_not_ge hnot), le_of_lt hlt⟩, Or.inr hlt⟩

lemma swapOptimal_move_prefix_j {v1 v2 : Finset γ → R} {A B S : Finset γ}
    (hopt : SwapOptimal v1 v2 A B)
    (hpre : ∀ x ∈ S, ∀ y ∈ B \ S,
      v2 {x} ≤ v2 {y} ∧ (v2 {x} = v2 {y} → v1 {y} ≤ v1 {x})) :
    SwapOptimal v1 v2 (A ∪ S) (B \ S) := by
  intro a ha b hb hbad
  have hbB : b ∈ B := (Finset.mem_sdiff.mp hb).1
  rcases Finset.mem_union.mp ha with haA | haS
  · exact hopt a haA b hbB hbad
  · obtain ⟨hle, htie⟩ := hpre a haS b hb
    rcases hbad with ⟨⟨_, hba⟩, h1 | h2⟩
    · exact not_lt_of_ge (htie (le_antisymm hle hba)) h1
    · exact not_lt_of_ge hle h2

omit [DecidableEq γ] in
lemma exists_monotone_finset_equiv {α : Type*} [LinearOrder α] (S : Finset γ) (f : γ → α) :
    ∃ e : Fin S.card ≃ S, ∀ a b : Fin S.card, a ≤ b → f (e a).val ≤ f (e b).val := by
  obtain ⟨e₀, he₀⟩ := exists_antitone_equiv (f := fun x : S => f x.val)
  let c : Fin S.card ≃ Fin (Fintype.card S) := finCongr (Fintype.card_coe S).symm
  let e : Fin S.card ≃ S := (c.trans (Fin.revPerm)).trans e₀
  refine ⟨e, fun a b hab => ?_⟩
  have hrev : (c b).rev ≤ (c a).rev := by
    rw [Fin.rev_le_rev]
    exact hab
  exact he₀ (c b).rev (c a).rev hrev

lemma singleCancelable_insert_sdiff_singleton_le {v : Finset γ → R}
    (hcanc : SingleCancelable v) {S : Finset γ} {a b : γ}
    (ha : a ∈ S) (hb : b ∉ S) (hle : v {a} ≤ v {b}) :
    v S ≤ v (insert b (S \ {a})) := by
  have hS : S = (S \ {a}) ∪ {a} := by
    ext z; simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_singleton]
    constructor
    · intro hz; by_cases hza : z = a; exact Or.inr hza; exact Or.inl ⟨hz, hza⟩
    · rintro (⟨hz, _⟩ | rfl); exact hz; exact ha
  have hT : insert b (S \ {a}) = (S \ {a}) ∪ {b} := by ext z; simp
  rw [hT]
  conv_lhs => rw [hS]
  exact hcanc.union_le_union
    (Finset.disjoint_singleton_right.mpr (by simp))
    (Finset.disjoint_singleton_right.mpr (by simp))
    (Finset.disjoint_singleton_right.mpr (fun hm => hb (Finset.mem_sdiff.mp hm).1))
    le_rfl hle

lemma card_ge_two_of_lt_bestKVal_one {v : Finset γ → R}
    (hmono : ∀ ⦃S T : Finset γ⦄, S ⊆ T → v S ≤ v T) {A S : Finset γ}
    (hlt : v A < bestKVal v 1 S) : 2 ≤ S.card := by
  by_contra h
  have hle : S.card ≤ 1 := by omega
  rw [bestKVal_eq_empty_of_card_le hmono hle] at hlt
  exact not_le_of_gt hlt (hmono (Finset.empty_subset A))

lemma card_ge_three_of_lt_bestKVal_two {v : Finset γ → R}
    (hmono : ∀ ⦃S T : Finset γ⦄, S ⊆ T → v S ≤ v T) {A S : Finset γ}
    (hlt : v A < bestKVal v 2 S) : 3 ≤ S.card := by
  by_contra h
  have hle : S.card ≤ 2 := by omega
  rw [bestKVal_eq_empty_of_card_le hmono hle] at hlt
  exact not_le_of_gt hlt (hmono (Finset.empty_subset A))

lemma bestKVal_one_sdiff_min {v : Finset γ → R}
    (hcanc : SingleCancelable v) {S : Finset γ} {h : γ}
    (hcard : 2 ≤ S.card) (hh : h ∈ S) (hmin : ∀ x ∈ S, v {h} ≤ v {x}) :
    bestKVal v 1 (S \ {h}) = bestKVal v 2 S := by
  have hne : (S \ {h}).Nonempty := by
    rw [← Finset.card_pos, Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr hh), Finset.card_singleton]
    omega
  obtain ⟨h₂, hh₂, hmin₂⟩ := (S \ {h}).exists_min_image (fun g => v {g}) hne
  have h1 : bestKVal v 1 (S \ {h}) = v ((S \ {h}) \ {h₂}) :=
    bestKVal_one_eq_of_min hcanc hh₂ hmin₂
  have h2 : bestKVal v 2 S = v (S \ {h, h₂}) :=
    bestKVal_two_eq_of_two_min hcanc hh hh₂ hmin hmin₂
  have hset : (S \ {h}) \ {h₂} = S \ {h, h₂} := by
    ext x; simp only [Finset.mem_sdiff, Finset.mem_singleton, Finset.mem_insert]; tauto
  rw [h1, h2, hset]

lemma bestKVal_two_insert_min {v : Finset γ → R}
    (hcanc : SingleCancelable v) {S : Finset γ} {h g : γ}
    (hh : h ∉ S) (hg : g ∈ S) (hmin_g : ∀ x ∈ S, v {g} ≤ v {x}) (hle : v {h} ≤ v {g}) :
    bestKVal v 2 (insert h S) = bestKVal v 1 S := by
  have hh_in : h ∈ insert h S := Finset.mem_insert_self h S
  have hmin_h : ∀ x ∈ insert h S, v {h} ≤ v {x} := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hxS
    · exact le_rfl
    · exact le_trans hle (hmin_g x hxS)
  have hsdiff : insert h S \ {h} = S := by
    ext x; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | hxS, hne⟩
      · exact absurd rfl hne
      · exact hxS
    · intro hxS
      exact ⟨Or.inr hxS, fun hEq => hh (hEq ▸ hxS)⟩
  have hg_in : g ∈ insert h S \ {h} := hsdiff.symm ▸ hg
  have hmin_g' : ∀ x ∈ insert h S \ {h}, v {g} ≤ v {x} := by
    rw [hsdiff]; exact hmin_g
  rw [bestKVal_two_eq_of_two_min hcanc hh_in hg_in hmin_h hmin_g',
      bestKVal_one_eq_of_min hcanc hg hmin_g]
  congr 1
  ext x
  simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨rfl | hxS, hnot⟩
    · exact absurd (Or.inl rfl) hnot
    · exact ⟨hxS, fun hEq => hnot (Or.inr hEq)⟩
  · rintro ⟨hxS, hxg⟩
    refine ⟨Or.inr hxS, ?_⟩
    rintro (rfl | rfl)
    · exact hh hxS
    · exact hxg rfl

lemma insert_le_sdiff_of_le_sdiff_pair {v : Finset γ → R}
    (hcanc : SingleCancelable v) {A S : Finset γ} {g₁ g₂ x : γ}
    (hg₂ : g₂ ∈ S \ {g₁}) (hxA : x ∉ A) (hg₂A : g₂ ∉ A)
    (hA : v A ≤ v (S \ {g₁, g₂})) (hx : v {x} ≤ v {g₂}) :
    v (insert x A) ≤ v (S \ {g₁}) := by
  have hg₂S : g₂ ∈ S := (Finset.mem_sdiff.mp hg₂).1
  have hg₁₂ : g₁ ≠ g₂ := fun hEq => (Finset.mem_sdiff.mp hg₂).2 (by simp [hEq])
  have h1 : insert x A = A ∪ {x} := by ext z; simp
  have h1' : insert g₂ A = A ∪ {g₂} := by ext z; simp
  have h2 : S \ {g₁} = (S \ {g₁, g₂}) ∪ {g₂} := by
    ext z; simp only [Finset.mem_sdiff, Finset.mem_singleton, Finset.mem_union, Finset.mem_insert]
    constructor
    · rintro ⟨hzS, hz1⟩
      by_cases hz2 : z = g₂
      · exact Or.inr hz2
      · exact Or.inl ⟨hzS, fun h => by rcases h with h' | h'; exact hz1 h'; exact hz2 h'⟩
    · rintro (⟨hzS, hz12⟩ | rfl)
      · exact ⟨hzS, fun h => hz12 (Or.inl h)⟩
      · exact ⟨hg₂S, Ne.symm hg₁₂⟩
  have hstep1 : v (A ∪ {x}) ≤ v (A ∪ {g₂}) :=
    hcanc.union_le_union
      (Finset.disjoint_singleton_right.mpr hxA)
      (Finset.disjoint_singleton_right.mpr hxA)
      (Finset.disjoint_singleton_right.mpr hg₂A)
      le_rfl hx
  have hstep2 : v (A ∪ {g₂}) ≤ v ((S \ {g₁, g₂}) ∪ {g₂}) :=
    hcanc.union_le_union
      (Finset.disjoint_singleton_right.mpr hg₂A)
      (Finset.disjoint_singleton_right.mpr (by simp))
      (Finset.disjoint_singleton_right.mpr (by simp))
      hA le_rfl
  rw [h1, h2]
  exact le_trans hstep1 hstep2

lemma lt_of_sdiff_lt_insert {v : Finset γ → R}
    (hcanc : SingleCancelable v) {B S : Finset γ} {g₁ g₂ : γ}
    (hg₂ : g₂ ∈ S \ {g₁}) (hg₁B : g₁ ∉ B)
    (hg12 : v {g₁} ≤ v {g₂})
    (hlt : v (S \ {g₁}) < v (insert g₁ B)) :
    v (S \ {g₁, g₂}) < v B := by
  have hg₂S : g₂ ∈ S := (Finset.mem_sdiff.mp hg₂).1
  have hg₁₂ : g₁ ≠ g₂ := fun hEq => (Finset.mem_sdiff.mp hg₂).2 (by simp [hEq])
  have h2 : S \ {g₁} = insert g₂ (S \ {g₁, g₂}) := by
    ext z; simp only [Finset.mem_sdiff, Finset.mem_singleton, Finset.mem_insert]
    constructor
    · rintro ⟨hzS, hz1⟩
      by_cases hz2 : z = g₂
      · exact Or.inl hz2
      · exact Or.inr ⟨hzS, fun h => by rcases h with h' | h'; exact hz1 h'; exact hz2 h'⟩
    · rintro (rfl | ⟨hzS, hz12⟩)
      · exact ⟨hg₂S, Ne.symm hg₁₂⟩
      · exact ⟨hzS, fun h => hz12 (Or.inl h)⟩
  have hle : v (insert g₁ (S \ {g₁, g₂})) ≤ v (insert g₂ (S \ {g₁, g₂})) := by
    have ha : insert g₁ (S \ {g₁, g₂}) = (S \ {g₁, g₂}) ∪ {g₁} := by ext z; simp
    have hb : insert g₂ (S \ {g₁, g₂}) = (S \ {g₁, g₂}) ∪ {g₂} := by ext z; simp
    rw [ha, hb]
    exact hcanc.union_le_union
      (Finset.disjoint_singleton_right.mpr (by simp))
      (Finset.disjoint_singleton_right.mpr (by simp))
      (Finset.disjoint_singleton_right.mpr (by simp))
      le_rfl hg12
  have hlt' : v (insert g₁ (S \ {g₁, g₂})) < v (insert g₁ B) :=
    lt_of_le_of_lt hle (h2 ▸ hlt)
  exact hcanc (S \ {g₁, g₂}) B g₁ (by simp) hg₁B hlt'

lemma insert_le_insert_of_singleton_le {v : Finset γ → R}
    (hcanc : SingleCancelable v) {A : Finset γ} {x y : γ}
    (hx : x ∉ A) (hy : y ∉ A) (hle : v {x} ≤ v {y}) :
    v (insert x A) ≤ v (insert y A) := by
  have h1 : insert x A = A ∪ {x} := by ext z; simp
  have h2 : insert y A = A ∪ {y} := by ext z; simp
  rw [h1, h2]
  exact hcanc.union_le_union
    (Finset.disjoint_singleton_right.mpr hx)
    (Finset.disjoint_singleton_right.mpr hx)
    (Finset.disjoint_singleton_right.mpr hy)
    le_rfl hle

/-- **Lemma `ToNormal0` (arXiv:2412.00254)**:
From a `Stage B1` partition where agent `i` strictly prefers `X 2 \ {g_i}` to both `X 0` and `X 1`,
swap-optimizing `(X 2, X 3)` either yields `DoneOrBetter (val₀ (X 0))` or a `Stage B2ii` partition
with the exact same potential `val₀ (X 0)`. -/
lemma lem_toNormal0 [Fintype γ] {X : PartialAlloc (Fin 4) γ} {i j : Fin 4}
    (hB1 : I.InStageB1 X i j)
    (hi_0 : I.val i (X.bundle 0) < bestKVal (I.val i) 1 (X.bundle 2))
    (hi_1 : I.val i (X.bundle 1) < bestKVal (I.val i) 1 (X.bundle 2)) :
    I.DoneOrBetter (I.val₀ (X.bundle 0)) ∨
    ∃ X' : PartialAlloc (Fin 4) γ, I.InStageB2ii X' i j ∧ I.val₀ (X'.bundle 0) = I.val₀ (X.bundle 0) := by
  obtain ⟨hX, hi, hj, hij, hpos, h01, h0_0, _, hi_2, hj_bst3, hj_lt0, hj_lt1⟩ := hB1
  have h0_lt_1 : I.val₀ (X.bundle 0) < I.val₀ (X.bundle 1) := by
    refine lt_of_le_of_ne h01 (I.ne_of_val₀_ne fun hEq => ?_)
    obtain ⟨x, hx⟩ := I.nonempty_of_empty_lt₀ hpos
    exact Finset.disjoint_left.mp (X.pairwise_disjoint (by decide : (0 : Fin 4) ≠ 1)) hx (hEq ▸ hx)
  obtain ⟨C2, C3, hCdisj, hCU, _, _, hopt, hbi1, hbi2, hbj1, hbj2⟩ :=
    exists_swapOptimal (I.mono i hi) (I.mono j hj) (I.cancel i hi) (I.cancel j hj)
      (X.pairwise_disjoint (by decide : (2 : Fin 4) ≠ 3))
  have hdisj_sub : ∀ S, Disjoint S (X.bundle 2) → Disjoint S (X.bundle 3) →
      Disjoint S C2 ∧ Disjoint S C3 := fun S h2 h3 =>
    Finset.disjoint_union_right.mp (hCU.symm ▸ Finset.disjoint_union_right.mpr ⟨h2, h3⟩)
  obtain ⟨h0C2, h0C3⟩ := hdisj_sub (X.bundle 0)
    (X.pairwise_disjoint (by decide : (0 : Fin 4) ≠ 2))
    (X.pairwise_disjoint (by decide : (0 : Fin 4) ≠ 3))
  obtain ⟨h1C2, h1C3⟩ := hdisj_sub (X.bundle 1)
    (X.pairwise_disjoint (by decide : (1 : Fin 4) ≠ 2))
    (X.pairwise_disjoint (by decide : (1 : Fin 4) ≠ 3))
  let X' := mkAlloc4 (X.bundle 0) (X.bundle 1) C2 C3
    (X.pairwise_disjoint (by decide : (0 : Fin 4) ≠ 1)) h0C2 h0C3 h1C2 h1C3 hCdisj
  have hX' : X'.IsComplete := mkAlloc4_isComplete (fun g => by
    obtain ⟨r, hr⟩ := (X.isComplete_iff).mp hX g
    fin_cases r
    · exact Or.inl hr
    · exact Or.inr (Or.inl hr)
    · have : g ∈ C2 ∪ C3 := hCU.symm ▸ Finset.mem_union_left _ hr
      rcases Finset.mem_union.mp this with h2 | h3
      · exact Or.inr (Or.inr (Or.inl h2))
      · exact Or.inr (Or.inr (Or.inr h3))
    · have : g ∈ C2 ∪ C3 := hCU.symm ▸ Finset.mem_union_right _ hr
      rcases Finset.mem_union.mp this with h2 | h3
      · exact Or.inr (Or.inr (Or.inl h2))
      · exact Or.inr (Or.inr (Or.inr h3)))
  have hi_C2_ge : I.val i (X.bundle 2) ≤ I.val i C2 := by
    simpa [bestKVal_zero] using hbi1 0
  have hi_X'2 : EFXFeas (I.val i) X' 2 := by
    intro s; fin_cases s
    · exact le_trans (hi_2 0) hi_C2_ge
    · exact le_trans (hi_2 1) hi_C2_ge
    · exact bestKVal_le_val (I.mono i hi) 1 C2
    · exact le_trans (hbi2 1) (le_trans (hi_2 3) hi_C2_ge)
  have hj_X'3_bst : EFXBest (I.val j) X' 3 := by
    intro s; fin_cases s
    · exact le_trans (hj_bst3 0) (hbj2 1)
    · exact le_trans (hj_bst3 1) (hbj2 1)
    · exact le_trans (hbj1 1) (le_trans (hj_bst3 2) (hbj2 1))
    · exact le_rfl
  have hi_lt0' : I.val i (X'.bundle 0) < bestKVal (I.val i) 1 (X'.bundle 2) :=
    lt_of_lt_of_le hi_0 (hbi1 1)
  have hi_lt1' : I.val i (X'.bundle 1) < bestKVal (I.val i) 1 (X'.bundle 2) :=
    lt_of_lt_of_le hi_1 (hbi1 1)
  have hj_lt0' : I.val j (X'.bundle 0) < bestKVal (I.val j) 1 (X'.bundle 3) :=
    lt_of_lt_of_le hj_lt0 (hbj2 1)
  have hj_lt1' : I.val j (X'.bundle 1) < bestKVal (I.val j) 1 (X'.bundle 3) :=
    lt_of_lt_of_le hj_lt1 (hbj2 1)
  by_cases h0_ok : EFXFeas I.val₀ X' 0
  · right
    exact ⟨X', ⟨⟨⟨hX', hi, hj, hij, hpos, h01, h0_ok, fun s => le_trans (h0_ok s) h01,
      hi_X'2, hj_X'3_bst, hj_lt0', hj_lt1'⟩, hopt⟩, hi_lt0', hi_lt1'⟩, rfl⟩
  · left
    by_cases h0_env2 : I.val₀ (X'.bundle 0) < bestKVal I.val₀ 1 (X'.bundle 2)
    · have hj_X'3 : EFXFeas (I.val j) X' 3 := hj_X'3_bst.toEFXFeas (I.mono j hj)
      exact I.lem_agentAEnvies0 (X := X') hX' hj hpos h0_lt_1
        (hj_X'3.toEF2XFeas (I.mono j hj) 2) (hj_X'3 1) hj_lt0' h0_env2
    · have h0_env3 : I.val₀ (X'.bundle 0) < bestKVal I.val₀ 1 (X'.bundle 3) := by
        unfold EFXFeas at h0_ok; push Not at h0_ok
        obtain ⟨s, hs⟩ := h0_ok
        fin_cases s
        · exact absurd (bestKVal_le_val I.mono₀ 1 _) (not_le_of_gt hs)
        · exact absurd (h0_0 1) (not_le_of_gt hs)
        · exact absurd (le_of_not_gt h0_env2) (not_le_of_gt hs)
        · exact hs
      let σ : Equiv.Perm (Fin 4) := Equiv.swap 2 3
      let Z := X'.permute σ
      have hZ : Z.IsComplete := (PartialAlloc.isComplete_permute X' σ).mpr hX'
      have hi_Z3 : EFXFeas (I.val i) Z 3 :=
        (EFXFeas_permute σ).mpr (by simpa only [σ, swap23_3] using hi_X'2)
      have hres := I.lem_agentAEnvies0 (X := Z) hZ hi
        (by simpa only [Z, bundle_permute_eq, σ, swap23_0, X', mkAlloc4_0] using hpos)
        (by simpa only [Z, bundle_permute_eq, σ, swap23_0, swap23_1, X', mkAlloc4_0, mkAlloc4_1] using h0_lt_1)
        (hi_Z3.toEF2XFeas (I.mono i hi) 2) (hi_Z3 1)
        (by simpa only [Z, bundle_permute_eq, σ, swap23_0, swap23_3] using hi_lt0')
        (by simpa only [Z, bundle_permute_eq, σ, swap23_0, swap23_2] using h0_env3)
      simpa only [Z, bundle_permute_eq, σ, swap23_0, X', mkAlloc4_0] using hres

/-- **Lemma `SeperateBest-2-feasible` (arXiv:2412.00254)**:
If `X 0 <₀ X 1`, agent `i` has `X 2` as `EF2XBest` strictly above `X 0, X 1`, and agent `j` has
`X 3` as `EF2XBest` strictly above `X 0, X 1`, then `DoneOrBetter (val₀ (X 0))`. -/
lemma lem_separateBest2 [Fintype γ] {X : PartialAlloc (Fin 4) γ}
    {i j : Fin 4} (hi : i ≠ 0) (hj : j ≠ 0) (hij : i ≠ j)
    (hpos : I.val₀ ∅ < I.val₀ (X.bundle 0))
    (h0_lt_1 : I.val₀ (X.bundle 0) < I.val₀ (X.bundle 1))
    (hi_0 : I.val i (X.bundle 0) < bestKVal (I.val i) 2 (X.bundle 2))
    (hi_1 : I.val i (X.bundle 1) < bestKVal (I.val i) 2 (X.bundle 2))
    (hi_3 : bestKVal (I.val i) 2 (X.bundle 3) ≤ bestKVal (I.val i) 2 (X.bundle 2))
    (hj_0 : I.val j (X.bundle 0) < bestKVal (I.val j) 2 (X.bundle 3))
    (hj_1 : I.val j (X.bundle 1) < bestKVal (I.val j) 2 (X.bundle 3))
    (hj_2 : bestKVal (I.val j) 2 (X.bundle 2) ≤ bestKVal (I.val j) 2 (X.bundle 3)) :
    I.DoneOrBetter (I.val₀ (X.bundle 0)) := by
  obtain ⟨C2, C3, hCdisj, hCU, _, _, hopt, hbi1, hbi2, hbj1, hbj2⟩ :=
    exists_swapOptimal (I.mono i hi) (I.mono j hj) (I.cancel i hi) (I.cancel j hj)
      (X.pairwise_disjoint (by decide : (2 : Fin 4) ≠ 3))
  have hdisj_sub : ∀ S, Disjoint S (X.bundle 2) → Disjoint S (X.bundle 3) →
      Disjoint S C2 ∧ Disjoint S C3 := fun S h2 h3 =>
    Finset.disjoint_union_right.mp (hCU.symm ▸ Finset.disjoint_union_right.mpr ⟨h2, h3⟩)
  obtain ⟨h0C2, h0C3⟩ := hdisj_sub (X.bundle 0)
    (X.pairwise_disjoint (by decide : (0 : Fin 4) ≠ 2))
    (X.pairwise_disjoint (by decide : (0 : Fin 4) ≠ 3))
  obtain ⟨h1C2, h1C3⟩ := hdisj_sub (X.bundle 1)
    (X.pairwise_disjoint (by decide : (1 : Fin 4) ≠ 2))
    (X.pairwise_disjoint (by decide : (1 : Fin 4) ≠ 3))
  have hi_0' : I.val i (X.bundle 0) < bestKVal (I.val i) 2 C2 := lt_of_lt_of_le hi_0 (hbi1 2)
  have hi_1' : I.val i (X.bundle 1) < bestKVal (I.val i) 2 C2 := lt_of_lt_of_le hi_1 (hbi1 2)
  have hi_3' : bestKVal (I.val i) 2 C3 ≤ bestKVal (I.val i) 2 C2 :=
    le_trans (hbi2 2) (le_trans hi_3 (hbi1 2))
  have hj_0' : I.val j (X.bundle 0) < bestKVal (I.val j) 2 C3 := lt_of_lt_of_le hj_0 (hbj2 2)
  have hj_1' : I.val j (X.bundle 1) < bestKVal (I.val j) 2 C3 := lt_of_lt_of_le hj_1 (hbj2 2)
  have hj_2' : bestKVal (I.val j) 2 C2 ≤ bestKVal (I.val j) 2 C3 :=
    le_trans (hbj1 2) (le_trans hj_2 (hbj2 2))
  have hC2_card : 2 ≤ C2.card := by
    have := card_ge_three_of_lt_bestKVal_two (I.mono i hi) hi_0'; omega
  have hC3_card : 2 ≤ C3.card := by
    have := card_ge_three_of_lt_bestKVal_two (I.mono j hj) hj_0'; omega
  obtain ⟨g₁, hg₁, g₂, hg₂, hg1_min, _, _, hgw2⟩ := I.exists_least2 hi hC2_card
  obtain ⟨h₁, hh₁, h₂, hh₂, hh1_min, _, _, hhw2⟩ := I.exists_least2 hj hC3_card
  -- Use strict `<` for tie-breaking so SwapOptimal guarantees BOTH `x ≤_i g₁` and `x ≤_j h₁`!
  let x := if I.val i {g₁} < I.val i {h₁} then g₁ else h₁
  have hx_le_i : I.val i {x} ≤ I.val i {g₁} := by
    dsimp only [x]; split_ifs with hlt
    · exact le_rfl
    · exact le_of_not_gt hlt
  have hx_le_j : I.val j {x} ≤ I.val j {h₁} := by
    dsimp only [x]; split_ifs with hlt
    · exact swapOptimal_le_of_lt_left hopt hg₁ hh₁ hlt
    · exact le_rfl
  have hx_not0 : x ∉ X.bundle 0 := by
    dsimp only [x]; split_ifs
    · exact Finset.disjoint_right.mp h0C2 hg₁
    · exact Finset.disjoint_right.mp h0C3 hh₁
  have hx_not1 : x ∉ X.bundle 1 := by
    dsimp only [x]; split_ifs
    · exact Finset.disjoint_right.mp h1C2 hg₁
    · exact Finset.disjoint_right.mp h1C3 hh₁
  have hx_notC2' : x ∉ C2 \ {g₁} := by
    dsimp only [x]; split_ifs
    · simp
    · intro hm; exact Finset.disjoint_left.mp hCdisj (Finset.mem_sdiff.mp hm).1 hh₁
  have hx_notC3' : x ∉ C3 \ {h₁} := by
    dsimp only [x]; split_ifs
    · intro hm; exact Finset.disjoint_left.mp hCdisj hg₁ (Finset.mem_sdiff.mp hm).1
    · simp
  let Y := mkAlloc4 (insert x (X.bundle 0)) (X.bundle 1) (C2 \ {g₁}) (C3 \ {h₁})
    (Finset.disjoint_insert_left.mpr ⟨hx_not1, X.pairwise_disjoint (by decide : (0 : Fin 4) ≠ 1)⟩)
    (Finset.disjoint_insert_left.mpr ⟨hx_notC2', h0C2.mono_right Finset.sdiff_subset⟩)
    (Finset.disjoint_insert_left.mpr ⟨hx_notC3', h0C3.mono_right Finset.sdiff_subset⟩)
    (h1C2.mono_right Finset.sdiff_subset)
    (h1C3.mono_right Finset.sdiff_subset)
    ((hCdisj.mono_left Finset.sdiff_subset).mono_right Finset.sdiff_subset)
  have hi_Y2 : EFXFeas (I.val i) Y 2 := by
    have hsub_g : C2 \ {g₁, g₂} ⊆ C2 \ {g₁} :=
      Finset.sdiff_subset_sdiff Finset.Subset.rfl (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self _ _))
    intro s; fin_cases s
    · refine le_trans (bestKVal_le_val (I.mono i hi) 1 _) ?_
      exact insert_le_sdiff_of_le_sdiff_pair (I.cancel i hi) hg₂ hx_not0
        (Finset.disjoint_right.mp h0C2 (Finset.mem_sdiff.mp hg₂).1)
        (hgw2 ▸ le_of_lt hi_0') (le_trans hx_le_i (hg1_min g₂ (Finset.mem_sdiff.mp hg₂).1))
    · exact le_trans (bestKVal_le_val (I.mono i hi) 1 _)
        (le_trans (le_of_lt hi_1') (le_trans (le_of_eq hgw2) (I.mono i hi hsub_g)))
    · exact bestKVal_le_val (I.mono i hi) 1 _
    · exact le_trans (bestKVal_one_sdiff_le_two (I.mono i hi) (Finset.singleton_subset_iff.mpr hh₁) ⟨h₁, Finset.mem_singleton_self _⟩)
        (le_trans hi_3' (le_trans (le_of_eq hgw2) (I.mono i hi hsub_g)))
  have hj_Y3 : EFXFeas (I.val j) Y 3 := by
    have hsub_h : C3 \ {h₁, h₂} ⊆ C3 \ {h₁} :=
      Finset.sdiff_subset_sdiff Finset.Subset.rfl (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self _ _))
    intro s; fin_cases s
    · refine le_trans (bestKVal_le_val (I.mono j hj) 1 _) ?_
      exact insert_le_sdiff_of_le_sdiff_pair (I.cancel j hj) hh₂ hx_not0
        (Finset.disjoint_right.mp h0C3 (Finset.mem_sdiff.mp hh₂).1)
        (hhw2 ▸ le_of_lt hj_0') (le_trans hx_le_j (hh1_min h₂ (Finset.mem_sdiff.mp hh₂).1))
    · exact le_trans (bestKVal_le_val (I.mono j hj) 1 _)
        (le_trans (le_of_lt hj_1') (le_trans (le_of_eq hhw2) (I.mono j hj hsub_h)))
    · exact le_trans (bestKVal_one_sdiff_le_two (I.mono j hj) (Finset.singleton_subset_iff.mpr hg₁) ⟨g₁, Finset.mem_singleton_self _⟩)
        (le_trans hj_2' (le_trans (le_of_eq hhw2) (I.mono j hj hsub_h)))
    · exact bestKVal_le_val (I.mono j hj) 1 _
  exact I.lem_toGoodPart_step (Y := Y) (A0 := X.bundle 0) hi hj hij hpos
    (I.ssubset_lt₀ (Finset.ssubset_insert hx_not0)) h0_lt_1 hi_Y2 hj_Y3

/-- **Theorem `PerfectExists` (arXiv:2412.00254)**:
From any `Stage B2` partition `X`, we either achieve `DoneOrBetter (val₀ (X 0))`, or reach
`Stage B2i` or `Stage B2ii` with the exact same potential `val₀ (X 0)`. -/
theorem thm_stageB2_proceed [Fintype γ] {X : PartialAlloc (Fin 4) γ} {i j : Fin 4}
    (hB2 : I.InStageB2 X i j) :
    I.DoneOrBetter (I.val₀ (X.bundle 0)) ∨
    (∃ (X' : PartialAlloc (Fin 4) γ) (i' j' : Fin 4),
      I.InStageB2i X' i' j' ∧ I.val₀ (X'.bundle 0) = I.val₀ (X.bundle 0)) ∨
    (∃ (X' : PartialAlloc (Fin 4) γ) (i' j' : Fin 4),
      I.InStageB2ii X' i' j' ∧ I.val₀ (X'.bundle 0) = I.val₀ (X.bundle 0)) := by
  classical
  obtain ⟨⟨hX, hi, hj, hij, hpos, h01, h0_0, _, hi_2, hj_bst3, hj_lt0, hj_lt1⟩, hopt⟩ := hB2
  have h0_lt_1 : I.val₀ (X.bundle 0) < I.val₀ (X.bundle 1) := by
    refine lt_of_le_of_ne h01 (I.ne_of_val₀_ne fun hEq => ?_)
    obtain ⟨x, hx⟩ := I.nonempty_of_empty_lt₀ hpos
    exact Finset.disjoint_left.mp (X.pairwise_disjoint (by decide : (0 : Fin 4) ≠ 1)) hx (hEq ▸ hx)
  -- Sort X 3 by (v_j(g), -v_i(g)) so moving any prefix strictly preserves SwapOptimal even with ties!
  obtain ⟨e, he_mono⟩ := exists_monotone_finset_equiv (X.bundle 3)
    (fun g => toLex (I.val j {g}, OrderDual.toDual (I.val i {g})))
  let pref : ℕ → Finset γ := fun p =>
    (Finset.univ.filter (fun k : Fin (X.bundle 3).card => k.val < p)).image (fun k => (e k).val)
  have hpref_sub : ∀ p, pref p ⊆ X.bundle 3 := by
    intro p x hx
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hx
    exact (e k).property
  have hpref0 : pref 0 = ∅ := by
    ext x; simp [pref]
  have hpref_ord : ∀ p, ∀ x ∈ pref p, ∀ y ∈ X.bundle 3 \ pref p,
      I.val j {x} ≤ I.val j {y} ∧ (I.val j {x} = I.val j {y} → I.val i {y} ≤ I.val i {x}) := by
    intro p x hx y hy
    obtain ⟨kx, hkx_f, rfl⟩ := Finset.mem_image.mp hx
    have hkx : kx.val < p := (Finset.mem_filter.mp hkx_f).2
    obtain ⟨hy3, hy_not⟩ := Finset.mem_sdiff.mp hy
    let ky := e.symm ⟨y, hy3⟩
    have hky_ge : p ≤ ky.val := by
      by_contra hlt
      apply hy_not
      refine Finset.mem_image.mpr ⟨ky, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩, ?_⟩
      simp [ky]
    have hle_k : kx ≤ ky := Fin.le_def.mpr (by omega)
    have hlex := he_mono kx ky hle_k
    have hky_val : (e ky).val = y := by simp [ky]
    rw [hky_val] at hlex
    rw [Prod.Lex.le_iff] at hlex
    rcases hlex with hlt | ⟨heq, hdual⟩
    · exact ⟨le_of_lt hlt, fun hEq => absurd hEq (ne_of_lt hlt)⟩
    · exact ⟨le_of_eq heq, fun _ => hdual⟩
  let goodP : ℕ → Prop := fun p =>
    p < (X.bundle 3).card ∧
    I.val j (X.bundle 0) < bestKVal (I.val j) 1 (X.bundle 3 \ pref p) ∧
    I.val j (X.bundle 1) < bestKVal (I.val j) 1 (X.bundle 3 \ pref p) ∧
    bestKVal (I.val j) 1 (X.bundle 2 ∪ pref p) ≤ I.val j (X.bundle 3 \ pref p)
  have hX3_card : 2 ≤ (X.bundle 3).card := card_ge_two_of_lt_bestKVal_one (I.mono j hj) hj_lt0
  have hgood0 : goodP 0 := by
    refine ⟨by omega, by simpa [hpref0] using hj_lt0, by simpa [hpref0] using hj_lt1, ?_⟩
    simpa [hpref0] using (hj_bst3.toEFXFeas (I.mono j hj)) 2
  let Pset := (Finset.range (X.bundle 3).card).filter goodP
  have h0_in : 0 ∈ Pset := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hgood0⟩
  obtain ⟨p, hp_mem, hp_max⟩ := Pset.exists_max_image id ⟨0, h0_in⟩
  obtain ⟨hp_lt, hj_lt0', hj_lt1', hj_efx2'⟩ := (Finset.mem_filter.mp hp_mem).2
  let S := pref p
  let B2 := X.bundle 2 ∪ S
  let B3 := X.bundle 3 \ S
  have hSB : S ⊆ X.bundle 3 := hpref_sub p
  have hopt' : SwapOptimal (I.val i) (I.val j) B2 B3 :=
    swapOptimal_move_prefix_j hopt (hpref_ord p)
  let X' := mkAlloc4 (X.bundle 0) (X.bundle 1) B2 B3
    (X.pairwise_disjoint (by decide : (0 : Fin 4) ≠ 1))
    (Finset.disjoint_union_right.mpr ⟨X.pairwise_disjoint (by decide : (0 : Fin 4) ≠ 2),
      (X.pairwise_disjoint (by decide : (0 : Fin 4) ≠ 3)).mono_right hSB⟩)
    ((X.pairwise_disjoint (by decide : (0 : Fin 4) ≠ 3)).mono_right Finset.sdiff_subset)
    (Finset.disjoint_union_right.mpr ⟨X.pairwise_disjoint (by decide : (1 : Fin 4) ≠ 2),
      (X.pairwise_disjoint (by decide : (1 : Fin 4) ≠ 3)).mono_right hSB⟩)
    ((X.pairwise_disjoint (by decide : (1 : Fin 4) ≠ 3)).mono_right Finset.sdiff_subset)
    (Finset.disjoint_union_left.mpr ⟨(X.pairwise_disjoint (by decide : (2 : Fin 4) ≠ 3)).mono_right Finset.sdiff_subset,
      Finset.disjoint_sdiff⟩)
  have hX' : X'.IsComplete := mkAlloc4_isComplete (fun g => by
    obtain ⟨r, hr⟩ := (X.isComplete_iff).mp hX g
    fin_cases r
    · exact Or.inl hr
    · exact Or.inr (Or.inl hr)
    · exact Or.inr (Or.inr (Or.inl (Finset.mem_union_left S hr)))
    · by_cases hm : g ∈ S
      · exact Or.inr (Or.inr (Or.inl (Finset.mem_union_right _ hm)))
      · exact Or.inr (Or.inr (Or.inr (Finset.mem_sdiff.mpr ⟨hr, hm⟩))))
  have hB3_card : 2 ≤ B3.card := card_ge_two_of_lt_bestKVal_one (I.mono j hj) hj_lt0'
  -- The next item h_p = e ⟨p, hp_lt⟩ is a least item of B3 for agent j, and moving it corresponds to p + 1!
  let h : γ := (e ⟨p, hp_lt⟩).val
  have hh_in3 : h ∈ X.bundle 3 := (e ⟨p, hp_lt⟩).property
  have hh_notS : h ∉ S := by
    intro hm
    obtain ⟨k, hk_f, hk_eq⟩ := Finset.mem_image.mp hm
    have hkeq : k = ⟨p, hp_lt⟩ := e.injective (Subtype.ext hk_eq)
    have hlt := (Finset.mem_filter.mp hk_f).2
    rw [hkeq] at hlt; dsimp only at hlt; omega
  have hh_B3 : h ∈ B3 := Finset.mem_sdiff.mpr ⟨hh_in3, hh_notS⟩
  have hh_min : ∀ y ∈ B3, I.val j {h} ≤ I.val j {y} := by
    intro y hy
    obtain ⟨hy3, hy_not⟩ := Finset.mem_sdiff.mp hy
    let ky := e.symm ⟨y, hy3⟩
    have hky_ge : p ≤ ky.val := by
      by_contra hlt
      apply hy_not
      refine Finset.mem_image.mpr ⟨ky, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩, ?_⟩
      simp [ky]
    have hle_k : (⟨p, hp_lt⟩ : Fin (X.bundle 3).card) ≤ ky := Fin.le_def.mpr hky_ge
    have hlex := he_mono ⟨p, hp_lt⟩ ky hle_k
    have hky_val : (e ky).val = y := by simp [ky]
    rw [hky_val] at hlex
    rw [Prod.Lex.le_iff] at hlex
    rcases hlex with hlt | ⟨heq, _⟩
    · exact le_of_lt hlt
    · exact le_of_eq heq
  have hpref_succ : pref (p + 1) = insert h S := by
    ext x
    simp only [pref, S, h, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    constructor
    · rintro ⟨k, hk, rfl⟩
      by_cases hkEq : k.val = p
      · left; have hke : k = ⟨p, hp_lt⟩ := Fin.ext hkEq; rw [hke]
      · right; exact ⟨k, by omega, rfl⟩
    · rintro (rfl | ⟨k, hk, rfl⟩)
      · exact ⟨⟨p, hp_lt⟩, Nat.lt_succ_self p, rfl⟩
      · exact ⟨k, by omega, rfl⟩
  have hB2_succ : X.bundle 2 ∪ pref (p + 1) = insert h B2 := by
    rw [hpref_succ]; ext x; simp only [B2, Finset.mem_union, Finset.mem_insert]; tauto
  have hB3_succ : X.bundle 3 \ pref (p + 1) = B3 \ {h} := by
    rw [hpref_succ]; ext x; simp only [B3, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]; tauto
  have hS_card : S.card = p := by
    dsimp only [S, pref]
    rw [Finset.card_image_of_injective _ (fun a b hab => e.injective (Subtype.ext hab))]
    have : (Finset.univ.filter (fun k : Fin (X.bundle 3).card => k.val < p)).card =
        ((Finset.range p).attach.image (fun x => (⟨x.val, by have := Finset.mem_range.mp x.property; omega⟩ : Fin (X.bundle 3).card))).card := by
      congr 1; ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_attach]
      constructor
      · intro hk; exact ⟨⟨k.val, Finset.mem_range.mpr hk⟩, Fin.ext rfl⟩
      · rintro ⟨⟨v, hv⟩, rfl⟩; exact Finset.mem_range.mp hv
    rw [this, Finset.card_image_of_injective _ (fun a b hab => Subtype.ext (congrArg Fin.val hab)),
      Finset.card_attach, Finset.card_range]
  have hp1_lt : p + 1 < (X.bundle 3).card := by
    have := Finset.card_sdiff_of_subset hSB
    change B3.card = (X.bundle 3).card - S.card at this
    omega
  -- Maximality of p: either bestKVal j 2 B3 ≤ max (X 0) (X 1), OR val j (B3 \ {h}) < bestKVal j 1 (insert h B2)!
  have hmax_cond :
      (bestKVal (I.val j) 2 B3 ≤ I.val j (X.bundle 0) ∨ bestKVal (I.val j) 2 B3 ≤ I.val j (X.bundle 1)) ∨
      I.val j (B3 \ {h}) < bestKVal (I.val j) 1 (insert h B2) := by
    by_contra hnot
    push Not at hnot
    obtain ⟨⟨hlt0_2, hlt1_2⟩, hle_ins⟩ := hnot
    have hw2_eq : bestKVal (I.val j) 1 (B3 \ {h}) = bestKVal (I.val j) 2 B3 :=
      bestKVal_one_sdiff_min (I.cancel j hj) hB3_card hh_B3 hh_min
    have hgood_succ : goodP (p + 1) := by
      refine ⟨hp1_lt, ?_, ?_, ?_⟩
      · rw [hB3_succ, hw2_eq]; exact hlt0_2
      · rw [hB3_succ, hw2_eq]; exact hlt1_2
      · rw [hB2_succ, hB3_succ]; exact hle_ins
    have hmem_succ : p + 1 ∈ Pset :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hp1_lt, hgood_succ⟩
    have := hp_max (p + 1) hmem_succ
    dsimp only [id] at this; omega
  -- Basic EFXFeas facts in X'
  have hi_X'2 : EFXFeas (I.val i) X' 2 := by
    have hsub : X.bundle 2 ⊆ B2 := Finset.subset_union_left
    have hle2 : I.val i (X.bundle 2) ≤ I.val i B2 := I.mono i hi hsub
    intro s; fin_cases s
    · exact le_trans (hi_2 0) hle2
    · exact le_trans (hi_2 1) hle2
    · exact bestKVal_le_val (I.mono i hi) 1 B2
    · exact le_trans (bestKVal_mono_set (I.mono i hi) 1 Finset.sdiff_subset) (le_trans (hi_2 3) hle2)
  have hj_X'3 : EFXFeas (I.val j) X' 3 := by
    intro s; fin_cases s
    · exact le_trans (bestKVal_le_val (I.mono j hj) 1 _)
        (le_trans (le_of_lt hj_lt0') (bestKVal_le_val (I.mono j hj) 1 _))
    · exact le_trans (bestKVal_le_val (I.mono j hj) 1 _)
        (le_trans (le_of_lt hj_lt1') (bestKVal_le_val (I.mono j hj) 1 _))
    · exact hj_efx2'
    · exact bestKVal_le_val (I.mono j hj) 1 B3
  -- Step 1: check if agent 0 is EFXFeas with X' 0
  by_cases h0_ok : EFXFeas I.val₀ X' 0
  · have h0_1' : EFXFeas I.val₀ X' 1 := fun s => le_trans (h0_ok s) h01
    obtain ⟨u, hu0, hui, huj, hall⟩ := exists_other_agent hi hj hij
    -- Check if u is EFXFeas with 0 or 1
    by_cases hu_01 : EFXFeas (I.val u) X' 0 ∨ EFXFeas (I.val u) X' 1
    · left; left
      rcases hu_01 with hu0_f | hu1_f
      · exact ⟨X', I.partEF2X_of_four hX' hi hj hij hu0 hui huj hall
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (h0_1'.toEF2XFeas I.mono₀) (hi_X'2.toEF2XFeas (I.mono i hi))
          (hj_X'3.toEF2XFeas (I.mono j hj)) (hu0_f.toEF2XFeas (I.mono u hu0))⟩
      · exact ⟨X', I.partEF2X_of_four hX' hi hj hij hu0 hui huj hall
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (h0_ok.toEF2XFeas I.mono₀) (hi_X'2.toEF2XFeas (I.mono i hi))
          (hj_X'3.toEF2XFeas (I.mono j hj)) (hu1_f.toEF2XFeas (I.mono u hu0))⟩
    · push Not at hu_01
      obtain ⟨hnu0, hnu1⟩ := hu_01
      obtain ⟨bu, hbu⟩ := exists_EFXBest (I.val u) X'
      fin_cases bu
      · exact absurd (hbu.toEFXFeas (I.mono u hu0)) hnu0
      · exact absurd (hbu.toEFXFeas (I.mono u hu0)) hnu1
      · -- u has EFXBest at bundle 2! Swap slots 2 and 3, apply ToNormal0 with (j, u)!
        let σ : Equiv.Perm (Fin 4) := Equiv.swap 2 3
        let Z := X'.permute σ
        have hbu' : EFXBest (I.val u) X' 2 := hbu
        have hu_lt0 : I.val u (X'.bundle 0) < bestKVal (I.val u) 1 (X'.bundle 2) :=
          lt_of_not_ge (fun hle => hnu0 (hbu'.efxFeas_iff.mpr hle))
        have hu_lt1 : I.val u (X'.bundle 1) < bestKVal (I.val u) 1 (X'.bundle 2) :=
          lt_of_not_ge (fun hle => hnu1 (hbu'.efxFeas_iff.mpr hle))
        have hZ_B1 : I.InStageB1 Z j u :=
          ⟨(PartialAlloc.isComplete_permute X' σ).mpr hX', hj, hu0, Ne.symm huj,
            by simpa only [Z, bundle_permute_eq, σ, swap23_0, X', mkAlloc4_0] using hpos,
            by simpa only [Z, bundle_permute_eq, σ, swap23_0, swap23_1, X', mkAlloc4_0, mkAlloc4_1] using h01,
            (EFXFeas_permute σ).mpr (by simpa only [σ, swap23_0] using h0_ok),
            (EFXFeas_permute σ).mpr (by simpa only [σ, swap23_1] using h0_1'),
            (EFXFeas_permute σ).mpr (by simpa only [σ, swap23_2] using hj_X'3),
            (EFXBest_permute σ).mpr (by simpa only [σ, swap23_3] using hbu'),
            by simpa only [Z, bundle_permute_eq, σ, swap23_0, swap23_3] using hu_lt0,
            by simpa only [Z, bundle_permute_eq, σ, swap23_1, swap23_3] using hu_lt1⟩
        rcases I.lem_toNormal0 hZ_B1
            (by simpa only [Z, bundle_permute_eq, σ, swap23_0, swap23_2, X', mkAlloc4_0, mkAlloc4_3, B3, S] using hj_lt0')
            (by simpa only [Z, bundle_permute_eq, σ, swap23_1, swap23_2, X', mkAlloc4_1, mkAlloc4_3, B3, S] using hj_lt1') with hbet | ⟨W, hW, hWeq⟩
        · exact Or.inl (by simpa only [Z, bundle_permute_eq, σ, swap23_0, X', mkAlloc4_0] using hbet)
        · exact Or.inr (Or.inr ⟨W, j, u, hW, by simpa only [Z, bundle_permute_eq, σ, swap23_0, X', mkAlloc4_0] using hWeq⟩)
      · -- u has EFXBest at bundle 3! Check EFXBest of j in X'!
        have hbu' : EFXBest (I.val u) X' 3 := hbu
        have hu_lt0 : I.val u (X'.bundle 0) < bestKVal (I.val u) 1 (X'.bundle 3) :=
          lt_of_not_ge (fun hle => hnu0 (hbu'.efxFeas_iff.mpr hle))
        have hu_lt1 : I.val u (X'.bundle 1) < bestKVal (I.val u) 1 (X'.bundle 3) :=
          lt_of_not_ge (fun hle => hnu1 (hbu'.efxFeas_iff.mpr hle))
        obtain ⟨bj, hbj⟩ := exists_EFXBest (I.val j) X'
        have hnj0 : ¬ EFXFeas (I.val j) X' 0 := fun h0 => not_lt_of_ge (h0 3) hj_lt0'
        have hnj1 : ¬ EFXFeas (I.val j) X' 1 := fun h1 => not_lt_of_ge (h1 3) hj_lt1'
        fin_cases bj
        · exact absurd (hbj.toEFXFeas (I.mono j hj)) hnj0
        · exact absurd (hbj.toEFXFeas (I.mono j hj)) hnj1
        · -- j has EFXBest at bundle 2! Apply ToNormal0 directly on X' with (j, u)!
          have hbj' : EFXBest (I.val j) X' 2 := hbj
          have hX'_B1 : I.InStageB1 X' j u :=
            ⟨hX', hj, hu0, Ne.symm huj, hpos, h01, h0_ok, h0_1',
              hbj'.toEFXFeas (I.mono j hj), hbu', hu_lt0, hu_lt1⟩
          rcases I.lem_toNormal0 hX'_B1
              (lt_of_lt_of_le hj_lt0' (hbj' 3)) (lt_of_lt_of_le hj_lt1' (hbj' 3)) with hbet | ⟨W, hW, hWeq⟩
          · exact Or.inl hbet
          · exact Or.inr (Or.inr ⟨W, j, u, hW, hWeq⟩)
        · -- j has EFXBest at bundle 3! So X' is in Stage B2 (X', i, j)!
          have hbj' : EFXBest (I.val j) X' 3 := hbj
          have hX'_B2 : I.InStageB2 X' i j :=
            ⟨⟨hX', hi, hj, hij, hpos, h01, h0_ok, h0_1', hi_X'2, hbj', hj_lt0', hj_lt1'⟩, hopt'⟩
          -- Check if X' is already in Stage B2ii!
          by_cases hi_b2ii :
              I.val i (X'.bundle 0) < bestKVal (I.val i) 1 (X'.bundle 2) ∧
              I.val i (X'.bundle 1) < bestKVal (I.val i) 1 (X'.bundle 2)
          · exact Or.inr (Or.inr ⟨X', i, j, ⟨hX'_B2, hi_b2ii.1, hi_b2ii.2⟩, rfl⟩)
          · have hi_le_max : bestKVal (I.val i) 1 (X'.bundle 2) ≤
                max (I.val i (X'.bundle 0)) (I.val i (X'.bundle 1)) := by
              rw [le_max_iff]
              by_contra hnot
              push Not at hnot
              exact hi_b2ii hnot
            -- Show agent j has a second EF2XFeas bundle in {0, 1, 2}!
            have hj_2nd : ∃ s : Fin 4, s ≠ 3 ∧ EF2XFeas (I.val j) X' s := by
              -- Pick argmax_j among {0, 1, 2}!
              let T : Finset (Fin 4) := {0, 1, 2}
              obtain ⟨m, hmT, hm_max⟩ := T.exists_max_image (fun r => I.val j (X'.bundle r)) ⟨0, by simp [T]⟩
              have hm3 : m ≠ 3 := by
                simp only [T, Finset.mem_insert, Finset.mem_singleton] at hmT
                rcases hmT with rfl | rfl | rfl <;> decide
              refine ⟨m, hm3, fun s => ?_⟩
              fin_cases s
              · exact le_trans (bestKVal_le_val (I.mono j hj) 2 _) (hm_max 0 (by simp [T]))
              · exact le_trans (bestKVal_le_val (I.mono j hj) 2 _) (hm_max 1 (by simp [T]))
              · exact le_trans (bestKVal_le_val (I.mono j hj) 2 _) (hm_max 2 (by simp [T]))
              · rcases hmax_cond with (h0le | h1le) | hlt_ins
                · exact le_trans h0le (hm_max 0 (by simp [T]))
                · exact le_trans h1le (hm_max 1 (by simp [T]))
                · -- From val j (B3 \ {h}) < bestKVal j 1 (insert h B2) ≤ val j (insert h B2), cancel h!
                  have hne_sdiff : (B3 \ {h}).Nonempty := by
                    rw [← Finset.card_pos, Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr hh_B3), Finset.card_singleton]
                    omega
                  obtain ⟨h₂, hh₂, hmin₂⟩ := (B3 \ {h}).exists_min_image (fun g => I.val j {g}) hne_sdiff
                  have hw2 : bestKVal (I.val j) 2 B3 = I.val j (B3 \ {h, h₂}) :=
                    bestKVal_two_eq_of_two_min (I.cancel j hj) hh_B3 hh₂ hh_min hmin₂
                  have hh_notB2 : h ∉ B2 :=
                    Finset.disjoint_right.mp (X'.pairwise_disjoint (by decide : (2 : Fin 4) ≠ 3)) hh_B3
                  have hlt_B2 : I.val j (B3 \ {h, h₂}) < I.val j B2 :=
                    lt_of_sdiff_lt_insert (I.cancel j hj) hh₂ hh_notB2
                      (hh_min h₂ (Finset.mem_sdiff.mp hh₂).1)
                      (lt_of_lt_of_le hlt_ins (bestKVal_le_val (I.mono j hj) 1 _))
                  exact le_trans (le_of_lt (hw2 ▸ hlt_B2)) (hm_max 2 (by simp [T]))
            -- Case A: 0 or 1 is EF2XFeas for i → bipartite matching!
            by_cases hi_01 : EF2XFeas (I.val i) X' 0 ∨ EF2XFeas (I.val i) X' 1
            · left; left
              refine ⟨X', I.lem_bipartite_ef2x hX' hi hj hij
                (h0_ok.toEF2XFeas I.mono₀) (h0_1'.toEF2XFeas I.mono₀)
                (hi_X'2.toEF2XFeas (I.mono i hi)) (hj_X'3.toEF2XFeas (I.mono j hj))
                ?_ hj_2nd (Or.inl hi_01)⟩
              rcases hi_01 with h0 | h1
              · exact ⟨0, by decide, h0⟩
              · exact ⟨1, by decide, h1⟩
            · -- Case B: neither 0 nor 1 is EF2XFeas for i!
              push Not at hi_01
              obtain ⟨hni0, hni1⟩ := hi_01
              -- Since bestKVal i 1 B2 ≤ max (X' 0) (X' 1), argmax_i (X' 0, X' 1) MUST EF2X-envy X' 3!
              have hi_max_lt3 : max (I.val i (X'.bundle 0)) (I.val i (X'.bundle 1)) < bestKVal (I.val i) 2 (X'.bundle 3) := by
                by_contra hle
                have hge : bestKVal (I.val i) 2 (X'.bundle 3) ≤ max (I.val i (X'.bundle 0)) (I.val i (X'.bundle 1)) :=
                  le_of_not_gt hle
                by_cases h01i : I.val i (X'.bundle 0) ≤ I.val i (X'.bundle 1)
                · rw [max_eq_right h01i] at hge hi_le_max
                  apply hni1
                  intro s; fin_cases s
                  · exact le_trans (bestKVal_le_val (I.mono i hi) 2 _) h01i
                  · exact bestKVal_le_val (I.mono i hi) 2 _
                  · exact le_trans (bestKVal_succ_le (I.mono i hi) 1 _) hi_le_max
                  · exact hge
                · have h10i : I.val i (X'.bundle 1) ≤ I.val i (X'.bundle 0) := le_of_not_ge h01i
                  rw [max_eq_left h10i] at hge hi_le_max
                  apply hni0
                  intro s; fin_cases s
                  · exact bestKVal_le_val (I.mono i hi) 2 _
                  · exact le_trans (bestKVal_le_val (I.mono i hi) 2 _) h10i
                  · exact le_trans (bestKVal_succ_le (I.mono i hi) 1 _) hi_le_max
                  · exact hge
              have hi_lt0_2 : I.val i (X'.bundle 0) < bestKVal (I.val i) 2 (X'.bundle 3) :=
                lt_of_le_of_lt (le_max_left _ _) hi_max_lt3
              have hi_lt1_2 : I.val i (X'.bundle 1) < bestKVal (I.val i) 2 (X'.bundle 3) :=
                lt_of_le_of_lt (le_max_right _ _) hi_max_lt3
              have hi_bst2_3 : EF2XBest (I.val i) X' 3 := by
                intro s; fin_cases s
                · exact le_trans (bestKVal_le_val (I.mono i hi) 2 _) (le_of_lt hi_lt0_2)
                · exact le_trans (bestKVal_le_val (I.mono i hi) 2 _) (le_of_lt hi_lt1_2)
                · exact le_trans (bestKVal_succ_le (I.mono i hi) 1 _) (le_trans hi_le_max (le_of_lt hi_max_lt3))
                · exact le_rfl
              -- Subcase A: 0 or 1 is EF2XFeas for j → bipartite matching (since i has 2 and 3)!
              by_cases hj_01 : EF2XFeas (I.val j) X' 0 ∨ EF2XFeas (I.val j) X' 1
              · left; left
                refine ⟨X', I.lem_bipartite_ef2x hX' hi hj hij
                  (h0_ok.toEF2XFeas I.mono₀) (h0_1'.toEF2XFeas I.mono₀)
                  (hi_X'2.toEF2XFeas (I.mono i hi)) (hj_X'3.toEF2XFeas (I.mono j hj))
                  ⟨3, by decide, hi_bst2_3.toEF2XFeas (I.mono i hi)⟩ hj_2nd (Or.inr hj_01)⟩
              · -- Subcase B: neither 0 nor 1 is EF2XFeas for j!
                push Not at hj_01
                obtain ⟨hnj0_2, hnj1_2⟩ := hj_01
                obtain ⟨dj, hdj⟩ := exists_EF2XBest (I.val j) X'
                fin_cases dj
                · exact absurd (hdj.toEF2XFeas (I.mono j hj)) hnj0_2
                · exact absurd (hdj.toEF2XFeas (I.mono j hj)) hnj1_2
                · -- EF2XBest j X' 2 and EF2XBest i X' 3 → SeparateBest-2-feasible (with j, i swapped)!
                  left
                  have hdj' : EF2XBest (I.val j) X' 2 := hdj
                  exact I.lem_separateBest2 (X := X') hj hi (Ne.symm hij) hpos h0_lt_1
                    (lt_of_not_ge (fun hle => hnj0_2 (hdj'.ef2xFeas_iff.mpr hle)))
                    (lt_of_not_ge (fun hle => hnj1_2 (hdj'.ef2xFeas_iff.mpr hle)))
                    (hdj' 3) hi_lt0_2 hi_lt1_2 (hi_bst2_3 2)
                · -- EF2XBest j X' 3 → Stage B2i!
                  have hdj' : EF2XBest (I.val j) X' 3 := hdj
                  have hj_lt0_2 : I.val j (X'.bundle 0) < bestKVal (I.val j) 2 (X'.bundle 3) :=
                    lt_of_not_ge (fun hle => hnj0_2 (hdj'.ef2xFeas_iff.mpr hle))
                  have hj_lt1_2 : I.val j (X'.bundle 1) < bestKVal (I.val j) 2 (X'.bundle 3) :=
                    lt_of_not_ge (fun hle => hnj1_2 (hdj'.ef2xFeas_iff.mpr hle))
                  have hlt_ins : I.val j (B3 \ {h}) < bestKVal (I.val j) 1 (insert h B2) := by
                    rcases hmax_cond with (h0le | h1le) | hok
                    · exact absurd h0le (not_le_of_gt hj_lt0_2)
                    · exact absurd h1le (not_le_of_gt hj_lt1_2)
                    · exact hok
                  exact Or.inr (Or.inl ⟨X', i, j,
                    ⟨hX'_B2, hi_lt0_2, hi_lt1_2, hj_lt0_2, hj_lt1_2, hi_le_max,
                      h, hh_B3, hh_min, hlt_ins⟩, rfl⟩)
  · -- Agent 0 is not EFXFeas with X' 0: since B3 ⊆ X 3, agent 0 MUST EFX-envy X' 2!
    left
    have h0_env2 : I.val₀ (X'.bundle 0) < bestKVal I.val₀ 1 (X'.bundle 2) := by
      unfold EFXFeas at h0_ok; push Not at h0_ok
      obtain ⟨s, hs⟩ := h0_ok
      fin_cases s
      · exact absurd (bestKVal_le_val I.mono₀ 1 _) (not_le_of_gt hs)
      · exact absurd (h0_0 1) (not_le_of_gt hs)
      · exact hs
      · exact absurd (le_trans (bestKVal_mono_set I.mono₀ 1 Finset.sdiff_subset) (h0_0 3)) (not_le_of_gt hs)
    exact I.lem_agentAEnvies0 (X := X') hX' hj hpos h0_lt_1
      (hj_X'3.toEF2XFeas (I.mono j hj) 2) (hj_X'3 1) hj_lt0' h0_env2

/-- **Lemma `DerivingPerfect1` (arXiv:2412.00254)** (shared by Stage B2i Case 1 and Stage B2ii Case i). -/
lemma lem_derivingPerfect1 [Fintype γ] {X : PartialAlloc (Fin 4) γ} {i j : Fin 4}
    (hB2 : I.InStageB2 X i j)
    (hi_0 : I.val i (X.bundle 0) < bestKVal (I.val i) 2 (X.bundle 3))
    (hi_1 : I.val i (X.bundle 1) < bestKVal (I.val i) 2 (X.bundle 3))
    (hj_0 : I.val j (X.bundle 0) < bestKVal (I.val j) 2 (X.bundle 3))
    (hj_1 : I.val j (X.bundle 1) < bestKVal (I.val j) 2 (X.bundle 3))
    {gi hi₁ hi₂ : γ}
    (hgi : gi ∈ X.bundle 2)
    (hhi₁ : hi₁ ∈ X.bundle 3) (hhi₂ : hi₂ ∈ X.bundle 3 \ {hi₁})
    (hhi1_min : ∀ x ∈ X.bundle 3, I.val i {hi₁} ≤ I.val i {x})
    (hhi2_min : ∀ x ∈ X.bundle 3 \ {hi₁}, I.val i {hi₂} ≤ I.val i {x})
    (hgi_lt_hi2 : I.val i {gi} < I.val i {hi₂}) :
    I.DoneOrBetter (I.val₀ (X.bundle 0)) := by
  obtain ⟨⟨_, hi, hj, hij, hpos, h01, _, _, hi_2, hj_bst3, _, _⟩, hopt⟩ := hB2
  have h0_lt_1 : I.val₀ (X.bundle 0) < I.val₀ (X.bundle 1) := by
    refine lt_of_le_of_ne h01 (I.ne_of_val₀_ne fun hEq => ?_)
    obtain ⟨x, hx⟩ := I.nonempty_of_empty_lt₀ hpos
    exact Finset.disjoint_left.mp (X.pairwise_disjoint (by decide : (0 : Fin 4) ≠ 1)) hx (hEq ▸ hx)
  have hX3_card : 2 ≤ (X.bundle 3).card := by
    have := card_ge_three_of_lt_bestKVal_two (I.mono j hj) hj_0; omega
  obtain ⟨hj₁, hhj₁, hj₂, hhj₂, hhj1_min, _, _, hjw2⟩ := I.exists_least2 hj hX3_card
  have hiw2 : bestKVal (I.val i) 2 (X.bundle 3) = I.val i (X.bundle 3 \ {hi₁, hi₂}) :=
    bestKVal_two_eq_of_two_min (I.cancel i hi) hhi₁ hhi₂ hhi1_min hhi2_min
  have hhj₁_not0 : hj₁ ∉ X.bundle 0 :=
    Finset.disjoint_right.mp (X.pairwise_disjoint (by decide : (0 : Fin 4) ≠ 3)) hhj₁
  have hhj₁_not1 : hj₁ ∉ X.bundle 1 :=
    Finset.disjoint_right.mp (X.pairwise_disjoint (by decide : (1 : Fin 4) ≠ 3)) hhj₁
  have hhj₁_not2 : hj₁ ∉ X.bundle 2 :=
    Finset.disjoint_right.mp (X.pairwise_disjoint (by decide : (2 : Fin 4) ≠ 3)) hhj₁
  have hhi₁_not0 : hi₁ ∉ X.bundle 0 :=
    Finset.disjoint_right.mp (X.pairwise_disjoint (by decide : (0 : Fin 4) ≠ 3)) hhi₁
  have hhi₁_not2 : hi₁ ∉ X.bundle 2 :=
    Finset.disjoint_right.mp (X.pairwise_disjoint (by decide : (2 : Fin 4) ≠ 3)) hhi₁
  have hgi_not0 : gi ∉ X.bundle 0 :=
    Finset.disjoint_right.mp (X.pairwise_disjoint (by decide : (0 : Fin 4) ≠ 2)) hgi
  have hgi_not1 : gi ∉ X.bundle 1 :=
    Finset.disjoint_right.mp (X.pairwise_disjoint (by decide : (1 : Fin 4) ≠ 2)) hgi
  have hgi_not3 : gi ∉ X.bundle 3 :=
    Finset.disjoint_right.mp (X.pairwise_disjoint (by decide : (3 : Fin 4) ≠ 2)) hgi
  -- Useful inequalities: X0 ∪ {hi₂} ≤_i X3 \ {hi₁} and X0 ∪ {hj₁} ≤_j X3 \ {hj₁}
  have hi_ins_hi2 : I.val i (insert hi₂ (X.bundle 0)) ≤ I.val i (X.bundle 3 \ {hi₁}) :=
    insert_le_sdiff_of_le_sdiff_pair (I.cancel i hi) hhi₂
      (Finset.disjoint_right.mp (X.pairwise_disjoint (by decide : (0 : Fin 4) ≠ 3)) (Finset.mem_sdiff.mp hhi₂).1)
      (Finset.disjoint_right.mp (X.pairwise_disjoint (by decide : (0 : Fin 4) ≠ 3)) (Finset.mem_sdiff.mp hhi₂).1)
      (hiw2 ▸ le_of_lt hi_0) le_rfl
  have hj_ins_hj1 : I.val j (insert hj₁ (X.bundle 0)) ≤ I.val j (X.bundle 3 \ {hj₁}) :=
    insert_le_sdiff_of_le_sdiff_pair (I.cancel j hj) hhj₂ hhj₁_not0
      (Finset.disjoint_right.mp (X.pairwise_disjoint (by decide : (0 : Fin 4) ≠ 3)) (Finset.mem_sdiff.mp hhj₂).1)
      (hjw2 ▸ le_of_lt hj_0) (hhj1_min hj₂ (Finset.mem_sdiff.mp hhj₂).1)
  have hj_w1 : bestKVal (I.val j) 1 (X.bundle 3) = I.val j (X.bundle 3 \ {hj₁}) :=
    bestKVal_one_eq_of_min (I.cancel j hj) hhj₁ hhj1_min
  -- Case A: hj₁ = hi₁
  by_cases heq : hj₁ = hi₁
  · let Y := mkAlloc4 (insert hj₁ (X.bundle 0)) (X.bundle 1) (X.bundle 2) (X.bundle 3 \ {hj₁})
      (Finset.disjoint_insert_left.mpr ⟨hhj₁_not1, X.pairwise_disjoint (by decide : (0 : Fin 4) ≠ 1)⟩)
      (Finset.disjoint_insert_left.mpr ⟨hhj₁_not2, X.pairwise_disjoint (by decide : (0 : Fin 4) ≠ 2)⟩)
      (Finset.disjoint_insert_left.mpr ⟨by simp, (X.pairwise_disjoint (by decide : (0 : Fin 4) ≠ 3)).mono_right Finset.sdiff_subset⟩)
      (X.pairwise_disjoint (by decide : (1 : Fin 4) ≠ 2))
      ((X.pairwise_disjoint (by decide : (1 : Fin 4) ≠ 3)).mono_right Finset.sdiff_subset)
      ((X.pairwise_disjoint (by decide : (2 : Fin 4) ≠ 3)).mono_right Finset.sdiff_subset)
    have hj_Y3 : EFXFeas (I.val j) Y 3 := by
      intro s; fin_cases s
      · exact le_trans (bestKVal_le_val (I.mono j hj) 1 _) hj_ins_hj1
      · change bestKVal (I.val j) 1 (X.bundle 1) ≤ I.val j (X.bundle 3 \ {hj₁})
        rw [← hj_w1]; exact hj_bst3 1
      · change bestKVal (I.val j) 1 (X.bundle 2) ≤ I.val j (X.bundle 3 \ {hj₁})
        rw [← hj_w1]; exact hj_bst3 2
      · exact bestKVal_le_val (I.mono j hj) 1 _
    have hi_Y2 : EFXFeas (I.val i) Y 2 := by
      intro s; fin_cases s
      · refine le_trans (bestKVal_le_val (I.mono i hi) 1 _) ?_
        change I.val i (insert hj₁ (X.bundle 0)) ≤ I.val i (X.bundle 2)
        rw [heq]
        exact le_trans
          (insert_le_insert_of_singleton_le (I.cancel i hi) hhi₁_not0
            (Finset.disjoint_right.mp (X.pairwise_disjoint (by decide : (0 : Fin 4) ≠ 3)) (Finset.mem_sdiff.mp hhi₂).1)
            (hhi1_min hi₂ (Finset.mem_sdiff.mp hhi₂).1))
          (le_trans hi_ins_hi2 (le_trans (le_bestKVal_one (I.val i) hhi₁) (hi_2 3)))
      · exact hi_2 1
      · exact bestKVal_le_val (I.mono i hi) 1 _
      · exact le_trans (bestKVal_mono_set (I.mono i hi) 1 Finset.sdiff_subset) (hi_2 3)
    exact I.lem_toGoodPart_step (Y := Y) (A0 := X.bundle 0) hi hj hij hpos
      (I.ssubset_lt₀ (Finset.ssubset_insert hhj₁_not0)) h0_lt_1 hi_Y2 hj_Y3
  · -- Case B: hj₁ ≠ hi₁
    have hhj₁_in_sdiff : hj₁ ∈ X.bundle 3 \ {hi₁} := Finset.mem_sdiff.mpr ⟨hhj₁, by simp [heq]⟩
    have hgi_lt_hj1 : I.val i {gi} < I.val i {hj₁} :=
      lt_of_lt_of_le hgi_lt_hi2 (hhi2_min hj₁ hhj₁_in_sdiff)
    have hgi_le_hj1_j : I.val j {gi} ≤ I.val j {hj₁} :=
      swapOptimal_le_of_lt_left hopt hgi hhj₁ hgi_lt_hj1
    let X2' := insert hj₁ (X.bundle 2 \ {gi})
    let X3' := X.bundle 3 \ {hj₁}
    have hX2'_ge_i : I.val i (X.bundle 2) ≤ I.val i X2' :=
      singleCancelable_insert_sdiff_singleton_le (I.cancel i hi) hgi hhj₁_not2 (le_of_lt hgi_lt_hj1)
    let Xp := mkAlloc4 (insert gi (X.bundle 0)) (X.bundle 1) X2' X3'
      (Finset.disjoint_insert_left.mpr ⟨hgi_not1, X.pairwise_disjoint (by decide : (0 : Fin 4) ≠ 1)⟩)
      (Finset.disjoint_insert_left.mpr ⟨by simp [X2', show gi ≠ hj₁ from fun h => hgi_not3 (h ▸ hhj₁)],
        Finset.disjoint_insert_right.mpr ⟨hhj₁_not0, (X.pairwise_disjoint (by decide : (0 : Fin 4) ≠ 2)).mono_right Finset.sdiff_subset⟩⟩)
      (Finset.disjoint_insert_left.mpr ⟨fun hm => hgi_not3 (Finset.mem_sdiff.mp hm).1,
        (X.pairwise_disjoint (by decide : (0 : Fin 4) ≠ 3)).mono_right Finset.sdiff_subset⟩)
      (Finset.disjoint_insert_right.mpr ⟨hhj₁_not1, (X.pairwise_disjoint (by decide : (1 : Fin 4) ≠ 2)).mono_right Finset.sdiff_subset⟩)
      ((X.pairwise_disjoint (by decide : (1 : Fin 4) ≠ 3)).mono_right Finset.sdiff_subset)
      (Finset.disjoint_insert_left.mpr ⟨by simp [X3'],
        ((X.pairwise_disjoint (by decide : (2 : Fin 4) ≠ 3)).mono_left Finset.sdiff_subset).mono_right Finset.sdiff_subset⟩)
    have hi_ins_gi : I.val i (insert gi (X.bundle 0)) ≤ I.val i (X.bundle 3 \ {hi₁}) :=
      le_trans (insert_le_insert_of_singleton_le (I.cancel i hi) hgi_not0
        (Finset.disjoint_right.mp (X.pairwise_disjoint (by decide : (0 : Fin 4) ≠ 3)) (Finset.mem_sdiff.mp hhi₂).1)
        (le_of_lt hgi_lt_hi2)) hi_ins_hi2
    have hi_Xp2 : EFXFeas (I.val i) Xp 2 := by
      intro s; fin_cases s
      · exact le_trans (bestKVal_le_val (I.mono i hi) 1 _)
          (le_trans hi_ins_gi (le_trans (le_bestKVal_one (I.val i) hhi₁) (le_trans (hi_2 3) hX2'_ge_i)))
      · exact le_trans (hi_2 1) hX2'_ge_i
      · exact bestKVal_le_val (I.mono i hi) 1 _
      · exact le_trans (bestKVal_le_val (I.mono i hi) 1 _)
          (le_trans (le_bestKVal_one (I.val i) hhj₁) (le_trans (hi_2 3) hX2'_ge_i))
    have hj_X0_le_X3' : I.val j (insert gi (X.bundle 0)) ≤ I.val j X3' :=
      le_trans (insert_le_insert_of_singleton_le (I.cancel j hj) hgi_not0 hhj₁_not0 hgi_le_hj1_j) hj_ins_hj1
    have hj_X1_le_X3' : I.val j (X.bundle 1) ≤ I.val j X3' :=
      le_trans (le_of_lt hj_1) (le_trans (bestKVal_succ_le (I.mono j hj) 1 _) (le_of_eq hj_w1))
    by_cases hj_Xp3_ok : bestKVal (I.val j) 1 X2' ≤ I.val j X3'
    · have hj_Xp3 : EFXFeas (I.val j) Xp 3 := by
        intro s; fin_cases s
        · exact le_trans (bestKVal_le_val (I.mono j hj) 1 _) hj_X0_le_X3'
        · exact le_trans (bestKVal_le_val (I.mono j hj) 1 _) hj_X1_le_X3'
        · exact hj_Xp3_ok
        · exact bestKVal_le_val (I.mono j hj) 1 _
      exact I.lem_toGoodPart_step (Y := Xp) (A0 := X.bundle 0) hi hj hij hpos
        (I.ssubset_lt₀ (Finset.ssubset_insert hgi_not0)) h0_lt_1 hi_Xp2 hj_Xp3
    · -- X3' <_j X2'! Build Z = (X0 ∪ {gi}, X1, (X2 \ {gi}) ∪ {hi₁}, X3 \ {hi₁})!
      have hj_X3'_lt_X2' : I.val j X3' < I.val j X2' :=
        lt_of_lt_of_le (lt_of_not_ge hj_Xp3_ok) (bestKVal_le_val (I.mono j hj) 1 X2')
      let Z2 := insert hi₁ (X.bundle 2 \ {gi})
      let Z3 := X.bundle 3 \ {hi₁}
      have hj_X2'_le_Z2 : I.val j X2' ≤ I.val j Z2 :=
        insert_le_insert_of_singleton_le (I.cancel j hj)
          (fun hm => hhj₁_not2 (Finset.mem_sdiff.mp hm).1)
          (fun hm => hhi₁_not2 (Finset.mem_sdiff.mp hm).1)
          (hhj1_min hi₁ hhi₁)
      have hj_Z3_le_X3' : I.val j Z3 ≤ I.val j X3' := by
        rw [← hj_w1]; exact le_bestKVal_one (I.val j) hhi₁
      have hhi₁_not1 : hi₁ ∉ X.bundle 1 :=
        Finset.disjoint_right.mp (X.pairwise_disjoint (by decide : (1 : Fin 4) ≠ 3)) hhi₁
      let Z := mkAlloc4 (insert gi (X.bundle 0)) (X.bundle 1) Z2 Z3
        (Finset.disjoint_insert_left.mpr ⟨hgi_not1, X.pairwise_disjoint (by decide : (0 : Fin 4) ≠ 1)⟩)
        (Finset.disjoint_insert_left.mpr ⟨by simp [Z2, show gi ≠ hi₁ from fun h => hgi_not3 (h ▸ hhi₁)],
          Finset.disjoint_insert_right.mpr ⟨hhi₁_not0, (X.pairwise_disjoint (by decide : (0 : Fin 4) ≠ 2)).mono_right Finset.sdiff_subset⟩⟩)
        (Finset.disjoint_insert_left.mpr ⟨fun hm => hgi_not3 (Finset.mem_sdiff.mp hm).1,
          (X.pairwise_disjoint (by decide : (0 : Fin 4) ≠ 3)).mono_right Finset.sdiff_subset⟩)
        (Finset.disjoint_insert_right.mpr ⟨hhi₁_not1, (X.pairwise_disjoint (by decide : (1 : Fin 4) ≠ 2)).mono_right Finset.sdiff_subset⟩)
        ((X.pairwise_disjoint (by decide : (1 : Fin 4) ≠ 3)).mono_right Finset.sdiff_subset)
        (Finset.disjoint_insert_left.mpr ⟨by simp [Z3],
          ((X.pairwise_disjoint (by decide : (2 : Fin 4) ≠ 3)).mono_left Finset.sdiff_subset).mono_right Finset.sdiff_subset⟩)
      have hj_Z2 : EFXFeas (I.val j) Z 2 := by
        intro s; fin_cases s
        · exact le_trans (bestKVal_le_val (I.mono j hj) 1 _)
            (le_trans hj_X0_le_X3' (le_trans (le_of_lt hj_X3'_lt_X2') hj_X2'_le_Z2))
        · exact le_trans (bestKVal_le_val (I.mono j hj) 1 _)
            (le_trans hj_X1_le_X3' (le_trans (le_of_lt hj_X3'_lt_X2') hj_X2'_le_Z2))
        · exact bestKVal_le_val (I.mono j hj) 1 _
        · exact le_trans (bestKVal_le_val (I.mono j hj) 1 _)
            (le_trans hj_Z3_le_X3' (le_trans (le_of_lt hj_X3'_lt_X2') hj_X2'_le_Z2))
      have hi_Z1_le_Z3 : I.val i (X.bundle 1) ≤ I.val i Z3 :=
        le_trans (le_of_lt hi_1) (le_trans (bestKVal_succ_le (I.mono i hi) 1 _)
          (le_of_eq (bestKVal_one_eq_of_min (I.cancel i hi) hhi₁ hhi1_min)))
      by_cases hi_Z3_ok : bestKVal (I.val i) 1 Z2 ≤ I.val i Z3
      · have hi_Z3 : EFXFeas (I.val i) Z 3 := by
          intro s; fin_cases s
          · exact le_trans (bestKVal_le_val (I.mono i hi) 1 _) hi_ins_gi
          · exact le_trans (bestKVal_le_val (I.mono i hi) 1 _) hi_Z1_le_Z3
          · exact hi_Z3_ok
          · exact bestKVal_le_val (I.mono i hi) 1 _
        exact I.lem_toGoodPart_step (Y := Z) (A0 := X.bundle 0) hj hi (Ne.symm hij) hpos
          (I.ssubset_lt₀ (Finset.ssubset_insert hgi_not0)) h0_lt_1 hj_Z2 hi_Z3
      · -- Z3 <_i Z2! Apply ToGoodPart5 on Z with (X2', X3')!
        have hi_Z3_lt_Z2 : I.val i Z3 < I.val i Z2 :=
          lt_of_lt_of_le (lt_of_not_ge hi_Z3_ok) (bestKVal_le_val (I.mono i hi) 1 Z2)
        have hUeq : Z.bundle 2 ∪ Z.bundle 3 = X2' ∪ X3' := by
          ext x
          simp only [Z, mkAlloc4_2, mkAlloc4_3, Z2, Z3, X2', X3',
            Finset.mem_union, Finset.mem_insert, Finset.mem_sdiff, Finset.mem_singleton]
          constructor
          · rintro ((rfl | ⟨hx2, hxne⟩) | ⟨hx3, _⟩)
            · by_cases hEq : x = hj₁
              · exact Or.inl (Or.inl hEq)
              · exact Or.inr ⟨hhi₁, hEq⟩
            · exact Or.inl (Or.inr ⟨hx2, hxne⟩)
            · by_cases hEq : x = hj₁
              · exact Or.inl (Or.inl hEq)
              · exact Or.inr ⟨hx3, hEq⟩
          · rintro ((rfl | ⟨hx2, hxne⟩) | ⟨hx3, _⟩)
            · by_cases hEq : x = hi₁
              · exact Or.inl (Or.inl hEq)
              · exact Or.inr ⟨hhj₁, hEq⟩
            · exact Or.inl (Or.inr ⟨hx2, hxne⟩)
            · by_cases hEq : x = hi₁
              · exact Or.inl (Or.inl hEq)
              · exact Or.inr ⟨hx3, hEq⟩
        have hm01_gt : I.val₀ (X.bundle 0) < min (I.val₀ (Z.bundle 0)) (I.val₀ (Z.bundle 1)) :=
          lt_min (I.ssubset_lt₀ (Finset.ssubset_insert hgi_not0)) h0_lt_1
        exact I.doneOrBetter_of_lt hm01_gt (I.lem_toGoodPart5 (X := Z)
          (Y2 := X2') (Y3 := X3') (Xp.pairwise_disjoint (by decide : (2 : Fin 4) ≠ 3)) hUeq
          hi hj hij
          (le_min (le_trans (bestKVal_le_val (I.mono i hi) 1 _) (le_trans hi_ins_gi (le_of_lt hi_Z3_lt_Z2)))
            (le_trans (bestKVal_le_val (I.mono i hi) 1 _) hi_ins_gi))
          (le_min (le_trans (bestKVal_le_val (I.mono i hi) 1 _) (le_trans hi_Z1_le_Z3 (le_of_lt hi_Z3_lt_Z2)))
            (le_trans (bestKVal_le_val (I.mono i hi) 1 _) hi_Z1_le_Z3))
          (le_min (le_trans (bestKVal_le_val (I.mono j hj) 1 _) (le_trans hj_X0_le_X3' (le_of_lt hj_X3'_lt_X2')))
            (le_trans (bestKVal_le_val (I.mono j hj) 1 _) hj_X0_le_X3'))
          (le_min (le_trans (bestKVal_le_val (I.mono j hj) 1 _) (le_trans hj_X1_le_X3' (le_of_lt hj_X3'_lt_X2')))
            (le_trans (bestKVal_le_val (I.mono j hj) 1 _) hj_X1_le_X3'))
          (lt_trans hpos hm01_gt))

/-- **Lemma `DerivingPerfect2` (arXiv:2412.00254)**:
`Stage B2i` Case 2: `H_i ≤_i g_i` and `g_j ≤_j h_j`. -/
lemma lem_derivingPerfect2 [Fintype γ] {X : PartialAlloc (Fin 4) γ} {i j : Fin 4}
    (hB2i : I.InStageB2i X i j)
    {gi gj hi₁ hi₂ hj₁ : γ}
    (hgi_min : ∀ x ∈ X.bundle 2, I.val i {gi} ≤ I.val i {x})
    (hgj : gj ∈ X.bundle 2) (hgj_min : ∀ x ∈ X.bundle 2, I.val j {gj} ≤ I.val j {x})
    (hhi₁ : hi₁ ∈ X.bundle 3) (hhi₂ : hi₂ ∈ X.bundle 3 \ {hi₁})
    (hhi1_min : ∀ x ∈ X.bundle 3, I.val i {hi₁} ≤ I.val i {x})
    (hhi2_min : ∀ x ∈ X.bundle 3 \ {hi₁}, I.val i {hi₂} ≤ I.val i {x})
    (hhj₁ : hj₁ ∈ X.bundle 3) (hhj1_min : ∀ x ∈ X.bundle 3, I.val j {hj₁} ≤ I.val j {x})
    (hhj1_env : I.val j (X.bundle 3 \ {hj₁}) < bestKVal (I.val j) 1 (insert hj₁ (X.bundle 2)))
    (hHi_le_gi : I.val i {hi₂} ≤ I.val i {gi})
    (hgj_le_hj : I.val j {gj} ≤ I.val j {hj₁}) :
    I.DoneOrBetter (I.val₀ (X.bundle 0)) := by
  obtain ⟨⟨⟨_, hi, hj, hij, hpos, h01, _, _, _, _, _, _⟩, _⟩,
    hi_0, hi_1, hj_0, hj_1, hi_le_max, _⟩ := hB2i
  have h0_lt_1 : I.val₀ (X.bundle 0) < I.val₀ (X.bundle 1) := by
    refine lt_of_le_of_ne h01 (I.ne_of_val₀_ne fun hEq => ?_)
    obtain ⟨x, hx⟩ := I.nonempty_of_empty_lt₀ hpos
    exact Finset.disjoint_left.mp (X.pairwise_disjoint (by decide : (0 : Fin 4) ≠ 1)) hx (hEq ▸ hx)
  have hhi₂_in3 : hi₂ ∈ X.bundle 3 := (Finset.mem_sdiff.mp hhi₂).1
  have hhi12 : hi₁ ≠ hi₂ := fun hEq => (Finset.mem_sdiff.mp hhi₂).2 (by simp [hEq])
  -- Order {hi₁, hi₂} by agent j into (hmin, hmax)
  let hmin := if I.val j {hi₁} ≤ I.val j {hi₂} then hi₁ else hi₂
  let hmax := if I.val j {hi₁} ≤ I.val j {hi₂} then hi₂ else hi₁
  have hpair_eq : ({hmin, hmax} : Finset γ) = {hi₁, hi₂} := by
    dsimp only [hmin, hmax]; split_ifs
    · rfl
    · exact Finset.pair_comm hi₂ hi₁
  have hhmin_in3 : hmin ∈ X.bundle 3 := by dsimp only [hmin]; split_ifs <;> assumption
  have hhmax_in3 : hmax ∈ X.bundle 3 := by dsimp only [hmax]; split_ifs <;> assumption
  have hminmax_ne : hmin ≠ hmax := by dsimp only [hmin, hmax]; split_ifs; exact hhi12; exact Ne.symm hhi12
  have hhmin_le_hmax_j : I.val j {hmin} ≤ I.val j {hmax} := by
    dsimp only [hmin, hmax]; split_ifs with hle; exact hle; exact le_of_not_ge hle
  have hhmin_le_gi_i : I.val i {hmin} ≤ I.val i {gj} := by
    have hle_hi2 : I.val i {hmin} ≤ I.val i {hi₂} := by
      dsimp only [hmin]; split_ifs; exact hhi1_min hi₂ hhi₂_in3; exact le_rfl
    exact le_trans hle_hi2 (le_trans hHi_le_gi (hgi_min gj hgj))
  have hhmax_le_gj_i : I.val i {hmax} ≤ I.val i {gj} := by
    have hle_hi2 : I.val i {hmax} ≤ I.val i {hi₂} := by
      dsimp only [hmax]; split_ifs; exact le_rfl; exact hhi1_min hi₂ hhi₂_in3
    exact le_trans hle_hi2 (le_trans hHi_le_gi (hgi_min gj hgj))
  have hhmin_not0 : hmin ∉ X.bundle 0 :=
    Finset.disjoint_right.mp (X.pairwise_disjoint (by decide : (0 : Fin 4) ≠ 3)) hhmin_in3
  have hhmin_not1 : hmin ∉ X.bundle 1 :=
    Finset.disjoint_right.mp (X.pairwise_disjoint (by decide : (1 : Fin 4) ≠ 3)) hhmin_in3
  have hhmin_not2 : hmin ∉ X.bundle 2 :=
    Finset.disjoint_right.mp (X.pairwise_disjoint (by decide : (2 : Fin 4) ≠ 3)) hhmin_in3
  have hhmax_not0 : hmax ∉ X.bundle 0 :=
    Finset.disjoint_right.mp (X.pairwise_disjoint (by decide : (0 : Fin 4) ≠ 3)) hhmax_in3
  have hhmax_not1 : hmax ∉ X.bundle 1 :=
    Finset.disjoint_right.mp (X.pairwise_disjoint (by decide : (1 : Fin 4) ≠ 3)) hhmax_in3
  have hhmax_not2 : hmax ∉ X.bundle 2 :=
    Finset.disjoint_right.mp (X.pairwise_disjoint (by decide : (2 : Fin 4) ≠ 3)) hhmax_in3
  have hgj_not0 : gj ∉ X.bundle 0 :=
    Finset.disjoint_right.mp (X.pairwise_disjoint (by decide : (0 : Fin 4) ≠ 2)) hgj
  have hgj_not1 : gj ∉ X.bundle 1 :=
    Finset.disjoint_right.mp (X.pairwise_disjoint (by decide : (1 : Fin 4) ≠ 2)) hgj
  have hgj_not3 : gj ∉ X.bundle 3 :=
    Finset.disjoint_right.mp (X.pairwise_disjoint (by decide : (3 : Fin 4) ≠ 2)) hgj
  have hhmin_not_sdiff : hmin ∉ X.bundle 3 \ {hi₁, hi₂} := by
    intro hm; exact (Finset.mem_sdiff.mp hm).2 (by rw [← hpair_eq]; simp)
  have hhmax_not_sdiff : hmax ∉ X.bundle 3 \ {hi₁, hi₂} := by
    intro hm; exact (Finset.mem_sdiff.mp hm).2 (by rw [← hpair_eq]; simp)
  let Y2 := insert hmax (X.bundle 2 \ {gj})
  let Y3 := insert gj (X.bundle 3 \ {hi₁, hi₂})
  let Y := mkAlloc4 (insert hmin (X.bundle 0)) (X.bundle 1) Y2 Y3
    (Finset.disjoint_insert_left.mpr ⟨hhmin_not1, X.pairwise_disjoint (by decide : (0 : Fin 4) ≠ 1)⟩)
    (Finset.disjoint_insert_left.mpr ⟨by
        simp only [Y2, Finset.mem_insert, Finset.mem_sdiff, not_or]
        exact ⟨hminmax_ne, fun hm => hhmin_not2 hm.1⟩,
      Finset.disjoint_insert_right.mpr ⟨hhmax_not0, (X.pairwise_disjoint (by decide : (0 : Fin 4) ≠ 2)).mono_right Finset.sdiff_subset⟩⟩)
    (Finset.disjoint_insert_left.mpr ⟨by
        simp only [Y3, Finset.mem_insert, not_or]
        exact ⟨fun hEq => hgj_not3 (hEq ▸ hhmin_in3), hhmin_not_sdiff⟩,
      Finset.disjoint_insert_right.mpr ⟨hgj_not0, (X.pairwise_disjoint (by decide : (0 : Fin 4) ≠ 3)).mono_right Finset.sdiff_subset⟩⟩)
    (Finset.disjoint_insert_right.mpr ⟨hhmax_not1, (X.pairwise_disjoint (by decide : (1 : Fin 4) ≠ 2)).mono_right Finset.sdiff_subset⟩)
    (Finset.disjoint_insert_right.mpr ⟨hgj_not1, (X.pairwise_disjoint (by decide : (1 : Fin 4) ≠ 3)).mono_right Finset.sdiff_subset⟩)
    (Finset.disjoint_insert_left.mpr ⟨by
        simp only [Y3, Finset.mem_insert, not_or]
        exact ⟨fun hEq => hgj_not3 (hEq ▸ hhmax_in3), hhmax_not_sdiff⟩,
      Finset.disjoint_insert_right.mpr ⟨by simp,
        ((X.pairwise_disjoint (by decide : (2 : Fin 4) ≠ 3)).mono_left Finset.sdiff_subset).mono_right Finset.sdiff_subset⟩⟩)
  -- Show EFXFeas i Y 3!
  have hiw2 : bestKVal (I.val i) 2 (X.bundle 3) = I.val i (X.bundle 3 \ {hi₁, hi₂}) :=
    bestKVal_two_eq_of_two_min (I.cancel i hi) hhi₁ hhi₂ hhi1_min hhi2_min
  have hi_01_le_3 : max (I.val i (X.bundle 0)) (I.val i (X.bundle 1)) ≤ I.val i (X.bundle 3 \ {hi₁, hi₂}) :=
    max_le (hiw2 ▸ le_of_lt hi_0) (hiw2 ▸ le_of_lt hi_1)
  have hi_X2gj_le_3 : I.val i (X.bundle 2 \ {gj}) ≤ I.val i (X.bundle 3 \ {hi₁, hi₂}) :=
    le_trans (le_bestKVal_one (I.val i) hgj) (le_trans hi_le_max hi_01_le_3)
  have hi_Y3 : EFXFeas (I.val i) Y 3 := by
    intro s; fin_cases s
    · refine le_trans (bestKVal_le_val (I.mono i hi) 1 _) ?_
      change I.val i (insert hmin (X.bundle 0)) ≤ I.val i (insert gj (X.bundle 3 \ {hi₁, hi₂}))
      rw [show insert hmin (X.bundle 0) = X.bundle 0 ∪ {hmin} by ext z; simp,
          show insert gj (X.bundle 3 \ {hi₁, hi₂}) = (X.bundle 3 \ {hi₁, hi₂}) ∪ {gj} by ext z; simp]
      exact (I.cancel i hi).union_le_union
        (Finset.disjoint_singleton_right.mpr hhmin_not0)
        (Finset.disjoint_singleton_right.mpr hhmin_not_sdiff)
        (Finset.disjoint_singleton_right.mpr (fun hm => hgj_not3 (Finset.mem_sdiff.mp hm).1))
        (hiw2 ▸ le_of_lt hi_0) hhmin_le_gi_i
    · exact le_trans (bestKVal_le_val (I.mono i hi) 1 _)
        (le_trans (hiw2 ▸ le_of_lt hi_1) (I.mono i hi (Finset.subset_insert _ _)))
    · refine le_trans (bestKVal_le_val (I.mono i hi) 1 _) ?_
      change I.val i (insert hmax (X.bundle 2 \ {gj})) ≤ I.val i (insert gj (X.bundle 3 \ {hi₁, hi₂}))
      rw [show insert hmax (X.bundle 2 \ {gj}) = (X.bundle 2 \ {gj}) ∪ {hmax} by ext z; simp,
          show insert gj (X.bundle 3 \ {hi₁, hi₂}) = (X.bundle 3 \ {hi₁, hi₂}) ∪ {gj} by ext z; simp]
      exact (I.cancel i hi).union_le_union
        (Finset.disjoint_singleton_right.mpr (fun hm => hhmax_not2 (Finset.mem_sdiff.mp hm).1))
        (Finset.disjoint_singleton_right.mpr hhmax_not_sdiff)
        (Finset.disjoint_singleton_right.mpr (fun hm => hgj_not3 (Finset.mem_sdiff.mp hm).1))
        hi_X2gj_le_3 hhmax_le_gj_i
    · exact bestKVal_le_val (I.mono i hi) 1 _
  -- Show EFXFeas j Y 2!
  -- First: gj is min of insert hj₁ (X 2) for j, so bestKVal j 1 (insert hj₁ (X 2)) = val j (insert hj₁ (X 2 \ {gj}))!
  have hhj₁_not2 : hj₁ ∉ X.bundle 2 :=
    Finset.disjoint_right.mp (X.pairwise_disjoint (by decide : (2 : Fin 4) ≠ 3)) hhj₁
  have hgj_min_ins : ∀ x ∈ insert hj₁ (X.bundle 2), I.val j {gj} ≤ I.val j {x} := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx2
    · exact hgj_le_hj
    · exact hgj_min x hx2
  have hgj_ne_hj1 : gj ≠ hj₁ := fun hEq => hgj_not3 (hEq ▸ hhj₁)
  have hins_sdiff : insert hj₁ (X.bundle 2) \ {gj} = insert hj₁ (X.bundle 2 \ {gj}) := by
    ext z; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | hz2, hzne⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨hz2, hzne⟩
    · rintro (rfl | ⟨hz2, hzne⟩)
      · exact ⟨Or.inl rfl, Ne.symm hgj_ne_hj1⟩
      · exact ⟨Or.inr hz2, hzne⟩
  have hj_w1_ins : bestKVal (I.val j) 1 (insert hj₁ (X.bundle 2)) = I.val j (insert hj₁ (X.bundle 2 \ {gj})) := by
    rw [bestKVal_one_eq_of_min (I.cancel j hj) (Finset.mem_insert_of_mem hgj) hgj_min_ins, hins_sdiff]
  have hj_X3'_lt_X2' : I.val j (X.bundle 3 \ {hj₁}) < I.val j (insert hj₁ (X.bundle 2 \ {gj})) :=
    hj_w1_ins ▸ hhj1_env
  have hX3_card : 2 ≤ (X.bundle 3).card := by
    have := card_ge_three_of_lt_bestKVal_two (I.mono j hj) hj_0; omega
  have hne_sdiff_j : (X.bundle 3 \ {hj₁}).Nonempty := by
    rw [← Finset.card_pos, Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr hhj₁), Finset.card_singleton]
    omega
  obtain ⟨hj₂, hhj₂, hhj2_min⟩ := (X.bundle 3 \ {hj₁}).exists_min_image (fun g => I.val j {g}) hne_sdiff_j
  have hjw2 : bestKVal (I.val j) 2 (X.bundle 3) = I.val j (X.bundle 3 \ {hj₁, hj₂}) :=
    bestKVal_two_eq_of_two_min (I.cancel j hj) hhj₁ hhj₂ hhj1_min hhj2_min
  have hhj₁_not0 : hj₁ ∉ X.bundle 0 :=
    Finset.disjoint_right.mp (X.pairwise_disjoint (by decide : (0 : Fin 4) ≠ 3)) hhj₁
  have hj_X0_ins_lt : I.val j (insert hj₁ (X.bundle 0)) < I.val j (insert hj₁ (X.bundle 2 \ {gj})) :=
    lt_of_le_of_lt
      (insert_le_sdiff_of_le_sdiff_pair (I.cancel j hj) hhj₂ hhj₁_not0
        (Finset.disjoint_right.mp (X.pairwise_disjoint (by decide : (0 : Fin 4) ≠ 3)) (Finset.mem_sdiff.mp hhj₂).1)
        (hjw2 ▸ le_of_lt hj_0) (hhj1_min hj₂ (Finset.mem_sdiff.mp hhj₂).1))
      hj_X3'_lt_X2'
  have hj_X0_lt_X2gj : I.val j (X.bundle 0) < I.val j (X.bundle 2 \ {gj}) :=
    (I.cancel j hj) (X.bundle 0) (X.bundle 2 \ {gj}) hj₁ hhj₁_not0
      (fun hm => hhj₁_not2 (Finset.mem_sdiff.mp hm).1) hj_X0_ins_lt
  have hj_X2ins_le_Y2 : I.val j (insert hj₁ (X.bundle 2 \ {gj})) ≤ I.val j Y2 :=
    insert_le_insert_of_singleton_le (I.cancel j hj)
      (fun hm => hhj₁_not2 (Finset.mem_sdiff.mp hm).1)
      (fun hm => hhmax_not2 (Finset.mem_sdiff.mp hm).1)
      (hhj1_min hmax hhmax_in3)
  -- Also X 3 \ {hj₁, hj₂} < X 2 (cancel hj₁ from X 3 \ {hj₁} < insert hj₁ (X 2))!
  have hj_w2_lt_X2 : I.val j (X.bundle 3 \ {hj₁, hj₂}) < I.val j (X.bundle 2) :=
    lt_of_sdiff_lt_insert (I.cancel j hj) hhj₂ hhj₁_not2
      (hhj1_min hj₂ (Finset.mem_sdiff.mp hhj₂).1)
      (lt_of_lt_of_le hhj1_env (bestKVal_le_val (I.mono j hj) 1 _))
  have hj_X2_le_Y2 : I.val j (X.bundle 2) ≤ I.val j Y2 :=
    singleCancelable_insert_sdiff_singleton_le (I.cancel j hj) hgj hhmax_not2 (le_trans hgj_le_hj (hhj1_min hmax hhmax_in3))
  have hj_Y2 : EFXFeas (I.val j) Y 2 := by
    intro s; fin_cases s
    · refine le_trans (bestKVal_le_val (I.mono j hj) 1 _) ?_
      change I.val j (insert hmin (X.bundle 0)) ≤ I.val j (insert hmax (X.bundle 2 \ {gj}))
      rw [show insert hmin (X.bundle 0) = X.bundle 0 ∪ {hmin} by ext z; simp,
          show insert hmax (X.bundle 2 \ {gj}) = (X.bundle 2 \ {gj}) ∪ {hmax} by ext z; simp]
      exact (I.cancel j hj).union_le_union
        (Finset.disjoint_singleton_right.mpr hhmin_not0)
        (Finset.disjoint_singleton_right.mpr (fun hm => hhmin_not2 (Finset.mem_sdiff.mp hm).1))
        (Finset.disjoint_singleton_right.mpr (fun hm => hhmax_not2 (Finset.mem_sdiff.mp hm).1))
        (le_of_lt hj_X0_lt_X2gj) hhmin_le_hmax_j
    · exact le_trans (bestKVal_le_val (I.mono j hj) 1 _)
        (le_trans (le_of_lt hj_1) (le_trans (bestKVal_succ_le (I.mono j hj) 1 _)
          (le_trans (le_of_eq (bestKVal_one_eq_of_min (I.cancel j hj) hhj₁ hhj1_min))
            (le_trans (le_of_lt hj_X3'_lt_X2') hj_X2ins_le_Y2))))
    · exact bestKVal_le_val (I.mono j hj) 1 _
    · -- gj is min of Y3 for j, so bestKVal j 1 Y3 = val j (X 3 \ {hi₁, hi₂}) ≤ bestKVal j 2 (X 3) < val j (X 2) ≤ val j Y2!
      have hgj_min_Y3 : ∀ x ∈ Y3, I.val j {gj} ≤ I.val j {x} := by
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx3
        · exact le_rfl
        · exact le_trans hgj_le_hj (hhj1_min x (Finset.mem_sdiff.mp hx3).1)
      have hY3_sdiff : Y3 \ {gj} = X.bundle 3 \ {hi₁, hi₂} := by
        ext z; simp only [Y3, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | hz, hne⟩
          · exact absurd rfl hne
          · exact hz
        · intro hz
          exact ⟨Or.inr hz, fun hEq => hgj_not3 (hEq ▸ hz.1)⟩
      change bestKVal (I.val j) 1 Y3 ≤ I.val j Y2
      rw [bestKVal_one_eq_of_min (I.cancel j hj) (Finset.mem_insert_self gj _) hgj_min_Y3, hY3_sdiff]
      exact le_trans (le_bestKVal_two (I.val j) hhi₁ hhi₂_in3 hhi12)
        (le_trans (le_of_eq hjw2) (le_trans (le_of_lt hj_w2_lt_X2) hj_X2_le_Y2))
  exact I.lem_toGoodPart_step (Y := Y) (A0 := X.bundle 0) hj hi (Ne.symm hij) hpos
    (I.ssubset_lt₀ (Finset.ssubset_insert hhmin_not0)) h0_lt_1 hj_Y2 hi_Y3

/-- **Lemma `DerivingPerfect3` (arXiv:2412.00254)**:
`Stage B2i` Case 3: `h_j <_j g_j`. -/
lemma lem_derivingPerfect3 [Fintype γ] {X : PartialAlloc (Fin 4) γ} {i j : Fin 4}
    (hB2i : I.InStageB2i X i j)
    {gi gj hj₁ : γ}
    (hgi : gi ∈ X.bundle 2) (hgi_min : ∀ x ∈ X.bundle 2, I.val i {gi} ≤ I.val i {x})
    (hgj : gj ∈ X.bundle 2) (hgj_min : ∀ x ∈ X.bundle 2, I.val j {gj} ≤ I.val j {x})
    (hhj₁ : hj₁ ∈ X.bundle 3) (hhj1_min : ∀ x ∈ X.bundle 3, I.val j {hj₁} ≤ I.val j {x})
    (hhj1_env : I.val j (X.bundle 3 \ {hj₁}) < bestKVal (I.val j) 1 (insert hj₁ (X.bundle 2)))
    (hhj_lt_gj : I.val j {hj₁} < I.val j {gj}) :
    I.DoneOrBetter (I.val₀ (X.bundle 0)) := by
  obtain ⟨⟨⟨hX, hi, hj, hij, hpos, h01, h0_0, _, hi_2, hj_bst3, _, _⟩, hopt⟩,
    _, _, hj_0, _, hi_le_max, _⟩ := hB2i
  have h0_lt_1 : I.val₀ (X.bundle 0) < I.val₀ (X.bundle 1) := by
    refine lt_of_le_of_ne h01 (I.ne_of_val₀_ne fun hEq => ?_)
    obtain ⟨x, hx⟩ := I.nonempty_of_empty_lt₀ hpos
    exact Finset.disjoint_left.mp (X.pairwise_disjoint (by decide : (0 : Fin 4) ≠ 1)) hx (hEq ▸ hx)
  have hhj₁_not0 : hj₁ ∉ X.bundle 0 :=
    Finset.disjoint_right.mp (X.pairwise_disjoint (by decide : (0 : Fin 4) ≠ 3)) hhj₁
  have hhj₁_not1 : hj₁ ∉ X.bundle 1 :=
    Finset.disjoint_right.mp (X.pairwise_disjoint (by decide : (1 : Fin 4) ≠ 3)) hhj₁
  have hhj₁_not2 : hj₁ ∉ X.bundle 2 :=
    Finset.disjoint_right.mp (X.pairwise_disjoint (by decide : (2 : Fin 4) ≠ 3)) hhj₁
  have hX3_card : 2 ≤ (X.bundle 3).card := by
    have := card_ge_three_of_lt_bestKVal_two (I.mono j hj) hj_0; omega
  have hne_sdiff_j : (X.bundle 3 \ {hj₁}).Nonempty := by
    rw [← Finset.card_pos, Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr hhj₁), Finset.card_singleton]
    omega
  obtain ⟨hj₂, hhj₂, hhj2_min⟩ := (X.bundle 3 \ {hj₁}).exists_min_image (fun g => I.val j {g}) hne_sdiff_j
  have hjw1 : bestKVal (I.val j) 1 (X.bundle 3) = I.val j (X.bundle 3 \ {hj₁}) :=
    bestKVal_one_eq_of_min (I.cancel j hj) hhj₁ hhj1_min
  have hjw2 : bestKVal (I.val j) 2 (X.bundle 3) = I.val j (X.bundle 3 \ {hj₁, hj₂}) :=
    bestKVal_two_eq_of_two_min (I.cancel j hj) hhj₁ hhj₂ hhj1_min hhj2_min
  -- Case A: X 0 ∪ {hj₁} ≤_i X 2
  by_cases hcaseA : I.val i (insert hj₁ (X.bundle 0)) ≤ I.val i (X.bundle 2)
  · let Y := mkAlloc4 (insert hj₁ (X.bundle 0)) (X.bundle 1) (X.bundle 2) (X.bundle 3 \ {hj₁})
      (Finset.disjoint_insert_left.mpr ⟨hhj₁_not1, X.pairwise_disjoint (by decide : (0 : Fin 4) ≠ 1)⟩)
      (Finset.disjoint_insert_left.mpr ⟨hhj₁_not2, X.pairwise_disjoint (by decide : (0 : Fin 4) ≠ 2)⟩)
      (Finset.disjoint_insert_left.mpr ⟨by simp, (X.pairwise_disjoint (by decide : (0 : Fin 4) ≠ 3)).mono_right Finset.sdiff_subset⟩)
      (X.pairwise_disjoint (by decide : (1 : Fin 4) ≠ 2))
      ((X.pairwise_disjoint (by decide : (1 : Fin 4) ≠ 3)).mono_right Finset.sdiff_subset)
      ((X.pairwise_disjoint (by decide : (2 : Fin 4) ≠ 3)).mono_right Finset.sdiff_subset)
    have hj_Y3 : EFXFeas (I.val j) Y 3 := by
      intro s; fin_cases s
      · refine le_trans (bestKVal_le_val (I.mono j hj) 1 _) ?_
        exact insert_le_sdiff_of_le_sdiff_pair (I.cancel j hj) hhj₂ hhj₁_not0
          (Finset.disjoint_right.mp (X.pairwise_disjoint (by decide : (0 : Fin 4) ≠ 3)) (Finset.mem_sdiff.mp hhj₂).1)
          (hjw2 ▸ le_of_lt hj_0) (hhj1_min hj₂ (Finset.mem_sdiff.mp hhj₂).1)
      · change bestKVal (I.val j) 1 (X.bundle 1) ≤ I.val j (X.bundle 3 \ {hj₁})
        rw [← hjw1]; exact hj_bst3 1
      · change bestKVal (I.val j) 1 (X.bundle 2) ≤ I.val j (X.bundle 3 \ {hj₁})
        rw [← hjw1]; exact hj_bst3 2
      · exact bestKVal_le_val (I.mono j hj) 1 _
    have hi_Y2 : EFXFeas (I.val i) Y 2 := by
      intro s; fin_cases s
      · exact le_trans (bestKVal_le_val (I.mono i hi) 1 _) hcaseA
      · exact hi_2 1
      · exact bestKVal_le_val (I.mono i hi) 1 _
      · exact le_trans (bestKVal_mono_set (I.mono i hi) 1 Finset.sdiff_subset) (hi_2 3)
    exact I.lem_toGoodPart_step (Y := Y) (A0 := X.bundle 0) hi hj hij hpos
      (I.ssubset_lt₀ (Finset.ssubset_insert hhj₁_not0)) h0_lt_1 hi_Y2 hj_Y3
  · -- Case B: X 2 <_i insert hj₁ (X 0)! Build X' = (X 0, X 1, insert hj₁ (X 2), X 3 \ {hj₁})!
    have hX2_lt_ins : I.val i (X.bundle 2) < I.val i (insert hj₁ (X.bundle 0)) := lt_of_not_ge hcaseA
    let X' := mkAlloc4 (X.bundle 0) (X.bundle 1) (insert hj₁ (X.bundle 2)) (X.bundle 3 \ {hj₁})
      (X.pairwise_disjoint (by decide : (0 : Fin 4) ≠ 1))
      (Finset.disjoint_insert_right.mpr ⟨hhj₁_not0, X.pairwise_disjoint (by decide : (0 : Fin 4) ≠ 2)⟩)
      ((X.pairwise_disjoint (by decide : (0 : Fin 4) ≠ 3)).mono_right Finset.sdiff_subset)
      (Finset.disjoint_insert_right.mpr ⟨hhj₁_not1, X.pairwise_disjoint (by decide : (1 : Fin 4) ≠ 2)⟩)
      ((X.pairwise_disjoint (by decide : (1 : Fin 4) ≠ 3)).mono_right Finset.sdiff_subset)
      (Finset.disjoint_insert_left.mpr ⟨by simp, (X.pairwise_disjoint (by decide : (2 : Fin 4) ≠ 3)).mono_right Finset.sdiff_subset⟩)
    have hX' : X'.IsComplete := mkAlloc4_isComplete (fun g => by
      by_cases hEq : g = hj₁
      · subst hEq; exact Or.inr (Or.inr (Or.inl (Finset.mem_insert_self g _)))
      · obtain ⟨r, hr⟩ := (X.isComplete_iff).mp hX g
        fin_cases r
        · exact Or.inl hr
        · exact Or.inr (Or.inl hr)
        · exact Or.inr (Or.inr (Or.inl (Finset.mem_insert_of_mem hr)))
        · exact Or.inr (Or.inr (Or.inr (Finset.mem_sdiff.mpr ⟨hr, by simp [hEq]⟩))))
    -- Agent j: EF2XFeas with BOTH 2 and 3!
    have hj_X'3_ef2x : EF2XFeas (I.val j) X' 3 := by
      intro s; fin_cases s
      · exact le_trans (bestKVal_succ_le (I.mono j hj) 1 _) (hjw1 ▸ hj_bst3 0)
      · exact le_trans (bestKVal_succ_le (I.mono j hj) 1 _) (hjw1 ▸ hj_bst3 1)
      · change bestKVal (I.val j) 2 (insert hj₁ (X.bundle 2)) ≤ I.val j (X.bundle 3 \ {hj₁})
        rw [bestKVal_two_insert_min (I.cancel j hj) hhj₁_not2 hgj hgj_min (le_of_lt hhj_lt_gj), ← hjw1]
        exact hj_bst3 2
      · exact bestKVal_le_val (I.mono j hj) 2 _
    have hj_X'2_ef2x : EF2XFeas (I.val j) X' 2 := fun s =>
      le_trans (hj_X'3_ef2x s) (le_of_lt (lt_of_lt_of_le hhj1_env (bestKVal_le_val (I.mono j hj) 1 _)))
    -- Agent i: EF2XFeas with 2 AND with argmax_i (X 0, X 1)!
    have hi_X'2_ef2x : EF2XFeas (I.val i) X' 2 := by
      have hsub2 : X.bundle 2 ⊆ insert hj₁ (X.bundle 2) := Finset.subset_insert _ _
      have hi_X'2_efx : EFXFeas (I.val i) X' 2 := by
        intro s; fin_cases s
        · exact le_trans (hi_2 0) (I.mono i hi hsub2)
        · exact le_trans (hi_2 1) (I.mono i hi hsub2)
        · exact bestKVal_le_val (I.mono i hi) 1 _
        · exact le_trans (bestKVal_mono_set (I.mono i hi) 1 Finset.sdiff_subset) (le_trans (hi_2 3) (I.mono i hi hsub2))
      exact hi_X'2_efx.toEF2XFeas (I.mono i hi)
    -- Show bestKVal i 1 (X 3 \ {hj₁}) ≤ val i (X 0)
    have hi_X'3_le_X0 : bestKVal (I.val i) 1 (X.bundle 3 \ {hj₁}) ≤ I.val i (X.bundle 0) := by
      rw [bestKVal_one_le_iff (I.mono i hi (Finset.empty_subset _))]
      intro x hx
      obtain ⟨hx3, hxne⟩ := Finset.mem_sdiff.mp hx
      have hne : x ≠ hj₁ := by simpa using hxne
      have hset : insert hj₁ ((X.bundle 3 \ {hj₁}) \ {x}) = X.bundle 3 \ {x} := by
        ext z; simp only [Finset.mem_insert, Finset.mem_sdiff, Finset.mem_singleton]
        constructor
        · rintro (rfl | ⟨⟨hz3, _⟩, hzx⟩)
          · exact ⟨hhj₁, Ne.symm hne⟩
          · exact ⟨hz3, hzx⟩
        · rintro ⟨hz3, hzx⟩
          by_cases hzh : z = hj₁
          · exact Or.inl hzh
          · exact Or.inr ⟨⟨hz3, hzh⟩, hzx⟩
      have hlt : I.val i (insert hj₁ ((X.bundle 3 \ {hj₁}) \ {x})) < I.val i (insert hj₁ (X.bundle 0)) := by
        rw [hset]
        exact lt_of_le_of_lt (le_trans (le_bestKVal_one (I.val i) hx3) (hi_2 3)) hX2_lt_ins
      exact le_of_lt ((I.cancel i hi) _ _ hj₁ (by simp) hhj₁_not0 hlt)
    -- Show bestKVal i 2 (insert hj₁ (X 2)) ≤ max (X 0) (X 1) using SwapOptimal (hj₁ <_j gj ≤_j gi → hj₁ ≤_i gi)!
    have hhj_le_gi_i : I.val i {hj₁} ≤ I.val i {gi} :=
      swapOptimal_le_of_lt_right hopt hgi hhj₁ (lt_of_lt_of_le hhj_lt_gj (hgj_min gi hgi))
    have hi_X'2_w2 : bestKVal (I.val i) 2 (insert hj₁ (X.bundle 2)) ≤
        max (I.val i (X.bundle 0)) (I.val i (X.bundle 1)) := by
      rw [bestKVal_two_insert_min (I.cancel i hi) hhj₁_not2 hgi hgi_min hhj_le_gi_i]
      exact hi_le_max
    have hi_01_ef2x : EF2XFeas (I.val i) X' 0 ∨ EF2XFeas (I.val i) X' 1 := by
      by_cases h01i : I.val i (X.bundle 0) ≤ I.val i (X.bundle 1)
      · right; rw [max_eq_right h01i] at hi_X'2_w2
        intro s; fin_cases s
        · exact le_trans (bestKVal_le_val (I.mono i hi) 2 _) h01i
        · exact bestKVal_le_val (I.mono i hi) 2 _
        · exact hi_X'2_w2
        · exact le_trans (bestKVal_succ_le (I.mono i hi) 1 _) (le_trans hi_X'3_le_X0 h01i)
      · left; have h10i : I.val i (X.bundle 1) ≤ I.val i (X.bundle 0) := le_of_not_ge h01i
        rw [max_eq_left h10i] at hi_X'2_w2
        intro s; fin_cases s
        · exact bestKVal_le_val (I.mono i hi) 2 _
        · exact le_trans (bestKVal_le_val (I.mono i hi) 2 _) h10i
        · exact hi_X'2_w2
        · exact le_trans (bestKVal_succ_le (I.mono i hi) 1 _) hi_X'3_le_X0
    -- Now check agent 0!
    by_cases h0_ok : EFXFeas I.val₀ X' 0
    · left
      have h0_1' : EFXFeas I.val₀ X' 1 := fun s => le_trans (h0_ok s) h01
      refine ⟨X', I.lem_bipartite_ef2x hX' hi hj hij
        (h0_ok.toEF2XFeas I.mono₀) (h0_1'.toEF2XFeas I.mono₀)
        hi_X'2_ef2x hj_X'3_ef2x ?_ ⟨2, by decide, hj_X'2_ef2x⟩ (Or.inl hi_01_ef2x)⟩
      rcases hi_01_ef2x with h0 | h1
      · exact ⟨0, by decide, h0⟩
      · exact ⟨1, by decide, h1⟩
    · -- Agent 0 EFX-envies X' 2 → AgentAEnvies0!
      have h0_env2 : I.val₀ (X'.bundle 0) < bestKVal I.val₀ 1 (X'.bundle 2) := by
        unfold EFXFeas at h0_ok; push Not at h0_ok
        obtain ⟨s, hs⟩ := h0_ok
        fin_cases s
        · exact absurd (bestKVal_le_val I.mono₀ 1 _) (not_le_of_gt hs)
        · exact absurd (h0_0 1) (not_le_of_gt hs)
        · exact hs
        · exact absurd (le_trans (bestKVal_mono_set I.mono₀ 1 Finset.sdiff_subset) (h0_0 3)) (not_le_of_gt hs)
      have hj_lt0_X'3 : I.val j (X'.bundle 0) < bestKVal (I.val j) 1 (X'.bundle 3) := by
        change I.val j (X.bundle 0) < bestKVal (I.val j) 1 (X.bundle 3 \ {hj₁})
        rw [bestKVal_one_sdiff_min (I.cancel j hj) hX3_card hhj₁ hhj1_min]
        exact hj_0
      exact I.lem_agentAEnvies0 (X := X') hX' hj hpos h0_lt_1
        (hj_X'3_ef2x 2) (hjw1 ▸ hj_bst3 1) hj_lt0_X'3 h0_env2

/-- **Theorem `Perfect` (arXiv:2412.00254)**:
From any `Stage B2i` partition `X`, we achieve `DoneOrBetter (val₀ (X 0))`. -/
theorem thm_stageB2i_proceed [Fintype γ] {X : PartialAlloc (Fin 4) γ} {i j : Fin 4}
    (hB2i : I.InStageB2i X i j) :
    I.DoneOrBetter (I.val₀ (X.bundle 0)) := by
  have hB2 := hB2i.1
  obtain ⟨hi_0, hi_1, hj_0, hj_1, _, hj₁, hhj₁, hhj1_min, hhj1_env⟩ := hB2i.2
  have ⟨⟨_, hi, hj, _, _, _, _, _, _, _, _, _⟩, _⟩ := hB2
  -- X 2 is nonempty because val j (X 3 \ {hj₁}) < bestKVal j 1 (insert hj₁ (X 2))!
  have hX2_ne : (X.bundle 2).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, bestKVal_eq_empty_of_card_le (I.mono j hj) (by simp : (insert hj₁ (∅ : Finset γ)).card ≤ 1)] at hhj1_env
    exact not_le_of_gt hhj1_env (I.mono j hj (Finset.empty_subset _))
  have hX3_card : 2 ≤ (X.bundle 3).card := by
    have := card_ge_three_of_lt_bestKVal_two (I.mono i hi) hi_0; omega
  obtain ⟨gi, hgi, hgi_min⟩ := I.exists_least1 hi hX2_ne
  obtain ⟨gj, hgj, hgj_min⟩ := I.exists_least1 hj hX2_ne
  obtain ⟨hi₁, hhi₁, hi₂, hhi₂, hhi1_min, hhi2_min, _, _⟩ := I.exists_least2 hi hX3_card
  by_cases h1 : I.val i {gi} < I.val i {hi₂}
  · exact I.lem_derivingPerfect1 hB2 hi_0 hi_1 hj_0 hj_1 hgi hhi₁ hhi₂ hhi1_min hhi2_min h1
  · by_cases h3 : I.val j {hj₁} < I.val j {gj}
    · exact I.lem_derivingPerfect3 hB2i hgi hgi_min hgj hgj_min hhj₁ hhj1_min hhj1_env h3
    · exact I.lem_derivingPerfect2 hB2i hgi_min hgj hgj_min hhi₁ hhi₂ hhi1_min hhi2_min
        hhj₁ hhj1_min hhj1_env (le_of_not_gt h1) (le_of_not_gt h3)

/-! #### Section 4.4b: Stage B2ii (`solve perfect`) & Master Theorem for 4 Agents `EF2X0` -/

/-- **Lemma `ToGoodPart8` (arXiv:2412.00254)**. -/
lemma lem_toGoodPart8 [Fintype γ] {X : PartialAlloc (Fin 4) γ}
    {i j : Fin 4} (hi : i ≠ 0) (hj : j ≠ 0) (hij : i ≠ j)
    (hpos : I.val₀ ∅ < I.val₀ (X.bundle 0))
    (h0_lt_1 : I.val₀ (X.bundle 0) < I.val₀ (X.bundle 1))
    (hj_3 : EFXFeas (I.val j) X 3)
    (hopt : SwapOptimal (I.val i) (I.val j) (X.bundle 2) (X.bundle 3))
    (hi_0 : I.val i (X.bundle 0) < bestKVal (I.val i) 2 (X.bundle 2))
    (hi_1 : I.val i (X.bundle 1) < bestKVal (I.val i) 2 (X.bundle 2))
    (hi_3 : I.val i (X.bundle 3) < bestKVal (I.val i) 2 (X.bundle 2))
    (hj_0 : I.val j (X.bundle 0) < bestKVal (I.val j) 1 (X.bundle 3))
    (hj_1 : I.val j (X.bundle 1) < bestKVal (I.val j) 1 (X.bundle 3)) :
    I.DoneOrBetter (I.val₀ (X.bundle 0)) := by
  have hX2_card : 2 ≤ (X.bundle 2).card := by
    have := card_ge_three_of_lt_bestKVal_two (I.mono i hi) hi_0; omega
  have hX3_ne : (X.bundle 3).Nonempty :=
    Finset.card_pos.mp (by have := card_ge_two_of_lt_bestKVal_one (I.mono j hj) hj_0; omega)
  obtain ⟨g₁, hg₁, g₂, hg₂, hg1_min, _, _, hgw2⟩ := I.exists_least2 hi hX2_card
  obtain ⟨h₁, hh₁, hh1_min⟩ := I.exists_least1 hj hX3_ne
  have hhw1 : bestKVal (I.val j) 1 (X.bundle 3) = I.val j (X.bundle 3 \ {h₁}) :=
    bestKVal_one_eq_of_min (I.cancel j hj) hh₁ hh1_min
  -- Strict `<` tie-breaking on `{g₁, h₁}` w.r.t. agent j so SwapOptimal applies cleanly!
  let xmin := if I.val j {h₁} < I.val j {g₁} then h₁ else g₁
  let xmax := if I.val j {h₁} < I.val j {g₁} then g₁ else h₁
  have hg1_ne_h1 : g₁ ≠ h₁ := fun hEq =>
    Finset.disjoint_left.mp (X.pairwise_disjoint (by decide : (2 : Fin 4) ≠ 3)) hg₁ (hEq ▸ hh₁)
  have hminmax_ne : xmin ≠ xmax := by
    dsimp only [xmin, xmax]; split_ifs; exact Ne.symm hg1_ne_h1; exact hg1_ne_h1
  have hxmin_le_xmax_j : I.val j {xmin} ≤ I.val j {xmax} := by
    dsimp only [xmin, xmax]; split_ifs with hlt; exact le_of_lt hlt; exact le_of_not_gt hlt
  have hh1_le_xmax_j : I.val j {h₁} ≤ I.val j {xmax} := by
    dsimp only [xmax]; split_ifs with hlt; exact le_of_lt hlt; exact le_rfl
  have hxmin_not0 : xmin ∉ X.bundle 0 := by
    dsimp only [xmin]; split_ifs
    · exact Finset.disjoint_right.mp (X.pairwise_disjoint (by decide : (0 : Fin 4) ≠ 3)) hh₁
    · exact Finset.disjoint_right.mp (X.pairwise_disjoint (by decide : (0 : Fin 4) ≠ 2)) hg₁
  have hxmin_not1 : xmin ∉ X.bundle 1 := by
    dsimp only [xmin]; split_ifs
    · exact Finset.disjoint_right.mp (X.pairwise_disjoint (by decide : (1 : Fin 4) ≠ 3)) hh₁
    · exact Finset.disjoint_right.mp (X.pairwise_disjoint (by decide : (1 : Fin 4) ≠ 2)) hg₁
  have hxmax_not0 : xmax ∉ X.bundle 0 := by
    dsimp only [xmax]; split_ifs
    · exact Finset.disjoint_right.mp (X.pairwise_disjoint (by decide : (0 : Fin 4) ≠ 2)) hg₁
    · exact Finset.disjoint_right.mp (X.pairwise_disjoint (by decide : (0 : Fin 4) ≠ 3)) hh₁
  have hxmax_not1 : xmax ∉ X.bundle 1 := by
    dsimp only [xmax]; split_ifs
    · exact Finset.disjoint_right.mp (X.pairwise_disjoint (by decide : (1 : Fin 4) ≠ 2)) hg₁
    · exact Finset.disjoint_right.mp (X.pairwise_disjoint (by decide : (1 : Fin 4) ≠ 3)) hh₁
  have hxmin_notX2' : xmin ∉ X.bundle 2 \ {g₁} := by
    dsimp only [xmin]; split_ifs
    · intro hm; exact Finset.disjoint_left.mp (X.pairwise_disjoint (by decide : (2 : Fin 4) ≠ 3)) (Finset.mem_sdiff.mp hm).1 hh₁
    · simp
  have hxmax_notX2' : xmax ∉ X.bundle 2 \ {g₁} := by
    dsimp only [xmax]; split_ifs
    · simp
    · intro hm; exact Finset.disjoint_left.mp (X.pairwise_disjoint (by decide : (2 : Fin 4) ≠ 3)) (Finset.mem_sdiff.mp hm).1 hh₁
  have hxmin_notX3' : xmin ∉ X.bundle 3 \ {h₁} := by
    dsimp only [xmin]; split_ifs
    · simp
    · intro hm; exact Finset.disjoint_left.mp (X.pairwise_disjoint (by decide : (2 : Fin 4) ≠ 3)) hg₁ (Finset.mem_sdiff.mp hm).1
  have hxmax_notX3' : xmax ∉ X.bundle 3 \ {h₁} := by
    dsimp only [xmax]; split_ifs
    · intro hm; exact Finset.disjoint_left.mp (X.pairwise_disjoint (by decide : (2 : Fin 4) ≠ 3)) hg₁ (Finset.mem_sdiff.mp hm).1
    · simp
  let Y2 := X.bundle 2 \ {g₁}
  let Y3 := insert xmax (X.bundle 3 \ {h₁})
  let Y := mkAlloc4 (insert xmin (X.bundle 0)) (X.bundle 1) Y2 Y3
    (Finset.disjoint_insert_left.mpr ⟨hxmin_not1, X.pairwise_disjoint (by decide : (0 : Fin 4) ≠ 1)⟩)
    (Finset.disjoint_insert_left.mpr ⟨hxmin_notX2', (X.pairwise_disjoint (by decide : (0 : Fin 4) ≠ 2)).mono_right Finset.sdiff_subset⟩)
    (Finset.disjoint_insert_left.mpr ⟨by simp [Y3, hminmax_ne, hxmin_notX3'],
      Finset.disjoint_insert_right.mpr ⟨hxmax_not0, (X.pairwise_disjoint (by decide : (0 : Fin 4) ≠ 3)).mono_right Finset.sdiff_subset⟩⟩)
    ((X.pairwise_disjoint (by decide : (1 : Fin 4) ≠ 2)).mono_right Finset.sdiff_subset)
    (Finset.disjoint_insert_right.mpr ⟨hxmax_not1, (X.pairwise_disjoint (by decide : (1 : Fin 4) ≠ 3)).mono_right Finset.sdiff_subset⟩)
    (Finset.disjoint_insert_right.mpr ⟨hxmax_notX2',
      ((X.pairwise_disjoint (by decide : (2 : Fin 4) ≠ 3)).mono_left Finset.sdiff_subset).mono_right Finset.sdiff_subset⟩)
  -- Show EFXFeas j Y 3!
  have hj_X3_le_Y3 : I.val j (X.bundle 3) ≤ I.val j Y3 := by
    have hS : X.bundle 3 = (X.bundle 3 \ {h₁}) ∪ {h₁} := by
      ext z; simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_singleton]
      constructor
      · intro hz; by_cases hEq : z = h₁; exact Or.inr hEq; exact Or.inl ⟨hz, hEq⟩
      · rintro (⟨hz, _⟩ | rfl); exact hz; exact hh₁
    have hT : Y3 = (X.bundle 3 \ {h₁}) ∪ {xmax} := by ext z; simp [Y3]
    rw [hT]; conv_lhs => rw [hS]
    exact (I.cancel j hj).union_le_union
      (Finset.disjoint_singleton_right.mpr (by simp))
      (Finset.disjoint_singleton_right.mpr (by simp))
      (Finset.disjoint_singleton_right.mpr hxmax_notX3')
      le_rfl hh1_le_xmax_j
  have hj_Y3 : EFXFeas (I.val j) Y 3 := by
    intro s; fin_cases s
    · refine le_trans (bestKVal_le_val (I.mono j hj) 1 _) ?_
      change I.val j (insert xmin (X.bundle 0)) ≤ I.val j (insert xmax (X.bundle 3 \ {h₁}))
      rw [show insert xmin (X.bundle 0) = X.bundle 0 ∪ {xmin} by ext z; simp,
          show insert xmax (X.bundle 3 \ {h₁}) = (X.bundle 3 \ {h₁}) ∪ {xmax} by ext z; simp]
      exact (I.cancel j hj).union_le_union
        (Finset.disjoint_singleton_right.mpr hxmin_not0)
        (Finset.disjoint_singleton_right.mpr hxmin_notX3')
        (Finset.disjoint_singleton_right.mpr hxmax_notX3')
        (hhw1 ▸ le_of_lt hj_0) hxmin_le_xmax_j
    · exact le_trans (bestKVal_le_val (I.mono j hj) 1 _)
        (le_trans (le_of_lt hj_1) (le_trans (bestKVal_le_val (I.mono j hj) 1 _) hj_X3_le_Y3))
    · exact le_trans (bestKVal_le_val (I.mono j hj) 1 _)
        (le_trans (le_bestKVal_one (I.val j) hg₁) (le_trans (hj_3 2) hj_X3_le_Y3))
    · exact bestKVal_le_val (I.mono j hj) 1 _
  -- Show EFXFeas i Y 2!
  have hsub_g : X.bundle 2 \ {g₁, g₂} ⊆ Y2 :=
    Finset.sdiff_subset_sdiff Finset.Subset.rfl (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self _ _))
  have hg2_not0 : g₂ ∉ X.bundle 0 :=
    Finset.disjoint_right.mp (X.pairwise_disjoint (by decide : (0 : Fin 4) ≠ 2)) (Finset.mem_sdiff.mp hg₂).1
  have hg2_not3 : g₂ ∉ X.bundle 3 :=
    Finset.disjoint_right.mp (X.pairwise_disjoint (by decide : (3 : Fin 4) ≠ 2)) (Finset.mem_sdiff.mp hg₂).1
  have hi_Y2 : EFXFeas (I.val i) Y 2 := by
    by_cases hltj : I.val j {h₁} < I.val j {g₁}
    · have hxmin_eq : xmin = h₁ := by simp only [xmin, hltj, ↓reduceIte]
      have hxmax_eq : xmax = g₁ := by simp only [xmax, hltj, ↓reduceIte]
      have hh1_le_g1_i : I.val i {h₁} ≤ I.val i {g₁} :=
        swapOptimal_le_of_lt_right hopt hg₁ hh₁ hltj
      intro s; fin_cases s
      · refine le_trans (bestKVal_le_val (I.mono i hi) 1 _) ?_
        change I.val i (insert xmin (X.bundle 0)) ≤ I.val i (X.bundle 2 \ {g₁})
        rw [hxmin_eq]
        exact insert_le_sdiff_of_le_sdiff_pair (I.cancel i hi) hg₂
          (Finset.disjoint_right.mp (X.pairwise_disjoint (by decide : (0 : Fin 4) ≠ 3)) hh₁) hg2_not0
          (hgw2 ▸ le_of_lt hi_0) (le_trans hh1_le_g1_i (hg1_min g₂ (Finset.mem_sdiff.mp hg₂).1))
      · exact le_trans (bestKVal_le_val (I.mono i hi) 1 _)
          (le_trans (le_of_lt hi_1) (le_trans (le_of_eq hgw2) (I.mono i hi hsub_g)))
      · exact bestKVal_le_val (I.mono i hi) 1 _
      · refine le_trans (bestKVal_le_val (I.mono i hi) 1 _) ?_
        change I.val i (insert xmax (X.bundle 3 \ {h₁})) ≤ I.val i (X.bundle 2 \ {g₁})
        rw [hxmax_eq]
        have hsub3 : insert g₁ (X.bundle 3 \ {h₁}) ⊆ insert g₁ (X.bundle 3) :=
          Finset.insert_subset_insert g₁ Finset.sdiff_subset
        exact le_trans (I.mono i hi hsub3)
          (insert_le_sdiff_of_le_sdiff_pair (I.cancel i hi) hg₂
            (Finset.disjoint_right.mp (X.pairwise_disjoint (by decide : (3 : Fin 4) ≠ 2)) hg₁) hg2_not3
            (hgw2 ▸ le_of_lt hi_3) (hg1_min g₂ (Finset.mem_sdiff.mp hg₂).1))
    · have hxmin_eq : xmin = g₁ := by simp only [xmin, hltj, ↓reduceIte]
      have hxmax_eq : xmax = h₁ := by simp only [xmax, hltj, ↓reduceIte]
      intro s; fin_cases s
      · refine le_trans (bestKVal_le_val (I.mono i hi) 1 _) ?_
        change I.val i (insert xmin (X.bundle 0)) ≤ I.val i (X.bundle 2 \ {g₁})
        rw [hxmin_eq]
        exact insert_le_sdiff_of_le_sdiff_pair (I.cancel i hi) hg₂
          (Finset.disjoint_right.mp (X.pairwise_disjoint (by decide : (0 : Fin 4) ≠ 2)) hg₁) hg2_not0
          (hgw2 ▸ le_of_lt hi_0) (hg1_min g₂ (Finset.mem_sdiff.mp hg₂).1)
      · exact le_trans (bestKVal_le_val (I.mono i hi) 1 _)
          (le_trans (le_of_lt hi_1) (le_trans (le_of_eq hgw2) (I.mono i hi hsub_g)))
      · exact bestKVal_le_val (I.mono i hi) 1 _
      · refine le_trans (bestKVal_le_val (I.mono i hi) 1 _) ?_
        change I.val i (insert xmax (X.bundle 3 \ {h₁})) ≤ I.val i (X.bundle 2 \ {g₁})
        rw [hxmax_eq, Finset.insert_sdiff_self_of_mem hh₁]
        exact le_trans (le_of_lt hi_3) (le_trans (le_of_eq hgw2) (I.mono i hi hsub_g))
  exact I.lem_toGoodPart_step (Y := Y) (A0 := X.bundle 0) hi hj hij hpos
    (I.ssubset_lt₀ (Finset.ssubset_insert hxmin_not0)) h0_lt_1 hi_Y2 hj_Y3

/-- **Lemma `Cases` (arXiv:2412.00254)**:
If `X` is in `Stage B2ii` and at least one of `{0, 1}` is `EF2XFeas` for `i` or `j`, then
`DoneOrBetter (val₀ (X 0))`. -/
lemma lem_cases_B2ii [Fintype γ] {X : PartialAlloc (Fin 4) γ} {i j : Fin 4}
    (hB2ii : I.InStageB2ii X i j)
    (h01_cov : (EF2XFeas (I.val i) X 0 ∨ EF2XFeas (I.val i) X 1) ∨
               (EF2XFeas (I.val j) X 0 ∨ EF2XFeas (I.val j) X 1)) :
    I.DoneOrBetter (I.val₀ (X.bundle 0)) := by
  obtain ⟨⟨⟨hX, hi, hj, hij, hpos, h01, h0_0, h0_1, hi_2, hj_bst3, hj_lt0, hj_lt1⟩, hopt⟩,
    hi_lt0, hi_lt1⟩ := hB2ii
  have h0_lt_1 : I.val₀ (X.bundle 0) < I.val₀ (X.bundle 1) := by
    refine lt_of_le_of_ne h01 (I.ne_of_val₀_ne fun hEq => ?_)
    obtain ⟨x, hx⟩ := I.nonempty_of_empty_lt₀ hpos
    exact Finset.disjoint_left.mp (X.pairwise_disjoint (by decide : (0 : Fin 4) ≠ 1)) hx (hEq ▸ hx)
  by_cases hi_2nd : ∃ r : Fin 4, r ≠ 2 ∧ EF2XFeas (I.val i) X r
  · by_cases hj_2nd : ∃ s : Fin 4, s ≠ 3 ∧ EF2XFeas (I.val j) X s
    · left
      exact ⟨X, I.lem_bipartite_ef2x hX hi hj hij
        (h0_0.toEF2XFeas I.mono₀) (h0_1.toEF2XFeas I.mono₀)
        (hi_2.toEF2XFeas (I.mono i hi)) ((hj_bst3.toEFXFeas (I.mono j hj)).toEF2XFeas (I.mono j hj))
        hi_2nd hj_2nd h01_cov⟩
    · -- Bundle 3 is the ONLY EF2XFeas bundle for j! Swap slots 2 ↔ 3 and agents i ↔ j, apply ToGoodPart8!
      push Not at hj_2nd
      obtain ⟨bj, hbj⟩ := exists_EF2XBest (I.val j) X
      have hbj3 : bj = 3 := by
        by_contra hne
        exact hj_2nd bj hne (hbj.toEF2XFeas (I.mono j hj))
      subst hbj3
      let σ : Equiv.Perm (Fin 4) := Equiv.swap 2 3
      let Z := X.permute σ
      have hres := I.lem_toGoodPart8 (X := Z) hj hi (Ne.symm hij)
        (by simpa only [Z, bundle_permute_eq, σ, swap23_0] using hpos)
        (by simpa only [Z, bundle_permute_eq, σ, swap23_0, swap23_1] using h0_lt_1)
        ((EFXFeas_permute σ).mpr (by simpa only [σ, swap23_3] using hi_2))
        (by simpa only [Z, bundle_permute_eq, σ, swap23_2, swap23_3] using swapOptimal_symm hopt)
        (by simpa only [Z, bundle_permute_eq, σ, swap23_0, swap23_2] using
          lt_of_not_ge (fun hle => hj_2nd 0 (by decide) (hbj.ef2xFeas_iff.mpr hle)))
        (by simpa only [Z, bundle_permute_eq, σ, swap23_1, swap23_2] using
          lt_of_not_ge (fun hle => hj_2nd 1 (by decide) (hbj.ef2xFeas_iff.mpr hle)))
        (by simpa only [Z, bundle_permute_eq, σ, swap23_2, swap23_3] using
          lt_of_not_ge (fun hle => hj_2nd 2 (by decide) (hbj.ef2xFeas_iff.mpr hle)))
        (by simpa only [Z, bundle_permute_eq, σ, swap23_0, swap23_3] using hi_lt0)
        (by simpa only [Z, bundle_permute_eq, σ, swap23_1, swap23_3] using hi_lt1)
      simpa only [Z, bundle_permute_eq, σ, swap23_0] using hres
  · -- Bundle 2 is the ONLY EF2XFeas bundle for i! Apply ToGoodPart8 directly!
    push Not at hi_2nd
    obtain ⟨bi, hbi⟩ := exists_EF2XBest (I.val i) X
    have hbi2 : bi = 2 := by
      by_contra hne
      exact hi_2nd bi hne (hbi.toEF2XFeas (I.mono i hi))
    subst hbi2
    exact I.lem_toGoodPart8 (X := X) hi hj hij hpos h0_lt_1
      (hj_bst3.toEFXFeas (I.mono j hj)) hopt
      (lt_of_not_ge (fun hle => hi_2nd 0 (by decide) (hbi.ef2xFeas_iff.mpr hle)))
      (lt_of_not_ge (fun hle => hi_2nd 1 (by decide) (hbi.ef2xFeas_iff.mpr hle)))
      (lt_of_not_ge (fun hle => hi_2nd 3 (by decide) (hbi.ef2xFeas_iff.mpr hle)))
      hj_lt0 hj_lt1

/-- **Lemma `Casei` (arXiv:2412.00254)**:
`Stage B2ii`, Case 1: neither `0` nor `1` is `EF2XFeas` for `i, j`, and `3` is `EF2XBest` for both `i, j`. -/
lemma lem_casei_B2ii [Fintype γ] {X : PartialAlloc (Fin 4) γ} {i j : Fin 4}
    (hB2ii : I.InStageB2ii X i j)
    (hni0 : ¬ EF2XFeas (I.val i) X 0) (hni1 : ¬ EF2XFeas (I.val i) X 1)
    (hnj0 : ¬ EF2XFeas (I.val j) X 0) (hnj1 : ¬ EF2XFeas (I.val j) X 1)
    (hi_bst2 : EF2XBest (I.val i) X 3) (hj_bst2 : EF2XBest (I.val j) X 3) :
    I.DoneOrBetter (I.val₀ (X.bundle 0)) := by
  have hB2 := hB2ii.1
  have ⟨⟨_, hi, hj, hij, hpos, h01, _, _, hi_2, hj_bst3, _, _⟩, hopt⟩ := hB2
  obtain ⟨hi_lt0_1, _⟩ := hB2ii.2
  have h0_lt_1 : I.val₀ (X.bundle 0) < I.val₀ (X.bundle 1) := by
    refine lt_of_le_of_ne h01 (I.ne_of_val₀_ne fun hEq => ?_)
    obtain ⟨x, hx⟩ := I.nonempty_of_empty_lt₀ hpos
    exact Finset.disjoint_left.mp (X.pairwise_disjoint (by decide : (0 : Fin 4) ≠ 1)) hx (hEq ▸ hx)
  have hi_0 : I.val i (X.bundle 0) < bestKVal (I.val i) 2 (X.bundle 3) :=
    lt_of_not_ge (fun hle => hni0 (hi_bst2.ef2xFeas_iff.mpr hle))
  have hi_1 : I.val i (X.bundle 1) < bestKVal (I.val i) 2 (X.bundle 3) :=
    lt_of_not_ge (fun hle => hni1 (hi_bst2.ef2xFeas_iff.mpr hle))
  have hj_0 : I.val j (X.bundle 0) < bestKVal (I.val j) 2 (X.bundle 3) :=
    lt_of_not_ge (fun hle => hnj0 (hj_bst2.ef2xFeas_iff.mpr hle))
  have hj_1 : I.val j (X.bundle 1) < bestKVal (I.val j) 2 (X.bundle 3) :=
    lt_of_not_ge (fun hle => hnj1 (hj_bst2.ef2xFeas_iff.mpr hle))
  have hX2_card : 2 ≤ (X.bundle 2).card := card_ge_two_of_lt_bestKVal_one (I.mono i hi) hi_lt0_1
  have hX3_card : 2 ≤ (X.bundle 3).card := by
    have := card_ge_three_of_lt_bestKVal_two (I.mono i hi) hi_0; omega
  have hX2_ne : (X.bundle 2).Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨gi, hgi, hgi_min⟩ := I.exists_least1 hi hX2_ne
  obtain ⟨gj, hgj, hgj_min⟩ := I.exists_least1 hj hX2_ne
  obtain ⟨hi₁, hhi₁, hi₂, hhi₂, hhi1_min, hhi2_min, _, hiw2⟩ := I.exists_least2 hi hX3_card
  obtain ⟨hj₁, hhj₁, hj₂, hhj₂, hhj1_min, _, hjw1, hjw2⟩ := I.exists_least2 hj hX3_card
  -- Subcase A: gi <_i hi₂ → DerivingPerfect1!
  by_cases hsubA : I.val i {gi} < I.val i {hi₂}
  · exact I.lem_derivingPerfect1 hB2 hi_0 hi_1 hj_0 hj_1 hgi hhi₁ hhi₂ hhi1_min hhi2_min hsubA
  · have hgi_not0 : gi ∉ X.bundle 0 :=
      Finset.disjoint_right.mp (X.pairwise_disjoint (by decide : (0 : Fin 4) ≠ 2)) hgi
    have hgi_not1 : gi ∉ X.bundle 1 :=
      Finset.disjoint_right.mp (X.pairwise_disjoint (by decide : (1 : Fin 4) ≠ 2)) hgi
    have hgi_not3 : gi ∉ X.bundle 3 :=
      Finset.disjoint_right.mp (X.pairwise_disjoint (by decide : (3 : Fin 4) ≠ 2)) hgi
    have hhj₁_not0 : hj₁ ∉ X.bundle 0 :=
      Finset.disjoint_right.mp (X.pairwise_disjoint (by decide : (0 : Fin 4) ≠ 3)) hhj₁
    have hhj₁_not1 : hj₁ ∉ X.bundle 1 :=
      Finset.disjoint_right.mp (X.pairwise_disjoint (by decide : (1 : Fin 4) ≠ 3)) hhj₁
    have hhj₁_not2 : hj₁ ∉ X.bundle 2 :=
      Finset.disjoint_right.mp (X.pairwise_disjoint (by decide : (2 : Fin 4) ≠ 3)) hhj₁
    have hi_ins_gi : I.val i (insert gi (X.bundle 0)) ≤ I.val i (X.bundle 2) := by
      have h1 : insert gi (X.bundle 0) = X.bundle 0 ∪ {gi} := by ext z; simp
      have h2 : X.bundle 2 = (X.bundle 2 \ {gi}) ∪ {gi} := by
        ext z; simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_singleton]
        constructor
        · intro hz; by_cases hEq : z = gi; exact Or.inr hEq; exact Or.inl ⟨hz, hEq⟩
        · rintro (⟨hz, _⟩ | rfl); exact hz; exact hgi
      rw [h1]; conv_rhs => rw [h2]
      exact (I.cancel i hi).union_le_union
        (Finset.disjoint_singleton_right.mpr hgi_not0)
        (Finset.disjoint_singleton_right.mpr (by simp))
        (Finset.disjoint_singleton_right.mpr (by simp))
        (bestKVal_one_eq_of_min (I.cancel i hi) hgi hgi_min ▸ le_of_lt hi_lt0_1) le_rfl
    have hj_ins_hj1 : I.val j (insert hj₁ (X.bundle 0)) ≤ I.val j (X.bundle 3 \ {hj₁}) :=
      insert_le_sdiff_of_le_sdiff_pair (I.cancel j hj) hhj₂ hhj₁_not0
        (Finset.disjoint_right.mp (X.pairwise_disjoint (by decide : (0 : Fin 4) ≠ 3)) (Finset.mem_sdiff.mp hhj₂).1)
        (hjw2 ▸ le_of_lt hj_0) (hhj1_min hj₂ (Finset.mem_sdiff.mp hhj₂).1)
    -- Subcase B: hj₁ ≤_i gi → move hj₁ from X 3 to X 0!
    by_cases hsubB : I.val i {hj₁} ≤ I.val i {gi}
    · let Y := mkAlloc4 (insert hj₁ (X.bundle 0)) (X.bundle 1) (X.bundle 2) (X.bundle 3 \ {hj₁})
        (Finset.disjoint_insert_left.mpr ⟨hhj₁_not1, X.pairwise_disjoint (by decide : (0 : Fin 4) ≠ 1)⟩)
        (Finset.disjoint_insert_left.mpr ⟨hhj₁_not2, X.pairwise_disjoint (by decide : (0 : Fin 4) ≠ 2)⟩)
        (Finset.disjoint_insert_left.mpr ⟨by simp, (X.pairwise_disjoint (by decide : (0 : Fin 4) ≠ 3)).mono_right Finset.sdiff_subset⟩)
        (X.pairwise_disjoint (by decide : (1 : Fin 4) ≠ 2))
        ((X.pairwise_disjoint (by decide : (1 : Fin 4) ≠ 3)).mono_right Finset.sdiff_subset)
        ((X.pairwise_disjoint (by decide : (2 : Fin 4) ≠ 3)).mono_right Finset.sdiff_subset)
      have hj_Y3 : EFXFeas (I.val j) Y 3 := by
        intro s; fin_cases s
        · exact le_trans (bestKVal_le_val (I.mono j hj) 1 _) hj_ins_hj1
        · change bestKVal (I.val j) 1 (X.bundle 1) ≤ I.val j (X.bundle 3 \ {hj₁})
          rw [← hjw1]; exact hj_bst3 1
        · change bestKVal (I.val j) 1 (X.bundle 2) ≤ I.val j (X.bundle 3 \ {hj₁})
          rw [← hjw1]; exact hj_bst3 2
        · exact bestKVal_le_val (I.mono j hj) 1 _
      have hi_Y2 : EFXFeas (I.val i) Y 2 := by
        intro s; fin_cases s
        · exact le_trans (bestKVal_le_val (I.mono i hi) 1 _)
            (le_trans (insert_le_insert_of_singleton_le (I.cancel i hi) hhj₁_not0 hgi_not0 hsubB) hi_ins_gi)
        · exact hi_2 1
        · exact bestKVal_le_val (I.mono i hi) 1 _
        · exact le_trans (bestKVal_mono_set (I.mono i hi) 1 Finset.sdiff_subset) (hi_2 3)
      exact I.lem_toGoodPart_step (Y := Y) (A0 := X.bundle 0) hi hj hij hpos
        (I.ssubset_lt₀ (Finset.ssubset_insert hhj₁_not0)) h0_lt_1 hi_Y2 hj_Y3
    · -- Subcase C: hi₂ ≤_i gi <_i hj₁!
      have hhi2_le_gi : I.val i {hi₂} ≤ I.val i {gi} := le_of_not_gt hsubA
      have hgi_lt_hj1 : I.val i {gi} < I.val i {hj₁} := lt_of_not_ge hsubB
      have hgi_le_hj1_j : I.val j {gi} ≤ I.val j {hj₁} :=
        swapOptimal_le_of_lt_left hopt hgi hhj₁ hgi_lt_hj1
      let X2' := insert hj₁ (X.bundle 2 \ {gi})
      let X3' := X.bundle 3 \ {hj₁}
      have hX2'_ge_i : I.val i (X.bundle 2) ≤ I.val i X2' :=
        singleCancelable_insert_sdiff_singleton_le (I.cancel i hi) hgi hhj₁_not2 (le_of_lt hgi_lt_hj1)
      let Xp := mkAlloc4 (insert gi (X.bundle 0)) (X.bundle 1) X2' X3'
        (Finset.disjoint_insert_left.mpr ⟨hgi_not1, X.pairwise_disjoint (by decide : (0 : Fin 4) ≠ 1)⟩)
        (Finset.disjoint_insert_left.mpr ⟨by simp [X2', show gi ≠ hj₁ from fun h => hgi_not3 (h ▸ hhj₁)],
          Finset.disjoint_insert_right.mpr ⟨hhj₁_not0, (X.pairwise_disjoint (by decide : (0 : Fin 4) ≠ 2)).mono_right Finset.sdiff_subset⟩⟩)
        (Finset.disjoint_insert_left.mpr ⟨fun hm => hgi_not3 (Finset.mem_sdiff.mp hm).1,
          (X.pairwise_disjoint (by decide : (0 : Fin 4) ≠ 3)).mono_right Finset.sdiff_subset⟩)
        (Finset.disjoint_insert_right.mpr ⟨hhj₁_not1, (X.pairwise_disjoint (by decide : (1 : Fin 4) ≠ 2)).mono_right Finset.sdiff_subset⟩)
        ((X.pairwise_disjoint (by decide : (1 : Fin 4) ≠ 3)).mono_right Finset.sdiff_subset)
        (Finset.disjoint_insert_left.mpr ⟨by simp [X3'],
          ((X.pairwise_disjoint (by decide : (2 : Fin 4) ≠ 3)).mono_left Finset.sdiff_subset).mono_right Finset.sdiff_subset⟩)
      have hi_Xp2 : EFXFeas (I.val i) Xp 2 := by
        intro s; fin_cases s
        · exact le_trans (bestKVal_le_val (I.mono i hi) 1 _) (le_trans hi_ins_gi hX2'_ge_i)
        · exact le_trans (hi_2 1) hX2'_ge_i
        · exact bestKVal_le_val (I.mono i hi) 1 _
        · exact le_trans (bestKVal_mono_set (I.mono i hi) 1 Finset.sdiff_subset) (le_trans (hi_2 3) hX2'_ge_i)
      by_cases hj_Xp3_ok : bestKVal (I.val j) 1 X2' ≤ I.val j X3'
      · have hj_Xp3 : EFXFeas (I.val j) Xp 3 := by
          intro s; fin_cases s
          · exact le_trans (bestKVal_le_val (I.mono j hj) 1 _)
              (le_trans (insert_le_insert_of_singleton_le (I.cancel j hj) hgi_not0 hhj₁_not0 hgi_le_hj1_j) hj_ins_hj1)
          · change bestKVal (I.val j) 1 (X.bundle 1) ≤ I.val j (X.bundle 3 \ {hj₁})
            rw [← hjw1]; exact hj_bst3 1
          · exact hj_Xp3_ok
          · exact bestKVal_le_val (I.mono j hj) 1 _
        exact I.lem_toGoodPart_step (Y := Xp) (A0 := X.bundle 0) hi hj hij hpos
          (I.ssubset_lt₀ (Finset.ssubset_insert hgi_not0)) h0_lt_1 hi_Xp2 hj_Xp3
      · -- X 3 \ {hj₁} <_j bestKVal j 1 X2'! Derive bestKVal j 2 (X 3) < bestKVal j 2 X2'!
        have hj_env_X2' : I.val j (X.bundle 3 \ {hj₁}) < bestKVal (I.val j) 1 X2' := lt_of_not_ge hj_Xp3_ok
        have hX2'_card : 2 ≤ X2'.card := by
          have := Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr hgi)
          have hni : hj₁ ∉ X.bundle 2 \ {gi} := fun hm => hhj₁_not2 (Finset.mem_sdiff.mp hm).1
          rw [Finset.card_insert_of_notMem hni, this, Finset.card_singleton]; omega
        obtain ⟨gp₁, hgp₁, gp₂, hgp₂, _, hgp2_min, hgpw1, hgpw2⟩ := I.exists_least2 hj hX2'_card
        have hgp1_ne_hj1 : gp₁ ≠ hj₁ := by
          intro hEq; subst hEq
          have hsdiff_eq : X2' \ {gp₁} = X.bundle 2 \ {gi} := by
            ext z; simp only [X2', Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨rfl | hz, hne⟩; exact absurd rfl hne; exact hz
            · intro hz; exact ⟨Or.inr hz, fun h => hhj₁_not2 (h ▸ hz.1)⟩
          have hle1 : I.val j (X2' \ {gp₁}) ≤ I.val j (X.bundle 3 \ {gp₁}) := by
            rw [hsdiff_eq, ← hjw1]
            exact le_trans (le_bestKVal_one (I.val j) hgi) (hj_bst3 2)
          exact not_lt_of_ge hle1 (hgpw1 ▸ hj_env_X2')
        have hgp2_le_hj1 : I.val j {gp₂} ≤ I.val j {hj₁} :=
          hgp2_min hj₁ (Finset.mem_sdiff.mpr ⟨Finset.mem_insert_self _ _, fun h => hgp1_ne_hj1 (Finset.mem_singleton.mp h).symm⟩)
        have hgp2_le_hj2 : I.val j {gp₂} ≤ I.val j {hj₂} :=
          le_trans hgp2_le_hj1 (hhj1_min hj₂ (Finset.mem_sdiff.mp hhj₂).1)
        -- Cancel gp₂ to get bestKVal j 2 (X 3) < bestKVal j 2 X2'!
        have hj_w2_lt_X2' : bestKVal (I.val j) 2 (X.bundle 3) < bestKVal (I.val j) 2 X2' := by
          rw [hjw2, hgpw2]
          have hgp2_in : gp₂ ∈ X2' := (Finset.mem_sdiff.mp hgp₂).1
          have hgp12 : gp₁ ≠ gp₂ := fun h => (Finset.mem_sdiff.mp hgp₂).2 (by simp [h])
          have hgp2_not_X3s : gp₂ ∉ X.bundle 3 \ {hj₁, hj₂} := by
            intro hm
            rcases Finset.mem_insert.mp hgp2_in with rfl | h2
            · exact (Finset.mem_sdiff.mp hm).2 (Finset.mem_insert_self _ _)
            · exact Finset.disjoint_left.mp (X.pairwise_disjoint (by decide : (2 : Fin 4) ≠ 3))
                (Finset.mem_sdiff.mp h2).1 (Finset.mem_sdiff.mp hm).1
          have hX3_eq : X.bundle 3 \ {hj₁} = insert hj₂ (X.bundle 3 \ {hj₁, hj₂}) := by
            ext z; simp only [Finset.mem_sdiff, Finset.mem_singleton, Finset.mem_insert]
            constructor
            · rintro ⟨hz3, hz1⟩
              by_cases hz2 : z = hj₂
              · exact Or.inl hz2
              · exact Or.inr ⟨hz3, fun h => by rcases h with h' | h'; exact hz1 h'; exact hz2 h'⟩
            · rintro (rfl | ⟨hz3, hz12⟩)
              · exact ⟨(Finset.mem_sdiff.mp hhj₂).1, fun h => (Finset.mem_sdiff.mp hhj₂).2 (by simp [h])⟩
              · exact ⟨hz3, fun h => hz12 (Or.inl h)⟩
          have hX2'_eq : X2' \ {gp₁} = insert gp₂ (X2' \ {gp₁, gp₂}) := by
            ext z; simp only [Finset.mem_sdiff, Finset.mem_singleton, Finset.mem_insert]
            constructor
            · rintro ⟨hz, hz1⟩
              by_cases hz2 : z = gp₂
              · exact Or.inl hz2
              · exact Or.inr ⟨hz, fun h => by rcases h with h' | h'; exact hz1 h'; exact hz2 h'⟩
            · rintro (rfl | ⟨hz, hz12⟩)
              · exact ⟨hgp2_in, Ne.symm hgp12⟩
              · exact ⟨hz, fun h => hz12 (Or.inl h)⟩
          have hstep1 : I.val j (insert gp₂ (X.bundle 3 \ {hj₁, hj₂})) ≤ I.val j (X.bundle 3 \ {hj₁}) := by
            rw [hX3_eq]
            exact insert_le_insert_of_singleton_le (I.cancel j hj) hgp2_not_X3s (by simp) hgp2_le_hj2
          have hlt' : I.val j (insert gp₂ (X.bundle 3 \ {hj₁, hj₂})) < I.val j (insert gp₂ (X2' \ {gp₁, gp₂})) := by
            rw [← hX2'_eq, ← hgpw1]
            exact lt_of_le_of_lt hstep1 hj_env_X2'
          exact (I.cancel j hj) _ _ gp₂ hgp2_not_X3s (by simp) hlt'
        -- Now define Z = (X 0, X 1, (X 2 \ {gj}) ∪ {hi₁}, (X 3 \ {hi₁}) ∪ {gj}) and apply SeparateBest-2!
        have hhi₁_not0 : hi₁ ∉ X.bundle 0 :=
          Finset.disjoint_right.mp (X.pairwise_disjoint (by decide : (0 : Fin 4) ≠ 3)) hhi₁
        have hhi₁_not1 : hi₁ ∉ X.bundle 1 :=
          Finset.disjoint_right.mp (X.pairwise_disjoint (by decide : (1 : Fin 4) ≠ 3)) hhi₁
        have hhi₁_not2 : hi₁ ∉ X.bundle 2 :=
          Finset.disjoint_right.mp (X.pairwise_disjoint (by decide : (2 : Fin 4) ≠ 3)) hhi₁
        have hgj_not0 : gj ∉ X.bundle 0 :=
          Finset.disjoint_right.mp (X.pairwise_disjoint (by decide : (0 : Fin 4) ≠ 2)) hgj
        have hgj_not1 : gj ∉ X.bundle 1 :=
          Finset.disjoint_right.mp (X.pairwise_disjoint (by decide : (1 : Fin 4) ≠ 2)) hgj
        have hgj_not3 : gj ∉ X.bundle 3 :=
          Finset.disjoint_right.mp (X.pairwise_disjoint (by decide : (3 : Fin 4) ≠ 2)) hgj
        let Z2 := insert hi₁ (X.bundle 2 \ {gj})
        let Z3 := insert gj (X.bundle 3 \ {hi₁})
        let Z := mkAlloc4 (X.bundle 0) (X.bundle 1) Z2 Z3
          (X.pairwise_disjoint (by decide : (0 : Fin 4) ≠ 1))
          (Finset.disjoint_insert_right.mpr ⟨hhi₁_not0, (X.pairwise_disjoint (by decide : (0 : Fin 4) ≠ 2)).mono_right Finset.sdiff_subset⟩)
          (Finset.disjoint_insert_right.mpr ⟨hgj_not0, (X.pairwise_disjoint (by decide : (0 : Fin 4) ≠ 3)).mono_right Finset.sdiff_subset⟩)
          (Finset.disjoint_insert_right.mpr ⟨hhi₁_not1, (X.pairwise_disjoint (by decide : (1 : Fin 4) ≠ 2)).mono_right Finset.sdiff_subset⟩)
          (Finset.disjoint_insert_right.mpr ⟨hgj_not1, (X.pairwise_disjoint (by decide : (1 : Fin 4) ≠ 3)).mono_right Finset.sdiff_subset⟩)
          (Finset.disjoint_insert_left.mpr ⟨by simp [Z3, show hi₁ ≠ gj from fun h => hgj_not3 (h ▸ hhi₁)],
            Finset.disjoint_insert_right.mpr ⟨by simp,
              ((X.pairwise_disjoint (by decide : (2 : Fin 4) ≠ 3)).mono_left Finset.sdiff_subset).mono_right Finset.sdiff_subset⟩⟩)
        -- Step 1: bestKVal j 2 X2' ≤ bestKVal j 2 Z2 (via two applications of bestKVal_swap_le)!
        have hj_X2'_le_Z2 : bestKVal (I.val j) 2 X2' ≤ bestKVal (I.val j) 2 Z2 := by
          let M := insert hi₁ (X.bundle 2 \ {gi})
          have hstep1 : bestKVal (I.val j) 2 X2' ≤ bestKVal (I.val j) 2 M := by
            have herase : X2'.erase hj₁ = X.bundle 2 \ {gi} := by
              ext z; simp only [X2', Finset.mem_erase, Finset.mem_insert, Finset.mem_sdiff, Finset.mem_singleton]
              constructor
              · rintro ⟨hne, rfl | hz⟩; exact absurd rfl hne; exact hz
              · intro hz; exact ⟨fun h => hhj₁_not2 (h ▸ hz.1), Or.inr hz⟩
            have hnot : hi₁ ∉ X2'.erase hj₁ := by rw [herase]; exact fun hm => hhi₁_not2 (Finset.mem_sdiff.mp hm).1
            have h := bestKVal_swap_le (I.mono j hj) (I.cancel j hj) (Finset.mem_insert_self hj₁ _) hnot (hhj1_min hi₁ hhi₁) 2
            rwa [herase] at h
          have hstep2 : bestKVal (I.val j) 2 M ≤ bestKVal (I.val j) 2 Z2 := by
            by_cases hgj_eq : gj = gi
            · simp [M, Z2, hgj_eq]
            · have hgj_inM : gj ∈ M := Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨hgj, by simp [hgj_eq]⟩)
              have hgi_notM : gi ∉ M.erase gj := by
                intro hm
                rcases Finset.mem_insert.mp (Finset.mem_of_mem_erase hm) with hEq | hs
                · exact hgi_not3 (hEq ▸ hhi₁)
                · exact (Finset.mem_sdiff.mp hs).2 (Finset.mem_singleton_self _)
              have hMeq : insert gi (M.erase gj) = Z2 := by
                ext z; simp only [M, Z2, Finset.mem_insert, Finset.mem_erase, Finset.mem_sdiff, Finset.mem_singleton]
                constructor
                · rintro (rfl | ⟨hzgj, rfl | ⟨hz2, _⟩⟩)
                  · exact Or.inr ⟨hgi, Ne.symm hgj_eq⟩
                  · exact Or.inl rfl
                  · exact Or.inr ⟨hz2, hzgj⟩
                · rintro (rfl | ⟨hz2, hzgj⟩)
                  · exact Or.inr ⟨fun h => hgj_not3 (h ▸ hhi₁), Or.inl rfl⟩
                  · by_cases hzgi : z = gi
                    · exact Or.inl hzgi
                    · exact Or.inr ⟨hzgj, Or.inr ⟨hz2, hzgi⟩⟩
              have h := bestKVal_swap_le (I.mono j hj) (I.cancel j hj) hgj_inM hgi_notM (hgj_min gi hgi) 2
              rwa [hMeq] at h
          exact le_trans hstep1 hstep2
        -- Step 2: bestKVal j 2 Z3 ≤ bestKVal j 2 (X 3) < bestKVal j 2 Z2
        have hj_Z3_le_X3 : bestKVal (I.val j) 2 Z3 ≤ bestKVal (I.val j) 2 (X.bundle 3) := by
          have hne3' : (X.bundle 3 \ {hi₁}).Nonempty := by
            rw [← Finset.card_pos, Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr hhi₁), Finset.card_singleton]
            omega
          obtain ⟨q, hq, hq_min⟩ := (X.bundle 3 \ {hi₁}).exists_min_image (fun g => I.val j {g}) hne3'
          have hgj_le_q : I.val j {gj} ≤ I.val j {q} :=
            le_trans (hgj_min gi hgi) (le_trans hgi_le_hj1_j (hhj1_min q (Finset.mem_sdiff.mp hq).1))
          rw [bestKVal_two_insert_min (I.cancel j hj) (fun hm => hgj_not3 (Finset.mem_sdiff.mp hm).1) hq hq_min hgj_le_q]
          exact bestKVal_one_sdiff_le_two (I.mono j hj) (Finset.singleton_subset_iff.mpr hhi₁) ⟨hi₁, Finset.mem_singleton_self _⟩
        -- Step 3: bestKVal i 2 (X 3) ≤ bestKVal i 2 Z3
        have hi_X3_le_Z3 : bestKVal (I.val i) 2 (X.bundle 3) ≤ bestKVal (I.val i) 2 Z3 := by
          rw [hiw2]
          have hgj_ne_hi2 : gj ≠ hi₂ := fun h => hgj_not3 (h ▸ (Finset.mem_sdiff.mp hhi₂).1)
          have hset : Z3 \ {gj, hi₂} = X.bundle 3 \ {hi₁, hi₂} := by
            ext z; simp only [Z3, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨rfl | ⟨hz3, hz1⟩, hnot⟩
              · exact absurd (Or.inl rfl) hnot
              · exact ⟨hz3, fun h => by rcases h with h' | h'; exact hz1 h'; exact hnot (Or.inr h')⟩
            · rintro ⟨hz3, hnot⟩
              refine ⟨Or.inr ⟨hz3, fun h => hnot (Or.inl h)⟩, ?_⟩
              rintro (rfl | rfl)
              · exact hgj_not3 hz3
              · exact hnot (Or.inr rfl)
          rw [← hset]
          exact le_bestKVal_two (I.val i) (Finset.mem_insert_self gj _) (Finset.mem_insert_of_mem hhi₂) hgj_ne_hi2
        -- Step 4: bestKVal i 2 Z2 ≤ bestKVal i 2 (X 2) ≤ bestKVal i 2 (X 3) ≤ bestKVal i 2 Z3
        have hi_Z2_le_Z3 : bestKVal (I.val i) 2 Z2 ≤ bestKVal (I.val i) 2 Z3 := by
          have hne2' : (X.bundle 2 \ {gj}).Nonempty := by
            rw [← Finset.card_pos, Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr hgj), Finset.card_singleton]
            omega
          obtain ⟨q, hq, hq_min⟩ := (X.bundle 2 \ {gj}).exists_min_image (fun g => I.val i {g}) hne2'
          have hhi1_le_q : I.val i {hi₁} ≤ I.val i {q} :=
            le_trans (hhi1_min hi₂ (Finset.mem_sdiff.mp hhi₂).1)
              (le_trans hhi2_le_gi (hgi_min q (Finset.mem_sdiff.mp hq).1))
          rw [bestKVal_two_insert_min (I.cancel i hi) (fun hm => hhi₁_not2 (Finset.mem_sdiff.mp hm).1) hq hq_min hhi1_le_q]
          exact le_trans (bestKVal_one_sdiff_le_two (I.mono i hi) (Finset.singleton_subset_iff.mpr hgj) ⟨gj, Finset.mem_singleton_self _⟩)
            (le_trans (hi_bst2 2) hi_X3_le_Z3)
        exact I.lem_separateBest2 (X := Z) hj hi (Ne.symm hij) hpos h0_lt_1
          (lt_of_lt_of_le (lt_trans hj_0 hj_w2_lt_X2') hj_X2'_le_Z2)
          (lt_of_lt_of_le (lt_trans hj_1 hj_w2_lt_X2') hj_X2'_le_Z2)
          (le_trans hj_Z3_le_X3 (le_trans (le_of_lt hj_w2_lt_X2') hj_X2'_le_Z2))
          (lt_of_lt_of_le hi_0 hi_X3_le_Z3)
          (lt_of_lt_of_le hi_1 hi_X3_le_Z3)
          hi_Z2_le_Z3

/-- **Lemma `auxiliary lemma case ii` (arXiv:2412.00254)**. -/
lemma lem_aux_caseii [Fintype γ] {X : PartialAlloc (Fin 4) γ}
    {i j : Fin 4} (hi : i ≠ 0) (hj : j ≠ 0) (hij : i ≠ j)
    (hpos : I.val₀ ∅ < I.val₀ (X.bundle 0))
    (h0_lt_1 : I.val₀ (X.bundle 0) < I.val₀ (X.bundle 1))
    (hj_bst3 : EFXBest (I.val j) X 3)
    {gj₁ gj₂ hi₁ hj₁ : γ}
    (hgj₁ : gj₁ ∈ X.bundle 2) (hgj₂ : gj₂ ∈ X.bundle 2 \ {gj₁})
    (hgj1_min : ∀ x ∈ X.bundle 2, I.val j {gj₁} ≤ I.val j {x})
    (hhi₁ : hi₁ ∈ X.bundle 3) (hhj₁ : hj₁ ∈ X.bundle 3)
    (hhj1_min : ∀ x ∈ X.bundle 3, I.val j {hj₁} ≤ I.val j {x})
    (hGj_le_hj : I.val j {gj₂} ≤ I.val j {hj₁})
    (hj_0 : I.val j (X.bundle 0) ≤ I.val j (X.bundle 2 \ {gj₁, gj₂}))
    (hj_1 : I.val j (X.bundle 1) ≤ I.val j (X.bundle 2 \ {gj₁, gj₂}))
    (hj_sdiff : I.val j (X.bundle 3 \ {hi₁}) ≤ I.val j (insert hi₁ (X.bundle 2 \ {gj₁, gj₂})))
    (hi_0 : I.val i (X.bundle 0) ≤ I.val i (X.bundle 3 \ {hi₁}))
    (hi_1 : I.val i (X.bundle 1) ≤ I.val i (X.bundle 3 \ {hi₁})) :
    I.DoneOrBetter (I.val₀ (X.bundle 0)) := by
  have hgj₂_in2 : gj₂ ∈ X.bundle 2 := (Finset.mem_sdiff.mp hgj₂).1
  have hgj12 : gj₁ ≠ gj₂ := fun h => (Finset.mem_sdiff.mp hgj₂).2 (by simp [h])
  let gmin := if I.val i {gj₁} ≤ I.val i {gj₂} then gj₁ else gj₂
  let gmax := if I.val i {gj₁} ≤ I.val i {gj₂} then gj₂ else gj₁
  have hpair_eq : ({gmin, gmax} : Finset γ) = {gj₁, gj₂} := by
    dsimp only [gmin, gmax]; split_ifs; rfl; exact Finset.pair_comm gj₂ gj₁
  have hminmax_ne : gmin ≠ gmax := by dsimp only [gmin, gmax]; split_ifs; exact hgj12; exact Ne.symm hgj12
  have hgmin_in2 : gmin ∈ X.bundle 2 := by dsimp only [gmin]; split_ifs <;> assumption
  have hgmax_in2 : gmax ∈ X.bundle 2 := by dsimp only [gmax]; split_ifs <;> assumption
  have hgmin_le_gmax_i : I.val i {gmin} ≤ I.val i {gmax} := by
    dsimp only [gmin, gmax]; split_ifs with h; exact h; exact le_of_not_ge h
  have hgmin_le_gj2_j : I.val j {gmin} ≤ I.val j {gj₂} := by
    dsimp only [gmin]; split_ifs; exact hgj1_min gj₂ hgj₂_in2; exact le_rfl
  have hgmax_le_gj2_j : I.val j {gmax} ≤ I.val j {gj₂} := by
    dsimp only [gmax]; split_ifs; exact le_rfl; exact hgj1_min gj₂ hgj₂_in2
  have hgmin_not0 : gmin ∉ X.bundle 0 :=
    Finset.disjoint_right.mp (X.pairwise_disjoint (by decide : (0 : Fin 4) ≠ 2)) hgmin_in2
  have hgmin_not1 : gmin ∉ X.bundle 1 :=
    Finset.disjoint_right.mp (X.pairwise_disjoint (by decide : (1 : Fin 4) ≠ 2)) hgmin_in2
  have hgmin_not3 : gmin ∉ X.bundle 3 :=
    Finset.disjoint_right.mp (X.pairwise_disjoint (by decide : (3 : Fin 4) ≠ 2)) hgmin_in2
  have hgmax_not0 : gmax ∉ X.bundle 0 :=
    Finset.disjoint_right.mp (X.pairwise_disjoint (by decide : (0 : Fin 4) ≠ 2)) hgmax_in2
  have hgmax_not1 : gmax ∉ X.bundle 1 :=
    Finset.disjoint_right.mp (X.pairwise_disjoint (by decide : (1 : Fin 4) ≠ 2)) hgmax_in2
  have hgmax_not3 : gmax ∉ X.bundle 3 :=
    Finset.disjoint_right.mp (X.pairwise_disjoint (by decide : (3 : Fin 4) ≠ 2)) hgmax_in2
  have hhi₁_not0 : hi₁ ∉ X.bundle 0 :=
    Finset.disjoint_right.mp (X.pairwise_disjoint (by decide : (0 : Fin 4) ≠ 3)) hhi₁
  have hhi₁_not1 : hi₁ ∉ X.bundle 1 :=
    Finset.disjoint_right.mp (X.pairwise_disjoint (by decide : (1 : Fin 4) ≠ 3)) hhi₁
  have hhi₁_not2 : hi₁ ∉ X.bundle 2 :=
    Finset.disjoint_right.mp (X.pairwise_disjoint (by decide : (2 : Fin 4) ≠ 3)) hhi₁
  have hgmin_not_sdiff : gmin ∉ X.bundle 2 \ {gj₁, gj₂} := fun hm =>
    (Finset.mem_sdiff.mp hm).2 (by rw [← hpair_eq]; simp)
  have hgmax_not_sdiff : gmax ∉ X.bundle 2 \ {gj₁, gj₂} := fun hm =>
    (Finset.mem_sdiff.mp hm).2 (by rw [← hpair_eq]; simp)
  let Xp2 := insert hi₁ (X.bundle 2 \ {gj₁, gj₂})
  let Xp3 := insert gmax (X.bundle 3 \ {hi₁})
  let Xp := mkAlloc4 (insert gmin (X.bundle 0)) (X.bundle 1) Xp2 Xp3
    (Finset.disjoint_insert_left.mpr ⟨hgmin_not1, X.pairwise_disjoint (by decide : (0 : Fin 4) ≠ 1)⟩)
    (Finset.disjoint_insert_left.mpr ⟨by simp [Xp2, show gmin ≠ hi₁ from fun h => hgmin_not3 (h ▸ hhi₁), hgmin_not_sdiff],
      Finset.disjoint_insert_right.mpr ⟨hhi₁_not0, (X.pairwise_disjoint (by decide : (0 : Fin 4) ≠ 2)).mono_right Finset.sdiff_subset⟩⟩)
    (Finset.disjoint_insert_left.mpr ⟨by simp [Xp3, hminmax_ne, hgmin_not3],
      Finset.disjoint_insert_right.mpr ⟨hgmax_not0, (X.pairwise_disjoint (by decide : (0 : Fin 4) ≠ 3)).mono_right Finset.sdiff_subset⟩⟩)
    (Finset.disjoint_insert_right.mpr ⟨hhi₁_not1, (X.pairwise_disjoint (by decide : (1 : Fin 4) ≠ 2)).mono_right Finset.sdiff_subset⟩)
    (Finset.disjoint_insert_right.mpr ⟨hgmax_not1, (X.pairwise_disjoint (by decide : (1 : Fin 4) ≠ 3)).mono_right Finset.sdiff_subset⟩)
    (Finset.disjoint_insert_left.mpr ⟨by simp [Xp3, show hi₁ ≠ gmax from fun h => hgmax_not3 (h ▸ hhi₁)],
      Finset.disjoint_insert_right.mpr ⟨hgmax_not_sdiff,
        ((X.pairwise_disjoint (by decide : (2 : Fin 4) ≠ 3)).mono_left Finset.sdiff_subset).mono_right Finset.sdiff_subset⟩⟩)
  -- Show EFXFeas j Xp 2!
  have hj_Xp2 : EFXFeas (I.val j) Xp 2 := by
    intro s; fin_cases s
    · refine le_trans (bestKVal_le_val (I.mono j hj) 1 _) ?_
      change I.val j (insert gmin (X.bundle 0)) ≤ I.val j (insert hi₁ (X.bundle 2 \ {gj₁, gj₂}))
      rw [show insert gmin (X.bundle 0) = X.bundle 0 ∪ {gmin} by ext z; simp,
          show insert hi₁ (X.bundle 2 \ {gj₁, gj₂}) = (X.bundle 2 \ {gj₁, gj₂}) ∪ {hi₁} by ext z; simp]
      exact (I.cancel j hj).union_le_union
        (Finset.disjoint_singleton_right.mpr hgmin_not0)
        (Finset.disjoint_singleton_right.mpr hgmin_not_sdiff)
        (Finset.disjoint_singleton_right.mpr (fun hm => hhi₁_not2 (Finset.mem_sdiff.mp hm).1))
        hj_0 (le_trans hgmin_le_gj2_j (le_trans hGj_le_hj (hhj1_min hi₁ hhi₁)))
    · exact le_trans (bestKVal_le_val (I.mono j hj) 1 _)
        (le_trans hj_1 (I.mono j hj (Finset.subset_insert _ _)))
    · exact bestKVal_le_val (I.mono j hj) 1 _
    · -- gmax is min of Xp3 for j, so bestKVal j 1 Xp3 = val j (X 3 \ {hi₁}) ≤ val j Xp2!
      have hgmax_min_Xp3 : ∀ x ∈ Xp3, I.val j {gmax} ≤ I.val j {x} := by
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx3
        · exact le_rfl
        · exact le_trans hgmax_le_gj2_j (le_trans hGj_le_hj (hhj1_min x (Finset.mem_sdiff.mp hx3).1))
      have hXp3_sdiff : Xp3 \ {gmax} = X.bundle 3 \ {hi₁} := by
        ext z; simp only [Xp3, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | hz, hne⟩; exact absurd rfl hne; exact hz
        · intro hz; exact ⟨Or.inr hz, fun h => hgmax_not3 (h ▸ hz.1)⟩
      change bestKVal (I.val j) 1 Xp3 ≤ I.val j Xp2
      rw [bestKVal_one_eq_of_min (I.cancel j hj) (Finset.mem_insert_self gmax _) hgmax_min_Xp3, hXp3_sdiff]
      exact hj_sdiff
  -- Check agent i on Xp 3!
  have hi_X0_le_Xp3 : I.val i (insert gmin (X.bundle 0)) ≤ I.val i Xp3 := by
    rw [show insert gmin (X.bundle 0) = X.bundle 0 ∪ {gmin} by ext z; simp,
        show Xp3 = (X.bundle 3 \ {hi₁}) ∪ {gmax} by ext z; simp [Xp3]]
    exact (I.cancel i hi).union_le_union
      (Finset.disjoint_singleton_right.mpr hgmin_not0)
      (Finset.disjoint_singleton_right.mpr (fun hm => hgmin_not3 (Finset.mem_sdiff.mp hm).1))
      (Finset.disjoint_singleton_right.mpr (fun hm => hgmax_not3 (Finset.mem_sdiff.mp hm).1))
      hi_0 hgmin_le_gmax_i
  have hi_X1_le_Xp3 : I.val i (X.bundle 1) ≤ I.val i Xp3 :=
    le_trans hi_1 (I.mono i hi (Finset.subset_insert _ _))
  by_cases hi_Xp3_ok : bestKVal (I.val i) 1 Xp2 ≤ I.val i Xp3
  · have hi_Xp3 : EFXFeas (I.val i) Xp 3 := by
      intro s; fin_cases s
      · exact le_trans (bestKVal_le_val (I.mono i hi) 1 _) hi_X0_le_Xp3
      · exact le_trans (bestKVal_le_val (I.mono i hi) 1 _) hi_X1_le_Xp3
      · exact hi_Xp3_ok
      · exact bestKVal_le_val (I.mono i hi) 1 _
    exact I.lem_toGoodPart_step (Y := Xp) (A0 := X.bundle 0) hj hi (Ne.symm hij) hpos
      (I.ssubset_lt₀ (Finset.ssubset_insert hgmin_not0)) h0_lt_1 hj_Xp2 hi_Xp3
  · -- Xp3 <_i Xp2! Use ToGoodPart5 with Y2 = (X 2 \ {gj₁, gj₂}) ∪ {hj₁}, Y3 = (X 3 \ {hj₁}) ∪ {gmax}!
    have hi_Xp3_lt_Xp2 : I.val i Xp3 < I.val i Xp2 :=
      lt_of_lt_of_le (lt_of_not_ge hi_Xp3_ok) (bestKVal_le_val (I.mono i hi) 1 Xp2)
    have hhj₁_not2 : hj₁ ∉ X.bundle 2 :=
      Finset.disjoint_right.mp (X.pairwise_disjoint (by decide : (2 : Fin 4) ≠ 3)) hhj₁
    let Y2 := insert hj₁ (X.bundle 2 \ {gj₁, gj₂})
    let Y3 := insert gmax (X.bundle 3 \ {hj₁})
    have hYdisj : Disjoint Y2 Y3 :=
      Finset.disjoint_insert_left.mpr ⟨by simp [Y3, show hj₁ ≠ gmax from fun h => hgmax_not3 (h ▸ hhj₁)],
        Finset.disjoint_insert_right.mpr ⟨hgmax_not_sdiff,
          ((X.pairwise_disjoint (by decide : (2 : Fin 4) ≠ 3)).mono_left Finset.sdiff_subset).mono_right Finset.sdiff_subset⟩⟩
    have hUeq : Xp.bundle 2 ∪ Xp.bundle 3 = Y2 ∪ Y3 := by
      ext x
      simp only [Xp, mkAlloc4_2, mkAlloc4_3, Xp2, Xp3, Y2, Y3,
        Finset.mem_union, Finset.mem_insert, Finset.mem_sdiff, Finset.mem_singleton]
      constructor
      · rintro ((rfl | hx2) | (rfl | ⟨hx3, _⟩))
        · by_cases hEq : x = hj₁; exact Or.inl (Or.inl hEq); exact Or.inr (Or.inr ⟨hhi₁, hEq⟩)
        · exact Or.inl (Or.inr hx2)
        · exact Or.inr (Or.inl rfl)
        · by_cases hEq : x = hj₁; exact Or.inl (Or.inl hEq); exact Or.inr (Or.inr ⟨hx3, hEq⟩)
      · rintro ((rfl | hx2) | (rfl | ⟨hx3, _⟩))
        · by_cases hEq : x = hi₁; exact Or.inl (Or.inl hEq); exact Or.inr (Or.inr ⟨hhj₁, hEq⟩)
        · exact Or.inl (Or.inr hx2)
        · exact Or.inr (Or.inl rfl)
        · by_cases hEq : x = hi₁; exact Or.inl (Or.inl hEq); exact Or.inr (Or.inr ⟨hx3, hEq⟩)
    have hjw1 : bestKVal (I.val j) 1 (X.bundle 3) = I.val j (X.bundle 3 \ {hj₁}) :=
      bestKVal_one_eq_of_min (I.cancel j hj) hhj₁ hhj1_min
    have hj_X0_Y2 : I.val j (insert gmin (X.bundle 0)) ≤ I.val j Y2 := by
      rw [show insert gmin (X.bundle 0) = X.bundle 0 ∪ {gmin} by ext z; simp,
          show Y2 = (X.bundle 2 \ {gj₁, gj₂}) ∪ {hj₁} by ext z; simp [Y2]]
      exact (I.cancel j hj).union_le_union
        (Finset.disjoint_singleton_right.mpr hgmin_not0)
        (Finset.disjoint_singleton_right.mpr hgmin_not_sdiff)
        (Finset.disjoint_singleton_right.mpr (fun hm => hhj₁_not2 (Finset.mem_sdiff.mp hm).1))
        hj_0 (le_trans hgmin_le_gj2_j hGj_le_hj)
    have hj_X1_Y2 : I.val j (X.bundle 1) ≤ I.val j Y2 :=
      le_trans hj_1 (I.mono j hj (Finset.subset_insert _ _))
    have hj_X0_Y3 : I.val j (insert gmin (X.bundle 0)) ≤ I.val j Y3 :=
      le_trans
        (insert_le_sdiff_of_le_sdiff_pair (I.cancel j hj) hgj₂ hgmin_not0
          (Finset.disjoint_right.mp (X.pairwise_disjoint (by decide : (0 : Fin 4) ≠ 2)) hgj₂_in2)
          hj_0 hgmin_le_gj2_j)
        (le_trans (le_bestKVal_one (I.val j) hgj₁)
          (le_trans (hj_bst3 2) (le_trans (le_of_eq hjw1) (I.mono j hj (Finset.subset_insert _ _)))))
    have hj_X1_Y3 : I.val j (X.bundle 1) ≤ I.val j Y3 :=
      le_trans hj_1 (le_trans (I.mono j hj
        (Finset.sdiff_subset_sdiff Finset.Subset.rfl (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self _ _))))
        (le_trans (le_bestKVal_one (I.val j) hgj₁)
          (le_trans (hj_bst3 2) (le_trans (le_of_eq hjw1) (I.mono j hj (Finset.subset_insert _ _))))))
    have hm01_gt : I.val₀ (X.bundle 0) < min (I.val₀ (Xp.bundle 0)) (I.val₀ (Xp.bundle 1)) :=
      lt_min (I.ssubset_lt₀ (Finset.ssubset_insert hgmin_not0)) h0_lt_1
    exact I.doneOrBetter_of_lt hm01_gt (I.lem_toGoodPart5 (X := Xp)
      (Y2 := Y2) (Y3 := Y3) hYdisj hUeq hi hj hij
      (le_min (le_trans (bestKVal_le_val (I.mono i hi) 1 _) (le_trans hi_X0_le_Xp3 (le_of_lt hi_Xp3_lt_Xp2)))
        (le_trans (bestKVal_le_val (I.mono i hi) 1 _) hi_X0_le_Xp3))
      (le_min (le_trans (bestKVal_le_val (I.mono i hi) 1 _) (le_trans hi_X1_le_Xp3 (le_of_lt hi_Xp3_lt_Xp2)))
        (le_trans (bestKVal_le_val (I.mono i hi) 1 _) hi_X1_le_Xp3))
      (le_min (le_trans (bestKVal_le_val (I.mono j hj) 1 _) hj_X0_Y2)
        (le_trans (bestKVal_le_val (I.mono j hj) 1 _) hj_X0_Y3))
      (le_min (le_trans (bestKVal_le_val (I.mono j hj) 1 _) hj_X1_Y2)
        (le_trans (bestKVal_le_val (I.mono j hj) 1 _) hj_X1_Y3))
      (lt_trans hpos hm01_gt))

/-- **Lemma `Caseii` (arXiv:2412.00254)**:
`Stage B2ii`, Case 2: neither `0` nor `1` is `EF2XFeas` for `i, j`, and `2` is `EF2XBest` for both `i, j`. -/
lemma lem_caseii_B2ii [Fintype γ] {X : PartialAlloc (Fin 4) γ} {i j : Fin 4}
    (hB2ii : I.InStageB2ii X i j)
    (hni0 : ¬ EF2XFeas (I.val i) X 0) (hni1 : ¬ EF2XFeas (I.val i) X 1)
    (hnj0 : ¬ EF2XFeas (I.val j) X 0) (hnj1 : ¬ EF2XFeas (I.val j) X 1)
    (hi_bst2 : EF2XBest (I.val i) X 2) (hj_bst2 : EF2XBest (I.val j) X 2) :
    I.DoneOrBetter (I.val₀ (X.bundle 0)) := by
  have hB2 := hB2ii.1
  obtain ⟨⟨hX, hi, hj, hij, hpos, h01, h0_0, h0_1, hi_2, hj_bst3, hj_lt0_1, hj_lt1_1⟩, hopt⟩ := hB2
  obtain ⟨hi_lt0_1, hi_lt1_1⟩ := hB2ii.2
  have h0_lt_1 : I.val₀ (X.bundle 0) < I.val₀ (X.bundle 1) := by
    refine lt_of_le_of_ne h01 (I.ne_of_val₀_ne fun hEq => ?_)
    obtain ⟨x, hx⟩ := I.nonempty_of_empty_lt₀ hpos
    exact Finset.disjoint_left.mp (X.pairwise_disjoint (by decide : (0 : Fin 4) ≠ 1)) hx (hEq ▸ hx)
  -- If bundle 2 is EFXBest for i, swap slots 2 ↔ 3 and agents i ↔ j, and call Casei!
  by_cases hi_efx2 : EFXBest (I.val i) X 2
  · let σ : Equiv.Perm (Fin 4) := Equiv.swap 2 3
    let Z := X.permute σ
    have hZ_B2ii : I.InStageB2ii Z j i :=
      ⟨⟨⟨(PartialAlloc.isComplete_permute X σ).mpr hX, hj, hi, Ne.symm hij,
        by simpa only [Z, bundle_permute_eq, σ, swap23_0] using hpos,
        by simpa only [Z, bundle_permute_eq, σ, swap23_0, swap23_1] using h01,
        (EFXFeas_permute σ).mpr (by simpa only [σ, swap23_0] using h0_0),
        (EFXFeas_permute σ).mpr (by simpa only [σ, swap23_1] using h0_1),
        (EFXFeas_permute σ).mpr (by simpa only [σ, swap23_2] using hj_bst3.toEFXFeas (I.mono j hj)),
        (EFXBest_permute σ).mpr (by simpa only [σ, swap23_3] using hi_efx2),
        by simpa only [Z, bundle_permute_eq, σ, swap23_0, swap23_3] using hi_lt0_1,
        by simpa only [Z, bundle_permute_eq, σ, swap23_1, swap23_3] using hi_lt1_1⟩,
        by simpa only [Z, bundle_permute_eq, σ, swap23_2, swap23_3] using swapOptimal_symm hopt⟩,
        by simpa only [Z, bundle_permute_eq, σ, swap23_0, swap23_2] using hj_lt0_1,
        by simpa only [Z, bundle_permute_eq, σ, swap23_1, swap23_2] using hj_lt1_1⟩
    have hres := I.lem_casei_B2ii hZ_B2ii
      (fun h => hnj0 ((EF2XFeas_permute σ).mp (by simpa only [σ, swap23_0] using h)))
      (fun h => hnj1 ((EF2XFeas_permute σ).mp (by simpa only [σ, swap23_1] using h)))
      (fun h => hni0 ((EF2XFeas_permute σ).mp (by simpa only [σ, swap23_0] using h)))
      (fun h => hni1 ((EF2XFeas_permute σ).mp (by simpa only [σ, swap23_1] using h)))
      ((EF2XBest_permute σ).mpr (by simpa only [σ, swap23_3] using hj_bst2))
      ((EF2XBest_permute σ).mpr (by simpa only [σ, swap23_3] using hi_bst2))
    simpa only [Z, bundle_permute_eq, σ, swap23_0] using hres
  · -- Bundle 2 is NOT EFXBest for i, so bundle 3 MUST be EFXBest for i (and strict bestKVal i 1 X2 < bestKVal i 1 X3)!
    have hi_efx3 : EFXBest (I.val i) X 3 := by
      obtain ⟨b, hb⟩ := exists_EFXBest (I.val i) X
      fin_cases b
      · exact absurd ((hb.toEFXFeas (I.mono i hi)).toEF2XFeas (I.mono i hi)) hni0
      · exact absurd ((hb.toEFXFeas (I.mono i hi)).toEF2XFeas (I.mono i hi)) hni1
      · exact absurd hb hi_efx2
      · exact hb
    have hi_w1_2_lt_3 : bestKVal (I.val i) 1 (X.bundle 2) < bestKVal (I.val i) 1 (X.bundle 3) := by
      by_contra hle
      have hge : bestKVal (I.val i) 1 (X.bundle 3) ≤ bestKVal (I.val i) 1 (X.bundle 2) := le_of_not_gt hle
      exact hi_efx2 (fun s => le_trans (hi_efx3 s) hge)
    have hi_0_2 : I.val i (X.bundle 0) < bestKVal (I.val i) 2 (X.bundle 2) :=
      lt_of_not_ge (fun hle => hni0 (hi_bst2.ef2xFeas_iff.mpr hle))
    have hi_1_2 : I.val i (X.bundle 1) < bestKVal (I.val i) 2 (X.bundle 2) :=
      lt_of_not_ge (fun hle => hni1 (hi_bst2.ef2xFeas_iff.mpr hle))
    have hj_0_2 : I.val j (X.bundle 0) < bestKVal (I.val j) 2 (X.bundle 2) :=
      lt_of_not_ge (fun hle => hnj0 (hj_bst2.ef2xFeas_iff.mpr hle))
    have hj_1_2 : I.val j (X.bundle 1) < bestKVal (I.val j) 2 (X.bundle 2) :=
      lt_of_not_ge (fun hle => hnj1 (hj_bst2.ef2xFeas_iff.mpr hle))
    have hX2_card : 2 ≤ (X.bundle 2).card := by
      have := card_ge_three_of_lt_bestKVal_two (I.mono i hi) hi_0_2; omega
    have hX3_card : 2 ≤ (X.bundle 3).card := card_ge_two_of_lt_bestKVal_one (I.mono j hj) hj_lt0_1
    obtain ⟨gi₁, hgi₁, gi₂, hgi₂, hgi1_min, _, giw1, giw2⟩ := I.exists_least2 hi hX2_card
    obtain ⟨gj₁, hgj₁, gj₂, hgj₂, hgj1_min, _, gjw1, gjw2⟩ := I.exists_least2 hj hX2_card
    obtain ⟨hi₁, hhi₁, hi₂, hhi₂, hhi1_min, hhi2_min, hiw1, hiw2⟩ := I.exists_least2 hi hX3_card
    have hX3_ne : (X.bundle 3).Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨hj₁, hhj₁, hhj1_min⟩ := I.exists_least1 hj hX3_ne
    have hjw1 : bestKVal (I.val j) 1 (X.bundle 3) = I.val j (X.bundle 3 \ {hj₁}) :=
      bestKVal_one_eq_of_min (I.cancel j hj) hhj₁ hhj1_min
    have hi_0_sdiff : I.val i (X.bundle 0) ≤ I.val i (X.bundle 3 \ {hi₁}) :=
      le_of_lt (lt_trans hi_lt0_1 (hiw1 ▸ hi_w1_2_lt_3))
    have hi_1_sdiff : I.val i (X.bundle 1) ≤ I.val i (X.bundle 3 \ {hi₁}) :=
      le_of_lt (lt_trans hi_lt1_1 (hiw1 ▸ hi_w1_2_lt_3))
    have hgi₁_not0 : gi₁ ∉ X.bundle 0 :=
      Finset.disjoint_right.mp (X.pairwise_disjoint (by decide : (0 : Fin 4) ≠ 2)) hgi₁
    have hgi₁_not1 : gi₁ ∉ X.bundle 1 :=
      Finset.disjoint_right.mp (X.pairwise_disjoint (by decide : (1 : Fin 4) ≠ 2)) hgi₁
    have hgi₁_not3 : gi₁ ∉ X.bundle 3 :=
      Finset.disjoint_right.mp (X.pairwise_disjoint (by decide : (3 : Fin 4) ≠ 2)) hgi₁
    have hhj₁_not0 : hj₁ ∉ X.bundle 0 :=
      Finset.disjoint_right.mp (X.pairwise_disjoint (by decide : (0 : Fin 4) ≠ 3)) hhj₁
    have hhj₁_not1 : hj₁ ∉ X.bundle 1 :=
      Finset.disjoint_right.mp (X.pairwise_disjoint (by decide : (1 : Fin 4) ≠ 3)) hhj₁
    have hhj₁_not2 : hj₁ ∉ X.bundle 2 :=
      Finset.disjoint_right.mp (X.pairwise_disjoint (by decide : (2 : Fin 4) ≠ 3)) hhj₁
    -- Subcase 1: hj₁ <_j gi₁
    by_cases hsub1 : I.val j {hj₁} < I.val j {gi₁}
    · have hhj1_le_gi1_i : I.val i {hj₁} ≤ I.val i {gi₁} :=
        swapOptimal_le_of_lt_right hopt hgi₁ hhj₁ hsub1
      have hi_ins_gi1_le_w1 : I.val i (insert gi₁ (X.bundle 0)) ≤ I.val i (X.bundle 2 \ {gi₁}) :=
        insert_le_sdiff_of_le_sdiff_pair (I.cancel i hi) hgi₂ hgi₁_not0
          (Finset.disjoint_right.mp (X.pairwise_disjoint (by decide : (0 : Fin 4) ≠ 2)) (Finset.mem_sdiff.mp hgi₂).1)
          (giw2 ▸ le_of_lt hi_0_2) (hgi1_min gi₂ (Finset.mem_sdiff.mp hgi₂).1)
      -- Sub-subcase 1a: X 0 ∪ {hj₁} ≤_j X 3 \ {hj₁}
      by_cases hj_ins_ok : I.val j (insert hj₁ (X.bundle 0)) ≤ I.val j (X.bundle 3 \ {hj₁})
      · let Y := mkAlloc4 (insert hj₁ (X.bundle 0)) (X.bundle 1) (X.bundle 2) (X.bundle 3 \ {hj₁})
          (Finset.disjoint_insert_left.mpr ⟨hhj₁_not1, X.pairwise_disjoint (by decide : (0 : Fin 4) ≠ 1)⟩)
          (Finset.disjoint_insert_left.mpr ⟨hhj₁_not2, X.pairwise_disjoint (by decide : (0 : Fin 4) ≠ 2)⟩)
          (Finset.disjoint_insert_left.mpr ⟨by simp, (X.pairwise_disjoint (by decide : (0 : Fin 4) ≠ 3)).mono_right Finset.sdiff_subset⟩)
          (X.pairwise_disjoint (by decide : (1 : Fin 4) ≠ 2))
          ((X.pairwise_disjoint (by decide : (1 : Fin 4) ≠ 3)).mono_right Finset.sdiff_subset)
          ((X.pairwise_disjoint (by decide : (2 : Fin 4) ≠ 3)).mono_right Finset.sdiff_subset)
        have hj_Y3 : EFXFeas (I.val j) Y 3 := by
          intro s; fin_cases s
          · exact le_trans (bestKVal_le_val (I.mono j hj) 1 _) hj_ins_ok
          · change bestKVal (I.val j) 1 (X.bundle 1) ≤ I.val j (X.bundle 3 \ {hj₁})
            rw [← hjw1]; exact hj_bst3 1
          · change bestKVal (I.val j) 1 (X.bundle 2) ≤ I.val j (X.bundle 3 \ {hj₁})
            rw [← hjw1]; exact hj_bst3 2
          · exact bestKVal_le_val (I.mono j hj) 1 _
        have hi_Y2 : EFXFeas (I.val i) Y 2 := by
          intro s; fin_cases s
          · exact le_trans (bestKVal_le_val (I.mono i hi) 1 _)
              (le_trans (insert_le_insert_of_singleton_le (I.cancel i hi) hhj₁_not0 hgi₁_not0 hhj1_le_gi1_i)
                (le_trans hi_ins_gi1_le_w1 (I.mono i hi Finset.sdiff_subset)))
          · exact hi_2 1
          · exact bestKVal_le_val (I.mono i hi) 1 _
          · exact le_trans (bestKVal_mono_set (I.mono i hi) 1 Finset.sdiff_subset) (hi_2 3)
        exact I.lem_toGoodPart_step (Y := Y) (A0 := X.bundle 0) hi hj hij hpos
          (I.ssubset_lt₀ (Finset.ssubset_insert hhj₁_not0)) h0_lt_1 hi_Y2 hj_Y3
      · -- Sub-subcase 1b: X 3 \ {hj₁} <_j X 0 ∪ {hj₁}! First prove gi₂ <_i hi₂, hence hj₁ = hi₁!
        have hj_sdiff_lt_ins : I.val j (X.bundle 3 \ {hj₁}) < I.val j (insert hj₁ (X.bundle 0)) := lt_of_not_ge hj_ins_ok
        have hgi2_lt_hi2 : I.val i {gi₂} < I.val i {hi₂} := by
          by_contra hle
          have hhi2_le_gi2 : I.val i {hi₂} ≤ I.val i {gi₂} := le_of_not_gt hle
          have hX3_eq : X.bundle 3 \ {hi₁} = (X.bundle 3 \ {hi₁, hi₂}) ∪ {hi₂} := by
            ext z; simp only [Finset.mem_sdiff, Finset.mem_singleton, Finset.mem_union, Finset.mem_insert]
            constructor
            · rintro ⟨hz3, hz1⟩
              by_cases hz2 : z = hi₂
              · exact Or.inr hz2
              · exact Or.inl ⟨hz3, fun h => by rcases h with h' | h'; exact hz1 h'; exact hz2 h'⟩
            · rintro (⟨hz3, hz12⟩ | rfl)
              · exact ⟨hz3, fun h => hz12 (Or.inl h)⟩
              · exact ⟨(Finset.mem_sdiff.mp hhi₂).1, fun h => (Finset.mem_sdiff.mp hhi₂).2 (by simp [h])⟩
          have hX2_eq : X.bundle 2 \ {gi₁} = (X.bundle 2 \ {gi₁, gi₂}) ∪ {gi₂} := by
            ext z; simp only [Finset.mem_sdiff, Finset.mem_singleton, Finset.mem_union, Finset.mem_insert]
            constructor
            · rintro ⟨hz2, hz1⟩
              by_cases hz2' : z = gi₂
              · exact Or.inr hz2'
              · exact Or.inl ⟨hz2, fun h => by rcases h with h' | h'; exact hz1 h'; exact hz2' h'⟩
            · rintro (⟨hz2, hz12⟩ | rfl)
              · exact ⟨hz2, fun h => hz12 (Or.inl h)⟩
              · exact ⟨(Finset.mem_sdiff.mp hgi₂).1, fun h => (Finset.mem_sdiff.mp hgi₂).2 (by simp [h])⟩
          have hhi2_not2 : hi₂ ∉ X.bundle 2 \ {gi₁, gi₂} := fun hm =>
            Finset.disjoint_left.mp (X.pairwise_disjoint (by decide : (2 : Fin 4) ≠ 3))
              (Finset.mem_sdiff.mp hm).1 (Finset.mem_sdiff.mp hhi₂).1
          have hle_w1 : I.val i (X.bundle 3 \ {hi₁}) ≤ I.val i (X.bundle 2 \ {gi₁}) := by
            rw [hX3_eq, hX2_eq]
            exact (I.cancel i hi).union_le_union
              (Finset.disjoint_singleton_right.mpr (by simp))
              (Finset.disjoint_singleton_right.mpr hhi2_not2)
              (Finset.disjoint_singleton_right.mpr (by simp))
              (hiw2 ▸ giw2 ▸ hi_bst2 3) hhi2_le_gi2
          exact not_lt_of_ge hle_w1 (giw1 ▸ hiw1 ▸ hi_w1_2_lt_3)
        have hhi1_eq_hj1 : hi₁ = hj₁ := by
          by_contra hne
          have hhj1_in_sdiff : hj₁ ∈ X.bundle 3 \ {hi₁} := Finset.mem_sdiff.mpr ⟨hhj₁, by simp [Ne.symm hne]⟩
          have hhi2_le_hj1 : I.val i {hi₂} ≤ I.val i {hj₁} := hhi2_min hj₁ hhj1_in_sdiff
          have hhj1_lt_hi2 : I.val i {hj₁} < I.val i {hi₂} :=
            lt_of_le_of_lt (le_trans hhj1_le_gi1_i (hgi1_min gi₂ (Finset.mem_sdiff.mp hgi₂).1)) hgi2_lt_hi2
          exact not_lt_of_ge hhi2_le_hj1 hhj1_lt_hi2
        -- Check X' = (X 0 ∪ {hi₁}, X 1, X 2, X 3 \ {hi₁})!
        have hhi₁_not0 : hi₁ ∉ X.bundle 0 := hhi1_eq_hj1.symm ▸ hhj₁_not0
        have hhi₁_not1 : hi₁ ∉ X.bundle 1 := hhi1_eq_hj1.symm ▸ hhj₁_not1
        have hhi₁_not2 : hi₁ ∉ X.bundle 2 := hhi1_eq_hj1.symm ▸ hhj₁_not2
        let Xp := mkAlloc4 (insert hi₁ (X.bundle 0)) (X.bundle 1) (X.bundle 2) (X.bundle 3 \ {hi₁})
          (Finset.disjoint_insert_left.mpr ⟨hhi₁_not1, X.pairwise_disjoint (by decide : (0 : Fin 4) ≠ 1)⟩)
          (Finset.disjoint_insert_left.mpr ⟨hhi₁_not2, X.pairwise_disjoint (by decide : (0 : Fin 4) ≠ 2)⟩)
          (Finset.disjoint_insert_left.mpr ⟨by simp, (X.pairwise_disjoint (by decide : (0 : Fin 4) ≠ 3)).mono_right Finset.sdiff_subset⟩)
          (X.pairwise_disjoint (by decide : (1 : Fin 4) ≠ 2))
          ((X.pairwise_disjoint (by decide : (1 : Fin 4) ≠ 3)).mono_right Finset.sdiff_subset)
          ((X.pairwise_disjoint (by decide : (2 : Fin 4) ≠ 3)).mono_right Finset.sdiff_subset)
        have hi_Xp3 : EFXFeas (I.val i) Xp 3 := by
          intro s; fin_cases s
          · refine le_trans (bestKVal_le_val (I.mono i hi) 1 _) ?_
            change I.val i (insert hi₁ (X.bundle 0)) ≤ I.val i (X.bundle 3 \ {hi₁})
            exact le_trans (insert_le_insert_of_singleton_le (I.cancel i hi) hhi₁_not0 hgi₁_not0 (hhi1_eq_hj1.symm ▸ hhj1_le_gi1_i))
              (le_trans hi_ins_gi1_le_w1 (le_of_lt (giw1 ▸ hiw1 ▸ hi_w1_2_lt_3)))
          · change bestKVal (I.val i) 1 (X.bundle 1) ≤ I.val i (X.bundle 3 \ {hi₁})
            rw [← hiw1]; exact hi_efx3 1
          · change bestKVal (I.val i) 1 (X.bundle 2) ≤ I.val i (X.bundle 3 \ {hi₁})
            rw [← hiw1]; exact hi_efx3 2
          · exact bestKVal_le_val (I.mono i hi) 1 _
        by_cases hj_Xp2_ok : I.val j (insert hi₁ (X.bundle 0)) ≤ I.val j (X.bundle 2)
        · have hj_Xp2 : EFXFeas (I.val j) Xp 2 := by
            intro s; fin_cases s
            · exact le_trans (bestKVal_le_val (I.mono j hj) 1 _) hj_Xp2_ok
            · exact le_trans (bestKVal_le_val (I.mono j hj) 1 _)
                (le_trans (le_of_lt hj_1_2) (bestKVal_le_val (I.mono j hj) 2 _))
            · exact bestKVal_le_val (I.mono j hj) 1 _
            · exact le_trans (bestKVal_one_sdiff_le_two (I.mono j hj) (Finset.singleton_subset_iff.mpr hhi₁) ⟨hi₁, Finset.mem_singleton_self _⟩)
                (le_trans (hj_bst2 3) (bestKVal_le_val (I.mono j hj) 2 _))
          exact I.lem_toGoodPart_step (Y := Xp) (A0 := X.bundle 0) hj hi (Ne.symm hij) hpos
            (I.ssubset_lt₀ (Finset.ssubset_insert hhi₁_not0)) h0_lt_1 hj_Xp2 hi_Xp3
        · -- X 2 <_j insert hi₁ (X 0) → apply auxiliary lemma case ii!
          have hj_X2_lt_ins : I.val j (X.bundle 2) < I.val j (insert hi₁ (X.bundle 0)) := lt_of_not_ge hj_Xp2_ok
          have hgj2_not0 : gj₂ ∉ X.bundle 0 :=
            Finset.disjoint_right.mp (X.pairwise_disjoint (by decide : (0 : Fin 4) ≠ 2)) (Finset.mem_sdiff.mp hgj₂).1
          have hgj2_le_hi1_j : I.val j {gj₂} ≤ I.val j {hi₁} := by
            by_contra hlt
            have hhi1_lt_gj2 : I.val j {hi₁} < I.val j {gj₂} := lt_of_not_ge hlt
            have h1 : I.val j (insert hi₁ (X.bundle 0)) ≤ I.val j (insert gj₂ (X.bundle 0)) :=
              insert_le_insert_of_singleton_le (I.cancel j hj) hhi₁_not0 hgj2_not0 (le_of_lt hhi1_lt_gj2)
            have h2 : I.val j (insert gj₂ (X.bundle 0)) ≤ I.val j (X.bundle 2 \ {gj₁}) :=
              insert_le_sdiff_of_le_sdiff_pair (I.cancel j hj) hgj₂ hgj2_not0 hgj2_not0 (gjw2 ▸ le_of_lt hj_0_2) le_rfl
            exact not_lt_of_ge (le_trans h1 (le_trans h2 (I.mono j hj Finset.sdiff_subset))) hj_X2_lt_ins
          have hj_sdiff_le : I.val j (X.bundle 3 \ {hi₁}) ≤ I.val j (insert hi₁ (X.bundle 2 \ {gj₁, gj₂})) := by
            have h1 : I.val j (X.bundle 3 \ {hi₁}) < I.val j (insert hi₁ (X.bundle 0)) := hhi1_eq_hj1.symm ▸ hj_sdiff_lt_ins
            have h2 : I.val j (insert hi₁ (X.bundle 0)) ≤ I.val j (insert hi₁ (X.bundle 2 \ {gj₁, gj₂})) := by
              rw [show insert hi₁ (X.bundle 0) = X.bundle 0 ∪ {hi₁} by ext z; simp,
                  show insert hi₁ (X.bundle 2 \ {gj₁, gj₂}) = (X.bundle 2 \ {gj₁, gj₂}) ∪ {hi₁} by ext z; simp]
              exact (I.cancel j hj).union_le_union
                (Finset.disjoint_singleton_right.mpr hhi₁_not0)
                (Finset.disjoint_singleton_right.mpr (fun hm => hhi₁_not2 (Finset.mem_sdiff.mp hm).1))
                (Finset.disjoint_singleton_right.mpr (fun hm => hhi₁_not2 (Finset.mem_sdiff.mp hm).1))
                (gjw2 ▸ le_of_lt hj_0_2) le_rfl
            exact le_of_lt (lt_of_lt_of_le h1 h2)
          exact I.lem_aux_caseii (X := X) hi hj hij hpos h0_lt_1 hj_bst3
            hgj₁ hgj₂ hgj1_min hhi₁ hhj₁ hhj1_min (hhi1_eq_hj1 ▸ hgj2_le_hi1_j)
            (gjw2 ▸ le_of_lt hj_0_2) (gjw2 ▸ le_of_lt hj_1_2) hj_sdiff_le hi_0_sdiff hi_1_sdiff
    · -- Subcase 2: gi₁ ≤_j hj₁
      have hgi1_le_hj1_j : I.val j {gi₁} ≤ I.val j {hj₁} := le_of_not_gt hsub1
      let Y := mkAlloc4 (insert gi₁ (X.bundle 0)) (X.bundle 1) (X.bundle 2 \ {gi₁}) (X.bundle 3 \ {hj₁})
        (Finset.disjoint_insert_left.mpr ⟨hgi₁_not1, X.pairwise_disjoint (by decide : (0 : Fin 4) ≠ 1)⟩)
        (Finset.disjoint_insert_left.mpr ⟨by simp, (X.pairwise_disjoint (by decide : (0 : Fin 4) ≠ 2)).mono_right Finset.sdiff_subset⟩)
        (Finset.disjoint_insert_left.mpr ⟨fun hm => hgi₁_not3 (Finset.mem_sdiff.mp hm).1,
          (X.pairwise_disjoint (by decide : (0 : Fin 4) ≠ 3)).mono_right Finset.sdiff_subset⟩)
        ((X.pairwise_disjoint (by decide : (1 : Fin 4) ≠ 2)).mono_right Finset.sdiff_subset)
        ((X.pairwise_disjoint (by decide : (1 : Fin 4) ≠ 3)).mono_right Finset.sdiff_subset)
        (((X.pairwise_disjoint (by decide : (2 : Fin 4) ≠ 3)).mono_left Finset.sdiff_subset).mono_right Finset.sdiff_subset)
      have hi_Y2 : EFXFeas (I.val i) Y 2 := by
        intro s; fin_cases s
        · refine le_trans (bestKVal_le_val (I.mono i hi) 1 _) ?_
          exact insert_le_sdiff_of_le_sdiff_pair (I.cancel i hi) hgi₂ hgi₁_not0
            (Finset.disjoint_right.mp (X.pairwise_disjoint (by decide : (0 : Fin 4) ≠ 2)) (Finset.mem_sdiff.mp hgi₂).1)
            (giw2 ▸ le_of_lt hi_0_2) (hgi1_min gi₂ (Finset.mem_sdiff.mp hgi₂).1)
        · exact le_trans (bestKVal_le_val (I.mono i hi) 1 _) (le_of_lt (giw1 ▸ hi_lt1_1))
        · exact bestKVal_le_val (I.mono i hi) 1 _
        · exact le_trans (bestKVal_one_sdiff_le_two (I.mono i hi) (Finset.singleton_subset_iff.mpr hhj₁) ⟨hj₁, Finset.mem_singleton_self _⟩)
            (le_trans (hi_bst2 3) (le_trans (bestKVal_succ_le (I.mono i hi) 1 _) (le_of_eq giw1)))
      by_cases hj_Y3_ok : I.val j (insert gi₁ (X.bundle 0)) ≤ I.val j (X.bundle 3 \ {hj₁})
      · have hj_Y3 : EFXFeas (I.val j) Y 3 := by
          intro s; fin_cases s
          · exact le_trans (bestKVal_le_val (I.mono j hj) 1 _) hj_Y3_ok
          · exact le_trans (bestKVal_le_val (I.mono j hj) 1 _) (le_of_lt (hjw1 ▸ hj_lt1_1))
          · exact le_trans (bestKVal_le_val (I.mono j hj) 1 _)
              (le_trans (le_bestKVal_one (I.val j) hgi₁) (hjw1 ▸ hj_bst3 2))
          · exact bestKVal_le_val (I.mono j hj) 1 _
        exact I.lem_toGoodPart_step (Y := Y) (A0 := X.bundle 0) hi hj hij hpos
          (I.ssubset_lt₀ (Finset.ssubset_insert hgi₁_not0)) h0_lt_1 hi_Y2 hj_Y3
      · -- X 3 \ {hj₁} <_j insert gi₁ (X 0) → apply auxiliary lemma case ii!
        have hj_sdiff_lt_ins : I.val j (X.bundle 3 \ {hj₁}) < I.val j (insert gi₁ (X.bundle 0)) := lt_of_not_ge hj_Y3_ok
        have hgj2_not0 : gj₂ ∉ X.bundle 0 :=
          Finset.disjoint_right.mp (X.pairwise_disjoint (by decide : (0 : Fin 4) ≠ 2)) (Finset.mem_sdiff.mp hgj₂).1
        have hgj2_le_gi1_j : I.val j {gj₂} ≤ I.val j {gi₁} := by
          by_contra hlt
          have hgi1_lt_gj2 : I.val j {gi₁} < I.val j {gj₂} := lt_of_not_ge hlt
          have h1 : I.val j (insert gi₁ (X.bundle 0)) ≤ I.val j (insert gj₂ (X.bundle 0)) :=
            insert_le_insert_of_singleton_le (I.cancel j hj) hgi₁_not0 hgj2_not0 (le_of_lt hgi1_lt_gj2)
          have h2 : I.val j (insert gj₂ (X.bundle 0)) ≤ I.val j (X.bundle 2 \ {gj₁}) :=
            insert_le_sdiff_of_le_sdiff_pair (I.cancel j hj) hgj₂ hgj2_not0 hgj2_not0 (gjw2 ▸ le_of_lt hj_0_2) le_rfl
          have h3 : I.val j (X.bundle 2 \ {gj₁}) ≤ I.val j (X.bundle 3 \ {hj₁}) := by
            rw [← gjw1, ← hjw1]; exact hj_bst3 2
          exact not_lt_of_ge (le_trans h1 (le_trans h2 h3)) hj_sdiff_lt_ins
        have hhi₁_not0 : hi₁ ∉ X.bundle 0 :=
          Finset.disjoint_right.mp (X.pairwise_disjoint (by decide : (0 : Fin 4) ≠ 3)) hhi₁
        have hhi₁_not2 : hi₁ ∉ X.bundle 2 :=
          Finset.disjoint_right.mp (X.pairwise_disjoint (by decide : (2 : Fin 4) ≠ 3)) hhi₁
        have hj_sdiff_le : I.val j (X.bundle 3 \ {hi₁}) ≤ I.val j (insert hi₁ (X.bundle 2 \ {gj₁, gj₂})) := by
          have h0 : I.val j (X.bundle 3 \ {hi₁}) ≤ I.val j (X.bundle 3 \ {hj₁}) := by
            rw [← hjw1]; exact le_bestKVal_one (I.val j) hhi₁
          have h1 : I.val j (insert gi₁ (X.bundle 0)) ≤ I.val j (insert hi₁ (X.bundle 0)) :=
            insert_le_insert_of_singleton_le (I.cancel j hj) hgi₁_not0 hhi₁_not0
              (le_trans hgi1_le_hj1_j (hhj1_min hi₁ hhi₁))
          have h2 : I.val j (insert hi₁ (X.bundle 0)) ≤ I.val j (insert hi₁ (X.bundle 2 \ {gj₁, gj₂})) := by
            rw [show insert hi₁ (X.bundle 0) = X.bundle 0 ∪ {hi₁} by ext z; simp,
                show insert hi₁ (X.bundle 2 \ {gj₁, gj₂}) = (X.bundle 2 \ {gj₁, gj₂}) ∪ {hi₁} by ext z; simp]
            exact (I.cancel j hj).union_le_union
              (Finset.disjoint_singleton_right.mpr hhi₁_not0)
              (Finset.disjoint_singleton_right.mpr (fun hm => hhi₁_not2 (Finset.mem_sdiff.mp hm).1))
              (Finset.disjoint_singleton_right.mpr (fun hm => hhi₁_not2 (Finset.mem_sdiff.mp hm).1))
              (gjw2 ▸ le_of_lt hj_0_2) le_rfl
          exact le_of_lt (lt_of_le_of_lt h0 (lt_of_lt_of_le hj_sdiff_lt_ins (le_trans h1 h2)))
        exact I.lem_aux_caseii (X := X) hi hj hij hpos h0_lt_1 hj_bst3
          hgj₁ hgj₂ hgj1_min hhi₁ hhj₁ hhj1_min (le_trans hgj2_le_gi1_j hgi1_le_hj1_j)
          (gjw2 ▸ le_of_lt hj_0_2) (gjw2 ▸ le_of_lt hj_1_2) hj_sdiff_le hi_0_sdiff hi_1_sdiff

/-- **Theorem `solve perfect` (arXiv:2412.00254)**:
From any `Stage B2ii` partition `X`, we achieve `DoneOrBetter (val₀ (X 0))`. -/
theorem thm_stageB2ii_proceed [Fintype γ] {X : PartialAlloc (Fin 4) γ} {i j : Fin 4}
    (hB2ii : I.InStageB2ii X i j) :
    I.DoneOrBetter (I.val₀ (X.bundle 0)) := by
  have ⟨⟨⟨_, hi, hj, hij, hpos, h01, _, _, _, _, _, _⟩, _⟩, _, _⟩ := hB2ii
  have h0_lt_1 : I.val₀ (X.bundle 0) < I.val₀ (X.bundle 1) := by
    refine lt_of_le_of_ne h01 (I.ne_of_val₀_ne fun hEq => ?_)
    obtain ⟨x, hx⟩ := I.nonempty_of_empty_lt₀ hpos
    exact Finset.disjoint_left.mp (X.pairwise_disjoint (by decide : (0 : Fin 4) ≠ 1)) hx (hEq ▸ hx)
  by_cases hcov :
      (EF2XFeas (I.val i) X 0 ∨ EF2XFeas (I.val i) X 1) ∨
      (EF2XFeas (I.val j) X 0 ∨ EF2XFeas (I.val j) X 1)
  · exact I.lem_cases_B2ii hB2ii hcov
  · push Not at hcov
    obtain ⟨⟨hni0, hni1⟩, ⟨hnj0, hnj1⟩⟩ := hcov
    obtain ⟨di, hdi⟩ := exists_EF2XBest (I.val i) X
    obtain ⟨dj, hdj⟩ := exists_EF2XBest (I.val j) X
    fin_cases di
    · exact absurd (hdi.toEF2XFeas (I.mono i hi)) hni0
    · exact absurd (hdi.toEF2XFeas (I.mono i hi)) hni1
    · have hdi' : EF2XBest (I.val i) X 2 := hdi
      fin_cases dj
      · exact absurd (hdj.toEF2XFeas (I.mono j hj)) hnj0
      · exact absurd (hdj.toEF2XFeas (I.mono j hj)) hnj1
      · exact I.lem_caseii_B2ii hB2ii hni0 hni1 hnj0 hnj1 hdi' hdj
      · have hdj' : EF2XBest (I.val j) X 3 := hdj
        exact I.lem_separateBest2 (X := X) hi hj hij hpos h0_lt_1
          (lt_of_not_ge (fun hle => hni0 (hdi'.ef2xFeas_iff.mpr hle)))
          (lt_of_not_ge (fun hle => hni1 (hdi'.ef2xFeas_iff.mpr hle)))
          (hdi' 3)
          (lt_of_not_ge (fun hle => hnj0 (hdj'.ef2xFeas_iff.mpr hle)))
          (lt_of_not_ge (fun hle => hnj1 (hdj'.ef2xFeas_iff.mpr hle)))
          (hdj' 2)
    · have hdi' : EF2XBest (I.val i) X 3 := hdi
      fin_cases dj
      · exact absurd (hdj.toEF2XFeas (I.mono j hj)) hnj0
      · exact absurd (hdj.toEF2XFeas (I.mono j hj)) hnj1
      · have hdj' : EF2XBest (I.val j) X 2 := hdj
        exact I.lem_separateBest2 (X := X) hj hi (Ne.symm hij) hpos h0_lt_1
          (lt_of_not_ge (fun hle => hnj0 (hdj'.ef2xFeas_iff.mpr hle)))
          (lt_of_not_ge (fun hle => hnj1 (hdj'.ef2xFeas_iff.mpr hle)))
          (hdj' 3)
          (lt_of_not_ge (fun hle => hni0 (hdi'.ef2xFeas_iff.mpr hle)))
          (lt_of_not_ge (fun hle => hni1 (hdi'.ef2xFeas_iff.mpr hle)))
          (hdi' 2)
      · exact I.lem_casei_B2ii hB2ii hni0 hni1 hnj0 hnj1 hdi' hdj

/-- **Master Flowchart Convergence Theorem (`EF2X4Inst`)**:
Every 4-agent instance with 1 non-degenerate monotone agent and 3 cancelable monotone agents
admits a complete `EF2X0` partition (`PartEF2X`). -/
theorem exists_partEF2X [Fintype γ] : ∃ X : PartialAlloc (Fin 4) γ, I.PartEF2X X := by
  classical
  by_cases hsmall : Fintype.card γ < 4
  · -- At most 3 goods: assign each good to a distinct bundle so every bundle has card ≤ 1!
    let e : γ ≃ Fin (Fintype.card γ) := Fintype.equivFin γ
    let owner : γ → Fin 4 := fun g => ⟨(e g).val, lt_trans (e g).isLt hsmall⟩
    let X := PartialAlloc.ofOwner owner
    have hX : X.IsComplete := PartialAlloc.isComplete_ofOwner owner
    have hcard_le1 : ∀ r : Fin 4, (X.bundle r).card ≤ 1 := by
      intro r
      rw [Finset.card_le_one]
      intro a ha b hb
      have h1 : owner a = r := (PartialAlloc.mem_bundle_ofOwner owner r a).mp ha
      have h2 : owner b = r := (PartialAlloc.mem_bundle_ofOwner owner r b).mp hb
      have heq : (e a).val = (e b).val := congrArg (Fin.val (n := 4)) (h1.trans h2.symm)
      exact e.injective (Fin.ext heq)
    refine ⟨X, hX, Equiv.refl (Fin 4), ?_, ?_⟩
    · intro s
      rw [bestKVal_eq_empty_of_card_le I.mono₀ (le_trans (hcard_le1 s) (by decide))]
      exact I.mono₀ (Finset.empty_subset _)
    · intro a ha s
      rw [bestKVal_eq_empty_of_card_le (I.mono a ha) (le_trans (hcard_le1 s) (by decide))]
      exact I.mono a ha (Finset.empty_subset _)
  · -- At least 4 goods: build an initial complete partition with 4 nonempty bundles!
    have h4 : 4 ≤ Fintype.card γ := Nat.le_of_not_lt hsmall
    let e : γ ≃ Fin (Fintype.card γ) := Fintype.equivFin γ
    let owner : γ → Fin 4 := fun g => ⟨min (e g).val 3, by omega⟩
    let X₀ := PartialAlloc.ofOwner owner
    have hX₀ : X₀.IsComplete := PartialAlloc.isComplete_ofOwner owner
    have hpos₀ : I.val₀ ∅ < I.min4 X₀ := by
      rw [I.lt_min4_iff]
      intro r
      have hr_lt : r.val < Fintype.card γ := lt_of_lt_of_le r.isLt h4
      let g := e.symm ⟨r.val, hr_lt⟩
      have hg : g ∈ X₀.bundle r := by
        rw [PartialAlloc.mem_bundle_ofOwner]
        apply Fin.ext
        have : (e g).val = r.val := by simp [g]
        dsimp only [owner]
        rw [this]
        have := r.isLt
        omega
      exact I.ssubset_lt₀ (Finset.empty_ssubset.mpr ⟨g, hg⟩)
    -- If ¬ ∃ X, PartEF2X X, then InStage is nonempty (from ToGoodPart2 on X₀),
    -- so we can pick X* ∈ InStage maximizing val₀ (X*.bundle 0) and derive a contradiction!
    by_contra hno
    have hstage_ne : (Finset.univ.filter (fun X : PartialAlloc (Fin 4) γ => I.InStage X)).Nonempty := by
      rcases (I.lem_toGoodPart2 hX₀ hpos₀).1 with hex | ⟨X, hXs, _⟩
      · exact absurd hex hno
      · exact ⟨X, Finset.mem_filter.mpr ⟨Finset.mem_univ X, hXs⟩⟩
    obtain ⟨X, hX_mem, hX_max⟩ :=
      (Finset.univ.filter (fun P : PartialAlloc (Fin 4) γ => I.InStage P)).exists_max_image
        (fun P => I.val₀ (P.bundle 0)) hstage_ne
    have hX_stage : I.InStage X := (Finset.mem_filter.mp hX_mem).2
    have hcontra : I.DoneOrBetter (I.val₀ (X.bundle 0)) → False := by
      rintro (hex | ⟨Y, hYs, hlt⟩)
      · exact hno hex
      · have hY_mem : Y ∈ Finset.univ.filter (fun P : PartialAlloc (Fin 4) γ => I.InStage P) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ Y, hYs⟩
        exact not_lt_of_ge (hX_max Y hY_mem) hlt
    rcases hX_stage with hA | hB
    · exact hcontra (I.thm_stageA_proceed hA)
    · rcases I.thm_stageB_to_B1 hB with hdone | ⟨X1, i1, j1, hB1, h1eq⟩
      · exact hno ⟨X, hdone⟩
      · rcases I.thm_stageB1_to_B2 hB1 with hbet1 | ⟨X2, i2, j2, hB2, h12le⟩
        · exact hcontra (h1eq ▸ hbet1)
        · have hX_le_X2 : I.val₀ (X.bundle 0) ≤ I.val₀ (X2.bundle 0) := h1eq ▸ h12le
          have hlift : I.DoneOrBetter (I.val₀ (X2.bundle 0)) → False := by
            rintro (hex | ⟨Y, hYs, hlt⟩)
            · exact hno hex
            · exact hcontra (Or.inr ⟨Y, hYs, lt_of_le_of_lt hX_le_X2 hlt⟩)
          rcases I.thm_stageB2_proceed hB2 with hbet2 | ⟨X3, i3, j3, hB2i, h23eq⟩ | ⟨X3, i3, j3, hB2ii, h23eq⟩
          · exact hlift hbet2
          · exact hlift (h23eq ▸ I.thm_stageB2i_proceed hB2i)
          · exact hlift (h23eq ▸ I.thm_stageB2ii_proceed hB2ii)

end EF2X4Inst

/-! #### Section 4.5: Public Master Theorems for 4 Agents Exact `EF2X0` and `EF2X` -/

/-- **4-Agent Complete Exact `EF2X0` Theorem (`Fin 4`, 1 Arbitrary Monotone + 3 Cancelable Monotone)**:
Every 4-agent instance in which agent `0` has an arbitrary monotone valuation and agents `1, 2, 3`
have cancelable monotone valuations admits a complete `IsEF2X0` allocation
(Ashuri–Gkatzelis–Sgouritsa, `arXiv:2412.00254`). -/
theorem exists_complete_isEF2X0_four_fin4_cancelable [Fintype γ] [DecidableEq γ] [LinearOrder R]
    {val : Fin 4 → Finset γ → R}
    (hmono : MonotoneVal val)
    (hcanc : ∀ i : Fin 4, i ≠ 0 → SingleCancelable (val i)) :
    ∃ A : PartialAlloc (Fin 4) γ, A.IsComplete ∧ IsEF2X0 val A := by
  classical
  let e : γ ≃ Fin (Fintype.card γ) := Fintype.equivFin γ
  let I : EF2X4Inst γ (R ×ₗ ℕ) R :=
    { val₀ := bitmaskVal e (val 0)
      val := val
      mono₀ := fun _ _ hsub => bitmaskVal_mono e (fun _ _ h => hmono 0 h) hsub
      inj₀ := bitmaskVal_injective e (val 0)
      mono := fun i _ _ _ hsub => hmono i hsub
      cancel := hcanc }
  obtain ⟨X, hX, π, h0, hpos⟩ := I.exists_partEF2X
  refine ⟨X.permute π, (PartialAlloc.isComplete_permute X π).mpr hX, ?_⟩
  intro i j S hS hcard
  change val i (X.bundle (π j) \ S) ≤ val i (X.bundle (π i))
  by_cases hi0 : i = 0
  · subst hi0
    have hle := h0 (π j)
    have hsub_le : bitmaskVal e (val 0) (X.bundle (π j) \ S) ≤ bitmaskVal e (val 0) (X.bundle (π 0)) :=
      le_trans (le_bestKVal_of_subset (bitmaskVal e (val 0)) hS hcard) hle
    exact bitmaskVal_le_fst e hsub_le
  · have hle := hpos i hi0 (π j)
    exact le_trans (le_bestKVal_of_subset (val i) hS hcard) hle

/-- **4-Agent Complete Exact `EF2X0` Theorem (General 4-Agent Type, Cancelable Valuations)**:
For any 4-element agent type `ι` with cancelable monotone valuations, a complete `IsEF2X0`
allocation always exists. -/
theorem exists_complete_isEF2X0_four_cancelable [Fintype ι] [DecidableEq ι]
    [Fintype γ] [DecidableEq γ] [LinearOrder R]
    (hcard : Fintype.card ι = 4)
    {val : ι → Finset γ → R}
    (hmono : MonotoneVal val)
    (hcanc : CancelableVal val) :
    ∃ A : PartialAlloc ι γ, A.IsComplete ∧ IsEF2X0 val A := by
  let e : ι ≃ Fin 4 := Fintype.equivFinOfCardEq hcard
  let val' : Fin 4 → Finset γ → R := fun a S => val (e.symm a) S
  have hmono' : MonotoneVal val' := fun a _ _ hsub => hmono (e.symm a) hsub
  have hcanc' : ∀ a : Fin 4, a ≠ 0 → SingleCancelable (val' a) := fun a _ S T g hgS hgT hlt =>
    hcanc (e.symm a) S T g hgS hgT hlt
  obtain ⟨A', hA'_comp, hA'_ef2x0⟩ := exists_complete_isEF2X0_four_fin4_cancelable hmono' hcanc'
  let A : PartialAlloc ι γ :=
    { bundle := fun i => A'.bundle (e i)
      pairwise_disjoint := fun i j hij => A'.pairwise_disjoint (fun h => hij (e.injective h)) }
  refine ⟨A, ?_, ?_⟩
  · rw [PartialAlloc.isComplete_iff]
    intro g
    obtain ⟨a, ha⟩ := (A'.isComplete_iff).mp hA'_comp g
    exact ⟨e.symm a, by simpa [A] using ha⟩
  · intro i j S hS hcardS
    have h := hA'_ef2x0 (e i) (e j) S hS hcardS
    simpa [val', A] using h

/-- **4-Agent Complete Exact `EF2X0` Theorem (Additive Valuations)**:
Every 4-agent instance with nonnegative additive valuations over any linearly ordered cancelative
commutative monoid admits a complete `IsEF2X0` allocation. -/
theorem exists_complete_isEF2X0_four_additive [Fintype ι] [DecidableEq ι]
    [Fintype γ] [DecidableEq γ]
    [AddCommMonoid R] [LinearOrder R] [IsOrderedCancelAddMonoid R]
    (hcard : Fintype.card ι = 4)
    {v : ι → γ → R} (hv : NonnegVal v) :
    ∃ A : PartialAlloc ι γ, A.IsComplete ∧ IsEF2X0 (bundleVal v) A :=
  exists_complete_isEF2X0_four_cancelable hcard
    (monotoneVal_bundleVal hv) (cancelableVal_bundleVal v)

/-- **4-Agent Complete Exact `EF2X` Theorem (Additive Valuations)**:
Every 4-agent instance with nonnegative additive valuations admits a complete `IsEF2X` allocation. -/
theorem exists_complete_isEF2X_four_additive [Fintype ι] [DecidableEq ι]
    [Fintype γ] [DecidableEq γ]
    [AddCommMonoid R] [LinearOrder R] [IsOrderedCancelAddMonoid R]
    (hcard : Fintype.card ι = 4)
    {v : ι → γ → R} (hv : NonnegVal v) :
    ∃ A : PartialAlloc ι γ, A.IsComplete ∧ IsEF2X (bundleVal v) A := by
  obtain ⟨A, hcomp, hef2x0⟩ := exists_complete_isEF2X0_four_additive hcard hv
  exact ⟨A, hcomp, hef2x0.toIsEFkX⟩

end FourAgentsEF2X

/-! ## Section 5: Non-Vacuity & Separation Witnesses for Original Infinite Subclasses

We certify on concrete 4-agent, 4-good profiles over `ℕ` that our new infinite exact `EFX0`/`EFX`
subclasses (`IsAllButOneIDOAdditive`, `IsAllButOnePosIDO`, `IsRestrictedAdditive`,
`IsTwoOppositeOrderingsAdditive`, `IsTwoGoodTypes`) are all non-vacuous and genuinely extend
strictly beyond classical IDO, bivalued, and 2-type instances — and that `IsTwoOppositeOrderingsAdditive`
and `IsTwoGoodTypes` are strictly separated from `IsAllButOneIDOAdditive`. -/

section SeparationWitnesses

/-- Concrete 4-agent, 4-good instance in `IsAllButOneIDOAdditive` (3 IDO agents + 1 arbitrary agent
with reversed preferences) that is neither globally IDO nor bivalued, with 4 distinct agent vectors. -/
def witnessAllButOneIDOVal : Fin 4 → Fin 4 → ℕ
  | ⟨0, _⟩, ⟨0, _⟩ => 1  | ⟨0, _⟩, ⟨1, _⟩ => 5  | ⟨0, _⟩, ⟨2, _⟩ => 2  | ⟨0, _⟩, ⟨3, _⟩ => 10
  | ⟨1, _⟩, ⟨0, _⟩ => 10 | ⟨1, _⟩, ⟨1, _⟩ => 7  | ⟨1, _⟩, ⟨2, _⟩ => 4  | ⟨1, _⟩, ⟨3, _⟩ => 1
  | ⟨2, _⟩, ⟨0, _⟩ => 100 | ⟨2, _⟩, ⟨1, _⟩ => 30 | ⟨2, _⟩, ⟨2, _⟩ => 15 | ⟨2, _⟩, ⟨3, _⟩ => 2
  | ⟨3, _⟩, ⟨0, _⟩ => 20 | ⟨3, _⟩, ⟨1, _⟩ => 18 | ⟨3, _⟩, ⟨2, _⟩ => 5  | ⟨3, _⟩, ⟨3, _⟩ => 3

lemma witness_isAllButOneIDOAdditive_nonvacuous :
    (∃ a₀ π, IsAllButOneIDOAdditive witnessAllButOneIDOVal a₀ π) ∧
    (¬ ∃ e : Fin 4 ≃ Fin 4, ∀ i : Fin 4, ∀ p q : Fin 4, p ≤ q →
      witnessAllButOneIDOVal i (e q) ≤ witnessAllButOneIDOVal i (e p)) ∧
    (¬ ∃ a b : ℕ, ∀ i g, witnessAllButOneIDOVal i g = a ∨ witnessAllButOneIDOVal i g = b) := by
  refine ⟨⟨0, Equiv.refl (Fin 4), by unfold IsAllButOneIDOAdditive; decide⟩, ?_, ?_⟩
  · rintro ⟨e, he⟩
    rcases le_total (e.symm 0) (e.symm 3) with hle | hle
    · have h := he 0 (e.symm 0) (e.symm 3) hle
      simp only [Equiv.apply_symm_apply] at h
      exact absurd h (by decide)
    · have h := he 1 (e.symm 3) (e.symm 0) hle
      simp only [Equiv.apply_symm_apply] at h
      exact absurd h (by decide)
  · rintro ⟨a, b, hab⟩
    have h0 := hab 0 0
    have h1 := hab 0 1
    have h2 := hab 0 2
    simp [witnessAllButOneIDOVal] at h0 h1 h2
    omega

/-- Concrete 4-agent, 4-good instance in `IsRestrictedAdditive` (hence `IsAllButOnePosIDO`)
that is neither globally IDO nor bivalued. -/
def witnessRestrictedAdditiveVal : Fin 4 → Fin 4 → ℕ
  | ⟨0, _⟩, ⟨0, _⟩ => 10 | ⟨0, _⟩, ⟨1, _⟩ => 0 | ⟨0, _⟩, ⟨2, _⟩ => 4 | ⟨0, _⟩, ⟨3, _⟩ => 1
  | ⟨1, _⟩, ⟨0, _⟩ => 0  | ⟨1, _⟩, ⟨1, _⟩ => 7 | ⟨1, _⟩, ⟨2, _⟩ => 4 | ⟨1, _⟩, ⟨3, _⟩ => 0
  | ⟨2, _⟩, ⟨0, _⟩ => 10 | ⟨2, _⟩, ⟨1, _⟩ => 7 | ⟨2, _⟩, ⟨2, _⟩ => 0 | ⟨2, _⟩, ⟨3, _⟩ => 1
  | ⟨3, _⟩, ⟨0, _⟩ => 10 | ⟨3, _⟩, ⟨1, _⟩ => 0 | ⟨3, _⟩, ⟨2, _⟩ => 0 | ⟨3, _⟩, ⟨3, _⟩ => 1

lemma witness_isRestrictedAdditive_nonvacuous :
    IsRestrictedAdditive witnessRestrictedAdditiveVal ∧
    (¬ ∃ e : Fin 4 ≃ Fin 4, ∀ i : Fin 4, ∀ p q : Fin 4, p ≤ q →
      witnessRestrictedAdditiveVal i (e q) ≤ witnessRestrictedAdditiveVal i (e p)) ∧
    (¬ ∃ a b : ℕ, ∀ i g, witnessRestrictedAdditiveVal i g = a ∨ witnessRestrictedAdditiveVal i g = b) := by
  refine ⟨⟨fun g => match g with | ⟨0, _⟩ => 10 | ⟨1, _⟩ => 7 | ⟨2, _⟩ => 4 | ⟨3, _⟩ => 1,
    fun i g => by fin_cases i <;> fin_cases g <;> decide⟩, ?_, ?_⟩
  · rintro ⟨e, he⟩
    rcases le_total (e.symm 0) (e.symm 1) with hle | hle
    · have h := he 1 (e.symm 0) (e.symm 1) hle
      simp only [Equiv.apply_symm_apply] at h
      exact absurd h (by decide)
    · have h := he 0 (e.symm 1) (e.symm 0) hle
      simp only [Equiv.apply_symm_apply] at h
      exact absurd h (by decide)
  · rintro ⟨a, b, hab⟩
    have h0 := hab 0 0
    have h1 := hab 0 1
    have h2 := hab 0 2
    simp [witnessRestrictedAdditiveVal] at h0 h1 h2
    omega

/-- Concrete 4-agent, 4-good instance in `IsTwoOppositeOrderingsAdditive` (2 decreasing agents +
2 increasing agents) that is strictly outside `IsAllButOneIDOAdditive` and non-bivalued. -/
def witnessTwoOppositeVal : Fin 4 → Fin 4 → ℕ
  | ⟨0, _⟩, ⟨0, _⟩ => 10 | ⟨0, _⟩, ⟨1, _⟩ => 7  | ⟨0, _⟩, ⟨2, _⟩ => 4  | ⟨0, _⟩, ⟨3, _⟩ => 1
  | ⟨1, _⟩, ⟨0, _⟩ => 20 | ⟨1, _⟩, ⟨1, _⟩ => 11 | ⟨1, _⟩, ⟨2, _⟩ => 5  | ⟨1, _⟩, ⟨3, _⟩ => 2
  | ⟨2, _⟩, ⟨0, _⟩ => 1  | ⟨2, _⟩, ⟨1, _⟩ => 4  | ⟨2, _⟩, ⟨2, _⟩ => 8  | ⟨2, _⟩, ⟨3, _⟩ => 15
  | ⟨3, _⟩, ⟨0, _⟩ => 2  | ⟨3, _⟩, ⟨1, _⟩ => 5  | ⟨3, _⟩, ⟨2, _⟩ => 13 | ⟨3, _⟩, ⟨3, _⟩ => 30

lemma witness_isTwoOppositeOrderings_separated :
    (∃ isFwd π, IsTwoOppositeOrderingsAdditive witnessTwoOppositeVal isFwd π) ∧
    (¬ ∃ a₀ π, IsAllButOneIDOAdditive witnessTwoOppositeVal a₀ π) ∧
    (¬ ∃ a b : ℕ, ∀ i g, witnessTwoOppositeVal i g = a ∨ witnessTwoOppositeVal i g = b) := by
  refine ⟨⟨fun i => decide (i.val < 2), Equiv.refl (Fin 4), by decide, by decide⟩, ?_, ?_⟩
  · rintro ⟨a₀, e, he⟩
    have hexA : ∃ i : Fin 4, (i = 0 ∨ i = 1) ∧ i ≠ a₀ := by fin_cases a₀ <;> decide
    have hexB : ∃ j : Fin 4, (j = 2 ∨ j = 3) ∧ j ≠ a₀ := by fin_cases a₀ <;> decide
    obtain ⟨i, hiA, hia⟩ := hexA
    obtain ⟨j, hjB, hja⟩ := hexB
    rcases le_total (e.symm 0) (e.symm 3) with hle | hle
    · have h := he j hja (e.symm 0) (e.symm 3) hle
      simp only [Equiv.apply_symm_apply] at h
      rcases hjB with rfl | rfl <;> exact absurd h (by decide)
    · have h := he i hia (e.symm 3) (e.symm 0) hle
      simp only [Equiv.apply_symm_apply] at h
      rcases hiA with rfl | rfl <;> exact absurd h (by decide)
  · rintro ⟨a, b, hab⟩
    have h0 := hab 0 0
    have h1 := hab 0 1
    have h2 := hab 0 2
    simp [witnessTwoOppositeVal] at h0 h1 h2
    omega

/-- Concrete 4-agent, 4-good instance in `IsTwoGoodTypes` strictly outside `IsAllButOneIDOAdditive`. -/
def witnessTwoGoodTypesVal : Fin 4 → Fin 4 → ℕ
  | ⟨0, _⟩, ⟨0, _⟩ => 5 | ⟨0, _⟩, ⟨1, _⟩ => 5 | ⟨0, _⟩, ⟨2, _⟩ => 2  | ⟨0, _⟩, ⟨3, _⟩ => 2
  | ⟨1, _⟩, ⟨0, _⟩ => 9 | ⟨1, _⟩, ⟨1, _⟩ => 9 | ⟨1, _⟩, ⟨2, _⟩ => 1  | ⟨1, _⟩, ⟨3, _⟩ => 1
  | ⟨2, _⟩, ⟨0, _⟩ => 2 | ⟨2, _⟩, ⟨1, _⟩ => 2 | ⟨2, _⟩, ⟨2, _⟩ => 7  | ⟨2, _⟩, ⟨3, _⟩ => 7
  | ⟨3, _⟩, ⟨0, _⟩ => 3 | ⟨3, _⟩, ⟨1, _⟩ => 3 | ⟨3, _⟩, ⟨2, _⟩ => 11 | ⟨3, _⟩, ⟨3, _⟩ => 11

lemma witness_isTwoGoodTypes_separated :
    (∃ goodType, IsTwoGoodTypes witnessTwoGoodTypesVal goodType) ∧
    (¬ ∃ a₀ π, IsAllButOneIDOAdditive witnessTwoGoodTypesVal a₀ π) := by
  refine ⟨⟨fun g => decide (g.val < 2), by unfold IsTwoGoodTypes; decide⟩, ?_⟩
  · rintro ⟨a₀, e, he⟩
    have hexA : ∃ i : Fin 4, (i = 0 ∨ i = 1) ∧ i ≠ a₀ := by fin_cases a₀ <;> decide
    have hexB : ∃ j : Fin 4, (j = 2 ∨ j = 3) ∧ j ≠ a₀ := by fin_cases a₀ <;> decide
    obtain ⟨i, hiA, hia⟩ := hexA
    obtain ⟨j, hjB, hja⟩ := hexB
    rcases le_total (e.symm 0) (e.symm 2) with hle | hle
    · have h := he j hja (e.symm 0) (e.symm 2) hle
      simp only [Equiv.apply_symm_apply] at h
      rcases hjB with rfl | rfl <;> exact absurd h (by decide)
    · have h := he i hia (e.symm 2) (e.symm 0) hle
      simp only [Equiv.apply_symm_apply] at h
      rcases hiA with rfl | rfl <;> exact absurd h (by decide)

end SeparationWitnesses

end EfxGoods
