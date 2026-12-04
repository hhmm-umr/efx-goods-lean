/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import EfxGoods.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Monoid.Prod
public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.EquivFin

/-!
# Classical Pillars of Exact EFX0 for Indivisible Goods

This module establishes six foundational existence theorems for complete exact `EFX0` allocations,
together with reusable tools (`LexMinLt`, universal-zero dumping, and exact lexicographic
non-degeneracy perturbation in `R ×ₗ ℕ`):

1. **Identical monotone valuations** (Plaut–Roughgarden 2018, `leximin++`):
   `exists_complete_isEFX0_identical`, `exists_complete_isEFX0_identical_ge_min`,
   `exists_complete_isEFX0_identical_gt_min_of_unique_min`,
   `exists_complete_isEFX0_identical_additive`.
2. **Two agents (`n = 2`)** (Cut-and-Choose for arbitrary monotone valuations):
   `exists_complete_isEFX0_two_agents`, `exists_complete_isEFX0_two_agents_fin2`,
   `exists_complete_isEFX0_two_agents_additive`.
3. **Identical-Order (IDO) additive valuations** (Plaut–Roughgarden 2018):
   `exists_complete_isEFX0_IDO`.
4. **Binary (`{0, 1}`) and Bivalued (`{a, b}`) additive valuations** (Amanatidis et al. 2021):
   `exists_complete_isEFX0_binary`, `exists_complete_isEFX0_bivalued`.
5. **Lexicographic additive valuations** (Hosseini–Sikdar–Vaish–Xia 2021):
   `exists_complete_isEFX0_isPO_lexicographic` (simultaneously `IsEFX0` and `IsPO`).
6. **Two types of agents (`k = 2` distinct additive valuations)** (Mahara 2021):
   `exists_complete_isEFX0_twoTypes`.

Every valuation-class predicate is accompanied by an explicit nontrivial witness in Section 7.
-/

@[expose] public section

namespace EfxGoods

/-! ## Section 1: Small-Goods Case, `moveGood`, and `LexMinLt` Order -/

section SmallGoodsAndLexMin

variable {ι γ R α : Type*}

/-- Whenever there are at most as many goods as agents (`|γ| ≤ |ι|`), every monotone valuation
admits a complete `IsEFX0` allocation (giving each agent at most one good). -/
theorem exists_complete_isEFX0_of_card_le [Fintype ι] [Fintype γ] [DecidableEq ι] [DecidableEq γ]
    [Preorder R] {val : ι → Finset γ → R} (hmono : MonotoneVal val)
    (hcard : Fintype.card γ ≤ Fintype.card ι) :
    ∃ A : PartialAlloc ι γ, A.IsComplete ∧ IsEFX0 val A := by
  let eι := Fintype.equivFin ι
  let eγ := Fintype.equivFin γ
  let owner : γ → ι := fun g => eι.symm ⟨(eγ g).1, lt_of_lt_of_le (eγ g).2 hcard⟩
  have hinj : Function.Injective owner := by
    intro g₁ g₂ h
    have hfin : (⟨(eγ g₁).1, lt_of_lt_of_le (eγ g₁).2 hcard⟩ : Fin (Fintype.card ι)) =
        ⟨(eγ g₂).1, lt_of_lt_of_le (eγ g₂).2 hcard⟩ := eι.symm.injective h
    have hval : (eγ g₁).1 = (eγ g₂).1 := congrArg (Fin.val : Fin (Fintype.card ι) → ℕ) hfin
    exact eγ.injective (Fin.ext hval)
  refine ⟨PartialAlloc.ofOwner owner, PartialAlloc.isComplete_ofOwner owner, ?_⟩
  intro i j g hg
  have hbundle : (PartialAlloc.ofOwner owner).bundle j = {g} := by
    ext x
    simp only [PartialAlloc.mem_bundle_ofOwner, Finset.mem_singleton]
    have hgj : owner g = j := (PartialAlloc.mem_bundle_ofOwner owner j g).mp hg
    exact ⟨fun hx => hinj (hx.trans hgj.symm), fun hx => hx ▸ hgj⟩
  rw [hbundle, Finset.sdiff_self]
  exact hmono i (Finset.empty_subset _)

/-- Move a single good `g ∈ A.bundle j` from agent `j` to agent `i` (`i ≠ j`). -/
def moveGood [DecidableEq ι] [DecidableEq γ] (A : PartialAlloc ι γ)
    (i j : ι) (g : γ) (hij : i ≠ j) (hg : g ∈ A.bundle j) : PartialAlloc ι γ where
  bundle k :=
    if k = i then insert g (A.bundle i)
    else if k = j then (A.bundle j).erase g
    else A.bundle k
  pairwise_disjoint k₁ k₂ hne := by
    dsimp only
    have hdisj := fun a b (hab : a ≠ b) => A.pairwise_disjoint hab
    have hg_not : ∀ k, k ≠ j → g ∉ A.bundle k := fun k hkj =>
      Finset.disjoint_left.mp (hdisj j k hkj.symm) hg
    by_cases hk1i : k₁ = i <;> by_cases hk2i : k₂ = i
    · exact absurd (hk1i.trans hk2i.symm) hne
    · subst hk1i
      by_cases hk2j : k₂ = j
      · subst hk2j
        simp only [ite_true, hij.symm, ite_false, Finset.disjoint_insert_left]
        exact ⟨Finset.notMem_erase g _, (hdisj _ _ hij).mono_right (Finset.erase_subset g _)⟩
      · simp only [ite_true, hk2i, hk2j, ite_false, Finset.disjoint_insert_left]
        exact ⟨hg_not k₂ hk2j, hdisj _ _ hne⟩
    · subst hk2i
      by_cases hk1j : k₁ = j
      · subst hk1j
        simp only [hij.symm, ite_false, ite_true, Finset.disjoint_insert_right]
        exact ⟨Finset.notMem_erase g _, (hdisj _ _ hij.symm).mono_left (Finset.erase_subset g _)⟩
      · simp only [hk1i, hk1j, ite_false, ite_true, Finset.disjoint_insert_right]
        exact ⟨hg_not k₁ hk1j, hdisj _ _ hne⟩
    · by_cases hk1j : k₁ = j <;> by_cases hk2j : k₂ = j
      · exact absurd (hk1j.trans hk2j.symm) hne
      · subst hk1j
        simp only [hk1i, hk2i, hk2j, ite_false, ite_true]
        exact (hdisj _ _ hne).mono_left (Finset.erase_subset g _)
      · subst hk2j
        simp only [hk1i, hk2i, hk1j, ite_false, ite_true]
        exact (hdisj _ _ hne).mono_right (Finset.erase_subset g _)
      · simp only [hk1i, hk2i, hk1j, hk2j, ite_false]
        exact hdisj _ _ hne

@[simp]
lemma bundle_moveGood_self [DecidableEq ι] [DecidableEq γ] (A : PartialAlloc ι γ)
    (i j : ι) (g : γ) (hij : i ≠ j) (hg : g ∈ A.bundle j) :
    (moveGood A i j g hij hg).bundle i = insert g (A.bundle i) := by
  simp [moveGood]

@[simp]
lemma bundle_moveGood_src [DecidableEq ι] [DecidableEq γ] (A : PartialAlloc ι γ)
    (i j : ι) (g : γ) (hij : i ≠ j) (hg : g ∈ A.bundle j) :
    (moveGood A i j g hij hg).bundle j = (A.bundle j).erase g := by
  simp [moveGood, hij.symm]

@[simp]
lemma bundle_moveGood_other [DecidableEq ι] [DecidableEq γ] (A : PartialAlloc ι γ)
    (i j : ι) (g : γ) (hij : i ≠ j) (hg : g ∈ A.bundle j) {k : ι} (hki : k ≠ i) (hkj : k ≠ j) :
    (moveGood A i j g hij hg).bundle k = A.bundle k := by
  simp [moveGood, hki, hkj]

lemma allocated_moveGood [Fintype ι] [DecidableEq ι] [DecidableEq γ] (A : PartialAlloc ι γ)
    (i j : ι) (g : γ) (hij : i ≠ j) (hg : g ∈ A.bundle j) :
    (moveGood A i j g hij hg).allocated = A.allocated := by
  ext x
  simp only [PartialAlloc.mem_allocated_iff]
  constructor
  · rintro ⟨k, hk⟩
    by_cases hki : k = i
    · subst hki
      rw [bundle_moveGood_self] at hk
      rcases Finset.mem_insert.mp hk with rfl | hx
      · exact ⟨j, hg⟩
      · exact ⟨k, hx⟩
    · by_cases hkj : k = j
      · subst hkj
        rw [bundle_moveGood_src] at hk
        exact ⟨k, Finset.erase_subset g _ hk⟩
      · rw [bundle_moveGood_other _ _ _ _ _ _ hki hkj] at hk
        exact ⟨k, hk⟩
  · rintro ⟨k, hk⟩
    by_cases hxg : x = g
    · subst hxg
      exact ⟨i, by simp⟩
    · by_cases hki : k = i
      · subst hki
        exact ⟨k, by simp [hk]⟩
      · by_cases hkj : k = j
        · subst hkj
          exact ⟨k, by simp [hxg, hk]⟩
        · exact ⟨k, by simp [hki, hkj, hk]⟩

lemma pool_moveGood [Fintype ι] [Fintype γ] [DecidableEq ι] [DecidableEq γ] (A : PartialAlloc ι γ)
    (i j : ι) (g : γ) (hij : i ≠ j) (hg : g ∈ A.bundle j) :
    (moveGood A i j g hij hg).pool = A.pool := by
  simp [PartialAlloc.pool, allocated_moveGood]

lemma isComplete_moveGood [Fintype ι] [Fintype γ] [DecidableEq ι] [DecidableEq γ]
    (A : PartialAlloc ι γ) (i j : ι) (g : γ) (hij : i ≠ j) (hg : g ∈ A.bundle j) :
    (moveGood A i j g hij hg).IsComplete ↔ A.IsComplete := by
  simp [PartialAlloc.IsComplete, pool_moveGood]

/-- Strict `leximin` comparison of score vectors `f, g : ι → α` without sorting lists:
`LexMinLt f g` holds iff at the smallest score `x` where the multiplicity profiles of `f` and `g`
differ, `g` places strictly fewer agents at `x` than `f` does. -/
def LexMinLt [Fintype ι] [LinearOrder α] (f g : ι → α) : Prop :=
  ∃ x : α,
    (∀ y : α, y < x →
      (Finset.univ.filter (fun k => f k = y)).card =
      (Finset.univ.filter (fun k => g k = y)).card) ∧
    (Finset.univ.filter (fun k => g k = x)).card <
    (Finset.univ.filter (fun k => f k = x)).card

lemma lexMinLt_irrefl [Fintype ι] [LinearOrder α] (f : ι → α) : ¬ LexMinLt f f := by
  rintro ⟨_, _, hlt⟩
  exact lt_irrefl _ hlt

lemma lexMinLt_trans [Fintype ι] [LinearOrder α] {f g h : ι → α}
    (hfg : LexMinLt f g) (hgh : LexMinLt g h) : LexMinLt f h := by
  obtain ⟨x₁, heq₁, hlt₁⟩ := hfg
  obtain ⟨x₂, heq₂, hlt₂⟩ := hgh
  rcases lt_trichotomy x₁ x₂ with h12 | rfl | h21
  · refine ⟨x₁, fun y hy => (heq₁ y hy).trans (heq₂ y (lt_trans hy h12)), ?_⟩
    rw [← heq₂ x₁ h12]
    exact hlt₁
  · exact ⟨x₁, fun y hy => (heq₁ y hy).trans (heq₂ y hy), lt_trans hlt₂ hlt₁⟩
  · refine ⟨x₂, fun y hy => (heq₁ y (lt_trans hy h21)).trans (heq₂ y hy), ?_⟩
    rw [heq₁ x₂ h21]
    exact hlt₂

lemma lexMinLt_acyclic [Fintype ι] [LinearOrder α] {β : Type*} (score : β → ι → α) :
    ∀ b : β, ¬ Relation.TransGen (fun a c => LexMinLt (score c) (score a)) b b := by
  have htrans : ∀ {a c : β},
      Relation.TransGen (fun u v => LexMinLt (score v) (score u)) a c →
      LexMinLt (score c) (score a) := by
    intro a c h
    induction h with
    | single hstep => exact hstep
    | tail _ hstep ih => exact lexMinLt_trans hstep ih
  intro b hloop
  exact lexMinLt_irrefl (score b) (htrans hloop)

/-- Every nonempty finite set `S : Finset β` contains a `LexMinLt`-maximal element. -/
lemma exists_lexMin_maximal [Fintype ι] [LinearOrder α] {β : Type*}
    (S : Finset β) (hne : S.Nonempty) (score : β → ι → α) :
    ∃ a ∈ S, ∀ b ∈ S, ¬ LexMinLt (score a) (score b) := by
  have : Nonempty {x // x ∈ S} := ⟨⟨hne.choose, hne.choose_spec⟩⟩
  let r : {x // x ∈ S} → {x // x ∈ S} → Prop := fun b a => LexMinLt (score a.1) (score b.1)
  have hacyc : ∀ x : {x // x ∈ S}, ¬ Relation.TransGen r x x :=
    lexMinLt_acyclic (fun (x : {x // x ∈ S}) => score x.1)
  obtain ⟨a, ha⟩ := exists_source_of_acyclic hacyc
  exact ⟨a.1, a.2, fun b hb => ha ⟨b, hb⟩⟩

/-- If `LexMinLt f g`, then the minimum of `f` is `≤` the minimum of `g`. -/
lemma inf'_le_of_lexMinLt [Fintype ι] [Nonempty ι] [LinearOrder α] {f g : ι → α}
    (h : LexMinLt f g) :
    Finset.univ.inf' Finset.univ_nonempty f ≤ Finset.univ.inf' Finset.univ_nonempty g := by
  by_contra hlt
  push Not at hlt
  obtain ⟨x, heq, hcard⟩ := h
  set mg := Finset.univ.inf' Finset.univ_nonempty g
  obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty g
  have hmg_pos : 0 < (Finset.univ.filter (fun k => g k = mg)).card :=
    Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj.symm⟩⟩
  have hmf_zero : ∀ y < Finset.univ.inf' Finset.univ_nonempty f,
      (Finset.univ.filter (fun k => f k = y)).card = 0 := by
    intro y hy
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro k _ hfk
    exact not_lt_of_ge (Finset.inf'_le f (Finset.mem_univ k)) (hfk ▸ hy)
  have hmg_zero : (Finset.univ.filter (fun k => f k = mg)).card = 0 := hmf_zero mg hlt
  rcases lt_trichotomy mg x with h1 | rfl | h2
  · have := heq mg h1
    omega
  · omega
  · have hx_lt : x < Finset.univ.inf' Finset.univ_nonempty f := lt_trans h2 hlt
    have := hmf_zero x hx_lt
    omega

/-- Helper for proving `LexMinLt f g` when only two agents `i ≠ j` change scores,
with `f i < g i`, `f i < f j`, and `f i < g j`. -/
lemma lexMinLt_of_two_change [Fintype ι] [DecidableEq ι] [LinearOrder α]
    {f g : ι → α} {i j : ι}
    (hi : f i < g i) (hj_old : f i < f j) (hj_new : f i < g j)
    (hother : ∀ k, k ≠ i → k ≠ j → g k = f k) :
    LexMinLt f g := by
  refine ⟨f i, ?_, ?_⟩
  · intro y hy
    congr 1
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hki : k = i
    · subst hki
      exact ⟨fun h => absurd h (ne_of_gt hy), fun h => absurd h (ne_of_gt (lt_trans hy hi))⟩
    · by_cases hkj : k = j
      · subst hkj
        exact ⟨fun h => absurd h (ne_of_gt (lt_trans hy hj_old)),
          fun h => absurd h (ne_of_gt (lt_trans hy hj_new))⟩
      · rw [hother k hki hkj]
  · apply Finset.card_lt_card
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨?_, ?_⟩
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
      by_cases hki : k = i
      · subst hki
        exact absurd hk (ne_of_gt hi)
      · by_cases hkj : k = j
        · subst hkj
          exact absurd hk (ne_of_gt hj_new)
        · rwa [hother k hki hkj] at hk
    · intro heq
      have hi_in : i ∈ Finset.univ.filter (fun k => f k = f i) := by simp
      rw [← heq] at hi_in
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi_in
      exact ne_of_gt hi hi_in

end SmallGoodsAndLexMin

/-! ## Section 2: Identical Monotone Valuations (`leximin++`, Plaut–Roughgarden 2018) -/

section IdenticalValuations

variable {ι γ R : Type*}

/-- All agents share the exact same set valuation function. -/
def IsIdenticalVal (val : ι → Finset γ → R) : Prop :=
  ∀ i j, val i = val j

/-- All agents share the exact same additive item valuation function. -/
def IsIdenticalAdditive (v : ι → γ → R) : Prop :=
  ∀ i j, v i = v j

/-- **Plaut–Roughgarden (2018) `leximin++` Improvement Theorem**:
Starting from any complete allocation `A₀` under a common monotone valuation `u : Finset γ → R`,
there exists a complete `IsEFX0` allocation `A` whose minimum bundle value is at least that of
`A₀` (and `A = A₀` or `A` strictly improves the `leximin++` score over `A₀`). -/
theorem exists_complete_isEFX0_identical_ge_min [Fintype ι] [Nonempty ι] [DecidableEq ι]
    [Fintype γ] [DecidableEq γ] [LinearOrder R]
    (u : Finset γ → R) (hmono : ∀ ⦃S T : Finset γ⦄, S ⊆ T → u S ≤ u T)
    (A₀ : PartialAlloc ι γ) (hA₀ : A₀.IsComplete) :
    ∃ A : PartialAlloc ι γ,
      A.IsComplete ∧
      IsEFX0 (fun (_ : ι) => u) A ∧
      minBundleVal (fun (_ : ι) => u) (Classical.arbitrary ι) A₀ ≤
        minBundleVal (fun (_ : ι) => u) (Classical.arbitrary ι) A := by
  classical
  let score : PartialAlloc ι γ → ι → R ×ₗ ℕ :=
    fun A k => toLex (u (A.bundle k), (A.bundle k).card)
  let S : Finset (PartialAlloc ι γ) :=
    Finset.univ.filter (fun A => A.IsComplete ∧ (A = A₀ ∨ LexMinLt (score A₀) (score A)))
  have hA₀_mem : A₀ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ A₀, hA₀, Or.inl rfl⟩
  obtain ⟨A, hA_mem, hA_max⟩ := exists_lexMin_maximal S ⟨A₀, hA₀_mem⟩ score
  obtain ⟨hA_comp, hA_ord⟩ := (Finset.mem_filter.mp hA_mem).2
  have hA_efx0 : IsEFX0 (fun (_ : ι) => u) A := by
    intro i j g hg
    by_contra hlt
    push Not at hlt
    have hij : i ≠ j := by
      intro heq
      subst heq
      exact not_lt_of_ge (hmono Finset.sdiff_subset) hlt
    let A' := moveGood A i j g hij hg
    have hA'_comp : A'.IsComplete := (isComplete_moveGood A i j g hij hg).mpr hA_comp
    have hg_not_i : g ∉ A.bundle i := Finset.disjoint_left.mp (A.pairwise_disjoint hij.symm) hg
    have hi_lt : score A i < score A' i := by
      dsimp only [score, A']
      rw [bundle_moveGood_self, Prod.Lex.lt_iff]
      have hle : u (A.bundle i) ≤ u (insert g (A.bundle i)) := hmono (Finset.subset_insert g _)
      rcases lt_or_eq_of_le hle with hlt' | heq'
      · exact Or.inl hlt'
      · refine Or.inr ⟨heq', ?_⟩
        simp only [ofLex_toLex]
        rw [Finset.card_insert_of_notMem hg_not_i]
        omega
    have hj_old_lt : score A i < score A j := by
      dsimp only [score]
      rw [Prod.Lex.lt_iff]
      exact Or.inl (lt_of_lt_of_le hlt (hmono Finset.sdiff_subset))
    have hj_new_lt : score A i < score A' j := by
      dsimp only [score, A']
      rw [bundle_moveGood_src, Prod.Lex.lt_iff]
      rw [Finset.sdiff_singleton_eq_erase] at hlt
      exact Or.inl hlt
    have hlex : LexMinLt (score A) (score A') :=
      lexMinLt_of_two_change hi_lt hj_old_lt hj_new_lt (fun k hki hkj => by
        dsimp only [score, A']
        rw [bundle_moveGood_other A i j g hij hg hki hkj])
    have hA'_ord : A' = A₀ ∨ LexMinLt (score A₀) (score A') := by
      rcases hA_ord with rfl | hlt0
      · exact Or.inr hlex
      · exact Or.inr (lexMinLt_trans hlt0 hlex)
    have hA'_mem : A' ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ A', hA'_comp, hA'_ord⟩
    exact hA_max A' hA'_mem hlex
  refine ⟨A, hA_comp, hA_efx0, ?_⟩
  rcases hA_ord with rfl | hlt0
  · exact le_rfl
  · have hmin_lex := inf'_le_of_lexMinLt hlt0
    obtain ⟨k₁, _, hk₁⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun k => u (A.bundle k))
    have hle_score : Finset.univ.inf' Finset.univ_nonempty (score A₀) ≤ score A k₁ :=
      le_trans hmin_lex (Finset.inf'_le (score A) (Finset.mem_univ k₁))
    obtain ⟨k₀, _, hk₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (score A₀)
    rw [hk₀] at hle_score
    have hfst : u (A₀.bundle k₀) ≤ u (A.bundle k₁) := by
      rcases Prod.Lex.le_iff.mp hle_score with hlt' | ⟨heq', _⟩
      · exact le_of_lt hlt'
      · exact le_of_eq heq'
    dsimp only [minBundleVal]
    rw [hk₁]
    exact le_trans (Finset.inf'_le (fun k => u (A₀.bundle k)) (Finset.mem_univ k₀)) hfst

/-- Strict-improvement version of `leximin++` (Akrami et al. Lemma 1):
if `u` is strictly monotone, `A₀` is NOT `IsEFX0` under `u`, and its minimum bundle value is
attained at a unique agent `k₀`, then there is a complete `IsEFX0` allocation `A` whose minimum
bundle value is STRICTLY greater than `u (A₀.bundle k₀)`. -/
theorem exists_complete_isEFX0_identical_gt_min_of_unique_min
    [Fintype ι] [Nonempty ι] [DecidableEq ι] [Fintype γ] [DecidableEq γ] [LinearOrder R]
    (u : Finset γ → R)
    (hmono : ∀ ⦃S T : Finset γ⦄, S ⊆ T → u S ≤ u T)
    (hsmono : ∀ (S : Finset γ) (g : γ), g ∉ S → u S < u (insert g S))
    (A₀ : PartialAlloc ι γ) (hA₀ : A₀.IsComplete)
    (hnot : ¬ IsEFX0 (fun (_ : ι) => u) A₀)
    (k₀ : ι) (huniq : ∀ k, k ≠ k₀ → u (A₀.bundle k₀) < u (A₀.bundle k)) :
    ∃ A : PartialAlloc ι γ,
      A.IsComplete ∧
      IsEFX0 (fun (_ : ι) => u) A ∧
      u (A₀.bundle k₀) < minBundleVal (fun (_ : ι) => u) (Classical.arbitrary ι) A := by
  unfold IsEFX0 at hnot
  push Not at hnot
  obtain ⟨i, j, g, hg, hlt⟩ := hnot
  have hmin_le : u (A₀.bundle k₀) ≤ u (A₀.bundle i) := by
    by_cases hi : i = k₀
    · subst hi; exact le_rfl
    · exact le_of_lt (huniq i hi)
  have hlt_k0 : u (A₀.bundle k₀) < u (A₀.bundle j \ {g}) := lt_of_le_of_lt hmin_le hlt
  have hkj : k₀ ≠ j := by
    intro heq
    subst heq
    exact not_lt_of_ge (hmono Finset.sdiff_subset) hlt_k0
  let A₁ := moveGood A₀ k₀ j g hkj hg
  have hA₁_comp : A₁.IsComplete := (isComplete_moveGood A₀ k₀ j g hkj hg).mpr hA₀
  have hA₁_gt : ∀ k, u (A₀.bundle k₀) < u (A₁.bundle k) := by
    intro k
    by_cases hk1 : k = k₀
    · subst hk1
      rw [bundle_moveGood_self]
      have hg_not : g ∉ A₀.bundle k := Finset.disjoint_left.mp (A₀.pairwise_disjoint hkj.symm) hg
      exact hsmono (A₀.bundle k) g hg_not
    · by_cases hk2 : k = j
      · subst hk2
        rw [bundle_moveGood_src, ← Finset.sdiff_singleton_eq_erase]
        exact hlt_k0
      · rw [bundle_moveGood_other A₀ k₀ j g hkj hg hk1 hk2]
        exact huniq k hk1
  obtain ⟨A, hA_comp, hA_efx0, hA_min⟩ :=
    exists_complete_isEFX0_identical_ge_min u hmono A₁ hA₁_comp
  refine ⟨A, hA_comp, hA_efx0, lt_of_lt_of_le ?_ hA_min⟩
  obtain ⟨k, _, hk⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun k => u (A₁.bundle k))
  dsimp only [minBundleVal]
  rw [hk]
  exact hA₁_gt k

/-- **Pillar 1 — Identical Monotone Valuations (Plaut–Roughgarden 2018)**:
Every finite instance with identical monotone valuations admits a complete exact `EFX0` allocation. -/
theorem exists_complete_isEFX0_identical [Fintype ι] [Nonempty ι] [DecidableEq ι]
    [Fintype γ] [DecidableEq γ] [LinearOrder R]
    {val : ι → Finset γ → R} (hmono : MonotoneVal val) (hid : IsIdenticalVal val) :
    ∃ A : PartialAlloc ι γ, A.IsComplete ∧ IsEFX0 val A := by
  let i₀ := Classical.arbitrary ι
  obtain ⟨A₀, hA₀⟩ := PartialAlloc.exists_complete (ι := ι) (γ := γ)
  obtain ⟨A, hA_comp, hA_efx0, _⟩ :=
    exists_complete_isEFX0_identical_ge_min (val i₀) (fun S T h => hmono i₀ h) A₀ hA₀
  refine ⟨A, hA_comp, fun i j g hg => ?_⟩
  simpa [hid i i₀] using hA_efx0 i j g hg

/-- Identical nonnegative additive valuations admit a complete exact `EFX0` allocation. -/
theorem exists_complete_isEFX0_identical_additive [Fintype ι] [Nonempty ι] [DecidableEq ι]
    [Fintype γ] [DecidableEq γ] [AddCommMonoid R] [LinearOrder R] [IsOrderedAddMonoid R]
    {v : ι → γ → R} (hv : NonnegVal v) (hid : IsIdenticalAdditive v) :
    ∃ A : PartialAlloc ι γ, A.IsComplete ∧ IsEFX0 (bundleVal v) A :=
  exists_complete_isEFX0_identical (monotoneVal_bundleVal hv) (fun i j => by
    funext S
    simp [bundleVal, hid i j])

end IdenticalValuations

/-! ## Section 3: Two Agents (`n = 2`, Cut-and-Choose) -/

section TwoAgents

variable {ι γ R : Type*}

/-- **Pillar 2 — Two Agents (`n = 2`, Cut-and-Choose)**:
Any two-agent instance with arbitrary monotone valuations admits a complete exact `EFX0`
allocation (and in fact one where the second agent does not envy the first at all). -/
theorem exists_complete_isEFX0_two_agents [Fintype ι] [DecidableEq ι]
    [Fintype γ] [DecidableEq γ] [LinearOrder R]
    {val : ι → Finset γ → R} (hmono : MonotoneVal val) (hcard : Fintype.card ι = 2) :
    ∃ A : PartialAlloc ι γ, A.IsComplete ∧ IsEFX0 val A := by
  let e : Fin 2 ≃ ι := (Fintype.equivFinOfCardEq hcard).symm
  let i₀ : ι := e 0
  let i₁ : ι := e 1
  have hne : i₀ ≠ i₁ := fun h => by
    have := e.injective h
    omega
  have hall : ∀ k : ι, k = i₀ ∨ k = i₁ := by
    intro k
    have hlt := (e.symm k).2
    have hcases : (e.symm k).1 = 0 ∨ (e.symm k).1 = 1 := by omega
    rcases hcases with h0 | h1
    · left
      have : e.symm k = 0 := Fin.ext h0
      simpa [i₀] using (congrArg e this)
    · right
      have : e.symm k = 1 := Fin.ext h1
      simpa [i₁] using (congrArg e this)
  have : Nonempty ι := ⟨i₀⟩
  obtain ⟨A, hA_comp, hA_efx0⟩ :=
    exists_complete_isEFX0_identical (val := fun (_ : ι) => val i₀)
      (fun _ _ _ h => hmono i₀ h) (fun _ _ => rfl)
  by_cases hpref : val i₁ (A.bundle i₀) ≤ val i₁ (A.bundle i₁)
  · refine ⟨A, hA_comp, fun i j g hg => ?_⟩
    rcases hall i with rfl | rfl
    · exact hA_efx0 i₀ j g hg
    · rcases hall j with rfl | rfl
      · exact le_trans (hmono i₁ Finset.sdiff_subset) hpref
      · exact hmono i₁ Finset.sdiff_subset
  · push Not at hpref
    let B := A.permute (Equiv.swap i₀ i₁)
    refine ⟨B, (PartialAlloc.isComplete_permute A _).mpr hA_comp, fun i j g hg => ?_⟩
    rcases hall i with rfl | rfl
    · simpa [B] using hA_efx0 i₁ (Equiv.swap i₀ i₁ j) g hg
    · rcases hall j with rfl | rfl
      · simp only [B, PartialAlloc.bundle_permute, Equiv.swap_apply_left, Equiv.swap_apply_right]
        exact le_trans (hmono i₁ Finset.sdiff_subset) (le_of_lt hpref)
      · exact hmono i₁ Finset.sdiff_subset

/-- Specialization of `exists_complete_isEFX0_two_agents` to `Fin 2`. -/
theorem exists_complete_isEFX0_two_agents_fin2 [Fintype γ] [DecidableEq γ] [LinearOrder R]
    {val : Fin 2 → Finset γ → R} (hmono : MonotoneVal val) :
    ∃ A : PartialAlloc (Fin 2) γ, A.IsComplete ∧ IsEFX0 val A :=
  exists_complete_isEFX0_two_agents hmono (Fintype.card_fin 2)

/-- Additive specialization of `exists_complete_isEFX0_two_agents`. -/
theorem exists_complete_isEFX0_two_agents_additive [Fintype ι] [DecidableEq ι]
    [Fintype γ] [DecidableEq γ] [AddCommMonoid R] [LinearOrder R] [IsOrderedAddMonoid R]
    {v : ι → γ → R} (hv : NonnegVal v) (hcard : Fintype.card ι = 2) :
    ∃ A : PartialAlloc ι γ, A.IsComplete ∧ IsEFX0 (bundleVal v) A :=
  exists_complete_isEFX0_two_agents (monotoneVal_bundleVal hv) hcard

end TwoAgents

/-! ## Section 4: Identical-Order (IDO) Additive Valuations (Plaut–Roughgarden 2018) -/

section IDOValuations

variable {ι γ R : Type*}

/-- Identical-Order (IDO) additive valuations: there exists a single ordering `σ` of all goods
from most valuable to least valuable that every agent agrees on (`a ≤ b → v i (σ b) ≤ v i (σ a)`). -/
def IsIDO [Fintype γ] [LE R] (v : ι → γ → R) : Prop :=
  ∃ σ : Fin (Fintype.card γ) ≃ γ,
    ∀ i (a b : Fin (Fintype.card γ)), a ≤ b → v i (σ b) ≤ v i (σ a)

/-- **Pillar 3 — Identical-Order (IDO) Valuations (Plaut–Roughgarden 2018)**:
Every IDO nonnegative additive instance admits a complete exact `EFX0` allocation with an
acyclic envy graph (via envy-cycle elimination in non-increasing item order). -/
theorem exists_complete_isEFX0_IDO [Fintype ι] [Nonempty ι] [DecidableEq ι]
    [Fintype γ] [DecidableEq γ]
    [AddCommMonoid R] [LinearOrder R] [IsOrderedCancelAddMonoid R]
    {v : ι → γ → R} (hv : NonnegVal v) (hido : IsIDO v) :
    ∃ A : PartialAlloc ι γ,
      A.IsComplete ∧ IsEFX0 (bundleVal v) A ∧ EnvyAcyclic (bundleVal v) A := by
  obtain ⟨σ, hσ⟩ := hido
  have hprefix : ∀ t : ℕ, t ≤ Fintype.card γ →
      ∃ A : PartialAlloc ι γ,
        A.allocated = Finset.univ.filter (fun g => (σ.symm g).1 < t) ∧
        IsEFX0 (bundleVal v) A ∧
        EnvyAcyclic (bundleVal v) A := by
    intro t
    induction t with
    | zero =>
      intro _
      refine ⟨PartialAlloc.empty, ?_, isEFX0_empty _, ?_⟩
      · ext g; simp
      · intro x hloop
        obtain ⟨c, _, _, hpos, hcyc⟩ :=
          exists_simple_cycle_of_transGen (envies_irrefl _ _) hloop
        have := hcyc 0 hpos
        simp [Envies] at this
    | succ t ih =>
      intro ht
      obtain ⟨A, halloc, hEFX0, hacyc⟩ := ih (Nat.le_of_succ_le ht)
      let gₜ : γ := σ ⟨t, ht⟩
      have hgₜ_pool : gₜ ∈ A.pool := by
        rw [PartialAlloc.mem_pool_iff]
        intro i hi
        have hmem : gₜ ∈ A.allocated := (A.mem_allocated_iff gₜ).mpr ⟨i, hi⟩
        rw [halloc, Finset.mem_filter] at hmem
        simp [gₜ] at hmem
      obtain ⟨s, hs⟩ := exists_unenvied_of_envyAcyclic hacyc
      let C := A.give s gₜ hgₜ_pool
      have hC_ge : ∀ i, bundleVal v i (A.bundle i) ≤ bundleVal v i (C.bundle i) := by
        intro i
        by_cases his : i = s
        · subst his
          exact bundleVal_mono hv i (by simp [C])
        · simp [C, his]
      have hC_efx0 : IsEFX0 (bundleVal v) C := by
        intro i j h hh
        by_cases hjs : j = s
        · subst hjs
          rw [PartialAlloc.bundle_give_self] at hh
          have hgₜ_not : gₜ ∉ A.bundle j := A.not_mem_bundle_of_mem_pool hgₜ_pool j
          have hunenv : bundleVal v i (A.bundle j) ≤ bundleVal v i (A.bundle i) :=
            (isUnenvied_iff (bundleVal v) A j).mp hs i
          rcases Finset.mem_insert.mp hh with rfl | hh_old
          · have hsdiff : C.bundle j \ {gₜ} = A.bundle j := by
              rw [Finset.sdiff_singleton_eq_erase, PartialAlloc.bundle_give_self,
                Finset.erase_insert hgₜ_not]
            rw [hsdiff]
            exact le_trans hunenv (hC_ge i)
          · have hlt_idx : (σ.symm h).1 < t := by
              have hmem : h ∈ A.allocated := (A.mem_allocated_iff h).mpr ⟨j, hh_old⟩
              rw [halloc, Finset.mem_filter] at hmem
              exact hmem.2
            have hv_le : v i gₜ ≤ v i h := by
              have hle_fin : σ.symm h ≤ ⟨t, ht⟩ := Fin.le_def.mpr (Nat.le_of_lt hlt_idx)
              simpa [gₜ] using hσ i (σ.symm h) ⟨t, ht⟩ hle_fin
            have hhg : h ≠ gₜ := fun heq => hgₜ_not (heq ▸ hh_old)
            have hsdiff : C.bundle j \ {h} = insert gₜ ((A.bundle j).erase h) := by
              ext x
              simp only [C, PartialAlloc.bundle_give_self, Finset.mem_sdiff, Finset.mem_insert,
                Finset.mem_singleton, Finset.mem_erase]
              constructor
              · rintro ⟨rfl | hx, hxh⟩
                · exact Or.inl rfl
                · exact Or.inr ⟨hxh, hx⟩
              · rintro (rfl | ⟨hxh, hx⟩)
                · exact ⟨Or.inl rfl, hhg.symm⟩
                · exact ⟨Or.inr hx, hxh⟩
            have hgₜ_not_er : gₜ ∉ (A.bundle j).erase h :=
              fun hm => hgₜ_not (Finset.erase_subset h _ hm)
            rw [hsdiff, bundleVal_insert v i hgₜ_not_er]
            have hstep1 : v i gₜ + bundleVal v i ((A.bundle j).erase h) ≤
                bundleVal v i (A.bundle j) := by
              rw [← bundleVal_erase_add v i hh_old, add_comm]
              exact add_le_add_right hv_le _
            exact le_trans hstep1 (le_trans hunenv (hC_ge i))
        · rw [PartialAlloc.bundle_give_ne A s gₜ hgₜ_pool hjs] at hh ⊢
          exact le_trans (hEFX0 i j h hh) (hC_ge i)
      obtain ⟨τ, himp, hB_acyc⟩ := envyCycleElimination (bundleVal v) C
      refine ⟨C.permute τ, ?_, hC_efx0.permute himp, hB_acyc⟩
      rw [PartialAlloc.allocated_permute]
      ext x
      simp only [PartialAlloc.mem_allocated_iff, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨k, hk⟩
        by_cases hks : k = s
        · subst hks
          rw [PartialAlloc.bundle_give_self] at hk
          rcases Finset.mem_insert.mp hk with rfl | hx_old
          · simp [gₜ]
          · have hmem : x ∈ A.allocated := (A.mem_allocated_iff x).mpr ⟨k, hx_old⟩
            rw [halloc, Finset.mem_filter] at hmem
            omega
        · rw [PartialAlloc.bundle_give_ne A s gₜ hgₜ_pool hks] at hk
          have hmem : x ∈ A.allocated := (A.mem_allocated_iff x).mpr ⟨k, hk⟩
          rw [halloc, Finset.mem_filter] at hmem
          omega
      · intro hx
        rcases Nat.lt_succ_iff_lt_or_eq.mp hx with hlt | heq
        · have hmem : x ∈ A.allocated := by
            rw [halloc]
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ x, hlt⟩
          obtain ⟨k, hk⟩ := (A.mem_allocated_iff x).mp hmem
          refine ⟨k, ?_⟩
          by_cases hks : k = s
          · subst hks; simp [C, hk]
          · simp [C, hks, hk]
        · have hxeq : x = gₜ := by
            have : σ.symm x = ⟨t, ht⟩ := Fin.ext heq
            simpa [gₜ] using congrArg σ this
          subst hxeq
          exact ⟨s, by simp [C]⟩
  obtain ⟨A, halloc, hEFX0, hacyc⟩ := hprefix (Fintype.card γ) le_rfl
  refine ⟨A, ?_, hEFX0, hacyc⟩
  rw [PartialAlloc.IsComplete, PartialAlloc.pool, halloc]
  ext g
  simp

end IDOValuations

/-! ## Section 5: Binary (`{0, 1}`) & Bivalued (`{a, b}`) Additive Valuations (Amanatidis et al. 2021) -/

section BivaluedValuations

variable {ι γ R : Type*}

/-- Bivalued additive valuations: every item value lies in `{a, b}`. -/
def IsBivalued (v : ι → γ → R) (a b : R) : Prop :=
  ∀ i g, v i g = a ∨ v i g = b

/-- Binary additive valuations: every item value is `0` or `1`. -/
abbrev IsBinary [Zero R] [One R] (v : ι → γ → R) : Prop :=
  IsBivalued v 0 1

/-- **Universal-Zero Dumping Lemma**: given any partial `IsEFX0` allocation whose unallocated
pool consists solely of goods valued at `0` by every agent, dumping the entire pool onto an
unenvied agent (after envy-cycle elimination) yields a complete `IsEFX0` allocation. -/
theorem dump_universal_zeros_preserves_isEFX0 [Fintype ι] [Nonempty ι] [DecidableEq ι]
    [Fintype γ] [DecidableEq γ]
    [AddCommMonoid R] [LinearOrder R] [IsOrderedCancelAddMonoid R]
    {v : ι → γ → R} (hv : NonnegVal v) {A : PartialAlloc ι γ}
    (hEFX0 : IsEFX0 (bundleVal v) A)
    (hpool : ∀ g ∈ A.pool, ∀ i, v i g = 0) :
    ∃ C : PartialAlloc ι γ, C.IsComplete ∧ IsEFX0 (bundleVal v) C := by
  obtain ⟨σ, himp, hacyc⟩ := envyCycleElimination (bundleVal v) A
  let B := A.permute σ
  have hB_efx0 : IsEFX0 (bundleVal v) B := hEFX0.permute himp
  have hB_pool : ∀ g ∈ B.pool, ∀ i, v i g = 0 := by
    simpa [B] using hpool
  obtain ⟨s, hs⟩ := exists_unenvied_of_envyAcyclic hacyc
  let C := B.replaceBundle s (B.bundle s ∪ B.pool) (fun j hjs => by
    rw [Finset.disjoint_union_left]
    exact ⟨B.pairwise_disjoint hjs.symm, (B.disjoint_bundle_pool j).symm⟩)
  have hval_eq : ∀ i k, bundleVal v i (C.bundle k) = bundleVal v i (B.bundle k) := by
    intro i k
    by_cases hks : k = s
    · subst hks
      rw [PartialAlloc.bundle_replaceBundle_self,
        bundleVal_union_of_disjoint v i (B.disjoint_bundle_pool k)]
      have hz : bundleVal v i B.pool = 0 :=
        Finset.sum_eq_zero (fun g hg => hB_pool g hg i)
      rw [hz, add_zero]
    · rw [PartialAlloc.bundle_replaceBundle_ne _ _ _ _ hks]
  refine ⟨C, ?_, ?_⟩
  · rw [PartialAlloc.isComplete_iff]
    intro g
    by_cases hg : g ∈ B.pool
    · exact ⟨s, by simp [C, hg]⟩
    · have hmem : g ∈ B.allocated := by
        have := B.allocated_union_pool
        have hgu : g ∈ B.allocated ∪ B.pool := by rw [this]; exact Finset.mem_univ g
        exact (Finset.mem_union.mp hgu).resolve_right hg
      obtain ⟨k, hk⟩ := (B.mem_allocated_iff g).mp hmem
      refine ⟨k, ?_⟩
      by_cases hks : k = s
      · subst hks; simp [C, hk]
      · simp [C, hks, hk]
  · intro i j g hg
    rw [hval_eq i i]
    by_cases hjs : j = s
    · subst hjs
      have h1 : bundleVal v i (C.bundle j \ {g}) ≤ bundleVal v i (C.bundle j) :=
        bundleVal_mono hv i Finset.sdiff_subset
      rw [hval_eq i j] at h1
      exact le_trans h1 ((isUnenvied_iff (bundleVal v) B j).mp hs i)
    · rw [PartialAlloc.bundle_replaceBundle_ne _ _ _ _ hjs] at hg ⊢
      exact hB_efx0 i j g hg

/-- Exact `EFX0` for binary `{0, b}` additive valuations (`0 < b`) via clean `LexMinLt`
maximization on valuable goods plus universal-zero dumping. -/
theorem exists_complete_isEFX0_zero_pos [Fintype ι] [Nonempty ι] [DecidableEq ι]
    [Fintype γ] [DecidableEq γ]
    [AddCommMonoid R] [LinearOrder R] [IsOrderedCancelAddMonoid R]
    {v : ι → γ → R} {b : R} (hb : 0 < b) (hbiv : IsBivalued v 0 b) :
    ∃ A : PartialAlloc ι γ, A.IsComplete ∧ IsEFX0 (bundleVal v) A := by
  classical
  have hv : NonnegVal v := fun i g => by
    rcases hbiv i g with h | h <;> simp [h, le_of_lt hb]
  let Mpos : Finset γ := Finset.univ.filter (fun g => ∃ i, v i g = b)
  let Clean : PartialAlloc ι γ → Prop :=
    fun A => A.allocated = Mpos ∧ ∀ i, ∀ g ∈ A.bundle i, v i g = b
  let S : Finset (PartialAlloc ι γ) := Finset.univ.filter Clean
  have hS_ne : S.Nonempty := by
    let owner : γ → Option ι := fun g =>
      if h : ∃ i, v i g = b then some h.choose else none
    let A₀ : PartialAlloc ι γ := {
      bundle := fun i => Finset.univ.filter (fun g => owner g = some i)
      pairwise_disjoint := fun i j hij => by
        dsimp only
        rw [Finset.disjoint_left]
        intro g hgi hgj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hgi hgj
        exact hij (Option.some.inj (hgi.symm.trans hgj))
    }
    refine ⟨A₀, Finset.mem_filter.mpr ⟨Finset.mem_univ A₀, ?_, ?_⟩⟩
    · ext g
      simp only [PartialAlloc.mem_allocated_iff, A₀, Mpos, owner, Finset.mem_filter,
        Finset.mem_univ, true_and]
      constructor
      · rintro ⟨i, hi⟩
        split_ifs at hi with h
        · exact h
      · intro h
        exact ⟨h.choose, by simp [h]⟩
    · intro i g hg
      simp only [A₀, owner, Finset.mem_filter, Finset.mem_univ, true_and] at hg
      split_ifs at hg with h
      · have heq : h.choose = i := Option.some.inj hg
        exact heq ▸ h.choose_spec
  let score : PartialAlloc ι γ → ι → ℕ := fun A k => (A.bundle k).card
  obtain ⟨A, hA_mem, hA_max⟩ := exists_lexMin_maximal S hS_ne score
  obtain ⟨hA_alloc, hA_clean⟩ := (Finset.mem_filter.mp hA_mem).2
  have hclean_val : ∀ i, bundleVal v i (A.bundle i) = (A.bundle i).card • b := by
    intro i
    unfold bundleVal
    rw [Finset.sum_congr rfl (fun g hg => hA_clean i g hg), Finset.sum_const]
  have hA_efx0 : IsEFX0 (bundleVal v) A := by
    intro i j g hg
    by_contra hlt
    push Not at hlt
    have hij : i ≠ j := by
      intro heq; subst heq
      exact not_lt_of_ge (bundleVal_mono hv i Finset.sdiff_subset) hlt
    let T : Finset γ := (A.bundle j \ {g}).filter (fun x => v i x = b)
    have hval_sdiff : bundleVal v i (A.bundle j \ {g}) = T.card • b := by
      unfold bundleVal
      rw [← Finset.sum_filter_add_sum_filter_not (A.bundle j \ {g}) (fun x => v i x = b)]
      have hzero : ∑ x ∈ (A.bundle j \ {g}).filter (fun x => ¬ v i x = b), v i x = 0 := by
        apply Finset.sum_eq_zero
        intro x hx
        have hne := (Finset.mem_filter.mp hx).2
        exact (hbiv i x).resolve_right hne
      rw [hzero, add_zero]
      have hconst : ∑ x ∈ T, v i x = ∑ _x ∈ T, b :=
        Finset.sum_congr rfl (fun x hx => (Finset.mem_filter.mp hx).2)
      rw [hconst, Finset.sum_const]
    rw [hclean_val i, hval_sdiff] at hlt
    have hcard_lt : (A.bundle i).card < T.card := by
      by_contra hge
      push Not at hge
      exact not_lt_of_ge (nsmul_le_nsmul_left (le_of_lt hb) hge) hlt
    have hT_ne : T.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨h, hhT⟩ := hT_ne
    have hh_sdiff : h ∈ A.bundle j \ {g} := (Finset.mem_filter.mp hhT).1
    have hh_j : h ∈ A.bundle j := Finset.sdiff_subset hh_sdiff
    have hh_val : v i h = b := (Finset.mem_filter.mp hhT).2
    have hg_not_T : g ∉ T := fun hm => (Finset.mem_sdiff.mp (Finset.mem_filter.mp hm).1).2
      (Finset.mem_singleton_self g)
    have hsub_j : insert g T ⊆ A.bundle j := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hxT
      · exact hg
      · exact Finset.sdiff_subset (Finset.mem_filter.mp hxT).1
    have hj_card : (A.bundle i).card + 2 ≤ (A.bundle j).card := by
      have hle := Finset.card_le_card hsub_j
      rw [Finset.card_insert_of_notMem hg_not_T] at hle
      omega
    let A' := moveGood A i j h hij hh_j
    have hA'_clean : Clean A' := by
      refine ⟨(allocated_moveGood A i j h hij hh_j).trans hA_alloc, ?_⟩
      intro k x hx
      by_cases hki : k = i
      · subst hki
        rw [bundle_moveGood_self] at hx
        rcases Finset.mem_insert.mp hx with rfl | hx_old
        · exact hh_val
        · exact hA_clean k x hx_old
      · by_cases hkj : k = j
        · subst hkj
          rw [bundle_moveGood_src] at hx
          exact hA_clean k x (Finset.erase_subset h _ hx)
        · rw [bundle_moveGood_other A i j h hij hh_j hki hkj] at hx
          exact hA_clean k x hx
    have hA'_mem : A' ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ A', hA'_clean⟩
    have hh_not_i : h ∉ A.bundle i := Finset.disjoint_left.mp (A.pairwise_disjoint hij.symm) hh_j
    have hlex : LexMinLt (score A) (score A') := by
      apply lexMinLt_of_two_change (i := i) (j := j)
      · dsimp only [score, A']
        rw [bundle_moveGood_self, Finset.card_insert_of_notMem hh_not_i]
        omega
      · dsimp only [score]; omega
      · dsimp only [score, A']
        rw [bundle_moveGood_src]
        have := Finset.card_erase_add_one hh_j
        omega
      · intro k hki hkj
        dsimp only [score, A']
        rw [bundle_moveGood_other A i j h hij hh_j hki hkj]
    exact hA_max A' hA'_mem hlex
  apply dump_universal_zeros_preserves_isEFX0 hv hA_efx0
  intro g hg i
  have hg_not_alloc : g ∉ A.allocated := by
    rw [PartialAlloc.pool, Finset.mem_sdiff] at hg
    exact hg.2
  rw [hA_alloc] at hg_not_alloc
  simp only [Mpos, Finset.mem_filter, Finset.mem_univ, true_and, not_exists] at hg_not_alloc
  exact (hbiv i g).resolve_right (hg_not_alloc i)

/-- **Pillar 4a — Binary (`{0, 1}`) Additive Valuations**:
Every binary additive instance admits a complete exact `EFX0` allocation. -/
theorem exists_complete_isEFX0_binary [Fintype ι] [Nonempty ι] [DecidableEq ι]
    [Fintype γ] [DecidableEq γ]
    [Semiring R] [LinearOrder R] [IsStrictOrderedRing R]
    {v : ι → γ → R} (hbin : IsBinary v) :
    ∃ A : PartialAlloc ι γ, A.IsComplete ∧ IsEFX0 (bundleVal v) A :=
  exists_complete_isEFX0_zero_pos zero_lt_one hbin

/-- **Pillar 4b — Strictly Positive Bivalued (`{a, b}`, `0 < a < b`) Additive Valuations**
(Amanatidis–Birmpas–Filos-Ratsikas–Hollender–Voudouris, EC 2021):
Every maximum Nash welfare (MNW) allocation is `EFX0` when `|ι| ≤ |γ|`. -/
theorem exists_complete_isEFX0_bivalued_pos [Fintype ι] [Nonempty ι] [DecidableEq ι]
    [Fintype γ] [DecidableEq γ]
    [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    {v : ι → γ → R} {a b : R} (ha : 0 < a) (hab : a < b) (hbiv : IsBivalued v a b) :
    ∃ A : PartialAlloc ι γ, A.IsComplete ∧ IsEFX0 (bundleVal v) A := by
  have hv_pos : PosVal v := fun i g => by
    rcases hbiv i g with h | h
    · exact h ▸ ha
    · exact h ▸ lt_trans ha hab
  have hv_nonneg : NonnegVal v := hv_pos.nonneg
  by_cases hcard : Fintype.card γ ≤ Fintype.card ι
  · exact exists_complete_isEFX0_of_card_le (monotoneVal_bundleVal hv_nonneg) hcard
  · push Not at hcard
    have hcard_le : Fintype.card ι ≤ Fintype.card γ := Nat.le_of_lt hcard
    let completeSet : Finset (PartialAlloc ι γ) := Finset.univ.filter PartialAlloc.IsComplete
    let eι := Fintype.equivFin ι
    let eγ := Fintype.equivFin γ
    let surjOwner : γ → ι := fun g =>
      if h : (eγ g).1 < Fintype.card ι then eι.symm ⟨(eγ g).1, h⟩ else Classical.arbitrary ι
    let A₀ := PartialAlloc.ofOwner surjOwner
    have hA₀_comp : A₀.IsComplete := PartialAlloc.isComplete_ofOwner surjOwner
    have hA₀_pos : ∀ i, 0 < bundleVal v i (A₀.bundle i) := by
      intro i
      let g₀ : γ := eγ.symm ⟨(eι i).1, lt_of_lt_of_le (eι i).2 hcard_le⟩
      have hg₀ : g₀ ∈ A₀.bundle i := by
        rw [PartialAlloc.mem_bundle_ofOwner]
        simp [surjOwner, g₀, (eι i).2]
      have hle : v i g₀ ≤ bundleVal v i (A₀.bundle i) := by
        simpa [bundleVal_singleton] using
          bundleVal_mono hv_nonneg i (Finset.singleton_subset_iff.mpr hg₀)
      exact lt_of_lt_of_le (hv_pos i g₀) hle
    let nash : PartialAlloc ι γ → R := fun A => ∏ i, bundleVal v i (A.bundle i)
    have hA₀_nash : 0 < nash A₀ := Finset.prod_pos (fun i _ => hA₀_pos i)
    have hne : completeSet.Nonempty := ⟨A₀, Finset.mem_filter.mpr ⟨Finset.mem_univ A₀, hA₀_comp⟩⟩
    obtain ⟨A, hA_mem, hA_max⟩ := completeSet.exists_max_image nash hne
    have hA_comp : A.IsComplete := (Finset.mem_filter.mp hA_mem).2
    have hA_nash_pos : 0 < nash A :=
      lt_of_lt_of_le hA₀_nash (hA_max A₀ (Finset.mem_filter.mpr ⟨Finset.mem_univ A₀, hA₀_comp⟩))
    have hA_pos : ∀ i, 0 < bundleVal v i (A.bundle i) := by
      intro i
      by_contra hle
      push Not at hle
      have hzero : bundleVal v i (A.bundle i) = 0 :=
        le_antisymm hle (bundleVal_nonneg hv_nonneg i (A.bundle i))
      have hprod0 : nash A = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i) hzero
      exact ne_of_gt hA_nash_pos hprod0
    refine ⟨A, hA_comp, ?_⟩
    intro i j g hg
    by_contra hlt
    push Not at hlt
    have hij : i ≠ j := by
      intro heq; subst heq
      exact not_lt_of_ge (bundleVal_mono hv_nonneg i Finset.sdiff_subset) hlt
    have hv_bounds : ∀ k t, a ≤ v k t ∧ v k t ≤ b := fun k t => by
      rcases hbiv k t with h | h <;> simp [h, le_of_lt hab]
    -- Helper: if `h ∈ A.bundle j` satisfies `v j h * u_i(X_i) < v i h * u_j(X_j \ {h})`,
    -- moving `h` from `j` to `i` strictly increases the Nash product.
    have hmove_contra : ∀ h ∈ A.bundle j,
        v j h * bundleVal v i (A.bundle i) < v i h * bundleVal v j ((A.bundle j).erase h) →
        False := by
      intro h hh hineq
      let A' := moveGood A i j h hij hh
      have hA'_mem : A' ∈ completeSet :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ A', (isComplete_moveGood A i j h hij hh).mpr hA_comp⟩
      have hh_not_i : h ∉ A.bundle i := Finset.disjoint_left.mp (A.pairwise_disjoint hij.symm) hh
      let rest : Finset ι := (Finset.univ.erase i).erase j
      have hrest_pos : 0 < ∏ k ∈ rest, bundleVal v k (A.bundle k) :=
        Finset.prod_pos (fun k _ => hA_pos k)
      have hrest_eq : ∏ k ∈ rest, bundleVal v k (A'.bundle k) =
          ∏ k ∈ rest, bundleVal v k (A.bundle k) := by
        apply Finset.prod_congr rfl
        intro k hk
        have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
        have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
        rw [bundle_moveGood_other A i j h hij hh hki hkj]
      have hprod_split : ∀ B : PartialAlloc ι γ,
          nash B = bundleVal v i (B.bundle i) * bundleVal v j (B.bundle j) *
            ∏ k ∈ rest, bundleVal v k (B.bundle k) := by
        intro B
        unfold nash
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
        have hj_in : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
        rw [← Finset.mul_prod_erase (Finset.univ.erase i) _ hj_in, mul_assoc]
      have hpair_lt : bundleVal v i (A.bundle i) * bundleVal v j (A.bundle j) <
          bundleVal v i (A'.bundle i) * bundleVal v j (A'.bundle j) := by
        rw [bundle_moveGood_self, bundle_moveGood_src, bundleVal_insert v i hh_not_i]
        have hj_add := bundleVal_erase_add v j hh
        rw [← hj_add]
        set x := bundleVal v i (A.bundle i)
        set y' := bundleVal v j ((A.bundle j).erase h)
        have hdiff : (v i h + x) * y' = x * y' + v i h * y' := by ring
        have hdiff2 : x * (y' + v j h) = x * y' + v j h * x := by ring
        rw [hdiff, hdiff2]
        exact add_lt_add_right hineq _
      have hnash_lt : nash A < nash A' := by
        rw [hprod_split A, hprod_split A', hrest_eq]
        exact mul_lt_mul_of_pos_right hpair_lt hrest_pos
      exact not_lt_of_ge (hA_max A' hA'_mem) hnash_lt
    -- Now find `h ∈ A.bundle j` satisfying the Nash-improvement inequality in 3 cases.
    rw [Finset.sdiff_singleton_eq_erase] at hlt
    by_cases hcase1 : ∃ h ∈ A.bundle j, v i h = b ∧ v j h = a
    · obtain ⟨h, hh, hvi, hvj⟩ := hcase1
      apply hmove_contra h hh
      rw [hvi, hvj]
      have hcross : ∀ t, a * v i t ≤ b * v j t := fun t => by
        have h1 : a * v i t ≤ a * b := mul_le_mul_of_nonneg_left (hv_bounds i t).2 (le_of_lt ha)
        have h2 : a * b ≤ b * v j t := by
          rw [mul_comm a b]
          exact mul_le_mul_of_nonneg_left (hv_bounds j t).1 (le_of_lt (lt_trans ha hab))
        exact le_trans h1 h2
      have hsum_le : a * bundleVal v i ((A.bundle j).erase g) ≤
          b * bundleVal v j ((A.bundle j).erase h) := by
        by_cases hhg : h = g
        · subst hhg
          unfold bundleVal
          rw [Finset.mul_sum, Finset.mul_sum]
          exact Finset.sum_le_sum (fun t _ => hcross t)
        · have hg_er : g ∈ (A.bundle j).erase h := Finset.mem_erase.mpr ⟨Ne.symm hhg, hg⟩
          have hh_er : h ∈ (A.bundle j).erase g := Finset.mem_erase.mpr ⟨hhg, hh⟩
          have her_eq : ((A.bundle j).erase h).erase g = ((A.bundle j).erase g).erase h :=
            Finset.erase_right_comm
          rw [← bundleVal_erase_add v j hg_er, ← bundleVal_erase_add v i hh_er,
            mul_add, mul_add, her_eq, hvi]
          have h1 : a * bundleVal v i (((A.bundle j).erase g).erase h) ≤
              b * bundleVal v j (((A.bundle j).erase g).erase h) := by
            unfold bundleVal
            rw [Finset.mul_sum, Finset.mul_sum]
            exact Finset.sum_le_sum (fun t _ => hcross t)
          have h2 : a * b ≤ b * v j g := by
            rw [mul_comm a b]
            exact mul_le_mul_of_nonneg_left (hv_bounds j g).1 (le_of_lt (lt_trans ha hab))
          exact add_le_add h1 h2
      exact lt_of_lt_of_le (mul_lt_mul_of_pos_left hlt ha) hsum_le
    · push Not at hcase1
      have hle_ij : ∀ t ∈ A.bundle j, v i t ≤ v j t := by
        intro t ht
        rcases hbiv i t with hi | hi
        · rw [hi]; exact (hv_bounds j t).1
        · rcases hbiv j t with hj | hj
          · exact absurd hj (hcase1 t ht hi)
          · rw [hi, hj]
      by_cases hcase2 : v i g = v j g
      · apply hmove_contra g hg
        rw [hcase2]
        have hsum_le : bundleVal v i ((A.bundle j).erase g) ≤
            bundleVal v j ((A.bundle j).erase g) :=
          Finset.sum_le_sum (fun t ht => hle_ij t (Finset.erase_subset g _ ht))
        exact mul_lt_mul_of_pos_left (lt_of_lt_of_le hlt hsum_le) (hv_pos j g)
      · have hgi_a : v i g = a := by
          rcases hbiv i g with hi | hi
          · exact hi
          · rcases hbiv j g with hj | hj
            · exact absurd hj (hcase1 g hg hi)
            · exact absurd (hi.trans hj.symm) hcase2
        have hgj_b : v j g = b := (hbiv j g).resolve_left (fun hj => hcase2 (hgi_a.trans hj.symm))
        by_cases hcase3 : ∃ h ∈ A.bundle j, v i h = v j h
        · obtain ⟨h, hh, heqh⟩ := hcase3
          have hhg : h ≠ g := fun heq => hcase2 (heq ▸ heqh)
          apply hmove_contra h hh
          rw [heqh]
          have hg_er : g ∈ (A.bundle j).erase h := Finset.mem_erase.mpr ⟨Ne.symm hhg, hg⟩
          have hh_er : h ∈ (A.bundle j).erase g := Finset.mem_erase.mpr ⟨hhg, hh⟩
          have her_eq : ((A.bundle j).erase h).erase g = ((A.bundle j).erase g).erase h :=
            Finset.erase_right_comm
          have hsum_le : bundleVal v i ((A.bundle j).erase g) ≤
              bundleVal v j ((A.bundle j).erase h) := by
            rw [← bundleVal_erase_add v j hg_er, ← bundleVal_erase_add v i hh_er, her_eq, hgj_b]
            have h1 : bundleVal v i (((A.bundle j).erase g).erase h) ≤
                bundleVal v j (((A.bundle j).erase g).erase h) :=
              Finset.sum_le_sum (fun t ht =>
                hle_ij t (Finset.erase_subset g _ (Finset.erase_subset h _ ht)))
            exact add_le_add h1 (hv_bounds i h).2
          exact mul_lt_mul_of_pos_left (lt_of_lt_of_le hlt hsum_le) (hv_pos j h)
        · push Not at hcase3
          apply hmove_contra g hg
          rw [hgi_a, hgj_b]
          have hprod_eq : b * bundleVal v i ((A.bundle j).erase g) =
              a * bundleVal v j ((A.bundle j).erase g) := by
            unfold bundleVal
            rw [Finset.mul_sum, Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro t ht
            have htj : t ∈ A.bundle j := Finset.erase_subset g _ ht
            have hne := hcase3 t htj
            have hti : v i t = a := by
              rcases hbiv i t with hi | hi
              · exact hi
              · rcases hbiv j t with hj | hj
                · exact absurd hj (hcase1 t htj hi)
                · exact absurd (hi.trans hj.symm) hne
            have htj_b : v j t = b := (hbiv j t).resolve_left (fun hj => hne (hti.trans hj.symm))
            rw [hti, htj_b, mul_comm]
          rw [← hprod_eq]
          exact mul_lt_mul_of_pos_left hlt (lt_trans ha hab)

/-- **Pillar 4 — Complete Bivalued (`{a, b}`) Additive Valuations (Amanatidis et al. 2021)**:
For ALL `0 ≤ a` and `0 ≤ b` (whether `a = b`, `a = 0`, `b = 0`, or `0 < a, b`), every bivalued
additive instance admits a complete exact `EFX0` allocation. -/
theorem exists_complete_isEFX0_bivalued [Fintype ι] [Nonempty ι] [DecidableEq ι]
    [Fintype γ] [DecidableEq γ]
    [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    {v : ι → γ → R} {a b : R} (ha : 0 ≤ a) (hb : 0 ≤ b) (hbiv : IsBivalued v a b) :
    ∃ A : PartialAlloc ι γ, A.IsComplete ∧ IsEFX0 (bundleVal v) A := by
  rcases lt_trichotomy a b with hab | rfl | hba
  · rcases lt_or_eq_of_le ha with ha_pos | rfl
    · exact exists_complete_isEFX0_bivalued_pos ha_pos hab hbiv
    · exact exists_complete_isEFX0_zero_pos hab hbiv
  · have hv : NonnegVal v := fun i g => by rcases hbiv i g with h | h <;> simp [h, ha]
    have hid : IsIdenticalAdditive v := fun i j => by
      funext g
      rcases hbiv i g with hi | hi <;> rcases hbiv j g with hj | hj <;> rw [hi, hj]
    exact exists_complete_isEFX0_identical_additive hv hid
  · have hbiv' : IsBivalued v b a := fun i g => (hbiv i g).symm
    rcases lt_or_eq_of_le hb with hb_pos | rfl
    · exact exists_complete_isEFX0_bivalued_pos hb_pos hba hbiv'
    · exact exists_complete_isEFX0_zero_pos hba hbiv'

end BivaluedValuations

/-! ## Section 6: Lexicographic Additive Valuations (`EFX0 + PO`, Hosseini et al. 2021) -/

section LexicographicValuations

variable {ι γ R : Type*}

/-- Lexicographic (super-increasing) additive valuations (Hosseini–Sikdar–Vaish–Xia 2021):
each agent `i` has a strict ranking `π : Fin |γ| ≃ γ` of goods such that every good `π k` is
strictly more valuable than all lower-ranked goods combined. -/
def IsLexicographic [Fintype γ] [AddCommMonoid R] [LT R] (v : ι → γ → R) : Prop :=
  ∀ i, ∃ π : Fin (Fintype.card γ) ≃ γ,
    ∀ k : Fin (Fintype.card γ),
      (∑ r ∈ Finset.univ.filter (fun r => k < r), v i (π r)) < v i (π k)

lemma posVal_of_isLexicographic [Fintype γ]
    [AddCommMonoid R] [PartialOrder R] [IsOrderedAddMonoid R]
    {v : ι → γ → R} (hv : NonnegVal v) (hlex : IsLexicographic v) :
    PosVal v := by
  intro i g
  obtain ⟨π, hπ⟩ := hlex i
  have hsum_nonneg : 0 ≤ ∑ r ∈ Finset.univ.filter (fun r => π.symm g < r), v i (π r) :=
    Finset.sum_nonneg (fun r _ => hv i (π r))
  have hlt := hπ (π.symm g)
  simpa using lt_of_le_of_lt hsum_nonneg hlt

lemma bundleVal_lt_of_all_ranked_after [Fintype γ] [DecidableEq γ]
    [AddCommMonoid R] [PartialOrder R] [IsOrderedAddMonoid R]
    {v : ι → γ → R} (hv : NonnegVal v) {i : ι} {π : Fin (Fintype.card γ) ≃ γ}
    (hπ : ∀ k : Fin (Fintype.card γ),
      (∑ r ∈ Finset.univ.filter (fun r => k < r), v i (π r)) < v i (π k))
    {g : γ} {S : Finset γ} (hS : ∀ h ∈ S, π.symm g < π.symm h) :
    bundleVal v i S < v i g := by
  have himg_sub : S.image π.symm ⊆ Finset.univ.filter (fun r => π.symm g < r) := by
    intro r hr
    obtain ⟨h, hhS, rfl⟩ := Finset.mem_image.mp hr
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS h hhS⟩
  have hsum_eq : bundleVal v i S = ∑ r ∈ S.image π.symm, v i (π r) := by
    unfold bundleVal
    rw [Finset.sum_image (fun a _ b _ hab => π.symm.injective hab)]
    apply Finset.sum_congr rfl
    intro x _
    simp
  rw [hsum_eq]
  have hle : ∑ r ∈ S.image π.symm, v i (π r) ≤
      ∑ r ∈ Finset.univ.filter (fun r => π.symm g < r), v i (π r) :=
    Finset.sum_le_sum_of_subset_of_nonneg himg_sub (fun r _ _ => hv i (π r))
  simpa using lt_of_le_of_lt hle (hπ (π.symm g))

/-- Auxiliary sequential singleton-draft builder for lexicographic valuations. -/
private noncomputable def lexBuild [Fintype ι] [DecidableEq ι] [Fintype γ] [DecidableEq γ]
    (eι : Fin (Fintype.card ι) ≃ ι) (π : ι → Fin (Fintype.card γ) ≃ γ) :
    (t : ℕ) → t ≤ Fintype.card ι - 1 → PartialAlloc ι γ
  | 0, _ => PartialAlloc.empty
  | t + 1, ht =>
    let prev := lexBuild eι π t (Nat.le_of_succ_le ht)
    let ag := eι ⟨t, by omega⟩
    if hne : prev.pool.Nonempty then
      let best := (prev.pool.exists_min_image (fun g => (π ag).symm g) hne).choose
      have hbest : best ∈ prev.pool :=
        (prev.pool.exists_min_image (fun g => (π ag).symm g) hne).choose_spec.1
      prev.give ag best hbest
    else
      prev

/-- **Pillar 5 — Lexicographic Additive Valuations (Hosseini–Sikdar–Vaish–Xia 2021)**:
Every nonnegative lexicographic additive instance admits a complete allocation that is
simultaneously exact `EFX0` AND Pareto optimal (`IsPO`). -/
theorem exists_complete_isEFX0_isPO_lexicographic [Fintype ι] [Nonempty ι] [DecidableEq ι]
    [Fintype γ] [DecidableEq γ]
    [AddCommMonoid R] [LinearOrder R] [IsOrderedCancelAddMonoid R]
    {v : ι → γ → R} (hv : NonnegVal v) (hlex : IsLexicographic v) :
    ∃ A : PartialAlloc ι γ, A.IsComplete ∧ IsEFX0 (bundleVal v) A ∧ IsPO (bundleVal v) A := by
  classical
  have hpos : PosVal v := posVal_of_isLexicographic hv hlex
  let n := Fintype.card ι
  have hn : 0 < n := Fintype.card_pos
  let eι : Fin n ≃ ι := (Fintype.equivFin ι).symm
  let π : ι → Fin (Fintype.card γ) ≃ γ := fun i => (hlex i).choose
  have hπ : ∀ i k, (∑ r ∈ Finset.univ.filter (fun r => k < r), v i (π i r)) < v i (π i k) :=
    fun i => (hlex i).choose_spec
  have hbuild_empty_after : ∀ (t : ℕ) (ht : t ≤ n - 1) (r : Fin n),
      t ≤ r.1 → (lexBuild eι π t ht).bundle (eι r) = ∅ := by
    intro t
    induction t with
    | zero => intro _ _ _; rfl
    | succ t ih =>
      intro ht r hr
      unfold lexBuild
      dsimp only
      have hne_ag : eι r ≠ eι ⟨t, by omega⟩ := fun h => by
        have hval := congrArg Fin.val (eι.injective h)
        dsimp only at hval
        omega
      split_ifs with hne
      · rw [PartialAlloc.bundle_give_ne _ _ _ _ hne_ag]
        exact ih (Nat.le_of_succ_le ht) r (by omega)
      · exact ih (Nat.le_of_succ_le ht) r (by omega)
  have hbuild_stable : ∀ (t : ℕ) (ht : t ≤ n - 1) (r : Fin n) (hr : r.1 < t),
      (lexBuild eι π t ht).bundle (eι r) = (lexBuild eι π (r.1 + 1) (by omega)).bundle (eι r) := by
    intro t
    induction t with
    | zero => intro _ r hr; omega
    | succ t ih =>
      intro ht r hr
      rcases Nat.lt_succ_iff_lt_or_eq.mp hr with hlt | heq
      · conv_lhs => unfold lexBuild; dsimp only
        have hne_ag : eι r ≠ eι ⟨t, by omega⟩ := fun h => by
          have hval := congrArg Fin.val (eι.injective h)
          dsimp only at hval
          omega
        split_ifs with hne
        · rw [PartialAlloc.bundle_give_ne _ _ _ _ hne_ag]
          exact ih (Nat.le_of_succ_le ht) r hlt
        · exact ih (Nat.le_of_succ_le ht) r hlt
      · congr 1
        simp only [heq]
  have hbuild_pool_mono : ∀ (t : ℕ) (ht : t ≤ n - 1) (s : ℕ) (hs : s ≤ t),
      (lexBuild eι π t ht).pool ⊆ (lexBuild eι π s (le_trans hs ht)).pool := by
    intro t
    induction t with
    | zero =>
      intro ht s hs
      have hs0 : s = 0 := by omega
      subst hs0
      exact Finset.Subset.rfl
    | succ t ih =>
      intro ht s hs
      rcases Nat.eq_or_lt_of_le hs with rfl | hlt
      · exact Finset.Subset.rfl
      · have hstep : (lexBuild eι π (t + 1) ht).pool ⊆
            (lexBuild eι π t (Nat.le_of_succ_le ht)).pool := by
          conv_lhs => unfold lexBuild; dsimp only
          split_ifs with hne
          · rw [PartialAlloc.pool_give]
            exact Finset.erase_subset _ _
          · exact Finset.Subset.rfl
        exact hstep.trans (ih (Nat.le_of_succ_le ht) s (Nat.le_of_lt_succ hlt))
  let pre := lexBuild eι π (n - 1) le_rfl
  let last : ι := eι ⟨n - 1, by omega⟩
  have hlast_empty : pre.bundle last = ∅ := hbuild_empty_after (n - 1) le_rfl ⟨n - 1, by omega⟩ le_rfl
  let A := pre.replaceBundle last pre.pool (fun j _ => (pre.disjoint_bundle_pool j).symm)
  have hA_comp : A.IsComplete := by
    rw [PartialAlloc.isComplete_iff]
    intro g
    by_cases hg : g ∈ pre.pool
    · exact ⟨last, by simp [A, hg]⟩
    · have hgu : g ∈ pre.allocated ∪ pre.pool := by
        rw [pre.allocated_union_pool]; exact Finset.mem_univ g
      have hmem : g ∈ pre.allocated := (Finset.mem_union.mp hgu).resolve_right hg
      obtain ⟨k, hk⟩ := (pre.mem_allocated_iff g).mp hmem
      have hkl : k ≠ last := fun heq => by rw [heq, hlast_empty] at hk; exact Finset.notMem_empty g hk
      exact ⟨k, by simp [A, hkl, hk]⟩
  have hA_prefix_bundle : ∀ (r : Fin n) (hr : r.1 < n - 1),
      A.bundle (eι r) = (lexBuild eι π (r.1 + 1) (by omega)).bundle (eι r) := by
    intro r hr
    have hne : eι r ≠ last := fun h => by
      have hval := congrArg Fin.val (eι.injective h)
      dsimp only at hval
      omega
    rw [PartialAlloc.bundle_replaceBundle_ne _ _ _ _ hne]
    exact hbuild_stable (n - 1) le_rfl r hr
  have hA_prefix_card : ∀ (r : Fin n), r.1 < n - 1 → (A.bundle (eι r)).card ≤ 1 := by
    intro r hr
    rw [hA_prefix_bundle r hr]
    unfold lexBuild
    dsimp only
    have hempty := hbuild_empty_after r.1 (by omega) r le_rfl
    split_ifs with hne
    · rw [PartialAlloc.bundle_give_self, hempty]
      simp
    · rw [hempty]; simp
  have hA_prefix_best : ∀ (r : Fin n) (hr : r.1 < n - 1) (g : γ),
      g ∈ A.bundle (eι r) →
      A.bundle (eι r) = {g} ∧
      ∀ h ∈ (lexBuild eι π r.1 (by omega)).pool, h ≠ g → (π (eι r)).symm g < (π (eι r)).symm h := by
    intro r hr g hg
    rw [hA_prefix_bundle r hr] at hg ⊢
    have hstep_eq : lexBuild eι π (r.1 + 1) (by omega) =
        let prev := lexBuild eι π r.1 (by omega)
        let ag := eι ⟨r.1, by omega⟩
        if hne : prev.pool.Nonempty then
          let best := (prev.pool.exists_min_image (fun x => (π ag).symm x) hne).choose
          have hbest : best ∈ prev.pool :=
            (prev.pool.exists_min_image (fun x => (π ag).symm x) hne).choose_spec.1
          prev.give ag best hbest
        else prev := by
      conv_lhs => unfold lexBuild
    rw [hstep_eq] at hg ⊢
    dsimp only at hg ⊢
    have hempty := hbuild_empty_after r.1 (by omega) r le_rfl
    split_ifs at hg ⊢ with hne
    · rw [PartialAlloc.bundle_give_self, hempty] at hg ⊢
      have hspec := ((lexBuild eι π r.1 (by omega)).pool.exists_min_image
        (fun x => (π (eι r)).symm x) hne).choose_spec
      have hgeq : g = ((lexBuild eι π r.1 (by omega)).pool.exists_min_image
          (fun x => (π (eι r)).symm x) hne).choose := by simpa using hg
      subst hgeq
      refine ⟨by simp, fun h hh hne_hg => ?_⟩
      have hle : (π (eι r)).symm _ ≤ (π (eι r)).symm h := hspec.2 h hh
      exact lt_of_le_of_ne hle (fun heq => hne_hg ((π (eι r)).symm.injective heq).symm)
    · rw [hempty] at hg
      exact absurd hg (Finset.notMem_empty g)
  have hA_efx0 : IsEFX0 (bundleVal v) A := by
    intro i j g hg
    by_cases hjl : j = last
    · rw [hjl] at hg ⊢
      by_cases hil : i = last
      · rw [hil]
        exact bundleVal_mono hv last Finset.sdiff_subset
      · let r := eι.symm i
        have hr_lt : r.1 < n - 1 := by
          have hne_r : r ≠ ⟨n - 1, by omega⟩ := fun h => hil (by simpa [r, last] using congrArg eι h)
          have hval : r.1 ≠ n - 1 := fun h => hne_r (Fin.ext h)
          omega
        have hg_pool : g ∈ (lexBuild eι π r.1 (by omega)).pool := by
          have hg_pre : g ∈ pre.pool := by simpa [A] using hg
          exact hbuild_pool_mono (n - 1) le_rfl r.1 (by omega) hg_pre
        have hpool_ne : (lexBuild eι π r.1 (by omega)).pool.Nonempty := ⟨g, hg_pool⟩
        have hi_ne : (A.bundle i).Nonempty := by
          have hi_eq : A.bundle i = (lexBuild eι π (r.1 + 1) (by omega)).bundle (eι r) := by
            simpa [r] using hA_prefix_bundle r hr_lt
          rw [hi_eq]
          unfold lexBuild
          dsimp only
          split_ifs with hne
          · rw [PartialAlloc.bundle_give_self]
            exact Finset.insert_nonempty _ _
          · exact absurd hpool_ne hne
        obtain ⟨gᵢ, hgᵢ⟩ := hi_ne
        have ⟨hbi_eq, hbi_best⟩ := hA_prefix_best r hr_lt gᵢ (by simpa [r] using hgᵢ)
        have hlt_last : bundleVal v i (A.bundle last) < v i gᵢ := by
          apply bundleVal_lt_of_all_ranked_after hv (hπ i)
          intro h hh
          have hh_pool : h ∈ (lexBuild eι π r.1 (by omega)).pool :=
            hbuild_pool_mono (n - 1) le_rfl r.1 (by omega) (by simpa [A] using hh)
          have hne_hg : h ≠ gᵢ := fun heq =>
            Finset.disjoint_left.mp (A.pairwise_disjoint hil) hgᵢ (heq ▸ hh)
          simpa [r] using hbi_best h hh_pool hne_hg
        have hbi_val : bundleVal v i (A.bundle i) = v i gᵢ := by
          have : A.bundle i = {gᵢ} := by simpa [r] using hbi_eq
          rw [this, bundleVal_singleton]
        rw [hbi_val]
        exact le_of_lt (lt_of_le_of_lt (bundleVal_mono hv i Finset.sdiff_subset) hlt_last)
    · let r := eι.symm j
      have hr_lt : r.1 < n - 1 := by
        have hne_r : r ≠ ⟨n - 1, by omega⟩ := fun h => hjl (by simpa [r, last] using congrArg eι h)
        have hval : r.1 ≠ n - 1 := fun h => hne_r (Fin.ext h)
        omega
      have hcard1 : (A.bundle j).card ≤ 1 := by simpa [r] using hA_prefix_card r hr_lt
      have hcard_eq : (A.bundle j).card = 1 :=
        le_antisymm hcard1 (Finset.card_pos.mpr ⟨g, hg⟩)
      obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hcard_eq
      have hgx : g = x := Finset.mem_singleton.mp (hx ▸ hg)
      rw [hx, hgx, Finset.sdiff_self, bundleVal_empty]
      exact bundleVal_nonneg hv i (A.bundle i)
  have hA_po : IsPO (bundleVal v) A := by
    rw [isPO_iff_eq]
    refine ⟨hA_comp, fun B hB_comp hB_ge => ?_⟩
    have hprefix_sub_nat : ∀ k : ℕ, ∀ hk : k < n - 1,
        A.bundle (eι ⟨k, by omega⟩) ⊆ B.bundle (eι ⟨k, by omega⟩) := by
      intro k
      induction k using Nat.strongRecOn with
      | ind k ih =>
        intro hk
        let r : Fin n := ⟨k, by omega⟩
        rcases (A.bundle (eι r)).eq_empty_or_nonempty with hemp | ⟨gᵣ, hgᵣ⟩
        · rw [hemp]; exact Finset.empty_subset _
        · have ⟨hbr_eq, hbr_best⟩ := hA_prefix_best r hk gᵣ hgᵣ
          rw [hbr_eq, Finset.singleton_subset_iff]
          by_contra hgᵣ_not
          have hB_pool : B.bundle (eι r) ⊆ (lexBuild eι π r.1 (by omega)).pool := by
            intro x hx
            rw [PartialAlloc.mem_pool_iff]
            intro m hmx
            let r' := eι.symm m
            have hr'_lt : r'.1 < r.1 := by
              by_contra hge
              push Not at hge
              have := hbuild_empty_after r.1 (by omega) r' hge
              rw [Equiv.apply_symm_apply] at this
              rw [this] at hmx
              exact Finset.notMem_empty x hmx
            have hmx_A : x ∈ A.bundle (eι r') := by
              rw [hA_prefix_bundle r' (by omega), ← hbuild_stable r.1 (by omega) r' hr'_lt]
              simpa [r'] using hmx
            have hmx_B : x ∈ B.bundle (eι r') := by
              have := ih r'.1 hr'_lt (by omega)
              simpa [r'] using this (by simpa [r'] using hmx_A)
            have hne_rr' : eι r ≠ eι r' := fun h => by
              have hval := congrArg Fin.val (eι.injective h)
              dsimp only [r] at hval hr'_lt
              omega
            exact Finset.disjoint_left.mp (B.pairwise_disjoint hne_rr') hx hmx_B
          have hlt_B : bundleVal v (eι r) (B.bundle (eι r)) < v (eι r) gᵣ := by
            apply bundleVal_lt_of_all_ranked_after hv (hπ (eι r))
            intro h hh
            exact hbr_best h (hB_pool hh) (fun heq => hgᵣ_not (heq ▸ hh))
          have hA_val : bundleVal v (eι r) (A.bundle (eι r)) = v (eι r) gᵣ := by
            rw [hbr_eq, bundleVal_singleton]
          exact not_lt_of_ge (hB_ge (eι r)) (hA_val ▸ hlt_B)
    have hprefix_sub : ∀ (r : Fin n), r.1 < n - 1 → A.bundle (eι r) ⊆ B.bundle (eι r) :=
      fun r hr => hprefix_sub_nat r.1 hr
    have hlast_sub : B.bundle last ⊆ A.bundle last := by
      intro x hx
      rw [PartialAlloc.bundle_replaceBundle_self, PartialAlloc.mem_pool_iff]
      intro k hkx
      let r := eι.symm k
      have hr_lt : r.1 < n - 1 := by
        by_contra hge
        push Not at hge
        have := hbuild_empty_after (n - 1) le_rfl r hge
        rw [Equiv.apply_symm_apply] at this
        exact Finset.notMem_empty x (this ▸ hkx)
      have hkx_A : x ∈ A.bundle (eι r) := by
        rw [hA_prefix_bundle r hr_lt, ← hbuild_stable (n - 1) le_rfl r hr_lt]
        simpa [r] using hkx
      have hkx_B : x ∈ B.bundle (eι r) := hprefix_sub r hr_lt hkx_A
      have hne_rl : last ≠ eι r := fun h => by
        have hval := congrArg Fin.val (eι.injective h)
        dsimp only [last] at hval
        omega
      exact Finset.disjoint_left.mp (B.pairwise_disjoint hne_rl) hx hkx_B
    have hlast_eq : B.bundle last = A.bundle last := by
      by_contra hne_last
      have hssub : B.bundle last ⊂ A.bundle last := Finset.ssubset_iff_subset_ne.mpr ⟨hlast_sub, hne_last⟩
      obtain ⟨g, hgA, hgB⟩ := Finset.exists_of_ssubset hssub
      have hlt : bundleVal v last (B.bundle last) < bundleVal v last (A.bundle last) := by
        have hsub2 : insert g (B.bundle last) ⊆ A.bundle last := Finset.insert_subset hgA hlast_sub
        have hle2 := bundleVal_mono hv last hsub2
        rw [bundleVal_insert v last hgB] at hle2
        exact lt_of_lt_of_le (lt_add_of_pos_left _ (hpos last g)) hle2
      exact not_lt_of_ge (hB_ge last) hlt
    have hall_sub : ∀ i, A.bundle i ⊆ B.bundle i := by
      intro i
      by_cases hil : i = last
      · rw [hil, hlast_eq]
      · let r := eι.symm i
        have hr_lt : r.1 < n - 1 := by
          have hne_r : r ≠ ⟨n - 1, by omega⟩ := fun h => hil (by simpa [r, last] using congrArg eι h)
          have hval : r.1 ≠ n - 1 := fun h => hne_r (Fin.ext h)
          omega
        simpa [r] using hprefix_sub r hr_lt
    have hall_eq : ∀ i, B.bundle i = A.bundle i := by
      have hsum_eq : ∑ i, (A.bundle i).card = ∑ i, (B.bundle i).card :=
        (A.sum_card_eq_of_isComplete hA_comp).trans (B.sum_card_eq_of_isComplete hB_comp).symm
      intro i
      by_contra hne_i
      have hssub : A.bundle i ⊂ B.bundle i := Finset.ssubset_iff_subset_ne.mpr ⟨hall_sub i, Ne.symm hne_i⟩
      have hsum_lt : ∑ k, (A.bundle k).card < ∑ k, (B.bundle k).card :=
        Finset.sum_lt_sum (fun k _ => Finset.card_le_card (hall_sub k))
          ⟨i, Finset.mem_univ i, Finset.card_lt_card hssub⟩
      exact ne_of_lt hsum_lt hsum_eq
    intro i
    rw [hall_eq i]
  exact ⟨A, hA_comp, hA_efx0, hA_po⟩

end LexicographicValuations

/-! ## Section 7: Exact Infinitesimal Perturbation (`R ×ₗ ℕ`) & Two Types of Agents (Mahara 2021) -/

section PerturbationAndTwoTypes

variable {ι γ R : Type*}

/-- Binary-encoding weight `∑ g ∈ S, 2 ^ (e.symm g)` used for exact infinitesimal non-degeneracy
perturbation in `R ×ₗ ℕ` (no division, no `ε`, no Archimedean assumption). -/
def binWeight [Fintype γ] (e : Fin (Fintype.card γ) ≃ γ) (S : Finset γ) : ℕ :=
  ∑ g ∈ S, 2 ^ (e.symm g).1

lemma sum_pow_two_lt (k : ℕ) : (∑ j ∈ Finset.range k, 2 ^ j) < 2 ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, pow_succ]
    omega

lemma binWeight_injective [Fintype γ] [DecidableEq γ] (e : Fin (Fintype.card γ) ≃ γ) :
    Function.Injective (binWeight e) := by
  intro S T hEq
  by_contra hne
  let D : Finset γ := (S \ T) ∪ (T \ S)
  have hD_ne : D.Nonempty := by
    by_contra hD_emp
    rw [Finset.not_nonempty_iff_eq_empty, Finset.union_eq_empty, Finset.sdiff_eq_empty_iff_subset,
      Finset.sdiff_eq_empty_iff_subset] at hD_emp
    exact hne (Finset.Subset.antisymm hD_emp.1 hD_emp.2)
  obtain ⟨gmax, hgmax_mem, hgmax_max⟩ := D.exists_max_image (fun g => (e.symm g).1) hD_ne
  let k := (e.symm gmax).1
  have hsplit : ∀ U V : Finset γ,
      binWeight e U = binWeight e (U ∩ V) + binWeight e (U \ V) := by
    intro U V
    have hdisj : Disjoint (U ∩ V) (U \ V) := Finset.disjoint_left.mpr fun x h1 h2 =>
      (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2
    have hunion : (U ∩ V) ∪ (U \ V) = U := by
      ext x
      simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
      tauto
    unfold binWeight
    rw [← Finset.sum_union hdisj, hunion]
  have hdiff_eq : binWeight e (S \ T) = binWeight e (T \ S) := by
    have h1 := hsplit S T
    have h2 := hsplit T S
    rw [Finset.inter_comm] at h2
    omega
  have hlt_bound : ∀ X : Finset γ, (∀ g ∈ X, (e.symm g).1 < k) → binWeight e X < 2 ^ k := by
    intro X hX
    have himg : X.image (fun g => (e.symm g).1) ⊆ Finset.range k := by
      intro n hn
      obtain ⟨g, hgX, rfl⟩ := Finset.mem_image.mp hn
      exact Finset.mem_range.mpr (hX g hgX)
    have hsum_eq : binWeight e X = ∑ n ∈ X.image (fun g => (e.symm g).1), 2 ^ n := by
      unfold binWeight
      rw [Finset.sum_image]
      intro a _ b _ hab
      exact e.symm.injective (Fin.ext hab)
    rw [hsum_eq]
    have hle : (∑ n ∈ X.image (fun g => (e.symm g).1), 2 ^ n) ≤ ∑ n ∈ Finset.range k, 2 ^ n :=
      Finset.sum_le_sum_of_subset_of_nonneg himg (fun _ _ _ => Nat.zero_le _)
    exact lt_of_le_of_lt hle (sum_pow_two_lt k)
  rcases Finset.mem_union.mp hgmax_mem with hg_ST | hg_TS
  · have hge : 2 ^ k ≤ binWeight e (S \ T) :=
      Finset.single_le_sum (f := fun g => 2 ^ (e.symm g).1) (fun _ _ => Nat.zero_le _) hg_ST
    have hlt : binWeight e (T \ S) < 2 ^ k := by
      apply hlt_bound
      intro g hg
      have hle := hgmax_max g (Finset.mem_union_right _ hg)
      have hne_g : g ≠ gmax := fun heq =>
        (Finset.mem_sdiff.mp hg).2 (heq ▸ (Finset.mem_sdiff.mp hg_ST).1)
      have hne_val : (e.symm g).1 ≠ k := fun h => hne_g (e.symm.injective (Fin.ext h))
      omega
    omega
  · have hge : 2 ^ k ≤ binWeight e (T \ S) :=
      Finset.single_le_sum (f := fun g => 2 ^ (e.symm g).1) (fun _ _ => Nat.zero_le _) hg_TS
    have hlt : binWeight e (S \ T) < 2 ^ k := by
      apply hlt_bound
      intro g hg
      have hle := hgmax_max g (Finset.mem_union_left _ hg)
      have hne_g : g ≠ gmax := fun heq =>
        (Finset.mem_sdiff.mp hg).2 (heq ▸ (Finset.mem_sdiff.mp hg_TS).1)
      have hne_val : (e.symm g).1 ≠ k := fun h => hne_g (e.symm.injective (Fin.ext h))
      omega
    omega

/-- Infinitesimal lexicographic perturbation of an additive valuation `v : ι → γ → R` into
`R ×ₗ ℕ`, making it strictly positive, additive, and non-degenerate while reflecting `IsEFX0`. -/
def pertVal [Fintype γ] (v : ι → γ → R) (e : Fin (Fintype.card γ) ≃ γ) (i : ι) (g : γ) :
    R ×ₗ ℕ :=
  toLex (v i g, 2 ^ (e.symm g).1)

/-- Infinitesimal lexicographic perturbation of a general monotone valuation
`val : ι → Finset γ → R` into `R ×ₗ ℕ`. -/
def pertMonotone [Fintype γ] (val : ι → Finset γ → R) (e : Fin (Fintype.card γ) ≃ γ)
    (i : ι) (S : Finset γ) : R ×ₗ ℕ :=
  toLex (val i S, binWeight e S)

lemma bundleVal_pertVal [Fintype γ] [AddCommMonoid R]
    (v : ι → γ → R) (e : Fin (Fintype.card γ) ≃ γ) (i : ι) (S : Finset γ) :
    bundleVal (pertVal v e) i S = toLex (bundleVal v i S, binWeight e S) := by
  classical
  unfold bundleVal pertVal binWeight
  induction S using Finset.induction_on with
  | empty => rfl
  | @insert g s hgs ih =>
    rw [Finset.sum_insert hgs, ih, Finset.sum_insert hgs, Finset.sum_insert hgs]
    rfl

lemma posVal_pertVal [Fintype γ] [Zero R] [LinearOrder R]
    {v : ι → γ → R} (hv : NonnegVal v) (e : Fin (Fintype.card γ) ≃ γ) :
    PosVal (pertVal v e) := by
  intro i g
  change toLex ((0 : R), (0 : ℕ)) < toLex (v i g, 2 ^ (e.symm g).1)
  rw [Prod.Lex.lt_iff]
  rcases lt_or_eq_of_le (hv i g) with hpos | heq
  · exact Or.inl hpos
  · exact Or.inr ⟨heq, Nat.two_pow_pos _⟩

lemma nondegenerate_pertMonotone [Fintype γ] [DecidableEq γ]
    (val : ι → Finset γ → R) (e : Fin (Fintype.card γ) ≃ γ) (i : ι) {S T : Finset γ}
    (h : S ≠ T) : pertMonotone val e i S ≠ pertMonotone val e i T := by
  intro heq
  have h2 : binWeight e S = binWeight e T := congrArg (fun p => (ofLex p).2) heq
  exact h (binWeight_injective e h2)

lemma nondegenerate_bundleVal_pertVal [Fintype γ] [DecidableEq γ] [AddCommMonoid R]
    (v : ι → γ → R) (e : Fin (Fintype.card γ) ≃ γ) (i : ι) {S T : Finset γ}
    (h : S ≠ T) : bundleVal (pertVal v e) i S ≠ bundleVal (pertVal v e) i T := by
  rw [bundleVal_pertVal, bundleVal_pertVal]
  exact nondegenerate_pertMonotone (bundleVal v) e i h

lemma monotoneVal_pertMonotone [Fintype γ] [LinearOrder R]
    {val : ι → Finset γ → R} (hmono : MonotoneVal val) (e : Fin (Fintype.card γ) ≃ γ) :
    MonotoneVal (pertMonotone val e) := by
  intro i S T hST
  dsimp only [pertMonotone]
  rw [Prod.Lex.le_iff]
  rcases lt_or_eq_of_le (hmono i hST) with hlt | heq
  · exact Or.inl hlt
  · exact Or.inr ⟨heq, Finset.sum_le_sum_of_subset_of_nonneg hST (fun _ _ _ => Nat.zero_le _)⟩

lemma strictMono_insert_pertMonotone [Fintype γ] [DecidableEq γ] [LinearOrder R]
    {val : ι → Finset γ → R} (hmono : MonotoneVal val) (e : Fin (Fintype.card γ) ≃ γ)
    (i : ι) (S : Finset γ) (g : γ) (hg : g ∉ S) :
    pertMonotone val e i S < pertMonotone val e i (insert g S) := by
  dsimp only [pertMonotone]
  rw [Prod.Lex.lt_iff]
  rcases lt_or_eq_of_le (hmono i (Finset.subset_insert g S)) with hlt | heq
  · exact Or.inl hlt
  · refine Or.inr ⟨heq, ?_⟩
    simp only [ofLex_toLex]
    unfold binWeight
    rw [Finset.sum_insert hg]
    have := Nat.two_pow_pos (e.symm g).1
    omega

lemma isEFX0_of_pertMonotone [Fintype γ] [DecidableEq γ] [LinearOrder R]
    {val : ι → Finset γ → R} {e : Fin (Fintype.card γ) ≃ γ} {A : PartialAlloc ι γ}
    (h : IsEFX0 (pertMonotone val e) A) : IsEFX0 val A := by
  intro i j g hg
  have hlex := h i j g hg
  rcases Prod.Lex.le_iff.mp hlex with hlt | ⟨heq, _⟩
  · exact le_of_lt hlt
  · exact le_of_eq heq

lemma isEFX0_of_pertVal [Fintype γ] [DecidableEq γ] [AddCommMonoid R] [LinearOrder R]
    {v : ι → γ → R} {e : Fin (Fintype.card γ) ≃ γ} {A : PartialAlloc ι γ}
    (h : IsEFX0 (bundleVal (pertVal v e)) A) : IsEFX0 (bundleVal v) A := by
  apply isEFX0_of_pertMonotone (e := e)
  intro i j g hg
  simpa [bundleVal_pertVal, pertMonotone] using h i j g hg

/-- Extract a simple (`Nodup`) directed path from `Relation.ReflTransGen r j i`. -/
lemma exists_nodup_path_of_reflTransGen {r : ι → ι → Prop} {j i : ι}
    (h : Relation.ReflTransGen r j i) :
    ∃ p : List ι, p.Nodup ∧ ∃ hlen : 0 < p.length,
      p[0]'hlen = j ∧
      p[p.length - 1]'(Nat.sub_lt hlen Nat.zero_lt_one) = i ∧
      ∀ k (hk : k + 1 < p.length), r p[k] p[k + 1] := by
  classical
  let IsWalk : List ι → Prop := fun p =>
    ∃ hlen : 0 < p.length,
      p[0]'hlen = j ∧
      p[p.length - 1]'(Nat.sub_lt hlen Nat.zero_lt_one) = i ∧
      ∀ k (hk : k + 1 < p.length), r p[k] p[k + 1]
  have hwalk : ∃ p : List ι, IsWalk p := by
    induction h with
    | refl =>
      exact ⟨[j], by simp, rfl, rfl, fun k hk => by simp at hk⟩
    | @tail b c _ hbc ih =>
      obtain ⟨p, hlen, h0, hlast, hsteps⟩ := ih
      refine ⟨p ++ [c], by simp, ?_, ?_, ?_⟩
      · rw [List.getElem_append_left hlen]; exact h0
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
  have hex : ∃ n : ℕ, ∃ p : List ι, p.length = n ∧ IsWalk p := by
    obtain ⟨p, hp⟩ := hwalk
    exact ⟨p.length, p, rfl, hp⟩
  obtain ⟨p, hplen, hlen, h0, hlast, hsteps⟩ := Nat.find_spec hex
  have hmin : ∀ p' : List ι, IsWalk p' → p.length ≤ p'.length := by
    intro p' hp'
    rw [hplen]
    exact Nat.find_min' hex ⟨p', rfl, hp'⟩
  have hnodup : p.Nodup := by
    rw [List.nodup_iff_injective_getElem]
    intro ⟨a, ha⟩ ⟨b, hb⟩ hab
    dsimp only at hab
    by_contra hne
    have hab_ne : a ≠ b := fun h => hne (Fin.ext h)
    wlog hlt : a < b generalizing a b
    · exact this b hb a ha hab.symm (fun h => hne h.symm) (Ne.symm hab_ne) (by omega)
    let q : List ι := p.take a ++ p.drop b
    have hq_len : q.length = a + (p.length - b) := by
      simp only [q, List.length_append, List.length_take, List.length_drop]
      omega
    have hq_pos : 0 < q.length := by omega
    have hq_get_lt : ∀ k (hk : k < a), q[k]'(by omega) = p[k]'(by omega) := by
      intro k hk
      simp only [q]
      rw [List.getElem_append_left (by simp; omega)]
      simp
    have hq_get_ge : ∀ k (hk1 : a ≤ k) (hk2 : k < q.length),
        q[k]'hk2 = p[b + (k - a)]'(by omega) := by
      intro k hk1 hk2
      simp only [q]
      have hta : (p.take a).length = a := by simp; omega
      rw [List.getElem_append_right (by omega)]
      simp only [hta, List.getElem_drop]
    have hq_walk : IsWalk q := by
      refine ⟨hq_pos, ?_, ?_, ?_⟩
      · by_cases ha0 : 0 < a
        · rw [hq_get_lt 0 ha0]; exact h0
        · have ha_eq : a = 0 := by omega
          subst ha_eq
          rw [hq_get_ge 0 (by omega) hq_pos]
          simp only [Nat.sub_zero, add_zero]
          rwa [← hab]
      · rw [hq_get_ge (q.length - 1) (by omega) (by omega)]
        have : b + (q.length - 1 - a) = p.length - 1 := by omega
        simp only [this]
        exact hlast
      · intro k hk
        by_cases hk1 : k + 1 < a
        · rw [hq_get_lt k (by omega), hq_get_lt (k + 1) hk1]
          exact hsteps k (by omega)
        · by_cases hka : k < a
          · have hkeq : k + 1 = a := by omega
            rw [hq_get_lt k hka, hq_get_ge (k + 1) (by omega) hk]
            have hidx : b + (k + 1 - a) = b := by omega
            simp only [hidx, ← hab]
            simpa [hkeq] using hsteps k (by omega)
          · rw [hq_get_ge k (by omega) (by omega), hq_get_ge (k + 1) (by omega) hk]
            have hidx : b + (k + 1 - a) = b + (k - a) + 1 := by omega
            simp only [hidx]
            exact hsteps (b + (k - a)) (by omega)
    have := hmin q hq_walk
    omega
  exact ⟨p, hnodup, hlen, h0, hlast, hsteps⟩

/-- Two types of agents (`k = 2` distinct additive valuation functions among arbitrary `n` agents). -/
def IsTwoTypeVal (v : ι → γ → R) : Prop :=
  ∃ (u₀ u₁ : γ → R), ∀ i : ι, v i = u₀ ∨ v i = u₁

/-- Core Pareto-improvement step of Mahara (2021) for non-degenerate 2-type additive instances
with at least two agents of each type. -/
private lemma mahara_pareto_step [Fintype ι] [DecidableEq ι] [Fintype γ] [DecidableEq γ]
    [AddCommMonoid M] [LinearOrder M] [IsOrderedCancelAddMonoid M]
    {v : ι → γ → M} (hpos : PosVal v)
    (hnd : ∀ i ⦃S T : Finset γ⦄, S ≠ T → bundleVal v i S ≠ bundleVal v i T)
    {u₀ u₁ : γ → M} {N₀ N₁ : Finset ι}
    (hN₀ : ∀ i ∈ N₀, v i = u₀) (hN₁ : ∀ i ∈ N₁, v i = u₁)
    (hpart : ∀ i : ι, i ∈ N₀ ∨ i ∈ N₁) (hdisjN : Disjoint N₀ N₁)
    (hcard0 : 2 ≤ N₀.card) (hcard1 : 2 ≤ N₁.card)
    {X : PartialAlloc ι γ} (hX_efx0 : IsEFX0 (bundleVal v) X)
    {g : γ} (hg : g ∈ X.pool) :
    ∃ Y : PartialAlloc ι γ, IsEFX0 (bundleVal v) Y ∧ ParetoDominates (bundleVal v) X Y := by
  classical
  let val := bundleVal v
  have hv_nonneg : NonnegVal v := hpos.nonneg
  have hmono : MonotoneVal val := monotoneVal_bundleVal hv_nonneg
  -- Case 1: Giving `g` directly to some agent preserves `IsEFX0`.
  by_cases hcase1 : ∃ i : ι, IsEFX0 val (X.give i g hg)
  · obtain ⟨i, hi_efx0⟩ := hcase1
    refine ⟨X.give i g hg, hi_efx0, ?_, i, ?_⟩
    · intro k
      by_cases hki : k = i
      · subst hki; exact hmono k (by simp)
      · simp [hki]
    · rw [PartialAlloc.bundle_give_self,
        bundleVal_insert v i (X.not_mem_bundle_of_mem_pool hg i)]
      exact lt_add_of_pos_left _ (hpos i g)
  push Not at hcase1
  -- Case 2: Envy graph has a cycle.
  by_cases hcase2 : ¬ EnvyAcyclic val X
  · unfold EnvyAcyclic at hcase2
    push Not at hcase2
    obtain ⟨x, hloop⟩ := hcase2
    obtain ⟨c, hnodup, _, hposc, hcyc⟩ :=
      exists_simple_cycle_of_transGen (envies_irrefl val X) hloop
    let Y := rotateCycle X c
    have himp : ∀ k, val k (X.bundle k) ≤ val k (Y.bundle k) :=
      rotateCycle_le hnodup ⟨hposc, hcyc⟩
    refine ⟨Y, hX_efx0.permute himp, himp, c[0]'hposc,
      rotateCycle_lt_of_mem hnodup ⟨hposc, hcyc⟩ (List.getElem_mem hposc)⟩
  push Not at hcase2
  -- Helper: minimum preferred subset of `S` for agent `i` when `val i (X.bundle i) < val i S`.
  let prefSubsets : ι → Finset γ → Finset (Finset γ) := fun i S =>
    S.powerset.filter (fun T => val i (X.bundle i) < val i T)
  have hpref_ne : ∀ i S, val i (X.bundle i) < val i S → (prefSubsets i S).Nonempty :=
    fun i S hlt => ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_powerset_self S, hlt⟩⟩
  let minPref : ∀ i S, val i (X.bundle i) < val i S → Finset γ := fun i S hlt =>
    ((prefSubsets i S).exists_min_image Finset.card (hpref_ne i S hlt)).choose
  have hminPref_sub : ∀ i S hlt, minPref i S hlt ⊆ S := fun i S hlt =>
    Finset.mem_powerset.mp (Finset.mem_filter.mp
      ((prefSubsets i S).exists_min_image Finset.card (hpref_ne i S hlt)).choose_spec.1).1
  have hminPref_lt : ∀ i S hlt, val i (X.bundle i) < val i (minPref i S hlt) := fun i S hlt =>
    (Finset.mem_filter.mp
      ((prefSubsets i S).exists_min_image Finset.card (hpref_ne i S hlt)).choose_spec.1).2
  have hminPref_min : ∀ i S hlt (Z : Finset γ), Z ⊆ S → val i (X.bundle i) < val i Z →
      (minPref i S hlt).card ≤ Z.card := fun i S hlt Z hZ hZlt =>
    ((prefSubsets i S).exists_min_image Finset.card (hpref_ne i S hlt)).choose_spec.2 Z
      (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hZ, hZlt⟩)
  -- Champion predicate: `i` champions `j` with respect to `insert g (X.bundle j)`.
  let Champions : ι → ι → Prop := fun i j =>
    ∃ hlt : val i (X.bundle i) < val i (insert g (X.bundle j)),
      ∀ k (hk : val k (X.bundle k) < val k (insert g (X.bundle j))),
        (minPref i (insert g (X.bundle j)) hlt).card ≤
          (minPref k (insert g (X.bundle j)) hk).card
  have hexists_champ : ∀ j : ι, ∃ i : ι, Champions i j := by
    intro j
    let envSet : Finset ι :=
      Finset.univ.filter (fun k => val k (X.bundle k) < val k (insert g (X.bundle j)))
    have hj_env : j ∈ envSet := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ j, ?_⟩
      dsimp only [val]
      rw [bundleVal_insert v j (X.not_mem_bundle_of_mem_pool hg j)]
      exact lt_add_of_pos_left _ (hpos j g)
    let kappa : ι → ℕ := fun k =>
      if hk : val k (X.bundle k) < val k (insert g (X.bundle j)) then
        (minPref k (insert g (X.bundle j)) hk).card
      else 0
    obtain ⟨i, hi_mem, hi_min⟩ := envSet.exists_min_image kappa ⟨j, hj_env⟩
    have hi_lt : val i (X.bundle i) < val i (insert g (X.bundle j)) :=
      (Finset.mem_filter.mp hi_mem).2
    refine ⟨i, hi_lt, fun k hk => ?_⟩
    have hk_mem : k ∈ envSet := Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩
    have := hi_min k hk_mem
    simpa [kappa, hi_lt, hk] using this
  -- Champion EFX-safety lemma.
  have hchamp_safe : ∀ {i j} (hlt : val i (X.bundle i) < val i (insert g (X.bundle j))),
      (∀ k (hk : val k (X.bundle k) < val k (insert g (X.bundle j))),
        (minPref i (insert g (X.bundle j)) hlt).card ≤
          (minPref k (insert g (X.bundle j)) hk).card) →
      ∀ k, ∀ h ∈ minPref i (insert g (X.bundle j)) hlt,
        val k (minPref i (insert g (X.bundle j)) hlt \ {h}) ≤ val k (X.bundle k) := by
    intro i j hlt hch k h hh
    by_contra hbad
    push Not at hbad
    have hsub : minPref i (insert g (X.bundle j)) hlt \ {h} ⊆ insert g (X.bundle j) :=
      Finset.sdiff_subset.trans (hminPref_sub i _ hlt)
    have hk_lt : val k (X.bundle k) < val k (insert g (X.bundle j)) :=
      lt_of_lt_of_le hbad (hmono k hsub)
    have h1 := hch k hk_lt
    have h2 := hminPref_min k _ hk_lt _ hsub hbad
    rw [Finset.sdiff_singleton_eq_erase] at h2
    have h3 := Finset.card_erase_add_one hh
    omega
  -- Case 3: Some champion `i` of `j` is reachable from `j` in the envy graph (includes self-champions).
  by_cases hcase3 : ∃ i j : ι, Champions i j ∧ Relation.ReflTransGen (Envies val X) j i
  · obtain ⟨i, j, ⟨hlt_ij, hch_ij⟩, hreach⟩ := hcase3
    obtain ⟨p, hnodup, hplen, hp0, hplast, hpsteps⟩ := exists_nodup_path_of_reflTransGen hreach
    let P := minPref i (insert g (X.bundle j)) hlt_ij
    have hP_sub : P ⊆ insert g (X.bundle j) := hminPref_sub i _ hlt_ij
    -- Define `nextOf k`: for `k = p[t]` (`t + 1 < p.length`), returns `p[t + 1]`; for `k ∉ p`, returns `k`.
    let nextOf : ι → ι := fun k =>
      if h : ∃ t : ℕ, ∃ ht : t + 1 < p.length, p[t]'(by omega) = k then
        p[h.choose + 1]'h.choose_spec.choose
      else k
    have hnext_path : ∀ t (ht : t + 1 < p.length), nextOf (p[t]'(by omega)) = p[t + 1]'ht := by
      intro t ht
      have hex : ∃ t' : ℕ, ∃ ht' : t' + 1 < p.length, p[t']'(by omega) = p[t]'(by omega) :=
        ⟨t, ht, rfl⟩
      dsimp only [nextOf]
      split_ifs with h
      · have heq_t : h.choose = t := by
          have hget := h.choose_spec.choose_spec
          have hinj := List.nodup_iff_injective_getElem.mp hnodup
          exact congrArg Fin.val (@hinj ⟨h.choose, by have := h.choose_spec.choose; omega⟩
            ⟨t, by omega⟩ hget)
        congr 1
        omega
      · exact absurd hex h
    have hnext_off : ∀ k, k ∉ p → nextOf k = k := by
      intro k hk
      have hnot : ¬ ∃ t : ℕ, ∃ ht : t + 1 < p.length, p[t]'(by omega) = k := by
        rintro ⟨t, ht, rfl⟩
        exact hk (List.getElem_mem _)
      simp [nextOf, hnot]
    have hnext_ne_j : ∀ k, k ≠ i → nextOf k ≠ j := by
      intro k hki
      by_cases hkp : k ∈ p
      · obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem hkp
        have ht1 : t + 1 < p.length := by
          by_contra hge
          have heq_last : t = p.length - 1 := by omega
          have : p[t]'ht = i := by simpa [heq_last] using hplast
          exact hki this
        rw [hnext_path t ht1, ← hp0]
        intro heq
        have hinj := List.nodup_iff_injective_getElem.mp hnodup
        have hval := congrArg Fin.val (@hinj ⟨t + 1, ht1⟩ ⟨0, hplen⟩ heq)
        dsimp only at hval
        omega
      · rw [hnext_off k hkp]
        intro heq
        subst heq
        exact hkp (hp0 ▸ List.getElem_mem hplen)
    have hnext_inj : ∀ k₁ k₂, k₁ ≠ i → k₂ ≠ i → nextOf k₁ = nextOf k₂ → k₁ = k₂ := by
      intro k₁ k₂ hk1i hk2i heq
      by_cases h1 : k₁ ∈ p <;> by_cases h2 : k₂ ∈ p
      · obtain ⟨t₁, ht1, rfl⟩ := List.getElem_of_mem h1
        obtain ⟨t₂, ht2, rfl⟩ := List.getElem_of_mem h2
        have ht1' : t₁ + 1 < p.length := by
          by_contra hge
          have heq_last : t₁ = p.length - 1 := by omega
          exact hk1i (by simpa [heq_last] using hplast)
        have ht2' : t₂ + 1 < p.length := by
          by_contra hge
          have heq_last : t₂ = p.length - 1 := by omega
          exact hk2i (by simpa [heq_last] using hplast)
        rw [hnext_path t₁ ht1', hnext_path t₂ ht2'] at heq
        have hinj := List.nodup_iff_injective_getElem.mp hnodup
        have hidx : t₁ + 1 = t₂ + 1 := congrArg Fin.val (@hinj ⟨t₁ + 1, ht1'⟩ ⟨t₂ + 1, ht2'⟩ heq)
        have : t₁ = t₂ := by omega
        subst this; rfl
      · obtain ⟨t₁, ht1, rfl⟩ := List.getElem_of_mem h1
        have ht1' : t₁ + 1 < p.length := by
          by_contra hge
          have heq_last : t₁ = p.length - 1 := by omega
          exact hk1i (by simpa [heq_last] using hplast)
        rw [hnext_path t₁ ht1', hnext_off k₂ h2] at heq
        exact absurd (heq ▸ List.getElem_mem ht1') h2
      · obtain ⟨t₂, ht2, rfl⟩ := List.getElem_of_mem h2
        have ht2' : t₂ + 1 < p.length := by
          by_contra hge
          have heq_last : t₂ = p.length - 1 := by omega
          exact hk2i (by simpa [heq_last] using hplast)
        rw [hnext_off k₁ h1, hnext_path t₂ ht2'] at heq
        exact absurd (heq.symm ▸ List.getElem_mem ht2') h1
      · rwa [hnext_off k₁ h1, hnext_off k₂ h2] at heq
    have hP_disj : ∀ u, u ≠ j → Disjoint P (X.bundle u) := by
      intro u huj
      apply Disjoint.mono_left hP_sub
      rw [Finset.disjoint_insert_left]
      exact ⟨X.not_mem_bundle_of_mem_pool hg u, X.pairwise_disjoint huj.symm⟩
    let Y : PartialAlloc ι γ := {
      bundle := fun k => if k = i then P else X.bundle (nextOf k)
      pairwise_disjoint := fun k₁ k₂ hne => by
        dsimp only
        by_cases hk1 : k₁ = i <;> by_cases hk2 : k₂ = i
        · exact absurd (hk1.trans hk2.symm) hne
        · subst hk1
          simp only [ite_true, hk2, ite_false]
          exact hP_disj (nextOf k₂) (hnext_ne_j k₂ hk2)
        · subst hk2
          simp only [hk1, ite_false, ite_true]
          exact (hP_disj (nextOf k₁) (hnext_ne_j k₁ hk1)).symm
        · simp only [hk1, hk2, ite_false]
          exact X.pairwise_disjoint (fun heq => hne (hnext_inj k₁ k₂ hk1 hk2 heq))
    }
    have hY_ge : ∀ k, val k (X.bundle k) ≤ val k (Y.bundle k) := by
      intro k
      by_cases hki : k = i
      · subst hki
        simp only [Y, ite_true]
        exact le_of_lt (hminPref_lt k _ hlt_ij)
      · simp only [Y, hki, ite_false]
        by_cases hkp : k ∈ p
        · obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem hkp
          have ht1 : t + 1 < p.length := by
            by_contra hge
            have heq_last : t = p.length - 1 := by omega
            exact hki (by simpa [heq_last] using hplast)
          rw [hnext_path t ht1]
          exact le_of_lt (hpsteps t ht1)
        · rw [hnext_off k hkp]
    have hY_efx0 : IsEFX0 val Y := by
      intro a b h hh
      by_cases hbi : b = i
      · subst hbi
        simp only [Y, ite_true] at hh ⊢
        exact le_trans (hchamp_safe hlt_ij hch_ij a h hh) (hY_ge a)
      · simp only [Y, hbi, ite_false] at hh ⊢
        exact le_trans (hX_efx0 a (nextOf b) h hh) (hY_ge a)
    refine ⟨Y, hY_efx0, hY_ge, i, ?_⟩
    simp only [Y, ite_true]
    exact hminPref_lt i _ hlt_ij
  push Not at hcase3
  -- From `¬ Case 1`: every bundle `X.bundle i` is nonempty!
  have hbundle_ne : ∀ i : ι, (X.bundle i).Nonempty := by
    intro i
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    apply hcase1 i
    intro a b h hh
    by_cases hbi : b = i
    · subst hbi
      rw [PartialAlloc.bundle_give_self, hemp] at hh ⊢
      have hgx : h = g := by simpa using hh
      rw [hgx]
      have hsdiff : insert g (∅ : Finset γ) \ {g} = ∅ := by simp
      rw [hsdiff]
      exact bundleVal_nonneg hv_nonneg a _
    · rw [PartialAlloc.bundle_give_ne X i g hg hbi] at hh ⊢
      have hge_a : val a (X.bundle a) ≤ val a ((X.give i g hg).bundle a) := by
        by_cases hai : a = i
        · subst hai; exact hmono a (by simp)
        · simp [hai]
      exact le_trans (hX_efx0 a b h hh) hge_a
  have hbundle_neq : ∀ {a b : ι}, a ≠ b → X.bundle a ≠ X.bundle b := by
    intro a b hab heq
    obtain ⟨x, hx⟩ := hbundle_ne a
    exact Finset.disjoint_left.mp (X.pairwise_disjoint hab) hx (heq ▸ hx)
  -- Pick `α₀` (minimum in `N₀`), `α₁` (second minimum in `N₀`), `β₀` (minimum in `N₁`), `β₁` (second minimum in `N₁`).
  have hN₀_ne : N₀.Nonempty := Finset.card_pos.mp (by omega)
  have hN₁_ne : N₁.Nonempty := Finset.card_pos.mp (by omega)
  let val₀ : Finset γ → M := fun S => ∑ x ∈ S, u₀ x
  let val₁ : Finset γ → M := fun S => ∑ x ∈ S, u₁ x
  have hval₀ : ∀ a ∈ N₀, ∀ S, val a S = val₀ S := fun a ha S => by
    simp [val, val₀, bundleVal, hN₀ a ha]
  have hval₁ : ∀ b ∈ N₁, ∀ S, val b S = val₁ S := fun b hb S => by
    simp [val, val₁, bundleVal, hN₁ b hb]
  obtain ⟨α₀, hα₀_mem, hα₀_min⟩ := N₀.exists_min_image (fun a => val₀ (X.bundle a)) hN₀_ne
  obtain ⟨β₀, hβ₀_mem, hβ₀_min⟩ := N₁.exists_min_image (fun b => val₁ (X.bundle b)) hN₁_ne
  have hN₀_er_ne : (N₀.erase α₀).Nonempty := by
    have := Finset.card_erase_add_one hα₀_mem
    exact Finset.card_pos.mp (by omega)
  have hN₁_er_ne : (N₁.erase β₀).Nonempty := by
    have := Finset.card_erase_add_one hβ₀_mem
    exact Finset.card_pos.mp (by omega)
  obtain ⟨α₁, hα₁_er, hα₁_min⟩ := (N₀.erase α₀).exists_min_image (fun a => val₀ (X.bundle a)) hN₀_er_ne
  obtain ⟨β₁, hβ₁_er, hβ₁_min⟩ := (N₁.erase β₀).exists_min_image (fun b => val₁ (X.bundle b)) hN₁_er_ne
  have hα₁_ne : α₁ ≠ α₀ := (Finset.mem_erase.mp hα₁_er).1
  have hα₁_mem : α₁ ∈ N₀ := (Finset.mem_erase.mp hα₁_er).2
  have hβ₁_ne : β₁ ≠ β₀ := (Finset.mem_erase.mp hβ₁_er).1
  have hβ₁_mem : β₁ ∈ N₁ := (Finset.mem_erase.mp hβ₁_er).2
  have hα₀_ne_β₀ : α₀ ≠ β₀ := fun heq => Finset.disjoint_left.mp hdisjN hα₀_mem (heq ▸ hβ₀_mem)
  have hα₀_lt_other : ∀ a ∈ N₀, a ≠ α₀ → val₀ (X.bundle α₀) < val₀ (X.bundle a) := by
    intro a ha hne
    have hle := hα₀_min a ha
    have hneq : val α₀ (X.bundle α₀) ≠ val α₀ (X.bundle a) := hnd α₀ (hbundle_neq hne.symm)
    rw [hval₀ α₀ hα₀_mem, hval₀ α₀ hα₀_mem] at hneq
    exact lt_of_le_of_ne hle hneq
  have hβ₀_lt_other : ∀ b ∈ N₁, b ≠ β₀ → val₁ (X.bundle β₀) < val₁ (X.bundle b) := by
    intro b hb hne
    have hle := hβ₀_min b hb
    have hneq : val β₀ (X.bundle β₀) ≠ val β₀ (X.bundle b) := hnd β₀ (hbundle_neq hne.symm)
    rw [hval₁ β₀ hβ₀_mem, hval₁ β₀ hβ₀_mem] at hneq
    exact lt_of_le_of_ne hle hneq
  -- Only `α₀` and `β₀` can be sources in the envy graph.
  have hsource_mem : ∀ s : ι, IsUnenvied val X s → s = α₀ ∨ s = β₀ := by
    intro s hs
    rcases hpart s with hs0 | hs1
    · left
      by_contra hne
      have hlt := hα₀_lt_other s hs0 hne
      have henv : Envies val X α₀ s := by
        unfold Envies
        rwa [hval₀ α₀ hα₀_mem, hval₀ α₀ hα₀_mem]
      exact hs α₀ henv
    · right
      by_contra hne
      have hlt := hβ₀_lt_other s hs1 hne
      have henv : Envies val X β₀ s := by
        unfold Envies
        rwa [hval₁ β₀ hβ₀_mem, hval₁ β₀ hβ₀_mem]
      exact hs β₀ henv
  -- Both `α₀` and `β₀` MUST be sources (otherwise there is a unique source, triggering Case 3).
  have hα₀_source : IsUnenvied val X α₀ := by
    by_contra hnot
    obtain ⟨i, hi_ch⟩ := hexists_champ β₀
    obtain ⟨s, hs, hreach⟩ := exists_unenvied_reaching_of_envyAcyclic hcase2 i
    rcases hsource_mem s hs with hs_eq | hs_eq
    · exact hnot (hs_eq ▸ hs)
    · exact hcase3 i β₀ hi_ch (hs_eq ▸ hreach)
  have hβ₀_source : IsUnenvied val X β₀ := by
    by_contra hnot
    obtain ⟨i, hi_ch⟩ := hexists_champ α₀
    obtain ⟨s, hs, hreach⟩ := exists_unenvied_reaching_of_envyAcyclic hcase2 i
    rcases hsource_mem s hs with hs_eq | hs_eq
    · exact hcase3 i α₀ hi_ch (hs_eq ▸ hreach)
    · exact hnot (hs_eq ▸ hs)
  -- Mahara Lemma 6: `X_{α₀} >_{α} X_{β₀}` and `X_{β₀} >_{β} X_{α₀}`.
  have hα₀_gt_β₀ : val₀ (X.bundle β₀) < val₀ (X.bundle α₀) := by
    have hle : val α₀ (X.bundle β₀) ≤ val α₀ (X.bundle α₀) :=
      (isUnenvied_iff val X β₀).mp hβ₀_source α₀
    have hneq : val α₀ (X.bundle β₀) ≠ val α₀ (X.bundle α₀) := hnd α₀ (hbundle_neq hα₀_ne_β₀.symm)
    rw [hval₀ α₀ hα₀_mem, hval₀ α₀ hα₀_mem] at hle hneq
    exact lt_of_le_of_ne hle hneq
  have hβ₀_gt_α₀ : val₁ (X.bundle α₀) < val₁ (X.bundle β₀) := by
    have hle : val β₀ (X.bundle α₀) ≤ val β₀ (X.bundle β₀) :=
      (isUnenvied_iff val X α₀).mp hα₀_source β₀
    have hneq : val β₀ (X.bundle α₀) ≠ val β₀ (X.bundle β₀) := hnd β₀ (hbundle_neq hα₀_ne_β₀)
    rw [hval₁ β₀ hβ₀_mem, hval₁ β₀ hβ₀_mem] at hle hneq
    exact lt_of_le_of_ne hle hneq
  -- Mahara Lemma 7: `α₀` champions `β₀` and `β₀` champions `α₀`.
  have hα₀_ch_β₀ : Champions α₀ β₀ := by
    obtain ⟨i, hi_lt, hi_ch⟩ := hexists_champ β₀
    rcases hpart i with hi0 | hi1
    · have hle_i : val₀ (X.bundle α₀) ≤ val₀ (X.bundle i) := hα₀_min i hi0
      have hα₀_lt : val α₀ (X.bundle α₀) < val α₀ (insert g (X.bundle β₀)) := by
        rw [hval₀ α₀ hα₀_mem, hval₀ α₀ hα₀_mem]
        rw [hval₀ i hi0, hval₀ i hi0] at hi_lt
        exact lt_of_le_of_lt hle_i hi_lt
      refine ⟨hα₀_lt, fun k hk => ?_⟩
      have hsub := hminPref_sub i _ hi_lt
      have hlt_sub : val α₀ (X.bundle α₀) < val α₀ (minPref i _ hi_lt) := by
        have h1 := hminPref_lt i _ hi_lt
        rw [hval₀ α₀ hα₀_mem, hval₀ α₀ hα₀_mem]
        rw [hval₀ i hi0, hval₀ i hi0] at h1
        exact lt_of_le_of_lt hle_i h1
      exact le_trans (hminPref_min α₀ _ hα₀_lt _ hsub hlt_sub) (hi_ch k hk)
    · -- Contradiction: `β₀` would be a self-champion!
      have hle_i : val₁ (X.bundle β₀) ≤ val₁ (X.bundle i) := hβ₀_min i hi1
      have hβ₀_lt : val β₀ (X.bundle β₀) < val β₀ (insert g (X.bundle β₀)) := by
        rw [hval₁ β₀ hβ₀_mem, hval₁ β₀ hβ₀_mem]
        rw [hval₁ i hi1, hval₁ i hi1] at hi_lt
        exact lt_of_le_of_lt hle_i hi_lt
      have hself : Champions β₀ β₀ := by
        refine ⟨hβ₀_lt, fun k hk => ?_⟩
        have hsub := hminPref_sub i _ hi_lt
        have hlt_sub : val β₀ (X.bundle β₀) < val β₀ (minPref i _ hi_lt) := by
          have h1 := hminPref_lt i _ hi_lt
          rw [hval₁ β₀ hβ₀_mem, hval₁ β₀ hβ₀_mem]
          rw [hval₁ i hi1, hval₁ i hi1] at h1
          exact lt_of_le_of_lt hle_i h1
        exact le_trans (hminPref_min β₀ _ hβ₀_lt _ hsub hlt_sub) (hi_ch k hk)
      exact absurd hself (fun h => hcase3 β₀ β₀ h .refl)
  have hβ₀_ch_α₀ : Champions β₀ α₀ := by
    obtain ⟨i, hi_lt, hi_ch⟩ := hexists_champ α₀
    rcases hpart i with hi0 | hi1
    · have hle_i : val₀ (X.bundle α₀) ≤ val₀ (X.bundle i) := hα₀_min i hi0
      have hα₀_lt : val α₀ (X.bundle α₀) < val α₀ (insert g (X.bundle α₀)) := by
        rw [hval₀ α₀ hα₀_mem, hval₀ α₀ hα₀_mem]
        rw [hval₀ i hi0, hval₀ i hi0] at hi_lt
        exact lt_of_le_of_lt hle_i hi_lt
      have hself : Champions α₀ α₀ := by
        refine ⟨hα₀_lt, fun k hk => ?_⟩
        have hsub := hminPref_sub i _ hi_lt
        have hlt_sub : val α₀ (X.bundle α₀) < val α₀ (minPref i _ hi_lt) := by
          have h1 := hminPref_lt i _ hi_lt
          rw [hval₀ α₀ hα₀_mem, hval₀ α₀ hα₀_mem]
          rw [hval₀ i hi0, hval₀ i hi0] at h1
          exact lt_of_le_of_lt hle_i h1
        exact le_trans (hminPref_min α₀ _ hα₀_lt _ hsub hlt_sub) (hi_ch k hk)
      exact absurd hself (fun h => hcase3 α₀ α₀ h .refl)
    · have hle_i : val₁ (X.bundle β₀) ≤ val₁ (X.bundle i) := hβ₀_min i hi1
      have hβ₀_lt : val β₀ (X.bundle β₀) < val β₀ (insert g (X.bundle α₀)) := by
        rw [hval₁ β₀ hβ₀_mem, hval₁ β₀ hβ₀_mem]
        rw [hval₁ i hi1, hval₁ i hi1] at hi_lt
        exact lt_of_le_of_lt hle_i hi_lt
      refine ⟨hβ₀_lt, fun k hk => ?_⟩
      have hsub := hminPref_sub i _ hi_lt
      have hlt_sub : val β₀ (X.bundle β₀) < val β₀ (minPref i _ hi_lt) := by
        have h1 := hminPref_lt i _ hi_lt
        rw [hval₁ β₀ hβ₀_mem, hval₁ β₀ hβ₀_mem]
        rw [hval₁ i hi1, hval₁ i hi1] at h1
        exact lt_of_le_of_lt hle_i h1
      exact le_trans (hminPref_min β₀ _ hβ₀_lt _ hsub hlt_sub) (hi_ch k hk)
  obtain ⟨hα_lt_ins, hα_ch_min⟩ := hα₀_ch_β₀
  obtain ⟨hβ_lt_ins, hβ_ch_min⟩ := hβ₀_ch_α₀
  let Pα := minPref α₀ (insert g (X.bundle β₀)) hα_lt_ins
  let Pβ := minPref β₀ (insert g (X.bundle α₀)) hβ_lt_ins
  have hPα_sub : Pα ⊆ insert g (X.bundle β₀) := hminPref_sub α₀ _ hα_lt_ins
  have hPβ_sub : Pβ ⊆ insert g (X.bundle α₀) := hminPref_sub β₀ _ hβ_lt_ins
  have hg_Pα : g ∈ Pα := by
    by_contra hnot
    have hsub : Pα ⊆ X.bundle β₀ := by
      intro x hx
      rcases Finset.mem_insert.mp (hPα_sub hx) with rfl | hx'
      · exact absurd hx hnot
      · exact hx'
    have hlt := hminPref_lt α₀ _ hα_lt_ins
    rw [hval₀ α₀ hα₀_mem, hval₀ α₀ hα₀_mem] at hlt
    have hle : val₀ Pα ≤ val₀ (X.bundle β₀) := by
      rw [← hval₀ α₀ hα₀_mem, ← hval₀ α₀ hα₀_mem]
      exact hmono α₀ hsub
    exact not_lt_of_ge hle (lt_trans hα₀_gt_β₀ hlt)
  have hg_Pβ : g ∈ Pβ := by
    by_contra hnot
    have hsub : Pβ ⊆ X.bundle α₀ := by
      intro x hx
      rcases Finset.mem_insert.mp (hPβ_sub hx) with rfl | hx'
      · exact absurd hx hnot
      · exact hx'
    have hlt := hminPref_lt β₀ _ hβ_lt_ins
    rw [hval₁ β₀ hβ₀_mem, hval₁ β₀ hβ₀_mem] at hlt
    have hle : val₁ Pβ ≤ val₁ (X.bundle α₀) := by
      rw [← hval₁ β₀ hβ₀_mem, ← hval₁ β₀ hβ₀_mem]
      exact hmono β₀ hsub
    exact not_lt_of_ge hle (lt_trans hβ₀_gt_α₀ hlt)
  let Qα : Finset γ := Pα.erase g
  let Qβ : Finset γ := Pβ.erase g
  have hQα_sub : Qα ⊆ X.bundle β₀ := by
    intro x hx
    have ⟨hne, hmem⟩ := Finset.mem_erase.mp hx
    exact (Finset.mem_insert.mp (hPα_sub hmem)).resolve_left hne
  have hQβ_sub : Qβ ⊆ X.bundle α₀ := by
    intro x hx
    have ⟨hne, hmem⟩ := Finset.mem_erase.mp hx
    exact (Finset.mem_insert.mp (hPβ_sub hmem)).resolve_left hne
  -- Mahara Lemma 8: `val₀ Qβ < val₀ Qα` and `val₁ Qα < val₁ Qβ`.
  have hQ_lt_α : val₀ Qβ < val₀ Qα := by
    have hPβ_le : val α₀ Pβ ≤ val α₀ (X.bundle α₀) := by
      by_contra hlt_bad
      push Not at hlt_bad
      have hα_self_lt : val α₀ (X.bundle α₀) < val α₀ (insert g (X.bundle α₀)) :=
        lt_of_lt_of_le hlt_bad (hmono α₀ hPβ_sub)
      have hself : Champions α₀ α₀ :=
        ⟨hα_self_lt, fun k hk => le_trans (hminPref_min α₀ _ hα_self_lt Pβ hPβ_sub hlt_bad)
          (hβ_ch_min k hk)⟩
      exact hcase3 α₀ α₀ hself .refl
    have hPα_gt : val α₀ (X.bundle α₀) < val α₀ Pα := hminPref_lt α₀ _ hα_lt_ins
    have hltP : bundleVal v α₀ Pβ < bundleVal v α₀ Pα := lt_of_le_of_lt hPβ_le hPα_gt
    rw [← bundleVal_erase_add v α₀ hg_Pβ, ← bundleVal_erase_add v α₀ hg_Pα] at hltP
    have hcancel := lt_of_add_lt_add_right hltP
    simpa [val, Qα, Qβ, hval₀ α₀ hα₀_mem] using hcancel
  have hQ_lt_β : val₁ Qα < val₁ Qβ := by
    have hPα_le : val β₀ Pα ≤ val β₀ (X.bundle β₀) := by
      by_contra hlt_bad
      push Not at hlt_bad
      have hβ_self_lt : val β₀ (X.bundle β₀) < val β₀ (insert g (X.bundle β₀)) :=
        lt_of_lt_of_le hlt_bad (hmono β₀ hPα_sub)
      have hself : Champions β₀ β₀ :=
        ⟨hβ_self_lt, fun k hk => le_trans (hminPref_min β₀ _ hβ_self_lt Pα hPα_sub hlt_bad)
          (hα_ch_min k hk)⟩
      exact hcase3 β₀ β₀ hself .refl
    have hPβ_gt : val β₀ (X.bundle β₀) < val β₀ Pβ := hminPref_lt β₀ _ hβ_lt_ins
    have hltP : bundleVal v β₀ Pα < bundleVal v β₀ Pβ := lt_of_le_of_lt hPα_le hPβ_gt
    rw [← bundleVal_erase_add v β₀ hg_Pα, ← bundleVal_erase_add v β₀ hg_Pβ] at hltP
    have hcancel := lt_of_add_lt_add_right hltP
    simpa [val, Qα, Qβ, hval₁ β₀ hβ₀_mem] using hcancel
  -- Stage 1: Exchange `Qα` and `Qβ` between `α₀` and `β₀`.
  let X'α : Finset γ := (X.bundle α₀ \ Qβ) ∪ Qα
  let X'β : Finset γ := (X.bundle β₀ \ Qα) ∪ Qβ
  have hdisj_α_β : Disjoint (X.bundle α₀) (X.bundle β₀) := X.pairwise_disjoint hα₀_ne_β₀
  have hX'α_gt_α : val₀ (X.bundle α₀) < val₀ X'α := by
    have hdisj1 : Disjoint (X.bundle α₀ \ Qβ) Qα :=
      hdisj_α_β.mono Finset.sdiff_subset hQα_sub
    rw [← hval₀ α₀ hα₀_mem, ← hval₀ α₀ hα₀_mem]
    change bundleVal v α₀ (X.bundle α₀) < bundleVal v α₀ ((X.bundle α₀ \ Qβ) ∪ Qα)
    rw [bundleVal_union_of_disjoint v α₀ hdisj1, ← bundleVal_sdiff_add_of_subset v α₀ hQβ_sub]
    have hq : bundleVal v α₀ Qβ < bundleVal v α₀ Qα := by
      change val α₀ Qβ < val α₀ Qα
      rwa [hval₀ α₀ hα₀_mem, hval₀ α₀ hα₀_mem]
    exact add_lt_add_right hq _
  have hX'β_lt_α : val₀ X'β < val₀ (X.bundle β₀) := by
    have hdisj1 : Disjoint (X.bundle β₀ \ Qα) Qβ :=
      hdisj_α_β.symm.mono Finset.sdiff_subset hQβ_sub
    rw [← hval₀ α₀ hα₀_mem, ← hval₀ α₀ hα₀_mem]
    change bundleVal v α₀ ((X.bundle β₀ \ Qα) ∪ Qβ) < bundleVal v α₀ (X.bundle β₀)
    rw [bundleVal_union_of_disjoint v α₀ hdisj1, ← bundleVal_sdiff_add_of_subset v α₀ hQα_sub]
    have hq : bundleVal v α₀ Qβ < bundleVal v α₀ Qα := by
      change val α₀ Qβ < val α₀ Qα
      rwa [hval₀ α₀ hα₀_mem, hval₀ α₀ hα₀_mem]
    exact add_lt_add_right hq _
  have hX'β_gt_β : val₁ (X.bundle β₀) < val₁ X'β := by
    have hdisj1 : Disjoint (X.bundle β₀ \ Qα) Qβ :=
      hdisj_α_β.symm.mono Finset.sdiff_subset hQβ_sub
    rw [← hval₁ β₀ hβ₀_mem, ← hval₁ β₀ hβ₀_mem]
    change bundleVal v β₀ (X.bundle β₀) < bundleVal v β₀ ((X.bundle β₀ \ Qα) ∪ Qβ)
    rw [bundleVal_union_of_disjoint v β₀ hdisj1, ← bundleVal_sdiff_add_of_subset v β₀ hQα_sub]
    have hq : bundleVal v β₀ Qα < bundleVal v β₀ Qβ := by
      change val β₀ Qα < val β₀ Qβ
      rwa [hval₁ β₀ hβ₀_mem, hval₁ β₀ hβ₀_mem]
    exact add_lt_add_right hq _
  have hX'α_lt_β : val₁ X'α < val₁ (X.bundle α₀) := by
    have hdisj1 : Disjoint (X.bundle α₀ \ Qβ) Qα :=
      hdisj_α_β.mono Finset.sdiff_subset hQα_sub
    rw [← hval₁ β₀ hβ₀_mem, ← hval₁ β₀ hβ₀_mem]
    change bundleVal v β₀ ((X.bundle α₀ \ Qβ) ∪ Qα) < bundleVal v β₀ (X.bundle α₀)
    rw [bundleVal_union_of_disjoint v β₀ hdisj1, ← bundleVal_sdiff_add_of_subset v β₀ hQβ_sub]
    have hq : bundleVal v β₀ Qα < bundleVal v β₀ Qβ := by
      change val β₀ Qα < val β₀ Qβ
      rwa [hval₁ β₀ hβ₀_mem, hval₁ β₀ hβ₀_mem]
    exact add_lt_add_right hq _
  -- Stage 2: Shrink `X'α` (if `α₁` EFX0-envies `X'α`) and `X'β` (if `β₁` EFX0-envies `X'β`).
  let Yα : Finset γ :=
    if h : val α₁ (X.bundle α₁) < val α₁ X'α then minPref α₁ X'α h else X'α
  let Yβ : Finset γ :=
    if h : val β₁ (X.bundle β₁) < val β₁ X'β then minPref β₁ X'β h else X'β
  have hYα_sub : Yα ⊆ X'α := by
    dsimp only [Yα]; split_ifs with h
    · exact hminPref_sub α₁ X'α h
    · exact Finset.Subset.rfl
  have hYβ_sub : Yβ ⊆ X'β := by
    dsimp only [Yβ]; split_ifs with h
    · exact hminPref_sub β₁ X'β h
    · exact Finset.Subset.rfl
  have hX'α_X'β_disj : Disjoint X'α X'β := by
    rw [Finset.disjoint_union_left, Finset.disjoint_union_right, Finset.disjoint_union_right]
    refine ⟨⟨hdisj_α_β.mono Finset.sdiff_subset Finset.sdiff_subset, Finset.sdiff_disjoint⟩,
      ⟨Finset.disjoint_sdiff, hdisj_α_β.symm.mono hQα_sub hQβ_sub⟩⟩
  have hX'α_other_disj : ∀ k, k ≠ α₀ → k ≠ β₀ → Disjoint X'α (X.bundle k) := by
    intro k hkα hkβ
    rw [Finset.disjoint_union_left]
    exact ⟨(X.pairwise_disjoint hkα.symm).mono_left Finset.sdiff_subset,
      (X.pairwise_disjoint hkβ.symm).mono_left hQα_sub⟩
  have hX'β_other_disj : ∀ k, k ≠ α₀ → k ≠ β₀ → Disjoint X'β (X.bundle k) := by
    intro k hkα hkβ
    rw [Finset.disjoint_union_left]
    exact ⟨(X.pairwise_disjoint hkβ.symm).mono_left Finset.sdiff_subset,
      (X.pairwise_disjoint hkα.symm).mono_left hQβ_sub⟩
  let Y : PartialAlloc ι γ := {
    bundle := fun k => if k = α₀ then Yα else if k = β₀ then Yβ else X.bundle k
    pairwise_disjoint := fun k₁ k₂ hne => by
      dsimp only
      by_cases h1α : k₁ = α₀ <;> by_cases h2α : k₂ = α₀
      · exact absurd (h1α.trans h2α.symm) hne
      · subst h1α
        by_cases h2β : k₂ = β₀
        · subst h2β; simp [hα₀_ne_β₀.symm]; exact hX'α_X'β_disj.mono hYα_sub hYβ_sub
        · simp [h2α, h2β]; exact (hX'α_other_disj k₂ h2α h2β).mono_left hYα_sub
      · subst h2α
        by_cases h1β : k₁ = β₀
        · subst h1β; simp [hα₀_ne_β₀.symm]; exact hX'α_X'β_disj.symm.mono hYβ_sub hYα_sub
        · simp [h1α, h1β]; exact (hX'α_other_disj k₁ h1α h1β).symm.mono_right hYα_sub
      · by_cases h1β : k₁ = β₀ <;> by_cases h2β : k₂ = β₀
        · exact absurd (h1β.trans h2β.symm) hne
        · subst h1β; simp [h1α, h2α, h2β]; exact (hX'β_other_disj k₂ h2α h2β).mono_left hYβ_sub
        · subst h2β; simp [h1α, h2α, h1β]; exact (hX'β_other_disj k₁ h1α h1β).symm.mono_right hYβ_sub
        · simp [h1α, h2α, h1β, h2β]; exact X.pairwise_disjoint hne
  }
  have hYα_gt : val₀ (X.bundle α₀) < val₀ Yα := by
    dsimp only [Yα]; split_ifs with h
    · have h1 := hminPref_lt α₁ X'α h
      rw [hval₀ α₁ hα₁_mem, hval₀ α₁ hα₁_mem] at h1
      exact lt_trans (hα₀_lt_other α₁ hα₁_mem hα₁_ne) h1
    · exact hX'α_gt_α
  have hYβ_gt : val₁ (X.bundle β₀) < val₁ Yβ := by
    dsimp only [Yβ]; split_ifs with h
    · have h1 := hminPref_lt β₁ X'β h
      rw [hval₁ β₁ hβ₁_mem, hval₁ β₁ hβ₁_mem] at h1
      exact lt_trans (hβ₀_lt_other β₁ hβ₁_mem hβ₁_ne) h1
    · exact hX'β_gt_β
  have hY_ge : ∀ k, val k (X.bundle k) ≤ val k (Y.bundle k) := by
    intro k
    by_cases hkα : k = α₀
    · subst hkα; simp only [Y, ite_true, hval₀ k hα₀_mem]; exact le_of_lt hYα_gt
    · by_cases hkβ : k = β₀
      · subst hkβ; simp only [Y, hkα, ite_false, ite_true, hval₁ k hβ₀_mem]; exact le_of_lt hYβ_gt
      · simp [Y, hkα, hkβ]
  have hYα_efx_α₁ : ∀ h ∈ Yα, val₀ (Yα \ {h}) ≤ val₀ (X.bundle α₁) := by
    intro h hh
    dsimp only [Yα] at hh ⊢
    split_ifs at hh ⊢ with hlt
    · by_contra hbad
      push Not at hbad
      have hbad' : val α₁ (X.bundle α₁) < val α₁ (minPref α₁ X'α hlt \ {h}) := by
        simpa [hval₀ α₁ hα₁_mem] using hbad
      have hsub : minPref α₁ X'α hlt \ {h} ⊆ X'α :=
        Finset.sdiff_subset.trans (hminPref_sub α₁ X'α hlt)
      have h1 := hminPref_min α₁ X'α hlt _ hsub hbad'
      rw [Finset.sdiff_singleton_eq_erase] at h1
      have h2 := Finset.card_erase_add_one hh
      omega
    · push Not at hlt
      rw [hval₀ α₁ hα₁_mem, hval₀ α₁ hα₁_mem] at hlt
      have hle : val₀ (X'α \ {h}) ≤ val₀ X'α := by
        rw [← hval₀ α₁ hα₁_mem, ← hval₀ α₁ hα₁_mem]; exact hmono α₁ Finset.sdiff_subset
      exact le_trans hle hlt
  have hYβ_efx_β₁ : ∀ h ∈ Yβ, val₁ (Yβ \ {h}) ≤ val₁ (X.bundle β₁) := by
    intro h hh
    dsimp only [Yβ] at hh ⊢
    split_ifs at hh ⊢ with hlt
    · by_contra hbad
      push Not at hbad
      have hbad' : val β₁ (X.bundle β₁) < val β₁ (minPref β₁ X'β hlt \ {h}) := by
        simpa [hval₁ β₁ hβ₁_mem] using hbad
      have hsub : minPref β₁ X'β hlt \ {h} ⊆ X'β :=
        Finset.sdiff_subset.trans (hminPref_sub β₁ X'β hlt)
      have h1 := hminPref_min β₁ X'β hlt _ hsub hbad'
      rw [Finset.sdiff_singleton_eq_erase] at h1
      have h2 := Finset.card_erase_add_one hh
      omega
    · push Not at hlt
      rw [hval₁ β₁ hβ₁_mem, hval₁ β₁ hβ₁_mem] at hlt
      have hle : val₁ (X'β \ {h}) ≤ val₁ X'β := by
        rw [← hval₁ β₁ hβ₁_mem, ← hval₁ β₁ hβ₁_mem]; exact hmono β₁ Finset.sdiff_subset
      exact le_trans hle hlt
  have hY_efx0 : IsEFX0 val Y := by
    intro i j h hh
    by_cases hjα : j = α₀
    · rw [hjα] at hh ⊢
      have hYb : Y.bundle α₀ = Yα := by simp [Y]
      rw [hYb] at hh ⊢
      by_cases hiα : i = α₀
      · rw [hiα, hYb]; exact hmono α₀ Finset.sdiff_subset
      · rcases hpart i with hi0 | hi1
        · have hi_ge_α₁ : val₀ (X.bundle α₁) ≤ val₀ (X.bundle i) :=
            hα₁_min i (Finset.mem_erase.mpr ⟨hiα, hi0⟩)
          have hYi : Y.bundle i = X.bundle i := by
            have hiβ : i ≠ β₀ := fun heq => Finset.disjoint_left.mp hdisjN hi0 (heq ▸ hβ₀_mem)
            simp [Y, hiα, hiβ]
          rw [hYi, hval₀ i hi0, hval₀ i hi0]
          exact le_trans (hYα_efx_α₁ h hh) hi_ge_α₁
        · have hle_sub : val₁ (Yα \ {h}) ≤ val₁ X'α := by
            rw [← hval₁ i hi1, ← hval₁ i hi1]
            exact hmono i (Finset.sdiff_subset.trans hYα_sub)
          have hlt_β₀ : val₁ (Yα \ {h}) < val₁ (X.bundle β₀) :=
            lt_of_le_of_lt hle_sub (lt_trans hX'α_lt_β hβ₀_gt_α₀)
          have hle_i : val i (X.bundle β₀) ≤ val i (Y.bundle i) := by
            have h1 : val i (X.bundle β₀) ≤ val i (X.bundle i) := by
              rw [hval₁ i hi1, hval₁ i hi1]; exact hβ₀_min i hi1
            exact le_trans h1 (hY_ge i)
          rw [hval₁ i hi1, hval₁ i hi1] at hle_i ⊢
          exact le_trans (le_of_lt hlt_β₀) hle_i
    · by_cases hjβ : j = β₀
      · rw [hjβ] at hh ⊢
        have hYb : Y.bundle β₀ = Yβ := by simp [Y, hα₀_ne_β₀.symm]
        rw [hYb] at hh ⊢
        by_cases hiβ : i = β₀
        · rw [hiβ, hYb]; exact hmono β₀ Finset.sdiff_subset
        · rcases hpart i with hi0 | hi1
          · have hle_sub : val₀ (Yβ \ {h}) ≤ val₀ X'β := by
              rw [← hval₀ i hi0, ← hval₀ i hi0]
              exact hmono i (Finset.sdiff_subset.trans hYβ_sub)
            have hlt_α₀ : val₀ (Yβ \ {h}) < val₀ (X.bundle α₀) :=
              lt_of_le_of_lt hle_sub (lt_trans hX'β_lt_α hα₀_gt_β₀)
            have hle_i : val i (X.bundle α₀) ≤ val i (Y.bundle i) := by
              have h1 : val i (X.bundle α₀) ≤ val i (X.bundle i) := by
                rw [hval₀ i hi0, hval₀ i hi0]; exact hα₀_min i hi0
              exact le_trans h1 (hY_ge i)
            rw [hval₀ i hi0, hval₀ i hi0] at hle_i ⊢
            exact le_trans (le_of_lt hlt_α₀) hle_i
          · have hi_ge_β₁ : val₁ (X.bundle β₁) ≤ val₁ (X.bundle i) :=
              hβ₁_min i (Finset.mem_erase.mpr ⟨hiβ, hi1⟩)
            have hYi : Y.bundle i = X.bundle i := by
              have hiα : i ≠ α₀ := fun heq => Finset.disjoint_left.mp hdisjN hα₀_mem (heq ▸ hi1)
              simp [Y, hiα, hiβ]
            rw [hYi, hval₁ i hi1, hval₁ i hi1]
            exact le_trans (hYβ_efx_β₁ h hh) hi_ge_β₁
      · simp only [Y, hjα, hjβ, ite_false] at hh ⊢
        exact le_trans (hX_efx0 i j h hh) (hY_ge i)
  refine ⟨Y, hY_efx0, hY_ge, α₀, ?_⟩
  change val α₀ (X.bundle α₀) < val α₀ (Y.bundle α₀)
  simp only [Y, ite_true]
  rw [hval₀ α₀ hα₀_mem, hval₀ α₀ hα₀_mem]
  exact hYα_gt

/-- **Pillar 6 — Two Types of Agents (`k = 2`, Mahara 2021)**:
Whenever all agents belong to at most two additive valuation types (`∃ u₀ u₁, ∀ i, v i = u₀ ∨ v i = u₁`),
a complete exact `EFX0` allocation always exists for arbitrary `n` and `m`. -/
theorem exists_complete_isEFX0_twoTypes [Fintype ι] [Nonempty ι] [DecidableEq ι]
    [Fintype γ] [DecidableEq γ]
    [AddCommMonoid R] [LinearOrder R] [IsOrderedCancelAddMonoid R]
    {v : ι → γ → R} (hv : NonnegVal v) (h2 : IsTwoTypeVal v) :
    ∃ A : PartialAlloc ι γ, A.IsComplete ∧ IsEFX0 (bundleVal v) A := by
  classical
  obtain ⟨u₀, u₁, hu⟩ := h2
  let N₀ : Finset ι := Finset.univ.filter (fun i => v i = u₀)
  let N₁ : Finset ι := Finset.univ \ N₀
  have hN₀ : ∀ i ∈ N₀, v i = u₀ := fun i hi => (Finset.mem_filter.mp hi).2
  have hN₁ : ∀ i ∈ N₁, v i = u₁ := fun i hi => by
    have hnot : i ∉ N₀ := (Finset.mem_sdiff.mp hi).2
    simp only [N₀, Finset.mem_filter, Finset.mem_univ, true_and] at hnot
    exact (hu i).resolve_left hnot
  have hpart : ∀ i : ι, i ∈ N₀ ∨ i ∈ N₁ := fun i => by
    by_cases h : i ∈ N₀
    · exact Or.inl h
    · exact Or.inr (Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, h⟩)
  have hdisjN : Disjoint N₀ N₁ := Finset.disjoint_sdiff
  -- Helper for when one type has at most 1 agent.
  have hone : ∀ (w : γ → R) (hw : ∀ g, 0 ≤ w g) (a : ι),
      (∀ i, i ≠ a → v i = w) →
      ∃ A : PartialAlloc ι γ, A.IsComplete ∧ IsEFX0 (bundleVal v) A := by
    intro w hw a hrest
    obtain ⟨A, hA_comp, hA_efx0⟩ :=
      exists_complete_isEFX0_identical_additive (v := fun (_ : ι) => w) (fun _ => hw) (fun _ _ => rfl)
    obtain ⟨jmax, _, hjmax⟩ :=
      Finset.univ.exists_max_image (fun j => bundleVal v a (A.bundle j)) Finset.univ_nonempty
    let B := A.permute (Equiv.swap a jmax)
    refine ⟨B, (PartialAlloc.isComplete_permute A _).mpr hA_comp, fun i j g hg => ?_⟩
    by_cases hia : i = a
    · subst hia
      simp only [B, PartialAlloc.bundle_permute, Equiv.swap_apply_left]
      exact le_trans (bundleVal_mono hv i Finset.sdiff_subset)
        (hjmax (Equiv.swap i jmax j) (Finset.mem_univ _))
    · have hvi : v i = w := hrest i hia
      have hsame : ∀ S, bundleVal v i S = bundleVal (fun _ : ι => w) i S :=
        fun S => by simp [bundleVal, hvi]
      rw [hsame, hsame]
      exact hA_efx0 (Equiv.swap a jmax i) (Equiv.swap a jmax j) g hg
  by_cases hc0 : N₀.card ≤ 1
  · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hc0 with h0 | h1
    · have hN₀_emp : N₀ = ∅ := Finset.card_eq_zero.mp h0
      have hid : IsIdenticalAdditive v := fun i j => by
        have hi : i ∈ N₁ := (hpart i).resolve_left (by simp [hN₀_emp])
        have hj : j ∈ N₁ := (hpart j).resolve_left (by simp [hN₀_emp])
        rw [hN₁ i hi, hN₁ j hj]
      exact exists_complete_isEFX0_identical_additive hv hid
    · obtain ⟨a, ha_eq⟩ := Finset.card_eq_one.mp h1
      have hne_u₁ : N₁.Nonempty ∨ N₁ = ∅ := by
        rcases N₁.eq_empty_or_nonempty with hemp | hne
        · exact Or.inr hemp
        · exact Or.inl hne
      rcases hne_u₁ with ⟨b, hb⟩ | hemp
      · refine hone u₁ (fun g => hN₁ b hb ▸ hv b g) a (fun i hia => ?_)
        have hi : i ∈ N₁ := (hpart i).resolve_left (by simp [ha_eq, hia])
        exact hN₁ i hi
      · have hid : IsIdenticalAdditive v := fun i j => by
          have hi : i ∈ N₀ := (hpart i).resolve_right (by simp [hemp])
          have hj : j ∈ N₀ := (hpart j).resolve_right (by simp [hemp])
          rw [hN₀ i hi, hN₀ j hj]
        exact exists_complete_isEFX0_identical_additive hv hid
  · by_cases hc1 : N₁.card ≤ 1
    · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hc1 with h0 | h1
      · have hN₁_emp : N₁ = ∅ := Finset.card_eq_zero.mp h0
        have hid : IsIdenticalAdditive v := fun i j => by
          have hi : i ∈ N₀ := (hpart i).resolve_right (by simp [hN₁_emp])
          have hj : j ∈ N₀ := (hpart j).resolve_right (by simp [hN₁_emp])
          rw [hN₀ i hi, hN₀ j hj]
        exact exists_complete_isEFX0_identical_additive hv hid
      · obtain ⟨a, ha_eq⟩ := Finset.card_eq_one.mp h1
        have hN₀_ne : N₀.Nonempty := Finset.card_pos.mp (by omega)
        obtain ⟨b, hb⟩ := hN₀_ne
        refine hone u₀ (fun g => hN₀ b hb ▸ hv b g) a (fun i hia => ?_)
        have hi : i ∈ N₀ := (hpart i).resolve_right (by simp [ha_eq, hia])
        exact hN₀ i hi
    · -- Main case: `2 ≤ N₀.card` and `2 ≤ N₁.card`. Lift to `R ×ₗ ℕ` via `pertVal`.
      let e : Fin (Fintype.card γ) ≃ γ := (Fintype.equivFin γ).symm
      let v' : ι → γ → R ×ₗ ℕ := pertVal v e
      let u₀' : γ → R ×ₗ ℕ := fun g => toLex (u₀ g, 2 ^ (e.symm g).1)
      let u₁' : γ → R ×ₗ ℕ := fun g => toLex (u₁ g, 2 ^ (e.symm g).1)
      have hpos' : PosVal v' := posVal_pertVal hv e
      have hnd' : ∀ i ⦃S T : Finset γ⦄, S ≠ T → bundleVal v' i S ≠ bundleVal v' i T :=
        fun i _ _ hne => nondegenerate_bundleVal_pertVal v e i hne
      have hN₀' : ∀ i ∈ N₀, v' i = u₀' := fun i hi => by
        funext g; simp [v', u₀', pertVal, hN₀ i hi]
      have hN₁' : ∀ i ∈ N₁, v' i = u₁' := fun i hi => by
        funext g; simp [v', u₁', pertVal, hN₁ i hi]
      let efxSet : Finset (PartialAlloc ι γ) :=
        Finset.univ.filter (fun X => IsEFX0 (bundleVal v') X)
      have hefx_ne : efxSet.Nonempty :=
        ⟨PartialAlloc.empty, Finset.mem_filter.mpr ⟨Finset.mem_univ _, isEFX0_empty _⟩⟩
      obtain ⟨X, hX_mem, hX_max⟩ :=
        efxSet.exists_max_image (fun X => socialWelfare (bundleVal v') X) hefx_ne
      have hX_efx0 : IsEFX0 (bundleVal v') X := (Finset.mem_filter.mp hX_mem).2
      have hX_comp : X.IsComplete := by
        by_contra hnot
        have hne_pool : X.pool.Nonempty := Finset.nonempty_iff_ne_empty.mpr hnot
        obtain ⟨g, hg⟩ := hne_pool
        obtain ⟨Y, hY_efx0, hY_ge, i, hY_lt⟩ :=
          mahara_pareto_step hpos' hnd' hN₀' hN₁' hpart hdisjN (by omega) (by omega) hX_efx0 hg
        have hY_mem : Y ∈ efxSet := Finset.mem_filter.mpr ⟨Finset.mem_univ Y, hY_efx0⟩
        have hsw_lt : socialWelfare (bundleVal v') X < socialWelfare (bundleVal v') Y :=
          Finset.sum_lt_sum (fun k _ => hY_ge k) ⟨i, Finset.mem_univ i, hY_lt⟩
        exact not_lt_of_ge (hX_max Y hY_mem) hsw_lt
      exact ⟨X, hX_comp, isEFX0_of_pertVal hX_efx0⟩

end PerturbationAndTwoTypes

/-! ## Section 8: Concrete Non-Vacuity Witnesses for All Classical Predicates -/

section NonVacuityWitnesses

/-- Concrete nontrivial witness for `IsIdenticalAdditive` (`n = 3, m = 4`, values `1, 2, 3, 4`). -/
lemma witness_isIdenticalAdditive :
    ∃ v : Fin 3 → Fin 4 → ℕ, NonnegVal v ∧ IsIdenticalAdditive v :=
  ⟨fun _ g => g.1 + 1, fun _ _ => Nat.zero_le _, fun _ _ => rfl⟩

/-- Concrete nontrivial witness for `IsIDO` with non-identical agents (`n = 2, m = 3`). -/
lemma witness_isIDO :
    ∃ v : Fin 2 → Fin 3 → ℕ, NonnegVal v ∧ IsIDO v ∧ v 0 ≠ v 1 := by
  let v : Fin 2 → Fin 3 → ℕ := fun i g => (i.1 + 1) * (3 - g.1)
  refine ⟨v, fun _ _ => Nat.zero_le _, ⟨Equiv.refl _, fun i a b hab => ?_⟩, ?_⟩
  · dsimp only [v, Equiv.refl_apply]
    have : 3 - b.1 ≤ 3 - a.1 := Nat.sub_le_sub_left hab 3
    exact Nat.mul_le_mul_left (i.1 + 1) this
  · intro h
    have := congrFun h 0
    simp [v] at this

/-- Concrete nontrivial witness for `IsBinary` (`n = 2, m = 3`, distinct binary profiles). -/
lemma witness_isBinary :
    ∃ v : Fin 2 → Fin 3 → ℕ, IsBinary v ∧ v 0 ≠ v 1 := by
  let v : Fin 2 → Fin 3 → ℕ := fun i g => if i.1 = g.1 then 1 else 0
  refine ⟨v, fun i g => by dsimp only [v]; split_ifs <;> simp, ?_⟩
  intro h
  have := congrFun h 0
  simp [v] at this

/-- Concrete nontrivial witness for `IsBivalued` with `0 < a < b` (`{2, 5}` valuations). -/
lemma witness_isBivalued :
    ∃ v : Fin 2 → Fin 3 → ℤ, IsBivalued v 2 5 ∧ v 0 ≠ v 1 := by
  let v : Fin 2 → Fin 3 → ℤ := fun i g => if i.1 = g.1 then 5 else 2
  refine ⟨v, fun i g => by dsimp only [v]; split_ifs <;> simp, ?_⟩
  intro h
  have := congrFun h 0
  simp [v] at this

/-- Concrete nontrivial witness for `IsLexicographic` (`v i g = 2 ^ (2 - g)` / reversed for agent 1). -/
lemma witness_isLexicographic :
    ∃ v : Fin 2 → Fin 3 → ℕ, NonnegVal v ∧ IsLexicographic v ∧ v 0 ≠ v 1 := by
  let rev : Fin 3 ≃ Fin 3 := {
    toFun := fun k => ⟨2 - k.1, by omega⟩
    invFun := fun k => ⟨2 - k.1, by omega⟩
    left_inv := fun k => Fin.ext (by dsimp only; omega)
    right_inv := fun k => Fin.ext (by dsimp only; omega)
  }
  let v : Fin 2 → Fin 3 → ℕ := fun i g =>
    if i = 0 then 2 ^ (2 - g.1) else 2 ^ g.1
  refine ⟨v, fun _ _ => Nat.zero_le _, fun i => ?_, ?_⟩
  · match i with
    | 0 => exact ⟨Equiv.refl _, by decide⟩
    | 1 => exact ⟨rev, by decide⟩
  · intro h
    have := congrFun h 0
    simp [v] at this

/-- Concrete nontrivial witness for `IsTwoTypeVal` with `n = 4` agents (`2` of each type). -/
lemma witness_isTwoTypeVal :
    ∃ v : Fin 4 → Fin 3 → ℕ, NonnegVal v ∧ IsTwoTypeVal v ∧ v 0 ≠ v 2 := by
  let u₀ : Fin 3 → ℕ := fun g => g.1 + 1
  let u₁ : Fin 3 → ℕ := fun g => 10 - g.1
  let v : Fin 4 → Fin 3 → ℕ := fun i => if i.1 < 2 then u₀ else u₁
  refine ⟨v, fun _ _ => Nat.zero_le _, ⟨u₀, u₁, fun i => by dsimp only [v]; split_ifs <;> simp⟩, ?_⟩
  intro h
  have := congrFun h 0
  simp [v, u₀, u₁] at this

end NonVacuityWitnesses

end EfxGoods
