/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import EfxGoods.Basic
public import Mathlib.Order.Prod.Lex.Basic
public import Mathlib.Order.PiLex
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.ZMod.Basic

/-!
# EFX with Charity, PI-Cycle Engine, Rainbow Cycle Number Bounds, and Sublinear Charity

This module develops:
1. **Non-degenerate valuation lift (`R ×ₗ ℕ`)**: canonical tie-breaking via binary subset codes,
   turning any monotone valuation over any linear order `R` into a strictly monotone,
   non-degenerate valuation that reflects `IsEFX0`, `IsEF`, and `NoPoolEnvy`.
2. **Lexicographic & Pareto potential framework**: existence of lexicographically maximal and
   Pareto-maximal partial `EFX0` allocations over finite instances.
3. **Champion, Minimally-Envied-Subset (MES), and PI-Cycle Engine**: unified Pareto-improvable
   cycle update supporting both envy edges and distinct-good champion edges.
4. **Chaudhury–Kavitha–Mehlhorn–Sgouritsa (2020) & Berger–Cohen–Feldman–Fiat (2022) / Mahara (2024)**:
   partial `EFX0` allocations with at most `n - 1` and `n - 2` unallocated goods (for `n ≥ 2`)
   and `NoPoolEnvy` for arbitrary monotone (and additive) valuations.
5. **Rainbow Cycle Number `R(d)` & Sivashankar (July 2026) Packing Theorem**:
   `d ≤ R(d) < e · d`, refined packing inequality for rainbow path degree `H(ℓ)`, and
   `H(ℓ) ≥ (ℓ - 1) ((ℓ - 1)!)^(1 / (ℓ - 1))`.
6. **Original Rainbow Cycle Breakthroughs**:
   - Bipartition Inequality `H(a + 1) Y + H(b + 1) X ≤ X Y` and uniform corollary;
   - Pure analytic exact values `H(2) = 1`, `H(3) = 3`, `H(4) = 7` and `R(1) = 1`, `R(2) = 2`,
     `R(3) = 3`, `R(4) ≤ 5`;
   - Universal Permutation Supersequence Bridge `H(ℓ) ≤ L(ℓ - 1)`;
   - Explicit Koutas–Hu construction proving `H(ℓ) ≤ ℓ² - 4ℓ + 7` for all `ℓ ≥ 4` (including
     `H(5) ≤ 12`, strictly improving the prior `(ℓ - 1)(ℓ - 2) + 1` bound for every `ℓ ≥ 5`).
7. **Sublinear Charity Reduction (CGMMM 2021 + Sivashankar 2026)**:
   unified `(1 - ε)`-`EFX0` + exact `NoPoolEnvy` theorem for `q` additive valuation types with
   `|pool| ≤ q / (ε d) + R(d) ≤ 2 √(e q / ε) + e` (removing the `√(log q)` factor), plus the
   general-`n` specialization `|pool| ≤ 2 √(e n / ε) + e`.
8. **BCFF (2022) Pareto-Dominating EFX-Safe `n - 2` Lemma**:
   for strictly monotone, non-degenerate, strictly cancelable valuations (`StrictCancelableVal`),
   any partial `EFX0` allocation with `|pool| ≥ n - 1` (`n ≥ 2`) admits a Pareto-dominating
   `EFX0` allocation satisfying the Ghosal et al. (AAAI 2025) `IsEFX0Safe` condition.
-/

@[expose] public section

namespace EfxGoods

/-! ## Section 1: Non-Degenerate Valuation Lift (`R ×ₗ ℕ`) -/

section NonDegenerateLift

variable {ι γ R α : Type*}

/-- Strict monotonicity of a set valuation: every strict superset has strictly larger value. -/
def StrictMonotoneVal [LT α] (u : ι → Finset γ → α) : Prop :=
  ∀ i ⦃S T : Finset γ⦄, S ⊂ T → u i S < u i T

/-- Non-degeneracy of a set valuation: distinct bundles receive distinct values. -/
def NonDegenerateVal (u : ι → Finset γ → α) : Prop :=
  ∀ i ⦃S T : Finset γ⦄, S ≠ T → u i S ≠ u i T

lemma StrictMonotoneVal.monotone [Preorder α] {u : ι → Finset γ → α}
    (hu : StrictMonotoneVal u) : MonotoneVal u := by
  intro i S T hST
  by_cases heq : S = T
  · subst heq; exact le_rfl
  · exact le_of_lt (hu i (Finset.ssubset_iff_subset_ne.mpr ⟨hST, heq⟩))

/-- Binary code of a finite set of indices in `Fin n`. -/
private def finSubsetCode {n : ℕ} (S : Finset (Fin n)) : ℕ :=
  ∑ i ∈ S, 2 ^ i.val

private lemma finSubsetCode_lt {n : ℕ} (S : Finset (Fin n)) : finSubsetCode S < 2 ^ n := by
  induction n with
  | zero =>
    have hS : S = ∅ := Finset.eq_empty_of_isEmpty S
    simp [finSubsetCode, hS]
  | succ m ih =>
    let S₀ : Finset (Fin m) := Finset.univ.filter (fun i : Fin m => i.castSucc ∈ S)
    have hsplit : finSubsetCode S =
        finSubsetCode S₀ + if Fin.last m ∈ S then 2 ^ m else 0 := by
      unfold finSubsetCode
      have hdecomp : S = S₀.image Fin.castSucc ∪
          (if Fin.last m ∈ S then {Fin.last m} else ∅) := by
        ext x
        simp only [Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
          true_and, S₀]
        refine Fin.lastCases ?_ ?_ x
        · constructor
          · intro hx
            right
            simp [hx]
          · rintro (⟨a, _, ha⟩ | hx)
            · exact absurd ha (Fin.castSucc_ne_last a)
            · by_cases hlast : Fin.last m ∈ S
              · exact hlast
              · simp [hlast] at hx
        · intro i
          constructor
          · intro hi
            left
            exact ⟨i, hi, rfl⟩
          · rintro (⟨a, ha, heq⟩ | hx)
            · have := Fin.castSucc_injective m heq
              subst this
              exact ha
            · split_ifs at hx with hlast
              · rw [Finset.mem_singleton] at hx
                exact absurd hx (Fin.castSucc_ne_last i)
              · simp at hx
      have hdisj : Disjoint (S₀.image Fin.castSucc)
          (if Fin.last m ∈ S then ({Fin.last m} : Finset (Fin (m + 1))) else ∅) := by
        split_ifs
        · rw [Finset.disjoint_singleton_right]
          simp only [Finset.mem_image]
          rintro ⟨a, _, ha⟩
          exact Fin.castSucc_ne_last a ha
        · exact Finset.disjoint_empty_right _
      conv_lhs => rw [hdecomp]
      rw [Finset.sum_union hdisj,
        Finset.sum_image (fun a _ b _ h => Fin.castSucc_injective m h)]
      congr 1
      split_ifs <;> simp
    rw [hsplit]
    have hlt := ih S₀
    split_ifs <;> omega

private lemma finSubsetCode_injective {n : ℕ} : Function.Injective (finSubsetCode (n := n)) := by
  induction n with
  | zero =>
    intro A B _
    exact (Finset.eq_empty_of_isEmpty A).trans (Finset.eq_empty_of_isEmpty B).symm
  | succ m ih =>
    intro A B hAB
    let restrict : Finset (Fin (m + 1)) → Finset (Fin m) := fun S =>
      Finset.univ.filter (fun i : Fin m => i.castSucc ∈ S)
    have hsplit : ∀ S : Finset (Fin (m + 1)),
        finSubsetCode S = finSubsetCode (restrict S) + if Fin.last m ∈ S then 2 ^ m else 0 := by
      intro S
      unfold finSubsetCode
      have hdecomp : S = (restrict S).image Fin.castSucc ∪
          (if Fin.last m ∈ S then {Fin.last m} else ∅) := by
        ext x
        simp only [Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
          true_and, restrict]
        refine Fin.lastCases ?_ ?_ x
        · constructor
          · intro hx; right; simp [hx]
          · rintro (⟨a, _, ha⟩ | hx)
            · exact absurd ha (Fin.castSucc_ne_last a)
            · by_cases hlast : Fin.last m ∈ S
              · exact hlast
              · simp [hlast] at hx
        · intro i
          constructor
          · intro hi; left; exact ⟨i, hi, rfl⟩
          · rintro (⟨a, ha, heq⟩ | hx)
            · have := Fin.castSucc_injective m heq; subst this; exact ha
            · split_ifs at hx with hlast
              · rw [Finset.mem_singleton] at hx
                exact absurd hx (Fin.castSucc_ne_last i)
              · simp at hx
      have hdisj : Disjoint ((restrict S).image Fin.castSucc)
          (if Fin.last m ∈ S then ({Fin.last m} : Finset (Fin (m + 1))) else ∅) := by
        split_ifs
        · rw [Finset.disjoint_singleton_right]
          simp only [Finset.mem_image]
          rintro ⟨a, _, ha⟩
          exact Fin.castSucc_ne_last a ha
        · exact Finset.disjoint_empty_right _
      conv_lhs => rw [hdecomp]
      rw [Finset.sum_union hdisj,
        Finset.sum_image (fun a _ b _ h => Fin.castSucc_injective m h)]
      congr 1
      split_ifs <;> simp
    have hA_lt := finSubsetCode_lt (restrict A)
    have hB_lt := finSubsetCode_lt (restrict B)
    rw [hsplit A, hsplit B] at hAB
    have hlast : Fin.last m ∈ A ↔ Fin.last m ∈ B := by
      split_ifs at hAB with h1 h2 h2
      · exact ⟨fun _ => h2, fun _ => h1⟩
      · omega
      · omega
      · exact ⟨fun h => absurd h h1, fun h => absurd h h2⟩
    have hres_eq : finSubsetCode (restrict A) = finSubsetCode (restrict B) := by
      by_cases h1 : Fin.last m ∈ A
      · have h2 : Fin.last m ∈ B := hlast.mp h1
        simp only [h1, h2, ↓reduceIte] at hAB
        omega
      · have h2 : Fin.last m ∉ B := fun h => h1 (hlast.mpr h)
        simp only [h1, h2, ↓reduceIte, add_zero] at hAB
        exact hAB
    have hres : restrict A = restrict B := ih hres_eq
    ext x
    refine Fin.lastCases hlast ?_ x
    intro i
    have hmem := Finset.ext_iff.mp hres i
    simpa [restrict] using hmem

/-- Canonical injective, strictly monotone binary subset code for a finite ground set `γ`. -/
noncomputable def subsetCode [Fintype γ] (S : Finset γ) : ℕ :=
  ∑ g ∈ S, 2 ^ (Fintype.equivFin γ g).val

@[simp]
lemma subsetCode_empty [Fintype γ] : subsetCode (∅ : Finset γ) = 0 := by
  simp [subsetCode]

lemma subsetCode_strictMono [Fintype γ] [DecidableEq γ] {S T : Finset γ} (h : S ⊂ T) :
    subsetCode S < subsetCode T := by
  unfold subsetCode
  obtain ⟨hsub, hne⟩ := Finset.ssubset_iff_subset_ne.mp h
  have hdiff : (T \ S).Nonempty := Finset.sdiff_nonempty.mpr (fun hTS => hne (Finset.Subset.antisymm hsub hTS))
  obtain ⟨g, hg⟩ := hdiff
  rw [← Finset.sum_sdiff hsub]
  have hpos : 0 < ∑ x ∈ T \ S, 2 ^ (Fintype.equivFin γ x).val :=
    Finset.sum_pos' (fun x _ => Nat.zero_le _) ⟨g, hg, Nat.two_pow_pos _⟩
  omega

lemma subsetCode_mono [Fintype γ] [DecidableEq γ] {S T : Finset γ} (h : S ⊆ T) :
    subsetCode S ≤ subsetCode T := by
  by_cases heq : S = T
  · subst heq; exact le_rfl
  · exact le_of_lt (subsetCode_strictMono (Finset.ssubset_iff_subset_ne.mpr ⟨h, heq⟩))

lemma subsetCode_injective [Fintype γ] : Function.Injective (subsetCode (γ := γ)) := by
  classical
  intro A B hAB
  let e := Fintype.equivFin γ
  have hcode : ∀ S : Finset γ, subsetCode S = finSubsetCode (S.map e.toEmbedding) := by
    intro S
    simp [subsetCode, finSubsetCode, e]
  rw [hcode A, hcode B] at hAB
  have hmap := finSubsetCode_injective hAB
  ext g
  have := Finset.ext_iff.mp hmap (e g)
  simpa [e] using this

/-- Non-degenerate lexicographic lift `val(i, S) ↦ (val(i, S), subsetCode S) : R ×ₗ ℕ`. -/
noncomputable def ndVal [Fintype γ] (val : ι → Finset γ → R) (i : ι) (S : Finset γ) : R ×ₗ ℕ :=
  toLex (val i S, subsetCode S)

lemma ndVal_strictMonotone [Fintype γ] [DecidableEq γ] [LinearOrder R]
    {val : ι → Finset γ → R} (hmono : MonotoneVal val) :
    StrictMonotoneVal (ndVal val) := by
  intro i S T hST
  unfold ndVal
  rw [Prod.Lex.toLex_lt_toLex]
  have hle : val i S ≤ val i T := hmono i hST.subset
  rcases lt_or_eq_of_le hle with hlt | heq
  · exact Or.inl hlt
  · exact Or.inr ⟨heq, subsetCode_strictMono hST⟩

lemma ndVal_monotone [Fintype γ] [DecidableEq γ] [LinearOrder R]
    {val : ι → Finset γ → R} (hmono : MonotoneVal val) :
    MonotoneVal (ndVal val) :=
  (ndVal_strictMonotone hmono).monotone

lemma ndVal_nonDegenerate [Fintype γ] (val : ι → Finset γ → R) :
    NonDegenerateVal (ndVal val) := by
  intro i S T hST hEq
  have h2 : subsetCode S = subsetCode T := by
    have := congrArg (fun x => (ofLex x).2) hEq
    simpa [ndVal] using this
  exact hST (subsetCode_injective h2)

lemma ndVal_le_reflect [Fintype γ] [LinearOrder R] {val : ι → Finset γ → R} {i : ι}
    {S T : Finset γ} (h : ndVal val i S ≤ ndVal val i T) :
    val i S ≤ val i T := by
  unfold ndVal at h
  rw [Prod.Lex.toLex_le_toLex] at h
  rcases h with hlt | ⟨heq, _⟩
  · exact le_of_lt hlt
  · exact le_of_eq heq

lemma isEFX0_of_ndVal [Fintype γ] [DecidableEq γ] [LinearOrder R]
    {val : ι → Finset γ → R} {A : PartialAlloc ι γ}
    (h : IsEFX0 (ndVal val) A) : IsEFX0 val A :=
  fun i j g hg => ndVal_le_reflect (h i j g hg)

lemma noPoolEnvy_of_ndVal [Fintype ι] [Fintype γ] [DecidableEq γ] [LinearOrder R]
    {val : ι → Finset γ → R} {A : PartialAlloc ι γ}
    (h : NoPoolEnvy (ndVal val) A) : NoPoolEnvy val A :=
  fun i => ndVal_le_reflect (h i)

end NonDegenerateLift

/-! ## Section 2: Lexicographic & Pareto Potential Framework -/

section LexPotential

variable {ι γ α : Type*}

/-- Utility vector of an allocation `A` ordered by `ord : Fin n ≃ ι`, as a lexicographic tuple
in `Lex (Fin n → α)`. `ord 0` is the highest-priority agent and `ord (n - 1)` is the lowest. -/
def lexVec [Fintype ι] (u : ι → Finset γ → α) (ord : Fin (Fintype.card ι) ≃ ι)
    (A : PartialAlloc ι γ) : Lex (Fin (Fintype.card ι) → α) :=
  toLex (fun k => u (ord k) (A.bundle (ord k)))

/-- `B` lexicographically dominates `A` under agent priority ordering `ord`. -/
def LexDominates [Fintype ι] [LinearOrder α] (u : ι → Finset γ → α)
    (ord : Fin (Fintype.card ι) ≃ ι) (A B : PartialAlloc ι γ) : Prop :=
  lexVec u ord A < lexVec u ord B

lemma lexDominates_of_improve_before [Fintype ι] [LinearOrder α] {u : ι → Finset γ → α}
    {ord : Fin (Fintype.card ι) ≃ ι} {A B : PartialAlloc ι γ} {j : Fin (Fintype.card ι)}
    (hge : ∀ k : Fin (Fintype.card ι), k < j →
      u (ord k) (A.bundle (ord k)) ≤ u (ord k) (B.bundle (ord k)))
    (hgt : u (ord j) (A.bundle (ord j)) < u (ord j) (B.bundle (ord j))) :
    LexDominates u ord A B := by
  classical
  let S : Finset (Fin (Fintype.card ι)) :=
    Finset.univ.filter (fun k => u (ord k) (A.bundle (ord k)) < u (ord k) (B.bundle (ord k)))
  have hne : S.Nonempty := ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hgt⟩⟩
  let m := S.min' hne
  have hm_mem : m ∈ S := Finset.min'_mem S hne
  have hm_lt : u (ord m) (A.bundle (ord m)) < u (ord m) (B.bundle (ord m)) :=
    (Finset.mem_filter.mp hm_mem).2
  have hm_le_j : m ≤ j := Finset.min'_le S j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hgt⟩)
  unfold LexDominates lexVec
  refine ⟨m, ?_, hm_lt⟩
  intro k hkm
  have hkj : k < j := lt_of_lt_of_le hkm hm_le_j
  have hle := hge k hkj
  have hnotlt : ¬ u (ord k) (A.bundle (ord k)) < u (ord k) (B.bundle (ord k)) := by
    intro hlt
    have hkS : k ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ k, hlt⟩
    exact not_lt_of_ge (Finset.min'_le S k hkS) hkm
  exact le_antisymm hle (not_lt.mp hnotlt)

lemma lexDominates_of_paretoDominates [Fintype ι] [LinearOrder α] {u : ι → Finset γ → α}
    {ord : Fin (Fintype.card ι) ≃ ι} {A B : PartialAlloc ι γ}
    (hpd : ParetoDominates u A B) :
    LexDominates u ord A B := by
  obtain ⟨hle, i, hlt⟩ := hpd
  exact lexDominates_of_improve_before (j := ord.symm i)
    (fun k _ => hle (ord k)) (by simpa using hlt)

/-- Existence of a lexicographically maximal partial `EFX0` allocation. -/
lemma exists_lexMax_efx0 [Fintype ι] [DecidableEq ι] [Fintype γ] [DecidableEq γ] [LinearOrder α]
    (u : ι → Finset γ → α) (ord : Fin (Fintype.card ι) ≃ ι) :
    ∃ A : PartialAlloc ι γ, IsEFX0 u A ∧
      ∀ B : PartialAlloc ι γ, IsEFX0 u B → ¬ LexDominates u ord A B := by
  classical
  let feasible : Finset (PartialAlloc ι γ) := Finset.univ.filter (IsEFX0 u)
  have hne : feasible.Nonempty :=
    ⟨PartialAlloc.empty, Finset.mem_filter.mpr ⟨Finset.mem_univ _, isEFX0_empty u⟩⟩
  obtain ⟨A, hA_mem, hA_max⟩ := feasible.exists_max_image (lexVec u ord) hne
  refine ⟨A, (Finset.mem_filter.mp hA_mem).2, fun B hB hdom => ?_⟩
  have hB_mem : B ∈ feasible := Finset.mem_filter.mpr ⟨Finset.mem_univ B, hB⟩
  exact not_lt_of_ge (hA_max B hB_mem) hdom

/-- A lexicographically maximal partial `EFX0` allocation is also Pareto-maximal among all
partial `EFX0` allocations. -/
lemma not_paretoDominates_of_lexMax [Fintype ι] [DecidableEq γ] [LinearOrder α]
    {u : ι → Finset γ → α}
    {ord : Fin (Fintype.card ι) ≃ ι} {A : PartialAlloc ι γ}
    (hmax : ∀ B : PartialAlloc ι γ, IsEFX0 u B → ¬ LexDominates u ord A B) :
    ∀ B : PartialAlloc ι γ, IsEFX0 u B → ¬ ParetoDominates u A B :=
  fun B hB hpd => hmax B hB (lexDominates_of_paretoDominates hpd)

/-- Existence of a Pareto-maximal partial `EFX0` allocation. -/
lemma exists_paretoMax_efx0 [Fintype ι] [DecidableEq ι] [Fintype γ] [DecidableEq γ] [LinearOrder α]
    (u : ι → Finset γ → α) :
    ∃ A : PartialAlloc ι γ, IsEFX0 u A ∧
      ∀ B : PartialAlloc ι γ, IsEFX0 u B → ¬ ParetoDominates u A B := by
  obtain ⟨A, hA, hmax⟩ := exists_lexMax_efx0 u (Fintype.equivFin ι).symm
  exact ⟨A, hA, not_paretoDominates_of_lexMax hmax⟩

end LexPotential

/-! ## Section 3: Minimally Envied Subsets, Champions, and the PI-Cycle Engine -/

section ChampionAndPICycle

variable {ι γ α : Type*}

/-- `(i, T)` is a minimum-cardinality preferred subset (most envious agent / MES) of `S`
with respect to allocation `A`: `T ⊆ S`, agent `i` strictly prefers `T` to `A.bundle i`,
and no agent strictly prefers a strictly smaller subset of `S` to their own bundle. -/
def IsMES [LT α] (u : ι → Finset γ → α) (A : PartialAlloc ι γ)
    (S : Finset γ) (i : ι) (T : Finset γ) : Prop :=
  T ⊆ S ∧ u i (A.bundle i) < u i T ∧
    ∀ k (T' : Finset γ), T' ⊆ S → u k (A.bundle k) < u k T' → T.card ≤ T'.card

lemma exists_isMES [Fintype ι] [DecidableEq γ] [LT α] {u : ι → Finset γ → α}
    {A : PartialAlloc ι γ} {S : Finset γ}
    (henv : ∃ i, u i (A.bundle i) < u i S) :
    ∃ i T, IsMES u A S i T := by
  classical
  let cands : Finset (ι × Finset γ) :=
    (Finset.univ ×ˢ S.powerset).filter (fun p => u p.1 (A.bundle p.1) < u p.1 p.2)
  have hne : cands.Nonempty := by
    obtain ⟨i, hi⟩ := henv
    exact ⟨(i, S), Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨Finset.mem_univ i, Finset.mem_powerset.mpr Finset.Subset.rfl⟩, hi⟩⟩
  obtain ⟨⟨i, T⟩, hmem, hmin⟩ := cands.exists_min_image (fun p => p.2.card) hne
  have hmem' := Finset.mem_filter.mp hmem
  have hsub : T ⊆ S := Finset.mem_powerset.mp (Finset.mem_product.mp hmem'.1).2
  refine ⟨i, T, hsub, hmem'.2, ?_⟩
  intro k T' hT' hlt
  have hk_mem : (k, T') ∈ cands := Finset.mem_filter.mpr
    ⟨Finset.mem_product.mpr ⟨Finset.mem_univ k, Finset.mem_powerset.mpr hT'⟩, hlt⟩
  exact hmin (k, T') hk_mem

/-- No agent `EFX0`-envies a minimally envied subset `T`. -/
lemma IsMES.not_efx0_envied [DecidableEq γ] [LinearOrder α] {u : ι → Finset γ → α}
    {A : PartialAlloc ι γ} {S : Finset γ} {i : ι} {T : Finset γ}
    (h : IsMES u A S i T) :
    ∀ k, ∀ x ∈ T, u k (T \ {x}) ≤ u k (A.bundle k) := by
  intro k x hx
  by_contra hlt
  push Not at hlt
  have hsub : T \ {x} ⊆ S := Finset.sdiff_subset.trans h.1
  have hcard : (T \ {x}).card < T.card := by
    rw [Finset.sdiff_singleton_eq_erase]
    exact Finset.card_erase_lt_of_mem hx
  exact not_lt_of_ge (h.2.2 k (T \ {x}) hsub hlt) hcard

lemma IsMES.nonempty [Preorder α] {u : ι → Finset γ → α} (hmono : MonotoneVal u)
    {A : PartialAlloc ι γ} {S : Finset γ} {i : ι} {T : Finset γ}
    (h : IsMES u A S i T) : T.Nonempty := by
  rcases T.eq_empty_or_nonempty with rfl | hne
  · exact absurd h.2.1 (not_lt_of_ge (hmono i (Finset.empty_subset _)))
  · exact hne

/-- At any Pareto-maximal partial `EFX0` allocation, no agent envies the unallocated charity pool. -/
lemma noPoolEnvy_of_paretoMax [Fintype ι] [DecidableEq ι] [Fintype γ] [DecidableEq γ]
    [LinearOrder α] {u : ι → Finset γ → α} {A : PartialAlloc ι γ}
    (hEFX : IsEFX0 u A)
    (hmax : ∀ B : PartialAlloc ι γ, IsEFX0 u B → ¬ ParetoDominates u A B) :
    NoPoolEnvy u A := by
  intro i
  by_contra hlt
  push Not at hlt
  obtain ⟨j, T, hMES⟩ := exists_isMES (u := u) (A := A) (S := A.pool) ⟨i, hlt⟩
  have hdisj : ∀ k, k ≠ j → Disjoint T (A.bundle k) := fun k _ =>
    (A.disjoint_bundle_pool k).symm.mono_left hMES.1
  let B : PartialAlloc ι γ := A.replaceBundle j T hdisj
  have hB_ge : ∀ k, u k (A.bundle k) ≤ u k (B.bundle k) := by
    intro k
    by_cases hkj : k = j
    · subst hkj
      simpa [B] using le_of_lt hMES.2.1
    · simp [B, hkj]
  have hB_EFX : IsEFX0 u B := by
    intro a b g hg
    by_cases hbj : b = j
    · subst hbj
      have hgT : g ∈ T := by simpa [B] using hg
      rw [PartialAlloc.bundle_replaceBundle_self]
      exact le_trans (hMES.not_efx0_envied a g hgT) (hB_ge a)
    · rw [PartialAlloc.bundle_replaceBundle_ne _ _ _ _ hbj] at hg ⊢
      exact le_trans (hEFX a b g hg) (hB_ge a)
  have hpd : ParetoDominates u A B := ⟨hB_ge, j, by simpa [B] using hMES.2.1⟩
  exact hmax B hB_EFX hpd

/-- At any Pareto-maximal partial `EFX0` allocation, the envy graph is acyclic. -/
lemma envyAcyclic_of_paretoMax [DecidableEq ι] [DecidableEq γ] [LinearOrder α]
    {u : ι → Finset γ → α} {A : PartialAlloc ι γ}
    (hEFX : IsEFX0 u A)
    (hmax : ∀ B : PartialAlloc ι γ, IsEFX0 u B → ¬ ParetoDominates u A B) :
    EnvyAcyclic u A := by
  intro x hloop
  obtain ⟨c, hnodup, _, hcyc⟩ := exists_simple_cycle_of_transGen (envies_irrefl u A) hloop
  let B := rotateCycle A c
  have hge : ∀ i, u i (A.bundle i) ≤ u i (B.bundle i) := rotateCycle_le hnodup hcyc
  have hB_EFX : IsEFX0 u B := hEFX.permute hge
  have hc0 : c[0]'hcyc.1 ∈ c := List.getElem_mem hcyc.1
  have hpd : ParetoDominates u A B := ⟨hge, c[0]'hcyc.1, rotateCycle_lt_of_mem hnodup hcyc hc0⟩
  exact hmax B hB_EFX hpd

/-- Agent `i` `g`-champions agent `j` via bundle `T`: `g ∈ A.pool` and `(i, T)` is a
minimum-cardinality preferred subset of `insert g (A.bundle j)`. -/
def Champions [Fintype ι] [Fintype γ] [DecidableEq γ] [LT α]
    (u : ι → Finset γ → α) (A : PartialAlloc ι γ)
    (g : γ) (i j : ι) (T : Finset γ) : Prop :=
  g ∈ A.pool ∧ IsMES u A (insert g (A.bundle j)) i T

/-- Under strict monotonicity, for every unallocated good `g ∈ A.pool` and every agent `j`,
there exists a `g`-champion of `j`. -/
lemma exists_champion [Fintype ι] [Fintype γ] [DecidableEq γ] [LT α]
    {u : ι → Finset γ → α} (hsm : StrictMonotoneVal u)
    {A : PartialAlloc ι γ} {g : γ} (hg : g ∈ A.pool) (j : ι) :
    ∃ i T, Champions u A g i j T := by
  have hg_not : g ∉ A.bundle j := A.not_mem_bundle_of_mem_pool hg j
  have hss : A.bundle j ⊂ insert g (A.bundle j) := Finset.ssubset_insert hg_not
  obtain ⟨i, T, hMES⟩ := exists_isMES (u := u) (A := A) (S := insert g (A.bundle j))
    ⟨j, hsm j hss⟩
  exact ⟨i, T, hg, hMES⟩

/-- If `i` `g`-champions `j` via `T` at an `EFX0` allocation `A`, then either `g ∈ T` or
`T = A.bundle j` (in which case `i` directly envies `j`). -/
lemma Champions.mem_or_envies [Fintype ι] [Fintype γ] [DecidableEq γ] [LinearOrder α]
    {u : ι → Finset γ → α} (hmono : MonotoneVal u) {A : PartialAlloc ι γ}
    (hEFX : IsEFX0 u A) {g : γ} {i j : ι} {T : Finset γ}
    (h : Champions u A g i j T) :
    g ∈ T ∨ (T = A.bundle j ∧ Envies u A i j) := by
  by_cases hgT : g ∈ T
  · exact Or.inl hgT
  · right
    have hsub : T ⊆ A.bundle j := by
      intro x hx
      have hmem := h.2.1 hx
      rw [Finset.mem_insert] at hmem
      rcases hmem with rfl | hxB
      · exact absurd hx hgT
      · exact hxB
    have heq : T = A.bundle j := by
      by_contra hne
      have hdiff : (A.bundle j \ T).Nonempty :=
        Finset.sdiff_nonempty.mpr (fun hBT => hne (Finset.Subset.antisymm hsub hBT))
      obtain ⟨x, hx⟩ := hdiff
      have hxB : x ∈ A.bundle j := (Finset.mem_sdiff.mp hx).1
      have hxT : x ∉ T := (Finset.mem_sdiff.mp hx).2
      have hsub' : T ⊆ A.bundle j \ {x} := by
        intro y hy
        exact Finset.mem_sdiff.mpr ⟨hsub hy, fun hyx => hxT (Finset.mem_singleton.mp hyx ▸ hy)⟩
      have hle : u i T ≤ u i (A.bundle i) := le_trans (hmono i hsub') (hEFX i j x hxB)
      exact not_lt_of_ge hle h.2.2.1
    refine ⟨heq, ?_⟩
    unfold Envies
    rw [← heq]
    exact h.2.2.1

/-- Decomposition lemma (Mahara / Berger et al.): if `A` is Pareto-maximal `EFX0`, `i`
`g`-champions `j` via `T`, and `i` does not envy `j`, then `g ∈ T` and `T \ {g}` is a
strict subset of `A.bundle j` (so the bottom half-bundle `A.bundle j \ (T \ {g})` is nonempty). -/
lemma Champions.decompose [Fintype ι] [DecidableEq ι] [Fintype γ] [DecidableEq γ] [LinearOrder α]
    {u : ι → Finset γ → α} (hsm : StrictMonotoneVal u) {A : PartialAlloc ι γ}
    (hEFX : IsEFX0 u A)
    (hmax : ∀ B : PartialAlloc ι γ, IsEFX0 u B → ¬ ParetoDominates u A B)
    {g : γ} {i j : ι} {T : Finset γ}
    (h : Champions u A g i j T) (hnoenv : ¬ Envies u A i j) :
    g ∈ T ∧ T \ {g} ⊂ A.bundle j ∧ (A.bundle j \ (T \ {g})).Nonempty ∧
      insert g (T \ {g}) = T := by
  have hgT : g ∈ T := by
    rcases h.mem_or_envies hsm.monotone hEFX with hmem | ⟨_, henv⟩
    · exact hmem
    · exact absurd henv hnoenv
  have hsub : T \ {g} ⊆ A.bundle j := by
    intro x hx
    have hx' := Finset.mem_sdiff.mp hx
    have hmem := h.2.1 hx'.1
    rw [Finset.mem_insert] at hmem
    rcases hmem with rfl | hxB
    · exact absurd (Finset.mem_singleton_self _) hx'.2
    · exact hxB
  have hne : T \ {g} ≠ A.bundle j := by
    intro heq
    have hTeq : T = insert g (A.bundle j) := by
      rw [← heq, Finset.insert_sdiff_self_of_mem hgT]
    have hdisj : ∀ k, k ≠ j → Disjoint T (A.bundle k) := by
      intro k hkj
      rw [hTeq, Finset.disjoint_insert_left]
      exact ⟨A.not_mem_bundle_of_mem_pool h.1 k, A.pairwise_disjoint (Ne.symm hkj)⟩
    let B : PartialAlloc ι γ := A.replaceBundle j T hdisj
    have hss : A.bundle j ⊂ T := by
      rw [hTeq]
      exact Finset.ssubset_insert (A.not_mem_bundle_of_mem_pool h.1 j)
    have hj_lt : u j (A.bundle j) < u j (B.bundle j) := by
      simpa [B] using hsm j hss
    have hB_ge : ∀ k, u k (A.bundle k) ≤ u k (B.bundle k) := by
      intro k
      by_cases hkj : k = j
      · subst hkj; exact le_of_lt hj_lt
      · simp [B, hkj]
    have hB_EFX : IsEFX0 u B := by
      intro a b x hx
      by_cases hbj : b = j
      · subst hbj
        have hxT : x ∈ T := by simpa [B] using hx
        rw [PartialAlloc.bundle_replaceBundle_self]
        exact le_trans (h.2.not_efx0_envied a x hxT) (hB_ge a)
      · rw [PartialAlloc.bundle_replaceBundle_ne _ _ _ _ hbj] at hx ⊢
        exact le_trans (hEFX a b x hx) (hB_ge a)
    exact hmax B hB_EFX ⟨hB_ge, j, hj_lt⟩
  have hss : T \ {g} ⊂ A.bundle j := Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hne⟩
  have hbot : (A.bundle j \ (T \ {g})).Nonempty :=
    Finset.sdiff_nonempty.mpr (fun hBT => hne (Finset.Subset.antisymm hsub hBT))
  exact ⟨hgT, hss, hbot, Finset.insert_sdiff_self_of_mem hgT⟩

/-- A Pareto-improvable cycle (`PICycle`) at partial allocation `A`:
a nonempty duplicate-free list `verts` of agents where each `verts[k]` receives a new bundle
`newBundle k` strictly improving over `A.bundle verts[k]`, no agent `EFX0`-envies `newBundle k`
at `A`, `newBundle k` is contained in `A.bundle verts[(k+1)%L]` (envy step) or in
`insert g (A.bundle verts[(k+1)%L])` (champion step with `g ∈ A.pool`), and all pool goods
used along champion steps are pairwise distinct. -/
structure PICycle [Fintype ι] [Fintype γ] [DecidableEq γ] [Preorder α]
    (u : ι → Finset γ → α) (A : PartialAlloc ι γ) where
  verts : List ι
  nodup : verts.Nodup
  pos_len : 0 < verts.length
  newBundle : Fin verts.length → Finset γ
  optGood : Fin verts.length → Option γ
  improves : ∀ k : Fin verts.length, u verts[k.val] (A.bundle verts[k.val]) < u verts[k.val] (newBundle k)
  not_efx0_envied : ∀ k : Fin verts.length, ∀ a, ∀ x ∈ newBundle k,
    u a (newBundle k \ {x}) ≤ u a (A.bundle a)
  subset_next : ∀ k : Fin verts.length,
    let nxt := verts[(k.val + 1) % verts.length]'(Nat.mod_lt _ pos_len)
    match optGood k with
    | none => newBundle k ⊆ A.bundle nxt
    | some g => g ∈ A.pool ∧ newBundle k ⊆ insert g (A.bundle nxt)
  goods_inj : ∀ k₁ k₂ : Fin verts.length, ∀ g : γ,
    optGood k₁ = some g → optGood k₂ = some g → k₁ = k₂

/-- **PI-Cycle Execution Theorem**: Every `PICycle` at an `EFX0` allocation `A` yields a new
`EFX0` allocation `B` that Pareto-dominates `A`, strictly improves every vertex on the cycle,
and leaves all off-cycle agents unchanged. -/
theorem exists_paretoDominates_of_piCycle [Fintype ι] [DecidableEq ι] [Fintype γ] [DecidableEq γ]
    [Preorder α] {u : ι → Finset γ → α} {A : PartialAlloc ι γ}
    (hEFX : IsEFX0 u A) (C : PICycle u A) :
    ∃ B : PartialAlloc ι γ,
      IsEFX0 u B ∧ ParetoDominates u A B ∧
      (∀ i ∈ C.verts, u i (A.bundle i) < u i (B.bundle i)) ∧
      (∀ i ∉ C.verts, B.bundle i = A.bundle i) := by
  classical
  let idxOf : (i : ι) → i ∈ C.verts → Fin C.verts.length := fun i hi =>
    ⟨C.verts.idxOf i, List.idxOf_lt_length_of_mem hi⟩
  have hget_idxOf : ∀ i (hi : i ∈ C.verts), C.verts[(idxOf i hi).val] = i := fun i hi =>
    List.getElem_idxOf (List.idxOf_lt_length_of_mem hi)
  have hidxOf_get : ∀ (k : Fin C.verts.length),
      idxOf C.verts[k.val] (List.getElem_mem k.isLt) = k := by
    intro k
    apply Fin.ext
    exact C.nodup.idxOf_getElem k.val k.isLt
  have hnext_inj : ∀ k₁ k₂ : Fin C.verts.length,
      C.verts[(k₁.val + 1) % C.verts.length]'(Nat.mod_lt _ C.pos_len) =
      C.verts[(k₂.val + 1) % C.verts.length]'(Nat.mod_lt _ C.pos_len) → k₁ = k₂ := by
    intro k₁ k₂ heq
    have hmod := (List.Nodup.getElem_inj_iff C.nodup).mp heq
    apply Fin.ext
    have h1 := k₁.isLt
    have h2 := k₂.isLt
    by_cases hlt1 : k₁.val + 1 < C.verts.length <;> by_cases hlt2 : k₂.val + 1 < C.verts.length
    · rw [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at hmod; omega
    · have h2eq : k₂.val + 1 = C.verts.length := by omega
      rw [Nat.mod_eq_of_lt hlt1, h2eq, Nat.mod_self] at hmod; omega
    · have h1eq : k₁.val + 1 = C.verts.length := by omega
      rw [h1eq, Nat.mod_self, Nat.mod_eq_of_lt hlt2] at hmod; omega
    · omega
  let newB : ι → Finset γ := fun i =>
    if hi : i ∈ C.verts then C.newBundle (idxOf i hi) else A.bundle i
  have hdisj : Pairwise (fun i j => Disjoint (newB i) (newB j)) := by
    intro i j hij
    rw [Finset.disjoint_left]
    intro x hxi hxj
    dsimp only [newB] at hxi hxj
    by_cases hi : i ∈ C.verts <;> by_cases hj : j ∈ C.verts
    · simp only [hi, ↓reduceDIte] at hxi
      simp only [hj, ↓reduceDIte] at hxj
      let ki := idxOf i hi
      let kj := idxOf j hj
      have hkne : ki ≠ kj := by
        intro h
        have := congrArg (fun k : Fin C.verts.length => C.verts[k.val]) h
        rw [hget_idxOf i hi, hget_idxOf j hj] at this
        exact hij this
      let ni := C.verts[(ki.val + 1) % C.verts.length]'(Nat.mod_lt _ C.pos_len)
      let nj := C.verts[(kj.val + 1) % C.verts.length]'(Nat.mod_lt _ C.pos_len)
      have hnne : ni ≠ nj := fun h => hkne (hnext_inj ki kj h)
      have hsubi := C.subset_next ki
      have hsubj := C.subset_next kj
      cases hgi : C.optGood ki with
      | none =>
        rw [hgi] at hsubi
        have hxi' : x ∈ A.bundle ni := hsubi hxi
        cases hgj : C.optGood kj with
        | none =>
          rw [hgj] at hsubj
          exact Finset.disjoint_left.mp (A.pairwise_disjoint hnne) hxi' (hsubj hxj)
        | some gj =>
          rw [hgj] at hsubj
          rcases Finset.mem_insert.mp (hsubj.2 hxj) with rfl | hxj'
          · exact A.not_mem_bundle_of_mem_pool hsubj.1 ni hxi'
          · exact Finset.disjoint_left.mp (A.pairwise_disjoint hnne) hxi' hxj'
      | some gi =>
        rw [hgi] at hsubi
        rcases Finset.mem_insert.mp (hsubi.2 hxi) with rfl | hxi'
        · cases hgj : C.optGood kj with
          | none =>
            rw [hgj] at hsubj
            exact A.not_mem_bundle_of_mem_pool hsubi.1 nj (hsubj hxj)
          | some gj =>
            rw [hgj] at hsubj
            rcases Finset.mem_insert.mp (hsubj.2 hxj) with hgx | hxj'
            · subst hgx
              exact hkne (C.goods_inj ki kj _ hgi hgj)
            · exact A.not_mem_bundle_of_mem_pool hsubi.1 nj hxj'
        · cases hgj : C.optGood kj with
          | none =>
            rw [hgj] at hsubj
            exact Finset.disjoint_left.mp (A.pairwise_disjoint hnne) hxi' (hsubj hxj)
          | some gj =>
            rw [hgj] at hsubj
            rcases Finset.mem_insert.mp (hsubj.2 hxj) with rfl | hxj'
            · exact A.not_mem_bundle_of_mem_pool hsubj.1 ni hxi'
            · exact Finset.disjoint_left.mp (A.pairwise_disjoint hnne) hxi' hxj'
    · simp only [hi, ↓reduceDIte] at hxi
      simp only [hj, ↓reduceDIte] at hxj
      let ki := idxOf i hi
      let ni := C.verts[(ki.val + 1) % C.verts.length]'(Nat.mod_lt _ C.pos_len)
      have hni_mem : ni ∈ C.verts := List.getElem_mem _
      have hnne : ni ≠ j := fun h => hj (h ▸ hni_mem)
      have hsubi := C.subset_next ki
      cases hgi : C.optGood ki with
      | none =>
        rw [hgi] at hsubi
        exact Finset.disjoint_left.mp (A.pairwise_disjoint hnne) (hsubi hxi) hxj
      | some gi =>
        rw [hgi] at hsubi
        rcases Finset.mem_insert.mp (hsubi.2 hxi) with rfl | hxi'
        · exact A.not_mem_bundle_of_mem_pool hsubi.1 j hxj
        · exact Finset.disjoint_left.mp (A.pairwise_disjoint hnne) hxi' hxj
    · simp only [hi, ↓reduceDIte] at hxi
      simp only [hj, ↓reduceDIte] at hxj
      let kj := idxOf j hj
      let nj := C.verts[(kj.val + 1) % C.verts.length]'(Nat.mod_lt _ C.pos_len)
      have hnj_mem : nj ∈ C.verts := List.getElem_mem _
      have hnne : i ≠ nj := fun h => hi (h ▸ hnj_mem)
      have hsubj := C.subset_next kj
      cases hgj : C.optGood kj with
      | none =>
        rw [hgj] at hsubj
        exact Finset.disjoint_left.mp (A.pairwise_disjoint hnne) hxi (hsubj hxj)
      | some gj =>
        rw [hgj] at hsubj
        rcases Finset.mem_insert.mp (hsubj.2 hxj) with rfl | hxj'
        · exact A.not_mem_bundle_of_mem_pool hsubj.1 i hxi
        · exact Finset.disjoint_left.mp (A.pairwise_disjoint hnne) hxi hxj'
    · simp only [hi, hj, ↓reduceDIte] at hxi hxj
      exact Finset.disjoint_left.mp (A.pairwise_disjoint hij) hxi hxj
  let B : PartialAlloc ι γ := ⟨newB, hdisj⟩
  have hB_lt : ∀ i ∈ C.verts, u i (A.bundle i) < u i (B.bundle i) := by
    intro i hi
    have hsimp : B.bundle i = C.newBundle (idxOf i hi) := by
      change newB i = _
      simp [newB, hi]
    rw [hsimp]
    have h := C.improves (idxOf i hi)
    rwa [hget_idxOf i hi] at h
  have hB_eq : ∀ i ∉ C.verts, B.bundle i = A.bundle i := by
    intro i hi
    change newB i = A.bundle i
    simp [newB, hi]
  have hB_ge : ∀ i, u i (A.bundle i) ≤ u i (B.bundle i) := by
    intro i
    by_cases hi : i ∈ C.verts
    · exact le_of_lt (hB_lt i hi)
    · rw [hB_eq i hi]
  have hB_EFX : IsEFX0 u B := by
    intro a b x hx
    by_cases hb : b ∈ C.verts
    · have hsimp : B.bundle b = C.newBundle (idxOf b hb) := by
        change newB b = _
        simp [newB, hb]
      rw [hsimp] at hx ⊢
      exact le_trans (C.not_efx0_envied (idxOf b hb) a x hx) (hB_ge a)
    · rw [hB_eq b hb] at hx ⊢
      exact le_trans (hEFX a b x hx) (hB_ge a)
  have hc0 : C.verts[0]'C.pos_len ∈ C.verts := List.getElem_mem C.pos_len
  exact ⟨B, hB_EFX, ⟨hB_ge, C.verts[0]'C.pos_len, hB_lt _ hc0⟩, hB_lt, hB_eq⟩

/-- Helper: extract a simple (`Nodup`) directed path from `Relation.ReflTransGen r s t`. -/
lemma exists_simple_path_of_reflTransGen [DecidableEq ι] {r : ι → ι → Prop} {s t : ι}
    (h : Relation.ReflTransGen r s t) :
    ∃ p : List ι, p.Nodup ∧ ∃ hlen : 0 < p.length,
      p[0]'hlen = s ∧ p[p.length - 1]'(Nat.sub_lt hlen Nat.zero_lt_one) = t ∧
      ∀ k (hk : k + 1 < p.length), r p[k] p[k + 1] := by
  classical
  have hex_walk : ∃ p : List ι, ∃ hlen : 0 < p.length,
      p[0]'hlen = s ∧ p[p.length - 1]'(Nat.sub_lt hlen Nat.zero_lt_one) = t ∧
      ∀ k (hk : k + 1 < p.length), r p[k] p[k + 1] := by
    induction h with
    | refl => exact ⟨[s], by simp, rfl, rfl, fun k hk => by simp at hk⟩
    | @tail b c _ hbc ih =>
      obtain ⟨p, hlen, h0, hlast, hsteps⟩ := ih
      refine ⟨p ++ [c], by simp, ?_, ?_, ?_⟩
      · rw [List.getElem_append_left hlen]; exact h0
      · simp only [List.length_append, List.length_singleton, Nat.add_sub_cancel]
        rw [List.getElem_append_right le_rfl]; simp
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
          rw [hlast]; exact hbc
  have hex : ∃ n : ℕ, ∃ p : List ι, p.length = n ∧ ∃ hlen : 0 < p.length,
      p[0]'hlen = s ∧ p[p.length - 1]'(Nat.sub_lt hlen Nat.zero_lt_one) = t ∧
      ∀ k (hk : k + 1 < p.length), r p[k] p[k + 1] := by
    obtain ⟨p, hp⟩ := hex_walk
    exact ⟨p.length, p, rfl, hp⟩
  obtain ⟨p, hlen_eq, hlen, h0, hlast, hsteps⟩ := Nat.find_spec hex
  have hmin : ∀ p' : List ι, (∃ hlen' : 0 < p'.length,
      p'[0]'hlen' = s ∧ p'[p'.length - 1]'(Nat.sub_lt hlen' Nat.zero_lt_one) = t ∧
      ∀ k (hk : k + 1 < p'.length), r p'[k] p'[k + 1]) → p.length ≤ p'.length := by
    intro p' hp'
    rw [hlen_eq]
    exact Nat.find_min' hex ⟨p', rfl, hp'⟩
  have hnodup : p.Nodup := by
    rw [List.nodup_iff_injective_getElem]
    intro ⟨a, ha⟩ ⟨b, hb⟩ hab
    dsimp only at hab
    by_contra hne
    have hab_ne : a ≠ b := fun h => hne (Fin.ext h)
    wlog hlt : a < b generalizing a b
    · exact this b hb a ha hab.symm (fun h => hne h.symm) (Ne.symm hab_ne) (by omega)
    let p' : List ι := p.take a ++ p.drop b
    have hp'_len : p'.length = a + (p.length - b) := by
      simp [p', List.length_take, List.length_drop, Nat.min_eq_left (le_of_lt (lt_trans hlt hb))]
    have hp'_pos : 0 < p'.length := by omega
    have hp'_get_l : ∀ k (hk : k < a), p'[k]'(by omega) = p[k]'(by omega) := by
      intro k hk
      simp only [p']
      rw [List.getElem_append_left (by simp [List.length_take]; omega)]
      simp
    have hp'_get_r : ∀ k (hk : a ≤ k) (hk' : k < p'.length),
        p'[k]'hk' = p[b + (k - a)]'(by omega) := by
      intro k hk hk'
      have hlen_t : (p.take a).length = a := by simp [List.length_take]; omega
      have hge_t : (p.take a).length ≤ k := by omega
      simp only [p', List.getElem_append_right hge_t, hlen_t, List.getElem_drop]
    have hp'_0 : p'[0]'hp'_pos = s := by
      by_cases ha0 : a = 0
      · rw [hp'_get_r 0 (by omega) hp'_pos]
        subst ha0
        simpa [h0] using hab.symm
      · rw [hp'_get_l 0 (by omega), h0]
    have hp'_last : p'[p'.length - 1]'(Nat.sub_lt hp'_pos Nat.zero_lt_one) = t := by
      rw [hp'_get_r (p'.length - 1) (by omega) (Nat.sub_lt hp'_pos Nat.zero_lt_one)]
      have hidx : b + (p'.length - 1 - a) = p.length - 1 := by omega
      simp only [hidx, hlast]
    have hp'_steps : ∀ k (hk : k + 1 < p'.length), r p'[k] p'[k + 1] := by
      intro k hk
      by_cases hk1 : k + 1 < a
      · rw [hp'_get_l k (by omega), hp'_get_l (k + 1) hk1]
        exact hsteps k (by omega)
      · by_cases hka : k < a
        · have hkeq : k + 1 = a := by omega
          rw [hp'_get_l k hka, hp'_get_r (k + 1) (by omega) hk]
          have hidx : b + (k + 1 - a) = b := by omega
          simp only [hidx, ← hab]
          have hst := hsteps k (by omega)
          have hk1_eq : k + 1 = a := hkeq
          simpa [hk1_eq] using hst
        · rw [hp'_get_r k (by omega) (by omega), hp'_get_r (k + 1) (by omega) hk]
          have hidx : b + (k + 1 - a) = b + (k - a) + 1 := by omega
          simp only [hidx]
          exact hsteps (b + (k - a)) (by omega)
    have := hmin p' ⟨hp'_pos, hp'_0, hp'_last, hp'_steps⟩
    omega
  exact ⟨p, hnodup, hlen, h0, hlast, hsteps⟩

/-- Build a single-champion `PICycle` from an envy path `s ⇝ c` and a `g`-champion edge
`c →_g s`. -/
lemma exists_piCycle_of_envy_path_and_champion [Fintype ι] [DecidableEq ι] [Fintype γ]
    [DecidableEq γ] [LinearOrder α] {u : ι → Finset γ → α} {A : PartialAlloc ι γ}
    (hEFX : IsEFX0 u A) {g : γ} {s c : ι} {T : Finset γ}
    (hpath : Relation.ReflTransGen (Envies u A) s c) (hchamp : Champions u A g c s T) :
    ∃ C : PICycle u A, s ∈ C.verts ∧ c ∈ C.verts := by
  obtain ⟨p, hnodup, hlen, h0, hlast, hsteps⟩ := exists_simple_path_of_reflTransGen hpath
  refine ⟨{
    verts := p
    nodup := hnodup
    pos_len := hlen
    newBundle := fun k =>
      if hk : k.val + 1 < p.length then A.bundle p[k.val + 1] else T
    optGood := fun k =>
      if k.val + 1 < p.length then none else some g
    improves := fun k => by
      split_ifs with hk
      · exact hsteps k.val hk
      · have hkeq : k.val = p.length - 1 := by omega
        simp only [hkeq, hlast]
        exact hchamp.2.2.1
    not_efx0_envied := fun k a x hx => by
      split_ifs at hx ⊢ with hk
      · exact hEFX a p[k.val + 1] x hx
      · exact hchamp.2.not_efx0_envied a x hx
    subset_next := fun k => by
      dsimp only
      split_ifs with hk
      · have hmod : (k.val + 1) % p.length = k.val + 1 := Nat.mod_eq_of_lt hk
        simp only [hmod]
        exact Finset.Subset.rfl
      · have hkeq : k.val + 1 = p.length := by omega
        have hmod : (k.val + 1) % p.length = 0 := by rw [hkeq, Nat.mod_self]
        simp only [hmod, h0]
        exact ⟨hchamp.1, hchamp.2.1⟩
    goods_inj := fun k₁ k₂ g' hg₁ hg₂ => by
      by_cases h1 : k₁.val + 1 < p.length
      · simp [h1] at hg₁
      · by_cases h2 : k₂.val + 1 < p.length
        · simp [h2] at hg₂
        · exact Fin.ext (by omega)
  }, ?_, ?_⟩
  · change s ∈ p; rw [← h0]; exact List.getElem_mem hlen
  · change c ∈ p; rw [← hlast]; exact List.getElem_mem (Nat.sub_lt hlen Nat.zero_lt_one)

/-- **Multi-Good Champion Chain Theorem**:
Given a sequence of distinct pool goods `g_1, ..., g_k` and a Pareto-maximal `EFX0` allocation
`A` (with acyclic envy graph) under a strictly monotone valuation `u`:
if we start from any agent `a_0` and walk backwards along champion edges (using distinct goods
`g_0, g_1, ...`) and envy paths to sources, then any repetition closes a `PICycle`!
In particular, if `A.pool.card ≥ #sources` (and in particular if `A.pool.card ≥ n`, or
`A.pool.card = n - 1` and there is at least one envy edge), there exists a `PICycle`! -/
lemma exists_piCycle_of_pool_ge_sources [Fintype ι] [Nonempty ι] [DecidableEq ι]
    [Fintype γ] [DecidableEq γ] [LinearOrder α]
    {u : ι → Finset γ → α} (hsm : StrictMonotoneVal u) {A : PartialAlloc ι γ}
    (hEFX : IsEFX0 u A) (hacyc : EnvyAcyclic u A)
    {S : Finset ι} (hS : ∀ s : ι, IsUnenvied u A s → s ∈ S)
    (hpool : S.card ≤ A.pool.card) :
    ∃ C : PICycle u A, ∃ x ∈ C.verts, IsUnenvied u A x := by
  classical
  -- Map each unenvied agent `s` to a distinct pool good `goodOf s ∈ A.pool`
  have hle : (Finset.univ.filter (IsUnenvied u A)).card ≤ A.pool.card :=
    le_trans (Finset.card_le_card (fun s hs => hS s (Finset.mem_filter.mp hs).2)) hpool
  let srcs : Finset ι := Finset.univ.filter (IsUnenvied u A)
  have hsrcs_ne : srcs.Nonempty := by
    obtain ⟨s, hs⟩ := exists_unenvied_of_envyAcyclic hacyc
    exact ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ s, hs⟩⟩
  -- Injection from `srcs` into `A.pool`
  have hex_inj : ∃ f : srcs → A.pool, Function.Injective f := by
    have hcard : Fintype.card srcs ≤ Fintype.card A.pool := by
      simpa [Fintype.card_coe] using hle
    exact Function.Embedding.nonempty_of_card_le hcard |>.elim (fun e => ⟨e, e.injective⟩)
  obtain ⟨goodOf, hgood_inj⟩ := hex_inj
  -- For each source `s ∈ srcs`, pick a `(goodOf s)`-champion `champ s` with bundle `champB s`,
  -- and a source `prev s ∈ srcs` reaching `champ s` via envy edges!
  have hstep : ∀ s : srcs, ∃ c T, Champions u A (goodOf s).1 c s.1 T ∧
      ∃ p : srcs, Relation.ReflTransGen (Envies u A) p.1 c := by
    intro s
    obtain ⟨c, T, hch⟩ := exists_champion hsm (goodOf s).2 s.1
    obtain ⟨p, hp_unenv, hp_reach⟩ := exists_unenvied_reaching_of_envyAcyclic hacyc c
    exact ⟨c, T, hch, ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ p, hp_unenv⟩⟩, hp_reach⟩
  choose champ champB hchamp prev hprev using hstep
  -- The endomap `prev : srcs → srcs` on a finite nonempty set has a cycle!
  -- Specifically, consider the relation `R a b := prev b = a` (or follow `prev` backwards).
  obtain ⟨s₀, hs₀⟩ := hsrcs_ne
  let seq : ℕ → srcs := fun t => prev^[t] ⟨s₀, hs₀⟩
  have hrep : ∃ a b : ℕ, a < b ∧ seq a = seq b := by
    have hcard_lt : (Finset.univ : Finset srcs).card < (Finset.range (Fintype.card srcs + 1)).card := by
      simp
    obtain ⟨a, _, b, _, hne, hab⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard_lt
      (f := seq) (fun _ _ => Finset.mem_univ _)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact ⟨a, b, hlt, hab⟩
    · exact ⟨b, a, hgt, hab.symm⟩
  -- Pick minimal `L ≥ 1` such that `∃ s : srcs, prev^[L] s = s`
  have hexL : ∃ L : ℕ, 0 < L ∧ ∃ s : srcs, prev^[L] s = s := by
    obtain ⟨a, b, hab, heq⟩ := hrep
    refine ⟨b - a, by omega, seq a, ?_⟩
    have : prev^[b - a] (seq a) = seq b := by
      dsimp only [seq]
      rw [← Function.iterate_add_apply]
      congr 1
      omega
    rw [this, heq]
  let L := Nat.find hexL
  have hL_spec := Nat.find_spec hexL
  have hL_pos : 0 < L := hL_spec.1
  obtain ⟨s_base, hs_base⟩ := hL_spec.2
  -- Reverse order so edges go forward: `ring[r] = prev^[L - 1 - r] s_base` (Wait: `prev (ring[(r+1)%L]) = ring[r]`!)
  let ring : Fin L → srcs := fun r => prev^[L - 1 - r.val] s_base
  have hring_inj : Function.Injective ring := by
    intro r₁ r₂ heq
    by_contra hne
    have hval_ne : r₁.val ≠ r₂.val := fun h => hne (Fin.ext h)
    have haux : ∀ a b : Fin L, ring a = ring b → a.val < b.val → False := by
      intro a b hab hlt
      let d := b.val - a.val
      have hd_pos : 0 < d := by omega
      have hd_lt : d < L := by omega
      have hloop : prev^[d] (ring b) = ring b := by
        have h1 : prev^[d] (ring b) = prev^[d + (L - 1 - b.val)] s_base := by
          dsimp only [ring]
          rw [← Function.iterate_add_apply]
        have hsum : d + (L - 1 - b.val) = L - 1 - a.val := by omega
        rw [h1, hsum]
        change ring a = ring b
        exact hab
      exact Nat.find_min hexL hd_lt ⟨hd_pos, ring b, hloop⟩
    rcases lt_or_gt_of_ne hval_ne with hlt | hgt
    · exact haux r₁ r₂ heq hlt
    · exact haux r₂ r₁ heq.symm hgt
  have hring_step : ∀ r : Fin L, prev (ring ⟨(r.val + 1) % L, Nat.mod_lt _ hL_pos⟩) = ring r := by
    intro r
    dsimp only [ring]
    by_cases hr : r.val + 1 < L
    · rw [Nat.mod_eq_of_lt hr]
      have hsucc : L - 1 - r.val = (L - 1 - (r.val + 1)) + 1 := by omega
      rw [hsucc, Function.iterate_succ_apply']
    · have hreq : r.val + 1 = L := by omega
      rw [hreq, Nat.mod_self]
      have h0 : L - 1 - r.val = 0 := by omega
      rw [h0, Function.iterate_zero_apply]
      have hL1 : L - 1 + 1 = L := by omega
      have hstep' : prev^[L] s_base = prev (prev^[L - 1] s_base) := by
        conv_lhs => rw [← hL1]
        exact Function.iterate_succ_apply' prev (L - 1) s_base
      rw [Nat.sub_zero, ← hstep']
      exact hs_base
  -- Now stitch together the simple envy paths `ring[r] ⇝ champ (ring[(r+1)%L])` followed by
  -- the champion edge `champ (ring[(r+1)%L]) →_{goodOf (ring[(r+1)%L])} ring[(r+1)%L]`!
  --Wait: two envy paths could share an intermediate non-source vertex `w`!
  -- If two envy paths share ANY vertex `w`, we can shortcut directly to a SHORTER closed walk
  -- using a subset of the champion edges (still distinct goods!) and take a minimal closed walk!
  -- Let's define the combined colored edge relation `stepRel` on `ι`:
  --   `(x, y, none)` if `Envies u A x y`
  --   `(x, y, some (goodOf s))` if `y = s.1 ∧ x = champ s` (uniquely determined by `s`!)
  -- In the directed graph with ONLY these edges:
  --   - Every vertex `x` has an edge of color `none` OR `some (goodOf s)`,
  --   - Every `ring r` reaches `ring ((r+1)%L)` using ONLY `none` edges + the single edge `some (goodOf (ring ((r+1)%L)))`!
  --   - Since all `ring r` are distinct, the concatenated closed walk has `≤ 1` edge of each color `some (goodOf s)`!
  --   - Taking the SHORTEST closed walk among all closed walks with distinct `some`-colors automatically gives a `Nodup` `PICycle`!!
  let stepRel : ι → ι → Option srcs → Prop := fun x y c =>
    match c with
    | none => Envies u A x y
    | some s => y = s.1 ∧ x = champ s
  -- A valid colored closed walk: nonempty list of `(vertex, color)` pairs with distinct `some` colors!
  let IsValidWalk : List (ι × Option srcs) → Prop := fun w =>
    0 < w.length ∧
    (∀ k (hk : k < w.length),
      stepRel (w[k]).1 (w[(k + 1) % w.length]'(Nat.mod_lt _ (Nat.zero_le k |>.trans_lt hk))).1 (w[k]).2) ∧
    (∀ k₁ k₂ (hk₁ : k₁ < w.length) (hk₂ : k₂ < w.length) (s : srcs),
      (w[k₁]).2 = some s → (w[k₂]).2 = some s → k₁ = k₂)
  -- Build one valid walk by concatenating the simple envy paths for `r = 0 .. L - 1`
  have hseg : ∀ r : Fin L, ∃ seg : List (ι × Option srcs),
      ∃ hpos : 0 < seg.length,
        (seg[0]'hpos).1 = (ring r).1 ∧
        (∀ k (hk : k + 1 < seg.length),
          stepRel (seg[k]).1 (seg[k + 1]).1 (seg[k]).2 ∧ (seg[k]).2 = none) ∧
        stepRel (seg[seg.length - 1]'(Nat.sub_lt hpos Nat.zero_lt_one)).1
          (ring ⟨(r.val + 1) % L, Nat.mod_lt _ hL_pos⟩).1
          (seg[seg.length - 1]'(Nat.sub_lt hpos Nat.zero_lt_one)).2 ∧
        (seg[seg.length - 1]'(Nat.sub_lt hpos Nat.zero_lt_one)).2 =
          some (ring ⟨(r.val + 1) % L, Nat.mod_lt _ hL_pos⟩) := by
    intro r
    let nxt : srcs := ring ⟨(r.val + 1) % L, Nat.mod_lt _ hL_pos⟩
    have hp_reach : Relation.ReflTransGen (Envies u A) (ring r).1 (champ nxt) := by
      rw [← hring_step r]
      exact hprev nxt
    obtain ⟨p, _, hplen, hp0, hplast, hpsteps⟩ := exists_simple_path_of_reflTransGen hp_reach
    let seg : List (ι × Option srcs) :=
      List.ofFn (fun k : Fin p.length =>
        (p[k.val], if k.val + 1 < p.length then none else some nxt))
    have hseglen : seg.length = p.length := by simp [seg]
    have hsegpos : 0 < seg.length := by omega
    refine ⟨seg, hsegpos, ?_, ?_, ?_, ?_⟩
    · simp only [seg, List.getElem_ofFn]; exact hp0
    · intro k hk
      simp only [hseglen] at hk
      simp only [seg, List.getElem_ofFn, hk, ↓reduceIte, stepRel]
      exact ⟨hpsteps k hk, trivial⟩
    · simp only [seg, List.getElem_ofFn, hseglen]
      have hnotlt : ¬ (p.length - 1 + 1 < p.length) := by omega
      simp only [hnotlt, ↓reduceIte, stepRel]
      exact ⟨rfl, hplast⟩
    · simp only [seg, List.getElem_ofFn, hseglen]
      have hnotlt : ¬ (p.length - 1 + 1 < p.length) := by omega
      simp only [hnotlt, ↓reduceIte]
      rfl
  choose seg hseg_pos hseg_start hseg_mid hseg_end hseg_col using hseg
  -- Prove by induction on `m ≤ L` that prefix concatenation of `seg 0 ++ ... ++ seg (m-1)` is a valid path!
  have hprefix : ∀ m (hm : m ≤ L), 0 < m →
      ∃ w : List (ι × Option srcs), ∃ hwpos : 0 < w.length,
        (w[0]'hwpos).1 = (ring ⟨0, hL_pos⟩).1 ∧
        (∀ k (hk : k + 1 < w.length), stepRel (w[k]).1 (w[k + 1]).1 (w[k]).2) ∧
        stepRel (w[w.length - 1]'(Nat.sub_lt hwpos Nat.zero_lt_one)).1
          (ring ⟨m % L, Nat.mod_lt _ hL_pos⟩).1
          (w[w.length - 1]'(Nat.sub_lt hwpos Nat.zero_lt_one)).2 ∧
        (∀ k (hk : k < w.length) (s : srcs), (w[k]).2 = some s →
          ∃ r : Fin L, r.val < m ∧ s = ring ⟨(r.val + 1) % L, Nat.mod_lt _ hL_pos⟩) ∧
        (∀ k₁ k₂ (hk₁ : k₁ < w.length) (hk₂ : k₂ < w.length) (s : srcs),
          (w[k₁]).2 = some s → (w[k₂]).2 = some s → k₁ = k₂) := by
    intro m
    induction m with
    | zero => intro _ h0; omega
    | succ m ih =>
      intro hm _
      by_cases hm0 : m = 0
      · subst hm0
        let r0 : Fin L := ⟨0, hL_pos⟩
        refine ⟨seg r0, hseg_pos r0, hseg_start r0,
          fun k hk => (hseg_mid r0 k hk).1, hseg_end r0, ?_, ?_⟩
        · intro k hk s hks
          by_cases hlt : k + 1 < (seg r0).length
          · rw [(hseg_mid r0 k hlt).2] at hks; simp at hks
          · have hkeq : k = (seg r0).length - 1 := by omega
            subst hkeq
            rw [hseg_col r0] at hks
            exact ⟨r0, by omega, Option.some.inj hks.symm⟩
        · intro k₁ k₂ hk₁ hk₂ s hs₁ hs₂
          have h1 : ¬ (k₁ + 1 < (seg r0).length) := fun h => by
            rw [(hseg_mid r0 k₁ h).2] at hs₁; simp at hs₁
          have h2 : ¬ (k₂ + 1 < (seg r0).length) := fun h => by
            rw [(hseg_mid r0 k₂ h).2] at hs₂; simp at hs₂
          omega
      · obtain ⟨w, hwpos, hw0, hwsteps, hwend, hwcols, hwinj⟩ := ih (by omega) (by omega)
        let rm : Fin L := ⟨m, by omega⟩
        let s' := seg rm
        have hs'_pos : 0 < s'.length := hseg_pos rm
        have hs'_len_eq : s'.length = (seg rm).length := rfl
        have hrm_val : rm.val = m := rfl
        have hmodm : m % L = m := Nat.mod_eq_of_lt (by omega)
        refine ⟨w ++ s', by simp; omega, ?_, ?_, ?_, ?_, ?_⟩
        · rw [List.getElem_append_left hwpos]; exact hw0
        · intro k hk
          rw [List.length_append] at hk
          by_cases hkw : k + 1 < w.length
          · rw [List.getElem_append_left (by omega), List.getElem_append_left hkw]
            exact hwsteps k hkw
          · by_cases hkeq : k < w.length
            · have hk_last : k = w.length - 1 := by omega
              subst hk_last
              rw [List.getElem_append_left (by omega)]
              rw [List.getElem_append_right (by omega)]
              have hsub0 : w.length - 1 + 1 - w.length = 0 := by omega
              simp only [hsub0]
              have hs0 : (s'[0]'hs'_pos).1 = (ring rm).1 := hseg_start rm
              rw [hs0]
              simpa [hmodm, rm] using hwend
            · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
              have hsub : k + 1 - w.length = (k - w.length) + 1 := by omega
              simp only [hsub]
              exact (hseg_mid rm (k - w.length) (by omega)).1
        · have hidx : (w ++ s').length - 1 = w.length + (s'.length - 1) := by
            rw [List.length_append]; omega
          simp only [hidx]
          rw [List.getElem_append_right (by omega)]
          have hsub : w.length + (s'.length - 1) - w.length = s'.length - 1 := by omega
          simp only [hsub]
          have hrm_succ : (rm.val + 1) % L = (m + 1) % L := rfl
          simpa [hrm_succ] using hseg_end rm
        · intro k hk s hks
          rw [List.length_append] at hk
          by_cases hkw : k < w.length
          · rw [List.getElem_append_left hkw] at hks
            obtain ⟨r, hr, hrs⟩ := hwcols k hkw s hks
            exact ⟨r, by omega, hrs⟩
          · rw [List.getElem_append_right (by omega)] at hks
            by_cases hlt : k - w.length + 1 < s'.length
            · rw [(hseg_mid rm (k - w.length) hlt).2] at hks; simp at hks
            · have hkeq : k - w.length = s'.length - 1 := by omega
              simp only [hkeq] at hks
              rw [hseg_col rm] at hks
              exact ⟨rm, by omega, Option.some.inj hks.symm⟩
        · intro k₁ k₂ hk₁ hk₂ s hs₁ hs₂
          rw [List.length_append] at hk₁ hk₂
          by_cases h1 : k₁ < w.length <;> by_cases h2 : k₂ < w.length
          · rw [List.getElem_append_left h1] at hs₁
            rw [List.getElem_append_left h2] at hs₂
            exact hwinj k₁ k₂ h1 h2 s hs₁ hs₂
          · rw [List.getElem_append_left h1] at hs₁
            rw [List.getElem_append_right (by omega)] at hs₂
            obtain ⟨r₁, hr₁, hs₁_eq⟩ := hwcols k₁ h1 s hs₁
            have hlt2 : ¬ (k₂ - w.length + 1 < s'.length) := fun h => by
              rw [(hseg_mid rm (k₂ - w.length) h).2] at hs₂; simp at hs₂
            have hk₂_eq : k₂ - w.length = s'.length - 1 := by omega
            simp only [hk₂_eq] at hs₂
            rw [hseg_col rm] at hs₂
            have hs₂_eq : s = ring ⟨(rm.val + 1) % L, Nat.mod_lt _ hL_pos⟩ :=
              Option.some.inj hs₂.symm
            have hring_eq := hring_inj (hs₁_eq.symm.trans hs₂_eq)
            have hval_eq : (r₁.val + 1) % L = (rm.val + 1) % L := congrArg Fin.val hring_eq
            have h1_lt : r₁.val + 1 < L := by omega
            rw [Nat.mod_eq_of_lt h1_lt] at hval_eq
            by_cases hrm_lt : rm.val + 1 < L
            · rw [Nat.mod_eq_of_lt hrm_lt] at hval_eq; omega
            · have hrm_eq : rm.val + 1 = L := by omega
              rw [hrm_eq, Nat.mod_self] at hval_eq; omega
          · rw [List.getElem_append_right (by omega)] at hs₁
            rw [List.getElem_append_left h2] at hs₂
            obtain ⟨r₂, hr₂, hs₂_eq⟩ := hwcols k₂ h2 s hs₂
            have hlt1 : ¬ (k₁ - w.length + 1 < s'.length) := fun h => by
              rw [(hseg_mid rm (k₁ - w.length) h).2] at hs₁; simp at hs₁
            have hk₁_eq : k₁ - w.length = s'.length - 1 := by omega
            simp only [hk₁_eq] at hs₁
            rw [hseg_col rm] at hs₁
            have hs₁_eq : s = ring ⟨(rm.val + 1) % L, Nat.mod_lt _ hL_pos⟩ :=
              Option.some.inj hs₁.symm
            have hring_eq := hring_inj (hs₂_eq.symm.trans hs₁_eq)
            have hval_eq : (r₂.val + 1) % L = (rm.val + 1) % L := congrArg Fin.val hring_eq
            have h2_lt : r₂.val + 1 < L := by omega
            rw [Nat.mod_eq_of_lt h2_lt] at hval_eq
            by_cases hrm_lt : rm.val + 1 < L
            · rw [Nat.mod_eq_of_lt hrm_lt] at hval_eq; omega
            · have hrm_eq : rm.val + 1 = L := by omega
              rw [hrm_eq, Nat.mod_self] at hval_eq; omega
          · rw [List.getElem_append_right (by omega)] at hs₁
            rw [List.getElem_append_right (by omega)] at hs₂
            have hlt1 : ¬ (k₁ - w.length + 1 < s'.length) := fun h => by
              rw [(hseg_mid rm (k₁ - w.length) h).2] at hs₁; simp at hs₁
            have hlt2 : ¬ (k₂ - w.length + 1 < s'.length) := fun h => by
              rw [(hseg_mid rm (k₂ - w.length) h).2] at hs₂; simp at hs₂
            omega
  -- Instantiate at `m = L` to obtain a valid closed walk!
  have hex_walk : ∃ n : ℕ, ∃ w : List (ι × Option srcs), w.length = n ∧ IsValidWalk w := by
    obtain ⟨w, hwpos, hw0, hwsteps, hwend, _, hwinj⟩ := hprefix L le_rfl hL_pos
    refine ⟨w.length, w, rfl, hwpos, ?_, hwinj⟩
    intro k hk
    by_cases hk1 : k + 1 < w.length
    · have hmod : (k + 1) % w.length = k + 1 := Nat.mod_eq_of_lt hk1
      simp only [hmod]
      exact hwsteps k hk1
    · have hkeq : k = w.length - 1 := by omega
      have hmod : (k + 1) % w.length = 0 := by
        have : k + 1 = w.length := by omega
        rw [this, Nat.mod_self]
      simp only [hmod, hw0]
      have hLmod : L % L = 0 := Nat.mod_self L
      simpa [hkeq, hLmod] using hwend
  -- Minimize length of a valid closed walk to get `Nodup` vertices!
  obtain ⟨w, hwlen_eq, hwpos, hwsteps, hwinj⟩ := Nat.find_spec hex_walk
  have hwmin : ∀ w', IsValidWalk w' → w.length ≤ w'.length := fun w' hw' => by
    rw [hwlen_eq]
    exact Nat.find_min' hex_walk ⟨w', rfl, hw'⟩
  have hnodup : (w.map Prod.fst).Nodup := by
    rw [List.nodup_iff_injective_getElem]
    have haux : ∀ a b, (ha : a < w.length) → (hb : b < w.length) →
        (w[a]'ha).1 = (w[b]'hb).1 → a < b → False := by
      intro a b ha hb hab hlt
      let sub : List (ι × Option srcs) := (w.drop a).take (b - a)
      have hsub_len : sub.length = b - a := by
        simp only [sub, List.length_take, List.length_drop]; omega
      have hsub_get : ∀ k (hk : k < sub.length), sub[k] = w[a + k]'(by omega) := fun k hk => by
        simp [sub]
      have hsub_valid : IsValidWalk sub := by
        refine ⟨by omega, ?_, ?_⟩
        · intro k hk
          rw [hsub_get k hk]
          by_cases hk1 : k + 1 < sub.length
          · have hmod : (k + 1) % sub.length = k + 1 := Nat.mod_eq_of_lt hk1
            simp only [hmod]
            rw [hsub_get (k + 1) hk1]
            have hst := hwsteps (a + k) (by omega)
            have hmodw : (a + k + 1) % w.length = a + (k + 1) := by
              rw [Nat.mod_eq_of_lt (by omega)]; omega
            simpa [hmodw] using hst
          · have hkeq : k + 1 = sub.length := by omega
            have hmod : (k + 1) % sub.length = 0 := by rw [hkeq, Nat.mod_self]
            simp only [hmod]
            rw [hsub_get 0 (by omega)]
            have hst := hwsteps (a + k) (by omega)
            have hak1 : a + k + 1 = b := by omega
            have hmodw : (a + k + 1) % w.length = b := by rw [hak1, Nat.mod_eq_of_lt hb]
            simp only [hmodw] at hst
            simpa [hab] using hst
        · intro k₁ k₂ hk₁ hk₂ s hs₁ hs₂
          rw [hsub_get k₁ hk₁] at hs₁
          rw [hsub_get k₂ hk₂] at hs₂
          have := hwinj (a + k₁) (a + k₂) (by omega) (by omega) s hs₁ hs₂
          omega
      have := hwmin sub hsub_valid
      omega
    intro ⟨a, ha⟩ ⟨b, hb⟩ hab
    simp only [List.length_map] at ha hb
    simp only [List.getElem_map] at hab
    by_contra hne
    have hab_ne : a ≠ b := fun h => hne (Fin.ext h)
    rcases lt_or_gt_of_ne hab_ne with hlt | hgt
    · exact haux a b ha hb hab hlt
    · exact haux b a hb ha hab.symm hgt
  -- Convert the shortest valid walk `w` into a `PICycle u A`!
  let verts := w.map Prod.fst
  have hvlen : verts.length = w.length := by simp [verts]
  refine ⟨{
    verts := verts
    nodup := hnodup
    pos_len := by omega
    newBundle := fun k =>
      let hk : k.val < w.length := by omega
      match (w[k.val]'hk).2 with
      | none => A.bundle (w[(k.val + 1) % w.length]'(Nat.mod_lt _ hwpos)).1
      | some s => champB s
    optGood := fun k =>
      let hk : k.val < w.length := by omega
      ((w[k.val]'hk).2).map (fun s => (goodOf s).1)
    improves := fun k => by
      dsimp only
      have hk : k.val < w.length := by omega
      have hv : verts[k.val] = (w[k.val]'hk).1 := by simp [verts]
      rw [hv]
      have hst := hwsteps k.val hk
      cases hc : (w[k.val]'hk).2 with
      | none =>
        rw [hc] at hst
        exact hst
      | some s =>
        rw [hc] at hst
        rcases hst with ⟨_, hxeq⟩
        rw [hxeq]
        exact (hchamp s).2.2.1
    not_efx0_envied := fun k a x hx => by
      dsimp only at hx ⊢
      have hk : k.val < w.length := by omega
      cases hc : (w[k.val]'hk).2 with
      | none =>
        simp only [hc] at hx ⊢
        exact hEFX a _ x hx
      | some s =>
        simp only [hc] at hx ⊢
        exact (hchamp s).2.not_efx0_envied a x hx
    subset_next := fun k => by
      dsimp only
      have hk : k.val < w.length := by omega
      have hnxt : verts[(k.val + 1) % verts.length]'(Nat.mod_lt _ (by omega)) =
          (w[(k.val + 1) % w.length]'(Nat.mod_lt _ hwpos)).1 := by
        simp [verts, hvlen]
      rw [hnxt]
      have hst := hwsteps k.val hk
      cases hc : (w[k.val]'hk).2 with
      | none =>
        simp only [Option.map_none]
        exact Finset.Subset.rfl
      | some s =>
        rw [hc] at hst
        simp only [Option.map_some, hst.1]
        exact ⟨(hchamp s).1, (hchamp s).2.1⟩
    goods_inj := fun k₁ k₂ g hg₁ hg₂ => by
      dsimp only at hg₁ hg₂
      have hk₁ : k₁.val < w.length := by omega
      have hk₂ : k₂.val < w.length := by omega
      cases h1 : (w[k₁.val]'hk₁).2 with
      | none => rw [h1] at hg₁; simp at hg₁
      | some s₁ =>
        rw [h1] at hg₁
        cases h2 : (w[k₂.val]'hk₂).2 with
        | none => rw [h2] at hg₂; simp at hg₂
        | some s₂ =>
          rw [h2] at hg₂
          have hgeq : (goodOf s₁).1 = (goodOf s₂).1 :=
            (Option.some.inj hg₁).trans (Option.some.inj hg₂).symm
          have hs_eq : s₁ = s₂ := hgood_inj (Subtype.ext hgeq)
          subst hs_eq
          exact Fin.ext (hwinj k₁.val k₂.val hk₁ hk₂ s₁ h1 h2)
  }, ?_⟩
  -- Since `A` is envy-acyclic, `w` cannot consist solely of `none` edges; hence some `k` has
  -- `(w[k]).2 = some s`, whose successor `w[(k+1)%w.length].1 = s.1` is unenvied (`s ∈ srcs`)!
  have hex_some : ∃ k : Fin w.length, ∃ s : srcs, (w[k.val]).2 = some s := by
    by_contra hall
    push Not at hall
    have hnone : ∀ k (hk : k < w.length), (w[k]).2 = none := by
      intro k hk
      cases hc : (w[k]).2 with
      | none => rfl
      | some s => exact absurd hc (hall ⟨k, hk⟩ s)
    have hcyc : IsDirectedCycle (Envies u A) verts := by
      refine ⟨by omega, fun k hk => ?_⟩
      have hk' : k < w.length := by omega
      have hst := hwsteps k hk'
      rw [hnone k hk'] at hst
      have hv1 : verts[k] = (w[k]'hk').1 := by simp [verts]
      have hv2 : verts[(k + 1) % verts.length]'(Nat.mod_lt _ (by omega)) =
          (w[(k + 1) % w.length]'(Nat.mod_lt _ hwpos)).1 := by
        simp [verts, hvlen]
      rw [hv1, hv2]
      exact hst
    -- Build `Relation.TransGen (Envies u A) verts[0] verts[0]` from `IsDirectedCycle`
    have hreach : ∀ t (ht : t ≤ verts.length), 0 < t →
        Relation.TransGen (Envies u A) (verts[0]'(by omega))
          (verts[t % verts.length]'(Nat.mod_lt _ (by omega))) := by
      intro t
      induction t with
      | zero => intro _ h0; omega
      | succ m ih =>
        intro hm _
        by_cases hm0 : m = 0
        · subst hm0
          exact Relation.TransGen.single (hcyc.2 0 (by omega))
        · have hprev := ih (by omega) (by omega)
          have hstep := hcyc.2 m (by omega)
          have hmodm : m % verts.length = m := Nat.mod_eq_of_lt (by omega)
          simp only [hmodm] at hprev
          exact Relation.TransGen.tail hprev hstep
    have hloop := hreach verts.length le_rfl (by omega)
    simp only [Nat.mod_self] at hloop
    exact hacyc _ hloop
  obtain ⟨k, s, hks⟩ := hex_some
  have hst := hwsteps k.val k.isLt
  rw [hks] at hst
  refine ⟨s.1, ?_, (Finset.mem_filter.mp s.2).2⟩
  rw [← hst.1]
  have hmem : (w[(k.val + 1) % w.length]'(Nat.mod_lt _ hwpos)) ∈ w := List.getElem_mem _
  exact List.mem_map_of_mem hmem

/-- **Source-Count Charity Bound**: At any Pareto-maximal partial `EFX0` allocation `A` under a
strictly monotone valuation `u` (with `Nonempty ι`), the unallocated pool has strictly fewer
goods than any set `S` containing all unenvied agents (sources of the envy graph)! -/
lemma card_pool_lt_card_of_unenvied_subset [Fintype ι] [Nonempty ι] [DecidableEq ι]
    [Fintype γ] [DecidableEq γ] [LinearOrder α]
    {u : ι → Finset γ → α} (hsm : StrictMonotoneVal u) {A : PartialAlloc ι γ}
    (hEFX : IsEFX0 u A)
    (hmax : ∀ B : PartialAlloc ι γ, IsEFX0 u B → ¬ ParetoDominates u A B)
    {S : Finset ι} (hS : ∀ s : ι, IsUnenvied u A s → s ∈ S) :
    A.pool.card < S.card := by
  by_contra hge
  push Not at hge
  have hacyc := envyAcyclic_of_paretoMax hEFX hmax
  obtain ⟨C, _, _, _⟩ := exists_piCycle_of_pool_ge_sources hsm hEFX hacyc hS hge
  obtain ⟨B, hB_EFX, hpd, _, _⟩ := exists_paretoDominates_of_piCycle hEFX C
  exact hmax B hB_EFX hpd

/-- Corollary (Mahara Lemma `lem: one edge`): At any Pareto-maximal `EFX0` allocation `A`:
1. `A.pool.card < Fintype.card ι` (i.e. `A.pool.card ≤ Fintype.card ι - 1`);
2. If `∃ i j, Envies u A i j`, then `A.pool.card + 2 ≤ Fintype.card ι` (i.e. `≤ n - 2`)! -/
lemma card_pool_lt_card_agents_of_paretoMax [Fintype ι] [Nonempty ι] [DecidableEq ι]
    [Fintype γ] [DecidableEq γ] [LinearOrder α]
    {u : ι → Finset γ → α} (hsm : StrictMonotoneVal u) {A : PartialAlloc ι γ}
    (hEFX : IsEFX0 u A)
    (hmax : ∀ B : PartialAlloc ι γ, IsEFX0 u B → ¬ ParetoDominates u A B) :
    A.pool.card < Fintype.card ι := by
  simpa using card_pool_lt_card_of_unenvied_subset hsm hEFX hmax
    (S := Finset.univ) (fun s _ => Finset.mem_univ s)

lemma card_pool_le_sub_two_of_envy_and_paretoMax [Fintype ι] [Nonempty ι] [DecidableEq ι]
    [Fintype γ] [DecidableEq γ] [LinearOrder α]
    {u : ι → Finset γ → α} (hsm : StrictMonotoneVal u) {A : PartialAlloc ι γ}
    (hEFX : IsEFX0 u A)
    (hmax : ∀ B : PartialAlloc ι γ, IsEFX0 u B → ¬ ParetoDominates u A B)
    (henv : ∃ i j, Envies u A i j) :
    A.pool.card + 2 ≤ Fintype.card ι := by
  obtain ⟨i, j, hij⟩ := henv
  have hlt := card_pool_lt_card_of_unenvied_subset hsm hEFX hmax
    (S := Finset.univ.erase j) (fun s hs =>
      Finset.mem_erase.mpr ⟨fun h => hs i (h ▸ hij), Finset.mem_univ s⟩)
  rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ] at hlt
  have hpos : 0 < Fintype.card ι := Fintype.card_pos
  omega

end ChampionAndPICycle

/-! ## Section 4: CKMS (2020) `n - 1` Charity & Mahara (2024) / BCFF (2022) `n - 2` Charity -/

section ExactCharityBounds

variable {ι γ R : Type*}

/-- **Chaudhury–Kavitha–Mehlhorn–Sgouritsa (2020) — `n - 1` Charity Theorem**:
Every finite instance with `n ≥ 1` agents and arbitrary monotone valuations admits a partial
`EFX0` allocation with at most `n - 1` unallocated goods (i.e. `< n`) such that no agent envies
the charity pool. -/
theorem exists_efx0_charity_n_sub_one [Fintype ι] [Nonempty ι] [DecidableEq ι]
    [Fintype γ] [DecidableEq γ] [LinearOrder R]
    {val : ι → Finset γ → R} (hmono : MonotoneVal val) :
    ∃ A : PartialAlloc ι γ,
      IsEFX0 val A ∧ NoPoolEnvy val A ∧ A.pool.card < Fintype.card ι := by
  let u := ndVal val
  have hsm : StrictMonotoneVal u := ndVal_strictMonotone hmono
  obtain ⟨A, hEFX, hmax⟩ := exists_paretoMax_efx0 u
  have hnoPool := noPoolEnvy_of_paretoMax hEFX hmax
  have hlt := card_pool_lt_card_agents_of_paretoMax hsm hEFX hmax
  exact ⟨A, isEFX0_of_ndVal hEFX, noPoolEnvy_of_ndVal hnoPool, hlt⟩

/-- Additive specialization of CKMS (2020) `n - 1` charity. -/
theorem exists_efx0_charity_n_sub_one_additive [Fintype ι] [Nonempty ι] [DecidableEq ι]
    [Fintype γ] [DecidableEq γ] [AddCommMonoid R] [LinearOrder R] [IsOrderedAddMonoid R]
    {v : ι → γ → R} (hv : NonnegVal v) :
    ∃ A : PartialAlloc ι γ,
      IsEFX0 (bundleVal v) A ∧ NoPoolEnvy (bundleVal v) A ∧ A.pool.card < Fintype.card ι :=
  exists_efx0_charity_n_sub_one (monotoneVal_bundleVal hv)

/-- Helper for Mahara (2024) `n - 2` charity: at an allocation `A` with `n - 1` pool goods and
an envy-free state (`∀ i j, ¬ Envies u A i j`), if there is no `PICycle`, then starting from the
least-important agent `a_1` and following `g_t`-champions backwards yields a Hamiltonian path
`a_n →_{g_{n-1}} a_{n-1} → ... →_{g_1} a_1` of all `n` distinct agents. -/
private lemma exists_hamiltonian_champion_path [Fintype ι] [DecidableEq ι]
    [Fintype γ] [DecidableEq γ] [LinearOrder α]
    {u : ι → Finset γ → α} (hsm : StrictMonotoneVal u) {A : PartialAlloc ι γ}
    (hEFX : IsEFX0 u A)
    (hmax : ∀ B : PartialAlloc ι γ, IsEFX0 u B → ¬ ParetoDominates u A B)
    (hcard : A.pool.card + 1 = Fintype.card ι)
    (a_start : ι) :
    ∃ (a : Fin (Fintype.card ι) → ι)
      (g : Fin (Fintype.card ι - 1) → γ)
      (T : Fin (Fintype.card ι - 1) → Finset γ),
      Function.Bijective a ∧
      a ⟨0, by have := Fintype.card_pos_iff.mpr ⟨a_start⟩; omega⟩ = a_start ∧
      Function.Injective g ∧
      ∀ k : Fin (Fintype.card ι - 1),
        Champions u A (g k) (a ⟨k.val + 1, by omega⟩) (a ⟨k.val, by omega⟩) (T k) := by
  classical
  have hn_pos : 0 < Fintype.card ι := Fintype.card_pos_iff.mpr ⟨a_start⟩
  let n := Fintype.card ι
  have hpool_eq : A.pool.card = n - 1 := by omega
  let ePool : Fin (n - 1) ≃ A.pool :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hpool_eq])).symm
  let g : Fin (n - 1) → γ := fun k => (ePool k).1
  have hg_mem : ∀ k, g k ∈ A.pool := fun k => (ePool k).2
  have hg_inj : Function.Injective g := fun k₁ k₂ h => ePool.injective (Subtype.ext h)
  -- For every agent `x` and `k : Fin (n - 1)`, pick a `g k`-champion `ch k x` with bundle `chB k x`
  have hch_ex : ∀ (k : Fin (n - 1)) (x : ι), ∃ y T, Champions u A (g k) y x T :=
    fun k x => exists_champion hsm (hg_mem k) x
  choose ch chB hch using hch_ex
  -- Build chain `a(0) = a_start`, `a(k+1) = ch k (a k)`!
  let a : ∀ m : ℕ, m < n → ι := fun m =>
    Nat.rec (fun _ => a_start) (fun k ih hk => ch ⟨k, by omega⟩ (ih (by omega))) m
  have ha_step : ∀ k (hk : k < n - 1),
      Champions u A (g ⟨k, hk⟩) (a (k + 1) (by omega)) (a k (by omega))
        (chB ⟨k, hk⟩ (a k (by omega))) := by
    intro k hk
    exact hch ⟨k, hk⟩ (a k (by omega))
  -- Prove `a` is injective (any repetition `a i = a j` with `i < j` closes a `PICycle`!)
  have ha_inj : ∀ i j (hi : i < n) (hj : j < n), a i hi = a j hj → i = j := by
    intro i j hi hj heq
    by_contra hne
    wlog hlt : i < j generalizing i j
    · exact this j i hj hi heq.symm (Ne.symm hne) (by omega)
    -- Pick the FIRST repetition (minimal `j - i`)! Actually, take minimal `j'` with `∃ i' < j', a i' = a j'`!
    let P : ℕ → Prop := fun d => 0 < d ∧ ∃ r : ℕ, ∃ hr : r + d < n, a r (by omega) = a (r + d) hr
    have hex_rep : ∃ d : ℕ, P d :=
      ⟨j - i, by omega, i, by omega, by simpa [Nat.add_sub_cancel' (le_of_lt hlt)] using heq⟩
    have : DecidablePred P := Classical.decPred P
    let d := Nat.find hex_rep
    have hd_spec := Nat.find_spec hex_rep
    have hd_pos : 0 < d := hd_spec.1
    obtain ⟨r, hr, hreq⟩ := hd_spec.2
    -- In the reverse segment `a (r + d), a (r + d - 1), ..., a (r + 1)`:
    -- each `a (r + d - t)` champions `a (r + d - t - 1)` using `g (r + d - t - 1)`!
    let verts : List ι := List.ofFn (fun t : Fin d => a (r + d - t.val) (by omega))
    have hvlen : verts.length = d := List.length_ofFn
    have hnodup : verts.Nodup := by
      rw [List.nodup_iff_injective_getElem]
      have haux : ∀ t₁ t₂, (ht₁ : t₁ < d) → (ht₂ : t₂ < d) →
          a (r + d - t₁) (by omega) = a (r + d - t₂) (by omega) → t₁ < t₂ → False := by
        intro t₁ t₂ ht₁ ht₂ ht hlt'
        have hdiff_lt : t₂ - t₁ < d := by omega
        have hsum : (r + d - t₂) + (t₂ - t₁) = r + d - t₁ := by omega
        exact Nat.find_min hex_rep hdiff_lt
          ⟨by omega, r + d - t₂, by omega, by simpa [hsum] using ht.symm⟩
      intro ⟨t₁, ht₁⟩ ⟨t₂, ht₂⟩ ht
      simp only [hvlen] at ht₁ ht₂
      simp only [verts, List.getElem_ofFn] at ht
      by_contra hne'
      have hne_val : t₁ ≠ t₂ := fun h => hne' (Fin.ext h)
      rcases lt_or_gt_of_ne hne_val with hlt' | hgt'
      · exact haux t₁ t₂ ht₁ ht₂ ht hlt'
      · exact haux t₂ t₁ ht₂ ht₁ ht.symm hgt'
    let C : PICycle u A := {
      verts := verts
      nodup := hnodup
      pos_len := by omega
      newBundle := fun k => chB ⟨r + d - k.val - 1, by omega⟩ (a (r + d - k.val - 1) (by omega))
      optGood := fun k => some (g ⟨r + d - k.val - 1, by omega⟩)
      improves := fun k => by
        have hk : k.val < d := by omega
        have hstep := ha_step (r + d - k.val - 1) (by omega)
        have hidx : r + d - k.val - 1 + 1 = r + d - k.val := by omega
        have hv : verts[k.val] = a (r + d - k.val) (by omega) := by
          simp [verts]
        rw [hv]
        simpa [hidx] using hstep.2.2.1
      not_efx0_envied := fun k x y hy => by
        have hstep := ha_step (r + d - k.val - 1) (by omega)
        exact hstep.2.not_efx0_envied x y hy
      subset_next := fun k => by
        dsimp only
        have hk : k.val < d := by omega
        have hstep := ha_step (r + d - k.val - 1) (by omega)
        have hnxt : verts[(k.val + 1) % verts.length]'(Nat.mod_lt _ (by omega)) =
            a (r + d - k.val - 1) (by omega) := by
          by_cases hk1 : k.val + 1 < d
          · have hmod : (k.val + 1) % verts.length = k.val + 1 := Nat.mod_eq_of_lt (by omega)
            simp only [hmod, verts, List.getElem_ofFn, Nat.sub_sub]
          · have hkeq : k.val + 1 = verts.length := by omega
            have hmod : (k.val + 1) % verts.length = 0 := by rw [hkeq, Nat.mod_self]
            simp only [hmod, verts, List.getElem_ofFn, Nat.sub_zero]
            have hidx : r + d - k.val - 1 = r := by omega
            simp only [hidx]
            exact hreq.symm
        rw [hnxt]
        exact ⟨hstep.1, hstep.2.1⟩
      goods_inj := fun k₁ k₂ g' hg₁ hg₂ => by
        have heq_g := (Option.some.inj hg₁).trans (Option.some.inj hg₂).symm
        have hfin := hg_inj heq_g
        have hval := congrArg Fin.val hfin
        dsimp only at hval
        exact Fin.ext (by omega)
    }
    obtain ⟨B, hB_EFX, hpd, _, _⟩ := exists_paretoDominates_of_piCycle hEFX C
    exact hmax B hB_EFX hpd
  let aFin : Fin n → ι := fun k => a k.val k.isLt
  have haFin_inj : Function.Injective aFin := fun k₁ k₂ h =>
    Fin.ext (ha_inj k₁.val k₂.val k₁.isLt k₂.isLt h)
  have haFin_bij : Function.Bijective aFin :=
    (Fintype.bijective_iff_injective_and_card aFin).mpr ⟨haFin_inj, by simp [n]⟩
  exact ⟨aFin, g, fun k => chB k (aFin ⟨k.val, by omega⟩), haFin_bij, rfl, hg_inj,
    fun k => ha_step k.val k.isLt⟩

/-- **Berger–Cohen–Feldman–Fiat (2022) / Mahara (2024) — `n - 2` Charity Theorem**:
Every finite instance with `n ≥ 2` agents and arbitrary monotone valuations admits a partial
`EFX0` allocation with at most `n - 2` unallocated goods (i.e. `pool.card + 2 ≤ n`) such that
no agent envies the charity pool! -/
theorem exists_efx0_charity_n_sub_two [Fintype ι] [DecidableEq ι]
    [Fintype γ] [DecidableEq γ] [LinearOrder R]
    (hn : 2 ≤ Fintype.card ι)
    {val : ι → Finset γ → R} (hmono : MonotoneVal val) :
    ∃ A : PartialAlloc ι γ,
      IsEFX0 val A ∧ NoPoolEnvy val A ∧ A.pool.card + 2 ≤ Fintype.card ι := by
  classical
  have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  let u := ndVal val
  have hsm : StrictMonotoneVal u := ndVal_strictMonotone hmono
  let n := Fintype.card ι
  let ord : Fin n ≃ ι := (Fintype.equivFin ι).symm
  obtain ⟨A, hEFX, hlexMax⟩ := exists_lexMax_efx0 u ord
  have hmax := not_paretoDominates_of_lexMax hlexMax
  have hnoPool := noPoolEnvy_of_paretoMax hEFX hmax
  refine ⟨A, isEFX0_of_ndVal hEFX, noPoolEnvy_of_ndVal hnoPool, ?_⟩
  by_contra hgt
  push Not at hgt
  have hlt_n := card_pool_lt_card_agents_of_paretoMax hsm hEFX hmax
  have hcard : A.pool.card + 1 = n := by omega
  -- If there is any envy edge at `A`, `card_pool_le_sub_two_of_envy_and_paretoMax` finishes immediately!
  have hnoenv : ∀ i j, ¬ Envies u A i j := fun i j hij =>
    absurd (card_pool_le_sub_two_of_envy_and_paretoMax hsm hEFX hmax ⟨i, j, hij⟩) (by omega)
  -- Let `a_start = ord (n - 1)` be the least-important agent in the lexicographic ordering `ord`.
  let a_start : ι := ord ⟨n - 1, by omega⟩
  obtain ⟨a, g, T, ha_bij, ha0, hg_inj, hchamp⟩ :=
    exists_hamiltonian_champion_path hsm hEFX hmax hcard a_start
  -- Every `k : Fin (n - 1)` gives a strict decomposition of `A.bundle (a k)` by `a (k + 1)` via `T k`.
  have hdecomp : ∀ k : Fin (n - 1),
      g k ∈ T k ∧ T k \ {g k} ⊂ A.bundle (a ⟨k.val, by omega⟩) ∧
      (A.bundle (a ⟨k.val, by omega⟩) \ (T k \ {g k})).Nonempty ∧
      insert (g k) (T k \ {g k}) = T k :=
    fun k => (hchamp k).decompose hsm hEFX hmax (hnoenv _ _)
  -- Candidate bundles for `a_start = a 0`: `{T 0, ..., T (n-2), A.bundle (a 1), ..., A.bundle (a (n-1))}`.
  -- Parameterize candidates by `c : Sum (Fin (n - 1)) (Fin (n - 1))`:
  --   `Sum.inl k` represents `T k` (for `k = 0 .. n-2`)
  --   `Sum.inr k` represents `A.bundle (a (k + 1))` (for `k = 0 .. n-2`)
  let candBundle : Fin (n - 1) ⊕ Fin (n - 1) → Finset γ := fun c =>
    match c with
    | Sum.inl k => T k
    | Sum.inr k => A.bundle (a ⟨k.val + 1, by omega⟩)
  have hcand_ne : (Finset.univ : Finset (Fin (n - 1) ⊕ Fin (n - 1))).Nonempty :=
    ⟨Sum.inl ⟨0, by omega⟩, Finset.mem_univ _⟩
  obtain ⟨cBest, _, hcBest_max⟩ :=
    Finset.univ.exists_max_image (fun c => u a_start (candBundle c)) hcand_ne
  -- Helper: any agent `a j` (`j ≠ 0`) is strictly before `a_start` in `ord`!
  have hord_lt : ∀ j : Fin n, 0 < j.val → (ord.symm (a j)).val < n - 1 := by
    intro j hj
    have hne : a j ≠ a_start := by
      rw [← ha0]
      exact fun h => by have := congrArg Fin.val (ha_bij.1 h); dsimp only at this; omega
    have hsymm_ne : ord.symm (a j) ≠ ⟨n - 1, by omega⟩ := by
      intro h
      apply hne
      simpa [a_start] using congrArg ord h
    have hlt := (ord.symm (a j)).isLt
    have : (ord.symm (a j)).val ≠ n - 1 := fun h => hsymm_ne (Fin.ext h)
    omega
  -- Helper: for any `idx : Fin n` with `1 ≤ idx.val`, `a_start` takes `Z` (either `T idx` with `idx < n-1`
  -- or `A.bundle (a idx)`), agents `a 1 .. a idx` shift up to `T 0 .. T (idx-1)`, and `a (idx+1) ..` keep `A.bundle`!
  -- Wait: case split on `cBest`!
  cases hc : cBest with
  | inl k =>
    by_cases hk0 : k.val = 0
    · -- **Case 2**: `Z = T 0`!
      -- Replace ONLY `a_start = a 0`'s bundle with `T 0`; everyone else keeps `A.bundle`!
      have hdisj : ∀ x, x ≠ a_start → Disjoint (T k) (A.bundle x) := by
        intro x hx
        have hsub : T k ⊆ insert (g k) (A.bundle a_start) := by
          have hk_eq : k = ⟨0, by omega⟩ := Fin.ext hk0
          have hch := (hchamp k).2.1
          have ha_eq : a ⟨k.val, by omega⟩ = a_start := by
            rw [← ha0]; congr 1; exact Fin.ext hk0
          rwa [ha_eq] at hch
        refine Disjoint.mono_left hsub ?_
        rw [Finset.disjoint_insert_left]
        exact ⟨A.not_mem_bundle_of_mem_pool (hchamp k).1 x, A.pairwise_disjoint (Ne.symm hx)⟩
      let A' : PartialAlloc ι γ := A.replaceBundle a_start (T k) hdisj
      have hA'_EFX : IsEFX0 u A' := by
        intro x y h hh
        by_cases hy : y = a_start
        · subst hy
          have hhT : h ∈ T k := by simpa [A'] using hh
          rw [PartialAlloc.bundle_replaceBundle_self]
          by_cases hx : x = a_start
          · subst hx
            rw [PartialAlloc.bundle_replaceBundle_self]
            exact le_of_lt (hsm a_start (Finset.sdiff_ssubset (Finset.singleton_subset_iff.mpr hhT)
              (Finset.singleton_nonempty h)))
          · rw [PartialAlloc.bundle_replaceBundle_ne _ _ _ _ hx]
            exact (hchamp k).2.not_efx0_envied x h hhT
        · rw [PartialAlloc.bundle_replaceBundle_ne _ _ _ _ hy] at hh ⊢
          by_cases hx : x = a_start
          · subst hx
            rw [PartialAlloc.bundle_replaceBundle_self]
            obtain ⟨jy, hjy⟩ := ha_bij.2 y
            have hjy_pos : 0 < jy.val := by
              by_contra h0
              have hj0 : jy = ⟨0, by omega⟩ := Fin.ext (by dsimp only; omega)
              rw [hj0, ha0] at hjy
              exact hy hjy.symm
            have hle_Z : u a_start (A.bundle y) ≤ u a_start (T k) := by
              have hcand := hcBest_max (Sum.inr ⟨jy.val - 1, by omega⟩) (Finset.mem_univ _)
              have hidx : (⟨jy.val - 1 + 1, by omega⟩ : Fin n) = jy := Fin.ext (by dsimp only; omega)
              simpa [hc, candBundle, hidx, hjy] using hcand
            exact le_trans (hsm.monotone a_start Finset.sdiff_subset) hle_Z
          · rw [PartialAlloc.bundle_replaceBundle_ne _ _ _ _ hx]
            exact hEFX x y h hh
      -- Now `a 1` envies `a_start` in `A'` (since `T 0` is `a 1`'s MES!), AND `A'.pool.card ≥ n - 1`!
      have ha1_ne : a ⟨1, by omega⟩ ≠ a_start := by
        rw [← ha0]
        exact fun h => by have := congrArg Fin.val (ha_bij.1 h); dsimp only at this; omega
      have ha1_env : Envies u A' (a ⟨1, by omega⟩) a_start := by
        unfold Envies
        rw [PartialAlloc.bundle_replaceBundle_ne _ _ _ _ ha1_ne,
          PartialAlloc.bundle_replaceBundle_self]
        have hch := (hchamp k).2.2.1
        have ha1_eq : a ⟨k.val + 1, by omega⟩ = a ⟨1, by omega⟩ := by
          congr 1; exact Fin.ext (by dsimp only; omega)
        rwa [ha1_eq] at hch
      -- Show `A'.pool.card + 1 ≥ n` (since `B_0 = A.bundle a_start \ (T 0 \ {g 0})` is nonempty,
      -- disjoint from `A.pool \ {g 0}`, and contained in `A'.pool`!)
      have hpool_A' : n - 1 ≤ A'.pool.card := by
        have hbot_ne : (A.bundle a_start \ (T k \ {g k})).Nonempty := by
          have hb := (hdecomp k).2.2.1
          have ha_eq : a ⟨k.val, by omega⟩ = a_start := by
            rw [← ha0]; congr 1; exact Fin.ext hk0
          rwa [ha_eq] at hb
        obtain ⟨b0, hb0⟩ := hbot_ne
        have hb0_in : b0 ∈ A.bundle a_start := (Finset.mem_sdiff.mp hb0).1
        have hb0_notT : b0 ∉ T k := by
          intro hmem
          have hne_g : b0 ≠ g k := fun heq =>
            A.not_mem_bundle_of_mem_pool (hchamp k).1 a_start (heq ▸ hb0_in)
          exact (Finset.mem_sdiff.mp hb0).2 (Finset.mem_sdiff.mpr ⟨hmem, by simp [hne_g]⟩)
        have hsub_pool : insert b0 (A.pool.erase (g k)) ⊆ A'.pool := by
          intro x hx
          rw [PartialAlloc.mem_pool_iff]
          intro z
          rcases Finset.mem_insert.mp hx with rfl | hx'
          · by_cases hz : z = a_start
            · subst hz; simpa [A'] using hb0_notT
            · rw [PartialAlloc.bundle_replaceBundle_ne _ _ _ _ hz]
              exact Finset.disjoint_left.mp (A.pairwise_disjoint (Ne.symm hz)) hb0_in
          · have hx_ne : x ≠ g k := (Finset.mem_erase.mp hx').1
            have hx_pool : x ∈ A.pool := (Finset.mem_erase.mp hx').2
            by_cases hz : z = a_start
            · subst hz
              rw [PartialAlloc.bundle_replaceBundle_self]
              intro hxT
              have hmem := (hchamp k).2.1 hxT
              rcases Finset.mem_insert.mp hmem with rfl | hxB
              · exact hx_ne rfl
              · exact A.not_mem_bundle_of_mem_pool hx_pool _ hxB
            · rw [PartialAlloc.bundle_replaceBundle_ne _ _ _ _ hz]
              exact A.not_mem_bundle_of_mem_pool hx_pool z
        have hb0_not_er : b0 ∉ A.pool.erase (g k) := fun h =>
          A.not_mem_bundle_of_mem_pool (Finset.mem_erase.mp h).2 a_start hb0_in
        have hcard_le := Finset.card_le_card hsub_pool
        rw [Finset.card_insert_of_notMem hb0_not_er,
          Finset.card_erase_of_mem (hchamp k).1] at hcard_le
        omega
      -- Either `A'` has an envy cycle (which must involve some agent `≠ a_start`!),
      -- OR `A'` is envy-acyclic and `A'.pool.card ≥ #(unenvied in A')` (since `a_start` is envied by `a 1`,
      -- there are at most `n - 1` unenvied agents in `A'`!) ⇒ `PICycle` in `A'`!
      -- In BOTH cases we obtain an `EFX0` allocation `A''` Pareto-dominating `A'` with SOME agent
      -- `x ≠ a_start` strictly better off than in `A'` (hence strictly better off than in `A`!),
      -- and every `y ≠ a_start` weakly better off than in `A` ⇒ `LexDominates u ord A A''`!!
      by_cases hacyc' : EnvyAcyclic u A'
      · have hsrcs_le : (Finset.univ.filter (IsUnenvied u A')).card ≤ n - 1 := by
          have ha_not : a_start ∉ Finset.univ.filter (IsUnenvied u A') := by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, IsUnenvied]
            exact fun h => h (a ⟨1, by omega⟩) ha1_env
          have hsub : Finset.univ.filter (IsUnenvied u A') ⊆ Finset.univ.erase a_start :=
            fun x hx => Finset.mem_erase.mpr ⟨fun h => ha_not (h ▸ hx), Finset.mem_univ x⟩
          have := Finset.card_le_card hsub
          rw [Finset.card_erase_of_mem (Finset.mem_univ a_start), Finset.card_univ] at this
          exact this
        obtain ⟨C, x, hx_mem, hx_unenv⟩ := exists_piCycle_of_pool_ge_sources hsm hA'_EFX hacyc'
          (S := Finset.univ.filter (IsUnenvied u A'))
          (fun s hs => Finset.mem_filter.mpr ⟨Finset.mem_univ s, hs⟩)
          (le_trans hsrcs_le hpool_A')
        have hx_ne : x ≠ a_start := fun h => by
          subst h
          exact hx_unenv (a ⟨1, by omega⟩) ha1_env
        obtain ⟨B, hB_EFX, _, hB_lt, hB_eq⟩ := exists_paretoDominates_of_piCycle hA'_EFX C
        have hB_ge_A : ∀ y, y ≠ a_start → u y (A.bundle y) ≤ u y (B.bundle y) := by
          intro y hy
          have h1 : A'.bundle y = A.bundle y := PartialAlloc.bundle_replaceBundle_ne _ _ _ _ hy
          rw [← h1]
          by_cases hyC : y ∈ C.verts
          · exact le_of_lt (hB_lt y hyC)
          · rw [hB_eq y hyC]
        have hx_lt_A : u x (A.bundle x) < u x (B.bundle x) := by
          rw [← PartialAlloc.bundle_replaceBundle_ne A a_start (T k) hdisj hx_ne]
          exact hB_lt x hx_mem
        obtain ⟨jx, hjx⟩ := ha_bij.2 x
        have hjx_pos : 0 < jx.val := by
          by_contra h0
          have : jx = ⟨0, by omega⟩ := Fin.ext (by dsimp only; omega)
          rw [this, ha0] at hjx; exact hx_ne hjx.symm
        have hdom : LexDominates u ord A B := by
          refine lexDominates_of_improve_before (j := ord.symm x) ?_ (by simpa using hx_lt_A)
          intro t ht
          have hne_as : ord t ≠ a_start := by
            intro h
            have ht_eq : t = ⟨n - 1, by omega⟩ := ord.injective h
            have ht_val : t.val = n - 1 := congrArg Fin.val ht_eq
            have hlt_x := hord_lt jx hjx_pos
            rw [hjx] at hlt_x
            have : t.val < (ord.symm x).val := ht
            omega
          exact hB_ge_A (ord t) hne_as
        exact hlexMax B hB_EFX hdom
      · -- `A'` has an envy cycle `c` (length ≥ 2, so it MUST contain some `x ≠ a_start`!)
        unfold EnvyAcyclic at hacyc'
        push Not at hacyc'
        obtain ⟨w, hloop⟩ := hacyc'
        obtain ⟨c, hnodup, hlen2, hcyc⟩ := exists_simple_cycle_of_transGen (envies_irrefl u A') hloop
        let B := rotateCycle A' c
        have hge' : ∀ y, u y (A'.bundle y) ≤ u y (B.bundle y) := rotateCycle_le hnodup hcyc
        have hB_EFX : IsEFX0 u B := hA'_EFX.permute hge'
        have hex_x : ∃ x ∈ c, x ≠ a_start := by
          by_cases h0 : c[0]'(by omega) = a_start
          · refine ⟨c[1]'(by omega), List.getElem_mem (by omega), fun h1 => ?_⟩
            have := (List.Nodup.getElem_inj_iff hnodup).mp (h0.trans h1.symm)
            omega
          · exact ⟨c[0]'(by omega), List.getElem_mem (by omega), h0⟩
        obtain ⟨x, hx_mem, hx_ne⟩ := hex_x
        have hB_ge_A : ∀ y, y ≠ a_start → u y (A.bundle y) ≤ u y (B.bundle y) := fun y hy => by
          rw [← PartialAlloc.bundle_replaceBundle_ne A a_start (T k) hdisj hy]
          exact hge' y
        have hx_lt_A : u x (A.bundle x) < u x (B.bundle x) := by
          rw [← PartialAlloc.bundle_replaceBundle_ne A a_start (T k) hdisj hx_ne]
          exact rotateCycle_lt_of_mem hnodup hcyc hx_mem
        obtain ⟨jx, hjx⟩ := ha_bij.2 x
        have hjx_pos : 0 < jx.val := by
          by_contra h0
          have : jx = ⟨0, by omega⟩ := Fin.ext (by dsimp only; omega)
          rw [this, ha0] at hjx; exact hx_ne hjx.symm
        have hdom : LexDominates u ord A B := by
          refine lexDominates_of_improve_before (j := ord.symm x) ?_ (by simpa using hx_lt_A)
          intro t ht
          have hne_as : ord t ≠ a_start := by
            intro h
            have ht_eq : t = ⟨n - 1, by omega⟩ := ord.injective h
            have ht_val : t.val = n - 1 := congrArg Fin.val ht_eq
            have hlt_x := hord_lt jx hjx_pos
            rw [hjx] at hlt_x
            have : t.val < (ord.symm x).val := ht
            omega
          exact hB_ge_A (ord t) hne_as
        exact hlexMax B hB_EFX hdom
    · -- **Case 1a**: `cBest = Sum.inl k` with `1 ≤ k.val` (`Z = T k`)!
      -- Set `A' (a 0) = T k`, `A' (a j) = T (j - 1)` for `1 ≤ j ≤ k`, `A' (a j) = A (a j)` for `j > k`!
      let aIdx : ι → Fin n := (Equiv.ofBijective a ha_bij).symm
      have haIdx_a : ∀ j : Fin n, aIdx (a j) = j := (Equiv.ofBijective a ha_bij).symm_apply_apply
      have ha_aIdx : ∀ x : ι, a (aIdx x) = x := (Equiv.ofBijective a ha_bij).apply_symm_apply
      let newB : ι → Finset γ := fun x =>
        let j := aIdx x
        if hj0 : j.val = 0 then T k
        else if hjk : j.val ≤ k.val then T ⟨j.val - 1, by omega⟩
        else A.bundle x
      have hdisj : Pairwise (fun x y => Disjoint (newB x) (newB y)) := by
        let srcIdx : ι → Fin n := fun x =>
          let j := aIdx x
          if j.val = 0 then ⟨k.val, by omega⟩
          else if j.val ≤ k.val then ⟨j.val - 1, by omega⟩
          else j
        have hsrc_inj : Function.Injective srcIdx := by
          intro x y hxy
          have hval : (srcIdx x).val = (srcIdx y).val := congrArg Fin.val hxy
          dsimp only [srcIdx] at hval
          have hx_eq : aIdx x = aIdx y := by
            apply Fin.ext
            split_ifs at hval <;> (try dsimp only at hval) <;> omega
          rw [← ha_aIdx x, ← ha_aIdx y, hx_eq]
        let goodOpt : ι → Option (Fin (n - 1)) := fun x =>
          let j := aIdx x
          if j.val = 0 then some k
          else if hjk : j.val ≤ k.val then some ⟨j.val - 1, by omega⟩
          else none
        have hgood_inj' : ∀ x y r, goodOpt x = some r → goodOpt y = some r → x = y := by
          intro x y r hx hy
          dsimp only [goodOpt] at hx hy
          have hidx_eq : aIdx x = aIdx y := by
            apply Fin.ext
            split_ifs at hx hy <;> simp only [Option.some.injEq, Fin.ext_iff] at hx hy <;> omega
          rw [← ha_aIdx x, ← ha_aIdx y, hidx_eq]
        have hsub : ∀ x, match goodOpt x with
            | none => newB x ⊆ A.bundle (a (srcIdx x))
            | some r => g r ∈ A.pool ∧ newB x ⊆ insert (g r) (A.bundle (a (srcIdx x))) := by
          intro x
          dsimp only [goodOpt, newB, srcIdx]
          split_ifs with h0 hle
          · exact ⟨(hchamp k).1, (hchamp k).2.1⟩
          · exact ⟨(hchamp ⟨(aIdx x).val - 1, by omega⟩).1, (hchamp ⟨(aIdx x).val - 1, by omega⟩).2.1⟩
          · rw [ha_aIdx x]
        intro x y hxy
        rw [Finset.disjoint_left]
        intro item hx hy
        have hsx := hsub x
        have hsy := hsub y
        have hne_a : a (srcIdx x) ≠ a (srcIdx y) := fun h => hxy (hsrc_inj (ha_bij.1 h))
        cases hgx : goodOpt x with
        | none =>
          rw [hgx] at hsx
          cases hgy : goodOpt y with
          | none =>
            rw [hgy] at hsy
            exact Finset.disjoint_left.mp (A.pairwise_disjoint hne_a) (hsx hx) (hsy hy)
          | some ry =>
            rw [hgy] at hsy
            rcases Finset.mem_insert.mp (hsy.2 hy) with rfl | hy'
            · exact A.not_mem_bundle_of_mem_pool hsy.1 _ (hsx hx)
            · exact Finset.disjoint_left.mp (A.pairwise_disjoint hne_a) (hsx hx) hy'
        | some rx =>
          rw [hgx] at hsx
          rcases Finset.mem_insert.mp (hsx.2 hx) with rfl | hx'
          · cases hgy : goodOpt y with
            | none =>
              rw [hgy] at hsy
              exact A.not_mem_bundle_of_mem_pool hsx.1 _ (hsy hy)
            | some ry =>
              rw [hgy] at hsy
              rcases Finset.mem_insert.mp (hsy.2 hy) with hgeq | hy'
              · have hreq : rx = ry := hg_inj hgeq
                subst hreq
                exact hxy (hgood_inj' x y rx hgx hgy)
              · exact A.not_mem_bundle_of_mem_pool hsx.1 _ hy'
          · cases hgy : goodOpt y with
            | none =>
              rw [hgy] at hsy
              exact Finset.disjoint_left.mp (A.pairwise_disjoint hne_a) hx' (hsy hy)
            | some ry =>
              rw [hgy] at hsy
              rcases Finset.mem_insert.mp (hsy.2 hy) with rfl | hy'
              · exact A.not_mem_bundle_of_mem_pool hsy.1 _ hx'
              · exact Finset.disjoint_left.mp (A.pairwise_disjoint hne_a) hx' hy'
      let A' : PartialAlloc ι γ := ⟨newB, hdisj⟩
      have hA'_a0 : A'.bundle a_start = T k := by
        change newB a_start = T k
        have h0 : (aIdx a_start).val = 0 := by rw [← ha0, haIdx_a]
        simp only [newB, h0, ↓reduceDIte]
      have hA'_ge : ∀ x, x ≠ a_start → u x (A.bundle x) ≤ u x (A'.bundle x) := by
        intro x hx
        change u x (A.bundle x) ≤ u x (newB x)
        have hne0 : (aIdx x).val ≠ 0 := by
          intro h0
          have : aIdx x = ⟨0, by omega⟩ := Fin.ext h0
          have := congrArg a this
          rw [ha_aIdx x, ha0] at this
          exact hx this
        dsimp only [newB]
        simp only [hne0, ↓reduceDIte]
        split_ifs with hle
        · have hstep := (hchamp ⟨(aIdx x).val - 1, by omega⟩).2.2.1
          have hidx : (aIdx x).val - 1 + 1 = (aIdx x).val := by omega
          have hx_eq : a ⟨(aIdx x).val - 1 + 1, by omega⟩ = x := by
            have : (⟨(aIdx x).val - 1 + 1, by omega⟩ : Fin n) = aIdx x := Fin.ext hidx
            rw [this, ha_aIdx x]
          rw [hx_eq] at hstep
          exact le_of_lt hstep
        · exact le_rfl
      have hA'_EFX : IsEFX0 u A' := by
        intro x y h hh
        by_cases hx : x = a_start
        · subst hx
          rw [hA'_a0]
          -- `A'.bundle y` is one of the candidates `candBundle c`!
          have hle_Z : u a_start (A'.bundle y) ≤ u a_start (T k) := by
            change u a_start (newB y) ≤ u a_start (T k)
            dsimp only [newB]
            split_ifs with hy0 hyle
            · exact le_rfl
            · simpa [hc, candBundle] using hcBest_max (Sum.inl ⟨(aIdx y).val - 1, by omega⟩) (Finset.mem_univ _)
            · have hy_pos : 0 < (aIdx y).val := by omega
              have hidx : (aIdx y).val - 1 + 1 = (aIdx y).val := by omega
              have hy_eq : a ⟨(aIdx y).val - 1 + 1, by omega⟩ = y := by
                have : (⟨(aIdx y).val - 1 + 1, by omega⟩ : Fin n) = aIdx y := Fin.ext hidx
                rw [this, ha_aIdx y]
              simpa [hc, candBundle, hy_eq] using hcBest_max (Sum.inr ⟨(aIdx y).val - 1, by omega⟩) (Finset.mem_univ _)
          exact le_trans (hsm.monotone a_start Finset.sdiff_subset) hle_Z
        · refine le_trans ?_ (hA'_ge x hx)
          change u x (newB y \ {h}) ≤ u x (A.bundle x)
          change h ∈ newB y at hh
          dsimp only [newB] at hh ⊢
          split_ifs at hh ⊢ with hy0 hyle
          · exact (hchamp k).2.not_efx0_envied x h hh
          · exact (hchamp ⟨(aIdx y).val - 1, by omega⟩).2.not_efx0_envied x h hh
          · exact hEFX x y h hh
      -- Agent `a 1` (since `1 ≤ k.val`) is strictly better off than in `A`, and precedes `a_start`!
      have ha1_lt : u (a ⟨1, by omega⟩) (A.bundle (a ⟨1, by omega⟩)) <
          u (a ⟨1, by omega⟩) (A'.bundle (a ⟨1, by omega⟩)) := by
        change _ < u _ (newB (a ⟨1, by omega⟩))
        have h1 : aIdx (a ⟨1, by omega⟩) = ⟨1, by omega⟩ := haIdx_a _
        have hle1 : 1 ≤ k.val := by omega
        dsimp only [newB]
        simp only [h1, show (1 : ℕ) ≠ 0 by omega, ↓reduceDIte, hle1]
        simpa using (hchamp ⟨0, by omega⟩).2.2.1
      have hdom : LexDominates u ord A A' := by
        refine lexDominates_of_improve_before (j := ord.symm (a ⟨1, by omega⟩)) ?_
          (by simpa using ha1_lt)
        intro t ht
        have hne_as : ord t ≠ a_start := by
          intro h
          have ht_eq : t = ⟨n - 1, by omega⟩ := ord.injective h
          have ht_val : t.val = n - 1 := congrArg Fin.val ht_eq
          have hlt1 := hord_lt ⟨1, by omega⟩ (by dsimp only; omega)
          have : t.val < (ord.symm (a ⟨1, by omega⟩)).val := ht
          omega
        exact hA'_ge (ord t) hne_as
      exact hlexMax A' hA'_EFX hdom
  | inr k =>
    -- **Case 1b**: `cBest = Sum.inr k` (`Z = A.bundle (a (k + 1))`, for `k : Fin (n - 1)`)!
    -- Set `A' (a 0) = A.bundle (a (k + 1))`, `A' (a j) = T (j - 1)` for `1 ≤ j ≤ k + 1`,
    -- `A' (a j) = A.bundle (a j)` for `j > k + 1`!
    let aIdx : ι → Fin n := (Equiv.ofBijective a ha_bij).symm
    have haIdx_a : ∀ j : Fin n, aIdx (a j) = j := (Equiv.ofBijective a ha_bij).symm_apply_apply
    have ha_aIdx : ∀ x : ι, a (aIdx x) = x := (Equiv.ofBijective a ha_bij).apply_symm_apply
    let newB : ι → Finset γ := fun x =>
      let j := aIdx x
      if hj0 : j.val = 0 then A.bundle (a ⟨k.val + 1, by omega⟩)
      else if hjk : j.val ≤ k.val + 1 then T ⟨j.val - 1, by omega⟩
      else A.bundle x
    have hdisj : Pairwise (fun x y => Disjoint (newB x) (newB y)) := by
      let srcIdx : ι → Fin n := fun x =>
        let j := aIdx x
        if j.val = 0 then ⟨k.val + 1, by omega⟩
        else if j.val ≤ k.val + 1 then ⟨j.val - 1, by omega⟩
        else j
      have hsrc_inj : Function.Injective srcIdx := by
        intro x y hxy
        have hval : (srcIdx x).val = (srcIdx y).val := congrArg Fin.val hxy
        dsimp only [srcIdx] at hval
        have hx_eq : aIdx x = aIdx y := by
          apply Fin.ext
          split_ifs at hval <;> (try dsimp only at hval) <;> omega
        rw [← ha_aIdx x, ← ha_aIdx y, hx_eq]
      let goodOpt : ι → Option (Fin (n - 1)) := fun x =>
        let j := aIdx x
        if j.val = 0 then none
        else if hjk : j.val ≤ k.val + 1 then some ⟨j.val - 1, by omega⟩
        else none
      have hgood_inj' : ∀ x y r, goodOpt x = some r → goodOpt y = some r → x = y := by
        intro x y r hx hy
        dsimp only [goodOpt] at hx hy
        have hidx_eq : aIdx x = aIdx y := by
          apply Fin.ext
          split_ifs at hx
          split_ifs at hy
          have hveq : (aIdx x).val - 1 = (aIdx y).val - 1 := by
            have := congrArg Fin.val (Option.some.inj (hx.trans hy.symm))
            simpa using this
          omega
        rw [← ha_aIdx x, ← ha_aIdx y, hidx_eq]
      have hsub : ∀ x, match goodOpt x with
          | none => newB x ⊆ A.bundle (a (srcIdx x))
          | some r => g r ∈ A.pool ∧ newB x ⊆ insert (g r) (A.bundle (a (srcIdx x))) := by
        intro x
        dsimp only [goodOpt, newB, srcIdx]
        split_ifs with h0 hle
        · exact Finset.Subset.rfl
        · exact ⟨(hchamp ⟨(aIdx x).val - 1, by omega⟩).1, (hchamp ⟨(aIdx x).val - 1, by omega⟩).2.1⟩
        · rw [ha_aIdx x]
      intro x y hxy
      rw [Finset.disjoint_left]
      intro item hx hy
      have hsx := hsub x
      have hsy := hsub y
      have hne_a : a (srcIdx x) ≠ a (srcIdx y) := fun h => hxy (hsrc_inj (ha_bij.1 h))
      cases hgx : goodOpt x with
      | none =>
        rw [hgx] at hsx
        cases hgy : goodOpt y with
        | none =>
          rw [hgy] at hsy
          exact Finset.disjoint_left.mp (A.pairwise_disjoint hne_a) (hsx hx) (hsy hy)
        | some ry =>
          rw [hgy] at hsy
          rcases Finset.mem_insert.mp (hsy.2 hy) with rfl | hy'
          · exact A.not_mem_bundle_of_mem_pool hsy.1 _ (hsx hx)
          · exact Finset.disjoint_left.mp (A.pairwise_disjoint hne_a) (hsx hx) hy'
      | some rx =>
        rw [hgx] at hsx
        rcases Finset.mem_insert.mp (hsx.2 hx) with rfl | hx'
        · cases hgy : goodOpt y with
          | none =>
            rw [hgy] at hsy
            exact A.not_mem_bundle_of_mem_pool hsx.1 _ (hsy hy)
          | some ry =>
            rw [hgy] at hsy
            rcases Finset.mem_insert.mp (hsy.2 hy) with hgeq | hy'
            · have hreq : rx = ry := hg_inj hgeq
              subst hreq
              exact hxy (hgood_inj' x y rx hgx hgy)
            · exact A.not_mem_bundle_of_mem_pool hsx.1 _ hy'
        · cases hgy : goodOpt y with
          | none =>
            rw [hgy] at hsy
            exact Finset.disjoint_left.mp (A.pairwise_disjoint hne_a) hx' (hsy hy)
          | some ry =>
            rw [hgy] at hsy
            rcases Finset.mem_insert.mp (hsy.2 hy) with rfl | hy'
            · exact A.not_mem_bundle_of_mem_pool hsy.1 _ hx'
            · exact Finset.disjoint_left.mp (A.pairwise_disjoint hne_a) hx' hy'
    let A' : PartialAlloc ι γ := ⟨newB, hdisj⟩
    have hA'_a0 : A'.bundle a_start = A.bundle (a ⟨k.val + 1, by omega⟩) := by
      change newB a_start = _
      have h0 : (aIdx a_start).val = 0 := by rw [← ha0, haIdx_a]
      simp only [newB, h0, ↓reduceDIte]
    have hA'_ge : ∀ x, x ≠ a_start → u x (A.bundle x) ≤ u x (A'.bundle x) := by
      intro x hx
      change u x (A.bundle x) ≤ u x (newB x)
      have hne0 : (aIdx x).val ≠ 0 := by
        intro h0
        have : aIdx x = ⟨0, by omega⟩ := Fin.ext h0
        have := congrArg a this
        rw [ha_aIdx x, ha0] at this
        exact hx this
      dsimp only [newB]
      simp only [hne0, ↓reduceDIte]
      split_ifs with hle
      · have hstep := (hchamp ⟨(aIdx x).val - 1, by omega⟩).2.2.1
        have hidx : (aIdx x).val - 1 + 1 = (aIdx x).val := by omega
        have hx_eq : a ⟨(aIdx x).val - 1 + 1, by omega⟩ = x := by
          have : (⟨(aIdx x).val - 1 + 1, by omega⟩ : Fin n) = aIdx x := Fin.ext hidx
          rw [this, ha_aIdx x]
        rw [hx_eq] at hstep
        exact le_of_lt hstep
      · exact le_rfl
    have hA'_EFX : IsEFX0 u A' := by
      intro x y h hh
      by_cases hx : x = a_start
      · subst hx
        rw [hA'_a0]
        have hle_Z : u a_start (A'.bundle y) ≤ u a_start (A.bundle (a ⟨k.val + 1, by omega⟩)) := by
          change u a_start (newB y) ≤ _
          dsimp only [newB]
          split_ifs with hy0 hyle
          · exact le_rfl
          · simpa [hc, candBundle] using hcBest_max (Sum.inl ⟨(aIdx y).val - 1, by omega⟩) (Finset.mem_univ _)
          · have hy_pos : 0 < (aIdx y).val := by omega
            have hidx : (aIdx y).val - 1 + 1 = (aIdx y).val := by omega
            have hy_eq : a ⟨(aIdx y).val - 1 + 1, by omega⟩ = y := by
              have : (⟨(aIdx y).val - 1 + 1, by omega⟩ : Fin n) = aIdx y := Fin.ext hidx
              rw [this, ha_aIdx y]
            simpa [hc, candBundle, hy_eq] using hcBest_max (Sum.inr ⟨(aIdx y).val - 1, by omega⟩) (Finset.mem_univ _)
        exact le_trans (hsm.monotone a_start Finset.sdiff_subset) hle_Z
      · refine le_trans ?_ (hA'_ge x hx)
        change u x (newB y \ {h}) ≤ u x (A.bundle x)
        change h ∈ newB y at hh
        dsimp only [newB] at hh ⊢
        split_ifs at hh ⊢ with hy0 hyle
        · exact hEFX x _ h hh
        · exact (hchamp ⟨(aIdx y).val - 1, by omega⟩).2.not_efx0_envied x h hh
        · exact hEFX x y h hh
    have ha1_lt : u (a ⟨1, by omega⟩) (A.bundle (a ⟨1, by omega⟩)) <
        u (a ⟨1, by omega⟩) (A'.bundle (a ⟨1, by omega⟩)) := by
      change _ < u _ (newB (a ⟨1, by omega⟩))
      have h1 : aIdx (a ⟨1, by omega⟩) = ⟨1, by omega⟩ := haIdx_a _
      have hle1 : 1 ≤ k.val + 1 := by omega
      dsimp only [newB]
      simp only [h1, show (1 : ℕ) ≠ 0 by omega, ↓reduceDIte, hle1]
      simpa using (hchamp ⟨0, by omega⟩).2.2.1
    have hdom : LexDominates u ord A A' := by
      refine lexDominates_of_improve_before (j := ord.symm (a ⟨1, by omega⟩)) ?_
        (by simpa using ha1_lt)
      intro t ht
      have hne_as : ord t ≠ a_start := by
        intro h
        have ht_eq : t = ⟨n - 1, by omega⟩ := ord.injective h
        have ht_val : t.val = n - 1 := congrArg Fin.val ht_eq
        have hlt1 := hord_lt ⟨1, by omega⟩ (by dsimp only; omega)
        have : t.val < (ord.symm (a ⟨1, by omega⟩)).val := ht
        omega
      exact hA'_ge (ord t) hne_as
    exact hlexMax A' hA'_EFX hdom

/-- Additive specialization of Berger–Cohen–Feldman–Fiat (2022) / Mahara (2024) `n - 2` charity. -/
theorem exists_efx0_charity_n_sub_two_additive [Fintype ι] [DecidableEq ι]
    [Fintype γ] [DecidableEq γ] [AddCommMonoid R] [LinearOrder R] [IsOrderedAddMonoid R]
    (hn : 2 ≤ Fintype.card ι)
    {v : ι → γ → R} (hv : NonnegVal v) :
    ∃ A : PartialAlloc ι γ,
      IsEFX0 (bundleVal v) A ∧ NoPoolEnvy (bundleVal v) A ∧
      A.pool.card + 2 ≤ Fintype.card ι :=
  exists_efx0_charity_n_sub_two hn (monotoneVal_bundleVal hv)

end ExactCharityBounds

/-! ## Section 5: Rainbow Cycle Number `R(d)` & Sivashankar (July 2026) Linear Bound `R(d) < e · d` -/

section RainbowCycleNumber

/-- A directed `k`-partite graph with nonempty vertex classes `V_i = Fin (size i)` (`i : Fin k`)
such that every vertex in class `j` has at least one in-neighbor in every other class `i ≠ j`
(Chaudhury–Garg–Mehlhorn–Mehta–Misra 2021; Akrami et al. 2023; Sivashankar 2026). -/
structure RainbowDigraph (k : ℕ) where
  size : Fin k → ℕ
  pos_size : ∀ i : Fin k, 0 < size i
  adj : ∀ {i j : Fin k}, i ≠ j → Fin (size i) → Fin (size j) → Prop
  in_neighbor : ∀ {i j : Fin k} (hij : i ≠ j) (v : Fin (size j)),
    ∃ u : Fin (size i), adj hij u v

namespace RainbowDigraph

/-- Total vertex type of a `k`-partite `RainbowDigraph`: pairs `⟨i, u⟩` of class `i` and vertex `u`. -/
abbrev Vertex {k : ℕ} (G : RainbowDigraph k) := (i : Fin k) × Fin (G.size i)

/-- A directed rainbow path in `G`: a nonempty list of vertices with pairwise distinct classes
(including both endpoints) and directed edges between consecutive vertices. -/
def IsRainbowPath {k : ℕ} (G : RainbowDigraph k) (p : List G.Vertex) : Prop :=
  0 < p.length ∧
  (p.map Sigma.fst).Nodup ∧
  ∀ t (ht : t + 1 < p.length),
    ∃ hne : p[t].1 ≠ p[t + 1].1, G.adj hne p[t].2 p[t + 1].2

/-- A directed rainbow cycle in `G`: a list of at least `2` vertices from pairwise distinct classes
with directed edges cyclically around the list. -/
def HasRainbowCycle {k : ℕ} (G : RainbowDigraph k) : Prop :=
  ∃ p : List G.Vertex,
    2 ≤ p.length ∧
    (p.map Sigma.fst).Nodup ∧
    ∀ t (ht : t < p.length),
      ∃ hne : p[t].1 ≠ (p[(t + 1) % p.length]'(Nat.mod_lt _ (by omega))).1,
        G.adj hne p[t].2 (p[(t + 1) % p.length]'(Nat.mod_lt _ (by omega))).2

/-- `G` contains no directed rainbow cycle. -/
def IsRainbowCycleFree {k : ℕ} (G : RainbowDigraph k) : Prop :=
  ¬ G.HasRainbowCycle

/-- Induced `m`-partite subgraph of `G` on an injective family of classes `emb : Fin m ↪ Fin k`. -/
def induce {k m : ℕ} (G : RainbowDigraph k) (emb : Fin m ↪ Fin k) : RainbowDigraph m where
  size i := G.size (emb i)
  pos_size i := G.pos_size (emb i)
  adj hij u v := G.adj (fun h => hij (emb.injective h)) u v
  in_neighbor hij v := G.in_neighbor (fun h => hij (emb.injective h)) v

lemma lift_induce_adj {k m : ℕ} {G : RainbowDigraph k} (emb : Fin m ↪ Fin k)
    (x y : (G.induce emb).Vertex)
    (h : ∃ hne : x.1 ≠ y.1, (G.induce emb).adj hne x.2 y.2) :
    ∃ hne' : (⟨emb x.1, x.2⟩ : G.Vertex).1 ≠ (⟨emb y.1, y.2⟩ : G.Vertex).1,
      G.adj hne' (⟨emb x.1, x.2⟩ : G.Vertex).2 (⟨emb y.1, y.2⟩ : G.Vertex).2 := by
  obtain ⟨hne, hadj⟩ := h
  exact ⟨fun heq => hne (emb.injective heq), hadj⟩

lemma isRainbowCycleFree_induce {k m : ℕ} {G : RainbowDigraph k} (hfree : G.IsRainbowCycleFree)
    (emb : Fin m ↪ Fin k) : (G.induce emb).IsRainbowCycleFree := by
  rintro ⟨p, hlen, hnodup, hadj⟩
  apply hfree
  let q : List G.Vertex := p.map (fun x => ⟨emb x.1, x.2⟩)
  have hqlen : q.length = p.length := List.length_map _
  refine ⟨q, by omega, ?_, ?_⟩
  · have hmap : q.map Sigma.fst = (p.map Sigma.fst).map emb := by
      simp [q, List.map_map, Function.comp_def]
    rw [hmap]
    exact hnodup.map emb.injective
  · intro t ht
    have ht' : t < p.length := by omega
    have h1 : q[t]'ht = ⟨emb (p[t]'ht').1, (p[t]'ht').2⟩ := by simp [q]
    have h2 : q[(t + 1) % q.length]'(Nat.mod_lt _ (by omega)) =
        ⟨emb (p[(t + 1) % p.length]'(Nat.mod_lt _ (by omega))).1,
         (p[(t + 1) % p.length]'(Nat.mod_lt _ (by omega))).2⟩ := by
      simp [q, hqlen]
    rw [h1, h2]
    exact lift_induce_adj emb (p[t]'ht') (p[(t + 1) % p.length]'(Nat.mod_lt _ (by omega))) (hadj t ht')

/-- Vertices in class `i` (`i ≠ r`) from which there is a rainbow path to `⟨r, v⟩` in `G`. -/
noncomputable def reachSet {k : ℕ} (G : RainbowDigraph k) (r : Fin k) (v : Fin (G.size r))
    (i : Fin k) : Finset (Fin (G.size i)) := by
  classical
  exact Finset.univ.filter (fun u =>
    ∃ p : List G.Vertex, ∃ hlen : 0 < p.length,
      G.IsRainbowPath p ∧ p[0]'hlen = ⟨i, u⟩ ∧
      p[p.length - 1]'(Nat.sub_lt hlen Nat.zero_lt_one) = ⟨r, v⟩)

lemma mem_reachSet_iff {k : ℕ} (G : RainbowDigraph k) (r : Fin k) (v : Fin (G.size r))
    (i : Fin k) (u : Fin (G.size i)) :
    u ∈ G.reachSet r v i ↔
      ∃ p : List G.Vertex, ∃ hlen : 0 < p.length,
        G.IsRainbowPath p ∧ p[0]'hlen = ⟨i, u⟩ ∧
        p[p.length - 1]'(Nat.sub_lt hlen Nat.zero_lt_one) = ⟨r, v⟩ := by
  classical
  simp [reachSet]

/-- Number of vertices outside class `r` with a directed rainbow path to `⟨r, v⟩` (`f_G(v)`). -/
noncomputable def reachCount {k : ℕ} (G : RainbowDigraph k) (r : Fin k) (v : Fin (G.size r)) : ℕ :=
  ∑ i ∈ Finset.univ.erase r, (G.reachSet r v i).card

/-- Transversal adjacency relation induced by a transversal `T : ∀ i : Fin k, Fin (G.size i)`. -/
def transAdj {k : ℕ} (G : RainbowDigraph k) (T : ∀ i : Fin k, Fin (G.size i))
    (i j : Fin k) : Prop :=
  ∃ hij : i ≠ j, G.adj hij (T i) (T j)

lemma not_transGen_transAdj_self {k : ℕ} {G : RainbowDigraph k} (hfree : G.IsRainbowCycleFree)
    (T : ∀ i : Fin k, Fin (G.size i)) (i : Fin k) :
    ¬ Relation.TransGen (G.transAdj T) i i := by
  intro hloop
  have hirr : ∀ x : Fin k, ¬ G.transAdj T x x := fun x ⟨hne, _⟩ => hne rfl
  obtain ⟨c, hnodup, hge2, hcyc⟩ := exists_simple_cycle_of_transGen hirr hloop
  apply hfree
  let q : List G.Vertex := c.map (fun x => ⟨x, T x⟩)
  have hqlen : q.length = c.length := List.length_map _
  refine ⟨q, by omega, ?_, ?_⟩
  · have hmap : q.map Sigma.fst = c := by simp [q, List.map_map, Function.comp_def]
    rw [hmap]; exact hnodup
  · intro t ht
    have ht' : t < c.length := by omega
    have h1 : q[t]'ht = ⟨c[t]'ht', T (c[t]'ht')⟩ := by simp [q]
    have h2 : q[(t + 1) % q.length]'(Nat.mod_lt _ (by omega)) =
        ⟨c[(t + 1) % c.length]'(Nat.mod_lt _ (by omega)),
         T (c[(t + 1) % c.length]'(Nat.mod_lt _ (by omega)))⟩ := by
      simp [q, hqlen]
    rw [h1, h2]
    exact hcyc.2 t ht'

/-- Every two distinct permutations `π ≠ σ` of `Fin k` reverse the order of at least one pair. -/
private lemma exists_reversed_pair_of_ne_perm {k : ℕ} {π σ : Equiv.Perm (Fin k)} (hne : π ≠ σ) :
    ∃ a b : Fin k, a < b ∧ σ.symm (π b) < σ.symm (π a) := by
  by_contra hall
  push Not at hall
  have hmono : StrictMono (fun t : Fin k => σ.symm (π t)) := by
    intro a b hab
    have hle := hall a b hab
    have hne' : σ.symm (π a) ≠ σ.symm (π b) := fun h => ne_of_lt hab (π.injective (σ.symm.injective h))
    exact lt_of_le_of_ne hle hne'
  have hid : ∀ t : Fin k, σ.symm (π t) = t := by
    have hge : ∀ t : Fin k, t.val ≤ (σ.symm (π t)).val := by
      intro ⟨t, ht⟩
      induction t with
      | zero => exact Nat.zero_le _
      | succ m ih =>
        have hlt : (σ.symm (π ⟨m, by omega⟩)).val < (σ.symm (π ⟨m + 1, ht⟩)).val :=
          hmono (show (⟨m, by omega⟩ : Fin k) < ⟨m + 1, ht⟩ from Nat.lt_succ_self m)
        have hm := ih (by omega)
        dsimp only at hlt hm ⊢
        omega
    have hsum_eq : ∑ t : Fin k, (σ.symm (π t)).val = ∑ t : Fin k, t.val :=
      Equiv.sum_comp (π.trans σ.symm) (fun t : Fin k => t.val)
    intro t
    by_contra hne_t
    have hlt_t : t.val < (σ.symm (π t)).val := lt_of_le_of_ne (hge t) (fun h => hne_t (Fin.ext h.symm))
    have hsum_lt : ∑ x : Fin k, x.val < ∑ x : Fin k, (σ.symm (π x)).val :=
      Finset.sum_lt_sum (fun x _ => hge x) ⟨t, Finset.mem_univ t, hlt_t⟩
    exact ne_of_lt hsum_lt hsum_eq.symm
  apply hne
  exact Equiv.ext (fun t => by simpa using congrArg σ (hid t))

/-- Walk backwards along a permutation `π : Equiv.Perm (Fin m)` embedded into `G : RainbowDigraph k`
via `cls : Fin m → Fin k` (`hcls_inj`), starting from `vLast` at position `m - 1`. -/
private def walkBackPos {k m : ℕ} (hm : 1 ≤ m) {G : RainbowDigraph k}
    (cls : Fin m → Fin k) (hcls_inj : Function.Injective cls)
    (f : ∀ (i j : Fin k), i ≠ j → Fin (G.size j) → Fin (G.size i))
    (π : Equiv.Perm (Fin m)) (vLast : Fin (G.size (cls (π ⟨m - 1, by omega⟩))))
    (r : ℕ) (hr : r < m) : Fin (G.size (cls (π ⟨r, hr⟩))) :=
  if hlast : r = m - 1 then
    Fin.cast (by congr 3; exact Fin.ext hlast.symm) vLast
  else
    have hne : cls (π ⟨r, hr⟩) ≠ cls (π ⟨r + 1, by omega⟩) := fun h => by
      have := congrArg Fin.val (π.injective (hcls_inj h)); dsimp only at this; omega
    f _ _ hne (walkBackPos hm cls hcls_inj f π vLast (r + 1) (by omega))
termination_by m - 1 - r

private lemma walkBackPos_last {k m : ℕ} (hm : 1 ≤ m) {G : RainbowDigraph k}
    (cls : Fin m → Fin k) (hcls_inj : Function.Injective cls)
    (f : ∀ (i j : Fin k), i ≠ j → Fin (G.size j) → Fin (G.size i))
    (π : Equiv.Perm (Fin m)) (vLast : Fin (G.size (cls (π ⟨m - 1, by omega⟩)))) :
    walkBackPos hm cls hcls_inj f π vLast (m - 1) (by omega) = vLast := by
  unfold walkBackPos
  simp

private lemma walkBackPos_step {k m : ℕ} (hm : 1 ≤ m) {G : RainbowDigraph k}
    (cls : Fin m → Fin k) (hcls_inj : Function.Injective cls)
    (f : ∀ (i j : Fin k), i ≠ j → Fin (G.size j) → Fin (G.size i))
    (π : Equiv.Perm (Fin m)) (vLast : Fin (G.size (cls (π ⟨m - 1, by omega⟩))))
    (r : ℕ) (hr : r + 1 < m)
    (hne : cls (π ⟨r, by omega⟩) ≠ cls (π ⟨r + 1, hr⟩)) :
    walkBackPos hm cls hcls_inj f π vLast r (by omega) =
      f _ _ hne (walkBackPos hm cls hcls_inj f π vLast (r + 1) hr) := by
  conv_lhs => unfold walkBackPos
  simp only [show r ≠ m - 1 by omega, ↓reduceDIte]

private lemma walkBackPos_val_congr {k m : ℕ} (hm : 1 ≤ m) {G : RainbowDigraph k}
    (cls : Fin m → Fin k) (hcls_inj : Function.Injective cls)
    (f : ∀ (i j : Fin k), i ≠ j → Fin (G.size j) → Fin (G.size i))
    (π : Equiv.Perm (Fin m)) (vLast : Fin (G.size (cls (π ⟨m - 1, by omega⟩))))
    {r₁ r₂ : ℕ} (hr₁ : r₁ < m) (hr₂ : r₂ < m) (h : r₁ = r₂) :
    (walkBackPos hm cls hcls_inj f π vLast r₁ hr₁).val =
      (walkBackPos hm cls hcls_inj f π vLast r₂ hr₂).val := by
  subst h; rfl

/-- **Sivashankar (July 2026) — Packing Inequality (Theorem 2)**:
For every `k`-partite rainbow-cycle-free digraph `G` (`1 ≤ k`) with nonempty class sizes
`n_i = G.size i`,
`(k - 1)! * ∑ i, n_i ≤ ∏ i, n_i`. -/
theorem packing_ineq {k : ℕ} (hk : 1 ≤ k) {G : RainbowDigraph k} (hfree : G.IsRainbowCycleFree) :
    (k - 1).factorial * (∑ i : Fin k, G.size i) ≤ ∏ i : Fin k, G.size i := by
  classical
  -- Choose one in-neighbor function `f hij : Fin (G.size j) → Fin (G.size i)` for every `i ≠ j`.
  have hf_ex : ∀ (i j : Fin k) (hij : i ≠ j) (v : Fin (G.size j)),
      ∃ u : Fin (G.size i), G.adj hij u v := fun _ _ hij v => G.in_neighbor hij v
  choose f hf using hf_ex
  let lastIdx : Fin k := ⟨k - 1, by omega⟩
  let transOf : (p : (π : Equiv.Perm (Fin k)) × Fin (G.size (π lastIdx))) →
      (i : Fin k) → Fin (G.size i) := fun ⟨π, v⟩ i =>
    Fin.cast (congrArg G.size (π.apply_symm_apply i))
      (walkBackPos hk id Function.injective_id f π v (π.symm i).val (π.symm i).isLt)
  have htrans_pi : ∀ (π : Equiv.Perm (Fin k)) (v : Fin (G.size (π lastIdx))) (idx : Fin k),
      transOf ⟨π, v⟩ (π idx) = walkBackPos hk id Function.injective_id f π v idx.val idx.isLt := by
    intro π v idx
    apply Fin.ext
    simp only [transOf, Fin.val_cast]
    exact walkBackPos_val_congr hk id Function.injective_id f π v _ _
      (congrArg Fin.val (π.symm_apply_apply idx))
  -- Key step: along `transOf ⟨π, v⟩`, consecutive vertices in `π`-order are adjacent!
  have hstep : ∀ (π : Equiv.Perm (Fin k)) (v : Fin (G.size (π lastIdx))) (t : ℕ) (ht : t + 1 < k),
      G.transAdj (transOf ⟨π, v⟩) (π ⟨t, by omega⟩) (π ⟨t + 1, ht⟩) := by
    intro π v t ht
    have hne : π ⟨t, by omega⟩ ≠ π ⟨t + 1, ht⟩ := fun h => by
      have := congrArg Fin.val (π.injective h); dsimp only at this; omega
    refine ⟨hne, ?_⟩
    rw [htrans_pi π v ⟨t, by omega⟩, htrans_pi π v ⟨t + 1, ht⟩,
      walkBackPos_step hk id Function.injective_id f π v t ht hne]
    exact hf _ _ hne _
  -- Transitivity: for `a < b`, `TransGen (G.transAdj (transOf ⟨π, v⟩)) (π a) (π b)`!
  have hreach : ∀ (π : Equiv.Perm (Fin k)) (v : Fin (G.size (π lastIdx))) (a b : Fin k),
      a < b → Relation.TransGen (G.transAdj (transOf ⟨π, v⟩)) (π a) (π b) := by
    intro π v ⟨a, ha⟩ ⟨b, hb⟩ hab
    have hlt : a < b := hab
    obtain ⟨m, rfl⟩ : ∃ m, b = a + m + 1 := ⟨b - a - 1, by omega⟩
    clear hab hlt
    induction m with
    | zero => exact Relation.TransGen.single (hstep π v a hb)
    | succ m ih =>
      exact Relation.TransGen.tail (ih (by omega)) (hstep π v (a + m + 1) hb)
  -- Injectivity of `transOf`!
  have hinj : Function.Injective transOf := by
    rintro ⟨π, v⟩ ⟨σ, w⟩ heq
    have hpi : π = σ := by
      by_contra hne
      obtain ⟨a, b, hab, hrev⟩ := exists_reversed_pair_of_ne_perm hne
      have h1 : Relation.TransGen (G.transAdj (transOf ⟨π, v⟩)) (π a) (π b) := hreach π v a b hab
      have h2 : Relation.TransGen (G.transAdj (transOf ⟨σ, w⟩)) (σ (σ.symm (π b))) (σ (σ.symm (π a))) :=
        hreach σ w (σ.symm (π b)) (σ.symm (π a)) hrev
      simp only [Equiv.apply_symm_apply] at h2
      rw [← heq] at h2
      exact G.not_transGen_transAdj_self hfree (transOf ⟨π, v⟩) (π a) (h1.trans h2)
    subst hpi
    congr 1
    have hlast := congrFun heq (π lastIdx)
    have hval_last : ∀ (u : Fin (G.size (π lastIdx))), transOf ⟨π, u⟩ (π lastIdx) = u := by
      intro u
      rw [htrans_pi π u lastIdx]
      exact walkBackPos_last hk id Function.injective_id f π u
    rwa [hval_last v, hval_last w] at hlast
  -- Cardinality comparison: `Fintype.card (Σ π, Fin (G.size (π lastIdx))) ≤ Fintype.card (∀ i, Fin (G.size i))`!
  have hcard := Fintype.card_le_of_injective transOf hinj
  rw [Fintype.card_sigma, Fintype.card_pi] at hcard
  simp only [Fintype.card_fin] at hcard
  -- Evaluate `∑ π : Equiv.Perm (Fin k), G.size (π lastIdx) = (k - 1)! * ∑ i, G.size i`!
  have hsum_perm : ∑ π : Equiv.Perm (Fin k), G.size (π lastIdx) =
      (k - 1).factorial * ∑ i : Fin k, G.size i := by
    -- Group permutations `π` by `i = π lastIdx`: each fiber has cardinality `(k - 1)!`!
    rw [Finset.mul_sum]
    have hpart : ∑ π : Equiv.Perm (Fin k), G.size (π lastIdx) =
        ∑ i : Fin k, ∑ π ∈ Finset.univ.filter (fun π : Equiv.Perm (Fin k) => π lastIdx = i),
          G.size (π lastIdx) := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun π : Equiv.Perm (Fin k) => π lastIdx)
        (fun _ _ => Finset.mem_univ _)]
    rw [hpart]
    apply Finset.sum_congr rfl
    intro i _
    have hconst : ∑ π ∈ Finset.univ.filter (fun π : Equiv.Perm (Fin k) => π lastIdx = i),
        G.size (π lastIdx) =
        (Finset.univ.filter (fun π : Equiv.Perm (Fin k) => π lastIdx = i)).card * G.size i := by
      rw [Finset.sum_congr rfl (fun π hπ => by rw [(Finset.mem_filter.mp hπ).2]),
        Finset.sum_const, smul_eq_mul]
    rw [hconst]
    congr 1
    -- All fibers `{π | π lastIdx = i}` have the SAME cardinality, and their sum is `k! = k * (k - 1)!`!
    have hfib_eq : ∀ j : Fin k,
        (Finset.univ.filter (fun π : Equiv.Perm (Fin k) => π lastIdx = j)).card =
        (Finset.univ.filter (fun π : Equiv.Perm (Fin k) => π lastIdx = i)).card := by
      intro j
      refine Finset.card_bij (fun π _ => Equiv.swap j i * π) ?_ ?_ ?_
      · intro π hπ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hπ ⊢
        simp [hπ]
      · intro π₁ _ π₂ _ h
        exact mul_left_cancel h
      · intro σ hσ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ
        refine ⟨Equiv.swap j i * σ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · simp [hσ]
        · simp [← mul_assoc]
    have htotal : ∑ j : Fin k,
        (Finset.univ.filter (fun π : Equiv.Perm (Fin k) => π lastIdx = j)).card =
        k.factorial := by
      have h1 := Finset.card_eq_sum_card_fiberwise (f := fun π : Equiv.Perm (Fin k) => π lastIdx)
        (s := Finset.univ) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)
      rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin] at h1
      exact h1.symm
    have hmul : k * (Finset.univ.filter (fun π : Equiv.Perm (Fin k) => π lastIdx = i)).card =
        k.factorial := by
      rw [← htotal]
      calc k * (Finset.univ.filter (fun π : Equiv.Perm (Fin k) => π lastIdx = i)).card
          = ∑ _j : Fin k, (Finset.univ.filter (fun π : Equiv.Perm (Fin k) => π lastIdx = i)).card := by
            simp [Finset.sum_const]
        _ = ∑ j : Fin k, (Finset.univ.filter (fun π : Equiv.Perm (Fin k) => π lastIdx = j)).card :=
            Finset.sum_congr rfl (fun j _ => (hfib_eq j).symm)
    have hkfac : k.factorial = k * (k - 1).factorial := (Nat.mul_factorial_pred (by omega)).symm
    rw [hkfac] at hmul
    exact Nat.eq_of_mul_eq_mul_left (by omega) hmul
  omega

/-- AM-GM integer power inequality on `Fin k`: `k^k * ∏ n_i ≤ (∑ n_i)^k` for `1 ≤ k`. -/
lemma pow_mul_prod_le_sum_pow {k : ℕ} (hk : 1 ≤ k) (n : Fin k → ℕ) :
    k ^ k * (∏ i : Fin k, n i) ≤ (∑ i : Fin k, n i) ^ k := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hne : (k : ℝ) ≠ 0 := ne_of_gt hk_pos
  have hamgm := Real.geom_mean_le_arith_mean_weighted (s := Finset.univ)
    (w := fun _ : Fin k => (1 : ℝ) / k) (z := fun i => (n i : ℝ))
    (fun _ _ => by positivity)
    (by simp [hne])
    (fun i _ => Nat.cast_nonneg (n i))
  have hpow := pow_le_pow_left₀
    (Finset.prod_nonneg (fun i _ => Real.rpow_nonneg (Nat.cast_nonneg _) _)) hamgm k
  have hlhs : (∏ i : Fin k, (n i : ℝ) ^ ((1 : ℝ) / k)) ^ k = ∏ i : Fin k, (n i : ℝ) := by
    rw [← Finset.prod_pow]
    apply Finset.prod_congr rfl
    intro i _
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _), one_div_mul_cancel hne,
      Real.rpow_one]
  have hrhs : (∑ i : Fin k, (1 : ℝ) / k * (n i : ℝ)) ^ k =
      ((∑ i : Fin k, (n i : ℝ)) / k) ^ k := by
    rw [← Finset.mul_sum, one_div_mul_eq_div]
  rw [hlhs, hrhs, div_pow] at hpow
  have hmul : (k : ℝ) ^ k * (∏ i : Fin k, (n i : ℝ)) ≤ (∑ i : Fin k, (n i : ℝ)) ^ k := by
    have hkpow_pos : (0 : ℝ) < (k : ℝ) ^ k := pow_pos hk_pos k
    have := (le_div_iff₀ hkpow_pos).mp hpow
    linarith
  exact_mod_cast hmul

/-- **Sivashankar (July 2026) — Factorial Bound**:
If a `k`-partite rainbow-cycle-free digraph (`1 ≤ k`) has all classes of size at most `d`,
then `k! ≤ d ^ (k - 1)`. -/
theorem factorial_le_pow_of_rainbowFree {k d : ℕ} (hk : 1 ≤ k) {G : RainbowDigraph k}
    (hsz : ∀ i, G.size i ≤ d) (hfree : G.IsRainbowCycleFree) :
    k.factorial ≤ d ^ (k - 1) := by
  have hpack := G.packing_ineq hk hfree
  have hamgm := pow_mul_prod_le_sum_pow hk G.size
  have hQ_pos : 0 < ∏ i : Fin k, G.size i := Finset.prod_pos (fun i _ => G.pos_size i)
  have hQ_le : ∏ i : Fin k, G.size i ≤ d ^ k := by
    calc ∏ i : Fin k, G.size i ≤ ∏ _i : Fin k, d := Finset.prod_le_prod (fun i _ => hsz i)
      _ = d ^ k := by simp
  have hkfac : k * (k - 1).factorial = k.factorial := by
    cases k with
    | zero => omega
    | succ m => simp [Nat.factorial_succ]
  -- Raise packing inequality to the `k`-th power and combine with AM-GM:
  -- `(k!)^k * Q = ((k - 1)!)^k * (k^k * Q) ≤ ((k - 1)!)^k * (∑ n_i)^k ≤ Q^k`!
  have h1 : (k.factorial) ^ k * (∏ i : Fin k, G.size i) ≤ (∏ i : Fin k, G.size i) ^ k := by
    calc (k.factorial) ^ k * (∏ i : Fin k, G.size i)
        = (k * (k - 1).factorial) ^ k * (∏ i : Fin k, G.size i) := by rw [hkfac]
      _ = (k - 1).factorial ^ k * (k ^ k * ∏ i : Fin k, G.size i) := by rw [mul_pow]; ring
      _ ≤ (k - 1).factorial ^ k * (∑ i : Fin k, G.size i) ^ k :=
          Nat.mul_le_mul_left _ hamgm
      _ = ((k - 1).factorial * ∑ i : Fin k, G.size i) ^ k := (mul_pow _ _ _).symm
      _ ≤ (∏ i : Fin k, G.size i) ^ k := Nat.pow_le_pow_left hpack k
  have hQk : (∏ i : Fin k, G.size i) ^ k =
      (∏ i : Fin k, G.size i) ^ (k - 1) * (∏ i : Fin k, G.size i) := by
    cases k with
    | zero => omega
    | succ m => simp [pow_succ]
  rw [hQk] at h1
  have h2 : (k.factorial) ^ k ≤ (∏ i : Fin k, G.size i) ^ (k - 1) :=
    Nat.le_of_mul_le_mul_right h1 hQ_pos
  have h3 : (k.factorial) ^ k ≤ (d ^ (k - 1)) ^ k := by
    calc (k.factorial) ^ k ≤ (∏ i : Fin k, G.size i) ^ (k - 1) := h2
      _ ≤ (d ^ k) ^ (k - 1) := Nat.pow_le_pow_left hQ_le (k - 1)
      _ = (d ^ (k - 1)) ^ k := by rw [← pow_mul, ← pow_mul, mul_comm]
  by_contra hgt
  push Not at hgt
  have hpow_lt : (d ^ (k - 1)) ^ k < (k.factorial) ^ k := Nat.pow_lt_pow_left hgt (by omega)
  omega

/-- Elementary strict bound `k^k / (exp 1)^k < k!` for all `1 ≤ k`. -/
lemma pow_div_exp_lt_factorial {k : ℕ} (hk : 1 ≤ k) :
    ((k : ℝ) / Real.exp 1) ^ k < (k.factorial : ℝ) := by
  have hsum := Real.sum_le_exp_of_nonneg (x := (k : ℝ)) (Nat.cast_nonneg k) (k + 1)
  have h0_mem : 0 ∈ Finset.range (k + 1) := Finset.mem_range.mpr (by omega)
  have hk_mem : k ∈ Finset.range (k + 1) := Finset.mem_range.mpr (by omega)
  have hne : (0 : ℕ) ≠ k := by omega
  have htwo : (k : ℝ) ^ 0 / ((0 : ℕ).factorial : ℝ) + (k : ℝ) ^ k / (k.factorial : ℝ) ≤
      ∑ i ∈ Finset.range (k + 1), (k : ℝ) ^ i / (i.factorial : ℝ) := by
    have hpair : ({0, k} : Finset ℕ) ⊆ Finset.range (k + 1) := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    have := Finset.sum_le_sum_of_subset_of_nonneg (f := fun i => (k : ℝ) ^ i / (i.factorial : ℝ)) hpair
      (fun i _ _ => div_nonneg (pow_nonneg (Nat.cast_nonneg k) i) (Nat.cast_nonneg _))
    simpa [Finset.sum_pair hne] using this
  have hexp_eq : Real.exp (k : ℝ) = Real.exp 1 ^ k := by
    rw [← Real.exp_nat_mul]; simp
  have hlt : (k : ℝ) ^ k / (k.factorial : ℝ) < Real.exp 1 ^ k := by
    have h1 : (1 : ℝ) + (k : ℝ) ^ k / (k.factorial : ℝ) ≤ Real.exp 1 ^ k := by
      rw [← hexp_eq]
      have h0simp : (k : ℝ) ^ 0 / ((0 : ℕ).factorial : ℝ) = 1 := by simp
      linarith
    linarith
  have hfac_pos : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  have hexp_pos : (0 : ℝ) < Real.exp 1 ^ k := pow_pos (Real.exp_pos 1) k
  rw [div_pow]
  rw [div_lt_iff₀ hexp_pos]
  have := (div_lt_iff₀ hfac_pos).mp hlt
  linarith

/-- **Sivashankar (July 2026) — Strict Linear Bound**:
Every `k`-partite rainbow-cycle-free digraph with classes of size at most `d` (`1 ≤ d`)
satisfies `(k : ℝ) < Real.exp 1 * d`. -/
theorem card_parts_lt_exp_mul {k d : ℕ} (hd : 1 ≤ d) {G : RainbowDigraph k}
    (hsz : ∀ i, G.size i ≤ d) (hfree : G.IsRainbowCycleFree) :
    (k : ℝ) < Real.exp 1 * (d : ℝ) := by
  by_cases hk0 : k = 0
  · subst hk0
    have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [Nat.cast_zero]
    exact mul_pos (Real.exp_pos 1) hd_pos
  · have hk : 1 ≤ k := by omega
    by_contra hge
    push Not at hge
    have hfac : (k.factorial : ℝ) ≤ (d : ℝ) ^ (k - 1) := by
      exact_mod_cast G.factorial_le_pow_of_rainbowFree hk hsz hfree
    have hdiv : (d : ℝ) ≤ (k : ℝ) / Real.exp 1 := (le_div_iff₀ (Real.exp_pos 1)).mpr (by linarith)
    have hpow_d : (d : ℝ) ^ k ≤ ((k : ℝ) / Real.exp 1) ^ k :=
      pow_le_pow_left₀ (Nat.cast_nonneg d) hdiv k
    have hlt := pow_div_exp_lt_factorial hk
    have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    have hdk : (d : ℝ) ^ (k - 1) ≤ (d : ℝ) ^ k := pow_le_pow_right₀ hd1 (by omega)
    linarith

/-- **Tight Lower Bound Construction (`d ≤ R(d)`)** (Chaudhury et al. 2021):
The `d`-partite descent graph on `V_i = Fin d` (`ZMod d`), with `(i, x) → (j, x)` if `i < j`
and `(i, x) → (j, (x + 1) % d)` if `i > j`, has no rainbow cycle! -/
def descentGraph (d : ℕ) (hd : 1 ≤ d) : RainbowDigraph d where
  size _ := d
  pos_size _ := hd
  adj {i j} _ u v :=
    if i < j then v.val = u.val else v.val = (u.val + 1) % d
  in_neighbor {i j} hij v := by
    by_cases hlt : i < j
    · exact ⟨v, by simp [hlt]⟩
    · refine ⟨⟨(v.val + d - 1) % d, Nat.mod_lt _ hd⟩, ?_⟩
      simp only [hlt, ↓reduceIte]
      have hv := v.isLt
      have hmod : ((v.val + d - 1) % d + 1) % d = v.val := by
        rw [Nat.add_mod, Nat.mod_mod_of_dvd _ dvd_rfl, ← Nat.add_mod]
        have heq : v.val + d - 1 + 1 = v.val + d := by omega
        rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt hv]
      exact hmod.symm

lemma descentGraph_adj_iff (d : ℕ) (hd : 1 ≤ d) {i j : Fin d} (hij : i ≠ j)
    (u v : Fin d) :
    (descentGraph d hd).adj hij u v ↔ v.val = if i < j then u.val else (u.val + 1) % d := by
  dsimp only [descentGraph]
  split_ifs <;> rfl

lemma isRainbowCycleFree_descentGraph (d : ℕ) (hd : 1 ≤ d) :
    (descentGraph d hd).IsRainbowCycleFree := by
  rintro ⟨p, hlen, hnodup, hadj⟩
  -- Count the number of descents `p[t].1 > p[(t+1)%p.length].1` along the cycle `p`!
  let isDesc : Fin p.length → ℕ := fun t =>
    if (p[t.val]).1 < (p[(t.val + 1) % p.length]'(Nat.mod_lt _ (by omega))).1 then 0 else 1
  -- Around each step `t`, `p[(t+1)%p.length].2.val ≡ p[t].2.val + isDesc t (mod d)`!
  have hstep_mod : ∀ t : Fin p.length,
      (p[(t.val + 1) % p.length]'(Nat.mod_lt _ (by omega))).2.val % d =
      ((p[t.val]).2.val + isDesc t) % d := by
    intro t
    obtain ⟨hne, hstep⟩ := hadj t.val t.isLt
    have hst := (descentGraph_adj_iff d hd hne _ _).mp hstep
    dsimp only [isDesc]
    split_ifs at hst ⊢
    · rw [hst, add_zero]
    · rw [hst, Nat.mod_mod_of_dvd _ dvd_rfl]
  -- By induction on `m ≤ p.length`, `(p[m % p.length].2.val) % d = (p[0].2.val + ∑_{t < m} isDesc t) % d`!
  have hprefix_mod : ∀ m (hm : m ≤ p.length),
      (p[m % p.length]'(Nat.mod_lt _ (by omega))).2.val % d =
      ((p[0]'(by omega)).2.val + ∑ t ∈ Finset.univ.filter (fun t : Fin p.length => t.val < m), isDesc t) % d := by
    intro m
    induction m with
    | zero =>
      intro _
      have h0 : Finset.univ.filter (fun t : Fin p.length => t.val < 0) = ∅ := by
        ext t; simp
      have hmod0 : 0 % p.length = 0 := Nat.zero_mod p.length
      have hp0 : p[0 % p.length]'(Nat.mod_lt _ (by omega)) = p[0]'(by omega) := by
        congr 1
      rw [h0, Finset.sum_empty, add_zero, hp0]
    | succ m ih =>
      intro hm
      have hprev := ih (by omega)
      have hst := hstep_mod ⟨m, by omega⟩
      have hmodm : m % p.length = m := Nat.mod_eq_of_lt (by omega)
      have hpm : p[m % p.length]'(Nat.mod_lt _ (by omega)) = p[m]'(by omega) := by
        congr 1
      rw [hpm] at hprev
      have hfilt : Finset.univ.filter (fun t : Fin p.length => t.val < m + 1) =
          insert ⟨m, by omega⟩ (Finset.univ.filter (fun t : Fin p.length => t.val < m)) := by
        ext t
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
        omega
      have hnotmem : (⟨m, by omega⟩ : Fin p.length) ∉ Finset.univ.filter (fun t : Fin p.length => t.val < m) := by
        simp
      rw [hfilt, Finset.sum_insert hnotmem, add_comm (isDesc ⟨m, by omega⟩), ← add_assoc]
      calc (p[(m + 1) % p.length]'(Nat.mod_lt _ (by omega))).2.val % d
          = ((p[m]'(by omega)).2.val + isDesc ⟨m, by omega⟩) % d := hst
        _ = ((p[m]'(by omega)).2.val % d + isDesc ⟨m, by omega⟩ % d) % d := Nat.add_mod _ _ _
        _ = (((p[0]'(by omega)).2.val +
              ∑ t ∈ Finset.univ.filter (fun t : Fin p.length => t.val < m), isDesc t) % d +
              isDesc ⟨m, by omega⟩ % d) % d := by rw [hprev]
        _ = ((p[0]'(by omega)).2.val +
              ∑ t ∈ Finset.univ.filter (fun t : Fin p.length => t.val < m), isDesc t +
              isDesc ⟨m, by omega⟩) % d := (Nat.add_mod _ _ _).symm
  -- At `m = p.length`, total descents `D = ∑ t : Fin p.length, isDesc t` satisfies `D % d = 0`!
  let D : ℕ := ∑ t : Fin p.length, isDesc t
  have hD_mod : ((p[0]'(by omega)).2.val + D) % d = (p[0]'(by omega)).2.val % d := by
    have hL := hprefix_mod p.length le_rfl
    have hall : Finset.univ.filter (fun t : Fin p.length => t.val < p.length) = Finset.univ := by
      ext t; simp
    rw [hall] at hL
    have hpL : p[p.length % p.length]'(Nat.mod_lt _ (by omega)) = p[0]'(by omega) := by
      congr 1; exact Nat.mod_self p.length
    rw [hpL] at hL
    exact hL.symm
  have hD_dvd : d ∣ D := by
    have hme : ((p[0]'(by omega)).2.val + D) ≡ ((p[0]'(by omega)).2.val + 0) [MOD d] := by
      simpa [Nat.ModEq] using hD_mod
    have h0 := Nat.ModEq.add_left_cancel' (p[0]'(by omega)).2.val hme
    exact Nat.dvd_of_mod_eq_zero (by simpa [Nat.ModEq] using h0)
  -- Yet `1 ≤ D ≤ p.length - 1 ≤ d - 1 < d`!
  have hL_le_d : p.length ≤ d := by
    have hcard := (List.toFinset_card_of_nodup hnodup).symm
    have hle : (p.map Sigma.fst).toFinset.card ≤ Fintype.card (Fin d) :=
      Finset.card_le_univ _
    simp only [List.length_map, Fintype.card_fin] at hcard hle
    omega
  -- At least one descent: take `tMax` maximizing `(p[t].1).val`!
  have hD_pos : 0 < D := by
    have hne_fin : (Finset.univ : Finset (Fin p.length)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    obtain ⟨tMax, _, htMax⟩ := Finset.univ.exists_max_image (fun t : Fin p.length => (p[t.val]).1.val) hne_fin
    let tNext : Fin p.length := ⟨(tMax.val + 1) % p.length, Nat.mod_lt _ (by omega)⟩
    have hne_t : tMax ≠ tNext := by
      intro h
      have hval := congrArg Fin.val h
      dsimp only [tNext] at hval
      by_cases h1 : tMax.val + 1 < p.length
      · rw [Nat.mod_eq_of_lt h1] at hval; omega
      · have h2 : tMax.val + 1 = p.length := by omega
        rw [h2, Nat.mod_self] at hval; omega
    have hne_cls : (p[tMax.val]).1 ≠ (p[tNext.val]).1 := by
      intro heq
      have hinj := (List.nodup_iff_injective_getElem).mp hnodup
      have hfin := hinj (a₁ := ⟨tMax.val, by simp⟩) (a₂ := ⟨tNext.val, by simp⟩) (by simpa using heq)
      exact hne_t (Fin.ext (by simpa using congrArg Fin.val hfin))
    have hge_val : (p[tNext.val]).1.val ≤ (p[tMax.val]).1.val := htMax tNext (Finset.mem_univ _)
    have hnotlt : ¬ (p[tMax.val]).1 < (p[tNext.val]).1 := by
      intro hlt
      have : (p[tMax.val]).1.val < (p[tNext.val]).1.val := hlt
      omega
    have h1 : isDesc tMax = 1 := by
      dsimp only [isDesc]
      simp [tNext] at hnotlt
      simp [hnotlt]
    have hle_sum : isDesc tMax ≤ D := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ tMax)
    omega
  -- At least one ascent: take `tMin` minimizing `(p[t].1).val`!
  have hD_lt_L : D < p.length := by
    have hne_fin : (Finset.univ : Finset (Fin p.length)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    obtain ⟨tMin, _, htMin⟩ := Finset.univ.exists_min_image (fun t : Fin p.length => (p[t.val]).1.val) hne_fin
    let tNext : Fin p.length := ⟨(tMin.val + 1) % p.length, Nat.mod_lt _ (by omega)⟩
    have hne_t : tMin ≠ tNext := by
      intro h
      have hval := congrArg Fin.val h
      dsimp only [tNext] at hval
      by_cases h1 : tMin.val + 1 < p.length
      · rw [Nat.mod_eq_of_lt h1] at hval; omega
      · have h2 : tMin.val + 1 = p.length := by omega
        rw [h2, Nat.mod_self] at hval; omega
    have hne_cls : (p[tMin.val]).1 ≠ (p[tNext.val]).1 := by
      intro heq
      have hinj := (List.nodup_iff_injective_getElem).mp hnodup
      have hfin := hinj (a₁ := ⟨tMin.val, by simp⟩) (a₂ := ⟨tNext.val, by simp⟩) (by simpa using heq)
      exact hne_t (Fin.ext (by simpa using congrArg Fin.val hfin))
    have hle_val : (p[tMin.val]).1.val ≤ (p[tNext.val]).1.val := htMin tNext (Finset.mem_univ _)
    have hlt : (p[tMin.val]).1 < (p[tNext.val]).1 :=
      Nat.lt_of_le_of_ne hle_val (fun h => hne_cls (Fin.ext h))
    have h0 : isDesc tMin = 0 := by
      dsimp only [isDesc]
      have hlt' : (p[tMin.val]).1 < (p[(tMin.val + 1) % p.length]'(Nat.mod_lt _ (by omega))).1 := hlt
      simp [hlt']
    have hsum_lt : D < ∑ _t : Fin p.length, (1 : ℕ) := by
      apply Finset.sum_lt_sum
      · intro t _
        dsimp only [isDesc]; split_ifs <;> omega
      · exact ⟨tMin, Finset.mem_univ _, by omega⟩
    simpa using hsum_lt
  have hD_lt_d : D < d := lt_of_lt_of_le hD_lt_L hL_le_d
  have := Nat.le_of_dvd hD_pos hD_dvd
  omega

end RainbowDigraph

/-- Existence of a `k`-partite rainbow-cycle-free digraph with all class sizes at most `d`. -/
def HasRainbowFreeGraph (d k : ℕ) : Prop :=
  ∃ G : RainbowDigraph k, (∀ i, G.size i ≤ d) ∧ G.IsRainbowCycleFree

/-- **The Rainbow Cycle Number `R(d)`**: the largest `k` such that there exists a `k`-partite
rainbow-cycle-free digraph with all classes of size at most `d` (for `d ≥ 1`). -/
noncomputable def rainbowCycleNumber (d : ℕ) : ℕ :=
  sSup {k : ℕ | HasRainbowFreeGraph d k}

lemma bddAbove_hasRainbowFreeGraph (d : ℕ) (hd : 1 ≤ d) :
    BddAbove {k : ℕ | HasRainbowFreeGraph d k} := by
  refine ⟨3 * d, fun k ⟨G, hsz, hfree⟩ => ?_⟩
  have hlt := G.card_parts_lt_exp_mul hd hsz hfree
  have hexp : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have h3 : (k : ℝ) < (3 * d : ℕ) := by
    push_cast
    have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
    nlinarith
  exact le_of_lt (Nat.cast_lt.mp h3)

lemma hasRainbowFreeGraph_self (d : ℕ) (hd : 1 ≤ d) : HasRainbowFreeGraph d d :=
  ⟨RainbowDigraph.descentGraph d hd, fun _ => le_rfl, RainbowDigraph.isRainbowCycleFree_descentGraph d hd⟩

/-- **Lower Bound `d ≤ R(d)`** (Chaudhury et al. 2021). -/
theorem le_rainbowCycleNumber (d : ℕ) (hd : 1 ≤ d) : d ≤ rainbowCycleNumber d :=
  le_csSup (bddAbove_hasRainbowFreeGraph d hd) (hasRainbowFreeGraph_self d hd)

/-- Every `k`-partite rainbow-cycle-free graph with class sizes `≤ d` satisfies `k ≤ R(d)`. -/
theorem le_rainbowCycleNumber_of_rainbowFree {k d : ℕ} (hd : 1 ≤ d) {G : RainbowDigraph k}
    (hsz : ∀ i, G.size i ≤ d) (hfree : G.IsRainbowCycleFree) :
    k ≤ rainbowCycleNumber d :=
  le_csSup (bddAbove_hasRainbowFreeGraph d hd) ⟨G, hsz, hfree⟩

/-- `R(d)` itself is attained by a rainbow-cycle-free graph of `R(d)` classes! -/
theorem hasRainbowFreeGraph_rainbowCycleNumber (d : ℕ) (hd : 1 ≤ d) :
    HasRainbowFreeGraph d (rainbowCycleNumber d) :=
  Nat.sSup_mem ⟨d, hasRainbowFreeGraph_self d hd⟩ (bddAbove_hasRainbowFreeGraph d hd)

/-- **Sivashankar (July 2026) — Linear World Record `R(d) < e · d`**:
For every `d ≥ 1`, the rainbow cycle number satisfies `(R(d) : ℝ) < Real.exp 1 * d`. -/
theorem rainbowCycleNumber_lt_exp_mul (d : ℕ) (hd : 1 ≤ d) :
    (rainbowCycleNumber d : ℝ) < Real.exp 1 * (d : ℝ) := by
  obtain ⟨G, hsz, hfree⟩ := hasRainbowFreeGraph_rainbowCycleNumber d hd
  exact G.card_parts_lt_exp_mul hd hsz hfree

/-- **The Rainbow Path Degree `H(ℓ)`** (Chashm Jahan et al. IJCAI 2023; Sivashankar 2026):
the minimum of `G.reachCount r v` over all `ℓ`-partite rainbow-cycle-free digraphs `G`
and all vertices `⟨r, v⟩`. -/
noncomputable def rainbowPathDegree (ℓ : ℕ) : ℕ :=
  sInf {m : ℕ | ∃ G : RainbowDigraph ℓ, G.IsRainbowCycleFree ∧
    ∃ r : Fin ℓ, ∃ v : Fin (G.size r), G.reachCount r v = m}

lemma rainbowPathDegree_le {ℓ : ℕ} {G : RainbowDigraph ℓ} (hfree : G.IsRainbowCycleFree)
    (r : Fin ℓ) (v : Fin (G.size r)) :
    rainbowPathDegree ℓ ≤ G.reachCount r v :=
  Nat.sInf_le ⟨G, hfree, r, v, rfl⟩

lemma le_rainbowPathDegree {ℓ m : ℕ} (hℓ : 1 ≤ ℓ)
    (h : ∀ G : RainbowDigraph ℓ, G.IsRainbowCycleFree →
      ∀ (r : Fin ℓ) (v : Fin (G.size r)), m ≤ G.reachCount r v) :
    m ≤ rainbowPathDegree ℓ := by
  have hne : {n : ℕ | ∃ G : RainbowDigraph ℓ, G.IsRainbowCycleFree ∧
      ∃ r : Fin ℓ, ∃ v : Fin (G.size r), G.reachCount r v = n}.Nonempty := by
    let G := RainbowDigraph.descentGraph ℓ hℓ
    exact ⟨G.reachCount ⟨0, hℓ⟩ ⟨0, hℓ⟩, G, RainbowDigraph.isRainbowCycleFree_descentGraph ℓ hℓ,
      ⟨0, hℓ⟩, ⟨0, hℓ⟩, rfl⟩
  exact le_csInf hne (fun _ ⟨G, hfree, r, v, heq⟩ => heq ▸ h G hfree r v)

/-- **ORIGINAL REFINEMENT — Refined Packing Inequality for Rainbow Path Degree**:
For every `ℓ`-partite rainbow-cycle-free digraph `G` (`2 ≤ ℓ`) and every vertex `⟨r, v⟩`,
with `c_i = (G.reachSet r v i).card` for `i ≠ r`:
`(ℓ - 1)! + ∏_{i ≠ r} (c_i - 1) ≤ ∏_{i ≠ r} c_i`!
In particular, `(ℓ - 1)! ≤ ∏_{i ≠ r} c_i` (Sivashankar Theorem 4) AND strict slack holds
whenever `∀ i ≠ r, 2 ≤ c_i`. -/
theorem rainbowReach_packing_refined {ℓ : ℕ} (hℓ : 2 ≤ ℓ) {G : RainbowDigraph ℓ}
    (hfree : G.IsRainbowCycleFree) (r : Fin ℓ) (v : Fin (G.size r)) :
    (ℓ - 1).factorial + ∏ i ∈ Finset.univ.erase r, ((G.reachSet r v i).card - 1) ≤
      ∏ i ∈ Finset.univ.erase r, (G.reachSet r v i).card := by
  classical
  -- Choose one in-neighbor function `f hij : Fin (G.size j) → Fin (G.size i)` for every `i ≠ j`.
  have hf_ex : ∀ (i j : Fin ℓ) (hij : i ≠ j) (w : Fin (G.size j)),
      ∃ u : Fin (G.size i), G.adj hij u w := fun _ _ hij w => G.in_neighbor hij w
  choose f hf using hf_ex
  -- Bijection `other : Fin (ℓ - 1) ≃ {i : Fin ℓ // i ≠ r}`
  let S : Finset (Fin ℓ) := Finset.univ.erase r
  have hS_card : S.card = ℓ - 1 := by rw [Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_univ, Fintype.card_fin]
  let eS : Fin (ℓ - 1) ≃ S := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hS_card])).symm
  let cls : Fin (ℓ - 1) → Fin ℓ := fun a => (eS a).1
  have hcls_ne_r : ∀ a, cls a ≠ r := fun a => (Finset.mem_erase.mp (eS a).2).1
  have hcls_inj : Function.Injective cls := fun a b h => eS.injective (Subtype.ext h)
  -- Direct in-neighbor `p0 a` of `v` in class `cls a`:
  let p0 : ∀ a : Fin (ℓ - 1), Fin (G.size (cls a)) := fun a => f (cls a) r (hcls_ne_r a) v
  -- For every permutation `π : Equiv.Perm (Fin (ℓ - 1))`, walk backwards from `v` through `π`:
  let m := ℓ - 1
  have hm_pos : 1 ≤ m := by omega
  let lastIdx : Fin m := ⟨m - 1, by omega⟩
  -- Every vertex along `walkBackPos` reaches `⟨r, v⟩` via a rainbow path!
  have hwalk_reach : ∀ (π : Equiv.Perm (Fin m)) (t : ℕ) (ht : t < m),
      RainbowDigraph.walkBackPos hm_pos cls hcls_inj f π (p0 (π lastIdx)) t ht ∈
        G.reachSet r v (cls (π ⟨t, ht⟩)) := by
    intro π t ht
    rw [G.mem_reachSet_iff]
    let len := m - t
    let pList : List G.Vertex :=
      (List.ofFn (fun s : Fin len =>
        ⟨cls (π ⟨t + s.val, by omega⟩),
         RainbowDigraph.walkBackPos hm_pos cls hcls_inj f π (p0 (π lastIdx)) (t + s.val) (by omega)⟩)) ++
        [⟨r, v⟩]
    have hplen : pList.length = len + 1 := by simp [pList]
    refine ⟨pList, by omega, ⟨by omega, ?_, ?_⟩, ?_, ?_⟩
    · have hmap : pList.map Sigma.fst =
          List.ofFn (fun s : Fin len => cls (π ⟨t + s.val, by omega⟩)) ++ [r] := by
        simp [pList, List.map_append, List.map_ofFn, Function.comp_def]
      rw [hmap, List.nodup_append]
      refine ⟨?_, List.nodup_singleton r, fun x hx y hy => ?_⟩
      · rw [List.nodup_ofFn]
        intro s₁ s₂ hs
        have := congrArg Fin.val (π.injective (hcls_inj hs))
        dsimp only at this
        exact Fin.ext (by omega)
      · simp only [List.mem_ofFn] at hx
        obtain ⟨s, rfl⟩ := hx
        rw [List.mem_singleton.mp hy]
        exact hcls_ne_r _
    · intro s hs
      rw [hplen] at hs
      by_cases hsl : s + 1 < len
      · have hl1 : pList[s]'(by omega) =
            ⟨cls (π ⟨t + s, by omega⟩),
             RainbowDigraph.walkBackPos hm_pos cls hcls_inj f π (p0 (π lastIdx)) (t + s) (by omega)⟩ := by
          simp only [pList]
          rw [List.getElem_append_left (by simp; omega)]
          simp
        have hl2 : pList[s + 1]'(by omega) =
            ⟨cls (π ⟨t + s + 1, by omega⟩),
             RainbowDigraph.walkBackPos hm_pos cls hcls_inj f π (p0 (π lastIdx)) (t + s + 1) (by omega)⟩ := by
          simp only [pList]
          rw [List.getElem_append_left (by simp; omega)]
          simp only [List.getElem_ofFn]
          have hpair : ∀ (x y : ℕ) (hx : x < m) (hy : y < m), x = y →
              (⟨cls (π ⟨x, hx⟩),
                RainbowDigraph.walkBackPos hm_pos cls hcls_inj f π (p0 (π lastIdx)) x hx⟩ : G.Vertex) =
                ⟨cls (π ⟨y, hy⟩),
                 RainbowDigraph.walkBackPos hm_pos cls hcls_inj f π (p0 (π lastIdx)) y hy⟩ := by
            intro x y hx hy hxy; subst hxy; rfl
          exact hpair (t + (s + 1)) (t + s + 1) (by omega) (by omega) (by omega)
        rw [hl1, hl2]
        have hne : cls (π ⟨t + s, by omega⟩) ≠ cls (π ⟨t + s + 1, by omega⟩) := fun h => by
          have := congrArg Fin.val (π.injective (hcls_inj h)); dsimp only at this; omega
        refine ⟨hne, ?_⟩
        rw [RainbowDigraph.walkBackPos_step hm_pos cls hcls_inj f π (p0 (π lastIdx)) (t + s) (by omega) hne]
        exact hf _ _ hne _
      · have hseq : s = len - 1 := by omega
        subst hseq
        have hts : t + (len - 1) = m - 1 := by omega
        have hl1 : pList[len - 1]'(by omega) =
            ⟨cls (π lastIdx), p0 (π lastIdx)⟩ := by
          simp only [pList]
          rw [List.getElem_append_left (by simp; omega)]
          simp only [List.getElem_ofFn]
          have hpair : ∀ (x : ℕ) (hx : x < m), x = m - 1 →
              (⟨cls (π ⟨x, hx⟩),
                RainbowDigraph.walkBackPos hm_pos cls hcls_inj f π (p0 (π lastIdx)) x hx⟩ : G.Vertex) =
                ⟨cls (π lastIdx), p0 (π lastIdx)⟩ := by
            intro x hx hxe
            subst hxe
            rw [RainbowDigraph.walkBackPos_last]
          exact hpair (t + (len - 1)) (by omega) hts
        have hl2 : pList[len - 1 + 1]'(by omega) = ⟨r, v⟩ := by
          simp only [pList]
          rw [List.getElem_append_right (by simp; omega)]
          simp [show len - 1 + 1 - len = 0 by omega]
        rw [hl1, hl2]
        exact ⟨hcls_ne_r _, hf _ r (hcls_ne_r _) v⟩
    · simp only [pList]
      rw [List.getElem_append_left (by simp; omega)]
      simp
    · simp only [pList, hplen]
      rw [List.getElem_append_right (by simp)]
      simp
  -- Map each `π : Equiv.Perm (Fin m)` into the transversal space `∀ a : Fin m, (G.reachSet r v (cls a))`!
  let transOf : Equiv.Perm (Fin m) → ∀ a : Fin m, G.reachSet r v (cls a) := fun π a =>
    ⟨Fin.cast (congrArg (fun x => G.size (cls x)) (π.apply_symm_apply a))
       (RainbowDigraph.walkBackPos hm_pos cls hcls_inj f π (p0 (π lastIdx)) (π.symm a).val (π.symm a).isLt), by
      have hmem := hwalk_reach π (π.symm a).val (π.symm a).isLt
      have haux : ∀ (b c : Fin m) (hbc : b = c) (u : Fin (G.size (cls b))),
          u ∈ G.reachSet r v (cls b) → Fin.cast (congrArg (fun x => G.size (cls x)) hbc) u ∈ G.reachSet r v (cls c) := by
        intro b c hbc u hu; subst hbc; exact hu
      exact haux (π (π.symm a)) a (π.apply_symm_apply a) _ hmem⟩
  have htrans_pi : ∀ (π : Equiv.Perm (Fin m)) (idx : Fin m),
      (transOf π (π idx)).1 =
        RainbowDigraph.walkBackPos hm_pos cls hcls_inj f π (p0 (π lastIdx)) idx.val idx.isLt := by
    intro π idx
    apply Fin.ext
    simp only [transOf, Fin.val_cast]
    exact RainbowDigraph.walkBackPos_val_congr hm_pos cls hcls_inj f π (p0 (π lastIdx)) _ _
      (congrArg Fin.val (π.symm_apply_apply idx))
  -- Extend any transversal on `Fin m` to `Fin ℓ` by putting `v` at `r` to check injectivity!
  let fullTrans : Equiv.Perm (Fin m) → ∀ i : Fin ℓ, Fin (G.size i) := fun π i =>
    if hi : i = r then Fin.cast (congrArg G.size hi.symm) v
    else
      let a := eS.symm ⟨i, Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩⟩
      Fin.cast (congrArg G.size (congrArg Subtype.val (eS.apply_symm_apply ⟨i, Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩⟩)))
        (transOf π a).1
  have hfull_cls : ∀ (π : Equiv.Perm (Fin m)) (a : Fin m),
      fullTrans π (cls a) = (transOf π a).1 := by
    intro π a
    apply Fin.ext
    simp only [fullTrans, hcls_ne_r a, ↓reduceDIte, Fin.val_cast]
    have h : eS.symm ⟨cls a, Finset.mem_erase.mpr ⟨hcls_ne_r a, Finset.mem_univ _⟩⟩ = a :=
      eS.symm_apply_apply a
    have haux : ∀ (x y : Fin m), x = y → (transOf π x).1.val = (transOf π y).1.val := by
      intro x y hxy; subst hxy; rfl
    exact haux _ a h
  have hstep : ∀ (π : Equiv.Perm (Fin m)) (t : ℕ) (ht : t + 1 < m),
      G.transAdj (fullTrans π) (cls (π ⟨t, by omega⟩)) (cls (π ⟨t + 1, ht⟩)) := by
    intro π t ht
    unfold RainbowDigraph.transAdj
    rw [hfull_cls, hfull_cls]
    have hne : cls (π ⟨t, by omega⟩) ≠ cls (π ⟨t + 1, ht⟩) := fun h => by
      have := congrArg Fin.val (π.injective (hcls_inj h)); dsimp only at this; omega
    refine ⟨hne, ?_⟩
    rw [htrans_pi π ⟨t, by omega⟩, htrans_pi π ⟨t + 1, ht⟩,
      RainbowDigraph.walkBackPos_step hm_pos cls hcls_inj f π (p0 (π lastIdx)) t ht hne]
    exact hf _ _ hne _
  have hreach : ∀ (π : Equiv.Perm (Fin m)) (a b : Fin m),
      a < b → Relation.TransGen (G.transAdj (fullTrans π)) (cls (π a)) (cls (π b)) := by
    intro π ⟨a, ha⟩ ⟨b, hb⟩ hab
    have hlt : a < b := hab
    obtain ⟨t, rfl⟩ : ∃ t, b = a + t + 1 := ⟨b - a - 1, by omega⟩
    clear hab hlt
    induction t with
    | zero => exact Relation.TransGen.single (hstep π a hb)
    | succ t ih => exact Relation.TransGen.tail (ih (by omega)) (hstep π (a + t + 1) hb)
  have hinj : Function.Injective transOf := by
    intro π σ heq
    by_contra hne
    have hfull_eq : fullTrans π = fullTrans σ := by
      funext i
      dsimp only [fullTrans]
      split_ifs
      · rfl
      · rw [heq]
    obtain ⟨a, b, hab, hrev⟩ := RainbowDigraph.exists_reversed_pair_of_ne_perm hne
    have h1 := hreach π a b hab
    have h2 := hreach σ (σ.symm (π b)) (σ.symm (π a)) hrev
    simp only [Equiv.apply_symm_apply] at h2
    rw [← hfull_eq] at h2
    exact G.not_transGen_transAdj_self hfree (fullTrans π) (cls (π a)) (h1.trans h2)
  -- **REFINEMENT**: Every `transOf π` hits `p0 (π (m - 1))` at coordinate `π (m - 1)`!
  -- Hence `Finset.univ.image transOf` is DISJOINT from the set `avoid` of transversals avoiding all `p0 a`!
  let img : Finset (∀ a : Fin m, G.reachSet r v (cls a)) := Finset.univ.image transOf
  let avoid : Finset (∀ a : Fin m, G.reachSet r v (cls a)) :=
    Finset.univ.filter (fun T => ∀ a : Fin m, (T a).1 ≠ p0 a)
  have hdisj : Disjoint img avoid := by
    rw [Finset.disjoint_left]
    intro T hT_img hT_av
    obtain ⟨π, _, rfl⟩ := Finset.mem_image.mp hT_img
    have hav := (Finset.mem_filter.mp hT_av).2 (π lastIdx)
    apply hav
    rw [htrans_pi π lastIdx]
    exact RainbowDigraph.walkBackPos_last hm_pos cls hcls_inj f π (p0 (π lastIdx))
  have hcard_img : img.card = m.factorial := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
  have hp0_mem : ∀ a : Fin m, p0 a ∈ G.reachSet r v (cls a) := fun a => by
    have h := hwalk_reach (Equiv.swap lastIdx a) (m - 1) (by omega)
    rw [RainbowDigraph.walkBackPos_last] at h
    have hsw : (Equiv.swap lastIdx a) lastIdx = a := Equiv.swap_apply_left lastIdx a
    have haux : ∀ (b c : Fin m), b = c → p0 b ∈ G.reachSet r v (cls b) → p0 c ∈ G.reachSet r v (cls c) := by
      intro b c hbc hb; subst hbc; exact hb
    exact haux _ a hsw h
  have hcard_avoid : avoid.card = ∏ a : Fin m, ((G.reachSet r v (cls a)).card - 1) := by
    -- Biject `avoid` with `∀ a : Fin m, (G.reachSet r v (cls a)).erase (p0 a)`!
    have heq_fintype : avoid.card = Fintype.card (∀ a : Fin m, ((G.reachSet r v (cls a)).erase (p0 a))) := by
      rw [← Finset.card_univ]
      refine Finset.card_bij
        (fun T hT a => ⟨(T a).1, Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hT).2 a, (T a).2⟩⟩)
        (fun _ _ => Finset.mem_univ _) ?_ ?_
      · intro T₁ _ T₂ _ h
        funext a
        exact Subtype.ext (congrArg (fun x => x.1) (congrFun h a))
      · intro U _
        refine ⟨fun a => ⟨(U a).1, (Finset.mem_erase.mp (U a).2).2⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun a => (Finset.mem_erase.mp (U a).2).1⟩, ?_⟩
        funext a
        exact Subtype.ext rfl
    rw [heq_fintype, Fintype.card_pi]
    apply Finset.prod_congr rfl
    intro a _
    rw [Fintype.card_coe, Finset.card_erase_of_mem (hp0_mem a)]
  have hcard_union : img.card + avoid.card ≤ Fintype.card (∀ a : Fin m, G.reachSet r v (cls a)) := by
    rw [← Finset.card_union_of_disjoint hdisj]
    exact Finset.card_le_univ _
  rw [hcard_img, hcard_avoid, Fintype.card_pi] at hcard_union
  simp only [Fintype.card_coe] at hcard_union
  -- Reindex products from `Fin m` to `S = Finset.univ.erase r` via `eS`!
  have hprod1 : ∏ a : Fin m, ((G.reachSet r v (cls a)).card - 1) =
      ∏ i ∈ S, ((G.reachSet r v i).card - 1) := by
    rw [← Finset.prod_coe_sort S]
    exact Fintype.prod_equiv eS _ _ (fun a => rfl)
  have hprod2 : ∏ a : Fin m, (G.reachSet r v (cls a)).card =
      ∏ i ∈ S, (G.reachSet r v i).card := by
    rw [← Finset.prod_coe_sort S]
    exact Fintype.prod_equiv eS _ _ (fun a => rfl)
  rw [hprod1, hprod2] at hcard_union
  exact hcard_union

/-- **Sivashankar (July 2026) — Rainbow Path Degree Lower Bound (Theorem 4)**:
For every `ℓ ≥ 2`, `((ℓ - 1 : ℝ) * (((ℓ - 1)! : ℝ) ^ (1 / (ℓ - 1 : ℝ)))) ≤ H(ℓ)`. -/
theorem rainbowPathDegree_lower_bound {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    ((ℓ - 1 : ℕ) : ℝ) * (((ℓ - 1).factorial : ℝ) ^ ((1 : ℝ) / ((ℓ - 1 : ℕ) : ℝ))) ≤
      (rainbowPathDegree ℓ : ℝ) := by
  have hm_pos : 0 < ℓ - 1 := by omega
  have hm_rpos : (0 : ℝ) < ((ℓ - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr hm_pos
  -- Suffices to show `((ℓ-1)^(ℓ-1) * (ℓ-1)!) ≤ H(ℓ)^(ℓ-1)` in `ℕ`!
  have hnat : (ℓ - 1) ^ (ℓ - 1) * (ℓ - 1).factorial ≤ (rainbowPathDegree ℓ) ^ (ℓ - 1) := by
    have hfor : ∀ G : RainbowDigraph ℓ, G.IsRainbowCycleFree →
        ∀ (r : Fin ℓ) (v : Fin (G.size r)),
          (ℓ - 1) ^ (ℓ - 1) * (ℓ - 1).factorial ≤ (G.reachCount r v) ^ (ℓ - 1) := by
      intro G hfree r v
      have href := rainbowReach_packing_refined hℓ hfree r v
      have hprod : (ℓ - 1).factorial ≤ ∏ i ∈ Finset.univ.erase r, (G.reachSet r v i).card :=
        le_trans (Nat.le_add_right _ _) href
      let S := Finset.univ.erase r
      have hS_card : S.card = ℓ - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_univ, Fintype.card_fin]
      let eS : Fin (ℓ - 1) ≃ S := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hS_card])).symm
      have hamgm := RainbowDigraph.pow_mul_prod_le_sum_pow (k := ℓ - 1) (by omega)
        (fun a : Fin (ℓ - 1) => (G.reachSet r v (eS a).1).card)
      have hprod_eq : ∏ a : Fin (ℓ - 1), (G.reachSet r v (eS a).1).card =
          ∏ i ∈ S, (G.reachSet r v i).card := by
        rw [← Finset.prod_coe_sort S]
        exact Fintype.prod_equiv eS _ _ (fun _ => rfl)
      have hsum_eq : ∑ a : Fin (ℓ - 1), (G.reachSet r v (eS a).1).card = G.reachCount r v := by
        unfold RainbowDigraph.reachCount
        rw [← Finset.sum_coe_sort S]
        exact Fintype.sum_equiv eS _ _ (fun _ => rfl)
      rw [hprod_eq, hsum_eq] at hamgm
      exact le_trans (Nat.mul_le_mul_left _ hprod) hamgm
    -- `rainbowPathDegree ℓ` is achieved by some `(G, r, v)`!
    have hne : {n : ℕ | ∃ G : RainbowDigraph ℓ, G.IsRainbowCycleFree ∧
        ∃ r : Fin ℓ, ∃ v : Fin (G.size r), G.reachCount r v = n}.Nonempty := by
      let G := RainbowDigraph.descentGraph ℓ (by omega)
      have hv0 : 0 < G.size ⟨0, by omega⟩ := by dsimp only [G, RainbowDigraph.descentGraph]; omega
      exact ⟨G.reachCount ⟨0, by omega⟩ ⟨0, hv0⟩, G,
        RainbowDigraph.isRainbowCycleFree_descentGraph ℓ (by omega), ⟨0, by omega⟩, ⟨0, hv0⟩, rfl⟩
    obtain ⟨G, hfree, r, v, heq⟩ := Nat.sInf_mem hne
    change _ ≤ (sInf {n : ℕ | ∃ G : RainbowDigraph ℓ, G.IsRainbowCycleFree ∧
        ∃ r : Fin ℓ, ∃ v : Fin (G.size r), G.reachCount r v = n}) ^ (ℓ - 1)
    rw [← heq]
    exact hfor G hfree r v
  have hreal : (((ℓ - 1 : ℕ) : ℝ) * (((ℓ - 1).factorial : ℝ) ^ ((1 : ℝ) / ((ℓ - 1 : ℕ) : ℝ)))) ^ (ℓ - 1) ≤
      (rainbowPathDegree ℓ : ℝ) ^ (ℓ - 1) := by
    rw [mul_pow, ← Real.rpow_natCast (((ℓ - 1).factorial : ℝ) ^ _), ← Real.rpow_mul (Nat.cast_nonneg _),
      one_div_mul_cancel (ne_of_gt hm_rpos), Real.rpow_one]
    exact_mod_cast hnat
  by_contra hlt
  push Not at hlt
  have hpow_lt := pow_lt_pow_left₀ hlt (Nat.cast_nonneg _) (by omega : ℓ - 1 ≠ 0)
  linarith

end RainbowCycleNumber

/-! ## Section 6: Original Combinatorial Breakthroughs on `R(d)` and `H(ℓ)`

All four theorems in this section were independently verified in the Red-Team Gate (#58):
1. **Bipartition Inequality** (`rainbow_bipartition_ineq` & `rainbow_bipartition_uniform`):
   `H(a + 1) * (∑_{r ∈ B} n_r) + H(b + 1) * (∑_{i ∈ A} n_i) ≤ (∑_{i ∈ A} n_i) * (∑_{r ∈ B} n_r)`
   and `b * H(a + 1) + a * H(b + 1) ≤ a * b * d` for all `a + b = k ≤ R(d)`.
2. **Pure Analytic Exact Small Values**: `H(2) = 1`, `H(3) = 3`, `H(4) = 7` (7-step zero-case-split
   proof for `(2, 2, 2)` + `1 + 2 * H(3) = 7`), immediately yielding pure analytic proofs of
   `R(1) = 1`, `R(2) = 2`, **`R(3) = 3`**, and **`R(4) ≤ 5`** (beating Sivashankar's `R(3) ≤ 4, R(4) ≤ 6`).
3. **Universal Permutation Supersequence Bridge** (`rainbowPathDegree_le_of_universalPermSeq`):
   every universal permutation supersequence of length `N` over `Fin (ℓ - 1)` yields `H(ℓ) ≤ N`.
4. **Improved General Upper Bound on `H(ℓ)`** (`rainbowPathDegree_le_quad_improved`):
   via the explicit Koutas–Hu cyclic-insertion supersequence (`m^2 - 2m + 4`),
   `H(ℓ) ≤ ℓ^2 - 4 * ℓ + 7` for all `ℓ ≥ 4`, strictly beating Chashm Jahan et al. (IJCAI 2023)
   & Sivashankar (July 2026)'s `(ℓ - 1)(ℓ - 2) + 1 = ℓ^2 - 3 * ℓ + 3` for every `ℓ ≥ 5`!
-/

section RainbowBreakthroughs

/-- **ORIGINAL THEOREM 1 — Bipartition Inequality Linking `R(d)` and `H(ℓ)`**:
For any `k`-partite rainbow-cycle-free digraph `G` and any split `a + b = k` (`1 ≤ a`, `1 ≤ b`),
let `X = ∑_{i < a} G.size i` and `Y = ∑_{j < b} G.size (a + j)`. Then
`H(a + 1) * Y + H(b + 1) * X ≤ X * Y`. -/
theorem rainbow_bipartition_ineq {k a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hab : a + b = k)
    {G : RainbowDigraph k} (hfree : G.IsRainbowCycleFree) :
    let embA : Fin a ↪ Fin k := ⟨fun i => ⟨i.val, by omega⟩, fun _ _ h => Fin.ext (by simpa using congrArg Fin.val h)⟩
    let embB : Fin b ↪ Fin k := ⟨fun j => ⟨a + j.val, by omega⟩, fun _ _ h => Fin.ext (by have := congrArg Fin.val h; dsimp only at this; omega)⟩
    rainbowPathDegree (a + 1) * (∑ j : Fin b, G.size (embB j)) +
    rainbowPathDegree (b + 1) * (∑ i : Fin a, G.size (embA i)) ≤
    (∑ i : Fin a, G.size (embA i)) * (∑ j : Fin b, G.size (embB j)) := by
  classical
  have _ := ha
  intro embA embB
  -- For each `r : Fin b`, define `embAr r : Fin (a + 1) ↪ Fin k` mapping `0..a-1` to `embA` and `a` to `embB r`.
  have hembA_val : ∀ i : Fin a, (embA i).val = i.val := fun _ => rfl
  have hembB_val : ∀ j : Fin b, (embB j).val = a + j.val := fun _ => rfl
  let embAr : Fin b → Fin (a + 1) ↪ Fin k := fun r =>
    { toFun := fun t => if ht : t.val < a then embA ⟨t.val, ht⟩ else embB r
      inj' := fun t₁ t₂ h => by
        dsimp only at h
        have ht1 := t₁.isLt; have ht2 := t₂.isLt; have hr := r.isLt
        apply Fin.ext
        split_ifs at h with h1 h2 h2
        · have hval := congrArg Fin.val h; rw [hembA_val, hembA_val] at hval; dsimp only at hval; omega
        · have hval := congrArg Fin.val h; rw [hembA_val, hembB_val] at hval; dsimp only at hval; omega
        · have hval := congrArg Fin.val h; rw [hembB_val, hembA_val] at hval; dsimp only at hval; omega
        · omega }
  -- Symmetrically, for each `i : Fin a`, `embBi i : Fin (b + 1) ↪ Fin k` maps `0..b-1` to `embB` and `b` to `embA i`.
  let embBi : Fin a → Fin (b + 1) ↪ Fin k := fun i =>
    { toFun := fun t => if ht : t.val < b then embB ⟨t.val, ht⟩ else embA i
      inj' := fun t₁ t₂ h => by
        dsimp only at h
        have ht1 := t₁.isLt; have ht2 := t₂.isLt; have hi := i.isLt
        apply Fin.ext
        split_ifs at h with h1 h2 h2
        · have hval := congrArg Fin.val h; rw [hembB_val, hembB_val] at hval; dsimp only at hval; omega
        · have hval := congrArg Fin.val h; rw [hembB_val, hembA_val] at hval; dsimp only at hval; omega
        · have hval := congrArg Fin.val h; rw [hembA_val, hembB_val] at hval; dsimp only at hval; omega
        · omega }
  -- Explicit size-cast helpers between `G` and induced subgraphs `G.induce (embAr r)` / `G.induce (embBi i)`:
  have hArA : ∀ (r : Fin b) (i : Fin a), embAr r i.castSucc = embA i := fun r i => by
    change (if ht : i.castSucc.val < a then embA ⟨i.castSucc.val, ht⟩ else embB r) = embA i
    simp [i.isLt]
  have hArB : ∀ (r : Fin b), embAr r ⟨a, by omega⟩ = embB r := fun r => by
    change (if ht : a < a then embA ⟨a, ht⟩ else embB r) = embB r
    simp
  have hBiB : ∀ (i : Fin a) (r : Fin b), embBi i r.castSucc = embB r := fun i r => by
    change (if ht : r.castSucc.val < b then embB ⟨r.castSucc.val, ht⟩ else embA i) = embB r
    simp [r.isLt]
  have hBiA : ∀ (i : Fin a), embBi i ⟨b, by omega⟩ = embA i := fun i => by
    change (if ht : b < b then embB ⟨b, ht⟩ else embA i) = embA i
    simp
  let castArA : ∀ (r : Fin b) (i : Fin a), Fin (G.size (embA i)) → Fin ((G.induce (embAr r)).size i.castSucc) :=
    fun r i u => Fin.cast (congrArg G.size (hArA r i).symm) u
  let castArB : ∀ (r : Fin b), Fin (G.size (embB r)) → Fin ((G.induce (embAr r)).size ⟨a, by omega⟩) :=
    fun r v => Fin.cast (congrArg G.size (hArB r).symm) v
  let castBiB : ∀ (i : Fin a) (r : Fin b), Fin (G.size (embB r)) → Fin ((G.induce (embBi i)).size r.castSucc) :=
    fun i r v => Fin.cast (congrArg G.size (hBiB i r).symm) v
  let castBiA : ∀ (i : Fin a), Fin (G.size (embA i)) → Fin ((G.induce (embBi i)).size ⟨b, by omega⟩) :=
    fun i u => Fin.cast (congrArg G.size (hBiA i).symm) u
  let uncastArA : ∀ (r : Fin b) (i : Fin a), Fin ((G.induce (embAr r)).size i.castSucc) → Fin (G.size (embA i)) :=
    fun r i u => Fin.cast (congrArg G.size (hArA r i)) u
  let uncastBiB : ∀ (i : Fin a) (r : Fin b), Fin ((G.induce (embBi i)).size r.castSucc) → Fin (G.size (embB r)) :=
    fun i r v => Fin.cast (congrArg G.size (hBiB i r)) v
  have hcast_sigma : ∀ {x y : Fin k} (h : x = y) (u : Fin (G.size y)),
      (⟨x, Fin.cast (congrArg G.size h.symm) u⟩ : G.Vertex) = ⟨y, u⟩ := by
    intro x y h u; subst h; rfl
  -- Disjointness: for every `(i, r, u, v)`, cannot have BOTH a rainbow path `u ~> v` in `G.induce (embAr r)`
  -- AND a rainbow path `v ~> u` in `G.induce (embBi i)`!
  have hdisj_pair : ∀ (i : Fin a) (r : Fin b) (u : Fin (G.size (embA i))) (v : Fin (G.size (embB r))),
      ¬ (castArA r i u ∈ (G.induce (embAr r)).reachSet ⟨a, by omega⟩ (castArB r v) i.castSucc ∧
         castBiB i r v ∈ (G.induce (embBi i)).reachSet ⟨b, by omega⟩ (castBiA i u) r.castSucc) := by
    intro i r u v ⟨h1, h2⟩
    -- Lift both rainbow paths into `G` and concatenate (dropping duplicate endpoints) to get a rainbow cycle!
    rw [RainbowDigraph.mem_reachSet_iff] at h1 h2
    obtain ⟨p1, hp1_pos, ⟨_, hp1_nodup, hp1_adj⟩, hp1_start, hp1_end⟩ := h1
    obtain ⟨p2, hp2_pos, ⟨_, hp2_nodup, hp2_adj⟩, hp2_start, hp2_end⟩ := h2
    let lift1 : (G.induce (embAr r)).Vertex → G.Vertex := fun x => ⟨embAr r x.1, x.2⟩
    let lift2 : (G.induce (embBi i)).Vertex → G.Vertex := fun x => ⟨embBi i x.1, x.2⟩
    let q1 : List G.Vertex := p1.map lift1
    let q2 : List G.Vertex := p2.map lift2
    have hq1_len : 2 ≤ q1.length := by
      have hlen1 : q1.length = p1.length := List.length_map _
      by_contra hlt2
      have h1_eq : p1.length = 1 := by omega
      have h0 := congrArg Sigma.fst (hp1_start.symm.trans (by simpa [h1_eq] using hp1_end))
      dsimp only at h0
      have hv := congrArg Fin.val h0
      simp only [Fin.val_castSucc] at hv
      have := i.isLt
      omega
    have hq2_len : 2 ≤ q2.length := by
      have hlen2 : q2.length = p2.length := List.length_map _
      by_contra hlt2
      have h2_eq : p2.length = 1 := by omega
      have h0 := congrArg Sigma.fst (hp2_start.symm.trans (by simpa [h2_eq] using hp2_end))
      dsimp only at h0
      have hv := congrArg Fin.val h0
      simp only [Fin.val_castSucc] at hv
      have := r.isLt
      omega
    have hq1_start : q1[0]'(by omega) = ⟨embA i, u⟩ := by
      have h0 : q1[0]'(by omega) = lift1 (p1[0]'hp1_pos) := by simp [q1]
      rw [h0, hp1_start]
      exact hcast_sigma (hArA r i) u
    have hq1_end : q1[q1.length - 1]'(by omega) = ⟨embB r, v⟩ := by
      have hlen1 : q1.length = p1.length := List.length_map _
      have h0 : q1[q1.length - 1]'(by omega) = lift1 (p1[p1.length - 1]'(Nat.sub_lt hp1_pos Nat.zero_lt_one)) := by
        simp [q1, hlen1]
      rw [h0, hp1_end]
      exact hcast_sigma (hArB r) v
    have hq2_start : q2[0]'(by omega) = ⟨embB r, v⟩ := by
      have h0 : q2[0]'(by omega) = lift2 (p2[0]'hp2_pos) := by simp [q2]
      rw [h0, hp2_start]
      exact hcast_sigma (hBiB i r) v
    have hq2_end : q2[q2.length - 1]'(by omega) = ⟨embA i, u⟩ := by
      have hlen2 : q2.length = p2.length := List.length_map _
      have h0 : q2[q2.length - 1]'(by omega) = lift2 (p2[p2.length - 1]'(Nat.sub_lt hp2_pos Nat.zero_lt_one)) := by
        simp [q2, hlen2]
      rw [h0, hp2_end]
      exact hcast_sigma (hBiA i) u
    -- Concatenate `q1.dropLast ++ q2.dropLast`!
    let cyc : List G.Vertex := q1.dropLast ++ q2.dropLast
    have hlen_d1 : q1.dropLast.length = q1.length - 1 := List.length_dropLast
    have hlen_d2 : q2.dropLast.length = q2.length - 1 := List.length_dropLast
    have hcyc_len : cyc.length = (q1.length - 1) + (q2.length - 1) := by
      simp [cyc, List.length_append, hlen_d1, hlen_d2]
    have hq1_nodup : (q1.map Sigma.fst).Nodup := by
      have : q1.map Sigma.fst = (p1.map Sigma.fst).map (embAr r) := by
        simp [q1, lift1, List.map_map, Function.comp_def]
      rw [this]; exact hp1_nodup.map (embAr r).injective
    have hq2_nodup : (q2.map Sigma.fst).Nodup := by
      have : q2.map Sigma.fst = (p2.map Sigma.fst).map (embBi i) := by
        simp [q2, lift2, List.map_map, Function.comp_def]
      rw [this]; exact hp2_nodup.map (embBi i).injective
    -- Every class in `q1.dropLast` has `< a` (since the ONLY class `≥ a` in `embAr r` is `embB r` at the last vertex!)
    have hq1_lt : ∀ x ∈ q1.dropLast, x.1.val < a := by
      intro x hx
      obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem hx
      rw [List.getElem_dropLast]
      have ht_lt : t < p1.length - 1 := by
        have hlen1 : q1.length = p1.length := List.length_map _
        omega
      have hnot_last : (p1[t]'(by omega)).1 ≠ ⟨a, by omega⟩ := by
        intro heq
        have hend_c : (p1[p1.length - 1]'(Nat.sub_lt hp1_pos Nat.zero_lt_one)).1 = ⟨a, by omega⟩ := by
          rw [hp1_end]
        have hinj := (List.nodup_iff_injective_getElem).mp hp1_nodup
        have hfeq := hinj (a₁ := ⟨t, by simp; omega⟩) (a₂ := ⟨p1.length - 1, by simp; omega⟩)
          (by simpa using heq.trans hend_c.symm)
        have := congrArg Fin.val hfeq; dsimp only at this; omega
      have ht_val : (p1[t]'(by omega)).1.val < a := by
        have hlt := (p1[t]'(by omega)).1.isLt
        have : (p1[t]'(by omega)).1.val ≠ a := fun h => hnot_last (Fin.ext h)
        omega
      simp only [q1, List.getElem_map]
      change (if ht' : (p1[t]'(by omega)).1.val < a then embA ⟨_, ht'⟩ else embB r).val < a
      simp only [ht_val, ↓reduceDIte, hembA_val]
    -- Symmetrically, every class in `q2.dropLast` has `≥ a`!
    have hq2_ge : ∀ x ∈ q2.dropLast, a ≤ x.1.val := by
      intro x hx
      obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem hx
      rw [List.getElem_dropLast]
      have ht_lt : t < p2.length - 1 := by
        have hlen2 : q2.length = p2.length := List.length_map _
        omega
      have hnot_last : (p2[t]'(by omega)).1 ≠ ⟨b, by omega⟩ := by
        intro heq
        have hend_c : (p2[p2.length - 1]'(Nat.sub_lt hp2_pos Nat.zero_lt_one)).1 = ⟨b, by omega⟩ := by
          rw [hp2_end]
        have hinj := (List.nodup_iff_injective_getElem).mp hp2_nodup
        have hfeq := hinj (a₁ := ⟨t, by simp; omega⟩) (a₂ := ⟨p2.length - 1, by simp; omega⟩)
          (by simpa using heq.trans hend_c.symm)
        have := congrArg Fin.val hfeq; dsimp only at this; omega
      have ht_val : (p2[t]'(by omega)).1.val < b := by
        have hlt := (p2[t]'(by omega)).1.isLt
        have : (p2[t]'(by omega)).1.val ≠ b := fun h => hnot_last (Fin.ext h)
        omega
      simp only [q2, List.getElem_map]
      change a ≤ (if ht' : (p2[t]'(by omega)).1.val < b then embB ⟨_, ht'⟩ else embA i).val
      simp only [ht_val, ↓reduceDIte, hembB_val]
      omega
    -- Therefore `cyc` is a genuine rainbow cycle in `G`!
    apply hfree
    refine ⟨cyc, by omega, ?_, ?_⟩
    · simp only [cyc, List.map_append, List.nodup_append]
      refine ⟨hq1_nodup.sublist ((List.dropLast_sublist _).map _),
        hq2_nodup.sublist ((List.dropLast_sublist _).map _), ?_⟩
      intro c1 hc1 c2 hc2 heq
      obtain ⟨x1, hx1, rfl⟩ := List.mem_map.mp hc1
      obtain ⟨x2, hx2, rfl⟩ := List.mem_map.mp hc2
      have h1 := hq1_lt x1 hx1
      have h2 := hq2_ge x2 hx2
      have := congrArg Fin.val heq
      omega
    · intro t ht
      have hstep1 : ∀ j (hj : j + 1 < q1.length),
          ∃ hne : (q1[j]'(by omega)).1 ≠ (q1[j + 1]'hj).1, G.adj hne (q1[j]'(by omega)).2 (q1[j + 1]'hj).2 := by
        intro j hj
        have hlen1 : q1.length = p1.length := List.length_map _
        have h1 : q1[j]'(by omega) = ⟨embAr r (p1[j]'(by omega)).1, (p1[j]'(by omega)).2⟩ := by simp [q1, lift1]
        have h2 : q1[j + 1]'hj = ⟨embAr r (p1[j + 1]'(by omega)).1, (p1[j + 1]'(by omega)).2⟩ := by simp [q1, lift1]
        rw [h1, h2]
        exact RainbowDigraph.lift_induce_adj (embAr r) _ _ (hp1_adj j (by omega))
      have hstep2 : ∀ j (hj : j + 1 < q2.length),
          ∃ hne : (q2[j]'(by omega)).1 ≠ (q2[j + 1]'hj).1, G.adj hne (q2[j]'(by omega)).2 (q2[j + 1]'hj).2 := by
        intro j hj
        have hlen2 : q2.length = p2.length := List.length_map _
        have h1 : q2[j]'(by omega) = ⟨embBi i (p2[j]'(by omega)).1, (p2[j]'(by omega)).2⟩ := by simp [q2, lift2]
        have h2 : q2[j + 1]'hj = ⟨embBi i (p2[j + 1]'(by omega)).1, (p2[j + 1]'(by omega)).2⟩ := by simp [q2, lift2]
        rw [h1, h2]
        exact RainbowDigraph.lift_induce_adj (embBi i) _ _ (hp2_adj j (by omega))
      by_cases ht1 : t + 1 < q1.length - 1
      · have hmod : (t + 1) % cyc.length = t + 1 := Nat.mod_eq_of_lt (by omega)
        have hget1 : cyc[t]'ht = q1[t]'(by omega) := by
          simp only [cyc]; rw [List.getElem_append_left (by omega), List.getElem_dropLast]
        have hget2 : cyc[(t + 1) % cyc.length]'(Nat.mod_lt _ (by omega)) = q1[t + 1]'(by omega) := by
          simp only [hmod, cyc]; rw [List.getElem_append_left (by omega), List.getElem_dropLast]
        rw [hget1, hget2]
        exact hstep1 t (by omega)
      · by_cases ht2 : t < q1.length - 1
        · have hteq : t = q1.length - 2 := by omega
          have hmod : (t + 1) % cyc.length = q1.length - 1 := by
            rw [Nat.mod_eq_of_lt (by omega)]; omega
          have hget1 : cyc[t]'ht = q1[t]'(by omega) := by
            simp only [cyc]; rw [List.getElem_append_left (by omega), List.getElem_dropLast]
          have hget2 : cyc[(t + 1) % cyc.length]'(Nat.mod_lt _ (by omega)) = q1[t + 1]'(by omega) := by
            simp only [hmod, cyc]
            rw [List.getElem_append_right (by omega)]
            have hq2_0 : q2.dropLast[q1.length - 1 - q1.dropLast.length]'(by omega) = q2.dropLast[0]'(by omega) := by
              congr 1; omega
            rw [hq2_0, List.getElem_dropLast]
            have hidx : t + 1 = q1.length - 1 := by omega
            simp only [hidx, hq1_end, hq2_start]
          rw [hget1, hget2]
          exact hstep1 t (by omega)
        · by_cases ht3 : t + 1 < cyc.length
          · have hmod : (t + 1) % cyc.length = t + 1 := Nat.mod_eq_of_lt ht3
            let j := t - (q1.length - 1)
            have hget1 : cyc[t]'ht = q2[j]'(by omega) := by
              simp only [cyc]; rw [List.getElem_append_right (by omega)]
              have hq2_j : q2.dropLast[t - q1.dropLast.length]'(by omega) = q2.dropLast[j]'(by omega) := by
                congr 1; omega
              rw [hq2_j, List.getElem_dropLast]
            have hget2 : cyc[(t + 1) % cyc.length]'(Nat.mod_lt _ (by omega)) = q2[j + 1]'(by omega) := by
              simp only [hmod, cyc]
              rw [List.getElem_append_right (by omega)]
              have hq2_j1 : q2.dropLast[t + 1 - q1.dropLast.length]'(by omega) = q2.dropLast[j + 1]'(by omega) := by
                congr 1; omega
              rw [hq2_j1, List.getElem_dropLast]
            rw [hget1, hget2]
            exact hstep2 j (by omega)
          · have hteq : t + 1 = cyc.length := by omega
            have hmod : (t + 1) % cyc.length = 0 := by rw [hteq, Nat.mod_self]
            let j := t - (q1.length - 1)
            have hget1 : cyc[t]'ht = q2[j]'(by omega) := by
              simp only [cyc]; rw [List.getElem_append_right (by omega)]
              have hq2_j : q2.dropLast[t - q1.dropLast.length]'(by omega) = q2.dropLast[j]'(by omega) := by
                congr 1; omega
              rw [hq2_j, List.getElem_dropLast]
            have hget2 : cyc[(t + 1) % cyc.length]'(Nat.mod_lt _ (by omega)) = q2[j + 1]'(by omega) := by
              simp only [hmod, cyc]
              rw [List.getElem_append_left (by omega), List.getElem_dropLast]
              have hidx : j + 1 = q2.length - 1 := by omega
              simp only [hidx, hq2_end, hq1_start]
            rw [hget1, hget2]
            exact hstep2 j (by omega)
  -- For each `(i, r)`, disjointness in `Fin (G.size (embA i)) × Fin (G.size (embB r))` gives:
  -- `∑ v, |L(r, i, v)| + ∑ u, |R(i, r, u)| ≤ G.size (embA i) * G.size (embB r)`!
  have hpair_sum : ∀ (i : Fin a) (r : Fin b),
      (∑ v : Fin (G.size (embB r)),
        ((G.induce (embAr r)).reachSet ⟨a, by omega⟩ (castArB r v) i.castSucc).card) +
      (∑ u : Fin (G.size (embA i)),
        ((G.induce (embBi i)).reachSet ⟨b, by omega⟩ (castBiA i u) r.castSucc).card) ≤
      G.size (embA i) * G.size (embB r) := by
    intro i r
    let P1 : Finset (Fin (G.size (embA i)) × Fin (G.size (embB r))) :=
      Finset.univ.filter (fun p =>
        castArA r i p.1 ∈ (G.induce (embAr r)).reachSet ⟨a, by omega⟩ (castArB r p.2) i.castSucc)
    let P2 : Finset (Fin (G.size (embA i)) × Fin (G.size (embB r))) :=
      Finset.univ.filter (fun p =>
        castBiB i r p.2 ∈ (G.induce (embBi i)).reachSet ⟨b, by omega⟩ (castBiA i p.1) r.castSucc)
    have hdisjP : Disjoint P1 P2 := by
      rw [Finset.disjoint_left]
      intro ⟨u, v⟩ h1 h2
      exact hdisj_pair i r u v ⟨(Finset.mem_filter.mp h1).2, (Finset.mem_filter.mp h2).2⟩
    have hP1 : P1.card = ∑ v : Fin (G.size (embB r)),
        ((G.induce (embAr r)).reachSet ⟨a, by omega⟩ (castArB r v) i.castSucc).card := by
      have hfib := Finset.card_eq_sum_card_fiberwise (f := Prod.snd) (s := P1) (t := Finset.univ)
        (fun _ _ => Finset.mem_univ _)
      rw [hfib]
      apply Finset.sum_congr rfl
      intro v _
      refine Finset.card_bij
        (fun p _ => castArA r i p.1)
        (fun p hp => (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2 |> fun hmem => by
          have hv : p.2 = v := (Finset.mem_filter.mp hp).2
          subst hv; exact hmem)
        (fun p₁ hp₁ p₂ hp₂ heq => by
          have hv1 : p₁.2 = v := (Finset.mem_filter.mp hp₁).2
          have hv2 : p₂.2 = v := (Finset.mem_filter.mp hp₂).2
          have hval : (castArA r i p₁.1).val = (castArA r i p₂.1).val := congrArg Fin.val heq
          have hu : p₁.1 = p₂.1 := Fin.ext hval
          exact Prod.ext hu (hv1.trans hv2.symm))
        (fun u hu => by
          have heq_u : castArA r i (uncastArA r i u) = u := Fin.ext rfl
          refine ⟨(uncastArA r i u, v),
            Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩, heq_u⟩
          rwa [heq_u])
    have hP2 : P2.card = ∑ u : Fin (G.size (embA i)),
        ((G.induce (embBi i)).reachSet ⟨b, by omega⟩ (castBiA i u) r.castSucc).card := by
      have hfib := Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (s := P2) (t := Finset.univ)
        (fun _ _ => Finset.mem_univ _)
      rw [hfib]
      apply Finset.sum_congr rfl
      intro u _
      refine Finset.card_bij
        (fun p _ => castBiB i r p.2)
        (fun p hp => (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2 |> fun hmem => by
          have hu : p.1 = u := (Finset.mem_filter.mp hp).2
          subst hu; exact hmem)
        (fun p₁ hp₁ p₂ hp₂ heq => by
          have hu1 : p₁.1 = u := (Finset.mem_filter.mp hp₁).2
          have hu2 : p₂.1 = u := (Finset.mem_filter.mp hp₂).2
          have hval : (castBiB i r p₁.2).val = (castBiB i r p₂.2).val := congrArg Fin.val heq
          have hv : p₁.2 = p₂.2 := Fin.ext hval
          exact Prod.ext (hu1.trans hu2.symm) hv)
        (fun v hv => by
          have heq_v : castBiB i r (uncastBiB i r v) = v := Fin.ext rfl
          refine ⟨(u, uncastBiB i r v),
            Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩, heq_v⟩
          rwa [heq_v])
    have hle := Finset.card_le_univ (P1 ∪ P2)
    rw [Finset.card_union_of_disjoint hdisjP, hP1, hP2, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_fin] at hle
    exact hle
  -- Sum `hpair_sum` over all `i : Fin a` and `r : Fin b`!
  have hdouble := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin a)))
    (fun i _ => Finset.sum_le_sum (s := (Finset.univ : Finset (Fin b))) (fun r _ => hpair_sum i r))
  -- Lower bound each inner sum by `H(a + 1)` and `H(b + 1)`!
  have hL_bound : rainbowPathDegree (a + 1) * (∑ r : Fin b, G.size (embB r)) ≤
      ∑ i : Fin a, ∑ r : Fin b, ∑ v : Fin (G.size (embB r)),
        ((G.induce (embAr r)).reachSet ⟨a, by omega⟩ (castArB r v) i.castSucc).card := by
    rw [Finset.sum_comm, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro r _
    rw [Finset.sum_comm]
    have hconst : rainbowPathDegree (a + 1) * G.size (embB r) =
        ∑ _v : Fin (G.size (embB r)), rainbowPathDegree (a + 1) := by
      simp [Finset.sum_const, mul_comm]
    rw [hconst]
    apply Finset.sum_le_sum
    intro v _
    have hrc := rainbowPathDegree_le (G.isRainbowCycleFree_induce hfree (embAr r))
      ⟨a, by omega⟩ (castArB r v)
    unfold RainbowDigraph.reachCount at hrc
    have heq_sum : ∑ t ∈ Finset.univ.erase (⟨a, by omega⟩ : Fin (a + 1)),
        ((G.induce (embAr r)).reachSet ⟨a, by omega⟩ (castArB r v) t).card =
        ∑ i : Fin a, ((G.induce (embAr r)).reachSet ⟨a, by omega⟩ (castArB r v) i.castSucc).card := by
      symm
      refine Finset.sum_nbij (fun i : Fin a => i.castSucc)
        (fun i _ => Finset.mem_erase.mpr ⟨fun h => by
          have hv := congrArg Fin.val h; simp only [Fin.val_castSucc] at hv; have := i.isLt; omega, Finset.mem_univ _⟩)
        (fun i₁ _ i₂ _ h => Fin.ext (by simpa [Fin.val_castSucc] using congrArg Fin.val h))
        (fun t ht => by
          have hne : t ≠ ⟨a, by omega⟩ := (Finset.mem_erase.mp ht).1
          have hlt : t.val < a := by have := t.isLt; have : t.val ≠ a := fun h => hne (Fin.ext h); omega
          exact ⟨⟨t.val, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
        (fun _ _ => rfl)
    rw [heq_sum] at hrc
    exact hrc
  have hR_bound : rainbowPathDegree (b + 1) * (∑ i : Fin a, G.size (embA i)) ≤
      ∑ i : Fin a, ∑ r : Fin b, ∑ u : Fin (G.size (embA i)),
        ((G.induce (embBi i)).reachSet ⟨b, by omega⟩ (castBiA i u) r.castSucc).card := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    rw [Finset.sum_comm]
    have hconst : rainbowPathDegree (b + 1) * G.size (embA i) =
        ∑ _u : Fin (G.size (embA i)), rainbowPathDegree (b + 1) := by
      simp [Finset.sum_const, mul_comm]
    rw [hconst]
    apply Finset.sum_le_sum
    intro u _
    have hrc := rainbowPathDegree_le (G.isRainbowCycleFree_induce hfree (embBi i))
      ⟨b, by omega⟩ (castBiA i u)
    unfold RainbowDigraph.reachCount at hrc
    have heq_sum : ∑ t ∈ Finset.univ.erase (⟨b, by omega⟩ : Fin (b + 1)),
        ((G.induce (embBi i)).reachSet ⟨b, by omega⟩ (castBiA i u) t).card =
        ∑ r : Fin b, ((G.induce (embBi i)).reachSet ⟨b, by omega⟩ (castBiA i u) r.castSucc).card := by
      symm
      refine Finset.sum_nbij (fun r : Fin b => r.castSucc)
        (fun r _ => Finset.mem_erase.mpr ⟨fun h => by
          have hv := congrArg Fin.val h; simp only [Fin.val_castSucc] at hv; have := r.isLt; omega, Finset.mem_univ _⟩)
        (fun r₁ _ r₂ _ h => Fin.ext (by simpa [Fin.val_castSucc] using congrArg Fin.val h))
        (fun t ht => by
          have hne : t ≠ ⟨b, by omega⟩ := (Finset.mem_erase.mp ht).1
          have hlt : t.val < b := by have := t.isLt; have : t.val ≠ b := fun h => hne (Fin.ext h); omega
          exact ⟨⟨t.val, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
        (fun _ _ => rfl)
    rw [heq_sum] at hrc
    exact hrc
  -- Combine `hL_bound`, `hR_bound`, and `hdouble`!
  have hrhs_eq : ∑ i : Fin a, ∑ r : Fin b, G.size (embA i) * G.size (embB r) =
      (∑ i : Fin a, G.size (embA i)) * (∑ r : Fin b, G.size (embB r)) := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
  have hsum_add :
      (∑ i : Fin a, ∑ r : Fin b,
        ((∑ v : Fin (G.size (embB r)),
          ((G.induce (embAr r)).reachSet ⟨a, by omega⟩ (castArB r v) i.castSucc).card) +
        (∑ u : Fin (G.size (embA i)),
          ((G.induce (embBi i)).reachSet ⟨b, by omega⟩ (castBiA i u) r.castSucc).card))) =
      (∑ i : Fin a, ∑ r : Fin b, ∑ v : Fin (G.size (embB r)),
        ((G.induce (embAr r)).reachSet ⟨a, by omega⟩ (castArB r v) i.castSucc).card) +
      (∑ i : Fin a, ∑ r : Fin b, ∑ u : Fin (G.size (embA i)),
        ((G.induce (embBi i)).reachSet ⟨b, by omega⟩ (castBiA i u) r.castSucc).card) := by
    simp only [Finset.sum_add_distrib]
  rw [hsum_add, hrhs_eq] at hdouble
  exact le_trans (add_le_add hL_bound hR_bound) hdouble

/-- **Uniform Bipartition Corollary**:
Whenever `HasRainbowFreeGraph d (a + b)` (`1 ≤ a`, `1 ≤ b`),
`b * H(a + 1) + a * H(b + 1) ≤ a * b * d`! -/
theorem rainbow_bipartition_uniform {d a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (h : HasRainbowFreeGraph d (a + b)) :
    b * rainbowPathDegree (a + 1) + a * rainbowPathDegree (b + 1) ≤ a * b * d := by
  obtain ⟨G, hsz, hfree⟩ := h
  have hbip := rainbow_bipartition_ineq ha hb rfl hfree
  dsimp only at hbip
  set X := ∑ i : Fin a, G.size ⟨i.val, by omega⟩
  set Y := ∑ j : Fin b, G.size ⟨a + j.val, by omega⟩
  have hX_pos : 0 < X := Finset.sum_pos (fun i _ => G.pos_size _) ⟨⟨0, ha⟩, Finset.mem_univ _⟩
  have hY_pos : 0 < Y := Finset.sum_pos (fun j _ => G.pos_size _) ⟨⟨0, hb⟩, Finset.mem_univ _⟩
  have hX_le : X ≤ a * d := by
    calc X ≤ ∑ _i : Fin a, d := Finset.sum_le_sum (fun i _ => hsz _)
      _ = a * d := by simp
  have hY_le : Y ≤ b * d := by
    calc Y ≤ ∑ _j : Fin b, d := Finset.sum_le_sum (fun j _ => hsz _)
      _ = b * d := by simp
  -- Multiply `H(a+1) * Y + H(b+1) * X ≤ X * Y`? Wait: divide by `X * Y` in `ℚ`:
  -- `H(a+1) / X + H(b+1) / Y ≤ 1`, and `X ≤ a * d`, `Y ≤ b * d` gives
  -- `H(a+1) / (a * d) + H(b+1) / (b * d) ≤ H(a+1) / X + H(b+1) / Y ≤ 1`!
  -- Multiply by `a * b * d * X * Y > 0` in pure `ℕ`!
  have hmul : (b * rainbowPathDegree (a + 1) + a * rainbowPathDegree (b + 1)) * (X * Y) ≤
      (a * b * d) * (X * Y) := by
    calc (b * rainbowPathDegree (a + 1) + a * rainbowPathDegree (b + 1)) * (X * Y)
        = (b * X) * (rainbowPathDegree (a + 1) * Y) +
          (a * Y) * (rainbowPathDegree (b + 1) * X) := by ring
      _ ≤ (a * b * d) * (rainbowPathDegree (a + 1) * Y) +
          (a * b * d) * (rainbowPathDegree (b + 1) * X) := by
            have h1 : b * X ≤ a * b * d := by nlinarith
            have h2 : a * Y ≤ a * b * d := by nlinarith
            exact add_le_add (Nat.mul_le_mul_right _ h1) (Nat.mul_le_mul_right _ h2)
      _ = (a * b * d) * (rainbowPathDegree (a + 1) * Y + rainbowPathDegree (b + 1) * X) := by ring
      _ ≤ (a * b * d) * (X * Y) := Nat.mul_le_mul_left _ hbip
  exact Nat.le_of_mul_le_mul_right hmul (Nat.mul_pos hX_pos hY_pos)

/-- **Exact Small Rainbow Path Degrees**: `H(2) = 1` and `H(3) = 3`. -/
theorem rainbowPathDegree_two : rainbowPathDegree 2 = 1 := by
  apply le_antisymm
  · -- Upper bound from `descentGraph 2`: `f(v) ≤ 1`
    let G := RainbowDigraph.descentGraph 2 (by omega)
    let v0 : Fin (G.size ⟨1, by omega⟩) := (⟨0, by omega⟩ : Fin 2)
    have hle := rainbowPathDegree_le (RainbowDigraph.isRainbowCycleFree_descentGraph 2 (by omega))
      ⟨1, by omega⟩ v0
    have hcard : G.reachCount ⟨1, by omega⟩ v0 ≤ 1 := by
      unfold RainbowDigraph.reachCount
      have her : Finset.univ.erase (⟨1, by omega⟩ : Fin 2) = {⟨0, by omega⟩} := by decide
      rw [her, Finset.sum_singleton]
      -- Only `(0, 0)` reaches `(1, 0)`!
      let u0 : Fin (G.size (0 : Fin 2)) := (0 : Fin 2)
      have hsub : G.reachSet ⟨1, by omega⟩ v0 (0 : Fin 2) ⊆ {u0} := by
        intro u hu
        rw [G.mem_reachSet_iff] at hu
        obtain ⟨p, hp_pos, ⟨_, hnodup, hadj⟩, hp0, hplast⟩ := hu
        have hlen2 : p.length = 2 := by
          have hle2 : p.length ≤ 2 := by
            have := (List.toFinset_card_of_nodup hnodup).symm
            have hle' := Finset.card_le_univ (p.map Sigma.fst).toFinset
            simp only [List.length_map, Fintype.card_fin] at this hle'
            omega
          have hge2 : 2 ≤ p.length := by
            by_contra h1
            have heq1 : p.length = 1 := by omega
            have := congrArg Sigma.fst (hp0.symm.trans (by simpa [heq1] using hplast))
            simp at this
          omega
        obtain ⟨hne, hstep⟩ := hadj 0 (by omega)
        have hstep' := (RainbowDigraph.descentGraph_adj_iff 2 (by omega) hne _ _).mp hstep
        simp only [zero_add] at hstep'
        have h1 : p[1]'(by omega) = ⟨⟨1, by omega⟩, v0⟩ := by
          have : p[p.length - 1]'(Nat.sub_lt hp_pos Nat.zero_lt_one) = p[1]'(by omega) := by congr 1; omega
          exact this.symm.trans hplast
        rw [hp0, h1] at hstep'
        have h01 : (0 : Fin 2) < ⟨1, by omega⟩ := by change (0 : ℕ) < 1; omega
        simp only [h01, ↓reduceIte] at hstep'
        exact Finset.mem_singleton.mpr (Fin.ext (by dsimp only [v0, u0] at hstep' ⊢; exact hstep'.symm))
      exact (Finset.card_le_card hsub).trans (by simp)
    exact le_trans hle hcard
  · apply le_rainbowPathDegree (by omega)
    intro G hfree r v
    have href := rainbowReach_packing_refined (by omega : 2 ≤ 2) hfree r v
    have hS : (Finset.univ.erase r).card = 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_univ, Fintype.card_fin]
    obtain ⟨i, hi⟩ := Finset.card_eq_one.mp hS
    unfold RainbowDigraph.reachCount
    rw [hi, Finset.sum_singleton]
    rw [hi, Finset.prod_singleton, Finset.prod_singleton] at href
    simp only [Nat.reduceSub, Nat.factorial_one] at href
    omega

theorem rainbowPathDegree_three : rainbowPathDegree 3 = 3 := by
  apply le_antisymm
  · -- Upper bound from `descentGraph 3` at `(2, 0)`: `c_0 ≤ 1` (`(0,0)`), `c_1 ≤ 2` (`(1,0), (1,2)`) -> total `≤ 3`!
    let G := RainbowDigraph.descentGraph 3 (by omega)
    let v0 : Fin (G.size ⟨2, by omega⟩) := (⟨0, by omega⟩ : Fin 3)
    have hle := rainbowPathDegree_le (RainbowDigraph.isRainbowCycleFree_descentGraph 3 (by omega))
      ⟨2, by omega⟩ v0
    have hcard : G.reachCount ⟨2, by omega⟩ v0 ≤ 3 := by
      unfold RainbowDigraph.reachCount
      have her : Finset.univ.erase (⟨2, by omega⟩ : Fin 3) = {(0 : Fin 3), (1 : Fin 3)} := by decide
      rw [her, Finset.sum_pair (by decide)]
      -- Class 0: any rainbow path from `(0, u)` to `(2, 0)` has ONLY ascents `0 → 2` or `0 → 1 → 2`, so `u = 0`!
      have hc0 : (G.reachSet ⟨2, by omega⟩ v0 (0 : Fin 3)).card ≤ 1 := by
        let u0 : Fin (G.size (0 : Fin 3)) := (0 : Fin 3)
        have hsub : G.reachSet ⟨2, by omega⟩ v0 (0 : Fin 3) ⊆ {u0} := by
          intro u hu
          rw [G.mem_reachSet_iff] at hu
          obtain ⟨p, hp_pos, ⟨_, hnodup, hadj⟩, hp0, hplast⟩ := hu
          have hle3 : p.length ≤ 3 := by
            have := (List.toFinset_card_of_nodup hnodup).symm
            have hle' := Finset.card_le_univ (p.map Sigma.fst).toFinset
            simp only [List.length_map, Fintype.card_fin] at this hle'
            omega
          have hge2 : 2 ≤ p.length := by
            by_contra h1
            have heq1 : p.length = 1 := by omega
            have := congrArg Sigma.fst (hp0.symm.trans (by simpa [heq1] using hplast))
            simp at this
          by_cases hlen2 : p.length = 2
          · obtain ⟨hne, hstep⟩ := hadj 0 (by omega)
            have hstep' := (RainbowDigraph.descentGraph_adj_iff 3 (by omega) hne _ _).mp hstep
            simp only [zero_add] at hstep'
            have h1 : p[1]'(by omega) = ⟨⟨2, by omega⟩, v0⟩ := by
              have : p[p.length - 1]'(Nat.sub_lt hp_pos Nat.zero_lt_one) = p[1]'(by omega) := by congr 1; omega
              exact this.symm.trans hplast
            rw [hp0, h1] at hstep'
            have h02 : (0 : Fin 3) < ⟨2, by omega⟩ := by change (0 : ℕ) < 2; omega
            simp only [h02, ↓reduceIte] at hstep'
            exact Finset.mem_singleton.mpr (Fin.ext (by dsimp only [v0, u0] at hstep' ⊢; exact hstep'.symm))
          · have hlen3 : p.length = 3 := by omega
            have h2 : p[2]'(by omega) = ⟨⟨2, by omega⟩, v0⟩ := by
              have : p[p.length - 1]'(Nat.sub_lt hp_pos Nat.zero_lt_one) = p[2]'(by omega) := by congr 1; omega
              exact this.symm.trans hplast
            -- Middle vertex `p[1]` must have class `1` (distinct from `0` and `2`!)
            have hmid_cls : (p[1]'(by omega)).1 = ⟨1, by omega⟩ := by
              have hinj := (List.nodup_iff_injective_getElem).mp hnodup
              have hne0 : (p[1]'(by omega)).1 ≠ (0 : Fin 3) := fun h => by
                have := hinj (a₁ := ⟨1, by simp; omega⟩) (a₂ := ⟨0, by simp; omega⟩) (by simp [hp0, h])
                simp at this
              have hne2 : (p[1]'(by omega)).1 ≠ ⟨2, by omega⟩ := fun h => by
                have := hinj (a₁ := ⟨1, by simp; omega⟩) (a₂ := ⟨2, by simp; omega⟩) (by simp [h2, h])
                simp at this
              have hval := (p[1]'(by omega)).1.isLt
              have h0 : (p[1]'(by omega)).1.val ≠ 0 := fun h => hne0 (Fin.ext h)
              have h2' : (p[1]'(by omega)).1.val ≠ 2 := fun h => hne2 (Fin.ext h)
              exact Fin.ext (by dsimp only; omega)
            obtain ⟨hne1, hs1⟩ := hadj 0 (by omega)
            obtain ⟨hne2, hs2⟩ := hadj 1 (by omega)
            have hs1' := (RainbowDigraph.descentGraph_adj_iff 3 (by omega) hne1 _ _).mp hs1
            have hs2' := (RainbowDigraph.descentGraph_adj_iff 3 (by omega) hne2 _ _).mp hs2
            simp only [zero_add, Nat.reduceAdd] at hs1' hs2'
            have hlt01 : (0 : Fin 3) < (p[1]'(by omega)).1 := by rw [hmid_cls]; change (0 : ℕ) < 1; omega
            have hlt12 : (p[1]'(by omega)).1 < (⟨2, by omega⟩ : Fin 3) := by rw [hmid_cls]; change (1 : ℕ) < 2; omega
            rw [hp0] at hs1'
            rw [h2] at hs2'
            simp only [hlt01, hlt12, ↓reduceIte] at hs1' hs2'
            exact Finset.mem_singleton.mpr (Fin.ext (by simp only [Fin.val_zero, v0, u0] at hs1' hs2' ⊢; omega))
        exact (Finset.card_le_card hsub).trans (by simp)
      -- Class 1: `(1, 1)` cannot reach `(2, 0)` (only `1 → 2` gives `u=0` and `1 → 0 → 2` gives `(u+1)%3=0`, i.e. `u=2`)!
      have hc1 : (G.reachSet ⟨2, by omega⟩ v0 (1 : Fin 3)).card ≤ 2 := by
        let u1 : Fin (G.size (1 : Fin 3)) := (1 : Fin 3)
        have hnot1 : u1 ∉ G.reachSet ⟨2, by omega⟩ v0 (1 : Fin 3) := by
          intro hmem
          rw [G.mem_reachSet_iff] at hmem
          obtain ⟨p, hp_pos, ⟨_, hnodup, hadj⟩, hp0, hplast⟩ := hmem
          have hle3 : p.length ≤ 3 := by
            have := (List.toFinset_card_of_nodup hnodup).symm
            have hle' := Finset.card_le_univ (p.map Sigma.fst).toFinset
            simp only [List.length_map, Fintype.card_fin] at this hle'
            omega
          have hge2 : 2 ≤ p.length := by
            by_contra h1
            have heq1 : p.length = 1 := by omega
            have := congrArg Sigma.fst (hp0.symm.trans (by simpa [heq1] using hplast))
            simp at this
          by_cases hlen2 : p.length = 2
          · obtain ⟨hne, hstep⟩ := hadj 0 (by omega)
            have hstep' := (RainbowDigraph.descentGraph_adj_iff 3 (by omega) hne _ _).mp hstep
            simp only [zero_add] at hstep'
            have h1 : p[1]'(by omega) = ⟨⟨2, by omega⟩, v0⟩ := by
              have : p[p.length - 1]'(Nat.sub_lt hp_pos Nat.zero_lt_one) = p[1]'(by omega) := by congr 1; omega
              exact this.symm.trans hplast
            rw [hp0, h1] at hstep'
            have h12 : (1 : Fin 3) < ⟨2, by omega⟩ := by change (1 : ℕ) < 2; omega
            simp only [h12, ↓reduceIte] at hstep'
            dsimp only [v0, u1] at hstep'
            omega
          · have hlen3 : p.length = 3 := by omega
            have h2 : p[2]'(by omega) = ⟨⟨2, by omega⟩, v0⟩ := by
              have : p[p.length - 1]'(Nat.sub_lt hp_pos Nat.zero_lt_one) = p[2]'(by omega) := by congr 1; omega
              exact this.symm.trans hplast
            have hmid_cls : (p[1]'(by omega)).1 = (0 : Fin 3) := by
              have hinj := (List.nodup_iff_injective_getElem).mp hnodup
              have hne1 : (p[1]'(by omega)).1 ≠ (1 : Fin 3) := fun h => by
                have := hinj (a₁ := ⟨1, by simp; omega⟩) (a₂ := ⟨0, by simp; omega⟩) (by simp [hp0, h])
                simp at this
              have hne2 : (p[1]'(by omega)).1 ≠ ⟨2, by omega⟩ := fun h => by
                have := hinj (a₁ := ⟨1, by simp; omega⟩) (a₂ := ⟨2, by simp; omega⟩) (by simp [h2, h])
                simp at this
              have hval := (p[1]'(by omega)).1.isLt
              have h1' : (p[1]'(by omega)).1.val ≠ 1 := fun h => hne1 (Fin.ext h)
              have h2' : (p[1]'(by omega)).1.val ≠ 2 := fun h => hne2 (Fin.ext h)
              exact Fin.ext (by simp only [Fin.val_zero]; omega)
            obtain ⟨hne1, hs1⟩ := hadj 0 (by omega)
            obtain ⟨hne2, hs2⟩ := hadj 1 (by omega)
            have hs1' := (RainbowDigraph.descentGraph_adj_iff 3 (by omega) hne1 _ _).mp hs1
            have hs2' := (RainbowDigraph.descentGraph_adj_iff 3 (by omega) hne2 _ _).mp hs2
            simp only [zero_add, Nat.reduceAdd] at hs1' hs2'
            have hnotlt10 : ¬ ((1 : Fin 3) < (p[1]'(by omega)).1) := by
              rw [hmid_cls]; intro h; have : (1 : ℕ) < 0 := h; omega
            have hlt02 : (p[1]'(by omega)).1 < (⟨2, by omega⟩ : Fin 3) := by
              rw [hmid_cls]; change (0 : ℕ) < 2; omega
            rw [hp0] at hs1'
            rw [h2] at hs2'
            simp only [hnotlt10, hlt02, ↓reduceIte] at hs1' hs2'
            dsimp only [v0, u1] at hs1' hs2'
            omega
        have hsub : G.reachSet ⟨2, by omega⟩ v0 (1 : Fin 3) ⊆ Finset.univ.erase u1 :=
          fun x hx => Finset.mem_erase.mpr ⟨fun h => hnot1 (h ▸ hx), Finset.mem_univ x⟩
        have hle' := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem (Finset.mem_univ u1), Finset.card_univ, Fintype.card_fin] at hle'
        exact hle'
      omega
    exact le_trans hle hcard
  · apply le_rainbowPathDegree (by omega)
    intro G hfree r v
    have href := rainbowReach_packing_refined (by omega : 2 ≤ 3) hfree r v
    have hprod : 2 ≤ ∏ i ∈ Finset.univ.erase r, (G.reachSet r v i).card :=
      le_trans (Nat.le_add_right _ _) href
    have hS : (Finset.univ.erase r).card = 2 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_univ, Fintype.card_fin]
    obtain ⟨i, j, hij, hpair⟩ := Finset.card_eq_two.mp hS
    unfold RainbowDigraph.reachCount
    rw [hpair, Finset.sum_pair hij]
    rw [hpair, Finset.prod_pair hij] at hprod
    have hi_pos : 1 ≤ (G.reachSet r v i).card := by
      by_contra h0; push Not at h0; have : (G.reachSet r v i).card = 0 := by omega
      rw [this, zero_mul] at hprod; omega
    have hj_pos : 1 ≤ (G.reachSet r v j).card := by
      by_contra h0; push Not at h0; have : (G.reachSet r v j).card = 0 := by omega
      rw [this, mul_zero] at hprod; omega
    nlinarith

/-- **ORIGINAL THEOREM 2 — Pure Analytic Proof of `H(4) = 7`**:
Zero SAT, zero `decide` on graphs: our 7-step zero-case-split proof kills `(2, 2, 2)`,
and the disjoint-sets recursion `1 + 2 * H(3) = 7` kills any class of size `1`! -/
theorem rainbowPathDegree_four : rainbowPathDegree 4 = 7 := by
  apply le_antisymm
  · -- Upper bound `H(4) ≤ 7` from `descentGraph 4` at `(3, 0)`:
    -- `(0, 0), (0, 3)` (≤ 2), `(1, 0), (1, 3)` (≤ 2), `(2, 0), (2, 2), (2, 3)` (≤ 3) → sum ≤ 7!
    -- Even cleaner: prove `c_0 ≤ 2` (`(0, 1), (0, 2)` unreachable!), `c_1 ≤ 2` (`(1, 1), (1, 2)` unreachable!),
    -- `c_2 ≤ 3` (`(2, 1)` unreachable!)!
    let G := RainbowDigraph.descentGraph 4 (by omega)
    let v0 : Fin (G.size ⟨3, by omega⟩) := (⟨0, by omega⟩ : Fin 4)
    have hle := rainbowPathDegree_le (RainbowDigraph.isRainbowCycleFree_descentGraph 4 (by omega))
      ⟨3, by omega⟩ v0
    have hpath_desc : ∀ (i : Fin 4) (u : Fin (G.size i)),
        u ∈ G.reachSet ⟨3, by omega⟩ v0 i →
        (i = ⟨0, by omega⟩ → u.val = 0 ∨ u.val = 3) ∧
        (i = ⟨1, by omega⟩ → u.val = 0 ∨ u.val = 3) ∧
        (i = ⟨2, by omega⟩ → u.val ≠ 1) := by
      intro i u hu
      rw [G.mem_reachSet_iff] at hu
      obtain ⟨p, hp_pos, ⟨_, hnodup, hadj⟩, hp0, hplast⟩ := hu
      have hle4 : p.length ≤ 4 := by
        have := (List.toFinset_card_of_nodup hnodup).symm
        have hle' := Finset.card_le_univ (p.map Sigma.fst).toFinset
        simp only [List.length_map, Fintype.card_fin] at this hle'
        omega
      -- Helper for a single step:
      have hst : ∀ t (ht : t + 1 < p.length),
          (p[t + 1]'ht).2.val =
            if (p[t]'(by omega)).1 < (p[t + 1]'ht).1 then (p[t]'(by omega)).2.val
            else ((p[t]'(by omega)).2.val + 1) % 4 := by
        intro t ht
        obtain ⟨hne, h⟩ := hadj t ht
        exact (RainbowDigraph.descentGraph_adj_iff 4 (by omega) hne _ _).mp h
      -- Case split on `p.length ∈ {1, 2, 3, 4}`!
      have hlen_cases : p.length = 1 ∨ p.length = 2 ∨ p.length = 3 ∨ p.length = 4 := by omega
      rcases hlen_cases with h1 | h2 | h3 | h4
      · have h0 := congrArg Sigma.fst (hp0.symm.trans (by simpa [h1] using hplast))
        dsimp only at h0
        refine ⟨fun hi => by rw [hi] at h0; simp at h0,
                fun hi => by rw [hi] at h0; simp at h0,
                fun hi => by rw [hi] at h0; simp at h0⟩
      · have hs0 := hst 0 (by omega)
        simp only [zero_add] at hs0
        have hlast' : p[1]'(by omega) = ⟨⟨3, by omega⟩, v0⟩ := by
          have : p[p.length - 1]'(Nat.sub_lt hp_pos Nat.zero_lt_one) = p[1]'(by omega) := by congr 1; omega
          exact this.symm.trans hplast
        rw [hp0, hlast'] at hs0
        dsimp only [v0] at hs0
        refine ⟨fun hi => ?_, fun hi => ?_, fun hi => ?_⟩
        · subst hi; simp at hs0; left; omega
        · subst hi; simp at hs0; left; omega
        · subst hi; simp at hs0; omega
      · have hs0 := hst 0 (by omega)
        have hs1 := hst 1 (by omega)
        simp only [zero_add, Nat.reduceAdd] at hs0 hs1
        have hlast' : p[2]'(by omega) = ⟨⟨3, by omega⟩, v0⟩ := by
          have : p[p.length - 1]'(Nat.sub_lt hp_pos Nat.zero_lt_one) = p[2]'(by omega) := by congr 1; omega
          exact this.symm.trans hplast
        rw [hp0] at hs0
        rw [hlast'] at hs1
        dsimp only [v0] at hs1
        have hlt1 : (p[1]'(by omega)).1 < ⟨3, by omega⟩ := by
          have hinj := (List.nodup_iff_injective_getElem).mp hnodup
          have hne : (p[1]'(by omega)).1 ≠ ⟨3, by omega⟩ := fun h => by
            have := hinj (a₁ := ⟨1, by simp; omega⟩) (a₂ := ⟨2, by simp; omega⟩) (by simp [hlast', h])
            simp at this
          have hlt := (p[1]'(by omega)).1.isLt
          have : (p[1]'(by omega)).1.val ≠ 3 := fun h => hne (Fin.ext h)
          change (p[1]'(by omega)).1.val < 3; omega
        simp only [hlt1, ↓reduceIte] at hs1
        have hu_lt : u.val < 4 := by have := u.isLt; exact this
        have hp1_lt : (p[1]'(by omega)).2.val < 4 := (p[1]'(by omega)).2.isLt
        dsimp only at hs0 hs1
        refine ⟨fun hi => ?_, fun hi => ?_, fun hi => ?_⟩
        · subst hi; split_ifs at hs0 <;> omega
        · subst hi; split_ifs at hs0 <;> omega
        · subst hi; split_ifs at hs0 <;> omega
      · have hs0 := hst 0 (by omega)
        have hs1 := hst 1 (by omega)
        have hs2 := hst 2 (by omega)
        simp only [zero_add, Nat.reduceAdd] at hs0 hs1 hs2
        have hlast' : p[3]'(by omega) = ⟨⟨3, by omega⟩, v0⟩ := by
          have : p[p.length - 1]'(Nat.sub_lt hp_pos Nat.zero_lt_one) = p[3]'(by omega) := by congr 1; omega
          exact this.symm.trans hplast
        rw [hp0] at hs0
        rw [hlast'] at hs2
        dsimp only [v0] at hs2
        have hinj := (List.nodup_iff_injective_getElem).mp hnodup
        have hne13 : (p[1]'(by omega)).1 ≠ ⟨3, by omega⟩ := fun h => by
          have := hinj (a₁ := ⟨1, by simp; omega⟩) (a₂ := ⟨3, by simp; omega⟩) (by simp [hlast', h])
          simp at this
        have hne23 : (p[2]'(by omega)).1 ≠ ⟨3, by omega⟩ := fun h => by
          have := hinj (a₁ := ⟨2, by simp; omega⟩) (a₂ := ⟨3, by simp; omega⟩) (by simp [hlast', h])
          simp at this
        have hne12 : (p[1]'(by omega)).1 ≠ (p[2]'(by omega)).1 := fun h => by
          have := hinj (a₁ := ⟨1, by simp; omega⟩) (a₂ := ⟨2, by simp; omega⟩) (by simp [h])
          simp at this
        have hne01 : i ≠ (p[1]'(by omega)).1 := fun h => by
          have := hinj (a₁ := ⟨0, by simp; omega⟩) (a₂ := ⟨1, by simp; omega⟩) (by simp [hp0, h])
          simp at this
        have hne02 : i ≠ (p[2]'(by omega)).1 := fun h => by
          have := hinj (a₁ := ⟨0, by simp; omega⟩) (a₂ := ⟨2, by simp; omega⟩) (by simp [hp0, h])
          simp at this
        have hlt2 : (p[2]'(by omega)).1 < ⟨3, by omega⟩ := by
          have hlt := (p[2]'(by omega)).1.isLt
          have : (p[2]'(by omega)).1.val ≠ 3 := fun h => hne23 (Fin.ext h)
          change (p[2]'(by omega)).1.val < 3; omega
        simp only [hlt2, ↓reduceIte] at hs2
        have hu_lt : u.val < 4 := by have := u.isLt; exact this
        have hp1_lt : (p[1]'(by omega)).2.val < 4 := (p[1]'(by omega)).2.isLt
        have hp2_lt : (p[2]'(by omega)).2.val < 4 := (p[2]'(by omega)).2.isLt
        dsimp only at hs0 hs1 hs2
        have h1_lt : (p[1]'(by omega)).1.val < 3 := by
          have := (p[1]'(by omega)).1.isLt
          have : (p[1]'(by omega)).1.val ≠ 3 := fun h => hne13 (Fin.ext h)
          omega
        have h2_lt : (p[2]'(by omega)).1.val < 3 := hlt2
        refine ⟨fun hi => ?_, fun hi => ?_, fun hi => ?_⟩
        · subst hi
          have h01 : (⟨0, by omega⟩ : Fin 4) < (p[1]'(by omega)).1 := by
            have : (p[1]'(by omega)).1.val ≠ 0 := fun h => hne01 (Fin.ext h.symm)
            change 0 < (p[1]'(by omega)).1.val; omega
          simp only [h01, ↓reduceIte] at hs0
          split_ifs at hs1 <;> omega
        · subst hi
          have hnotboth : (⟨1, by omega⟩ : Fin 4) < (p[1]'(by omega)).1 ∨
              (p[1]'(by omega)).1 < (p[2]'(by omega)).1 := by
            have h1ne1 : (p[1]'(by omega)).1.val ≠ 1 := fun h => hne01 (Fin.ext h.symm)
            have h2ne1 : (p[2]'(by omega)).1.val ≠ 1 := fun h => hne02 (Fin.ext h.symm)
            have h12 : (p[1]'(by omega)).1.val ≠ (p[2]'(by omega)).1.val := fun h => hne12 (Fin.ext h)
            by_cases h10 : (p[1]'(by omega)).1.val = 0
            · right; change (p[1]'(by omega)).1.val < (p[2]'(by omega)).1.val; omega
            · left; change 1 < (p[1]'(by omega)).1.val; omega
          rcases hnotboth with hlt01 | hlt12
          · simp only [hlt01, ↓reduceIte] at hs0
            split_ifs at hs1 <;> omega
          · simp only [hlt12, ↓reduceIte] at hs1
            split_ifs at hs0 <;> omega
        · subst hi
          split_ifs at hs0 hs1 <;> omega
    have hcard : G.reachCount ⟨3, by omega⟩ v0 ≤ 7 := by
      unfold RainbowDigraph.reachCount
      have her : Finset.univ.erase (⟨3, by omega⟩ : Fin 4) =
          {⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩} := by decide
      rw [her, Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
      have hc0 : (G.reachSet ⟨3, by omega⟩ v0 ⟨0, by omega⟩).card ≤ 2 := by
        let s0 : Finset (Fin (G.size ⟨0, by omega⟩)) := {(⟨0, by omega⟩ : Fin 4), (⟨3, by omega⟩ : Fin 4)}
        have hsub : G.reachSet ⟨3, by omega⟩ v0 ⟨0, by omega⟩ ⊆ s0 := by
          intro u hu
          rcases (hpath_desc ⟨0, by omega⟩ u hu).1 rfl with h0 | h3
          · exact Finset.mem_insert.mpr (Or.inl (Fin.ext h0))
          · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (Fin.ext h3)))
        exact (Finset.card_le_card hsub).trans (by dsimp only [s0]; decide)
      have hc1 : (G.reachSet ⟨3, by omega⟩ v0 ⟨1, by omega⟩).card ≤ 2 := by
        let s1 : Finset (Fin (G.size ⟨1, by omega⟩)) := {(⟨0, by omega⟩ : Fin 4), (⟨3, by omega⟩ : Fin 4)}
        have hsub : G.reachSet ⟨3, by omega⟩ v0 ⟨1, by omega⟩ ⊆ s1 := by
          intro u hu
          rcases (hpath_desc ⟨1, by omega⟩ u hu).2.1 rfl with h0 | h3
          · exact Finset.mem_insert.mpr (Or.inl (Fin.ext h0))
          · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (Fin.ext h3)))
        exact (Finset.card_le_card hsub).trans (by dsimp only [s1]; decide)
      have hc2 : (G.reachSet ⟨3, by omega⟩ v0 ⟨2, by omega⟩).card ≤ 3 := by
        let u1 : Fin (G.size ⟨2, by omega⟩) := (⟨1, by omega⟩ : Fin 4)
        have hsub : G.reachSet ⟨3, by omega⟩ v0 ⟨2, by omega⟩ ⊆ Finset.univ.erase u1 := by
          intro u hu
          exact Finset.mem_erase.mpr ⟨fun h => (hpath_desc ⟨2, by omega⟩ u hu).2.2 rfl (congrArg Fin.val h), Finset.mem_univ u⟩
        have hle' := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem (Finset.mem_univ u1), Finset.card_univ, Fintype.card_fin] at hle'
        exact hle'
      omega
    exact le_trans hle hcard
  · -- **Lower bound `7 ≤ H(4)`**: Pure analytic 2-case proof (`min c_i = 1` vs `(2, 2, 2)`)!
    apply le_rainbowPathDegree (by omega)
    intro G hfree r v
    classical
    -- List the 3 classes other than `r` as `i0, i1, i2`:
    have hS_card : (Finset.univ.erase r).card = 3 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_univ, Fintype.card_fin]
    let eS : Fin 3 ≃ Finset.univ.erase r :=
      (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hS_card])).symm
    let i0 : Fin 4 := (eS 0).1
    let i1 : Fin 4 := (eS 1).1
    let i2 : Fin 4 := (eS 2).1
    have hne0r : i0 ≠ r := (Finset.mem_erase.mp (eS 0).2).1
    have hne1r : i1 ≠ r := (Finset.mem_erase.mp (eS 1).2).1
    have hne2r : i2 ≠ r := (Finset.mem_erase.mp (eS 2).2).1
    have hne01 : i0 ≠ i1 := fun h => by have := eS.injective (Subtype.ext h); simp at this
    have hne02 : i0 ≠ i2 := fun h => by have := eS.injective (Subtype.ext h); simp at this
    have hne12 : i1 ≠ i2 := fun h => by have := eS.injective (Subtype.ext h); simp at this
    have her_eq : Finset.univ.erase r = {i0, i1, i2} := by
      ext x
      simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hx
        have := eS.apply_symm_apply ⟨x, hx⟩
        generalize h : eS.symm ⟨x, hx⟩ = idx at this
        fin_cases idx
        · left; exact (congrArg Subtype.val this).symm
        · right; left; exact (congrArg Subtype.val this).symm
        · right; right; exact (congrArg Subtype.val this).symm
      · rintro (rfl | rfl | rfl)
        · exact (eS 0).2
        · exact (eS 1).2
        · exact (eS 2).2
    -- Helper: `C i = G.reachSet r v i`
    let C := G.reachSet r v
    have hsum_eq : G.reachCount r v = (C i0).card + (C i1).card + (C i2).card := by
      unfold RainbowDigraph.reachCount
      rw [her_eq, Finset.sum_insert (by simp [hne01, hne02]), Finset.sum_pair hne12]
      ring
    -- Helper: by Sivashankar Theorem 4 (`rainbowReach_packing_refined`), `6 ≤ c0 * c1 * c2`!
    have hprod6 : 6 ≤ (C i0).card * (C i1).card * (C i2).card := by
      have href := rainbowReach_packing_refined (by omega : 2 ≤ 4) hfree r v
      have hle := le_trans (Nat.le_add_right _ _) href
      rw [her_eq, Finset.prod_insert (by simp [hne01, hne02]), Finset.prod_pair hne12] at hle
      simpa [mul_assoc, Nat.factorial] using hle
    have hc_pos : 1 ≤ (C i0).card ∧ 1 ≤ (C i1).card ∧ 1 ≤ (C i2).card := by
      refine ⟨?_, ?_, ?_⟩
      · by_contra h0; push Not at h0; have h : (C i0).card = 0 := by omega
        rw [h, zero_mul, zero_mul] at hprod6; omega
      · by_contra h0; push Not at h0; have h : (C i1).card = 0 := by omega
        rw [h, mul_zero, zero_mul] at hprod6; omega
      · by_contra h0; push Not at h0; have h : (C i2).card = 0 := by omega
        rw [h, mul_zero] at hprod6; omega
    -- **Case A**: If ANY of `c0, c1, c2` equals `1`, then `c0 + c1 + c2 ≥ 1 + H(3) + H(3) = 7`!
    have hcase1 : ∀ (a b c : Fin 4),
        a ≠ r → b ≠ r → c ≠ r → a ≠ b → a ≠ c → b ≠ c →
        (C a).card = 1 → 7 ≤ (C a).card + (C b).card + (C c).card := by
      intro a b c har hbr hcr hab hac hbc hca1
      obtain ⟨x0, hx0_eq⟩ := Finset.card_eq_one.mp hca1
      -- Direct in-neighbor of `v` in class `a` must be `x0`!
      obtain ⟨u0, hu0_adj⟩ := G.in_neighbor har v
      have hu0_mem : u0 ∈ C a := by
        rw [G.mem_reachSet_iff]
        exact ⟨[⟨a, u0⟩, ⟨r, v⟩], by simp, ⟨by simp, by simp [har], fun t ht => by
          have : t = 0 := by simp at ht; omega
          subst this; exact ⟨har, hu0_adj⟩⟩, rfl, rfl⟩
      have hx0_eq_u0 : u0 = x0 := Finset.mem_singleton.mp (hx0_eq ▸ hu0_mem)
      subst hx0_eq_u0
      -- `C'_b, C'_c`: vertices reaching `v` in the 3-partite subgraph on `{b, c, r}` (avoiding `a`)!
      let embNoA : Fin 3 ↪ Fin 4 :=
        ⟨fun t => match t.val with | 0 => b | 1 => c | _ => r, by
          intro t₁ t₂ h
          fin_cases t₁ <;> fin_cases t₂ <;> simp_all [Ne.symm]⟩
      let GnoA := G.induce embNoA
      have hnoA_free := G.isRainbowCycleFree_induce hfree embNoA
      let vNoA : Fin (GnoA.size 2) := v
      have hH3_noA : 3 ≤ GnoA.reachCount 2 vNoA :=
        calc 3 = rainbowPathDegree 3 := rainbowPathDegree_three.symm
          _ ≤ GnoA.reachCount 2 vNoA := rainbowPathDegree_le hnoA_free 2 vNoA
      -- `Y_b, Y_c`: vertices reaching `u0` in the 3-partite subgraph on `{b, c, a}` (avoiding `r`)!
      let embToA : Fin 3 ↪ Fin 4 :=
        ⟨fun t => match t.val with | 0 => b | 1 => c | _ => a, by
          intro t₁ t₂ h
          fin_cases t₁ <;> fin_cases t₂ <;> simp_all [Ne.symm]⟩
      let GtoA := G.induce embToA
      have htoA_free := G.isRainbowCycleFree_induce hfree embToA
      let uToA : Fin (GtoA.size 2) := u0
      have hH3_toA : 3 ≤ GtoA.reachCount 2 uToA :=
        calc 3 = rainbowPathDegree 3 := rainbowPathDegree_three.symm
          _ ≤ GtoA.reachCount 2 uToA := rainbowPathDegree_le htoA_free 2 uToA
      -- Lift both pairs of sets into `C b` and `C c` and show they are DISJOINT!
      let Cb1 : Finset (Fin (G.size b)) := GnoA.reachSet 2 vNoA 0
      let Cc1 : Finset (Fin (G.size c)) := GnoA.reachSet 2 vNoA 1
      let Cb2 : Finset (Fin (G.size b)) := GtoA.reachSet 2 uToA 0
      let Cc2 : Finset (Fin (G.size c)) := GtoA.reachSet 2 uToA 1
      have hsum1 : 3 ≤ Cb1.card + Cc1.card := by
        unfold RainbowDigraph.reachCount at hH3_noA
        have her2 : Finset.univ.erase (2 : Fin 3) = {0, 1} := by decide
        rw [her2, Finset.sum_pair (by decide)] at hH3_noA
        exact hH3_noA
      have hsum2 : 3 ≤ Cb2.card + Cc2.card := by
        unfold RainbowDigraph.reachCount at hH3_toA
        have her2 : Finset.univ.erase (2 : Fin 3) = {0, 1} := by decide
        rw [her2, Finset.sum_pair (by decide)] at hH3_toA
        exact hH3_toA
      -- Every vertex in `Cb1` (resp. `Cc1`) lies in `C b` (resp. `C c`) AND has an incoming edge from `u0`!
      have hne_noA : ∀ idx : Fin 2, a ≠ embNoA idx.castSucc := fun idx => by
        fin_cases idx
        · exact hab
        · exact hac
      have hne_toA : ∀ idx : Fin 2, a ≠ embToA idx.castSucc := fun idx => by
        fin_cases idx
        · exact hab
        · exact hac
      let liftNoA : GnoA.Vertex → G.Vertex := fun x => ⟨embNoA x.1, x.2⟩
      let liftToA : GtoA.Vertex → G.Vertex := fun x => ⟨embToA x.1, x.2⟩
      have hlift1 : ∀ (idx : Fin 2) (w : Fin (G.size (embNoA idx.castSucc))),
          w ∈ GnoA.reachSet 2 vNoA idx.castSucc →
          w ∈ C (embNoA idx.castSucc) ∧
          G.adj (hne_noA idx) u0 w := by
        intro idx w hw
        let w' : Fin (GnoA.size idx.castSucc) := w
        have hw' : w' ∈ GnoA.reachSet 2 vNoA idx.castSucc := hw
        rw [RainbowDigraph.mem_reachSet_iff] at hw'
        obtain ⟨p, hp_pos, ⟨_, hpnodup, hpadj⟩, hp0, hplast⟩ := hw'
        have hlift_p : G.IsRainbowPath (p.map liftNoA) := by
          refine ⟨by simp; omega, ?_, ?_⟩
          · have : (p.map liftNoA).map Sigma.fst =
                (p.map Sigma.fst).map embNoA := by simp [liftNoA, List.map_map, Function.comp_def]
            rw [this]; exact hpnodup.map embNoA.injective
          · intro t ht
            simp only [List.length_map] at ht
            have h1 : (p.map liftNoA)[t]'(by simp; omega) = liftNoA (p[t]'(by omega)) := by simp
            have h2 : (p.map liftNoA)[t + 1]'(by simp; omega) = liftNoA (p[t + 1]'ht) := by simp
            rw [h1, h2]
            exact RainbowDigraph.lift_induce_adj embNoA _ _ (hpadj t ht)
        have hw_mem : w ∈ C (embNoA idx.castSucc) := by
          change w ∈ G.reachSet r v (embNoA idx.castSucc)
          rw [G.mem_reachSet_iff]
          refine ⟨p.map liftNoA, by simp; omega, hlift_p, ?_, ?_⟩
          · simp only [List.getElem_map]; rw [hp0]
          · simp only [List.length_map, List.getElem_map, hplast]; rfl
        have hne_a : a ≠ embNoA idx.castSucc := hne_noA idx
        obtain ⟨z, hz_adj⟩ := G.in_neighbor hne_a w
        have hz_mem : z ∈ C a := by
          change z ∈ G.reachSet r v a
          rw [G.mem_reachSet_iff]
          let q : List G.Vertex := ⟨a, z⟩ :: p.map liftNoA
          refine ⟨q, by simp [q], ⟨by simp [q], ?_, ?_⟩, rfl, ?_⟩
          · simp only [q, List.map_cons, List.nodup_cons]
            refine ⟨?_, hlift_p.2.1⟩
            intro hmem
            obtain ⟨y, hy, heq⟩ := List.mem_map.mp hmem
            obtain ⟨x, _, rfl⟩ := List.mem_map.mp hy
            have hx1 : x.1 = 0 ∨ x.1 = 1 ∨ x.1 = 2 := by omega
            dsimp only [liftNoA] at heq
            rcases hx1 with h0 | h1 | h2
            · rw [h0] at heq; exact hab heq.symm
            · rw [h1] at heq; exact hac heq.symm
            · rw [h2] at heq; exact har heq.symm
          · intro t ht
            cases t with
            | zero =>
              have hq1 : q[1]'(by simp [q]; omega) = liftNoA (p[0]'hp_pos) := by simp [q]
              simp only [q, List.getElem_cons_zero]
              rw [hq1, hp0]
              exact ⟨hne_a, hz_adj⟩
            | succ t =>
              simp only [q, List.length_cons] at ht
              simp only [q, List.getElem_cons_succ]
              exact hlift_p.2.2 t (by omega)
          · simp only [q, List.length_cons, Nat.add_sub_cancel, List.length_map]
            have hqlast : (⟨a, z⟩ :: p.map liftNoA)[p.length]'(by simp) =
                liftNoA (p[p.length - 1]'(Nat.sub_lt hp_pos Nat.zero_lt_one)) := by
              have h1 : (⟨a, z⟩ :: p.map liftNoA)[p.length]'(by simp) =
                  (⟨a, z⟩ :: p.map liftNoA)[(p.length - 1) + 1]'(by simp; omega) := by
                congr 1; omega
              rw [h1]; simp
            rw [hqlast, hplast]
            rfl
        have hz_eq : z = u0 := Finset.mem_singleton.mp (hx0_eq ▸ hz_mem)
        exact ⟨hw_mem, hz_eq ▸ hz_adj⟩
      -- Every vertex in `Cb2` (resp. `Cc2`) lies in `C b` (resp. `C c`), by appending `u0 → v`,
      -- AND is disjoint from `Cb1` (resp. `Cc1`), since `u0 → w ⇝ u0` would be a rainbow cycle!
      have hlift2 : ∀ (idx : Fin 2) (w : Fin (G.size (embToA idx.castSucc))),
          w ∈ GtoA.reachSet 2 uToA idx.castSucc →
          w ∈ C (embToA idx.castSucc) ∧
          ¬ G.adj (hne_toA idx) u0 w := by
        intro idx w hw
        let w' : Fin (GtoA.size idx.castSucc) := w
        have hw' : w' ∈ GtoA.reachSet 2 uToA idx.castSucc := hw
        rw [RainbowDigraph.mem_reachSet_iff] at hw'
        obtain ⟨p, hp_pos, ⟨_, hpnodup, hpadj⟩, hp0, hplast⟩ := hw'
        have hlift_p : G.IsRainbowPath (p.map liftToA) := by
          refine ⟨by simp; omega, ?_, ?_⟩
          · have : (p.map liftToA).map Sigma.fst =
                (p.map Sigma.fst).map embToA := by simp [liftToA, List.map_map, Function.comp_def]
            rw [this]; exact hpnodup.map embToA.injective
          · intro t ht
            simp only [List.length_map] at ht
            have h1 : (p.map liftToA)[t]'(by simp; omega) = liftToA (p[t]'(by omega)) := by simp
            have h2 : (p.map liftToA)[t + 1]'(by simp; omega) = liftToA (p[t + 1]'ht) := by simp
            rw [h1, h2]
            exact RainbowDigraph.lift_induce_adj embToA _ _ (hpadj t ht)
        constructor
        · change w ∈ G.reachSet r v (embToA idx.castSucc)
          rw [G.mem_reachSet_iff]
          let q : List G.Vertex := p.map liftToA ++ [⟨r, v⟩]
          refine ⟨q, by simp [q], ⟨by simp [q], ?_, ?_⟩, ?_, ?_⟩
          · simp only [q, List.map_append, List.map_singleton, List.nodup_append]
            refine ⟨hlift_p.2.1, List.nodup_singleton r, fun x hx y hy => ?_⟩
            rw [List.mem_singleton.mp hy]
            obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hx
            obtain ⟨u', _, rfl⟩ := List.mem_map.mp hz
            have hu1 : u'.1 = 0 ∨ u'.1 = 1 ∨ u'.1 = 2 := by omega
            dsimp only [liftToA]
            rcases hu1 with h0 | h1 | h2
            · rw [h0]; exact hbr
            · rw [h1]; exact hcr
            · rw [h2]; exact har
          · intro t ht
            simp only [q, List.length_append, List.length_map, List.length_singleton] at ht
            by_cases htl : t + 1 < p.length
            · have h1 : q[t]'(by simp [q]; omega) = (p.map liftToA)[t]'(by simp; omega) := by
                simp only [q]; rw [List.getElem_append_left (by simp; omega)]
              have h2 : q[t + 1]'(by simp [q]; omega) = (p.map liftToA)[t + 1]'(by simp; omega) := by
                simp only [q]; rw [List.getElem_append_left (by simp; omega)]
              rw [h1, h2]
              exact hlift_p.2.2 t (by simp; omega)
            · have hteq : t = p.length - 1 := by omega
              subst hteq
              have h1 : q[p.length - 1]'(by simp [q]) = ⟨a, u0⟩ := by
                have h1a : q[p.length - 1]'(by simp [q]) =
                    liftToA (p[p.length - 1]'(Nat.sub_lt hp_pos Nat.zero_lt_one)) := by
                  simp only [q]; rw [List.getElem_append_left (by simp; omega)]; simp
                rw [h1a, hplast]; rfl
              have h2 : q[p.length - 1 + 1]'(by simp [q]; omega) = ⟨r, v⟩ := by
                simp only [q]; rw [List.getElem_append_right (by simp; omega)]
                have : p.length - 1 + 1 - (p.map liftToA).length = 0 := by
                  simp; omega
                simp only [this, List.getElem_cons_zero]
              rw [h1, h2]
              exact ⟨har, hu0_adj⟩
          · simp only [q]; rw [List.getElem_append_left (by simp; omega), List.getElem_map, hp0]
          · simp only [q, List.length_append, List.length_map, List.length_singleton, Nat.add_sub_cancel]
            rw [List.getElem_append_right (by simp)]; simp
        · intro hadj_u0
          apply hfree
          let q : List G.Vertex := p.map liftToA
          have hq_ge2 : 2 ≤ q.length := by
            have hqlen : q.length = p.length := List.length_map _
            by_contra hlt2
            have hp1 : p.length = 1 := by omega
            have := congrArg Sigma.fst (hp0.symm.trans (by simpa [hp1] using hplast))
            fin_cases idx <;> simp at this
          refine ⟨q, hq_ge2, hlift_p.2.1, fun t ht => ?_⟩
          by_cases htl : t + 1 < q.length
          · have hmod : (t + 1) % q.length = t + 1 := Nat.mod_eq_of_lt htl
            have hq_nxt : q[(t + 1) % q.length]'(Nat.mod_lt _ (by omega)) = q[t + 1]'htl := by congr 1
            rw [hq_nxt]
            exact hlift_p.2.2 t htl
          · have hteq : t + 1 = q.length := by omega
            have hmod : (t + 1) % q.length = 0 := by rw [hteq, Nat.mod_self]
            have hqlen : q.length = p.length := List.length_map _
            have h1 : q[t]'ht = ⟨a, u0⟩ := by
              have h1a : q[t]'ht = liftToA (p[p.length - 1]'(Nat.sub_lt hp_pos Nat.zero_lt_one)) := by
                have ht_eq : t = p.length - 1 := by omega
                have hpeq : p[t]'(by omega) = p[p.length - 1]'(Nat.sub_lt hp_pos Nat.zero_lt_one) := by congr 1
                simp only [q, List.getElem_map]
                rw [hpeq]
              rw [h1a, hplast]; rfl
            have h2 : q[(t + 1) % q.length]'(Nat.mod_lt _ (by omega)) =
                ⟨embToA idx.castSucc, w⟩ := by
              have h2a : q[(t + 1) % q.length]'(Nat.mod_lt _ (by omega)) = liftToA (p[0]'hp_pos) := by
                have : q[(t + 1) % q.length]'(Nat.mod_lt _ (by omega)) = q[0]'(by omega) := by congr 1
                rw [this]; simp [q]
              rw [h2a, hp0]
            rw [h1, h2]
            exact ⟨hne_toA idx, hadj_u0⟩
      have hdisj_b : Disjoint Cb1 Cb2 := by
        rw [Finset.disjoint_left]
        intro w hw1 hw2
        exact (hlift2 0 w hw2).2 (hlift1 0 w hw1).2
      have hdisj_c : Disjoint Cc1 Cc2 := by
        rw [Finset.disjoint_left]
        intro w hw1 hw2
        exact (hlift2 1 w hw2).2 (hlift1 1 w hw1).2
      have hsub_b : Cb1 ∪ Cb2 ⊆ C b := Finset.union_subset (fun w hw => (hlift1 0 w hw).1) (fun w hw => (hlift2 0 w hw).1)
      have hsub_c : Cc1 ∪ Cc2 ⊆ C c := Finset.union_subset (fun w hw => (hlift1 1 w hw).1) (fun w hw => (hlift2 1 w hw).1)
      have hb_le : Cb1.card + Cb2.card ≤ (C b).card := by
        rw [← Finset.card_union_of_disjoint hdisj_b]; exact Finset.card_le_card hsub_b
      have hc_le : Cc1.card + Cc2.card ≤ (C c).card := by
        rw [← Finset.card_union_of_disjoint hdisj_c]; exact Finset.card_le_card hsub_c
      omega
    -- Now check sizes `(c0, c1, c2)`:
    rw [hsum_eq]
    by_cases h10 : (C i0).card = 1
    · exact hcase1 i0 i1 i2 hne0r hne1r hne2r hne01 hne02 hne12 h10
    · by_cases h11 : (C i1).card = 1
      · have := hcase1 i1 i0 i2 hne1r hne0r hne2r hne01.symm hne12 hne02 h11; omega
      · by_cases h12 : (C i2).card = 1
        · have := hcase1 i2 i0 i1 hne2r hne0r hne1r hne02.symm hne12.symm hne01 h12; omega
        · -- All three have `card ≥ 2`! If sum `< 7`, then ALL THREE equal `2`: `(2, 2, 2)`!
          by_contra hlt7
          have hc02 : (C i0).card = 2 := by omega
          have hc12 : (C i1).card = 2 := by omega
          have hc22 : (C i2).card = 2 := by omega
          -- **OUR 7-STEP ZERO-CASE-SPLIT PROOF THAT `(2, 2, 2)` IS IMPOSSIBLE!!**
          -- Step 0: Pick one direct in-neighbor `p_t ∈ C i_t` of `v` for each `t ∈ {0, 1, 2}`!
          obtain ⟨u0, hu0⟩ := G.in_neighbor hne0r v
          obtain ⟨u1, hu1⟩ := G.in_neighbor hne1r v
          obtain ⟨u2, hu2⟩ := G.in_neighbor hne2r v
          -- Because `G` has no rainbow cycle, the digraph on `{i0, i1, i2}` induced by `{u0, u1, u2}` is acyclic,
          -- hence admits a topological ordering `(a, b, c)` of `{i0, i1, i2}` where NO edge goes backwards:
          -- `¬ G.adj _ b0 a0`, `¬ G.adj _ c0 a0`, `¬ G.adj _ c0 b0`!
          have hno2 : ∀ {x y : Fin 4} (hxy : x ≠ y) (ux : Fin (G.size x)) (uy : Fin (G.size y)),
              G.adj hxy ux uy → ¬ G.adj hxy.symm uy ux := by
            intro x y hxy ux uy h1 h2
            apply hfree
            refine ⟨[⟨x, ux⟩, ⟨y, uy⟩], by simp, by simp [hxy], fun t ht => ?_⟩
            have h01 : t = 0 ∨ t = 1 := by simp at ht; omega
            rcases h01 with rfl | rfl
            · exact ⟨hxy, h1⟩
            · simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.mod_self,
                List.getElem_cons_zero, List.getElem_cons_succ]
              exact ⟨hxy.symm, h2⟩
          have hno3 : ∀ {x y z : Fin 4} (hxy : x ≠ y) (hyz : y ≠ z) (hzx : z ≠ x)
              (ux : Fin (G.size x)) (uy : Fin (G.size y)) (uz : Fin (G.size z)),
              G.adj hxy ux uy → G.adj hyz uy uz → ¬ G.adj hzx uz ux := by
            intro x y z hxy hyz hzx ux uy uz h1 h2 h3
            apply hfree
            refine ⟨[⟨x, ux⟩, ⟨y, uy⟩, ⟨z, uz⟩], by simp, by simp [hxy, hzx.symm, hyz], fun t ht => ?_⟩
            have h012 : t = 0 ∨ t = 1 ∨ t = 2 := by simp at ht; omega
            rcases h012 with rfl | rfl | rfl
            · exact ⟨hxy, h1⟩
            · exact ⟨hyz, h2⟩
            · simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.mod_self,
                List.getElem_cons_zero, List.getElem_cons_succ]
              exact ⟨hzx, h3⟩
          -- Prove the 7-step contradiction for ANY topological triple `(a, b, c)` of `{i0, i1, i2}`!
          have hkill222 : ∀ (a b c : Fin 4)
              (har : a ≠ r) (hbr : b ≠ r) (hcr : c ≠ r)
              (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
              (a0 : Fin (G.size a)) (b0 : Fin (G.size b)) (c0 : Fin (G.size c)),
              (C a).card = 2 → (C b).card = 2 → (C c).card = 2 →
              G.adj har a0 v → G.adj hbr b0 v → G.adj hcr c0 v →
              ¬ G.adj hab.symm b0 a0 → ¬ G.adj hac.symm c0 a0 → ¬ G.adj hbc.symm c0 b0 →
              False := by
            intro a b c har hbr hcr hab hac hbc a0 b0 c0 hca hcb hcc ha0v hb0v hc0v hba hca_no hcb_no
            -- Helper: `C x` of size 2 containing `x0` has a unique other element `x1 ≠ x0`!
            have hmem_dir : ∀ {x : Fin 4} (hxr : x ≠ r) (x0 : Fin (G.size x)),
                G.adj hxr x0 v → x0 ∈ C x := by
              intro x hxr x0 hx0
              rw [G.mem_reachSet_iff]
              refine ⟨[⟨x, x0⟩, ⟨r, v⟩], by simp, ⟨by simp, by simp [hxr], fun t ht => ?_⟩, rfl, rfl⟩
              have ht0 : t = 0 := by simp at ht; omega
              subst ht0
              exact ⟨hxr, hx0⟩
            have hex_other : ∀ {x : Fin 4} (x0 : Fin (G.size x)), (C x).card = 2 → x0 ∈ C x →
                ∃ x1 : Fin (G.size x), x1 ≠ x0 ∧ C x = {x0, x1} := by
              intro x x0 hcard hx0
              have her_card : ((C x).erase x0).card = 1 := by
                rw [Finset.card_erase_of_mem hx0, hcard]
              obtain ⟨x1, hx1⟩ := Finset.card_eq_one.mp her_card
              have hx1_mem : x1 ∈ (C x).erase x0 := hx1 ▸ Finset.mem_singleton_self x1
              refine ⟨x1, (Finset.mem_erase.mp hx1_mem).1, ?_⟩
              rw [← Finset.insert_erase hx0, hx1]
            obtain ⟨a1, ha1_ne, hCa⟩ := hex_other a0 hca (hmem_dir har a0 ha0v)
            obtain ⟨b1, hb1_ne, hCb⟩ := hex_other b0 hcb (hmem_dir hbr b0 hb0v)
            obtain ⟨c1, hc1_ne, hCc⟩ := hex_other c0 hcc (hmem_dir hcr c0 hc0v)
            -- Helper: if `x → y → v` (length 2) then `x ∈ C x`!
            have hmem2 : ∀ {x y : Fin 4} (hxr : x ≠ r) (hyr : y ≠ r) (hxy : x ≠ y)
                (ux : Fin (G.size x)) (uy : Fin (G.size y)),
                G.adj hxy ux uy → G.adj hyr uy v → ux ∈ C x := by
              intro x y hxr hyr hxy ux uy h1 h2
              rw [G.mem_reachSet_iff]
              exact ⟨[⟨x, ux⟩, ⟨y, uy⟩, ⟨r, v⟩], by simp,
                ⟨by simp, by simp [hxy, hxr, hyr], fun t ht => by
                  have h01 : t = 0 ∨ t = 1 := by simp at ht; omega
                  rcases h01 with rfl | rfl
                  · exact ⟨hxy, h1⟩
                  · exact ⟨hyr, h2⟩⟩, rfl, rfl⟩
            -- Helper: if `x → y → z → v` (length 3) then `x ∈ C x`!
            have hmem3 : ∀ {x y z : Fin 4} (hxr : x ≠ r) (hyr : y ≠ r) (hzr : z ≠ r)
                (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
                (ux : Fin (G.size x)) (uy : Fin (G.size y)) (uz : Fin (G.size z)),
                G.adj hxy ux uy → G.adj hyz uy uz → G.adj hzr uz v → ux ∈ C x := by
              intro x y z hxr hyr hzr hxy hxz hyz ux uy uz h1 h2 h3
              rw [G.mem_reachSet_iff]
              exact ⟨[⟨x, ux⟩, ⟨y, uy⟩, ⟨z, uz⟩, ⟨r, v⟩], by simp,
                ⟨by simp, by simp [hxy, hxz, hxr, hyz, hyr, hzr], fun t ht => by
                  have h012 : t = 0 ∨ t = 1 ∨ t = 2 := by simp at ht; omega
                  rcases h012 with rfl | rfl | rfl
                  · exact ⟨hxy, h1⟩
                  · exact ⟨hyz, h2⟩
                  · exact ⟨hzr, h3⟩⟩, rfl, rfl⟩
            -- Step 2: `b1 → a0`, `c1 → a0`, `c1 → b0`!
            have hb1_a0 : G.adj hab.symm b1 a0 := by
              obtain ⟨u, hu⟩ := G.in_neighbor hab.symm a0
              have hum := hmem2 hbr har hab.symm u a0 hu ha0v
              rw [hCb] at hum
              rcases Finset.mem_insert.mp hum with rfl | hu1
              · exact absurd hu hba
              · rwa [Finset.mem_singleton.mp hu1] at hu
            have hc1_a0 : G.adj hac.symm c1 a0 := by
              obtain ⟨u, hu⟩ := G.in_neighbor hac.symm a0
              have hum := hmem2 hcr har hac.symm u a0 hu ha0v
              rw [hCc] at hum
              rcases Finset.mem_insert.mp hum with rfl | hu1
              · exact absurd hu hca_no
              · rwa [Finset.mem_singleton.mp hu1] at hu
            have hc1_b0 : G.adj hbc.symm c1 b0 := by
              obtain ⟨u, hu⟩ := G.in_neighbor hbc.symm b0
              have hum := hmem2 hcr hbr hbc.symm u b0 hu hb0v
              rw [hCc] at hum
              rcases Finset.mem_insert.mp hum with rfl | hu1
              · exact absurd hu hcb_no
              · rwa [Finset.mem_singleton.mp hu1] at hu
            -- Step 3: `b1 → c1` (`c1 → a0 → v` avoids `b`, and `b0 → c1` would make a 2-cycle with `c1 → b0`)!
            have hb1_c1 : G.adj hbc b1 c1 := by
              obtain ⟨u, hu⟩ := G.in_neighbor hbc c1
              have hum := hmem3 hbr hcr har hbc hab.symm hac.symm u c1 a0 hu hc1_a0 ha0v
              rw [hCb] at hum
              rcases Finset.mem_insert.mp hum with hu0 | hu1
              · rw [hu0] at hu
                exact absurd hu (hno2 hbc.symm c1 b0 hc1_b0)
              · rwa [Finset.mem_singleton.mp hu1] at hu
            -- Step 4: `c0 → b1` (`b1 → a0 → v` avoids `c`, and `c1 → b1` would make a 2-cycle with `b1 → c1`)!
            have hc0_b1 : G.adj hbc.symm c0 b1 := by
              obtain ⟨u, hu⟩ := G.in_neighbor hbc.symm b1
              have hum := hmem3 hcr hbr har hbc.symm hac.symm hab.symm u b1 a0 hu hb1_a0 ha0v
              rw [hCc] at hum
              rcases Finset.mem_insert.mp hum with hu0 | hu1
              · rwa [hu0] at hu
              · rw [Finset.mem_singleton.mp hu1] at hu
                exact absurd hu (hno2 hbc b1 c1 hb1_c1)
            -- Step 5: `a1 → c1` (`c1 → b0 → v` avoids `a`, and `a0 → c1` would make a 2-cycle with `c1 → a0`)!
            have ha1_c1 : G.adj hac a1 c1 := by
              obtain ⟨u, hu⟩ := G.in_neighbor hac c1
              have hum := hmem3 har hcr hbr hac hab hbc.symm u c1 b0 hu hc1_b0 hb0v
              rw [hCa] at hum
              rcases Finset.mem_insert.mp hum with hu0 | hu1
              · rw [hu0] at hu
                exact absurd hu (hno2 hac.symm c1 a0 hc1_a0)
              · rwa [Finset.mem_singleton.mp hu1] at hu
            -- Step 6: `a1 → c0` (`c0 → v` avoids `a`, and `a0 → c0` gives rainbow 3-cycle `a0 → c0 → b1 → a0`)!
            have ha1_c0 : G.adj hac a1 c0 := by
              obtain ⟨u, hu⟩ := G.in_neighbor hac c0
              have hum := hmem2 har hcr hac u c0 hu hc0v
              rw [hCa] at hum
              rcases Finset.mem_insert.mp hum with hu0 | hu1
              · rw [hu0] at hu
                exact absurd hb1_a0 (hno3 hac hbc.symm hab.symm a0 c0 b1 hu hc0_b1)
              · rwa [Finset.mem_singleton.mp hu1] at hu
            -- Step 7: `a1 → c0 → v` avoids `b`, so `a1` needs an in-neighbor `u ∈ {b0, b1}`:
            --   `b0 → a1` gives 3-cycle `a1 → c1 → b0 → a1`, `b1 → a1` gives 3-cycle `a1 → c0 → b1 → a1`!
            obtain ⟨u, hu⟩ := G.in_neighbor hab.symm a1
            have hum := hmem3 hbr har hcr hab.symm hbc hac u a1 c0 hu ha1_c0 hc0v
            rw [hCb] at hum
            rcases Finset.mem_insert.mp hum with hu0 | hu1
            · rw [hu0] at hu
              exact hno3 hac hbc.symm hab.symm a1 c1 b0 ha1_c1 hc1_b0 hu
            · rw [Finset.mem_singleton.mp hu1] at hu
              exact hno3 hac hbc.symm hab.symm a1 c0 b1 ha1_c0 hc0_b1 hu
          -- Extract a topological order `(a, b, c)` of `(i0, i1, i2)` on `{u0, u1, u2}` (finite 3-node DAG)!
          by_cases e01 : G.adj hne01 u0 u1 <;> by_cases e10 : G.adj hne01.symm u1 u0
          · exact hno2 hne01 u0 u1 e01 e10
          · by_cases e12 : G.adj hne12 u1 u2 <;> by_cases e21 : G.adj hne12.symm u2 u1
            · exact hno2 hne12 u1 u2 e12 e21
            · by_cases e20 : G.adj hne02.symm u2 u0
              · exact hno3 hne01 hne12 hne02.symm u0 u1 u2 e01 e12 e20
              · exact hkill222 i0 i1 i2 hne0r hne1r hne2r hne01 hne02 hne12 u0 u1 u2
                  hc02 hc12 hc22 hu0 hu1 hu2 e10 e20 e21
            · by_cases e20 : G.adj hne02.symm u2 u0
              · by_cases e02 : G.adj hne02 u0 u2
                · exact hno2 hne02 u0 u2 e02 e20
                · exact hkill222 i2 i0 i1 hne2r hne0r hne1r hne02.symm hne12.symm hne01 u2 u0 u1
                    hc22 hc02 hc12 hu2 hu0 hu1 e02 e12 e10
              · exact hkill222 i0 i2 i1 hne0r hne2r hne1r hne02 hne01 hne12.symm u0 u2 u1
                  hc02 hc22 hc12 hu0 hu2 hu1 e20 e10 e12
            · by_cases e20 : G.adj hne02.symm u2 u0
              · by_cases e02 : G.adj hne02 u0 u2
                · exact hno2 hne02 u0 u2 e02 e20
                · exact hkill222 i2 i0 i1 hne2r hne0r hne1r hne02.symm hne12.symm hne01 u2 u0 u1
                    hc22 hc02 hc12 hu2 hu0 hu1 e02 e12 e10
              · exact hkill222 i0 i1 i2 hne0r hne1r hne2r hne01 hne02 hne12 u0 u1 u2
                  hc02 hc12 hc22 hu0 hu1 hu2 e10 e20 e21
          · by_cases e02 : G.adj hne02 u0 u2 <;> by_cases e20 : G.adj hne02.symm u2 u0
            · exact hno2 hne02 u0 u2 e02 e20
            · by_cases e21 : G.adj hne12.symm u2 u1
              · exact hno3 hne01.symm hne02 hne12.symm u1 u0 u2 e10 e02 e21
              · exact hkill222 i1 i0 i2 hne1r hne0r hne2r hne01.symm hne12 hne02 u1 u0 u2
                  hc12 hc02 hc22 hu1 hu0 hu2 e01 e21 e20
            · by_cases e12 : G.adj hne12 u1 u2
              · by_cases e21 : G.adj hne12.symm u2 u1
                · exact hno2 hne12 u1 u2 e12 e21
                · exact hkill222 i1 i2 i0 hne1r hne2r hne0r hne12 hne01.symm hne02.symm u1 u2 u0
                    hc12 hc22 hc02 hu1 hu2 hu0 e21 e01 e02
              · exact hkill222 i2 i1 i0 hne2r hne1r hne0r hne12.symm hne02.symm hne01.symm u2 u1 u0
                  hc22 hc12 hc02 hu2 hu1 hu0 e12 e02 e01
            · by_cases e12 : G.adj hne12 u1 u2
              · by_cases e21 : G.adj hne12.symm u2 u1
                · exact hno2 hne12 u1 u2 e12 e21
                · exact hkill222 i1 i2 i0 hne1r hne2r hne0r hne12 hne01.symm hne02.symm u1 u2 u0
                    hc12 hc22 hc02 hu1 hu2 hu0 e21 e01 e02
              · exact hkill222 i1 i0 i2 hne1r hne0r hne2r hne01.symm hne12 hne02 u1 u0 u2
                  hc12 hc02 hc22 hu1 hu0 hu2 e01 (by by_contra h; exact hkill222 i2 i1 i0 hne2r hne1r hne0r hne12.symm hne02.symm hne01.symm u2 u1 u0 hc22 hc12 hc02 hu2 hu1 hu0 e12 e02 e01) e20
          · -- Neither `0 → 1` nor `1 → 0`:
            by_cases e12 : G.adj hne12 u1 u2 <;> by_cases e21 : G.adj hne12.symm u2 u1
            · exact hno2 hne12 u1 u2 e12 e21
            · by_cases e20 : G.adj hne02.symm u2 u0
              · by_cases e02 : G.adj hne02 u0 u2
                · exact hno2 hne02 u0 u2 e02 e20
                · exact hkill222 i1 i2 i0 hne1r hne2r hne0r hne12 hne01.symm hne02.symm u1 u2 u0
                    hc12 hc22 hc02 hu1 hu2 hu0 e21 e01 e02
              · exact hkill222 i0 i1 i2 hne0r hne1r hne2r hne01 hne02 hne12 u0 u1 u2
                  hc02 hc12 hc22 hu0 hu1 hu2 e10 e20 e21
            · by_cases e02 : G.adj hne02 u0 u2
              · by_cases e20 : G.adj hne02.symm u2 u0
                · exact hno2 hne02 u0 u2 e02 e20
                · exact hkill222 i0 i2 i1 hne0r hne2r hne1r hne02 hne01 hne12.symm u0 u2 u1
                    hc02 hc22 hc12 hu0 hu2 hu1 e20 e10 e12
              · exact hkill222 i2 i0 i1 hne2r hne0r hne1r hne02.symm hne12.symm hne01 u2 u0 u1
                  hc22 hc02 hc12 hu2 hu0 hu1 e02 e12 e10
            · by_cases e20 : G.adj hne02.symm u2 u0
              · by_cases e02 : G.adj hne02 u0 u2
                · exact hno2 hne02 u0 u2 e02 e20
                · exact hkill222 i2 i0 i1 hne2r hne0r hne1r hne02.symm hne12.symm hne01 u2 u0 u1
                    hc22 hc02 hc12 hu2 hu0 hu1 e02 e12 e10
              · exact hkill222 i0 i1 i2 hne0r hne1r hne2r hne01 hne02 hne12 u0 u1 u2
                  hc02 hc12 hc22 hu0 hu1 hu2 e10 e20 e21

/-- **Pure Analytic Exact Values & Sharp Bounds for `R(1), R(2), R(3), R(4)`**:
Combining our Bipartition Inequality with `H(2) = 1, H(3) = 3, H(4) = 7` immediately yields
`R(1) = 1`, `R(2) = 2`, **`R(3) = 3`**, and **`R(4) ≤ 5`** (strictly beating Sivashankar's
`k! ≤ d^(k-1)` bounds `R(3) ≤ 4` and `R(4) ≤ 6`)! -/
theorem rainbowCycleNumber_one : rainbowCycleNumber 1 = 1 := by
  apply le_antisymm
  · by_contra hgt
    push Not at hgt
    obtain ⟨G, hsz, hfree⟩ := hasRainbowFreeGraph_rainbowCycleNumber 1 (by omega)
    have hfac := G.factorial_le_pow_of_rainbowFree (by omega) hsz hfree
    have hge2 : 2 ≤ (rainbowCycleNumber 1).factorial := by
      calc 2 = (2 : ℕ).factorial := rfl
        _ ≤ (rainbowCycleNumber 1).factorial := Nat.factorial_le (by omega)
    simp at hfac
    omega
  · exact le_rainbowCycleNumber 1 (by omega)

theorem rainbowCycleNumber_two : rainbowCycleNumber 2 = 2 := by
  apply le_antisymm
  · by_contra hgt
    push Not at hgt
    obtain ⟨G, hsz, hfree⟩ := hasRainbowFreeGraph_rainbowCycleNumber 2 (by omega)
    let emb : Fin 3 ↪ Fin (rainbowCycleNumber 2) :=
      ⟨fun i => ⟨i.val, by omega⟩, fun _ _ h => Fin.ext (by simpa using congrArg Fin.val h)⟩
    have hbip := rainbow_bipartition_uniform (d := 2) (a := 1) (b := 2) (by omega) (by omega)
      ⟨G.induce emb, fun i => hsz (emb i), G.isRainbowCycleFree_induce hfree emb⟩
    rw [rainbowPathDegree_two, rainbowPathDegree_three] at hbip
    omega
  · exact le_rainbowCycleNumber 2 (by omega)

theorem rainbowCycleNumber_three : rainbowCycleNumber 3 = 3 := by
  apply le_antisymm
  · by_contra hgt
    push Not at hgt
    obtain ⟨G, hsz, hfree⟩ := hasRainbowFreeGraph_rainbowCycleNumber 3 (by omega)
    let emb : Fin 4 ↪ Fin (rainbowCycleNumber 3) :=
      ⟨fun i => ⟨i.val, by omega⟩, fun _ _ h => Fin.ext (by simpa using congrArg Fin.val h)⟩
    have hbip := rainbow_bipartition_uniform (d := 3) (a := 1) (b := 3) (by omega) (by omega)
      ⟨G.induce emb, fun i => hsz (emb i), G.isRainbowCycleFree_induce hfree emb⟩
    rw [rainbowPathDegree_two, rainbowPathDegree_four] at hbip
    omega
  · exact le_rainbowCycleNumber 3 (by omega)

theorem rainbowCycleNumber_four_le_five : rainbowCycleNumber 4 ≤ 5 := by
  by_contra hgt
  push Not at hgt
  obtain ⟨G, hsz, hfree⟩ := hasRainbowFreeGraph_rainbowCycleNumber 4 (by omega)
  let emb : Fin 6 ↪ Fin (rainbowCycleNumber 4) :=
    ⟨fun i => ⟨i.val, by omega⟩, fun _ _ h => Fin.ext (by simpa using congrArg Fin.val h)⟩
  have hbip := rainbow_bipartition_uniform (d := 4) (a := 3) (b := 3) (by omega) (by omega)
    ⟨G.induce emb, fun i => hsz (emb i), G.isRainbowCycleFree_induce hfree emb⟩
  rw [rainbowPathDegree_four] at hbip
  omega

/-- A list `S` over `Fin m` is a *universal permutation supersequence* if every permutation
`π : Equiv.Perm (Fin m)` appears as a subsequence (`List.Sublist`) of `S`. -/
def IsUniversalPermSeq (m : ℕ) (S : List (Fin m)) : Prop :=
  ∀ π : Equiv.Perm (Fin m), (List.ofFn π).Sublist S

/-- Positions in `S : List (Fin m)` carrying color `j`. -/
private def superseqCorePos {m : ℕ} (S : List (Fin m)) (j : Fin m) : Finset (Fin S.length) :=
  Finset.univ.filter (fun a : Fin S.length => S[a.val] = j)

private lemma superseqCorePos_nonempty {m : ℕ} {S : List (Fin m)} (hS : IsUniversalPermSeq m S)
    (j : Fin m) : (superseqCorePos S j).Nonempty := by
  have hmem : j ∈ S := (hS (Equiv.refl (Fin m))).subset (List.mem_ofFn.mpr ⟨j, rfl⟩)
  obtain ⟨a, ha, hget⟩ := List.getElem_of_mem hmem
  exact ⟨⟨a, ha⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hget⟩⟩

private def superseqCoreSize {ℓ : ℕ} (S : List (Fin (ℓ - 1))) (i : Fin ℓ) : ℕ :=
  if hi : i.val < ℓ - 1 then (superseqCorePos S ⟨i.val, hi⟩).card else 1

private noncomputable def superseqECore {ℓ : ℕ} (S : List (Fin (ℓ - 1)))
    (i : Fin ℓ) (hi : i.val < ℓ - 1) :
    Fin (superseqCoreSize S i) ≃ superseqCorePos S ⟨i.val, hi⟩ :=
  (Fintype.equivFinOfCardEq (by simp [superseqCoreSize, hi])).symm

private def superseqNextSet {m : ℕ} (S : List (Fin m)) (a : Fin S.length) (j : Fin m) :
    Finset (Fin S.length) :=
  Finset.univ.filter (fun b : Fin S.length => a.val < b.val ∧ S[b.val] = j)

/-- Explicit `ℓ`-partite rainbow-cycle-free digraph built from a universal permutation supersequence
`S` over `Fin (ℓ - 1)` (`2 ≤ ℓ`): Core vertices in class `i < ℓ - 1` correspond to positions of
color `i` in `S`, class `ℓ - 1` has a single Core vertex `v`, and outside vertices form a copy of
`descentGraph ℓ`. -/
private noncomputable def superseqGraph {ℓ : ℕ} (hℓ : 2 ≤ ℓ)
    {S : List (Fin (ℓ - 1))} (hS : IsUniversalPermSeq (ℓ - 1) S) : RainbowDigraph ℓ where
  size i := superseqCoreSize S i + ℓ
  pos_size _ := by omega
  adj {i j} hij u w :=
    if hw : superseqCoreSize S j ≤ w.val then
      ∃ hu : superseqCoreSize S i ≤ u.val,
        (RainbowDigraph.descentGraph ℓ (by omega)).adj hij
          ⟨u.val - superseqCoreSize S i, by change u.val - superseqCoreSize S i < ℓ; have := u.isLt; omega⟩
          ⟨w.val - superseqCoreSize S j, by change w.val - superseqCoreSize S j < ℓ; have := w.isLt; omega⟩
    else if hj : j.val < ℓ - 1 then
      if hi : i.val < ℓ - 1 then
        if hne : (superseqNextSet S (superseqECore S j hj ⟨w.val, by omega⟩).1 ⟨i.val, hi⟩).Nonempty then
          ∃ hu : u.val < superseqCoreSize S i,
            (superseqECore S i hi ⟨u.val, hu⟩).1 =
              (superseqNextSet S (superseqECore S j hj ⟨w.val, by omega⟩).1 ⟨i.val, hi⟩).min' hne
        else
          u.val = superseqCoreSize S i
      else
        u.val = superseqCoreSize S i
    else
      have hi : i.val < ℓ - 1 := by
        have := i.isLt; have := j.isLt
        have : i.val ≠ j.val := fun h => hij (Fin.ext h)
        omega
      ∃ hu : u.val < superseqCoreSize S i,
        (superseqECore S i hi ⟨u.val, hu⟩).1 =
          (superseqCorePos S ⟨i.val, hi⟩).min' (superseqCorePos_nonempty hS ⟨i.val, hi⟩)
  in_neighbor {i j} hij w := by
    by_cases hw : superseqCoreSize S j ≤ w.val
    · obtain ⟨uO, huO⟩ := (RainbowDigraph.descentGraph ℓ (by omega)).in_neighbor hij
        ⟨w.val - superseqCoreSize S j, by change w.val - superseqCoreSize S j < ℓ; have := w.isLt; omega⟩
      have huO_lt : uO.val < ℓ := uO.isLt
      refine ⟨⟨superseqCoreSize S i + uO.val, by omega⟩, ?_⟩
      simp only [hw, ↓reduceDIte]
      refine ⟨by omega, ?_⟩
      have hsub : superseqCoreSize S i + uO.val - superseqCoreSize S i = uO.val := by omega
      simpa [hsub] using huO
    · by_cases hj : j.val < ℓ - 1
      · by_cases hi : i.val < ℓ - 1
        · by_cases hne : (superseqNextSet S (superseqECore S j hj ⟨w.val, by omega⟩).1 ⟨i.val, hi⟩).Nonempty
          · let b : Fin S.length :=
              (superseqNextSet S (superseqECore S j hj ⟨w.val, by omega⟩).1 ⟨i.val, hi⟩).min' hne
            have hb_mem : b ∈ superseqCorePos S ⟨i.val, hi⟩ := by
              have hbm := Finset.mem_filter.mp (Finset.min'_mem _ hne)
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbm.2.2⟩
            let uIdx := (superseqECore S i hi).symm ⟨b, hb_mem⟩
            refine ⟨⟨uIdx.val, by omega⟩, ?_⟩
            simp only [hw, hj, hi, hne, ↓reduceDIte]
            exact ⟨uIdx.isLt, congrArg Subtype.val ((superseqECore S i hi).apply_symm_apply ⟨b, hb_mem⟩)⟩
          · refine ⟨⟨superseqCoreSize S i, by omega⟩, ?_⟩
            simp only [hw, hj, hi, hne, ↓reduceDIte]
        · refine ⟨⟨superseqCoreSize S i, by omega⟩, ?_⟩
          simp only [hw, hj, hi, ↓reduceDIte]
      · have hi' : i.val < ℓ - 1 := by
          have := i.isLt; have := j.isLt
          have : i.val ≠ j.val := fun h => hij (Fin.ext h)
          omega
        let first := (superseqCorePos S ⟨i.val, hi'⟩).min' (superseqCorePos_nonempty hS ⟨i.val, hi'⟩)
        have hf_mem : first ∈ superseqCorePos S ⟨i.val, hi'⟩ :=
          Finset.min'_mem _ (superseqCorePos_nonempty hS _)
        let uIdx := (superseqECore S i hi').symm ⟨first, hf_mem⟩
        refine ⟨⟨uIdx.val, by omega⟩, ?_⟩
        simp only [hw, hj, ↓reduceDIte]
        exact ⟨uIdx.isLt, congrArg Subtype.val ((superseqECore S i hi').apply_symm_apply ⟨first, hf_mem⟩)⟩

private noncomputable def superseqRank {ℓ : ℕ} (hℓ : 2 ≤ ℓ)
    {S : List (Fin (ℓ - 1))} (hS : IsUniversalPermSeq (ℓ - 1) S)
    (x : (superseqGraph hℓ hS).Vertex) : ℕ :=
  if hx : x.2.val < superseqCoreSize S x.1 then
    if hi : x.1.val < ℓ - 1 then (superseqECore S x.1 hi ⟨x.2.val, hx⟩).1.val + 1 else 0
  else 0

/-- **ORIGINAL THEOREM 3 — Universal Permutation Supersequence Bridge (`H(ℓ) ≤ L(ℓ - 1)`)**:
Every universal permutation supersequence `S` over `Fin (ℓ - 1)` (`2 ≤ ℓ`) gives an explicit
`ℓ`-partite rainbow-cycle-free digraph `G` with a vertex `v` satisfying `G.reachCount r v ≤ S.length`,
hence `H(ℓ) ≤ S.length`! -/
theorem rainbowPathDegree_le_of_universalPermSeq {ℓ : ℕ} (hℓ : 2 ≤ ℓ)
    {S : List (Fin (ℓ - 1))} (hS : IsUniversalPermSeq (ℓ - 1) S) :
    rainbowPathDegree ℓ ≤ S.length := by
  classical
  let m := ℓ - 1
  let G := superseqGraph hℓ hS
  let O := RainbowDigraph.descentGraph ℓ (by omega)
  let corePos := superseqCorePos S
  let coreSize := superseqCoreSize S
  let eCore := superseqECore S
  let nextSet := superseqNextSet S
  let firstOcc : Fin m → Fin S.length := fun j =>
    (corePos j).min' (superseqCorePos_nonempty hS j)
  have hGsz : ∀ i : Fin ℓ, G.size i = coreSize i + ℓ := fun _ => rfl
  have hOsz : ∀ i : Fin ℓ, O.size i = ℓ := fun _ => rfl
  -- Assign every Core ∪ `{v}` vertex a rank in `ℕ`: `v` has rank `0`, core vertex `a` has rank `a.val + 1`!
  -- Every edge inside Core ∪ `{v}` STRICTLY DECREASES rank, and NO edge goes from Core ∪ `{v}` to `O`!
  have hno_core_to_O : ∀ {i j : Fin ℓ} (hij : i ≠ j) (u : Fin (G.size i)) (w : Fin (G.size j)),
      G.adj hij u w → coreSize j ≤ w.val → coreSize i ≤ u.val := by
    intro i j hij u w hadj hw
    dsimp only [G, superseqGraph, coreSize] at hadj hw ⊢
    simp only [hw, ↓reduceDIte] at hadj
    exact hadj.1
  have hrank_dec : ∀ {i j : Fin ℓ} (hij : i ≠ j) (u : Fin (G.size i)) (w : Fin (G.size j)),
      G.adj hij u w → (hu : u.val < coreSize i) → (hw : w.val < coreSize j) →
      superseqRank hℓ hS ⟨j, w⟩ < superseqRank hℓ hS ⟨i, u⟩ := by
    intro i j hij u w hadj hu hw
    dsimp only [coreSize] at hu hw
    unfold superseqRank
    simp only [hu, hw, ↓reduceDIte]
    dsimp only [G, superseqGraph] at hadj
    simp only [not_le.mpr hw, ↓reduceDIte] at hadj
    split_ifs at hadj with hj hi hne
    · obtain ⟨_, hu_eq⟩ := hadj
      have hmin := Finset.mem_filter.mp (Finset.min'_mem _ hne)
      simp only [hj, hi, ↓reduceDIte, hu_eq]
      exact Nat.add_lt_add_right hmin.2.1 1
    · omega
    · omega
    · have hi' : i.val < ℓ - 1 := by
        have := i.isLt; have := j.isLt
        have : i.val ≠ j.val := fun h => hij (Fin.ext h)
        omega
      simp only [hj, hi', ↓reduceDIte]
      exact Nat.succ_pos _
  -- Clean characterization lemmas for edges into `v` and into Core:
  let rCls : Fin ℓ := ⟨m, by omega⟩
  let vVert : Fin (G.size rCls) := ⟨0, by rw [hGsz]; omega⟩
  have hedge_to_v : ∀ {i : Fin ℓ} (hij : i ≠ rCls) (hi : i.val < m) (u : Fin (G.size i)),
      G.adj hij u vVert →
      ∃ hu : u.val < coreSize i, (eCore i hi ⟨u.val, hu⟩).1 = firstOcc ⟨i.val, hi⟩ := by
    intro i hij hi u hadj
    dsimp only [G, superseqGraph] at hadj
    have hlt_cs : vVert.val < superseqCoreSize S rCls := by simp [vVert, superseqCoreSize, rCls, m]
    have hnot_m : ¬ (rCls.val < ℓ - 1) := by simp [rCls, m]
    simp only [not_le.mpr hlt_cs, hnot_m, ↓reduceDIte] at hadj
    exact hadj
  have hedge_O_to_core : ∀ {i j : Fin ℓ} (hij : i ≠ j) (hi : i.val < m) (hj : j.val < m)
      (u : Fin (G.size i)) (w : Fin (G.size j)) (hw : w.val < coreSize j),
      G.adj hij u w → coreSize i ≤ u.val →
      ∀ b : Fin S.length, (eCore j hj ⟨w.val, hw⟩).1.val < b.val → S[b.val] ≠ ⟨i.val, hi⟩ := by
    intro i j hij hi hj u w hw hadj hu b hb hSb
    dsimp only [G, superseqGraph, coreSize, eCore] at hadj hw hu hb
    have hne_set : (superseqNextSet S (superseqECore S j hj ⟨w.val, hw⟩).1 ⟨i.val, hi⟩).Nonempty :=
      ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ b, hb, hSb⟩⟩
    have hi' : i.val < ℓ - 1 := hi
    have hj' : j.val < ℓ - 1 := hj
    simp only [not_le.mpr hw, hj', hi', hne_set, ↓reduceDIte] at hadj
    exact not_lt_of_ge hu hadj.1
  have hedge_core_to_core : ∀ {i j : Fin ℓ} (hij : i ≠ j) (hi : i.val < m) (hj : j.val < m)
      (u : Fin (G.size i)) (w : Fin (G.size j)) (hu : u.val < coreSize i) (hw : w.val < coreSize j)
      (hne : (nextSet (eCore j hj ⟨w.val, hw⟩).1 ⟨i.val, hi⟩).Nonempty),
      G.adj hij u w →
      (eCore i hi ⟨u.val, hu⟩).1 = (nextSet (eCore j hj ⟨w.val, hw⟩).1 ⟨i.val, hi⟩).min' hne := by
    intro i j hij hi hj u w hu hw hne hadj
    dsimp only [G, superseqGraph, coreSize, eCore, nextSet] at hadj hu hw hne ⊢
    have hi' : i.val < ℓ - 1 := hi
    have hj' : j.val < ℓ - 1 := hj
    simp only [not_le.mpr hw, hj', hi', hne, ↓reduceDIte] at hadj
    exact hadj.2
  -- Step 1: `G` is rainbow-cycle-free!
  have hfree : G.IsRainbowCycleFree := by
    rintro ⟨p, hlen, hnodup, hadj⟩
    by_cases hall_O : ∀ t (ht : t < p.length), coreSize (p[t]'ht).1 ≤ (p[t]'ht).2.val
    · -- Entire cycle lies in `O ≅ descentGraph ℓ` → contradicts `isRainbowCycleFree_descentGraph`!
      apply RainbowDigraph.isRainbowCycleFree_descentGraph ℓ (by omega)
      let q : List O.Vertex :=
        List.ofFn (fun t : Fin p.length =>
          ⟨(p[t.val]).1, ⟨(p[t.val]).2.val - coreSize (p[t.val]).1, by
            have hlt : (p[t.val]).2.val < coreSize (p[t.val]).1 + ℓ := (p[t.val]).2.isLt
            change (p[t.val]).2.val - coreSize (p[t.val]).1 < ℓ; omega⟩⟩)
      have hqlen : q.length = p.length := List.length_ofFn
      refine ⟨q, by omega, ?_, ?_⟩
      · have hmap : q.map Sigma.fst = p.map Sigma.fst := by
          apply List.ext_getElem (by simp [q])
          intro t h1 h2
          simp [q]
        rw [hmap]; exact hnodup
      · intro t ht
        have ht' : t < p.length := by omega
        obtain ⟨hne, hstep⟩ := hadj t ht'
        have hall_nxt : superseqCoreSize S (p[(t + 1) % p.length]'(Nat.mod_lt _ (by omega))).1 ≤
            (p[(t + 1) % p.length]'(Nat.mod_lt _ (by omega))).2.val :=
          hall_O ((t + 1) % p.length) (Nat.mod_lt _ (by omega))
        have hstep_O : O.adj hne
            ⟨(p[t]'ht').2.val - superseqCoreSize S (p[t]'ht').1, by
              have hlt : (p[t]'ht').2.val < coreSize (p[t]'ht').1 + ℓ := (p[t]'ht').2.isLt
              change _ < ℓ; dsimp only [coreSize] at hlt; omega⟩
            ⟨(p[(t + 1) % p.length]'(Nat.mod_lt _ (by omega))).2.val -
              superseqCoreSize S (p[(t + 1) % p.length]'(Nat.mod_lt _ (by omega))).1, by
              have hlt : (p[(t + 1) % p.length]'(Nat.mod_lt _ (by omega))).2.val <
                  coreSize (p[(t + 1) % p.length]'(Nat.mod_lt _ (by omega))).1 + ℓ :=
                (p[(t + 1) % p.length]'(Nat.mod_lt _ (by omega))).2.isLt
              change _ < ℓ; dsimp only [coreSize] at hlt; omega⟩ := by
          dsimp only [G, superseqGraph] at hstep
          split_ifs at hstep with hw' <;> first | exact hstep.2 | exact absurd hall_nxt hw'
        have hq1 : q[t]'ht = ⟨(p[t]'ht').1, ⟨(p[t]'ht').2.val - coreSize (p[t]'ht').1, by
            have hlt : (p[t]'ht').2.val < coreSize (p[t]'ht').1 + ℓ := (p[t]'ht').2.isLt
            change (p[t]'ht').2.val - coreSize (p[t]'ht').1 < ℓ; omega⟩⟩ := by
          simp [q]
        have hq2 : q[(t + 1) % q.length]'(Nat.mod_lt _ (by omega)) =
            ⟨(p[(t + 1) % p.length]'(Nat.mod_lt _ (by omega))).1,
             ⟨(p[(t + 1) % p.length]'(Nat.mod_lt _ (by omega))).2.val -
               coreSize (p[(t + 1) % p.length]'(Nat.mod_lt _ (by omega))).1, by
              have hlt : (p[(t + 1) % p.length]'(Nat.mod_lt _ (by omega))).2.val <
                  coreSize (p[(t + 1) % p.length]'(Nat.mod_lt _ (by omega))).1 + ℓ :=
                (p[(t + 1) % p.length]'(Nat.mod_lt _ (by omega))).2.isLt
              change _ < ℓ; omega⟩⟩ := by
          simp [q, hqlen]
        rw [hq1, hq2]
        exact ⟨hne, hstep_O⟩
    · -- Some vertex is in Core ∪ `{v}`; since no edge enters `O` from Core, ALL vertices lie in Core ∪ `{v}`!
      push Not at hall_O
      obtain ⟨t0, ht0, ht0_lt⟩ := hall_O
      have hall_core : ∀ t (ht : t < p.length), (p[t]'ht).2.val < coreSize (p[t]'ht).1 := by
        have hwalk_c : ∀ d, (p[(t0 + d) % p.length]'(Nat.mod_lt _ (by omega))).2.val <
            coreSize (p[(t0 + d) % p.length]'(Nat.mod_lt _ (by omega))).1 := by
          intro d
          induction d with
          | zero =>
            have hpeq : p[(t0 + 0) % p.length]'(Nat.mod_lt _ (by omega)) = p[t0]'ht0 := by
              congr 1; simp [Nat.mod_eq_of_lt ht0]
            rw [hpeq]
            exact ht0_lt
          | succ d ih =>
            by_contra hge
            push Not at hge
            obtain ⟨hne, hstep⟩ := hadj ((t0 + d) % p.length) (Nat.mod_lt _ (by omega))
            have hmod : ((t0 + d) % p.length + 1) % p.length = (t0 + (d + 1)) % p.length := by
              rw [Nat.add_mod, Nat.mod_mod_of_dvd _ dvd_rfl, ← Nat.add_mod, add_assoc]
            have hpeq : p[((t0 + d) % p.length + 1) % p.length]'(Nat.mod_lt _ (by omega)) =
                p[(t0 + (d + 1)) % p.length]'(Nat.mod_lt _ (by omega)) := by
              congr 1
            have hge' : coreSize (p[((t0 + d) % p.length + 1) % p.length]'(Nat.mod_lt _ (by omega))).1 ≤
                (p[((t0 + d) % p.length + 1) % p.length]'(Nat.mod_lt _ (by omega))).2.val := by
              rw [hpeq]; exact hge
            exact not_le_of_gt ih (hno_core_to_O hne _ _ hstep hge')
        intro t ht
        have hsum : (t0 + (t + p.length - t0)) % p.length = t := by
          have : t0 + (t + p.length - t0) = t + p.length := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt ht]
        have hpeq : p[(t0 + (t + p.length - t0)) % p.length]'(Nat.mod_lt _ (by omega)) = p[t]'ht := by
          congr 1
        have hwc := hwalk_c (t + p.length - t0)
        rw [hpeq] at hwc
        exact hwc
      -- Now ranks strictly decrease around the cycle, impossible (take minimum rank vertex)!
      obtain ⟨tMin, _, htMin⟩ := Finset.univ.exists_min_image
        (fun t : Fin p.length => superseqRank hℓ hS (p[t.val])) ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
      obtain ⟨hne, hstep⟩ := hadj tMin.val tMin.isLt
      have hdec := hrank_dec hne (p[tMin.val]).2 (p[(tMin.val + 1) % p.length]'(Nat.mod_lt _ (by omega))).2
        hstep (hall_core tMin.val tMin.isLt)
        (hall_core ((tMin.val + 1) % p.length) (Nat.mod_lt _ (by omega)))
      have hle_min := htMin ⟨(tMin.val + 1) % p.length, Nat.mod_lt _ (by omega)⟩ (Finset.mem_univ _)
      exact not_lt_of_ge hle_min hdec
  -- Step 2: Every vertex reaching `v = ⟨⟨m, _⟩, ⟨0, _⟩⟩` via a rainbow path MUST lie in Core (`u.val < coreSize i`)!
  have hreach_in_core : ∀ (i : Fin ℓ), i ≠ rCls → ∀ u ∈ G.reachSet rCls vVert i, u.val < coreSize i := by
    intro i hir u hu
    rw [G.mem_reachSet_iff] at hu
    obtain ⟨p, hp_pos, ⟨_, hpnodup, hpadj⟩, hp0, hplast⟩ := hu
    by_contra hge_O
    push Not at hge_O
    -- Since `p[p.length - 1] = ⟨rCls, vVert⟩` is in Core (`0 < 1 = coreSize rCls`) and `p[0]` is in `O`,
    -- take the LAST index `t` with `p[t]` in `O`; then `t + 1 < p.length` and `p[t + 1], ..., p[p.length - 1]` are ALL in Core!
    let Oidx : Finset (Fin p.length) :=
      Finset.univ.filter (fun t : Fin p.length => coreSize (p[t.val]).1 ≤ (p[t.val]).2.val)
    have hO_ne : Oidx.Nonempty := ⟨⟨0, hp_pos⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      have hp0' : p[(⟨0, hp_pos⟩ : Fin p.length).val] = ⟨i, u⟩ := hp0
      rw [hp0']; exact hge_O⟩⟩
    let tLast := Oidx.max' hO_ne
    have htLast_O : coreSize (p[tLast.val]).1 ≤ (p[tLast.val]).2.val :=
      (Finset.mem_filter.mp (Finset.max'_mem _ hO_ne)).2
    have htLast_lt : tLast.val + 1 < p.length := by
      by_contra hnot
      have heq : tLast.val = p.length - 1 := by have := tLast.isLt; omega
      have hpeq : p[tLast.val] = ⟨rCls, vVert⟩ := by
        have : p[tLast.val] = p[p.length - 1]'(Nat.sub_lt hp_pos Nat.zero_lt_one) := by congr 1
        exact this.trans hplast
      have hlast_O := htLast_O
      rw [hpeq] at hlast_O
      simp [vVert, coreSize, superseqCoreSize, rCls, m] at hlast_O
    have hall_after_core : ∀ k (hk : tLast.val < k) (hkl : k < p.length),
        (p[k]'hkl).2.val < coreSize (p[k]'hkl).1 := by
      intro k hk hkl
      by_contra hge
      push Not at hge
      have hk_mem : (⟨k, hkl⟩ : Fin p.length) ∈ Oidx :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hge⟩
      have hle := Finset.le_max' Oidx ⟨k, hkl⟩ hk_mem
      have : k ≤ tLast.val := hle
      omega
    have hcls_lt_m : ∀ k (hkl : k < p.length - 1), (p[k]'(by omega)).1.val < m := by
      intro k hkl
      have hinj := (List.nodup_iff_injective_getElem).mp hpnodup
      have hne : (p[k]'(by omega)).1 ≠ rCls := fun h => by
        have := hinj (a₁ := ⟨k, by simp; omega⟩) (a₂ := ⟨p.length - 1, by simp; omega⟩) (by simp [hplast, h])
        have := congrArg Fin.val this; dsimp only at this; omega
      have hlt := (p[k]'(by omega)).1.isLt
      have : (p[k]'(by omega)).1.val ≠ m := fun h => hne (Fin.ext h)
      omega
    -- Because `p[tLast]` is in `O` (`coreSize ≤ val`), the edge `p[tLast] → p[tLast + 1]` CANNOT go to `v`!
    have ht1_lt_last : tLast.val + 1 < p.length - 1 := by
      by_contra hge
      have heq : tLast.val + 1 = p.length - 1 := by omega
      obtain ⟨hne, hstep⟩ := hpadj tLast.val htLast_lt
      have hlast_eq : p[tLast.val + 1]'htLast_lt = ⟨rCls, vVert⟩ := by simpa [heq] using hplast
      have haux : ∀ (w : G.Vertex) (hne' : (p[tLast.val]).1 ≠ w.1),
          G.adj hne' (p[tLast.val]).2 w.2 → w = ⟨rCls, vVert⟩ → False := by
        intro w hne' hst hw
        subst hw
        exact not_lt_of_ge htLast_O (hedge_to_v hne' (hcls_lt_m tLast.val (by omega)) _ hst).1
      exact haux (p[tLast.val + 1]'htLast_lt) hne hstep hlast_eq
    let j0 : Fin m := ⟨(p[tLast.val]).1.val, hcls_lt_m tLast.val (by omega)⟩
    let aPos : ∀ k (hk1 : tLast.val < k) (hk2 : k < p.length - 1), Fin S.length := fun k hk1 hk2 =>
      (eCore (p[k]'(by omega)).1 (hcls_lt_m k hk2) ⟨(p[k]'(by omega)).2.val, hall_after_core k hk1 (by omega)⟩).1
    have hno_next : ∀ b : Fin S.length, (aPos (tLast.val + 1) (by omega) ht1_lt_last).val < b.val →
        S[b.val] ≠ j0 := by
      intro b hb
      obtain ⟨hne, hstep⟩ := hpadj tLast.val htLast_lt
      exact hedge_O_to_core hne (hcls_lt_m tLast.val (by omega)) (hcls_lt_m (tLast.val + 1) ht1_lt_last)
        (p[tLast.val]).2 (p[tLast.val + 1]'htLast_lt).2 (hall_after_core (tLast.val + 1) (by omega) htLast_lt)
        hstep htLast_O b hb
    -- Collect the distinct colors of the suffix in REVERSE order:
    let len := p.length - 1 - tLast.val
    have hlen_ge2 : 2 ≤ len := by omega
    let revCol : Fin len → Fin m := fun s =>
      ⟨(p[p.length - 2 - s.val]'(by omega)).1.val, hcls_lt_m (p.length - 2 - s.val) (by omega)⟩
    have hrev_inj : Function.Injective revCol := by
      intro s₁ s₂ hs
      have hval := congrArg Fin.val hs
      dsimp only [revCol] at hval
      have hinj := (List.nodup_iff_injective_getElem).mp hpnodup
      have hfeq := hinj (a₁ := ⟨p.length - 2 - s₁.val, by simp; omega⟩)
        (a₂ := ⟨p.length - 2 - s₂.val, by simp; omega⟩)
        (by simp only [List.getElem_map]; exact Fin.ext hval)
      have := congrArg Fin.val hfeq; dsimp only at this
      exact Fin.ext (by omega)
    -- Extend the injection `revCol : Fin len → Fin m` to a permutation `π : Equiv.Perm (Fin m)`
    -- whose first `len` values are `revCol 0, ..., revCol (len - 1)`!
    have hlen_le_m : len ≤ m := by
      have := Fintype.card_le_of_injective revCol hrev_inj
      simpa using this
    let imgSet : Finset (Fin m) := Finset.univ.image revCol
    have himg_card : imgSet.card = len := by
      rw [Finset.card_image_of_injective _ hrev_inj, Finset.card_univ, Fintype.card_fin]
    have hcompl_card : (Finset.univ \ imgSet).card = m - len := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, himg_card]
    let eCompl : Fin (m - len) ≃ (Finset.univ \ imgSet : Finset (Fin m)) :=
      (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hcompl_card])).symm
    let πFun : Fin m → Fin m := fun s =>
      if hs : s.val < len then revCol ⟨s.val, hs⟩ else (eCompl ⟨s.val - len, by omega⟩).1
    have hπ_inj : Function.Injective πFun := by
      intro s₁ s₂ h
      dsimp only [πFun] at h
      split_ifs at h with h1 h2 h2
      · exact Fin.ext (by have := congrArg Fin.val (hrev_inj h); dsimp only at this; omega)
      · have hm1 : revCol ⟨s₁.val, h1⟩ ∈ imgSet := Finset.mem_image_of_mem revCol (Finset.mem_univ _)
        have hm2 := (Finset.mem_sdiff.mp (eCompl ⟨s₂.val - len, by omega⟩).2).2
        exact absurd (h ▸ hm1) hm2
      · have hm2 : revCol ⟨s₂.val, h2⟩ ∈ imgSet := Finset.mem_image_of_mem revCol (Finset.mem_univ _)
        have hm1 := (Finset.mem_sdiff.mp (eCompl ⟨s₁.val - len, by omega⟩).2).2
        exact absurd (h.symm ▸ hm2) hm1
      · have := congrArg Fin.val (eCompl.injective (Subtype.ext h)); dsimp only at this
        exact Fin.ext (by omega)
    let π : Equiv.Perm (Fin m) := Equiv.ofBijective πFun ((Fintype.bijective_iff_injective_and_card πFun).mpr ⟨hπ_inj, rfl⟩)
    -- Since `(List.ofFn π).Sublist S`, extract strictly increasing indices `idx : Fin m → Fin S.length` with `S[idx s] = π s`!
    have hsub := hS π
    -- Convert `Sublist` into a strictly monotone embedding `idx : Fin m → Fin S.length`!
    have hex_idx : ∀ {l₁ l₂ : List (Fin m)}, l₁.Sublist l₂ →
        ∃ f : Fin l₁.length → Fin l₂.length, StrictMono f ∧ ∀ s : Fin l₁.length, l₂[(f s).val] = l₁[s.val] := by
      intro l₁ l₂ hsub'
      induction hsub' with
      | slnil => exact ⟨fun s => Fin.elim0 s, fun s => Fin.elim0 s, fun s => Fin.elim0 s⟩
      | cons a _ ih =>
        obtain ⟨f, hfm, hfeq⟩ := ih
        refine ⟨fun s => (f s).succ, fun s₁ s₂ h => Fin.succ_lt_succ_iff.mpr (hfm h), fun s => ?_⟩
        simpa using hfeq s
      | cons_cons a _ ih =>
        obtain ⟨f, hfm, hfeq⟩ := ih
        refine ⟨fun s => Fin.cases 0 (fun s' => (f s').succ) s, ?_, ?_⟩
        · intro s₁ s₂ h
          revert h
          refine Fin.cases ?_ (fun s₁' => ?_) s₁ <;> refine Fin.cases ?_ (fun s₂' => ?_) s₂ <;> intro h
          · exact absurd h (lt_irrefl _)
          · exact Fin.succ_pos _
          · exact absurd h (not_lt.mpr (Fin.zero_le _))
          · exact Fin.succ_lt_succ_iff.mpr (hfm (Fin.succ_lt_succ_iff.mp h))
        · intro s
          refine Fin.cases rfl (fun s' => by simpa using hfeq s') s
    obtain ⟨idx, hidx_mono, hidx_eq⟩ := hex_idx hsub
    -- By induction on `s < len - 1`, prove `aPos (p.length - 2 - s) ≤ idx s`!
    have hdom : ∀ s (hs : s < len - 1),
        (aPos (p.length - 2 - s) (by omega) (by omega)).val ≤ (idx ⟨s, by simp; omega⟩).val := by
      intro s
      induction s with
      | zero =>
        intro hs
        -- `p[p.length - 2] → p[p.length - 1] = v`, so `aPos (p.length - 2) = firstOcc (revCol 0)`!
        obtain ⟨hne, hstep⟩ := hpadj (p.length - 2) (by omega)
        have hlast_eq : p[p.length - 2 + 1]'(by omega) = ⟨rCls, vVert⟩ := by
          have : p.length - 2 + 1 = p.length - 1 := by omega
          simpa [this] using hplast
        have ha_eq : aPos (p.length - 2) (by omega) (by omega) = firstOcc (revCol ⟨0, by omega⟩) := by
          have haux : ∀ (w : G.Vertex) (hne' : (p[p.length - 2]'(by omega)).1 ≠ w.1),
              G.adj hne' (p[p.length - 2]'(by omega)).2 w.2 → w = ⟨rCls, vVert⟩ →
              aPos (p.length - 2) (by omega) (by omega) = firstOcc (revCol ⟨0, by omega⟩) := by
            intro w hne' hst hw
            subst hw
            exact (hedge_to_v hne' (hcls_lt_m (p.length - 2) (by omega)) _ hst).2
          exact haux (p[p.length - 2 + 1]'(by omega)) hne hstep hlast_eq
        simp only [Nat.sub_zero]
        rw [ha_eq]
        have hmem_idx0 : idx ⟨0, by simp; omega⟩ ∈ corePos (revCol ⟨0, by omega⟩) := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          have h0 := hidx_eq ⟨0, by simp; omega⟩
          simp only [List.getElem_ofFn] at h0
          simpa [π, πFun, show (0 : ℕ) < len by omega] using h0
        exact Finset.min'_le _ _ hmem_idx0
      | succ s ih =>
        intro hs
        have hprev := ih (by omega)
        -- Edge `p[p.length - 2 - (s + 1)] → p[p.length - 2 - s]` is a `nextSet` edge!
        obtain ⟨hne, hstep⟩ := hpadj (p.length - 2 - (s + 1)) (by omega)
        have hidx_next : p.length - 2 - (s + 1) + 1 = p.length - 2 - s := by omega
        -- Check that `idx (s + 1)` lies in `nextSet (aPos (p.length - 2 - s)) (revCol (s + 1))`!
        have hlt_idx : (idx ⟨s, by simp; omega⟩).val < (idx ⟨s + 1, by simp; omega⟩).val :=
          hidx_mono (show (⟨s, by simp; omega⟩ : Fin (List.ofFn π).length) < ⟨s + 1, by simp; omega⟩ from Nat.lt_succ_self s)
        have hS_idx : S[(idx ⟨s + 1, by simp; omega⟩).val] = revCol ⟨s + 1, by omega⟩ := by
          have h1 := hidx_eq ⟨s + 1, by simp; omega⟩
          simp only [List.getElem_ofFn] at h1
          simpa [π, πFun, show s + 1 < len by omega] using h1
        have hmem_nxt : idx ⟨s + 1, by simp; omega⟩ ∈
            nextSet (aPos (p.length - 2 - s) (by omega) (by omega)) (revCol ⟨s + 1, by omega⟩) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_le_of_lt hprev hlt_idx, hS_idx⟩
        have hne_nxt : (nextSet (aPos (p.length - 2 - s) (by omega) (by omega)) (revCol ⟨s + 1, by omega⟩)).Nonempty :=
          ⟨_, hmem_nxt⟩
        have ha_eq : aPos (p.length - 2 - (s + 1)) (by omega) (by omega) =
            (nextSet (aPos (p.length - 2 - s) (by omega) (by omega)) (revCol ⟨s + 1, by omega⟩)).min' hne_nxt := by
          have haux : ∀ (k : ℕ) (hk : k < p.length) (hk1 : tLast.val < k) (hk2 : k < p.length - 1)
              (hne' : (p[p.length - 2 - (s + 1)]'(by omega)).1 ≠ (p[k]'hk).1)
              (hne_s : (nextSet (aPos k hk1 hk2) (revCol ⟨s + 1, by omega⟩)).Nonempty),
              G.adj hne' (p[p.length - 2 - (s + 1)]'(by omega)).2 (p[k]'hk).2 →
              aPos (p.length - 2 - (s + 1)) (by omega) (by omega) =
                (nextSet (aPos k hk1 hk2) (revCol ⟨s + 1, by omega⟩)).min' hne_s := by
            intro k hk hk1 hk2 hne' hne_s hst
            exact hedge_core_to_core hne' (hcls_lt_m (p.length - 2 - (s + 1)) (by omega)) (hcls_lt_m k hk2)
              _ _ (hall_after_core (p.length - 2 - (s + 1)) (by omega) (by omega)) (hall_after_core k hk1 hk)
              hne_s hst
          have hstep' : ∃ hne' : (p[p.length - 2 - (s + 1)]'(by omega)).1 ≠ (p[p.length - 2 - s]'(by omega)).1,
              G.adj hne' (p[p.length - 2 - (s + 1)]'(by omega)).2 (p[p.length - 2 - s]'(by omega)).2 := by
            have hp_eq : p[p.length - 2 - (s + 1) + 1]'(by omega) = p[p.length - 2 - s]'(by omega) := by
              congr 1
            have htrans : ∀ (x y : G.Vertex), x = y →
                (∃ hne' : (p[p.length - 2 - (s + 1)]'(by omega)).1 ≠ x.1,
                  G.adj hne' (p[p.length - 2 - (s + 1)]'(by omega)).2 x.2) →
                (∃ hne' : (p[p.length - 2 - (s + 1)]'(by omega)).1 ≠ y.1,
                  G.adj hne' (p[p.length - 2 - (s + 1)]'(by omega)).2 y.2) := by
              rintro x _ rfl h; exact h
            exact htrans _ _ hp_eq ⟨hne, hstep⟩
          obtain ⟨hne', hst'⟩ := hstep'
          exact haux (p.length - 2 - s) (by omega) (by omega) (by omega) hne' hne_nxt hst'
        rw [ha_eq]
        exact Finset.min'_le _ _ hmem_nxt
    -- At `s = len - 2`: `p.length - 2 - (len - 2) = tLast + 1`, so `aPos (tLast + 1) ≤ idx (len - 2) < idx (len - 1)`!
    -- And `S[idx (len - 1)] = revCol (len - 1) = j0`, contradicting `hno_next`!
    have hlast_dom := hdom (len - 2) (by omega)
    have hidx_eq1 : p.length - 2 - (len - 2) = tLast.val + 1 := by omega
    have hlt_last : (idx ⟨len - 2, by simp; omega⟩).val < (idx ⟨len - 1, by simp; omega⟩).val :=
      hidx_mono (show (⟨len - 2, by simp; omega⟩ : Fin (List.ofFn π).length) < ⟨len - 1, by simp; omega⟩ by
        change len - 2 < len - 1; omega)
    have hS_last : S[(idx ⟨len - 1, by simp; omega⟩).val] = j0 := by
      have h1 := hidx_eq ⟨len - 1, by simp; omega⟩
      simp only [List.getElem_ofFn] at h1
      have hrev_last : revCol ⟨len - 1, by omega⟩ = j0 := by
        apply Fin.ext
        dsimp only [revCol, j0]
        have : p.length - 2 - (len - 1) = tLast.val := by omega
        simp [this]
      simpa [π, πFun, show len - 1 < len by omega, hrev_last] using h1
    have hlt_a1 : (aPos (tLast.val + 1) (by omega) ht1_lt_last).val < (idx ⟨len - 1, by simp; omega⟩).val := by
      have h1 : (aPos (p.length - 2 - (len - 2)) (by omega) (by omega)).val =
          (aPos (tLast.val + 1) (by omega) ht1_lt_last).val := by
        congr 1; simp only [hidx_eq1]
      omega
    exact hno_next (idx ⟨len - 1, by simp; omega⟩) hlt_a1 hS_last
  -- Step 3: Count total Core vertices across classes `i ≠ rCls` = `∑_{j : Fin m} (corePos j).card = S.length`!
  have hbound : G.reachCount rCls vVert ≤ S.length := by
    unfold RainbowDigraph.reachCount
    have hle_core : ∑ i ∈ Finset.univ.erase rCls, (G.reachSet rCls vVert i).card ≤
        ∑ i ∈ Finset.univ.erase rCls, coreSize i := by
      apply Finset.sum_le_sum
      intro i hi
      have hir : i ≠ rCls := (Finset.mem_erase.mp hi).1
      have hcard_lt : (G.reachSet rCls vVert i).card ≤ (Finset.univ.filter (fun u : Fin (G.size i) => u.val < coreSize i)).card :=
        Finset.card_le_card (fun u hu => Finset.mem_filter.mpr ⟨Finset.mem_univ u, hreach_in_core i hir u hu⟩)
      have hfilt_eq : (Finset.univ.filter (fun u : Fin (G.size i) => u.val < coreSize i)).card = coreSize i := by
        calc (Finset.univ.filter (fun u : Fin (G.size i) => u.val < coreSize i)).card
            = (Finset.univ : Finset (Fin (coreSize i))).card := by
              symm
              refine Finset.card_bij
                (fun u _ => ⟨u.val, by have := u.isLt; rw [hGsz]; omega⟩)
                (fun u _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.isLt⟩)
                (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
                (fun w hw => ⟨⟨w.val, (Finset.mem_filter.mp hw).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
          _ = coreSize i := by simp
      omega
    have hsum_core : ∑ i ∈ Finset.univ.erase rCls, coreSize i = S.length := by
      have hbij : ∑ i ∈ Finset.univ.erase rCls, coreSize i = ∑ j : Fin m, (corePos j).card := by
        symm
        refine Finset.sum_nbij (fun j : Fin m => (⟨j.val, by omega⟩ : Fin ℓ))
          (fun j _ => Finset.mem_erase.mpr ⟨fun h => by have := congrArg Fin.val h; dsimp only [rCls] at this; omega, Finset.mem_univ _⟩)
          (fun j₁ _ j₂ _ h => Fin.ext (by simpa using congrArg Fin.val h))
          (fun i hi => by
            have hir : i ≠ rCls := (Finset.mem_erase.mp hi).1
            have hlt : i.val < m := by have := i.isLt; have : i.val ≠ m := fun h => hir (Fin.ext h); omega
            exact ⟨⟨i.val, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
          (fun j _ => by
            have hjlt : j.val < ℓ - 1 := j.isLt
            simp [coreSize, superseqCoreSize, corePos, hjlt])
      rw [hbij]
      have hfib := Finset.card_eq_sum_card_fiberwise (f := fun a : Fin S.length => S[a.val])
        (s := Finset.univ) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)
      rw [Finset.card_univ, Fintype.card_fin] at hfib
      exact hfib.symm
    omega
  exact le_trans (rainbowPathDegree_le hfree rCls vVert) hbound

/-- Explicit Koutas–Hu (1975) universal permutation supersequence of length `m^2 - 2 * m + 4`
over `Fin m` (for `3 ≤ m`): cyclic sequence `C[k] = 1 + (k % (m - 1))` of length
`L = (m - 1) * (m - 2) + 2`, with symbol `0` inserted before indices `0` and
`(m - 1) + t * (m - 2)` for `t = 0 .. m - 2`. -/
def koutasHuSeq (m : ℕ) (hm : 3 ≤ m) : List (Fin m) :=
  let q := m - 1
  let L := q * (q - 1) + 2
  let ins : ℕ → Bool := fun k =>
    k == 0 || (q ≤ k && (k - q) % (q - 1) == 0 && (k - q) / (q - 1) < q)
  (List.range L).flatMap (fun k =>
    let sym : Fin m := ⟨1 + k % q, by have := Nat.mod_lt k (by omega : 0 < q); omega⟩
    if ins k then [⟨0, by omega⟩, sym] else [sym])

lemma koutasHuSeq_length (m : ℕ) (hm : 3 ≤ m) :
    (koutasHuSeq m hm).length = m * m - 2 * m + 4 := by
  let q := m - 1
  let L := q * (q - 1) + 2
  let ins : ℕ → Bool := fun k =>
    k == 0 || (q ≤ k && (k - q) % (q - 1) == 0 && (k - q) / (q - 1) < q)
  have hlen_flat : (koutasHuSeq m hm).length =
      ∑ k ∈ Finset.range L, (if ins k then 2 else 1) := by
    have hsum_range : ∀ (n : ℕ) (g : ℕ → ℕ), ((List.range n).map g).sum = ∑ k ∈ Finset.range n, g k := by
      intro n g
      induction n with
      | zero => simp
      | succ n ihn => rw [List.range_succ, List.map_append, List.sum_append, Finset.sum_range_succ, ihn]; simp
    unfold koutasHuSeq
    rw [List.length_flatMap, hsum_range]
    apply Finset.sum_congr rfl
    intro k _
    split_ifs <;> simp
  have hsplit : ∑ k ∈ Finset.range L, (if ins k then 2 else 1) =
      L + ((Finset.range L).filter (fun k => ins k = true)).card := by
    have h1 : ∀ k ∈ Finset.range L, (if ins k then (2 : ℕ) else 1) = 1 + if ins k = true then 1 else 0 := by
      intro k _; cases ins k <;> simp
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
      smul_eq_mul, mul_one, Finset.sum_boole, Nat.cast_id]
  -- Exact count of `ins k = true` in `Finset.range L`: it is `m` (namely `0` and `q + t * (q - 1)` for `t < q`)!
  have hcard_ins : ((Finset.range L).filter (fun k => ins k = true)).card = m := by
    let posFn : Fin m → ℕ := fun t => if t.val = 0 then 0 else q + (t.val - 1) * (q - 1)
    rw [← Fintype.card_fin m, ← Finset.card_univ]
    symm
    refine Finset.card_bij (fun t _ => posFn t) ?_ ?_ ?_
    · intro t _
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, ?_⟩
      · dsimp only [posFn]
        split_ifs with h0
        · omega
        · have ht1 : t.val - 1 ≤ q - 1 := by omega
          have hmul : (t.val - 1) * (q - 1) ≤ (q - 1) * (q - 1) := Nat.mul_le_mul_right _ ht1
          have hq : q + (q - 1) * (q - 1) = q * (q - 1) + 1 := by
            have : q = (q - 1) + 1 := by omega
            nlinarith
          omega
      · dsimp only [posFn, ins]
        split_ifs with h0
        · simp
        · have hsub : q + (t.val - 1) * (q - 1) - q = (t.val - 1) * (q - 1) := by omega
          have hq1_pos : 0 < q - 1 := by omega
          have hmod : ((t.val - 1) * (q - 1)) % (q - 1) = 0 := Nat.mul_mod_left _ _
          have hdiv : ((t.val - 1) * (q - 1)) / (q - 1) = t.val - 1 := Nat.mul_div_cancel _ hq1_pos
          simp [hsub, hmod, hdiv, show t.val - 1 < q by omega, show q ≤ q + (t.val - 1) * (q - 1) by omega]
    · intro t₁ _ t₂ _ heq
      dsimp only [posFn] at heq
      apply Fin.ext
      split_ifs at heq with h1 h2 h2
      · omega
      · omega
      · omega
      · have hmul : (t₁.val - 1) * (q - 1) = (t₂.val - 1) * (q - 1) := by omega
        have := Nat.eq_of_mul_eq_mul_right (by omega : 0 < q - 1) hmul
        omega
    · intro k hk
      obtain ⟨hk_lt, hk_ins⟩ := Finset.mem_filter.mp hk
      rw [Finset.mem_range] at hk_lt
      dsimp only [ins] at hk_ins
      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hk_ins
      rcases hk_ins with rfl | ⟨⟨hqk, hmod⟩, hdiv⟩
      · exact ⟨⟨0, by omega⟩, Finset.mem_univ _, by simp [posFn]⟩
      · let t := (k - q) / (q - 1)
        have hdm := Nat.div_add_mod (k - q) (q - 1)
        rw [hmod, add_zero, mul_comm] at hdm
        refine ⟨⟨t + 1, by omega⟩, Finset.mem_univ _, ?_⟩
        dsimp only [posFn]
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
        dsimp only [t]
        omega
  rw [hlen_flat, hsplit, hcard_ins]
  dsimp only [L, q]
  have hm2 : 2 * m ≤ m * m := by nlinarith
  have h1 : (m - 1) * (m - 2) + 2 + m = m * m - 2 * m + 4 := by
    zify [hm, hm2, show 1 ≤ m by omega, show 2 ≤ m by omega]
    ring
  exact h1

/-- Helper: after matching an element `prev` at index `k0` (`1 + k0 % (m - 1) = prev.val`),
any duplicate-free list `xs` of nonzero elements not containing `prev` embeds into
`(List.range' (k0 + 1) (hi - (k0 + 1))).flatMap f` whenever `k0 + xs.length * (m - 2) < hi`. -/
private lemma sublist_cyclic_after_prev {m : ℕ} (hm : 3 ≤ m) (f : ℕ → List (Fin m))
    (hmem : ∀ k, (⟨1 + k % (m - 1), by have := Nat.mod_lt k (by omega : 0 < m - 1); omega⟩ : Fin m) ∈ f k)
    (hi : ℕ) :
    ∀ (xs : List (Fin m)) (k0 : ℕ) (prev : Fin m),
      1 + k0 % (m - 1) = prev.val →
      (∀ x ∈ xs, 0 < x.val) →
      xs.Nodup →
      prev ∉ xs →
      (xs.length = 0 ∨ k0 + xs.length * (m - 2) < hi) →
      xs.Sublist ((List.range' (k0 + 1) (hi - (k0 + 1))).flatMap f) := by
  let q := m - 1
  have hex_match : ∀ (s : ℕ) (x : Fin m), 0 < x.val →
      ∃ k : ℕ, s ≤ k ∧ k ≤ s + (q - 1) ∧ 1 + k % q = x.val := by
    intro s x hx
    let r := (x.val - 1 + q - s % q) % q
    refine ⟨s + r, by omega, ?_, ?_⟩
    · have hr : r < q := Nat.mod_lt _ (by omega)
      omega
    · have hs : s % q < q := Nat.mod_lt s (by omega)
      have hx1 : x.val - 1 < q := by omega
      have hmod : (s + r) % q = x.val - 1 := by
        dsimp only [r]
        have heq : s % q + (x.val - 1 + q - s % q) = (x.val - 1) + q := by omega
        calc (s + (x.val - 1 + q - s % q) % q) % q
            = (s % q + ((x.val - 1 + q - s % q) % q) % q) % q := Nat.add_mod _ _ _
          _ = (s % q + (x.val - 1 + q - s % q) % q) % q := by rw [Nat.mod_mod]
          _ = ((s % q) % q + (x.val - 1 + q - s % q) % q) % q := by rw [Nat.mod_mod]
          _ = (s % q + (x.val - 1 + q - s % q)) % q := (Nat.add_mod _ _ _).symm
          _ = ((x.val - 1) + q) % q := by rw [heq]
          _ = x.val - 1 := by rw [Nat.add_mod_right, Nat.mod_eq_of_lt hx1]
      rw [hmod]; omega
  intro xs
  induction xs with
  | nil =>
    intro _ _ _ _ _ _ _
    exact List.nil_sublist _
  | cons y rest ih =>
    intro k0 prev hprev_eq hxs_nz hxs_nodup hprev_not hfit
    have hy_pos : 0 < y.val := hxs_nz y (List.mem_cons.mpr (Or.inl rfl))
    have hy_ne_prev : y ≠ prev := fun h => hprev_not (h ▸ List.mem_cons.mpr (Or.inl rfl))
    have hfit_lt : k0 + (rest.length + 1) * (q - 1) < hi := by
      rcases hfit with h0 | hlt
      · simp at h0
      · have hmq : q - 1 = m - 2 := by omega
        rw [hmq]; simpa using hlt
    obtain ⟨k1, hge1, hle1, heq1⟩ := hex_match (k0 + 1) y hy_pos
    have hne_kq : k1 ≠ k0 + q := by
      intro hkq
      rw [hkq, Nat.add_mod_right] at heq1
      exact hy_ne_prev (Fin.ext (heq1.symm.trans hprev_eq))
    have hk1_le : k1 ≤ k0 + (q - 1) := by omega
    have hk1_lt_hi : k1 < hi := by
      have : (rest.length + 1) * (q - 1) = rest.length * (q - 1) + (q - 1) := Nat.add_one_mul _ _
      omega
    have hsplit_range : List.range' (k0 + 1) (hi - (k0 + 1)) =
        List.range' (k0 + 1) (k1 - (k0 + 1)) ++ (k1 :: List.range' (k1 + 1) (hi - (k1 + 1))) := by
      have h1 : hi - (k0 + 1) = (k1 - (k0 + 1)) + (hi - k1) := by omega
      have h2 : k0 + 1 + (k1 - (k0 + 1)) = k1 := by omega
      have h3 : hi - k1 = (hi - (k1 + 1)) + 1 := by omega
      rw [h1, ← List.range'_append, one_mul, h2, h3, List.range'_succ]
    rw [hsplit_range, List.flatMap_append, List.flatMap_cons]
    refine List.Sublist.trans ?_ (List.sublist_append_right _ _)
    have hy_in_fk1 : y ∈ f k1 := by
      have hsym : (⟨1 + k1 % q, by have := Nat.mod_lt k1 (by omega : 0 < q); omega⟩ : Fin m) = y :=
        Fin.ext heq1
      rw [← hsym]
      exact hmem k1
    have hy_sub : [y].Sublist (f k1) := List.singleton_sublist.mpr hy_in_fk1
    have hrest_sub : rest.Sublist ((List.range' (k1 + 1) (hi - (k1 + 1))).flatMap f) := by
      refine ih k1 y heq1
        (fun x hx => hxs_nz x (List.mem_cons_of_mem _ hx))
        (List.nodup_cons.mp hxs_nodup).2
        (List.nodup_cons.mp hxs_nodup).1
        (Or.inr ?_)
      have hmq : m - 2 = q - 1 := by omega
      have hmul : (rest.length + 1) * (q - 1) = rest.length * (q - 1) + (q - 1) := Nat.add_one_mul _ _
      rw [hmq]
      omega
    simpa using List.Sublist.append hy_sub hrest_sub

/-- Helper: any duplicate-free list `xs` of nonzero elements embeds into
`(List.range' lo (hi - lo)).flatMap f` whenever `xs = []` or
`lo + (m - 2) + (xs.length - 1) * (m - 2) < hi`. -/
private lemma sublist_cyclic_range {m : ℕ} (hm : 3 ≤ m) (f : ℕ → List (Fin m))
    (hmem : ∀ k, (⟨1 + k % (m - 1), by have := Nat.mod_lt k (by omega : 0 < m - 1); omega⟩ : Fin m) ∈ f k)
    (lo hi : ℕ) (xs : List (Fin m))
    (hxs_nz : ∀ x ∈ xs, 0 < x.val) (hxs_nodup : xs.Nodup)
    (hfit : xs.length = 0 ∨ lo + (m - 2) + (xs.length - 1) * (m - 2) < hi) :
    xs.Sublist ((List.range' lo (hi - lo)).flatMap f) := by
  let q := m - 1
  cases xs with
  | nil => exact List.nil_sublist _
  | cons x rest =>
    have hx_pos : 0 < x.val := hxs_nz x (List.mem_cons.mpr (Or.inl rfl))
    have hfit_lt : lo + (q - 1) + rest.length * (q - 1) < hi := by
      rcases hfit with h0 | hlt
      · simp at h0
      · have hmq : q - 1 = m - 2 := by omega
        rw [hmq]; simpa using hlt
    let r := (x.val - 1 + q - lo % q) % q
    let k := lo + r
    have hr : r < q := Nat.mod_lt _ (by omega)
    have hk_le : k ≤ lo + (q - 1) := by omega
    have hk_lt_hi : k < hi := by omega
    have hk_eq : 1 + k % q = x.val := by
      have hlo : lo % q < q := Nat.mod_lt lo (by omega)
      have hx1 : x.val - 1 < q := by omega
      have hmod : (lo + r) % q = x.val - 1 := by
        dsimp only [r]
        have heq : lo % q + (x.val - 1 + q - lo % q) = (x.val - 1) + q := by omega
        calc (lo + (x.val - 1 + q - lo % q) % q) % q
            = (lo % q + ((x.val - 1 + q - lo % q) % q) % q) % q := Nat.add_mod _ _ _
          _ = (lo % q + (x.val - 1 + q - lo % q) % q) % q := by rw [Nat.mod_mod]
          _ = ((lo % q) % q + (x.val - 1 + q - lo % q) % q) % q := by rw [Nat.mod_mod]
          _ = (lo % q + (x.val - 1 + q - lo % q)) % q := (Nat.add_mod _ _ _).symm
          _ = ((x.val - 1) + q) % q := by rw [heq]
          _ = x.val - 1 := by rw [Nat.add_mod_right, Nat.mod_eq_of_lt hx1]
      dsimp only [k]
      rw [hmod]; omega
    have hsplit_range : List.range' lo (hi - lo) =
        List.range' lo (k - lo) ++ (k :: List.range' (k + 1) (hi - (k + 1))) := by
      have h1 : hi - lo = (k - lo) + (hi - k) := by omega
      have h2 : lo + (k - lo) = k := by omega
      have h3 : hi - k = (hi - (k + 1)) + 1 := by omega
      rw [h1, ← List.range'_append, one_mul, h2, h3, List.range'_succ]
    rw [hsplit_range, List.flatMap_append, List.flatMap_cons]
    refine List.Sublist.trans ?_ (List.sublist_append_right _ _)
    have hx_in_fk : x ∈ f k := by
      have hsym : (⟨1 + k % q, by have := Nat.mod_lt k (by omega : 0 < q); omega⟩ : Fin m) = x :=
        Fin.ext hk_eq
      rw [← hsym]
      exact hmem k
    have hx_sub : [x].Sublist (f k) := List.singleton_sublist.mpr hx_in_fk
    have hrest_sub : rest.Sublist ((List.range' (k + 1) (hi - (k + 1))).flatMap f) := by
      refine sublist_cyclic_after_prev hm f hmem hi rest k x hk_eq
        (fun y hy => hxs_nz y (List.mem_cons_of_mem _ hy))
        (List.nodup_cons.mp hxs_nodup).2
        (List.nodup_cons.mp hxs_nodup).1
        (Or.inr ?_)
      have hmq : m - 2 = q - 1 := by omega
      rw [hmq]
      omega
    simpa using List.Sublist.append hx_sub hrest_sub

/-- **Koutas–Hu (1975) Universal Permutation Supersequence Theorem**:
For every `m ≥ 3`, `koutasHuSeq m hm` (of length `m^2 - 2 * m + 4`) contains every permutation
of `Fin m` as a subsequence! -/
theorem isUniversalPermSeq_koutasHuSeq (m : ℕ) (hm : 3 ≤ m) :
    IsUniversalPermSeq m (koutasHuSeq m hm) := by
  intro π
  let q := m - 1
  let L := q * (q - 1) + 2
  let ins : ℕ → Bool := fun k =>
    k == 0 || (q ≤ k && (k - q) % (q - 1) == 0 && (k - q) / (q - 1) < q)
  let sym : ℕ → Fin m := fun k =>
    ⟨1 + k % q, by have := Nat.mod_lt k (by omega : 0 < q); omega⟩
  let f : ℕ → List (Fin m) := fun k => if ins k then [⟨0, by omega⟩, sym k] else [sym k]
  let f' : ℕ → List (Fin m) := fun k => [sym k]
  have hf_mem : ∀ k, sym k ∈ f k := fun k => by dsimp only [f]; split_ifs <;> simp
  have hf'_mem : ∀ k, sym k ∈ f' k := fun k => by simp [f']
  -- Let `r` be the position of `0` in `List.ofFn π`!
  let z0 : Fin m := ⟨0, by omega⟩
  let rFin : Fin m := π.symm z0
  let r : ℕ := rFin.val
  have hr_le_q : r ≤ q := by have := rFin.isLt; omega
  have hπ_r : π rFin = z0 := π.apply_symm_apply z0
  -- Split `List.ofFn π = left ++ [z0] ++ right`!
  let full : List (Fin m) := List.ofFn π
  let left : List (Fin m) := full.take r
  let right : List (Fin m) := full.drop (r + 1)
  have hfull_len : full.length = m := List.length_ofFn
  have hfull_nodup : full.Nodup := by
    rw [List.nodup_iff_injective_getElem]
    intro ⟨i, hi⟩ ⟨j, hj⟩ heq
    simp only [full, List.getElem_ofFn] at heq
    have := π.injective heq
    exact Fin.ext (by simpa using congrArg Fin.val this)
  have hfull_split : full = left ++ (z0 :: right) := by
    have h1 := (List.take_append_drop r full).symm
    have hdrop : full.drop r = z0 :: right := by
      have hlt : r < full.length := by rw [hfull_len]; exact rFin.isLt
      rw [List.drop_eq_getElem_cons hlt]
      congr 1
      simp only [full, List.getElem_ofFn]
      exact hπ_r
    rw [hdrop] at h1
    exact h1
  have hleft_len : left.length = r := by
    simp [left, hfull_len, Nat.min_eq_left (by omega : r ≤ m)]
  have hright_len : right.length = q - r := by
    simp [right, hfull_len]; omega
  have hleft_nodup : left.Nodup := by
    have hnd := hfull_nodup
    rw [hfull_split] at hnd
    exact (List.nodup_append.mp hnd).1
  have hright_nodup : right.Nodup := by
    have hnd := hfull_nodup
    rw [hfull_split] at hnd
    exact (List.nodup_cons.mp (List.nodup_append.mp hnd).2.1).2
  have hleft_nz : ∀ x ∈ left, 0 < x.val := by
    intro x hx
    have hnd := hfull_nodup
    rw [hfull_split] at hnd
    have hne : x ≠ z0 := fun h =>
      (List.nodup_append.mp hnd).2.2 x hx z0 (List.mem_cons_self ..) h
    have : x.val ≠ 0 := fun h => hne (Fin.ext h)
    omega
  have hright_nz : ∀ x ∈ right, 0 < x.val := by
    intro x hx
    have hnd := hfull_nodup
    rw [hfull_split] at hnd
    have hne : x ≠ z0 := fun h =>
      (List.nodup_cons.mp (List.nodup_append.mp hnd).2.1).1 (h ▸ hx)
    have : x.val ≠ 0 := fun h => hne (Fin.ext h)
    omega
  -- Choose the `0`-insertion index `p = if r = 0 then 0 else q + (r - 1) * (q - 1)`!
  let p : ℕ := if r = 0 then 0 else q + (r - 1) * (q - 1)
  have hp_lt_L : p < L := by
    dsimp only [p, L]
    split_ifs with h0
    · omega
    · have hr1 : r - 1 ≤ q - 1 := by omega
      have hmul : (r - 1) * (q - 1) ≤ (q - 1) * (q - 1) := Nat.mul_le_mul_right _ hr1
      have hq_id : q + (q - 1) * (q - 1) = q * (q - 1) + 1 := by
        have : q = (q - 1) + 1 := by omega
        nlinarith
      omega
  have hp_ins : ins p = true := by
    dsimp only [p, ins]
    split_ifs with h0
    · simp
    · have hsub : q + (r - 1) * (q - 1) - q = (r - 1) * (q - 1) := by omega
      have hq1_pos : 0 < q - 1 := by omega
      have hmod : ((r - 1) * (q - 1)) % (q - 1) = 0 := Nat.mul_mod_left _ _
      have hdiv : ((r - 1) * (q - 1)) / (q - 1) = r - 1 := Nat.mul_div_cancel _ hq1_pos
      simp [hsub, hmod, hdiv, show r - 1 < q by omega, show q ≤ q + (r - 1) * (q - 1) by omega]
  -- Split `List.range L = List.range' 0 p ++ (p :: List.range' (p + 1) (L - (p + 1)))`!
  have hrange_split : List.range L =
      List.range' 0 p ++ (p :: List.range' (p + 1) (L - (p + 1))) := by
    rw [List.range_eq_range']
    have h1 : L = p + (L - p) := by omega
    have h2 : 0 + p = p := zero_add p
    have h3 : L - p = (L - (p + 1)) + 1 := by omega
    conv_lhs => rw [h1]
    rw [← List.range'_append, one_mul, h2, h3, List.range'_succ]
  change full.Sublist ((List.range L).flatMap f)
  rw [hfull_split, hrange_split, List.flatMap_append, List.flatMap_cons]
  have hfp : f p = z0 :: [sym p] := by simp [f, hp_ins, z0]
  rw [hfp]
  -- Match `left` in `(List.range' 0 p).flatMap f`!
  have hleft_sub : left.Sublist ((List.range' 0 p).flatMap f) := by
    have hfit : left.length = 0 ∨ 0 + (m - 2) + (left.length - 1) * (m - 2) < p := by
      by_cases hr0 : r = 0
      · left; omega
      · right
        have hp_eq : p = q + (r - 1) * (q - 1) := by simp [p, hr0]
        have : m - 2 = q - 1 := by omega
        rw [hleft_len, hp_eq, this]
        omega
    simpa using sublist_cyclic_range hm f hf_mem 0 p left hleft_nz hleft_nodup hfit
  -- Match `right` in `[sym p] ++ (List.range' (p + 1) (L - (p + 1))).flatMap f`!
  have hright_sub : right.Sublist ([sym p] ++ (List.range' (p + 1) (L - (p + 1))).flatMap f) := by
    have hsub_f' : ((List.range' p (L - p)).flatMap f').Sublist
        ([sym p] ++ (List.range' (p + 1) (L - (p + 1))).flatMap f) := by
      have h3 : L - p = (L - (p + 1)) + 1 := by omega
      rw [h3, List.range'_succ, List.flatMap_cons]
      refine List.Sublist.append (List.Sublist.refl [sym p]) ?_
      -- Every `f' k = [sym k]` is a sublist of `f k`!
      have hmono : ∀ (l : List ℕ), (l.flatMap f').Sublist (l.flatMap f) := by
        intro l
        induction l with
        | nil => exact List.Sublist.refl []
        | cons a tl ihl =>
          simp only [List.flatMap_cons]
          exact List.Sublist.append (List.singleton_sublist.mpr (hf_mem a)) ihl
      exact hmono _
    refine List.Sublist.trans ?_ hsub_f'
    have hfit : right.length = 0 ∨ p + (m - 2) + (right.length - 1) * (m - 2) < L := by
      by_cases hrq : r = q
      · left; omega
      · right
        have hm2 : m - 2 = q - 1 := by omega
        rw [hright_len, hm2]
        by_cases hr0 : r = 0
        · have hp0 : p = 0 := by simp [p, hr0]
          rw [hp0, hr0, Nat.sub_zero]
          dsimp only [L]
          have : 0 + (q - 1) + (q - 1) * (q - 1) = q * (q - 1) := by
            have : q = (q - 1) + 1 := by omega
            nlinarith
          omega
        · have hp_eq : p = q + (r - 1) * (q - 1) := by simp [p, hr0]
          rw [hp_eq]
          dsimp only [L]
          have hsum : q + (r - 1) * (q - 1) + (q - 1) + (q - r - 1) * (q - 1) =
              q * (q - 1) + 1 := by
            zify [show 1 ≤ r by omega, show r ≤ q by omega, show 1 ≤ q by omega,
              show 1 ≤ q - r by omega]
            ring
          omega
    exact sublist_cyclic_range hm f' hf'_mem p L right hright_nz hright_nodup hfit
  -- Combine `left`, `z0`, and `right`!
  have hcons_sub : (z0 :: right).Sublist ((z0 :: [sym p]) ++ (List.range' (p + 1) (L - (p + 1))).flatMap f) := by
    rw [List.cons_append]
    exact List.Sublist.cons_cons z0 hright_sub
  exact List.Sublist.append hleft_sub hcons_sub

/-- **Original Breakthrough Theorem — Improved Quadratic Upper Bound on Rainbow Path Degree `H(ℓ)`**:
For every `ℓ ≥ 4`,
  `H(ℓ) ≤ ℓ^2 - 4 * ℓ + 7`.
This strictly improves the previously best published general upper bound
`(ℓ - 1) * (ℓ - 2) + 1 = ℓ^2 - 3 * ℓ + 3` (Chashm Jahan et al. IJCAI 2023; Sivashankar July 2026)
for EVERY `ℓ ≥ 5` (saving `ℓ - 4` on every level: `H(5) ≤ 12 < 13`, `H(6) ≤ 19 < 21`, ...)! -/
theorem rainbowPathDegree_le_quad_improved (ℓ : ℕ) (hℓ : 4 ≤ ℓ) :
    rainbowPathDegree ℓ ≤ ℓ * ℓ - 4 * ℓ + 7 := by
  have hm : 3 ≤ ℓ - 1 := by omega
  have h1 := rainbowPathDegree_le_of_universalPermSeq (ℓ := ℓ) (by omega)
    (isUniversalPermSeq_koutasHuSeq (ℓ - 1) hm)
  rw [koutasHuSeq_length (ℓ - 1) hm] at h1
  have h2 : (ℓ - 1) * (ℓ - 1) - 2 * (ℓ - 1) + 4 = ℓ * ℓ - 4 * ℓ + 7 := by
    have h4l : 4 * ℓ ≤ ℓ * ℓ := by nlinarith
    have h2l : 2 * (ℓ - 1) ≤ (ℓ - 1) * (ℓ - 1) := by nlinarith
    zify [show 1 ≤ ℓ by omega, h4l, h2l]
    ring
  omega

/-- Explicit small-case corollary: `H(5) ≤ 12` (strictly beating the prior `13` bound)! -/
theorem rainbowPathDegree_five_le_twelve : rainbowPathDegree 5 ≤ 12 := by
  simpa using rainbowPathDegree_le_quad_improved 5 (by omega)

end RainbowBreakthroughs

/-! ## Section 7: Sublinear Charity via Rainbow Cycle Number (CGMMM 2021 + Sivashankar 2026) -/

section SublinearCharity

variable {ι γ : Type*}

/-- `α`-minimally-envied subset (`α`-MES) of `insert g (A.bundle s)`:
some agent strictly `α`-envies `T`, and no agent strictly `α`-envies any proper subset of `T`. -/
private def IsAlphaMES [DecidableEq γ] (u : ι → Finset γ → ℝ) (α : ℝ)
    (A : PartialAlloc ι γ) (s : ι) (g : γ) (T : Finset γ) : Prop :=
  T ⊆ insert g (A.bundle s) ∧
  (∃ x, u x (A.bundle x) < α * u x T) ∧
  ∀ y, ∀ T' ⊂ T, α * u y T' ≤ u y (A.bundle y)

/-- A single step in an `α`-PI closed walk: either an envy edge (`good = none`) or an `α`-champion
edge (`good = some g`) taking an `α`-MES `bundle ⊆ insert g (A.bundle dst)`. -/
private structure AlphaPIStep (ι γ : Type*) where
  src : ι
  dst : ι
  good : Option γ
  bundle : Finset γ

private def AlphaPIStep.Valid [Fintype ι] [Fintype γ] [DecidableEq γ]
    (u : ι → Finset γ → ℝ) (α : ℝ) (A : PartialAlloc ι γ) (e : AlphaPIStep ι γ) : Prop :=
  match e.good with
  | none => Envies u A e.src e.dst ∧ e.bundle = A.bundle e.dst
  | some g => g ∈ A.pool ∧ IsAlphaMES u α A e.dst g e.bundle ∧
      u e.src (A.bundle e.src) < α * u e.src e.bundle

/-- Strong induction on walk length: any nonempty closed walk of valid `α`-PI steps with pairwise
distinct pool goods contains a simple (`Nodup`) closed subwalk of valid `α`-PI steps with pairwise
distinct pool goods. -/
private lemma exists_simple_alphaPICycle_of_walk [Fintype ι] [Fintype γ] [DecidableEq γ]
    {u : ι → Finset γ → ℝ} {α : ℝ} {A : PartialAlloc ι γ}
    (es : List (AlphaPIStep ι γ)) (hlen : 0 < es.length)
    (hvalid : ∀ k (hk : k < es.length), (es[k]'hk).Valid u α A)
    (hchain : ∀ k (hk : k < es.length),
      (es[k]'hk).dst = (es[(k + 1) % es.length]'(Nat.mod_lt _ hlen)).src)
    (hgoods : ∀ k₁ k₂ (h1 : k₁ < es.length) (h2 : k₂ < es.length) (g : γ),
      (es[k₁]'h1).good = some g → (es[k₂]'h2).good = some g → k₁ = k₂) :
      ∃ cs : List (AlphaPIStep ι γ),
        ∃ hpos : 0 < cs.length,
        (cs.map (·.src)).Nodup ∧
        (∀ k (hk : k < cs.length), (cs[k]'hk).Valid u α A) ∧
        (∀ k (hk : k < cs.length),
          (cs[k]'hk).dst = (cs[(k + 1) % cs.length]'(Nat.mod_lt _ hpos)).src) ∧
        (∀ k₁ k₂ (h1 : k₁ < cs.length) (h2 : k₂ < cs.length) (g : γ),
          (cs[k₁]'h1).good = some g → (cs[k₂]'h2).good = some g → k₁ = k₂) := by
  classical
  -- Induct on `n = es.length`.
  suffices h : ∀ n (es : List (AlphaPIStep ι γ)), es.length = n → ∀ hpos_es : 0 < es.length,
      (∀ k (hk : k < es.length), (es[k]'hk).Valid u α A) →
      (∀ k (hk : k < es.length),
        (es[k]'hk).dst = (es[(k + 1) % es.length]'(Nat.mod_lt _ hpos_es)).src) →
      (∀ k₁ k₂ (h1 : k₁ < es.length) (h2 : k₂ < es.length) (g : γ),
        (es[k₁]'h1).good = some g → (es[k₂]'h2).good = some g → k₁ = k₂) →
      ∃ cs : List (AlphaPIStep ι γ),
        ∃ hpos : 0 < cs.length,
        (cs.map (·.src)).Nodup ∧
        (∀ k (hk : k < cs.length), (cs[k]'hk).Valid u α A) ∧
        (∀ k (hk : k < cs.length),
          (cs[k]'hk).dst = (cs[(k + 1) % cs.length]'(Nat.mod_lt _ hpos)).src) ∧
        (∀ k₁ k₂ (h1 : k₁ < cs.length) (h2 : k₂ < cs.length) (g : γ),
          (cs[k₁]'h1).good = some g → (cs[k₂]'h2).good = some g → k₁ = k₂) by
    exact h es.length es rfl hlen hvalid hchain hgoods
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro es hlen_eq hlen hvalid hchain hgoods
    by_cases hnd : (es.map (·.src)).Nodup
    · exact ⟨es, hlen, hnd, hvalid, hchain, hgoods⟩
    · -- Find `i < j < es.length` with `es[i].src = es[j].src`.
      have hnot_inj : ¬ Function.Injective (fun k : Fin es.length => es[k.val].src) := by
        intro hinj
        apply hnd
        rw [List.nodup_iff_injective_getElem]
        intro a b hab
        have hlen_m : (es.map (·.src)).length = es.length := List.length_map _
        have ha : a.val < es.length := by omega
        have hb : b.val < es.length := by omega
        have hfeq := hinj (a₁ := ⟨a.val, ha⟩) (a₂ := ⟨b.val, hb⟩) (by simpa using hab)
        exact Fin.ext (by simpa using congrArg Fin.val hfeq)
      simp only [Function.Injective] at hnot_inj
      push Not at hnot_inj
      obtain ⟨a, b, hab_eq, hab_ne⟩ := hnot_inj
      have hne_val : a.val ≠ b.val := fun h => hab_ne (Fin.ext h)
      obtain ⟨i, j, hij, hj_lt, heq_ij⟩ : ∃ i j : ℕ, ∃ _hij : i < j, ∃ hj_lt : j < es.length,
          (es[i]'(by omega)).src = (es[j]'hj_lt).src := by
        rcases lt_or_gt_of_ne hne_val with hlt | hgt
        · exact ⟨a.val, b.val, hlt, b.isLt, hab_eq⟩
        · exact ⟨b.val, a.val, hgt, a.isLt, hab_eq.symm⟩
      -- Take slice `es' = (es.drop i).take (j - i)` of length `j - i` (`0 < j - i < es.length`).
      let es' : List (AlphaPIStep ι γ) := (es.drop i).take (j - i)
      have hes'_len : es'.length = j - i := by
        simp only [es', List.length_take, List.length_drop]
        omega
      have hes'_pos : 0 < es'.length := by omega
      have hes'_get : ∀ k (hk : k < es'.length),
          es'[k]'hk = es[i + k]'(by omega) := by
        intro k hk
        simp only [es', List.getElem_take, List.getElem_drop]
      refine ih (j - i) (by omega) es' hes'_len hes'_pos ?_ ?_ ?_
      · intro k hk
        rw [hes'_get k hk]
        exact hvalid (i + k) (by omega)
      · intro k hk
        rw [hes'_get k hk, hes'_get ((k + 1) % es'.length) (Nat.mod_lt _ hes'_pos)]
        by_cases hk1 : k + 1 < es'.length
        · have hmod : (k + 1) % es'.length = k + 1 := Nat.mod_eq_of_lt hk1
          have hch := hchain (i + k) (by omega)
          have hmod2 : (i + k + 1) % es.length = i + k + 1 := Nat.mod_eq_of_lt (by omega)
          have h1 : es[(i + k + 1) % es.length]'(Nat.mod_lt _ hlen) =
              es[i + (k + 1) % es'.length]'(by omega) := by congr 1; omega
          exact hch.trans (congrArg AlphaPIStep.src h1)
        · have hkeq : k + 1 = es'.length := by omega
          have hmod : (k + 1) % es'.length = 0 := by rw [hkeq, Nat.mod_self]
          have hch := hchain (i + k) (by omega)
          have hmod2 : (i + k + 1) % es.length = j := by
            rw [Nat.mod_eq_of_lt (by omega)]; omega
          have h1 : es[(i + k + 1) % es.length]'(Nat.mod_lt _ hlen) = es[j]'hj_lt := by
            congr 1
          have h2 : es[i + (k + 1) % es'.length]'(by omega) = es[i]'(by omega) := by
            congr 1; omega
          rw [h1] at hch
          rw [h2]
          exact hch.trans heq_ij.symm
      · intro k₁ k₂ h1 h2 g hg1 hg2
        rw [hes'_get k₁ h1] at hg1
        rw [hes'_get k₂ h2] at hg2
        have := hgoods (i + k₁) (i + k₂) (by omega) (by omega) g hg1 hg2
        omega

/-- Executing a simple `α`-PI cycle strictly increases social welfare while preserving
`IsAlphaEFX0 (bundleVal v) α`. -/
private lemma exists_welfare_improve_of_simple_alphaPICycle
    [Fintype ι] [DecidableEq ι] [Fintype γ] [DecidableEq γ]
    {v : ι → γ → ℝ} (hv : NonnegVal v) {α : ℝ} (hα1 : α ≤ 1)
    {A : PartialAlloc ι γ} (hA : IsAlphaEFX0 (bundleVal v) α A)
    (cs : List (AlphaPIStep ι γ)) (hpos : 0 < cs.length)
    (hnodup : (cs.map (·.src)).Nodup)
    (hvalid : ∀ k (hk : k < cs.length), (cs[k]'hk).Valid (bundleVal v) α A)
    (hchain : ∀ k (hk : k < cs.length),
      (cs[k]'hk).dst = (cs[(k + 1) % cs.length]'(Nat.mod_lt _ hpos)).src)
    (hgoods : ∀ k₁ k₂ (h1 : k₁ < cs.length) (h2 : k₂ < cs.length) (g : γ),
      (cs[k₁]'h1).good = some g → (cs[k₂]'h2).good = some g → k₁ = k₂) :
    ∃ B : PartialAlloc ι γ,
      IsAlphaEFX0 (bundleVal v) α B ∧
      socialWelfare (bundleVal v) A < socialWelfare (bundleVal v) B := by
  classical
  let u := bundleVal v
  let verts : List ι := cs.map (·.src)
  have hvlen : verts.length = cs.length := List.length_map _
  let idxOf : (i : ι) → i ∈ verts → Fin cs.length := fun i hi =>
    ⟨verts.idxOf i, by rw [← hvlen]; exact List.idxOf_lt_length_of_mem hi⟩
  have hsrc_idxOf : ∀ i (hi : i ∈ verts), cs[(idxOf i hi).val].src = i := fun i hi => by
    have hget : verts[(idxOf i hi).val]'(by rw [hvlen]; exact (idxOf i hi).isLt) = i :=
      List.getElem_idxOf (List.idxOf_lt_length_of_mem hi)
    simpa [verts] using hget
  have hdst_mem : ∀ k : Fin cs.length, cs[k.val].dst ∈ verts := fun k => by
    rw [hchain k.val k.isLt]
    exact List.mem_map.mpr ⟨cs[(k.val + 1) % cs.length]'(Nat.mod_lt _ hpos),
      List.getElem_mem _, rfl⟩
  have hdst_inj : ∀ k₁ k₂ : Fin cs.length, cs[k₁.val].dst = cs[k₂.val].dst → k₁ = k₂ := by
    intro k₁ k₂ heq
    rw [hchain k₁.val k₁.isLt, hchain k₂.val k₂.isLt] at heq
    have hinj := List.nodup_iff_injective_getElem.mp hnodup
    have hfeq := hinj (a₁ := ⟨(k₁.val + 1) % cs.length, by rw [hvlen]; exact Nat.mod_lt _ hpos⟩)
      (a₂ := ⟨(k₂.val + 1) % cs.length, by rw [hvlen]; exact Nat.mod_lt _ hpos⟩)
      (by simpa [verts] using heq)
    have hmod : (k₁.val + 1) % cs.length = (k₂.val + 1) % cs.length := congrArg Fin.val hfeq
    apply Fin.ext
    have h1 := k₁.isLt; have h2 := k₂.isLt
    by_cases ha : k₁.val + 1 < cs.length <;> by_cases hb : k₂.val + 1 < cs.length
    · rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hmod; omega
    · have : k₂.val + 1 = cs.length := by omega
      rw [Nat.mod_eq_of_lt ha, this, Nat.mod_self] at hmod; omega
    · have : k₁.val + 1 = cs.length := by omega
      rw [this, Nat.mod_self, Nat.mod_eq_of_lt hb] at hmod; omega
    · omega
  let newB : ι → Finset γ := fun i =>
    if hi : i ∈ verts then cs[(idxOf i hi).val].bundle else A.bundle i
  have hsub : ∀ k : Fin cs.length,
      match cs[k.val].good with
      | none => cs[k.val].bundle ⊆ A.bundle cs[k.val].dst
      | some g => g ∈ A.pool ∧ cs[k.val].bundle ⊆ insert g (A.bundle cs[k.val].dst) := by
    intro k
    have hv' := hvalid k.val k.isLt
    unfold AlphaPIStep.Valid at hv'
    cases hg : cs[k.val].good with
    | none => rw [hg] at hv'; rw [hv'.2]
    | some g => rw [hg] at hv'; exact ⟨hv'.1, hv'.2.1.1⟩
  have hdisj : Pairwise (fun i j => Disjoint (newB i) (newB j)) := by
    intro i j hij
    rw [Finset.disjoint_left]
    intro x hxi hxj
    dsimp only [newB] at hxi hxj
    by_cases hi : i ∈ verts <;> by_cases hj : j ∈ verts
    · simp only [hi, hj, ↓reduceDIte] at hxi hxj
      have hkne : idxOf i hi ≠ idxOf j hj := fun h => by
        apply hij
        rw [← hsrc_idxOf i hi, ← hsrc_idxOf j hj, h]
      have hdst_ne : cs[(idxOf i hi).val].dst ≠ cs[(idxOf j hj).val].dst :=
        fun h => hkne (hdst_inj _ _ h)
      have hsi := hsub (idxOf i hi)
      have hsj := hsub (idxOf j hj)
      cases hgi : cs[(idxOf i hi).val].good with
      | none =>
        rw [hgi] at hsi
        cases hgj : cs[(idxOf j hj).val].good with
        | none =>
          rw [hgj] at hsj
          exact Finset.disjoint_left.mp (A.pairwise_disjoint hdst_ne) (hsi hxi) (hsj hxj)
        | some gj =>
          rw [hgj] at hsj
          rcases Finset.mem_insert.mp (hsj.2 hxj) with rfl | hxj'
          · exact A.not_mem_bundle_of_mem_pool hsj.1 _ (hsi hxi)
          · exact Finset.disjoint_left.mp (A.pairwise_disjoint hdst_ne) (hsi hxi) hxj'
      | some gi =>
        rw [hgi] at hsi
        rcases Finset.mem_insert.mp (hsi.2 hxi) with rfl | hxi'
        · cases hgj : cs[(idxOf j hj).val].good with
          | none =>
            rw [hgj] at hsj
            exact A.not_mem_bundle_of_mem_pool hsi.1 _ (hsj hxj)
          | some gj =>
            rw [hgj] at hsj
            rcases Finset.mem_insert.mp (hsj.2 hxj) with heq | hxj'
            · exact hkne (Fin.ext (hgoods _ _ (idxOf i hi).isLt (idxOf j hj).isLt _ hgi (heq ▸ hgj)))
            · exact A.not_mem_bundle_of_mem_pool hsi.1 _ hxj'
        · cases hgj : cs[(idxOf j hj).val].good with
          | none =>
            rw [hgj] at hsj
            exact Finset.disjoint_left.mp (A.pairwise_disjoint hdst_ne) hxi' (hsj hxj)
          | some gj =>
            rw [hgj] at hsj
            rcases Finset.mem_insert.mp (hsj.2 hxj) with rfl | hxj'
            · exact A.not_mem_bundle_of_mem_pool hsj.1 _ hxi'
            · exact Finset.disjoint_left.mp (A.pairwise_disjoint hdst_ne) hxi' hxj'
    · simp only [hi, hj, ↓reduceDIte] at hxi hxj
      have hne_dst : cs[(idxOf i hi).val].dst ≠ j := fun h => hj (h ▸ hdst_mem (idxOf i hi))
      have hsi := hsub (idxOf i hi)
      cases hgi : cs[(idxOf i hi).val].good with
      | none =>
        rw [hgi] at hsi
        exact Finset.disjoint_left.mp (A.pairwise_disjoint hne_dst) (hsi hxi) hxj
      | some gi =>
        rw [hgi] at hsi
        rcases Finset.mem_insert.mp (hsi.2 hxi) with rfl | hxi'
        · exact A.not_mem_bundle_of_mem_pool hsi.1 j hxj
        · exact Finset.disjoint_left.mp (A.pairwise_disjoint hne_dst) hxi' hxj
    · simp only [hi, hj, ↓reduceDIte] at hxi hxj
      have hne_dst : i ≠ cs[(idxOf j hj).val].dst := fun h => hi (h ▸ hdst_mem (idxOf j hj))
      have hsj := hsub (idxOf j hj)
      cases hgj : cs[(idxOf j hj).val].good with
      | none =>
        rw [hgj] at hsj
        exact Finset.disjoint_left.mp (A.pairwise_disjoint hne_dst) hxi (hsj hxj)
      | some gj =>
        rw [hgj] at hsj
        rcases Finset.mem_insert.mp (hsj.2 hxj) with rfl | hxj'
        · exact A.not_mem_bundle_of_mem_pool hsj.1 i hxi
        · exact Finset.disjoint_left.mp (A.pairwise_disjoint hne_dst) hxi hxj'
    · simp only [hi, hj, ↓reduceDIte] at hxi hxj
      exact Finset.disjoint_left.mp (A.pairwise_disjoint hij) hxi hxj
  let B : PartialAlloc ι γ := ⟨newB, hdisj⟩
  have hB_lt : ∀ i ∈ verts, u i (A.bundle i) < u i (B.bundle i) := by
    intro i hi
    have hBi : B.bundle i = cs[(idxOf i hi).val].bundle := by
      change newB i = _; simp [newB, hi]
    rw [hBi]
    have hv' := hvalid (idxOf i hi).val (idxOf i hi).isLt
    unfold AlphaPIStep.Valid at hv'
    have hsr := hsrc_idxOf i hi
    cases hg : cs[(idxOf i hi).val].good with
    | none =>
      rw [hg] at hv'
      rw [hv'.2]
      have h1 := hv'.1
      rwa [hsr] at h1
    | some g =>
      rw [hg] at hv'
      have hlt : u i (A.bundle i) < α * u i (cs[(idxOf i hi).val].bundle) := by
        simpa [hsr] using hv'.2.2
      have hmul : α * u i (cs[(idxOf i hi).val].bundle) ≤ u i (cs[(idxOf i hi).val].bundle) := by
        calc α * u i (cs[(idxOf i hi).val].bundle)
            ≤ 1 * u i (cs[(idxOf i hi).val].bundle) :=
              mul_le_mul_of_nonneg_right hα1 (bundleVal_nonneg hv i _)
          _ = u i (cs[(idxOf i hi).val].bundle) := one_mul _
      exact lt_of_lt_of_le hlt hmul
  have hB_ge : ∀ i, u i (A.bundle i) ≤ u i (B.bundle i) := fun i => by
    by_cases hi : i ∈ verts
    · exact le_of_lt (hB_lt i hi)
    · have : B.bundle i = A.bundle i := by change newB i = _; simp [newB, hi]
      rw [this]
  have hB_EFX : IsAlphaEFX0 u α B := by
    intro x y h hh
    by_cases hy : y ∈ verts
    · have hBy : B.bundle y = cs[(idxOf y hy).val].bundle := by
        change newB y = _; simp [newB, hy]
      rw [hBy] at hh ⊢
      have hv' := hvalid (idxOf y hy).val (idxOf y hy).isLt
      unfold AlphaPIStep.Valid at hv'
      cases hg : cs[(idxOf y hy).val].good with
      | none =>
        rw [hg] at hv'
        rw [hv'.2] at hh ⊢
        exact le_trans (hA x _ h hh) (hB_ge x)
      | some g =>
        rw [hg] at hv'
        have hss : cs[(idxOf y hy).val].bundle \ {h} ⊂ cs[(idxOf y hy).val].bundle :=
          Finset.sdiff_ssubset (Finset.singleton_subset_iff.mpr hh) (Finset.singleton_nonempty h)
        exact le_trans (hv'.2.1.2.2 x _ hss) (hB_ge x)
    · have hBy : B.bundle y = A.bundle y := by change newB y = _; simp [newB, hy]
      rw [hBy] at hh ⊢
      exact le_trans (hA x y h hh) (hB_ge x)
  have h0_mem : cs[0].src ∈ verts := List.mem_map.mpr ⟨cs[0], List.getElem_mem hpos, rfl⟩
  have hsw_lt : socialWelfare u A < socialWelfare u B :=
    Finset.sum_lt_sum (fun i _ => hB_ge i) ⟨cs[0].src, Finset.mem_univ _, hB_lt _ h0_mem⟩
  exact ⟨B, hB_EFX, hsw_lt⟩

/-- In an acyclic envy graph on a finite set of agents, every agent is reachable from some
unenvied source. -/
private lemma exists_unenvied_reaching [Fintype ι] [DecidableEq ι]
    {u : ι → Finset γ → ℝ} {A : PartialAlloc ι γ} (hacyc : EnvyAcyclic u A) (x : ι) :
    ∃ s, IsUnenvied u A s ∧ Relation.ReflTransGen (Envies u A) s x := by
  classical
  -- Maximize the size of the set of strict ancestors reaching `s` along `s →* x` (or induct on ancestors of `x`).
  let anc : ι → Finset ι := fun y =>
    Finset.univ.filter (fun z => Relation.TransGen (Envies u A) z y)
  have hsub_anc : ∀ {y z}, Envies u A z y → anc z ⊂ anc y := by
    intro y z hzy
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨fun w hw => ?_, fun heq => ?_⟩
    · simp only [anc, Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
      exact Relation.TransGen.tail hw hzy
    · have hz_in : z ∈ anc y :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ z, Relation.TransGen.single hzy⟩
      rw [← heq] at hz_in
      exact hacyc z (Finset.mem_filter.mp hz_in).2
  suffices h : ∀ k (y : ι), (anc y).card = k →
      ∃ s, IsUnenvied u A s ∧ Relation.ReflTransGen (Envies u A) s y from
    h (anc x).card x rfl
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro y hy_card
    by_cases hun : IsUnenvied u A y
    · exact ⟨y, hun, Relation.ReflTransGen.refl⟩
    · unfold IsUnenvied at hun
      push Not at hun
      obtain ⟨z, hzy⟩ := hun
      have hlt : (anc z).card < k := hy_card ▸ Finset.card_lt_card (hsub_anc hzy)
      obtain ⟨s, hs_un, hs_reach⟩ := ih (anc z).card hlt z rfl
      exact ⟨s, hs_un, hs_reach.tail hzy⟩

/-- Top-level rainbow digraph for CGMMM (2021) / Sivashankar (2026) sublinear charity on
low-degree pool goods `Small ⊆ A.pool` and leading agents `L`. -/
private noncomputable def approxCharityGraph
    [Fintype ι] [DecidableEq ι] [Fintype γ] [DecidableEq γ]
    (v : ι → γ → ℝ) (ε : ℝ) (A : PartialAlloc ι γ)
    (L : Finset ι) (Small : Finset γ)
    (hheavy_ne : ∀ g ∈ Small, (L.filter (fun ℓ => ε * bundleVal v ℓ (A.bundle ℓ) < v ℓ g)).Nonempty)
    (hin : ∀ g₁ ∈ Small, ∀ g₂ ∈ Small, g₁ ≠ g₂ →
      ∀ ℓ₂ ∈ L.filter (fun ℓ => ε * bundleVal v ℓ (A.bundle ℓ) < v ℓ g₂),
        ∃ ℓ₁ ∈ L.filter (fun ℓ => ε * bundleVal v ℓ (A.bundle ℓ) < v ℓ g₁),
          ∃ s T, Relation.ReflTransGen (Envies (bundleVal v) A) s ℓ₂ ∧
            IsAlphaMES (bundleVal v) (1 - ε) A s g₁ T ∧
            bundleVal v ℓ₁ (A.bundle ℓ₁) < (1 - ε) * bundleVal v ℓ₁ T) :
    RainbowDigraph Small.card :=
  let eSmall : Fin Small.card ≃ Small :=
    (Fintype.equivFinOfCardEq (Fintype.card_coe Small)).symm
  let heavySet : Fin Small.card → Finset ι := fun c =>
    L.filter (fun ℓ => ε * bundleVal v ℓ (A.bundle ℓ) < v ℓ (eSmall c).1)
  let eV : ∀ c : Fin Small.card, Fin (heavySet c).card ≃ heavySet c := fun c =>
    (Fintype.equivFinOfCardEq (Fintype.card_coe (heavySet c))).symm
  { size := fun c => (heavySet c).card
    pos_size := fun c => Finset.card_pos.mpr (hheavy_ne (eSmall c).1 (eSmall c).2)
    adj := fun {c₁ c₂} _ u w =>
      let g₁ := (eSmall c₁).1
      let ℓ₁ := (eV c₁ u).1
      let ℓ₂ := (eV c₂ w).1
      ∃ s T, Relation.ReflTransGen (Envies (bundleVal v) A) s ℓ₂ ∧
        IsAlphaMES (bundleVal v) (1 - ε) A s g₁ T ∧
        bundleVal v ℓ₁ (A.bundle ℓ₁) < (1 - ε) * bundleVal v ℓ₁ T
    in_neighbor := fun {c₁ c₂} hne w => by
      have hg_ne : (eSmall c₁).1 ≠ (eSmall c₂).1 := fun h => hne (eSmall.injective (Subtype.ext h))
      obtain ⟨ℓ₁, hℓ₁, s, T, hreach, hmes, hlt⟩ :=
        hin (eSmall c₁).1 (eSmall c₁).2 (eSmall c₂).1 (eSmall c₂).2 hg_ne (eV c₂ w).1 (eV c₂ w).2
      refine ⟨(eV c₁).symm ⟨ℓ₁, hℓ₁⟩, s, T, hreach, hmes, ?_⟩
      simpa [eV, Equiv.apply_symm_apply] using hlt }

/-- Any rainbow cycle in `approxCharityGraph` expands into a nonempty closed walk of valid
`(1 - ε)`-PI steps with pairwise distinct pool goods, hence yields a strict welfare improvement! -/
private lemma approxCharityGraph_free
    [Fintype ι] [DecidableEq ι] [Fintype γ] [DecidableEq γ]
    {v : ι → γ → ℝ} (hv : NonnegVal v) {ε : ℝ} (hε0 : 0 < ε)
    {A : PartialAlloc ι γ} (hA : IsAlphaEFX0 (bundleVal v) (1 - ε) A)
    (hmax_sw : ∀ B : PartialAlloc ι γ, IsAlphaEFX0 (bundleVal v) (1 - ε) B →
      socialWelfare (bundleVal v) B ≤ socialWelfare (bundleVal v) A)
    (L : Finset ι) (Small : Finset γ) (hSmall_sub : Small ⊆ A.pool)
    (hheavy_ne : ∀ g ∈ Small, (L.filter (fun ℓ => ε * bundleVal v ℓ (A.bundle ℓ) < v ℓ g)).Nonempty)
    (hin : ∀ g₁ ∈ Small, ∀ g₂ ∈ Small, g₁ ≠ g₂ →
      ∀ ℓ₂ ∈ L.filter (fun ℓ => ε * bundleVal v ℓ (A.bundle ℓ) < v ℓ g₂),
        ∃ ℓ₁ ∈ L.filter (fun ℓ => ε * bundleVal v ℓ (A.bundle ℓ) < v ℓ g₁),
          ∃ s T, Relation.ReflTransGen (Envies (bundleVal v) A) s ℓ₂ ∧
            IsAlphaMES (bundleVal v) (1 - ε) A s g₁ T ∧
            bundleVal v ℓ₁ (A.bundle ℓ₁) < (1 - ε) * bundleVal v ℓ₁ T) :
    (approxCharityGraph v ε A L Small hheavy_ne hin).IsRainbowCycleFree := by
  let G := approxCharityGraph v ε A L Small hheavy_ne hin
  let eSmall : Fin Small.card ≃ Small :=
    (Fintype.equivFinOfCardEq (Fintype.card_coe Small)).symm
  let heavySet : Fin Small.card → Finset ι := fun c =>
    L.filter (fun ℓ => ε * bundleVal v ℓ (A.bundle ℓ) < v ℓ (eSmall c).1)
  let eV : ∀ c : Fin Small.card, Fin (heavySet c).card ≃ heavySet c := fun c =>
    (Fintype.equivFinOfCardEq (Fintype.card_coe (heavySet c))).symm
  rintro ⟨p, hplen, hpnodup, hpadj⟩
  -- For each `t : Fin p.length`, unpack the edge `p[t] → p[(t+1)%L]` into a champion step
  -- `ℓ_t →_{g_t, T_t} s_t` followed by a simple envy path `s_t →* ℓ_{(t+1)%L}`!
  let vertAgent : G.Vertex → ι := fun x => (eV x.1 x.2).1
  have hseg_ex : ∀ t : Fin p.length,
      ∃ seg : List (AlphaPIStep ι γ),
        ∃ hpos : 0 < seg.length,
        (seg[0]'hpos).src = vertAgent p[t.val] ∧
        (seg[seg.length - 1]'(Nat.sub_lt hpos Nat.zero_lt_one)).dst =
          vertAgent (p[(t.val + 1) % p.length]'(Nat.mod_lt _ (by omega))) ∧
        (∀ j (hj : j < seg.length), (seg[j]'hj).Valid (bundleVal v) (1 - ε) A) ∧
        (∀ j (hj : j + 1 < seg.length), (seg[j]'(by omega)).dst = (seg[j + 1]'hj).src) ∧
        (seg[0]'hpos).good = some (eSmall p[t.val].1).1 ∧
        (∀ j (hj : j < seg.length), 0 < j → (seg[j]'hj).good = none) := by
    intro t
    obtain ⟨hne, hadj⟩ := hpadj t.val t.isLt
    obtain ⟨s, T, hreach, hmes, hlt⟩ := hadj
    obtain ⟨ep, _, heplen, hep0, heplast, hep_adj⟩ := exists_simple_path_of_reflTransGen hreach
    -- Build segment: first the champion step `vertAgent p[t] →_{g_t, T} s`, then the envy steps along `ep`!
    let chStep : AlphaPIStep ι γ :=
      ⟨vertAgent p[t.val], s, some (eSmall p[t.val].1).1, T⟩
    let envSteps : List (AlphaPIStep ι γ) :=
      List.ofFn (fun j : Fin (ep.length - 1) =>
        ⟨ep[j.val]'(by omega), ep[j.val + 1]'(by omega), none, A.bundle (ep[j.val + 1]'(by omega))⟩)
    let seg : List (AlphaPIStep ι γ) := chStep :: envSteps
    have hseglen : seg.length = ep.length := by
      simp only [seg, envSteps, List.length_cons, List.length_ofFn]
      omega
    refine ⟨seg, by omega, rfl, ?_, ?_, ?_, rfl, ?_⟩
    · by_cases heq1 : ep.length = 1
      · have hs_eq : s = vertAgent (p[(t.val + 1) % p.length]'(Nat.mod_lt _ (by omega))) := by
          have : ep[0]'heplen = ep[ep.length - 1]'(by omega) := by congr 1; omega
          exact hep0.symm.trans (this.trans heplast)
        have h0 : seg[seg.length - 1]'(by omega) = seg[0]'(by omega) := by congr 1; omega
        rw [h0]
        exact hs_eq
      · have hpos_e : 0 < ep.length - 1 := by omega
        have hlast_idx : seg.length - 1 = (ep.length - 2) + 1 := by omega
        have hget : seg[seg.length - 1]'(by omega) = envSteps[ep.length - 2]'(by simp [envSteps]; omega) := by
          have h1 : seg[seg.length - 1]'(by omega) = seg[(ep.length - 2) + 1]'(by omega) := by congr 1
          rw [h1]; simp [seg]
        rw [hget]
        simp only [envSteps, List.getElem_ofFn]
        have hidx : ep.length - 2 + 1 = ep.length - 1 := by omega
        have : ep[ep.length - 2 + 1]'(by omega) = ep[ep.length - 1]'(by omega) := by congr 1
        rw [this, heplast]
    · intro j hj
      cases j with
      | zero =>
        simp only [seg, List.getElem_cons_zero, AlphaPIStep.Valid, chStep]
        exact ⟨hSmall_sub (eSmall p[t.val].1).2, hmes, hlt⟩
      | succ j' =>
        simp only [seg, List.getElem_cons_succ, envSteps, List.getElem_ofFn, AlphaPIStep.Valid]
        exact ⟨hep_adj j' (by omega), trivial⟩
    · intro j hj
      cases j with
      | zero =>
        simp only [seg, List.getElem_cons_zero, List.getElem_cons_succ, envSteps, List.getElem_ofFn, chStep]
        exact hep0.symm
      | succ j' =>
        simp only [seg, List.getElem_cons_succ, envSteps, List.getElem_ofFn]
    · intro j hj hjpos
      cases j with
      | zero => omega
      | succ j' => simp only [seg, List.getElem_cons_succ, envSteps, List.getElem_ofFn]
  choose seg hseg_pos hseg_src hseg_dst hseg_val hseg_ch hseg_g0 hseg_gn using hseg_ex
  -- Concatenate all `p.length` segments into one nonempty closed walk `es`!
  let segs : List (List (AlphaPIStep ι γ)) := List.ofFn seg
  let es : List (AlphaPIStep ι γ) := segs.flatten
  -- Helper: compute the starting offset of each segment `t` in `es`!
  let offset : ℕ → ℕ := fun r => ∑ s ∈ Finset.univ.filter (fun s : Fin p.length => s.val < r), (seg s).length
  have hoff_zero : offset 0 = 0 := by simp [offset]
  have hoff_succ_fin : ∀ t : Fin p.length, offset (t.val + 1) = offset t.val + (seg t).length := by
    intro t
    dsimp only [offset]
    have hfilt : Finset.univ.filter (fun s : Fin p.length => s.val < t.val + 1) =
        insert t (Finset.univ.filter (fun s : Fin p.length => s.val < t.val)) := by
      ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
      omega
    have hnot : t ∉ Finset.univ.filter (fun s : Fin p.length => s.val < t.val) := by
      simp
    rw [hfilt, Finset.sum_insert hnot, add_comm]
  have hoff_succ : ∀ r (hr : r < p.length), offset (r + 1) = offset r + (seg ⟨r, hr⟩).length :=
    fun r hr => hoff_succ_fin ⟨r, hr⟩
  have hlen_prefix : ∀ (m : ℕ) (hm : m ≤ p.length),
      ((List.ofFn (fun t : Fin m => seg ⟨t.val, by omega⟩)).flatten).length = offset m := by
    intro m hm
    simp only [List.length_flatten, List.map_ofFn, Function.comp_def, List.sum_ofFn, offset]
    refine Finset.sum_bij (fun (t : Fin m) _ => (⟨t.val, by omega⟩ : Fin p.length))
      (fun t _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, t.isLt⟩)
      (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
      (fun s hs => ⟨⟨s.val, (Finset.mem_filter.mp hs).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      (fun _ _ => rfl)
  have hes_len : es.length = offset p.length := by
    simp only [es, segs, List.length_flatten, List.map_ofFn, Function.comp_def, List.sum_ofFn, offset]
    have hfilt : Finset.univ.filter (fun s : Fin p.length => s.val < p.length) = Finset.univ := by
      ext s; simp
    rw [hfilt]
  have hes_pos : 0 < es.length := by
    have h0 := hseg_pos ⟨0, by omega⟩
    have hle : (seg ⟨0, by omega⟩).length ≤ offset p.length := by
      have : offset 1 = (seg ⟨0, by omega⟩).length := by rw [hoff_succ 0 (by omega), hoff_zero, zero_add]
      rw [← this]
      dsimp only [offset]
      exact Finset.sum_le_sum_of_subset (fun s hs => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢; omega)
    omega
  -- Map each index `k < es.length` to its unique `(t : Fin p.length, j : ℕ)` with `j < (seg t).length` and `k = offset t + j`!
  have hget_flatten : ∀ (m : ℕ) (hm : m ≤ p.length) (k : ℕ) (hk : k < offset m),
      ((List.ofFn (fun t : Fin m => seg ⟨t.val, by omega⟩)).flatten)[k]'(by
        rw [hlen_prefix m hm]; exact hk) =
      (es[k]'(by
        have hle : offset m ≤ offset p.length := Finset.sum_le_sum_of_subset (fun s hs => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢; omega)
        omega)) := by
    intro m hm k hk
    have hsplit : segs = List.ofFn (fun t : Fin m => seg ⟨t.val, by omega⟩) ++ segs.drop m := by
      apply List.ext_getElem
      · simp [segs]; omega
      · intro r h1 h2
        by_cases hrm : r < m
        · rw [List.getElem_append_left (by simp; omega)]
          simp [segs]
        · rw [List.getElem_append_right (by simp; omega)]
          simp only [List.length_ofFn, List.getElem_drop, segs, List.getElem_ofFn]
          congr 1; exact Fin.ext (by dsimp only; omega)
    have hlen_m := hlen_prefix m hm
    have hflat_split : es = (List.ofFn (fun t : Fin m => seg ⟨t.val, by omega⟩)).flatten ++ (segs.drop m).flatten := by
      dsimp only [es]; rw [← List.flatten_append, ← hsplit]
    have hget_eq : es[k]'(by
        have hle : offset m ≤ offset p.length := Finset.sum_le_sum_of_subset (fun s hs => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢; omega)
        omega) =
        ((List.ofFn (fun t : Fin m => seg ⟨t.val, by omega⟩)).flatten ++ (segs.drop m).flatten)[k]'(by
          rw [← hflat_split]; have hle : offset m ≤ offset p.length := Finset.sum_le_sum_of_subset (fun s hs => by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢; omega)
          omega) := by congr 1
    rw [hget_eq, List.getElem_append_left (by omega)]
  have hes_at : ∀ (t : Fin p.length) (j : ℕ) (hj : j < (seg t).length),
      es[offset t.val + j]'(by
        have h1 : offset (t.val + 1) ≤ offset p.length := Finset.sum_le_sum_of_subset (fun s hs => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢; omega)
        rw [hoff_succ_fin t] at h1
        omega) = (seg t)[j]'hj := by
    intro t j hj
    have hlt_off : offset t.val + j < offset (t.val + 1) := by rw [hoff_succ_fin t]; omega
    rw [← hget_flatten (t.val + 1) (by omega) (offset t.val + j) hlt_off]
    have hof_split : List.ofFn (fun s : Fin (t.val + 1) => seg ⟨s.val, by omega⟩) =
        List.ofFn (fun s : Fin t.val => seg ⟨s.val, by omega⟩) ++ [seg t] := by
      apply List.ext_getElem
      · simp
      · intro r h1 h2
        by_cases hrt : r < t.val
        · rw [List.getElem_append_left (by simp; omega)]
          simp only [List.getElem_ofFn]
        · rw [List.getElem_append_right (by simp; omega)]
          have hreq : r = t.val := by simp at h1; omega
          simp only [List.length_ofFn, List.getElem_ofFn]
          have hsub : r - t.val = 0 := by omega
          simp only [hsub, List.getElem_cons_zero]
          congr 1; exact Fin.ext hreq
    have hlen_t := hlen_prefix t.val (le_of_lt t.isLt)
    have hflat_eq : (List.ofFn (fun s : Fin (t.val + 1) => seg ⟨s.val, by omega⟩)).flatten =
        (List.ofFn (fun s : Fin t.val => seg ⟨s.val, by omega⟩)).flatten ++ seg t := by
      rw [hof_split, List.flatten_append, List.flatten_singleton]
    have h1 : ((List.ofFn (fun s : Fin (t.val + 1) => seg ⟨s.val, by omega⟩)).flatten)[offset t.val + j]'(by
        rw [hflat_eq, List.length_append, hlen_t]; omega) =
        ((List.ofFn (fun s : Fin t.val => seg ⟨s.val, by omega⟩)).flatten ++ seg t)[offset t.val + j]'(by
          rw [List.length_append, hlen_t]; omega) := by congr 1
    rw [h1, List.getElem_append_right (by omega)]
    congr 1; omega
  have hdecomp : ∀ k (hk : k < es.length),
      ∃ (t : Fin p.length) (j : ℕ) (hj : j < (seg t).length), k = offset t.val + j := by
    intro k hk
    have hk_off : k < offset p.length := by omega
    let S := (Finset.range (p.length + 1)).filter (fun r => offset r ≤ k)
    have hS_ne : S.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by simp [hoff_zero]⟩⟩
    let r := S.max' hS_ne
    have hr_mem := Finset.mem_filter.mp (Finset.max'_mem S hS_ne)
    have hr_le : r ≤ p.length := by have := Finset.mem_range.mp hr_mem.1; omega
    have hr_le_k : offset r ≤ k := hr_mem.2
    have hr_lt : r < p.length := by
      by_contra hge
      have : r = p.length := by omega
      rw [this] at hr_le_k
      omega
    have hk_lt_next : k < offset (r + 1) := by
      by_contra hge
      push Not at hge
      have hmem1 : r + 1 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hge⟩
      have := Finset.le_max' S (r + 1) hmem1
      omega
    rw [hoff_succ r hr_lt] at hk_lt_next
    exact ⟨⟨r, hr_lt⟩, k - offset r, by omega, by dsimp only; omega⟩
  -- Verify `es` is a valid closed walk with pairwise distinct pool goods!
  have hes_valid : ∀ k (hk : k < es.length), (es[k]'hk).Valid (bundleVal v) (1 - ε) A := by
    intro k hk
    obtain ⟨t, j, hj, rfl⟩ := hdecomp k hk
    rw [hes_at t j hj]
    exact hseg_val t j hj
  have hes_chain : ∀ k (hk : k < es.length),
      (es[k]'hk).dst = (es[(k + 1) % es.length]'(Nat.mod_lt _ hes_pos)).src := by
    intro k hk
    obtain ⟨t, j, hj, rfl⟩ := hdecomp k hk
    rw [hes_at t j hj]
    by_cases hj1 : j + 1 < (seg t).length
    · have h1 : offset (t.val + 1) ≤ offset p.length := Finset.sum_le_sum_of_subset (fun s hs => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢; omega)
      rw [hoff_succ_fin t] at h1
      have hmod : (offset t.val + j + 1) % es.length = offset t.val + (j + 1) := by
        rw [Nat.mod_eq_of_lt (by omega)]; omega
      have hnxt : es[(offset t.val + j + 1) % es.length]'(Nat.mod_lt _ hes_pos) =
          es[offset t.val + (j + 1)]'(by omega) := by congr 1
      rw [hnxt, hes_at t (j + 1) hj1]
      exact hseg_ch t j hj1
    · have hjeq : j = (seg t).length - 1 := by omega
      have hdst_t : ((seg t)[j]'hj).dst =
          vertAgent (p[(t.val + 1) % p.length]'(Nat.mod_lt _ (by omega))) := by
        have : (seg t)[j]'hj = (seg t)[(seg t).length - 1]'(by omega) := by congr 1
        rw [this]
        exact hseg_dst t
      rw [hdst_t]
      by_cases ht1 : t.val + 1 < p.length
      · have hoff1 := hoff_succ_fin t
        have hle1 : offset (t.val + 1) < offset p.length := by
          have h1 : offset (t.val + 2) ≤ offset p.length := Finset.sum_le_sum_of_subset (fun s hs => by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢; omega)
          rw [hoff_succ (t.val + 1) ht1] at h1
          have := hseg_pos ⟨t.val + 1, ht1⟩
          omega
        have hmod : (offset t.val + j + 1) % es.length = offset (t.val + 1) + 0 := by
          have : offset t.val + j + 1 = offset (t.val + 1) := by omega
          rw [this, Nat.mod_eq_of_lt (by omega), add_zero]
        have hnxt : es[(offset t.val + j + 1) % es.length]'(Nat.mod_lt _ hes_pos) =
            es[offset (t.val + 1) + 0]'(by omega) := by congr 1
        rw [hnxt, hes_at ⟨t.val + 1, ht1⟩ 0 (hseg_pos ⟨t.val + 1, ht1⟩), hseg_src ⟨t.val + 1, ht1⟩]
        congr 2; exact Nat.mod_eq_of_lt ht1
      · have hteq : t.val + 1 = p.length := by omega
        have hoff_end : offset t.val + j + 1 = es.length := by
          have h1 := hoff_succ_fin t
          rw [hteq] at h1
          omega
        have hmod : (offset t.val + j + 1) % es.length = offset 0 + 0 := by
          rw [hoff_end, Nat.mod_self, hoff_zero]
        have hnxt : es[(offset t.val + j + 1) % es.length]'(Nat.mod_lt _ hes_pos) =
            es[offset 0 + 0]'(by omega) := by congr 1
        rw [hnxt, hes_at ⟨0, by omega⟩ 0 (hseg_pos ⟨0, by omega⟩), hseg_src ⟨0, by omega⟩]
        congr 2; rw [hteq, Nat.mod_self]
  have hes_goods : ∀ k₁ k₂ (h1 : k₁ < es.length) (h2 : k₂ < es.length) (g : γ),
      (es[k₁]'h1).good = some g → (es[k₂]'h2).good = some g → k₁ = k₂ := by
    intro k₁ k₂ h1 h2 g hg1 hg2
    obtain ⟨t₁, j₁, hj₁, rfl⟩ := hdecomp k₁ h1
    obtain ⟨t₂, j₂, hj₂, rfl⟩ := hdecomp k₂ h2
    rw [hes_at t₁ j₁ hj₁] at hg1
    rw [hes_at t₂ j₂ hj₂] at hg2
    have hj1_0 : j₁ = 0 := by
      by_contra hnz
      have := hseg_gn t₁ j₁ hj₁ (by omega)
      rw [this] at hg1; simp at hg1
    have hj2_0 : j₂ = 0 := by
      by_contra hnz
      have := hseg_gn t₂ j₂ hj₂ (by omega)
      rw [this] at hg2; simp at hg2
    subst hj1_0; subst hj2_0
    have hge1 := (hseg_g0 t₁).symm.trans hg1
    have hge2 := (hseg_g0 t₂).symm.trans hg2
    have hcol : p[t₁.val].1 = p[t₂.val].1 :=
      eSmall.injective (Subtype.ext ((Option.some.inj hge1).trans (Option.some.inj hge2).symm))
    have hinj := List.nodup_iff_injective_getElem.mp hpnodup
    have hteq : t₁ = t₂ := by
      have hfeq := hinj (a₁ := ⟨t₁.val, by simp⟩) (a₂ := ⟨t₂.val, by simp⟩)
        (by simpa using hcol)
      exact Fin.ext (by simpa using congrArg Fin.val hfeq)
    subst hteq; rfl
  -- Extract a simple `α`-PI cycle and contradict `hmax_sw`!
  obtain ⟨cs, hcs_pos, hcs_nd, hcs_val, hcs_ch, hcs_g⟩ :=
    exists_simple_alphaPICycle_of_walk es hes_pos hes_valid hes_chain hes_goods
  obtain ⟨B, hB_EFX, hsw_lt⟩ :=
    exists_welfare_improve_of_simple_alphaPICycle hv (by linarith : 1 - ε ≤ 1) hA
      cs hcs_pos hcs_nd hcs_val hcs_ch hcs_g
  exact not_lt_of_ge (hmax_sw B hB_EFX) hsw_lt

/-- **Unified Sublinear Charity Reduction via Rainbow Cycle Number `R(d)` (CGMMM 2021 +
Prakash–Mehta–Nimbhorkar 2025 + Sivashankar July 2026)**:
For any finite instance with nonnegative additive valuations belonging to at most `q` valuation
types (`v i g = vType (typeOf i) g`), any `0 < ε < 1`, and any parameter `d ≥ 1`, there exists
a partial `(1 - ε)`-`EFX0` allocation `A` with exact `NoPoolEnvy` and
  `|A.pool| ≤ q / (ε · d) + R(d)`. -/
theorem exists_approx_efx0_fewTypes_charity_via_R
    [Fintype ι] [Nonempty ι] [DecidableEq ι] [Fintype γ] [DecidableEq γ]
    {q : ℕ} (typeOf : ι → Fin q) (vType : Fin q → γ → ℝ) {v : ι → γ → ℝ}
    (htype : ∀ i g, v i g = vType (typeOf i) g) (hv : NonnegVal v)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) {d : ℕ} (hd : 1 ≤ d) :
    ∃ A : PartialAlloc ι γ,
      IsAlphaEFX0 (bundleVal v) (1 - ε) A ∧
      NoPoolEnvy (bundleVal v) A ∧
      (A.pool.card : ℝ) ≤ (q : ℝ) / (ε * (d : ℝ)) + (rainbowCycleNumber d : ℝ) := by
  classical
  let u := bundleVal v
  let α : ℝ := 1 - ε
  have hα0 : 0 < α := by linarith
  have hα1 : α ≤ 1 := by linarith
  -- Step 1: Maximize `Φ(A) = toLex (socialWelfare u A, A.allocated.card)` over `(1 - ε)`-EFX0 allocations!
  let Φ : PartialAlloc ι γ → ℝ ×ₗ ℕ := fun A => toLex (socialWelfare u A, A.allocated.card)
  let feas : Finset (PartialAlloc ι γ) := Finset.univ.filter (fun A => IsAlphaEFX0 u α A)
  have hfeas_ne : feas.Nonempty :=
    ⟨PartialAlloc.empty, Finset.mem_filter.mpr ⟨Finset.mem_univ _, isAlphaEFX0_empty u α⟩⟩
  obtain ⟨A, hA_mem, hA_max⟩ := Finset.exists_max_image feas Φ hfeas_ne
  have hA : IsAlphaEFX0 u α A := (Finset.mem_filter.mp hA_mem).2
  have hmax_sw : ∀ B : PartialAlloc ι γ, IsAlphaEFX0 u α B →
      socialWelfare u B ≤ socialWelfare u A := by
    intro B hB
    have hle := hA_max B (Finset.mem_filter.mpr ⟨Finset.mem_univ B, hB⟩)
    rcases Prod.Lex.le_iff.mp hle with hlt | ⟨heq, _⟩
    · exact le_of_lt hlt
    · exact le_of_eq heq
  have hmax_alloc : ∀ B : PartialAlloc ι γ, IsAlphaEFX0 u α B →
      socialWelfare u A ≤ socialWelfare u B → B.allocated.card ≤ A.allocated.card := by
    intro B hB hsw_ge
    have hle := hA_max B (Finset.mem_filter.mpr ⟨Finset.mem_univ B, hB⟩)
    rcases Prod.Lex.le_iff.mp hle with hlt | ⟨_, hcard⟩
    · exact absurd hlt (not_lt_of_ge hsw_ge)
    · exact hcard
  -- Step 2: `EnvyAcyclic u A` and exact `NoPoolEnvy u A`!
  have hacyc : EnvyAcyclic u A := by
    intro w hloop
    obtain ⟨c, hnodup, hlen2, hcyc⟩ := exists_simple_cycle_of_transGen (envies_irrefl u A) hloop
    let B := rotateCycle A c
    have hge := rotateCycle_le hnodup hcyc
    have hB_EFX : IsAlphaEFX0 u α B := hA.permute hge
    have h0_mem : c[0]'(by omega) ∈ c := List.getElem_mem (by omega)
    have hlt0 := rotateCycle_lt_of_mem hnodup hcyc h0_mem
    have hsw_lt : socialWelfare u A < socialWelfare u B :=
      Finset.sum_lt_sum (fun i _ => hge i) ⟨c[0]'(by omega), Finset.mem_univ _, hlt0⟩
    exact not_lt_of_ge (hmax_sw B hB_EFX) hsw_lt
  have hnoPool : NoPoolEnvy u A := by
    by_contra hnot
    unfold NoPoolEnvy at hnot
    push Not at hnot
    obtain ⟨i0, hi0⟩ := hnot
    let envSub : Finset (Finset γ) :=
      A.pool.powerset.filter (fun T => ∃ x, u x (A.bundle x) < u x T)
    have henvSub_ne : envSub.Nonempty :=
      ⟨A.pool, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Finset.Subset.rfl, i0, hi0⟩⟩
    obtain ⟨T, hT_mem, hT_min⟩ := Finset.exists_min_image envSub Finset.card henvSub_ne
    have hT_sub : T ⊆ A.pool := Finset.mem_powerset.mp (Finset.mem_filter.mp hT_mem).1
    obtain ⟨x, hx_lt⟩ := (Finset.mem_filter.mp hT_mem).2
    have hT_disj : ∀ y, y ≠ x → Disjoint T (A.bundle y) := fun y _ =>
      Disjoint.mono_left hT_sub (A.disjoint_bundle_pool y).symm
    let B := A.replaceBundle x T hT_disj
    have hB_ge : ∀ y, u y (A.bundle y) ≤ u y (B.bundle y) := fun y => by
      by_cases hy : y = x
      · subst hy; simpa [B] using le_of_lt hx_lt
      · simp [B, hy]
    have hB_EFX : IsAlphaEFX0 u α B := by
      intro a b h hh
      by_cases hb : b = x
      · subst hb
        have hhT : h ∈ T := by simpa [B] using hh
        rw [PartialAlloc.bundle_replaceBundle_self]
        have hss : T \ {h} ⊂ T :=
          Finset.sdiff_ssubset (Finset.singleton_subset_iff.mpr hhT) (Finset.singleton_nonempty h)
        have hnot_env : u a (T \ {h}) ≤ u a (A.bundle a) := by
          by_contra hlt
          push Not at hlt
          have hmem' : T \ {h} ∈ envSub :=
            Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.sdiff_subset.trans hT_sub), a, hlt⟩
          exact not_lt_of_ge (hT_min _ hmem') (Finset.card_lt_card hss)
        have hmul : α * u a (T \ {h}) ≤ u a (T \ {h}) := by
          calc α * u a (T \ {h}) ≤ 1 * u a (T \ {h}) :=
                mul_le_mul_of_nonneg_right hα1 (bundleVal_nonneg hv a _)
            _ = u a (T \ {h}) := one_mul _
        exact le_trans (le_trans hmul hnot_env) (hB_ge a)
      · rw [PartialAlloc.bundle_replaceBundle_ne _ _ _ _ hb] at hh ⊢
        exact le_trans (hA a b h hh) (hB_ge a)
    have hsw_lt : socialWelfare u A < socialWelfare u B :=
      Finset.sum_lt_sum (fun y _ => hB_ge y) ⟨x, Finset.mem_univ x, by simpa [B] using hx_lt⟩
    exact not_lt_of_ge (hmax_sw B hB_EFX) hsw_lt
  refine ⟨A, hA, hnoPool, ?_⟩
  -- Step 3: Heavy-good bound `((heavy i).card : ℝ) * ε ≤ 1` for EVERY agent `i`!
  let heavy : ι → Finset γ := fun i => A.pool.filter (fun g => ε * u i (A.bundle i) < v i g)
  have hheavy_bound : ∀ i : ι, ((heavy i).card : ℝ) * ε ≤ 1 := by
    intro i
    rcases (heavy i).eq_empty_or_nonempty with hemp | ⟨g0, hg0⟩
    · simp [hemp]
    · have hu_pos : 0 < u i (A.bundle i) := by
        by_contra hle
        push Not at hle
        have hg0_pool : g0 ∈ A.pool := (Finset.mem_filter.mp hg0).1
        have hg0_lt : ε * u i (A.bundle i) < v i g0 := (Finset.mem_filter.mp hg0).2
        have hvg0_le : v i g0 ≤ u i A.pool := by
          simpa [u] using bundleVal_mono hv i (Finset.singleton_subset_iff.mpr hg0_pool)
        have hu0 : u i (A.bundle i) = 0 := le_antisymm hle (bundleVal_nonneg hv i _)
        have hpool0 : u i A.pool ≤ 0 := le_trans (hnoPool i) hle
        rw [hu0, mul_zero] at hg0_lt
        linarith
      have hsum_le : ((heavy i).card : ℝ) * (ε * u i (A.bundle i)) ≤ u i (A.bundle i) := by
        have h1 : ((heavy i).card : ℝ) * (ε * u i (A.bundle i)) =
            ∑ _g ∈ heavy i, ε * u i (A.bundle i) := by simp
        have h2 : ∑ _g ∈ heavy i, ε * u i (A.bundle i) ≤ ∑ g ∈ heavy i, v i g :=
          Finset.sum_le_sum (fun g hg => le_of_lt (Finset.mem_filter.mp hg).2)
        have h3 : ∑ g ∈ heavy i, v i g ≤ u i A.pool :=
          bundleVal_mono hv i (Finset.filter_subset _ _)
        exact le_trans (le_trans (le_of_eq h1) h2) (le_trans h3 (hnoPool i))
      have hmul : (((heavy i).card : ℝ) * ε) * u i (A.bundle i) ≤ 1 * u i (A.bundle i) := by
        linarith
      exact le_of_mul_le_mul_right hmul hu_pos
  -- Step 4: Leading agent per nonempty type!
  let types : Finset (Fin q) := Finset.univ.image typeOf
  have hlead_ex : ∀ t ∈ types, ∃ ℓ : ι, typeOf ℓ = t ∧
      ∀ i : ι, typeOf i = t → u ℓ (A.bundle ℓ) ≤ u i (A.bundle i) := by
    intro t ht
    let cls := Finset.univ.filter (fun i : ι => typeOf i = t)
    have hcls_ne : cls.Nonempty := by
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp ht
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
    obtain ⟨ℓ, hℓ_mem, hℓ_min⟩ := Finset.exists_min_image cls (fun i => u i (A.bundle i)) hcls_ne
    exact ⟨ℓ, (Finset.mem_filter.mp hℓ_mem).2, fun i hi =>
      hℓ_min i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)⟩
  choose lead hlead_type hlead_min using hlead_ex
  let L : Finset ι := types.attach.image (fun t => lead t.1 t.2)
  have hL_card : L.card ≤ q := by
    have h1 : L.card ≤ types.attach.card := Finset.card_image_le
    rw [Finset.card_attach] at h1
    have h2 : types.card ≤ q := by
      have := Finset.card_le_univ types
      simpa using this
    exact le_trans h1 h2
  have hex_lead : ∀ i : ι, ∃ ℓ ∈ L, (∀ S, u ℓ S = u i S) ∧ u ℓ (A.bundle ℓ) ≤ u i (A.bundle i) := by
    intro i
    have ht : typeOf i ∈ types := Finset.mem_image_of_mem typeOf (Finset.mem_univ i)
    refine ⟨lead (typeOf i) ht,
      Finset.mem_image.mpr ⟨⟨typeOf i, ht⟩, Finset.mem_attach _ _, rfl⟩, ?_,
      hlead_min (typeOf i) ht i rfl⟩
    intro S
    unfold u bundleVal
    apply Finset.sum_congr rfl
    intro g _
    rw [htype, htype, hlead_type (typeOf i) ht]
  -- Step 5: For EVERY unenvied `s` and EVERY `g ∈ A.pool`, there exist an `α`-MES `T` and a
  -- leading agent `ℓ ∈ L` with `ℓ` strictly `α`-envying `T` AND `g ∈ heavy ℓ`!
  have halpha_champ : ∀ (s : ι), IsUnenvied u A s → ∀ g ∈ A.pool,
      ∃ ℓ ∈ L, ∃ T,
        IsAlphaMES u α A s g T ∧
        u ℓ (A.bundle ℓ) < α * u ℓ T ∧
        ε * u ℓ (A.bundle ℓ) < v ℓ g := by
    intro s hs g hg
    -- First show `insert g (A.bundle s)` has SOME `α`-envied subset (else `A.give s g hg` contradicts `hmax_alloc`!).
    let envSub := (insert g (A.bundle s)).powerset.filter (fun T => ∃ x, u x (A.bundle x) < α * u x T)
    have henvSub_ne : envSub.Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty] at hemp
      have hno_env : ∀ T ⊆ insert g (A.bundle s), ∀ x, α * u x T ≤ u x (A.bundle x) := by
        intro T hT x
        by_contra hlt
        push Not at hlt
        have hmem : T ∈ envSub :=
          Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hT, x, hlt⟩
        rw [hemp] at hmem
        exact Finset.notMem_empty T hmem
      let B := A.give s g hg
      have hB_ge : ∀ y, u y (A.bundle y) ≤ u y (B.bundle y) := fun y => by
        by_cases hy : y = s
        · subst hy
          rw [PartialAlloc.bundle_give_self]
          exact bundleVal_mono hv y (Finset.subset_insert g _)
        · rw [PartialAlloc.bundle_give_ne _ _ _ _ hy]
      have hB_EFX : IsAlphaEFX0 u α B := by
        intro x y h hh
        by_cases hy : y = s
        · subst hy
          rw [PartialAlloc.bundle_give_self] at hh ⊢
          exact le_trans (hno_env _ Finset.sdiff_subset x) (hB_ge x)
        · rw [PartialAlloc.bundle_give_ne _ _ _ _ hy] at hh ⊢
          exact le_trans (hA x y h hh) (hB_ge x)
      have hsw_ge : socialWelfare u A ≤ socialWelfare u B :=
        Finset.sum_le_sum (fun y _ => hB_ge y)
      have halloc_lt : A.allocated.card < B.allocated.card := by
        have h1 := A.sum_card_add_pool
        have h2 := B.sum_card_add_pool
        rw [A.sum_card_allocated] at h1
        rw [B.sum_card_allocated] at h2
        have h3 : B.pool.card + 1 = A.pool.card := A.card_pool_give s g hg
        omega
      exact not_lt_of_ge (hmax_alloc B hB_EFX hsw_ge) halloc_lt
    obtain ⟨T, hT_mem, hT_min⟩ := Finset.exists_min_image envSub Finset.card henvSub_ne
    have hT_sub : T ⊆ insert g (A.bundle s) := Finset.mem_powerset.mp (Finset.mem_filter.mp hT_mem).1
    obtain ⟨x, hx_lt⟩ := (Finset.mem_filter.mp hT_mem).2
    have hmes : IsAlphaMES u α A s g T := by
      refine ⟨hT_sub, ⟨x, hx_lt⟩, fun y T' hss => ?_⟩
      by_contra hlt
      push Not at hlt
      have hmem' : T' ∈ envSub :=
        Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (hss.subset.trans hT_sub), y, hlt⟩
      exact not_lt_of_ge (hT_min T' hmem') (Finset.card_lt_card hss)
    obtain ⟨ℓ, hℓ_L, hℓ_val, hℓ_le⟩ := hex_lead x
    have hℓ_lt : u ℓ (A.bundle ℓ) < α * u ℓ T := by
      rw [hℓ_val T]
      exact lt_of_le_of_lt hℓ_le hx_lt
    -- Deduce `ε * u ℓ (A.bundle ℓ) < v ℓ g` using `IsUnenvied u A s`!
    have hTs_le : u ℓ (T \ {g}) ≤ u ℓ (A.bundle ℓ) := by
      have hsub_s : T \ {g} ⊆ A.bundle s := by
        intro z hz
        rcases Finset.mem_insert.mp (hT_sub (Finset.mem_sdiff.mp hz).1) with rfl | hzs
        · exact absurd (Finset.mem_singleton_self z) (Finset.mem_sdiff.mp hz).2
        · exact hzs
      exact le_trans (bundleVal_mono hv ℓ hsub_s) ((isUnenvied_iff u A s).mp hs ℓ)
    have hg_in_T : g ∈ T := by
      by_contra hnot
      have hsub_s : T ⊆ A.bundle s := fun z hz => by
        rcases Finset.mem_insert.mp (hT_sub hz) with rfl | hzs
        · exact absurd hz hnot
        · exact hzs
      have hle : u ℓ T ≤ u ℓ (A.bundle ℓ) :=
        le_trans (bundleVal_mono hv ℓ hsub_s) ((isUnenvied_iff u A s).mp hs ℓ)
      have hmul : α * u ℓ T ≤ u ℓ T := by
        calc α * u ℓ T ≤ 1 * u ℓ T := mul_le_mul_of_nonneg_right hα1 (bundleVal_nonneg hv ℓ T)
          _ = u ℓ T := one_mul _
      linarith
    have hT_eq : u ℓ T = u ℓ (T \ {g}) + v ℓ g := (bundleVal_sdiff_singleton_add v ℓ hg_in_T).symm
    have hheavy_ℓ : ε * u ℓ (A.bundle ℓ) < v ℓ g := by
      have hvg_nonneg : 0 ≤ v ℓ g := hv ℓ g
      have h1 : u ℓ (A.bundle ℓ) < (1 - ε) * (u ℓ (A.bundle ℓ) + v ℓ g) := by
        have : (1 - ε) * u ℓ T ≤ (1 - ε) * (u ℓ (A.bundle ℓ) + v ℓ g) :=
          mul_le_mul_of_nonneg_left (by linarith) (le_of_lt hα0)
        linarith
      nlinarith
    exact ⟨ℓ, hℓ_L, T, hmes, hℓ_lt, hheavy_ℓ⟩
  -- Step 6: Partition `A.pool` into `Big` (`> d` heavy leaders) and `Small` (`≤ d` heavy leaders)!
  let degL : γ → Finset ι := fun g => L.filter (fun ℓ => ε * u ℓ (A.bundle ℓ) < v ℓ g)
  let Big : Finset γ := A.pool.filter (fun g => d < (degL g).card)
  let Small : Finset γ := A.pool.filter (fun g => (degL g).card ≤ d)
  have hpool_split : A.pool.card = Big.card + Small.card := by
    have hunion : Big ∪ Small = A.pool := by
      ext g; simp only [Big, Small, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro h; by_cases hlt : d < (degL g).card
        · exact Or.inl ⟨h, hlt⟩
        · exact Or.inr ⟨h, by omega⟩
    have hdisj : Disjoint Big Small := by
      rw [Finset.disjoint_left]
      intro g h1 h2
      have := (Finset.mem_filter.mp h1).2
      have := (Finset.mem_filter.mp h2).2
      omega
    rw [← hunion, Finset.card_union_of_disjoint hdisj]
  -- Bound `Small.card ≤ rainbowCycleNumber d` via `approxCharityGraph`!
  have hSmall_le : Small.card ≤ rainbowCycleNumber d := by
    have hSmall_sub : Small ⊆ A.pool := Finset.filter_subset _ _
    have hheavy_ne : ∀ g ∈ Small, (degL g).Nonempty := by
      intro g hg
      obtain ⟨s, hs⟩ := exists_unenvied_of_envyAcyclic hacyc
      obtain ⟨ℓ, hℓ_L, _, _, _, hhv⟩ := halpha_champ s hs g (hSmall_sub hg)
      exact ⟨ℓ, Finset.mem_filter.mpr ⟨hℓ_L, hhv⟩⟩
    have hin : ∀ g₁ ∈ Small, ∀ g₂ ∈ Small, g₁ ≠ g₂ →
        ∀ ℓ₂ ∈ degL g₂, ∃ ℓ₁ ∈ degL g₁, ∃ s T,
          Relation.ReflTransGen (Envies u A) s ℓ₂ ∧
          IsAlphaMES u α A s g₁ T ∧ u ℓ₁ (A.bundle ℓ₁) < α * u ℓ₁ T := by
      intro g₁ hg₁ _ _ _ ℓ₂ _
      obtain ⟨s, hs_un, hs_reach⟩ := exists_unenvied_reaching hacyc ℓ₂
      obtain ⟨ℓ₁, hℓ₁_L, T, hmes, hlt, hhv⟩ := halpha_champ s hs_un g₁ (hSmall_sub hg₁)
      exact ⟨ℓ₁, Finset.mem_filter.mpr ⟨hℓ₁_L, hhv⟩, s, T, hs_reach, hmes, hlt⟩
    let G := approxCharityGraph v ε A L Small hheavy_ne hin
    have hfree : G.IsRainbowCycleFree :=
      approxCharityGraph_free hv hε0 hA hmax_sw L Small hSmall_sub hheavy_ne hin
    have hsz : ∀ c : Fin Small.card, G.size c ≤ d := fun c => by
      let eSmall : Fin Small.card ≃ Small :=
        (Fintype.equivFinOfCardEq (Fintype.card_coe Small)).symm
      exact (Finset.mem_filter.mp (eSmall c).2).2
    exact le_rainbowCycleNumber_of_rainbowFree hd hsz hfree
  -- Bound `(Big.card : ℝ) ≤ (q : ℝ) / (ε * d)` by double counting pairs `(g, ℓ) ∈ Big ×ˢ L`!
  have hBig_le : (Big.card : ℝ) ≤ (q : ℝ) / (ε * (d : ℝ)) := by
    have hdouble_nat : Big.card * d ≤ ∑ ℓ ∈ L, (heavy ℓ).card := by
      have h1 : Big.card * d ≤ ∑ g ∈ Big, (degL g).card := by
        calc Big.card * d = ∑ _g ∈ Big, d := by simp
          _ ≤ ∑ g ∈ Big, (degL g).card :=
              Finset.sum_le_sum (fun g hg => le_of_lt (Finset.mem_filter.mp hg).2)
      have h2 : ∑ g ∈ Big, (degL g).card =
          ∑ ℓ ∈ L, (Big.filter (fun g => ε * u ℓ (A.bundle ℓ) < v ℓ g)).card := by
        simp only [degL, Finset.card_filter]
        exact Finset.sum_comm
      have h3 : ∑ ℓ ∈ L, (Big.filter (fun g => ε * u ℓ (A.bundle ℓ) < v ℓ g)).card ≤
          ∑ ℓ ∈ L, (heavy ℓ).card := by
        apply Finset.sum_le_sum
        intro ℓ _
        apply Finset.card_le_card
        intro g hg
        have hgm := Finset.mem_filter.mp hg
        exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hgm.1).1, hgm.2⟩
      omega
    have hdouble_real : ((Big.card : ℝ) * (d : ℝ)) * ε ≤ (q : ℝ) := by
      have hcast : (Big.card : ℝ) * (d : ℝ) ≤ ∑ ℓ ∈ L, ((heavy ℓ).card : ℝ) := by
        exact_mod_cast hdouble_nat
      calc ((Big.card : ℝ) * (d : ℝ)) * ε
          ≤ (∑ ℓ ∈ L, ((heavy ℓ).card : ℝ)) * ε :=
            mul_le_mul_of_nonneg_right hcast (le_of_lt hε0)
        _ = ∑ ℓ ∈ L, ((heavy ℓ).card : ℝ) * ε := Finset.sum_mul _ _ _
        _ ≤ ∑ _ℓ ∈ L, (1 : ℝ) := Finset.sum_le_sum (fun ℓ _ => hheavy_bound ℓ)
        _ = (L.card : ℝ) := by simp
        _ ≤ (q : ℝ) := Nat.cast_le.mpr hL_card
    have hden_pos : 0 < ε * (d : ℝ) := mul_pos hε0 (Nat.cast_pos.mpr (by omega))
    rw [le_div_iff₀ hden_pos]
    linarith
  have hcast_pool : (A.pool.card : ℝ) = (Big.card : ℝ) + (Small.card : ℝ) := by
    exact_mod_cast hpool_split
  have hSmall_real : (Small.card : ℝ) ≤ (rainbowCycleNumber d : ℝ) := Nat.cast_le.mpr hSmall_le
  linarith

/-- **Sublinear Charity for `q` Valuation Types (Removing `√(log q)` via Sivashankar 2026)**:
For any finite instance with nonnegative additive valuations belonging to at most `q` valuation
types and any `0 < ε < 1`, there exists a partial `(1 - ε)`-`EFX0` allocation with exact
`NoPoolEnvy` and at most `2 * √(e * q / ε) + e` unallocated goods! -/
theorem exists_approx_efx0_fewTypes_sublinear_charity
    [Fintype ι] [Nonempty ι] [DecidableEq ι] [Fintype γ] [DecidableEq γ]
    {q : ℕ} (typeOf : ι → Fin q) (vType : Fin q → γ → ℝ) {v : ι → γ → ℝ}
    (htype : ∀ i g, v i g = vType (typeOf i) g) (hv : NonnegVal v)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ A : PartialAlloc ι γ,
      IsAlphaEFX0 (bundleVal v) (1 - ε) A ∧
      NoPoolEnvy (bundleVal v) A ∧
      (A.pool.card : ℝ) ≤ 2 * Real.sqrt (Real.exp 1 * (q : ℝ) / ε) + Real.exp 1 := by
  have hq_pos : 0 < q := by
    obtain ⟨i0⟩ := ‹Nonempty ι›
    exact Fin.pos (typeOf i0)
  have hq_rpos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq_pos
  have he_pos : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
  let x : ℝ := Real.sqrt ((q : ℝ) / (Real.exp 1 * ε))
  have hx_pos : 0 < x := Real.sqrt_pos.mpr (div_pos hq_rpos (mul_pos he_pos hε0))
  have hx_sq : x * x = (q : ℝ) / (Real.exp 1 * ε) :=
    Real.mul_self_sqrt (le_of_lt (div_pos hq_rpos (mul_pos he_pos hε0)))
  have hsqrt_id : Real.sqrt (Real.exp 1 * (q : ℝ) / ε) = Real.exp 1 * x := by
    have h1 : Real.exp 1 * (q : ℝ) / ε = (Real.exp 1 * x) * (Real.exp 1 * x) := by
      have hmul : (Real.exp 1 * x) * (Real.exp 1 * x) = Real.exp 1 * Real.exp 1 * (x * x) := by ring
      rw [hmul, hx_sq]
      field_simp [ne_of_gt he_pos, ne_of_gt hε0]
    rw [h1, Real.sqrt_mul_self (le_of_lt (mul_pos he_pos hx_pos))]
  let d : ℕ := max 1 (Nat.ceil x)
  have hd1 : 1 ≤ d := le_max_left _ _
  obtain ⟨A, hA_EFX, hA_pool, hA_card⟩ :=
    exists_approx_efx0_fewTypes_charity_via_R typeOf vType htype hv hε0 hε1 hd1
  refine ⟨A, hA_EFX, hA_pool, ?_⟩
  rw [hsqrt_id]
  have hR_lt : (rainbowCycleNumber d : ℝ) < Real.exp 1 * (d : ℝ) :=
    rainbowCycleNumber_lt_exp_mul d hd1
  by_cases hx1 : x ≤ 1
  · have hceil_le : Nat.ceil x ≤ 1 := Nat.ceil_le.mpr (by exact_mod_cast hx1)
    have hd_eq : d = 1 := le_antisymm (max_le le_rfl hceil_le) hd1
    have hR1 : (rainbowCycleNumber d : ℝ) = 1 := by
      rw [hd_eq, rainbowCycleNumber_one]; norm_num
    have hq_eq : (q : ℝ) / (ε * (d : ℝ)) = Real.exp 1 * (x * x) := by
      rw [hd_eq, Nat.cast_one, mul_one, hx_sq]
      field_simp [ne_of_gt he_pos, ne_of_gt hε0]
    have hx2_le : x * x ≤ x := by nlinarith
    have he_gt1 : (1 : ℝ) < Real.exp 1 := by
      have := Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)
      linarith
    nlinarith
  · push Not at hx1
    have hceil_gt1 : 1 < Nat.ceil x := Nat.lt_ceil.mpr (by exact_mod_cast hx1)
    have hd_eq : d = Nat.ceil x := max_eq_right (le_of_lt hceil_gt1)
    have hx_le_d : x ≤ (d : ℝ) := by rw [hd_eq]; exact Nat.le_ceil x
    have hd_lt : (d : ℝ) < x + 1 := by
      rw [hd_eq]; exact Nat.ceil_lt_add_one (le_of_lt hx_pos)
    have hd_pos : (0 : ℝ) < (d : ℝ) := lt_of_lt_of_le hx_pos hx_le_d
    have hterm1 : (q : ℝ) / (ε * (d : ℝ)) ≤ Real.exp 1 * x := by
      rw [div_le_iff₀ (mul_pos hε0 hd_pos)]
      have hq_eq : (q : ℝ) = Real.exp 1 * ε * (x * x) := by
        rw [hx_sq]; field_simp [ne_of_gt he_pos, ne_of_gt hε0]
      nlinarith
    have hterm2 : (rainbowCycleNumber d : ℝ) < Real.exp 1 * x + Real.exp 1 := by
      nlinarith
    linarith

/-- **CGMMM (2021) + Sivashankar (July 2026) — General-`n` Charity Reduction via `R(d)`**:
For any `n ≥ 1` agents with nonnegative additive valuations, `0 < ε < 1`, and `d ≥ 1`, there
exists a partial `(1 - ε)`-`EFX0` allocation with exact `NoPoolEnvy` and
  `|A.pool| ≤ n / (ε · d) + R(d)`. -/
theorem exists_approx_efx0_charity_via_R
    [Fintype ι] [Nonempty ι] [DecidableEq ι] [Fintype γ] [DecidableEq γ]
    {v : ι → γ → ℝ} (hv : NonnegVal v)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) {d : ℕ} (hd : 1 ≤ d) :
    ∃ A : PartialAlloc ι γ,
      IsAlphaEFX0 (bundleVal v) (1 - ε) A ∧
      NoPoolEnvy (bundleVal v) A ∧
      (A.pool.card : ℝ) ≤ (Fintype.card ι : ℝ) / (ε * (d : ℝ)) + (rainbowCycleNumber d : ℝ) :=
  let e := Fintype.equivFin ι
  exists_approx_efx0_fewTypes_charity_via_R e (fun t g => v (e.symm t) g)
    (fun i g => by simp) hv hε0 hε1 hd

/-- **CGMMM (2021) + Sivashankar (July 2026) — General-`n` `O(√(n / ε))` Sublinear Charity**:
Every finite additive instance with `n ≥ 1` agents and `0 < ε < 1` admits a partial
`(1 - ε)`-`EFX0` allocation with exact `NoPoolEnvy` and at most `2 * √(e * n / ε) + e`
unallocated goods! -/
theorem exists_approx_efx0_sublinear_charity
    [Fintype ι] [Nonempty ι] [DecidableEq ι] [Fintype γ] [DecidableEq γ]
    {v : ι → γ → ℝ} (hv : NonnegVal v)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ A : PartialAlloc ι γ,
      IsAlphaEFX0 (bundleVal v) (1 - ε) A ∧
      NoPoolEnvy (bundleVal v) A ∧
      (A.pool.card : ℝ) ≤ 2 * Real.sqrt (Real.exp 1 * (Fintype.card ι : ℝ) / ε) + Real.exp 1 :=
  let e := Fintype.equivFin ι
  exists_approx_efx0_fewTypes_sublinear_charity e (fun t g => v (e.symm t) g)
    (fun i g => by simp) hv hε0 hε1

end SublinearCharity

/-! ## Section 8: BCFF (2022) Pareto-Dominating EFX-Safe `n - 2` Lemma -/

section BCFFParetoNSubTwo

variable {ι γ R α : Type*}

/-- Strict cancelability of a set valuation: adding a common item outside `S ∪ T` preserves and
reflects strict bundle preference (`val i (insert g S) < val i (insert g T) ↔ val i S < val i T`).
Satisfied by all additive valuations (`bundleVal v`) and preserved by `ndVal`. -/
def StrictCancelableVal [DecidableEq γ] [Preorder R] (val : ι → Finset γ → R) : Prop :=
  ∀ i (S T : Finset γ) (g : γ),
    g ∉ S → g ∉ T → (val i (insert g S) < val i (insert g T) ↔ val i S < val i T)

lemma StrictCancelableVal.cancelable [DecidableEq γ] [Preorder R] {val : ι → Finset γ → R}
    (hsc : StrictCancelableVal val) : CancelableVal val :=
  fun i S T g hS hT hlt => (hsc i S T g hS hT).mp hlt

lemma StrictCancelableVal.insert_eq_iff [DecidableEq γ] [LinearOrder R] {val : ι → Finset γ → R}
    (hsc : StrictCancelableVal val) (i : ι) {S T : Finset γ} {g : γ}
    (hS : g ∉ S) (hT : g ∉ T) :
    val i (insert g S) = val i (insert g T) ↔ val i S = val i T := by
  constructor
  · intro heq
    rcases lt_trichotomy (val i S) (val i T) with hlt | h | hgt
    · exact absurd ((hsc i S T g hS hT).mpr hlt) (by rw [heq]; exact lt_irrefl _)
    · exact h
    · exact absurd ((hsc i T S g hT hS).mpr hgt) (by rw [heq]; exact lt_irrefl _)
  · intro heq
    rcases lt_trichotomy (val i (insert g S)) (val i (insert g T)) with hlt | h | hgt
    · exact absurd ((hsc i S T g hS hT).mp hlt) (by rw [heq]; exact lt_irrefl _)
    · exact h
    · exact absurd ((hsc i T S g hT hS).mp hgt) (by rw [heq]; exact lt_irrefl _)

lemma StrictCancelableVal.union_lt_iff [DecidableEq γ] [Preorder R] {val : ι → Finset γ → R}
    (hsc : StrictCancelableVal val) (i : ι) {S T U : Finset γ}
    (hSU : Disjoint S U) (hTU : Disjoint T U) :
    val i (S ∪ U) < val i (T ∪ U) ↔ val i S < val i T := by
  induction U using Finset.induction_on with
  | empty => simp
  | @insert g U' hg ih =>
    have hSU' : Disjoint S U' := hSU.mono_right (Finset.subset_insert g U')
    have hTU' : Disjoint T U' := hTU.mono_right (Finset.subset_insert g U')
    have hgS : g ∉ S := Finset.disjoint_right.mp hSU (Finset.mem_insert_self g U')
    have hgT : g ∉ T := Finset.disjoint_right.mp hTU (Finset.mem_insert_self g U')
    have hgSU' : g ∉ S ∪ U' := by simp [hgS, hg]
    have hgTU' : g ∉ T ∪ U' := by simp [hgT, hg]
    rw [Finset.union_insert, Finset.union_insert, hsc i (S ∪ U') (T ∪ U') g hgSU' hgTU']
    exact ih hSU' hTU'

lemma strictCancelableVal_bundleVal [DecidableEq γ] [AddCommMonoid R] [PartialOrder R]
    [IsOrderedCancelAddMonoid R] (v : ι → γ → R) :
    StrictCancelableVal (bundleVal v) := by
  intro i S T g hS hT
  rw [bundleVal_insert v i hS, bundleVal_insert v i hT]
  exact add_lt_add_iff_left (v i g)

lemma subsetCode_insert [Fintype γ] [DecidableEq γ] {g : γ} {S : Finset γ} (hg : g ∉ S) :
    subsetCode (insert g S) = 2 ^ (Fintype.equivFin γ g).val + subsetCode S := by
  simp [subsetCode, Finset.sum_insert hg]

lemma ndVal_strictCancelable [Fintype γ] [DecidableEq γ] [LinearOrder R]
    {val : ι → Finset γ → R} (hsc : StrictCancelableVal val) :
    StrictCancelableVal (ndVal val) := by
  intro i S T g hS hT
  unfold ndVal
  rw [Prod.Lex.toLex_lt_toLex, Prod.Lex.toLex_lt_toLex]
  rw [hsc i S T g hS hT, hsc.insert_eq_iff i hS hT,
    subsetCode_insert hS, subsetCode_insert hT, Nat.add_lt_add_iff_left]

lemma ndVal_strictCancelable_bundleVal [Fintype γ] [DecidableEq γ]
    [AddCommMonoid R] [LinearOrder R] [IsOrderedCancelAddMonoid R] (v : ι → γ → R) :
    StrictCancelableVal (ndVal (bundleVal v)) :=
  ndVal_strictCancelable (strictCancelableVal_bundleVal v)

/-- `B` is EFX0-safe relative to `A` (Ghosal et al., AAAI 2025): no agent `x` EFX0-envies any
bundle of `B` compared to `x`'s old bundle in `A`. Together with `∀ x, u x (A.bundle x) ≤ u x (B.bundle x)`,
this implies `IsEFX0 u B` and allows lifting improvements on leading agents to all `n` agents! -/
def IsEFX0Safe [DecidableEq γ] [Preorder α]
    (u : ι → Finset γ → α) (A B : PartialAlloc ι γ) : Prop :=
  ∀ x y, ∀ h ∈ B.bundle y, u x (B.bundle y \ {h}) ≤ u x (A.bundle x)

/-- Executing a `PICycle` yields a Pareto-dominating allocation `B` that is BOTH `IsEFX0 u B`
AND `IsEFX0Safe u A B`! -/
lemma exists_paretoDominates_efxSafe_of_piCycle [Fintype ι] [DecidableEq ι]
    [Fintype γ] [DecidableEq γ] [Preorder α]
    {u : ι → Finset γ → α} {A : PartialAlloc ι γ}
    (hEFX : IsEFX0 u A) (C : PICycle u A) :
    ∃ B : PartialAlloc ι γ,
      IsEFX0 u B ∧ ParetoDominates u A B ∧ IsEFX0Safe u A B := by
  classical
  let idxOf : (i : ι) → i ∈ C.verts → Fin C.verts.length := fun i hi =>
    ⟨C.verts.idxOf i, List.idxOf_lt_length_of_mem hi⟩
  have hget_idxOf : ∀ i (hi : i ∈ C.verts), C.verts[(idxOf i hi).val] = i := fun i hi =>
    List.getElem_idxOf (List.idxOf_lt_length_of_mem hi)
  have hnext_inj : ∀ k₁ k₂ : Fin C.verts.length,
      C.verts[(k₁.val + 1) % C.verts.length]'(Nat.mod_lt _ C.pos_len) =
      C.verts[(k₂.val + 1) % C.verts.length]'(Nat.mod_lt _ C.pos_len) → k₁ = k₂ := by
    intro k₁ k₂ heq
    have hmod := (List.Nodup.getElem_inj_iff C.nodup).mp heq
    apply Fin.ext
    have h1 := k₁.isLt; have h2 := k₂.isLt
    by_cases ha : k₁.val + 1 < C.verts.length <;> by_cases hb : k₂.val + 1 < C.verts.length
    · rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hmod; omega
    · have : k₂.val + 1 = C.verts.length := by omega
      rw [Nat.mod_eq_of_lt ha, this, Nat.mod_self] at hmod; omega
    · have : k₁.val + 1 = C.verts.length := by omega
      rw [this, Nat.mod_self, Nat.mod_eq_of_lt hb] at hmod; omega
    · omega
  let newB : ι → Finset γ := fun i =>
    if hi : i ∈ C.verts then C.newBundle (idxOf i hi) else A.bundle i
  have hdisj : Pairwise (fun i j => Disjoint (newB i) (newB j)) := by
    intro i j hij
    rw [Finset.disjoint_left]
    intro x hxi hxj
    dsimp only [newB] at hxi hxj
    by_cases hi : i ∈ C.verts <;> by_cases hj : j ∈ C.verts
    · simp only [hi, hj, ↓reduceDIte] at hxi hxj
      have hkne : idxOf i hi ≠ idxOf j hj := fun h => by
        apply hij; rw [← hget_idxOf i hi, ← hget_idxOf j hj, h]
      have hnne : C.verts[((idxOf i hi).val + 1) % C.verts.length]'(Nat.mod_lt _ C.pos_len) ≠
          C.verts[((idxOf j hj).val + 1) % C.verts.length]'(Nat.mod_lt _ C.pos_len) :=
        fun h => hkne (hnext_inj _ _ h)
      have hsubi := C.subset_next (idxOf i hi)
      have hsubj := C.subset_next (idxOf j hj)
      cases hgi : C.optGood (idxOf i hi) with
      | none =>
        rw [hgi] at hsubi
        cases hgj : C.optGood (idxOf j hj) with
        | none =>
          rw [hgj] at hsubj
          exact Finset.disjoint_left.mp (A.pairwise_disjoint hnne) (hsubi hxi) (hsubj hxj)
        | some gj =>
          rw [hgj] at hsubj
          rcases Finset.mem_insert.mp (hsubj.2 hxj) with rfl | hxj'
          · exact A.not_mem_bundle_of_mem_pool hsubj.1 _ (hsubi hxi)
          · exact Finset.disjoint_left.mp (A.pairwise_disjoint hnne) (hsubi hxi) hxj'
      | some gi =>
        rw [hgi] at hsubi
        rcases Finset.mem_insert.mp (hsubi.2 hxi) with rfl | hxi'
        · cases hgj : C.optGood (idxOf j hj) with
          | none =>
            rw [hgj] at hsubj
            exact A.not_mem_bundle_of_mem_pool hsubi.1 _ (hsubj hxj)
          | some gj =>
            rw [hgj] at hsubj
            rcases Finset.mem_insert.mp (hsubj.2 hxj) with heq | hxj'
            · exact hkne (C.goods_inj _ _ _ hgi (heq ▸ hgj))
            · exact A.not_mem_bundle_of_mem_pool hsubi.1 _ hxj'
        · cases hgj : C.optGood (idxOf j hj) with
          | none =>
            rw [hgj] at hsubj
            exact Finset.disjoint_left.mp (A.pairwise_disjoint hnne) hxi' (hsubj hxj)
          | some gj =>
            rw [hgj] at hsubj
            rcases Finset.mem_insert.mp (hsubj.2 hxj) with rfl | hxj'
            · exact A.not_mem_bundle_of_mem_pool hsubj.1 _ hxi'
            · exact Finset.disjoint_left.mp (A.pairwise_disjoint hnne) hxi' hxj'
    · simp only [hi, hj, ↓reduceDIte] at hxi hxj
      have hnne : C.verts[((idxOf i hi).val + 1) % C.verts.length]'(Nat.mod_lt _ C.pos_len) ≠ j :=
        fun h => hj (h ▸ List.getElem_mem _)
      have hsubi := C.subset_next (idxOf i hi)
      cases hgi : C.optGood (idxOf i hi) with
      | none =>
        rw [hgi] at hsubi
        exact Finset.disjoint_left.mp (A.pairwise_disjoint hnne) (hsubi hxi) hxj
      | some gi =>
        rw [hgi] at hsubi
        rcases Finset.mem_insert.mp (hsubi.2 hxi) with rfl | hxi'
        · exact A.not_mem_bundle_of_mem_pool hsubi.1 j hxj
        · exact Finset.disjoint_left.mp (A.pairwise_disjoint hnne) hxi' hxj
    · simp only [hi, hj, ↓reduceDIte] at hxi hxj
      have hnne : i ≠ C.verts[((idxOf j hj).val + 1) % C.verts.length]'(Nat.mod_lt _ C.pos_len) :=
        fun h => hi (h ▸ List.getElem_mem _)
      have hsubj := C.subset_next (idxOf j hj)
      cases hgj : C.optGood (idxOf j hj) with
      | none =>
        rw [hgj] at hsubj
        exact Finset.disjoint_left.mp (A.pairwise_disjoint hnne) hxi (hsubj hxj)
      | some gj =>
        rw [hgj] at hsubj
        rcases Finset.mem_insert.mp (hsubj.2 hxj) with rfl | hxj'
        · exact A.not_mem_bundle_of_mem_pool hsubj.1 i hxi
        · exact Finset.disjoint_left.mp (A.pairwise_disjoint hnne) hxi hxj'
    · simp only [hi, hj, ↓reduceDIte] at hxi hxj
      exact Finset.disjoint_left.mp (A.pairwise_disjoint hij) hxi hxj
  let B : PartialAlloc ι γ := ⟨newB, hdisj⟩
  have hB_lt : ∀ i ∈ C.verts, u i (A.bundle i) < u i (B.bundle i) := by
    intro i hi
    have hBi : B.bundle i = C.newBundle (idxOf i hi) := by change newB i = _; simp [newB, hi]
    rw [hBi]
    have h := C.improves (idxOf i hi)
    rwa [hget_idxOf i hi] at h
  have hB_ge : ∀ i, u i (A.bundle i) ≤ u i (B.bundle i) := fun i => by
    by_cases hi : i ∈ C.verts
    · exact le_of_lt (hB_lt i hi)
    · have : B.bundle i = A.bundle i := by change newB i = _; simp [newB, hi]
      rw [this]
  have hB_safe : IsEFX0Safe u A B := by
    intro x y h hh
    by_cases hy : y ∈ C.verts
    · have hBy : B.bundle y = C.newBundle (idxOf y hy) := by change newB y = _; simp [newB, hy]
      rw [hBy] at hh ⊢
      exact C.not_efx0_envied (idxOf y hy) x h hh
    · have hBy : B.bundle y = A.bundle y := by change newB y = _; simp [newB, hy]
      rw [hBy] at hh ⊢
      exact hEFX x y h hh
  have hB_EFX : IsEFX0 u B := fun x y h hh => le_trans (hB_safe x y h hh) (hB_ge x)
  exact ⟨B, hB_EFX, ⟨hB_ge, C.verts[0]'C.pos_len, hB_lt _ (List.getElem_mem C.pos_len)⟩, hB_safe⟩

/-- **BCFF (2022) Lemma 4.1 (`lem:parallel-rings`)**:
At an envy-acyclic `EFX0` allocation `A` with `n ≥ 2` agents, `|A.pool| ≥ n - 1`, and no `PICycle`,
we have `|A.pool| = n - 1`, `A` is envy-free, and for every unallocated good `g ∈ A.pool`, the
`g`-champion edges form the SAME unique Hamiltonian cycle `a 0 → a 1 → ... → a (n - 1) → a 0`! -/
private lemma bcff_parallel_rings [Fintype ι] [DecidableEq ι] [Fintype γ] [DecidableEq γ]
    [LinearOrder α] (hn : 2 ≤ Fintype.card ι)
    {u : ι → Finset γ → α} (hsm : StrictMonotoneVal u)
    {A : PartialAlloc ι γ} (hEFX : IsEFX0 u A) (hacyc : EnvyAcyclic u A)
    (hno_pi : ∀ _C : PICycle u A, False)
    (hpool : Fintype.card ι ≤ A.pool.card + 1) :
    ∃ (hcard : A.pool.card + 1 = Fintype.card ι)
      (a : Fin (Fintype.card ι) ≃ ι)
      (g : Fin (Fintype.card ι - 1) ≃ A.pool),
      (∀ x y, ¬ Envies u A x y) ∧
      (∀ (k : Fin (Fintype.card ι)) (r : Fin (Fintype.card ι - 1)),
        ∃ M, Champions u A (g r).1 (a k) (a ⟨(k.val + 1) % Fintype.card ι, Nat.mod_lt _ (by omega)⟩) M) ∧
      (∀ (k j : Fin (Fintype.card ι)) (r : Fin (Fintype.card ι - 1)) (M : Finset γ),
        Champions u A (g r).1 (a k) (a j) M → (k.val + 1) % Fintype.card ι = j.val) := by
  classical
  let n := Fintype.card ι
  have hn_pos : 0 < n := by omega
  have : Nonempty ι := Fintype.card_pos_iff.mp hn_pos
  -- Step 1: Every agent is unenvied (`A` is envy-free) and `A.pool.card = n - 1`!
  have hunenv_gt : A.pool.card < (Finset.univ.filter (IsUnenvied u A)).card := by
    by_contra hle
    push Not at hle
    obtain ⟨C, _, _, _⟩ := exists_piCycle_of_pool_ge_sources hsm hEFX hacyc
      (S := Finset.univ.filter (IsUnenvied u A))
      (fun s hs => Finset.mem_filter.mpr ⟨Finset.mem_univ s, hs⟩) hle
    exact hno_pi C
  have hunenv_le : (Finset.univ.filter (IsUnenvied u A)).card ≤ n := by
    simpa [n] using Finset.card_le_univ (Finset.univ.filter (IsUnenvied u A))
  have hcard : A.pool.card + 1 = n := by omega
  have hunenv_eq : (Finset.univ.filter (IsUnenvied u A)).card = n := by omega
  have hnoenv : ∀ x y, ¬ Envies u A x y := by
    intro x y
    have hfilt_univ : Finset.univ.filter (IsUnenvied u A) = Finset.univ :=
      Finset.eq_univ_of_card _ (by simpa [n] using hunenv_eq)
    have hy : y ∈ Finset.univ.filter (IsUnenvied u A) := by rw [hfilt_univ]; exact Finset.mem_univ y
    exact (Finset.mem_filter.mp hy).2 x
  -- Step 2: Enumerate `A.pool` as `g : Fin (n - 1) ≃ A.pool` and build the initial rainbow path
  -- `c 0 ←_{g 0} c 1 ←_{g 1} ... ←_{g (n - 2)} c (n - 1)`!
  have hpool_eq : A.pool.card = n - 1 := by omega
  let g : Fin (n - 1) ≃ A.pool :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hpool_eq])).symm
  have hg_inj : Function.Injective (fun r : Fin (n - 1) => (g r).1) :=
    fun r₁ r₂ h => g.injective (Subtype.ext h)
  have hch_ex : ∀ (r : Fin (n - 1)) (x : ι), ∃ y T, Champions u A (g r).1 y x T :=
    fun r x => exists_champion hsm (g r).2 x
  choose ch chB hch using hch_ex
  let c0 : ι := Classical.arbitrary ι
  let cNat : ∀ m : ℕ, m < n → ι := fun m =>
    Nat.rec (fun _ => c0) (fun k ih hk => ch ⟨k, by omega⟩ (ih (by omega))) m
  have hcNat_step : ∀ k (hk : k < n - 1),
      Champions u A (g ⟨k, hk⟩).1 (cNat (k + 1) (by omega)) (cNat k (by omega))
        (chB ⟨k, hk⟩ (cNat k (by omega))) := fun k hk => hch ⟨k, hk⟩ (cNat k (by omega))
  have hcNat_inj : ∀ i j (hi : i < n) (hj : j < n), cNat i hi = cNat j hj → i = j := by
    intro i j hi hj heq
    by_contra hne
    wlog hlt : i < j generalizing i j
    · exact this j i hj hi heq.symm (Ne.symm hne) (by omega)
    let P : ℕ → Prop := fun d => 0 < d ∧ ∃ r : ℕ, ∃ hr : r + d < n, cNat r (by omega) = cNat (r + d) hr
    have hex_rep : ∃ d : ℕ, P d :=
      ⟨j - i, by omega, i, by omega, by simpa [Nat.add_sub_cancel' (le_of_lt hlt)] using heq⟩
    have : DecidablePred P := Classical.decPred P
    let d := Nat.find hex_rep
    have hd_spec : P d := Nat.find_spec hex_rep
    have hd_pos : 0 < d := hd_spec.1
    obtain ⟨r, hr, hreq⟩ := hd_spec.2
    let verts : List ι := List.ofFn (fun k : Fin d => cNat (r + d - k.val) (by omega))
    have hverts_len : verts.length = d := List.length_ofFn
    have hverts_nodup : verts.Nodup := by
      rw [List.nodup_iff_injective_getElem]
      intro k₁ k₂ hk
      have hk1 : k₁.val < d := by omega
      have hk2 : k₂.val < d := by omega
      have heq' : cNat (r + d - k₁.val) (by omega) = cNat (r + d - k₂.val) (by omega) := by
        simpa [verts] using hk
      by_contra hne_k
      have hne_v : k₁.val ≠ k₂.val := fun h => hne_k (Fin.ext h)
      rcases lt_or_gt_of_ne hne_v with h12 | h21
      · have hP : P (k₂.val - k₁.val) :=
          ⟨by omega, r + d - k₂.val, by omega, by
            have : r + d - k₂.val + (k₂.val - k₁.val) = r + d - k₁.val := by omega
            simpa [this] using heq'.symm⟩
        exact absurd (Nat.find_min' hex_rep hP) (by omega)
      · have hP : P (k₁.val - k₂.val) :=
          ⟨by omega, r + d - k₁.val, by omega, by
            have : r + d - k₁.val + (k₁.val - k₂.val) = r + d - k₂.val := by omega
            simpa [this] using heq'⟩
        exact absurd (Nat.find_min' hex_rep hP) (by omega)
    let C : PICycle u A := {
      verts := verts
      nodup := hverts_nodup
      pos_len := by omega
      newBundle := fun k => chB ⟨r + d - k.val - 1, by omega⟩ (cNat (r + d - k.val - 1) (by omega))
      optGood := fun k => some (g ⟨r + d - k.val - 1, by omega⟩).1
      improves := fun k => by
        have hst := hcNat_step (r + d - k.val - 1) (by omega)
        have hidx : r + d - k.val - 1 + 1 = r + d - k.val := by omega
        have hget : verts[k.val] = cNat (r + d - k.val) (by omega) := by simp [verts]
        rw [hget]
        simpa [hidx] using hst.2.2.1
      not_efx0_envied := fun k x y hy => (hcNat_step (r + d - k.val - 1) (by omega)).2.not_efx0_envied x y hy
      subset_next := fun k => by
        dsimp only
        have hst := hcNat_step (r + d - k.val - 1) (by omega)
        have hnxt : verts[(k.val + 1) % verts.length]'(Nat.mod_lt _ (by omega)) =
            cNat (r + d - k.val - 1) (by omega) := by
          by_cases hk1 : k.val + 1 < d
          · have hmod : (k.val + 1) % verts.length = k.val + 1 := Nat.mod_eq_of_lt (by omega)
            simp only [hmod, verts, List.getElem_ofFn, Nat.sub_sub]
          · have hkeq : k.val + 1 = verts.length := by omega
            have hmod : (k.val + 1) % verts.length = 0 := by rw [hkeq, Nat.mod_self]
            simp only [hmod, verts, List.getElem_ofFn, Nat.sub_zero]
            have hidx : r + d - k.val - 1 = r := by omega
            simp only [hidx]
            exact hreq.symm
        rw [hnxt]
        exact ⟨hst.1, hst.2.1⟩
      goods_inj := fun k₁ k₂ g' hg1 hg2 => by
        have hfin := hg_inj ((Option.some.inj hg1).trans (Option.some.inj hg2).symm)
        have hval := congrArg Fin.val hfin; dsimp only at hval
        exact Fin.ext (by omega)
    }
    exact hno_pi C
  let c : Fin n ≃ ι := Equiv.ofBijective (fun k : Fin n => cNat k.val k.isLt)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun k₁ k₂ h => Fin.ext (hcNat_inj k₁.val k₂.val k₁.isLt k₂.isLt h), by simp [n]⟩)
  -- Step 3: Key cyclic-elimination helper + single induction on `m : ℕ`!
  have hunique_of_prev : ∀ (m : ℕ), n - 1 ≤ m →
      (∀ k < m, ∃ T, Champions u A (g ⟨k % (n - 1), Nat.mod_lt _ (by omega)⟩).1
        (c ⟨(k + 1) % n, Nat.mod_lt _ hn_pos⟩) (c ⟨k % n, Nat.mod_lt _ hn_pos⟩) T) →
      ∀ (p : Fin n) (T : Finset γ),
        Champions u A (g ⟨m % (n - 1), Nat.mod_lt _ (by omega)⟩).1
          (c p) (c ⟨m % n, Nat.mod_lt _ hn_pos⟩) T →
        p.val = (m + 1) % n := by
    intro m hm hprev p T hcp
    by_contra hne_p
    let d : ℕ := (m % n + n - p.val) % n
    have hd_le : d ≤ n - 2 := by
      have hp := p.isLt
      have hmn : m % n < n := Nat.mod_lt m hn_pos
      have hd_lt : d < n := Nat.mod_lt _ hn_pos
      have hd_ne : d ≠ n - 1 := by
        intro hd_eq
        apply hne_p
        by_cases hle : p.val ≤ m % n
        · have : m % n + n - p.val = (m % n - p.val) + n := by omega
          have hd_v : d = m % n - p.val := by
            dsimp only [d]; rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          have : m % n = n - 1 ∧ p.val = 0 := by omega
          have hm1 : (m + 1) % n = 0 := by
            rw [Nat.add_mod, this.1]; simp [show n - 1 + 1 = n by omega]
          omega
        · have hd_v : d = m % n + n - p.val := by
            dsimp only [d]; exact Nat.mod_eq_of_lt (by omega)
          have hp_eq : p.val = m % n + 1 := by omega
          have hm1 : (m + 1) % n = m % n + 1 := by
            rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < n), Nat.mod_eq_of_lt (by omega)]
          omega
      omega
    have hmd_eq : (m - d) % n = p.val := by
      have hp := p.isLt
      have hmn : m % n < n := Nat.mod_lt m hn_pos
      have hsum1 : ((m - d) % n + d) % n = m % n := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.sub_add_cancel (by omega)]
      have hsum2 : (p.val + d) % n = m % n := by
        dsimp only [d]
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        have : p.val + (m % n + n - p.val) = m % n + n := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hmn]
      have h1 : (m - d) % n < n := Nat.mod_lt _ hn_pos
      by_cases ha : (m - d) % n + d < n <;> by_cases hb : p.val + d < n
      · rw [Nat.mod_eq_of_lt ha] at hsum1; rw [Nat.mod_eq_of_lt hb] at hsum2; omega
      · rw [Nat.mod_eq_of_lt ha] at hsum1
        have : (p.val + d) % n = p.val + d - n := by
          have hlt2 : p.val + d - n < n := by omega
          have heq : p.val + d = (p.val + d - n) + n := by omega
          conv_lhs => rw [heq]
          rw [Nat.add_mod_right, Nat.mod_eq_of_lt hlt2]
        rw [this] at hsum2; omega
      · rw [Nat.mod_eq_of_lt hb] at hsum2
        have : ((m - d) % n + d) % n = (m - d) % n + d - n := by
          have hlt2 : (m - d) % n + d - n < n := by omega
          have heq : (m - d) % n + d = ((m - d) % n + d - n) + n := by omega
          conv_lhs => rw [heq]
          rw [Nat.add_mod_right, Nat.mod_eq_of_lt hlt2]
        rw [this] at hsum1; omega
      · have hA : ((m - d) % n + d) % n = (m - d) % n + d - n := by
          have hlt2 : (m - d) % n + d - n < n := by omega
          have heq : (m - d) % n + d = ((m - d) % n + d - n) + n := by omega
          conv_lhs => rw [heq]
          rw [Nat.add_mod_right, Nat.mod_eq_of_lt hlt2]
        have hB : (p.val + d) % n = p.val + d - n := by
          have hlt2 : p.val + d - n < n := by omega
          have heq : p.val + d = (p.val + d - n) + n := by omega
          conv_lhs => rw [heq]
          rw [Nat.add_mod_right, Nat.mod_eq_of_lt hlt2]
        rw [hA] at hsum1; rw [hB] at hsum2; omega
    -- Choose champion bundles along the `d` steps `m - 1, ..., m - d`!
    have hstep_ex : ∀ t : Fin d, ∃ B,
        Champions u A (g ⟨(m - t.val - 1) % (n - 1), Nat.mod_lt _ (by omega)⟩).1
          (c ⟨(m - t.val) % n, Nat.mod_lt _ hn_pos⟩)
          (c ⟨(m - t.val - 1) % n, Nat.mod_lt _ hn_pos⟩) B := fun t => by
      have hk_lt : m - t.val - 1 < m := by omega
      have hidx : (m - t.val - 1) + 1 = m - t.val := by omega
      simpa [hidx] using hprev (m - t.val - 1) hk_lt
    choose stepB hstepB using hstep_ex
    let verts : List ι := List.ofFn (fun t : Fin (d + 1) => c ⟨(m - t.val) % n, Nat.mod_lt _ hn_pos⟩)
    have hvlen : verts.length = d + 1 := List.length_ofFn
    have hvnodup : verts.Nodup := by
      rw [List.nodup_iff_injective_getElem]
      intro t₁ t₂ ht
      have h1 : t₁.val < d + 1 := by omega
      have h2 : t₂.val < d + 1 := by omega
      have hmod : (m - t₁.val) % n = (m - t₂.val) % n := by
        dsimp only at ht
        have hget1 : verts[t₁.val] = c ⟨(m - t₁.val) % n, Nat.mod_lt _ hn_pos⟩ := by
          simp only [verts, List.getElem_ofFn]
        have hget2 : verts[t₂.val] = c ⟨(m - t₂.val) % n, Nat.mod_lt _ hn_pos⟩ := by
          simp only [verts, List.getElem_ofFn]
        rw [hget1, hget2] at ht
        exact congrArg Fin.val (c.injective ht)
      apply Fin.ext
      by_contra hne_t
      rcases lt_or_gt_of_ne hne_t with hlt12 | hlt21
      · have hdiv : n ∣ (m - t₁.val) - (m - t₂.val) := by
          exact (Nat.modEq_iff_dvd' (by omega)).mp hmod.symm
        have heq_sub : (m - t₁.val) - (m - t₂.val) = t₂.val - t₁.val := by omega
        rw [heq_sub] at hdiv
        have := Nat.le_of_dvd (by omega) hdiv
        omega
      · have hdiv : n ∣ (m - t₂.val) - (m - t₁.val) := by
          exact (Nat.modEq_iff_dvd' (by omega)).mp hmod
        have heq_sub : (m - t₂.val) - (m - t₁.val) = t₁.val - t₂.val := by omega
        rw [heq_sub] at hdiv
        have := Nat.le_of_dvd (by omega) hdiv
        omega
    let C : PICycle u A := {
      verts := verts
      nodup := hvnodup
      pos_len := by omega
      newBundle := fun t => if ht : t.val < d then stepB ⟨t.val, ht⟩ else T
      optGood := fun t =>
        if ht : t.val < d then some (g ⟨(m - t.val - 1) % (n - 1), Nat.mod_lt _ (by omega)⟩).1
        else some (g ⟨m % (n - 1), Nat.mod_lt _ (by omega)⟩).1
      improves := fun t => by
        have hget : verts[t.val] = c ⟨(m - t.val) % n, Nat.mod_lt _ hn_pos⟩ := by
          simp only [verts, List.getElem_ofFn]
        rw [hget]
        split_ifs with ht
        · exact (hstepB ⟨t.val, ht⟩).2.2.1
        · have hteq : t.val = d := by omega
          have hceq : c ⟨(m - t.val) % n, Nat.mod_lt _ hn_pos⟩ = c p := by
            congr 1; apply Fin.ext; dsimp only; rw [hteq]; exact hmd_eq
          rw [hceq]; exact hcp.2.2.1
      not_efx0_envied := fun t x y hy => by
        split_ifs at hy ⊢ with ht
        · exact (hstepB ⟨t.val, ht⟩).2.not_efx0_envied x y hy
        · exact hcp.2.not_efx0_envied x y hy
      subset_next := fun t => by
        dsimp only
        split_ifs with ht
        · have hmod : (t.val + 1) % verts.length = t.val + 1 := Nat.mod_eq_of_lt (by omega)
          have hnxt : verts[(t.val + 1) % verts.length]'(Nat.mod_lt _ (by omega)) =
              c ⟨(m - t.val - 1) % n, Nat.mod_lt _ hn_pos⟩ := by
            simp only [hmod, verts, List.getElem_ofFn, Nat.sub_sub]
          rw [hnxt]
          exact ⟨(hstepB ⟨t.val, ht⟩).1, (hstepB ⟨t.val, ht⟩).2.1⟩
        · have hteq : t.val + 1 = verts.length := by omega
          have hmod : (t.val + 1) % verts.length = 0 := by rw [hteq, Nat.mod_self]
          have hnxt : verts[(t.val + 1) % verts.length]'(Nat.mod_lt _ (by omega)) =
              c ⟨m % n, Nat.mod_lt _ hn_pos⟩ := by
            simp only [hmod, verts, List.getElem_ofFn, Nat.sub_zero]
          rw [hnxt]
          exact ⟨hcp.1, hcp.2.1⟩
      goods_inj := fun t₁ t₂ g' hg1 hg2 => by
        -- Map each `t` to its exponent `exp t ∈ {m, m - 1, ..., m - d}`!
        have hexp_eq : (if t₁.val < d then m - t₁.val - 1 else m) % (n - 1) =
            (if t₂.val < d then m - t₂.val - 1 else m) % (n - 1) := by
          split_ifs at hg1 hg2 ⊢ with h1 h2 h2
          · exact congrArg Fin.val (hg_inj ((Option.some.inj hg1).trans (Option.some.inj hg2).symm))
          · exact congrArg Fin.val (hg_inj ((Option.some.inj hg1).trans (Option.some.inj hg2).symm))
          · exact congrArg Fin.val (hg_inj ((Option.some.inj hg1).trans (Option.some.inj hg2).symm))
          · exact congrArg Fin.val (hg_inj ((Option.some.inj hg1).trans (Option.some.inj hg2).symm))
        let e1 := if t₁.val < d then m - t₁.val - 1 else m
        let e2 := if t₂.val < d then m - t₂.val - 1 else m
        have he12 : e1 = e2 := by
          by_contra hne_e
          rcases lt_or_gt_of_ne hne_e with hlt12 | hlt21
          · have hdiv : (n - 1) ∣ e2 - e1 := (Nat.modEq_iff_dvd' (le_of_lt hlt12)).mp hexp_eq
            have hle := Nat.le_of_dvd (by omega) hdiv
            dsimp only [e1, e2] at hle hlt12; split_ifs at hle hlt12 <;> omega
          · have hdiv : (n - 1) ∣ e1 - e2 := (Nat.modEq_iff_dvd' (le_of_lt hlt21)).mp hexp_eq.symm
            have hle := Nat.le_of_dvd (by omega) hdiv
            dsimp only [e1, e2] at hle hlt21; split_ifs at hle hlt21 <;> omega
        apply Fin.ext
        dsimp only [e1, e2] at he12
        have h1lt := t₁.isLt; have h2lt := t₂.isLt
        split_ifs at he12 <;> omega
    }
    exact hno_pi C
  have hall_m : ∀ m : ℕ, ∃ T,
      Champions u A (g ⟨m % (n - 1), Nat.mod_lt _ (by omega)⟩).1
        (c ⟨(m + 1) % n, Nat.mod_lt _ hn_pos⟩) (c ⟨m % n, Nat.mod_lt _ hn_pos⟩) T := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      by_cases hlt : m < n - 1
      · refine ⟨chB ⟨m, hlt⟩ (cNat m (by omega)), ?_⟩
        have hm1 : m % (n - 1) = m := Nat.mod_eq_of_lt hlt
        have hm2 : m % n = m := Nat.mod_eq_of_lt (by omega)
        have hm3 : (m + 1) % n = m + 1 := Nat.mod_eq_of_lt (by omega)
        simpa [c, hm1, hm2, hm3] using hcNat_step m hlt
      · obtain ⟨y, T, hcy⟩ := exists_champion hsm (g ⟨m % (n - 1), Nat.mod_lt _ (by omega)⟩).2
          (c ⟨m % n, Nat.mod_lt _ hn_pos⟩)
        have hp_eq := hunique_of_prev m (by omega) ih (c.symm y) T (by simpa using hcy)
        have hy_eq : y = c ⟨(m + 1) % n, Nat.mod_lt _ hn_pos⟩ := by
          rw [← c.apply_symm_apply y]
          congr 1; exact Fin.ext hp_eq
        exact ⟨T, hy_eq ▸ hcy⟩
  -- Step 4: Reverse cyclic order `a k = c ⟨(n - k.val) % n, _⟩` and read off existence + uniqueness via CRT!
  let revFin : Fin n ≃ Fin n :=
    { toFun := fun k => ⟨(n - k.val) % n, Nat.mod_lt _ hn_pos⟩
      invFun := fun k => ⟨(n - k.val) % n, Nat.mod_lt _ hn_pos⟩
      left_inv := fun k => by
        apply Fin.ext; dsimp only
        by_cases hk0 : k.val = 0
        · simp [hk0]
        · have hklt := k.isLt
          rw [Nat.mod_eq_of_lt (by omega : n - k.val < n)]
          have : n - (n - k.val) = k.val := by omega
          rw [this, Nat.mod_eq_of_lt hklt]
      right_inv := fun k => by
        apply Fin.ext; dsimp only
        by_cases hk0 : k.val = 0
        · simp [hk0]
        · have hklt := k.isLt
          rw [Nat.mod_eq_of_lt (by omega : n - k.val < n)]
          have : n - (n - k.val) = k.val := by omega
          rw [this, Nat.mod_eq_of_lt hklt] }
  let a : Fin n ≃ ι := revFin.trans c
  -- Explicit CRT witness: for any `j : Fin n` and `r : Fin (n - 1)`, find `m ≥ n - 1` with `m % n = j.val` and `m % (n - 1) = r.val`!
  have hcrt : ∀ (j : Fin n) (r : Fin (n - 1)),
      ∃ m : ℕ, n - 1 ≤ m ∧ m % n = j.val ∧ m % (n - 1) = r.val := by
    intro j r
    let q : ℕ := (r.val + (n - 1) - j.val % (n - 1)) % (n - 1)
    let m : ℕ := j.val + n * q + n * (n - 1)
    refine ⟨m, ?_, ?_, ?_⟩
    · have : n ≤ n * (n - 1) := Nat.le_mul_of_pos_right n (by omega)
      omega
    · dsimp only [m]
      rw [add_assoc, ← mul_add, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt j.isLt]
    · dsimp only [m]
      have hn_eq : n = (n - 1) + 1 := by omega
      have h1 : (j.val + n * q + n * (n - 1)) % (n - 1) = (j.val + q) % (n - 1) := by
        rw [Nat.add_mod, Nat.mul_mod_left, add_zero, Nat.mod_mod]
        have hnq : n * q = (n - 1) * q + q := by
          rw [← Nat.succ_mul, show (n - 1).succ = n by omega]
        rw [hnq, ← add_assoc, add_comm j.val ((n - 1) * q), add_assoc, Nat.mul_add_mod]
      rw [h1]
      have hj_lt : j.val % (n - 1) < n - 1 := Nat.mod_lt _ (by omega)
      have hsum : j.val % (n - 1) + (r.val + (n - 1) - j.val % (n - 1)) = r.val + (n - 1) := by omega
      have hq_mod : (j.val + q) % (n - 1) =
          (j.val % (n - 1) + (r.val + (n - 1) - j.val % (n - 1))) % (n - 1) := by
        dsimp only [q]
        rw [Nat.add_mod, Nat.mod_mod]
        conv_rhs => rw [Nat.add_mod, Nat.mod_mod]
      rw [hq_mod, hsum, Nat.add_mod_right, Nat.mod_eq_of_lt r.isLt]
  have hrev_succ : ∀ k : Fin n,
      ((revFin ⟨(k.val + 1) % n, Nat.mod_lt _ hn_pos⟩).val + 1) % n = (revFin k).val := by
    intro k
    change ((n - (k.val + 1) % n) % n + 1) % n = (n - k.val) % n
    have hk := k.isLt
    by_cases hk0 : k.val = 0
    · simp [hk0, show 1 % n = 1 by exact Nat.mod_eq_of_lt (by omega),
        show (n - 1) % n = n - 1 by exact Nat.mod_eq_of_lt (by omega),
        show n - 1 + 1 = n by omega]
    · by_cases hkl : k.val + 1 = n
      · rw [hkl, Nat.mod_self, Nat.sub_zero, Nat.mod_self, zero_add,
          Nat.mod_eq_of_lt (by omega : 1 < n)]
        have : n - k.val = 1 := by omega
        rw [this, Nat.mod_eq_of_lt (by omega : 1 < n)]
      · rw [Nat.mod_eq_of_lt (by omega : k.val + 1 < n),
          Nat.mod_eq_of_lt (by omega : n - (k.val + 1) < n),
          Nat.mod_eq_of_lt (by omega : n - k.val < n)]
        have : n - (k.val + 1) + 1 = n - k.val := by omega
        rw [this, Nat.mod_eq_of_lt (by omega : n - k.val < n)]
  refine ⟨hcard, a, g, hnoenv, ?_, ?_⟩
  · intro k r
    obtain ⟨m, _, hmn, hmr⟩ := hcrt (revFin ⟨(k.val + 1) % n, Nat.mod_lt _ hn_pos⟩) r
    obtain ⟨T, hT⟩ := hall_m m
    refine ⟨T, ?_⟩
    have hr_eq : (⟨m % (n - 1), Nat.mod_lt _ (by omega)⟩ : Fin (n - 1)) = r := Fin.ext hmr
    have hj_eq : (⟨m % n, Nat.mod_lt _ hn_pos⟩ : Fin n) = revFin ⟨(k.val + 1) % n, Nat.mod_lt _ hn_pos⟩ :=
      Fin.ext hmn
    have hk_eq : (⟨(m + 1) % n, Nat.mod_lt _ hn_pos⟩ : Fin n) = revFin k := by
      apply Fin.ext; dsimp only
      have h1 : (m + 1) % n = (m % n + 1) % n := by
        rw [Nat.add_mod]; conv_rhs => rw [Nat.add_mod, Nat.mod_mod]
      rw [h1, hmn]
      exact hrev_succ k
    rw [hr_eq, hj_eq, hk_eq] at hT
    exact hT
  · intro k j r M hch_kj
    obtain ⟨m, hm_ge, hmn, hmr⟩ := hcrt (revFin j) r
    have hch_m : Champions u A (g ⟨m % (n - 1), Nat.mod_lt _ (by omega)⟩).1
        (c (revFin k)) (c ⟨m % n, Nat.mod_lt _ hn_pos⟩) M := by
      have hr_eq : (⟨m % (n - 1), Nat.mod_lt _ (by omega)⟩ : Fin (n - 1)) = r := Fin.ext hmr
      have hj_eq : (⟨m % n, Nat.mod_lt _ hn_pos⟩ : Fin n) = revFin j := Fin.ext hmn
      rw [hr_eq, hj_eq]
      exact hch_kj
    have hval := hunique_of_prev m hm_ge (fun k' _ => hall_m k') (revFin k) M hch_m
    have h1 : (revFin k).val = ((revFin j).val + 1) % n := by
      have hstep : (m + 1) % n = (m % n + 1) % n := by
        rw [Nat.add_mod]; conv_rhs => rw [Nat.add_mod, Nat.mod_mod]
      rw [hval, hstep, hmn]
    have h2 := hrev_succ k
    have hrev_eq : revFin j = revFin ⟨(k.val + 1) % n, Nat.mod_lt _ hn_pos⟩ := by
      apply Fin.ext
      have hlj := (revFin j).isLt
      have hlk := (revFin ⟨(k.val + 1) % n, Nat.mod_lt _ hn_pos⟩).isLt
      have heq_mod : ((revFin j).val + 1) % n = ((revFin ⟨(k.val + 1) % n, Nat.mod_lt _ hn_pos⟩).val + 1) % n :=
        h1.symm.trans h2.symm
      by_cases ha : (revFin j).val + 1 < n <;> by_cases hb : (revFin ⟨(k.val + 1) % n, Nat.mod_lt _ hn_pos⟩).val + 1 < n
      · rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at heq_mod; omega
      · have : (revFin ⟨(k.val + 1) % n, Nat.mod_lt _ hn_pos⟩).val + 1 = n := by omega
        rw [Nat.mod_eq_of_lt ha, this, Nat.mod_self] at heq_mod; omega
      · have : (revFin j).val + 1 = n := by omega
        rw [this, Nat.mod_self, Nat.mod_eq_of_lt hb] at heq_mod; omega
      · omega
    exact (congrArg Fin.val (revFin.injective hrev_eq)).symm

/-- **Berger–Cohen–Feldman–Fiat (2022) — Pareto-Dominating EFX-Safe `n - 2` Lemma**:
For any strictly monotone, non-degenerate, strictly cancelable valuation `u` on `n ≥ 2` agents,
every partial `EFX0` allocation `A` with `|A.pool| ≥ n - 1` admits a partial `EFX0` allocation
`B` that BOTH Pareto-dominates `A` AND satisfies `IsEFX0Safe u A B`!
Crucially used by Ghosal et al. (AAAI 2025) to prove `k - 2` charity for `k` agent types! -/
theorem exists_paretoDominates_efxSafe_of_card_pool_ge_n_sub_one
    [Fintype ι] [DecidableEq ι] [Fintype γ] [DecidableEq γ] [LinearOrder α]
    (hn : 2 ≤ Fintype.card ι)
    {u : ι → Finset γ → α}
    (hsm : StrictMonotoneVal u) (hsc : StrictCancelableVal u)
    {A : PartialAlloc ι γ} (hEFX : IsEFX0 u A)
    (hpool : Fintype.card ι ≤ A.pool.card + 1) :
    ∃ B : PartialAlloc ι γ,
      IsEFX0 u B ∧ ParetoDominates u A B ∧ IsEFX0Safe u A B := by
  classical
  by_contra hno
  push Not at hno
  let n := Fintype.card ι
  have hn_pos : 0 < n := by omega
  -- 1. No envy cycle in `A`!
  have hacyc : EnvyAcyclic u A := by
    intro w hloop
    obtain ⟨c, hnodup, hlen2, hcyc⟩ := exists_simple_cycle_of_transGen (envies_irrefl u A) hloop
    let B := rotateCycle A c
    have hge := rotateCycle_le hnodup hcyc
    have hB_safe : IsEFX0Safe u A B := fun x y h hh => hEFX x _ h hh
    have hB_EFX : IsEFX0 u B := fun x y h hh => le_trans (hB_safe x y h hh) (hge x)
    have hlt0 := rotateCycle_lt_of_mem hnodup hcyc (List.getElem_mem (show 0 < c.length by omega))
    exact hno B hB_EFX ⟨hge, c[0]'(by omega), hlt0⟩ hB_safe
  -- 2. No `PICycle` in `A`!
  have hno_pi : ∀ C : PICycle u A, False := fun C => by
    obtain ⟨B, hB_EFX, hpd, hB_safe⟩ := exists_paretoDominates_efxSafe_of_piCycle hEFX C
    exact hno B hB_EFX hpd hB_safe
  -- 3. `NoPoolEnvy u A`!
  have hnoPool : NoPoolEnvy u A := by
    by_contra hnp
    unfold NoPoolEnvy at hnp; push Not at hnp
    obtain ⟨i0, hi0⟩ := hnp
    obtain ⟨x, T, hT_mes⟩ := exists_isMES (A := A) (S := A.pool) ⟨i0, hi0⟩
    have hx_lt : u x (A.bundle x) < u x T := hT_mes.2.1
    have hT_disj : ∀ y, y ≠ x → Disjoint T (A.bundle y) := fun y _ =>
      Disjoint.mono_left hT_mes.1 (A.disjoint_bundle_pool y).symm
    let B := A.replaceBundle x T hT_disj
    have hB_ge : ∀ y, u y (A.bundle y) ≤ u y (B.bundle y) := fun y => by
      by_cases hy : y = x
      · subst hy; simpa [B] using le_of_lt hx_lt
      · simp [B, hy]
    have hB_safe : IsEFX0Safe u A B := by
      intro a b h hh
      by_cases hb : b = x
      · subst hb; simp only [B, PartialAlloc.bundle_replaceBundle_self] at hh ⊢
        exact hT_mes.not_efx0_envied a h hh
      · simp only [B, PartialAlloc.bundle_replaceBundle_ne _ _ _ _ hb] at hh ⊢
        exact hEFX a b h hh
    have hB_EFX : IsEFX0 u B := fun a b h hh => le_trans (hB_safe a b h hh) (hB_ge a)
    exact hno B hB_EFX ⟨hB_ge, x, by simpa [B] using hx_lt⟩ hB_safe
  -- 4. Apply BCFF Parallel Rings (`lem:parallel-rings`)!
  obtain ⟨hcard, a, g, hnoenv, hpar_ex, hpar_uniq⟩ :=
    bcff_parallel_rings hn hsm hEFX hacyc hno_pi hpool
  choose parM hparM using hpar_ex
  -- Fix `g0 = g 0` and decompose every `A.bundle (a j) = T j ⊔ B j` along the `g0`-cycle!
  let r0 : Fin (n - 1) := ⟨0, by omega⟩
  let g0 : γ := (g r0).1
  let prevIdx : Fin n → Fin n := fun j => ⟨(j.val + n - 1) % n, Nat.mod_lt _ hn_pos⟩
  have hprev_succ : ∀ j : Fin n, ((prevIdx j).val + 1) % n = j.val := fun j => by
    dsimp only [prevIdx]
    have hj := j.isLt
    by_cases hj0 : j.val = 0
    · simp [hj0, show n - 1 + 1 = n by omega]
    · have : j.val + n - 1 = (j.val - 1) + n := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : j.val - 1 < n)]
      rw [show j.val - 1 + 1 = j.val by omega, Nat.mod_eq_of_lt hj]
  let M0 : Fin n → Finset γ := fun j => parM (prevIdx j) r0
  have hM0_champ : ∀ j : Fin n, Champions u A g0 (a (prevIdx j)) (a j) (M0 j) := fun j => by
    have h := hparM (prevIdx j) r0
    have hidx : (⟨((prevIdx j).val + 1) % n, Nat.mod_lt _ hn_pos⟩ : Fin n) = j := Fin.ext (hprev_succ j)
    rw [hidx] at h
    exact h
  -- Decompose `A.bundle (a j) = T j ⊔ B j` using `g0`-champion `a (prevIdx j) → a j`!
  let T : Fin n → Finset γ := fun j => M0 j \ {g0}
  let Bot : Fin n → Finset γ := fun j => A.bundle (a j) \ T j
  have hM0_decomp : ∀ j : Fin n,
      g0 ∈ M0 j ∧ T j ⊂ A.bundle (a j) ∧ (Bot j).Nonempty ∧ insert g0 (T j) = M0 j := by
    intro j
    have hch := hM0_champ j
    have hno_self : ¬ Champions u A g0 (a j) (a j) (M0 j) := fun hself => by
      have hu := hpar_uniq j j r0 (M0 j) hself
      have hj := j.isLt
      by_cases hjl : j.val + 1 < n
      · rw [Nat.mod_eq_of_lt hjl] at hu; omega
      · have : j.val + 1 = n := by omega
        rw [this, Nat.mod_self] at hu; omega
    have hg0_mem : g0 ∈ M0 j := by
      by_contra hnot
      have hsub : M0 j ⊆ A.bundle (a j) := fun z hz => by
        rcases Finset.mem_insert.mp (hch.2.1 hz) with rfl | hzb
        · exact absurd hz hnot
        · exact hzb
      have hle : u (a (prevIdx j)) (M0 j) ≤ u (a (prevIdx j)) (A.bundle (a (prevIdx j))) :=
        le_trans (hsm.monotone _ hsub) (not_lt.mp (hnoenv (a (prevIdx j)) (a j)))
      exact not_le_of_gt hch.2.2.1 hle
    have hT_sub : T j ⊆ A.bundle (a j) := fun z hz => by
      rcases Finset.mem_insert.mp (hch.2.1 (Finset.mem_sdiff.mp hz).1) with rfl | hzb
      · exact absurd (Finset.mem_singleton_self g0) (Finset.mem_sdiff.mp hz).2
      · exact hzb
    have hT_ssub : T j ⊂ A.bundle (a j) := by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨hT_sub, fun heq => ?_⟩
      -- If `T j = A.bundle (a j)`, then `M0 j = insert g0 (A.bundle (a j))`, so `a j` ITSELF envies `M0 j`!
      have hM_eq : M0 j = insert g0 (A.bundle (a j)) := by
        rw [← heq]
        ext z; simp only [T, Finset.mem_insert, Finset.mem_sdiff, Finset.mem_singleton]
        constructor
        · intro hz
          by_cases hzg : z = g0
          · exact Or.inl hzg
          · exact Or.inr ⟨hz, hzg⟩
        · rintro (rfl | ⟨hz, _⟩)
          · exact hg0_mem
          · exact hz
      have hlt_self : u (a j) (A.bundle (a j)) < u (a j) (M0 j) := by
        rw [hM_eq]
        exact hsm (a j) (Finset.ssubset_insert (A.not_mem_bundle_of_mem_pool (g r0).2 (a j)))
      exact hno_self ⟨hch.1, hch.2.1, hlt_self, hch.2.2.2⟩
    have hBot_ne : (Bot j).Nonempty := Finset.sdiff_nonempty.mpr (fun h =>
      (Finset.ssubset_iff_subset_ne.mp hT_ssub).2 (Finset.Subset.antisymm hT_sub h))
    have hins : insert g0 (T j) = M0 j := by
      ext z; simp only [T, Finset.mem_insert, Finset.mem_sdiff, Finset.mem_singleton]
      constructor
      · rintro (rfl | ⟨hz, _⟩)
        · exact hg0_mem
        · exact hz
      · intro hz
        by_cases hzg : z = g0
        · exact Or.inl hzg
        · exact Or.inr ⟨hz, hzg⟩
    exact ⟨hg0_mem, hT_ssub, hBot_ne, hins⟩
  have hT_union_Bot : ∀ j : Fin n, T j ∪ Bot j = A.bundle (a j) := fun j =>
    Finset.union_sdiff_of_subset (hM0_decomp j).2.1.subset
  have hdisj_TB : ∀ j : Fin n, Disjoint (T j) (Bot j) := fun j => Finset.disjoint_sdiff
  have hg0_not_T : ∀ j : Fin n, g0 ∉ T j := fun j h => (Finset.mem_sdiff.mp h).2 (Finset.mem_singleton_self g0)
  have hdisj_T_Bot0 : ∀ j : Fin n, Disjoint (T j) (Bot ⟨0, hn_pos⟩) := fun j => by
    by_cases hj0 : j = ⟨0, hn_pos⟩
    · subst hj0; exact hdisj_TB _
    · have hne : a j ≠ a ⟨0, hn_pos⟩ := fun h => hj0 (a.injective h)
      exact (A.pairwise_disjoint hne).mono (hM0_decomp j).2.1.subset Finset.sdiff_subset
  -- 5. **BCFF Key Inequality (`obs:T_k<T_j`)**: if `(k + 1) % n ≠ j`, then `u (a k) (T j) < u (a k) (T ((k + 1) % n))`!
  have hT_lt : ∀ (k j : Fin n), (k.val + 1) % n ≠ j.val →
      u (a k) (T j) < u (a k) (T ⟨(k.val + 1) % n, Nat.mod_lt _ hn_pos⟩) := by
    intro k j hne
    have hnot_env : u (a k) (M0 j) ≤ u (a k) (A.bundle (a k)) := by
      by_contra hlt
      push Not at hlt
      have hch_kj : Champions u A g0 (a k) (a j) (M0 j) :=
        ⟨(hM0_champ j).1, (hM0_champ j).2.1, hlt, (hM0_champ j).2.2.2⟩
      exact hne (hpar_uniq k j r0 (M0 j) hch_kj)
    have hsucc_eq : prevIdx ⟨(k.val + 1) % n, Nat.mod_lt _ hn_pos⟩ = k := by
      apply Fin.ext; dsimp only [prevIdx]
      have hk := k.isLt
      by_cases hkl : k.val + 1 < n
      · rw [Nat.mod_eq_of_lt hkl]
        have : k.val + 1 + n - 1 = k.val + n := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hk]
      · have : k.val + 1 = n := by omega
        rw [this, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega : n - 1 < n)]; omega
    have hlt_succ : u (a k) (A.bundle (a k)) < u (a k) (M0 ⟨(k.val + 1) % n, Nat.mod_lt _ hn_pos⟩) := by
      have h := (hM0_champ ⟨(k.val + 1) % n, Nat.mod_lt _ hn_pos⟩).2.2.1
      rwa [hsucc_eq] at h
    have hlt_M : u (a k) (insert g0 (T j)) <
        u (a k) (insert g0 (T ⟨(k.val + 1) % n, Nat.mod_lt _ hn_pos⟩)) := by
      rw [(hM0_decomp j).2.2.2, (hM0_decomp ⟨(k.val + 1) % n, Nat.mod_lt _ hn_pos⟩).2.2.2]
      exact lt_of_le_of_lt hnot_env hlt_succ
    exact (hsc (a k) (T j) (T ⟨(k.val + 1) % n, Nat.mod_lt _ hn_pos⟩) g0 (hg0_not_T j) (hg0_not_T _)).mp hlt_M
  -- 6. `a (n - 1)` NEVER envies `T j ∪ Bot 0` for any `j ≠ 0`!
  have hlast_not_env : ∀ j : Fin n, 0 < j.val →
      u (a ⟨n - 1, by omega⟩) (T j ∪ Bot ⟨0, hn_pos⟩) ≤
        u (a ⟨n - 1, by omega⟩) (A.bundle (a ⟨n - 1, by omega⟩)) := by
    intro j hj
    have hne : ((n - 1) + 1) % n ≠ j.val := by
      have : n - 1 + 1 = n := by omega
      rw [this, Nat.mod_self]; omega
    have hlt1 := hT_lt ⟨n - 1, by omega⟩ j hne
    have hmod0 : (⟨(n - 1 + 1) % n, Nat.mod_lt _ hn_pos⟩ : Fin n) = ⟨0, hn_pos⟩ := by
      apply Fin.ext; dsimp only; rw [show n - 1 + 1 = n by omega, Nat.mod_self]
    rw [hmod0] at hlt1
    have hlt2 := (hsc.union_lt_iff (a ⟨n - 1, by omega⟩) (hdisj_T_Bot0 j) (hdisj_T_Bot0 ⟨0, hn_pos⟩)).mpr hlt1
    rw [hT_union_Bot ⟨0, hn_pos⟩] at hlt2
    exact le_of_lt (lt_of_lt_of_le hlt2 (not_lt.mp (hnoenv (a ⟨n - 1, by omega⟩) (a ⟨0, hn_pos⟩))))
  -- 7. **BCFF `lem:alg_start`**: `T 1 ∪ Bot 0` is envied by `a 0`!
  have hstart_env : ∃ k : Fin n, ∃ Z, IsMES u A (T ⟨1, by omega⟩ ∪ Bot ⟨0, hn_pos⟩) (a k) Z := by
    have hne : (0 + 1) % n ≠ 0 := by rw [Nat.mod_eq_of_lt (by omega : 1 < n)]; omega
    have hlt1 := hT_lt ⟨0, hn_pos⟩ ⟨0, hn_pos⟩ hne
    have hmod1 : (⟨(0 + 1) % n, Nat.mod_lt _ hn_pos⟩ : Fin n) = ⟨1, by omega⟩ := by
      apply Fin.ext; dsimp only; exact Nat.mod_eq_of_lt (by omega)
    rw [hmod1] at hlt1
    have hlt2 := (hsc.union_lt_iff (a ⟨0, hn_pos⟩) (hdisj_T_Bot0 ⟨0, hn_pos⟩) (hdisj_T_Bot0 ⟨1, by omega⟩)).mpr hlt1
    rw [hT_union_Bot ⟨0, hn_pos⟩] at hlt2
    obtain ⟨x, Z, hZ_mes⟩ := exists_isMES (A := A) (S := T ⟨1, by omega⟩ ∪ Bot ⟨0, hn_pos⟩) ⟨a ⟨0, hn_pos⟩, hlt2⟩
    exact ⟨a.symm x, Z, by simpa using hZ_mes⟩
  -- 8. **BCFF `thm:good-edge-or-external`**: downward induction on `n - 1 - j.val` gives a good `Bot 0`-edge `k < j`!
  have hgood_edge : ∃ (k j : Fin n) (Z : Finset γ),
      k.val < j.val ∧ IsMES u A (T j ∪ Bot ⟨0, hn_pos⟩) (a k) Z := by
    suffices hind : ∀ d : ℕ, ∀ j : Fin n, 0 < j.val → n - 1 - j.val = d →
        (∃ k : Fin n, ∃ Z, IsMES u A (T j ∪ Bot ⟨0, hn_pos⟩) (a k) Z) →
        ∃ (k' j' : Fin n) (Z' : Finset γ),
          k'.val < j'.val ∧ IsMES u A (T j' ∪ Bot ⟨0, hn_pos⟩) (a k') Z' by
      exact hind (n - 1 - 1) ⟨1, by omega⟩ Nat.zero_lt_one rfl hstart_env
    intro d
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro j hj hd_eq ⟨k, Z, hZ_mes⟩
      have hk_lt : u (a k) (A.bundle (a k)) < u (a k) Z := hZ_mes.2.1
      by_cases hkj : k.val < j.val
      · exact ⟨k, j, Z, hkj, hZ_mes⟩
      · -- First show `k.val < n - 1` (since `a (n - 1)` never envies `T j ∪ Bot 0`!)
        have hk_lt_last : k.val < n - 1 := by
          have hkle := k.isLt
          by_contra hge
          have hkeq : k = ⟨n - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
          rw [hkeq] at hk_lt
          have hle1 : u (a ⟨n - 1, by omega⟩) Z ≤ u (a ⟨n - 1, by omega⟩) (T j ∪ Bot ⟨0, hn_pos⟩) :=
            hsm.monotone _ hZ_mes.1
          exact not_le_of_gt (lt_of_lt_of_le hk_lt hle1) (hlast_not_env j hj)
        -- Step: `j.val ≤ k.val < n - 1`, so `(k + 1) % n = k + 1 ≠ j.val`, giving `T j <_{a k} T (k + 1)`!
        have hne_kj : (k.val + 1) % n ≠ j.val := by
          rw [Nat.mod_eq_of_lt (by omega : k.val + 1 < n)]; omega
        have hlt_T := hT_lt k j hne_kj
        have hmod_k1 : (⟨(k.val + 1) % n, Nat.mod_lt _ hn_pos⟩ : Fin n) = ⟨k.val + 1, by omega⟩ := by
          apply Fin.ext; dsimp only; exact Nat.mod_eq_of_lt (by omega)
        rw [hmod_k1] at hlt_T
        have hlt_U := (hsc.union_lt_iff (a k) (hdisj_T_Bot0 j) (hdisj_T_Bot0 ⟨k.val + 1, by omega⟩)).mpr hlt_T
        have hk_env_next : u (a k) (A.bundle (a k)) < u (a k) (T ⟨k.val + 1, by omega⟩ ∪ Bot ⟨0, hn_pos⟩) :=
          lt_trans (lt_of_lt_of_le hk_lt (hsm.monotone _ hZ_mes.1)) hlt_U
        obtain ⟨x', Z', hZ'_mes⟩ := exists_isMES (A := A) (S := T ⟨k.val + 1, by omega⟩ ∪ Bot ⟨0, hn_pos⟩)
          ⟨a k, hk_env_next⟩
        exact ih (n - 1 - (k.val + 1)) (by omega) ⟨k.val + 1, by omega⟩ (Nat.zero_lt_succ k.val) rfl
          ⟨a.symm x', Z', by simpa using hZ'_mes⟩
  -- 9. Close the BCFF Pareto-improvable cycle with `k < j` and `Z ⊆ T j ∪ Bot 0`!
  obtain ⟨k, j, Z, hkj, hZ_mes⟩ := hgood_edge
  have hk_lt : u (a k) (A.bundle (a k)) < u (a k) Z := hZ_mes.2.1
  have hj_lt : j.val < n := j.isLt
  -- Map each parallel-step index `i` (`i < k` OR `j ≤ i < n - 1`) injectively to `{1, ..., n - 2}`!
  let rOf : Fin n → Fin (n - 1) := fun i =>
    if hi1 : i.val < k.val then ⟨i.val + 1, by omega⟩
    else if hi2 : j.val ≤ i.val ∧ i.val < n - 1 then ⟨k.val + 1 + (i.val - j.val), by omega⟩
    else r0
  have hrOf_ne_r0 : ∀ i : Fin n, (i.val < k.val ∨ (j.val ≤ i.val ∧ i.val < n - 1)) → rOf i ≠ r0 := by
    intro i hi h
    have hval := congrArg Fin.val h
    dsimp only [rOf, r0] at hval
    split_ifs at hval <;> (dsimp only at hval; omega)
  have hrOf_inj : ∀ i₁ i₂ : Fin n,
      (i₁.val < k.val ∨ (j.val ≤ i₁.val ∧ i₁.val < n - 1)) →
      (i₂.val < k.val ∨ (j.val ≤ i₂.val ∧ i₂.val < n - 1)) →
      rOf i₁ = rOf i₂ → i₁ = i₂ := by
    intro i₁ i₂ h1 h2 heq
    have hval := congrArg Fin.val heq
    dsimp only [rOf] at hval
    apply Fin.ext
    split_ifs at hval <;> (try dsimp only at hval) <;> omega
  -- Define the new bundle assignment `newB : ι → Finset γ` via `a.symm`!
  let newB_idx : Fin n → Finset γ := fun i =>
    if i.val = k.val then Z
    else if i.val = n - 1 then M0 ⟨0, hn_pos⟩
    else if i.val < k.val ∨ (j.val ≤ i.val ∧ i.val < n - 1) then parM i (rOf i)
    else A.bundle (a i)
  let newB : ι → Finset γ := fun x => newB_idx (a.symm x)
  have hnewB_a : ∀ i : Fin n, newB (a i) = newB_idx i := fun i => by simp [newB]
  -- Helper: classify every item `x ∈ newB_idx i`!
  have hdisj_idx : ∀ i₁ i₂ : Fin n, i₁ ≠ i₂ → Disjoint (newB_idx i₁) (newB_idx i₂) := by
    have hclass : ∀ (i : Fin n) (x : γ), x ∈ newB_idx i →
        (i.val = k.val ∧ (x ∈ T j ∨ x ∈ Bot ⟨0, hn_pos⟩)) ∨
        (i.val = n - 1 ∧ (x = g0 ∨ x ∈ T ⟨0, hn_pos⟩)) ∨
        (∃ hi3 : i.val < k.val ∨ (j.val ≤ i.val ∧ i.val < n - 1),
          (x = (g (rOf i)).1 ∨ x ∈ A.bundle (a ⟨i.val + 1, by omega⟩))) ∨
        ((k.val < i.val ∧ i.val < j.val) ∧ x ∈ A.bundle (a i)) := by
      intro i x hx
      dsimp only [newB_idx] at hx
      split_ifs at hx with h1 h2 h3
      · left; exact ⟨h1, Finset.mem_union.mp (hZ_mes.1 hx)⟩
      · right; left
        have hsub := (hM0_decomp ⟨0, hn_pos⟩).2.2.2
        rw [← hsub] at hx
        exact ⟨h2, Finset.mem_insert.mp hx⟩
      · right; right; left
        have hch := hparM i (rOf i)
        have hmod : (⟨(i.val + 1) % n, Nat.mod_lt _ hn_pos⟩ : Fin n) = ⟨i.val + 1, by omega⟩ := by
          apply Fin.ext; dsimp only; exact Nat.mod_eq_of_lt (by omega)
        rw [hmod] at hch
        exact ⟨h3, Finset.mem_insert.mp (hch.2.1 hx)⟩
      · right; right; right
        have hi_lt := i.isLt
        exact ⟨by omega, hx⟩
    have hnot_pool_bundle : ∀ (idx : Fin n) (r : Fin (n - 1)) (x : γ),
        x ∈ A.bundle (a idx) → x ≠ (g r).1 := fun idx r x hx heq =>
      A.not_mem_bundle_of_mem_pool (g r).2 (a idx) (heq ▸ hx)
    have hdisj_ab : ∀ (s₁ s₂ : Fin n) (x : γ),
        x ∈ A.bundle (a s₁) → x ∈ A.bundle (a s₂) → s₁ = s₂ := fun s₁ s₂ x h1 h2 => by
      by_contra hne
      exact Finset.disjoint_left.mp (A.pairwise_disjoint (fun h => hne (a.injective h))) h1 h2
    intro i₁ i₂ hne
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    have hne_val : i₁.val ≠ i₂.val := fun h => hne (Fin.ext h)
    rcases hclass i₁ x hx1 with ⟨hk1, hTB1⟩ | ⟨hn1, hgT1⟩ | ⟨hp1, hgp1⟩ | ⟨hm1, hb1⟩ <;>
    rcases hclass i₂ x hx2 with ⟨hk2, hTB2⟩ | ⟨hn2, hgT2⟩ | ⟨hp2, hgp2⟩ | ⟨hm2, hb2⟩
    · omega
    · rcases hTB1 with hxTj | hxB0 <;> rcases hgT2 with rfl | hxT0
      · exact hnot_pool_bundle j r0 g0 ((hM0_decomp j).2.1.subset hxTj) rfl
      · have := hdisj_ab j ⟨0, hn_pos⟩ x ((hM0_decomp j).2.1.subset hxTj) ((hM0_decomp ⟨0, hn_pos⟩).2.1.subset hxT0)
        have := congrArg Fin.val this; dsimp only at this; omega
      · exact hnot_pool_bundle ⟨0, hn_pos⟩ r0 g0 (Finset.sdiff_subset hxB0) rfl
      · exact Finset.disjoint_left.mp (hdisj_TB ⟨0, hn_pos⟩) hxT0 hxB0
    · rcases hTB1 with hxTj | hxB0 <;> rcases hgp2 with rfl | hxA2
      · exact hnot_pool_bundle j (rOf i₂) _ ((hM0_decomp j).2.1.subset hxTj) rfl
      · have := congrArg Fin.val (hdisj_ab j ⟨i₂.val + 1, by omega⟩ x ((hM0_decomp j).2.1.subset hxTj) hxA2)
        dsimp only at this; omega
      · exact hnot_pool_bundle ⟨0, hn_pos⟩ (rOf i₂) _ (Finset.sdiff_subset hxB0) rfl
      · have := congrArg Fin.val (hdisj_ab ⟨0, hn_pos⟩ ⟨i₂.val + 1, by omega⟩ x (Finset.sdiff_subset hxB0) hxA2)
        dsimp only at this; omega
    · rcases hTB1 with hxTj | hxB0
      · have := congrArg Fin.val (hdisj_ab j i₂ x ((hM0_decomp j).2.1.subset hxTj) hb2)
        omega
      · have := congrArg Fin.val (hdisj_ab ⟨0, hn_pos⟩ i₂ x (Finset.sdiff_subset hxB0) hb2)
        dsimp only at this; omega
    · rcases hgT1 with rfl | hxT0 <;> rcases hTB2 with hxTj | hxB0
      · exact hnot_pool_bundle j r0 g0 ((hM0_decomp j).2.1.subset hxTj) rfl
      · exact hnot_pool_bundle ⟨0, hn_pos⟩ r0 g0 (Finset.sdiff_subset hxB0) rfl
      · have := congrArg Fin.val (hdisj_ab ⟨0, hn_pos⟩ j x ((hM0_decomp ⟨0, hn_pos⟩).2.1.subset hxT0)
          ((hM0_decomp j).2.1.subset hxTj))
        dsimp only at this; omega
      · exact Finset.disjoint_left.mp (hdisj_TB ⟨0, hn_pos⟩) hxT0 hxB0
    · omega
    · rcases hgT1 with rfl | hxT0 <;> rcases hgp2 with hge | hxA2
      · exact hrOf_ne_r0 i₂ hp2 (g.injective (Subtype.ext hge.symm))
      · exact hnot_pool_bundle ⟨i₂.val + 1, by omega⟩ r0 g0 hxA2 rfl
      · exact hnot_pool_bundle ⟨0, hn_pos⟩ (rOf i₂) _ ((hM0_decomp ⟨0, hn_pos⟩).2.1.subset hxT0) hge
      · have := congrArg Fin.val (hdisj_ab ⟨0, hn_pos⟩ ⟨i₂.val + 1, by omega⟩ x
          ((hM0_decomp ⟨0, hn_pos⟩).2.1.subset hxT0) hxA2)
        dsimp only at this; omega
    · rcases hgT1 with rfl | hxT0
      · exact hnot_pool_bundle i₂ r0 g0 hb2 rfl
      · have := congrArg Fin.val (hdisj_ab ⟨0, hn_pos⟩ i₂ x ((hM0_decomp ⟨0, hn_pos⟩).2.1.subset hxT0) hb2)
        dsimp only at this; omega
    · rcases hgp1 with rfl | hxA1 <;> rcases hTB2 with hxTj | hxB0
      · exact hnot_pool_bundle j (rOf i₁) _ ((hM0_decomp j).2.1.subset hxTj) rfl
      · exact hnot_pool_bundle ⟨0, hn_pos⟩ (rOf i₁) _ (Finset.sdiff_subset hxB0) rfl
      · have := congrArg Fin.val (hdisj_ab ⟨i₁.val + 1, by omega⟩ j x hxA1 ((hM0_decomp j).2.1.subset hxTj))
        dsimp only at this; omega
      · have := congrArg Fin.val (hdisj_ab ⟨i₁.val + 1, by omega⟩ ⟨0, hn_pos⟩ x hxA1 (Finset.sdiff_subset hxB0))
        dsimp only at this; omega
    · rcases hgp1 with hge | hxA1 <;> rcases hgT2 with rfl | hxT0
      · exact hrOf_ne_r0 i₁ hp1 (g.injective (Subtype.ext hge.symm))
      · exact hnot_pool_bundle ⟨0, hn_pos⟩ (rOf i₁) _ ((hM0_decomp ⟨0, hn_pos⟩).2.1.subset hxT0) hge
      · exact hnot_pool_bundle ⟨i₁.val + 1, by omega⟩ r0 g0 hxA1 rfl
      · have := congrArg Fin.val (hdisj_ab ⟨i₁.val + 1, by omega⟩ ⟨0, hn_pos⟩ x hxA1
          ((hM0_decomp ⟨0, hn_pos⟩).2.1.subset hxT0))
        dsimp only at this; omega
    · rcases hgp1 with hge1 | hxA1 <;> rcases hgp2 with hge2 | hxA2
      · exact hne (hrOf_inj i₁ i₂ hp1 hp2 (g.injective (Subtype.ext (hge1.symm.trans hge2))))
      · exact hnot_pool_bundle ⟨i₂.val + 1, by omega⟩ (rOf i₁) x hxA2 hge1
      · exact hnot_pool_bundle ⟨i₁.val + 1, by omega⟩ (rOf i₂) x hxA1 hge2
      · have := congrArg Fin.val (hdisj_ab ⟨i₁.val + 1, by omega⟩ ⟨i₂.val + 1, by omega⟩ x hxA1 hxA2)
        dsimp only at this; omega
    · rcases hgp1 with hge1 | hxA1
      · exact hnot_pool_bundle i₂ (rOf i₁) x hb2 hge1
      · have := congrArg Fin.val (hdisj_ab ⟨i₁.val + 1, by omega⟩ i₂ x hxA1 hb2)
        dsimp only at this; omega
    · rcases hTB2 with hxTj | hxB0
      · have := congrArg Fin.val (hdisj_ab i₁ j x hb1 ((hM0_decomp j).2.1.subset hxTj))
        omega
      · have := congrArg Fin.val (hdisj_ab i₁ ⟨0, hn_pos⟩ x hb1 (Finset.sdiff_subset hxB0))
        dsimp only at this; omega
    · rcases hgT2 with rfl | hxT0
      · exact hnot_pool_bundle i₁ r0 g0 hb1 rfl
      · have := congrArg Fin.val (hdisj_ab i₁ ⟨0, hn_pos⟩ x hb1 ((hM0_decomp ⟨0, hn_pos⟩).2.1.subset hxT0))
        dsimp only at this; omega
    · rcases hgp2 with hge2 | hxA2
      · exact hnot_pool_bundle i₁ (rOf i₂) x hb1 hge2
      · have := congrArg Fin.val (hdisj_ab i₁ ⟨i₂.val + 1, by omega⟩ x hb1 hxA2)
        dsimp only at this; omega
    · have := congrArg Fin.val (hdisj_ab i₁ i₂ x hb1 hb2)
      omega
  have hdisj : Pairwise (fun x y => Disjoint (newB x) (newB y)) := fun x y hxy =>
    hdisj_idx (a.symm x) (a.symm y) (fun h => hxy (a.symm.injective h))
  let B : PartialAlloc ι γ := ⟨newB, hdisj⟩
  have hB_ge : ∀ x, u x (A.bundle x) ≤ u x (B.bundle x) := fun x => by
    obtain ⟨i, rfl⟩ := a.surjective x
    change u (a i) (A.bundle (a i)) ≤ u (a i) (newB (a i))
    rw [hnewB_a i]
    dsimp only [newB_idx]
    split_ifs with h1 h2 h3
    · have hik : i = k := Fin.ext h1; subst hik; exact le_of_lt hk_lt
    · have hin : i = ⟨n - 1, by omega⟩ := Fin.ext h2
      have hp0 : prevIdx ⟨0, hn_pos⟩ = ⟨n - 1, by omega⟩ := by
        apply Fin.ext; simp [prevIdx]
      rw [hin, ← hp0]
      exact le_of_lt (hM0_champ ⟨0, hn_pos⟩).2.2.1
    · exact le_of_lt (hparM i (rOf i)).2.2.1
    · exact le_rfl
  have hB_lt_k : u (a k) (A.bundle (a k)) < u (a k) (B.bundle (a k)) := by
    change u (a k) (A.bundle (a k)) < u (a k) (newB (a k))
    rw [hnewB_a k]
    simp only [newB_idx, ↓reduceIte]
    exact hk_lt
  have hB_safe : IsEFX0Safe u A B := by
    intro x y h hh
    obtain ⟨i, rfl⟩ := a.surjective y
    change u x (newB (a i) \ {h}) ≤ u x (A.bundle x)
    have hh' : h ∈ newB_idx i := by simpa [B, hnewB_a i] using hh
    rw [hnewB_a i]
    dsimp only [newB_idx] at hh' ⊢
    split_ifs at hh' ⊢ with h1 h2 h3
    · exact hZ_mes.not_efx0_envied x h hh'
    · exact (hM0_champ ⟨0, hn_pos⟩).2.not_efx0_envied x h hh'
    · exact (hparM i (rOf i)).2.not_efx0_envied x h hh'
    · exact hEFX x (a i) h hh'
  have hB_EFX : IsEFX0 u B := fun x y h hh => le_trans (hB_safe x y h hh) (hB_ge x)
  exact hno B hB_EFX ⟨hB_ge, a k, hB_lt_k⟩ hB_safe

end BCFFParetoNSubTwo

/-! ## Section 9: Concrete Non-Vacuity Witnesses (Kernel-Verified, Zero `native_decide`) -/

section CharityWitnesses

/-- Concrete witness: our explicit Koutas–Hu sequence at `m = 4` (`ℓ = 5`) has length `12` and is
a genuine universal permutation supersequence over `Fin 4` (giving `H(5) ≤ 12 < 13`). -/
theorem witness_koutasHuSeq_four :
    (koutasHuSeq 4 (by omega)).length = 12 ∧ IsUniversalPermSeq 4 (koutasHuSeq 4 (by omega)) :=
  ⟨by simpa using koutasHuSeq_length 4 (by omega), isUniversalPermSeq_koutasHuSeq 4 (by omega)⟩

/-- Concrete witness: `descentGraph 3` is a `3`-partite rainbow-cycle-free digraph with `3`
vertices per color class (achieving `R(3) = 3` and `H(3) = 3`). -/
theorem witness_descentGraph_three :
    let G := RainbowDigraph.descentGraph 3 (by omega)
    G.IsRainbowCycleFree ∧ ∀ i : Fin 3, G.size i = 3 :=
  ⟨RainbowDigraph.isRainbowCycleFree_descentGraph 3 (by omega), fun _ => rfl⟩

/-- Concrete heterogeneous 2-type, 4-agent, 6-good additive `ℝ`-valuation profile:
agents `{0, 1}` have type 0 with values `(5, 4, 3, 2, 1, 1)` and agents `{2, 3}` have type 1
with reversed values `(1, 1, 2, 3, 4, 5)`. -/
def witnessSublinearVal : Fin 4 → Fin 6 → ℝ := fun i g =>
  if i.val < 2 then
    match g.val with | 0 => 5 | 1 => 4 | 2 => 3 | 3 => 2 | _ => 1
  else
    match g.val with | 0 => 1 | 1 => 1 | 2 => 2 | 3 => 3 | 4 => 4 | _ => 5

theorem witness_sublinear_charity_twoTypes :
    ∃ A : PartialAlloc (Fin 4) (Fin 6),
      IsAlphaEFX0 (bundleVal witnessSublinearVal) (1 - (1 / 4 : ℝ)) A ∧
      NoPoolEnvy (bundleVal witnessSublinearVal) A ∧
      (A.pool.card : ℝ) ≤ 2 * Real.sqrt (Real.exp 1 * (2 : ℝ) / (1 / 4 : ℝ)) + Real.exp 1 := by
  let typeOf : Fin 4 → Fin 2 := fun i => if i.val < 2 then 0 else 1
  let vType : Fin 2 → Fin 6 → ℝ := fun t g =>
    if t = 0 then
      match g.val with | 0 => 5 | 1 => 4 | 2 => 3 | 3 => 2 | _ => 1
    else
      match g.val with | 0 => 1 | 1 => 1 | 2 => 2 | 3 => 3 | 4 => 4 | _ => 5
  have htype : ∀ i g, witnessSublinearVal i g = vType (typeOf i) g := by
    intro i g; dsimp only [witnessSublinearVal, vType, typeOf]
    split_ifs <;> simp_all
  have hv : NonnegVal witnessSublinearVal := by
    intro i g; dsimp only [witnessSublinearVal]
    split_ifs <;> fin_cases g <;> norm_num
  exact exists_approx_efx0_fewTypes_sublinear_charity typeOf vType htype hv
    (by norm_num) (by norm_num)

end CharityWitnesses

end EfxGoods

