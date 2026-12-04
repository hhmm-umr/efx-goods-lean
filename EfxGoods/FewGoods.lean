/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import EfxGoods.Basic
public import EfxGoods.Charity
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Powerset

/-!
# Few-Goods EFX Frontier (`m ≤ n + 3`, `m = n + 4` Obstruction) and Bounded Agent Types

This module formalizes four landmark results on the few-goods and bounded-agent-types frontiers
of exact `EFX0` for indivisible goods:

1. **Generalized Mahara Few-Non-1-Agents Lemma**:
   At any lexicographically maximal partial `EFX0` allocation `A` under a strictly monotone
   valuation (in particular `ndVal val` for arbitrary monotone `val`), if `A.pool.Nonempty`, then
   at least `3` agents hold bundles of size `≥ 2` (equivalently, `≠ 1`).
2. **Mahara (2021/2024, `arXiv:2107.09901`) — Complete `EFX0` for `m ≤ n + 3`**:
   For ALL `n ≥ 1`, all `m ≤ n + 3`, and arbitrary monotone (and additive) valuations, a complete
   exact `EFX0` allocation always exists!
3. **Exact `m = n + 4` Structural Obstruction Theorem**:
   For `m = n + 4` and arbitrary monotone valuations, at every lexicographically maximal partial
   `EFX0` allocation `A` under `ndVal val`, either `A.IsComplete`, OR `A` has the exact extremal
   profile: `A.pool.card = 1`, every bundle has size `1` or `2`, there are exactly `3` agents of
   bundle size `2` (at least `2` of whom are unenvied), and all `n - 3` remaining agents are
   envied 1-agents.
4. **Ghosal–Kuninal–Nimbhorkar–Vijaya Ramachandran (AAAI 2025, `arXiv:2301.10632`) — `k` Agent
   Types with `≤ k - 2` Unallocated Goods**:
   For arbitrary `n ≥ 1` agents having at most `k ≥ 2` strictly cancelable monotone (in particular,
   nonnegative additive) valuation types, there exists a partial `EFX0` allocation with at most
   `k - 2` unallocated goods and exact `NoPoolEnvy`.
   Immediate corollary (`k = 2`): **complete exact `EFX0`** exists for arbitrary `n` agents with
   at most `2` additive (or strictly cancelable monotone) valuation types!
5. **Concrete Nontrivial Witnesses** (kernel-verified, zero `native_decide`).
-/

@[expose] public section

namespace EfxGoods

/-! ## Section 1: Generalized Mahara Few-Non-1-Agents Lemma -/

section FewNonOneAgents

variable {ι γ R α : Type*}

/-- At a Pareto-maximal partial `EFX0` allocation with nonempty pool under a strictly monotone
valuation, every agent holds at least one good! -/
lemma one_le_card_bundle_of_pool_nonempty [Fintype ι] [DecidableEq ι] [Fintype γ] [DecidableEq γ]
    [LinearOrder α] {u : ι → Finset γ → α} (hsm : StrictMonotoneVal u)
    {A : PartialAlloc ι γ} (hEFX : IsEFX0 u A)
    (hmax : ∀ B : PartialAlloc ι γ, IsEFX0 u B → ¬ ParetoDominates u A B)
    (hpool : A.pool.Nonempty) (i : ι) :
    1 ≤ (A.bundle i).card := by
  by_contra h0
  have hemp : A.bundle i = ∅ := Finset.card_eq_zero.mp (by omega)
  have hnoPool := noPoolEnvy_of_paretoMax hEFX hmax
  obtain ⟨g, hg⟩ := hpool
  have hss : (∅ : Finset γ) ⊂ {g} := Finset.ssubset_iff_subset_ne.mpr
    ⟨Finset.empty_subset _, (Finset.singleton_ne_empty g).symm⟩
  have hlt : u i (A.bundle i) < u i A.pool := by
    rw [hemp]
    exact lt_of_lt_of_le (hsm i hss) (hsm.monotone i (Finset.singleton_subset_iff.mpr hg))
  exact not_le_of_gt hlt (hnoPool i)

/-- **Mahara (2021/2024) Lemma 2**: At a Pareto-maximal partial `EFX0` allocation with nonempty
pool under a strictly monotone valuation, every 1-agent (`(A.bundle i).card = 1`) is envied by
some agent! -/
lemma not_isUnenvied_of_card_bundle_eq_one [Fintype ι] [DecidableEq ι] [Fintype γ] [DecidableEq γ]
    [LinearOrder α] {u : ι → Finset γ → α} (hsm : StrictMonotoneVal u)
    {A : PartialAlloc ι γ} (hEFX : IsEFX0 u A)
    (hmax : ∀ B : PartialAlloc ι γ, IsEFX0 u B → ¬ ParetoDominates u A B)
    (hpool : A.pool.Nonempty) {i : ι} (hcard1 : (A.bundle i).card = 1) :
    ¬ IsUnenvied u A i := by
  intro hunenv
  obtain ⟨g, hg⟩ := hpool
  obtain ⟨x, hx_eq⟩ := Finset.card_eq_one.mp hcard1
  have hnoPool := noPoolEnvy_of_paretoMax hEFX hmax
  have hg_not : g ∉ A.bundle i := A.not_mem_bundle_of_mem_pool hg i
  have hgx : g ≠ x := fun h => hg_not (by rw [hx_eq, h]; exact Finset.mem_singleton_self x)
  -- `insert g (A.bundle i) = {g, x}` forms a length-1 self-champion `PICycle` for `i`!
  let T : Finset γ := insert g (A.bundle i)
  have hT_card : T.card = 2 := by
    rw [Finset.card_insert_of_notMem hg_not, hcard1]
  have hnot_efx0 : ∀ a, ∀ z ∈ T, u a (T \ {z}) ≤ u a (A.bundle a) := by
    intro a z hz
    rcases Finset.mem_insert.mp hz with hzg | hzb
    · subst z
      have hdiff : T \ {g} = A.bundle i := by
        ext w; simp only [T, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | hw, hne⟩
          · exact absurd rfl hne
          · exact hw
        · intro hw; exact ⟨Or.inr hw, fun h => hg_not (h ▸ hw)⟩
      rw [hdiff]
      exact (isUnenvied_iff u A i).mp hunenv a
    · have hzx : z = x := Finset.mem_singleton.mp (hx_eq ▸ hzb)
      subst hzx
      have hdiff : T \ {z} = {g} := by
        ext w; simp only [T, hx_eq, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | rfl, hne⟩
          · rfl
          · exact absurd rfl hne
        · rintro rfl; exact ⟨Or.inl rfl, hgx⟩
      rw [hdiff]
      exact le_trans (hsm.monotone a (Finset.singleton_subset_iff.mpr hg)) (hnoPool a)
  let C : PICycle u A := {
    verts := [i]
    nodup := List.nodup_singleton i
    pos_len := by simp
    newBundle := fun _ => T
    optGood := fun _ => some g
    improves := fun k => by
      have hk0 : k.val = 0 := by have := k.isLt; simp only [List.length_singleton] at this; omega
      simp only [hk0, List.getElem_cons_zero]
      exact hsm i (Finset.ssubset_insert hg_not)
    not_efx0_envied := fun _ a z hz => hnot_efx0 a z hz
    subset_next := fun k => by
      dsimp only
      have hmod : (k.val + 1) % ([i] : List ι).length = 0 := by simp
      simp only [hmod, List.getElem_cons_zero]
      exact ⟨hg, Finset.Subset.rfl⟩
    goods_inj := fun k₁ k₂ _ _ _ => by
      have h1 := k₁.isLt; have h2 := k₂.isLt
      simp only [List.length_singleton] at h1 h2
      exact Fin.ext (by omega)
  }
  obtain ⟨B, hB_EFX, hpd, _, _⟩ := exists_paretoDominates_of_piCycle hEFX C
  exact hmax B hB_EFX hpd

/-- Helper: no agent EFX0-envies any bundle of cardinality at most `1` under a monotone valuation. -/
private lemma efx0_of_card_le_one [DecidableEq γ] [Preorder α]
    {u : ι → Finset γ → α} (hmono : MonotoneVal u) {S B : Finset γ}
    (hcard : S.card ≤ 1) (x : ι) {h : γ} (hh : h ∈ S) :
    u x (S \ {h}) ≤ u x B := by
  have h1 : S.card = 1 := le_antisymm hcard (Finset.card_pos.mpr ⟨h, hh⟩)
  obtain ⟨z, rfl⟩ := Finset.card_eq_one.mp h1
  have hhz : h = z := Finset.mem_singleton.mp hh
  subst hhz
  rw [Finset.sdiff_self]
  exact hmono x (Finset.empty_subset B)

/-- Helper: in a finite acyclic directed graph where every vertex other than `j` has an incoming
edge, every vertex is reachable from `j`! -/
private lemma reflTransGen_from_unique_source [Fintype ι] [DecidableEq ι]
    {r : ι → ι → Prop} (hacyc : ∀ x, ¬ Relation.TransGen r x x)
    {j : ι} (hin : ∀ x, x ≠ j → ∃ y, r y x) (w : ι) :
    Relation.ReflTransGen r j w := by
  classical
  let anc : ι → Finset ι := fun y => Finset.univ.filter (fun z => Relation.TransGen r z y)
  have hsub_anc : ∀ {y z}, r z y → anc z ⊂ anc y := by
    intro y z hzy
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨fun a ha => ?_, fun heq => ?_⟩
    · simp only [anc, Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
      exact Relation.TransGen.tail ha hzy
    · have hz : z ∈ anc y := Finset.mem_filter.mpr ⟨Finset.mem_univ z, Relation.TransGen.single hzy⟩
      rw [← heq] at hz
      exact hacyc z (Finset.mem_filter.mp hz).2
  suffices h : ∀ k (x : ι), (anc x).card = k → Relation.ReflTransGen r j x from
    h (anc w).card w rfl
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro x hx_card
    by_cases hxj : x = j
    · subst hxj; exact Relation.ReflTransGen.refl
    · obtain ⟨y, hyx⟩ := hin x hxj
      have hlt : (anc y).card < k := hx_card ▸ Finset.card_lt_card (hsub_anc hyx)
      exact (ih (anc y).card hlt y rfl).tail hyx

/-- **Generalized Mahara Few-Non-1-Agents Theorem**:
At ANY lexicographically maximal partial `EFX0` allocation `A` under a strictly monotone
valuation `u` (and any agent ordering `ord`), if `A.pool.Nonempty`, then at least `3` agents
have bundles of cardinality `≠ 1` (hence `≥ 2`)! -/
theorem three_le_card_nonOneAgents_of_lexMax [Fintype ι] [Nonempty ι] [DecidableEq ι]
    [Fintype γ] [DecidableEq γ] [LinearOrder α]
    {u : ι → Finset γ → α} (hsm : StrictMonotoneVal u)
    (ord : Fin (Fintype.card ι) ≃ ι)
    {A : PartialAlloc ι γ} (hEFX : IsEFX0 u A)
    (hlexMax : ∀ B : PartialAlloc ι γ, IsEFX0 u B → ¬ LexDominates u ord A B)
    (hpool : A.pool.Nonempty) :
    3 ≤ (Finset.univ.filter (fun i => (A.bundle i).card ≠ 1)).card := by
  classical
  have hmax := not_paretoDominates_of_lexMax hlexMax
  have hacyc := envyAcyclic_of_paretoMax hEFX hmax
  have hnoPool := noPoolEnvy_of_paretoMax hEFX hmax
  let nonOne : Finset ι := Finset.univ.filter (fun i => (A.bundle i).card ≠ 1)
  have hcard_ge1 : ∀ i, 1 ≤ (A.bundle i).card :=
    one_le_card_bundle_of_pool_nonempty hsm hEFX hmax hpool
  have h1_envied : ∀ i, (A.bundle i).card = 1 → ¬ IsUnenvied u A i :=
    fun _ h => not_isUnenvied_of_card_bundle_eq_one hsm hEFX hmax hpool h
  -- Every unenvied agent lies in `nonOne`, so `1 ≤ A.pool.card < nonOne.card`, hence `2 ≤ nonOne.card`!
  have hunenv_sub : Finset.univ.filter (IsUnenvied u A) ⊆ nonOne := by
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, nonOne] at hx ⊢
    exact fun h1 => h1_envied x h1 hx
  have hpool_lt : A.pool.card < nonOne.card :=
    card_pool_lt_card_of_unenvied_subset hsm hEFX hmax (fun s hs => hunenv_sub
      (Finset.mem_filter.mpr ⟨Finset.mem_univ s, hs⟩))
  have hpool_pos : 1 ≤ A.pool.card := Finset.card_pos.mpr hpool
  by_contra hlt3
  change ¬ (3 ≤ nonOne.card) at hlt3
  -- Force `nonOne.card = 2`, `A.pool.card = 1`, and `Finset.univ.filter (IsUnenvied u A) = nonOne`!
  have hnonOne_card : nonOne.card = 2 := by omega
  have hpool_card1 : A.pool.card = 1 := by omega
  obtain ⟨g, hpool_eq⟩ := Finset.card_eq_one.mp hpool_card1
  have hg_mem : g ∈ A.pool := by rw [hpool_eq]; exact Finset.mem_singleton_self g
  obtain ⟨p, q, hpq, hnonOne_eq⟩ := Finset.card_eq_two.mp hnonOne_card
  have hunenv_card_gt : 1 < (Finset.univ.filter (IsUnenvied u A)).card := by
    have := card_pool_lt_card_of_unenvied_subset hsm hEFX hmax
      (S := Finset.univ.filter (IsUnenvied u A)) (fun s hs => Finset.mem_filter.mpr ⟨Finset.mem_univ s, hs⟩)
    omega
  have hunenv_eq : Finset.univ.filter (IsUnenvied u A) = nonOne :=
    Finset.eq_of_subset_of_card_le hunenv_sub (by omega)
  have hp_unenv : IsUnenvied u A p := by
    have : p ∈ Finset.univ.filter (IsUnenvied u A) := by rw [hunenv_eq, hnonOne_eq]; simp
    exact (Finset.mem_filter.mp this).2
  have hq_unenv : IsUnenvied u A q := by
    have : q ∈ Finset.univ.filter (IsUnenvied u A) := by rw [hunenv_eq, hnonOne_eq]; simp
    exact (Finset.mem_filter.mp this).2
  have hcard1_of_ne : ∀ x, x ≠ p → x ≠ q → (A.bundle x).card = 1 := by
    intro x hxp hxq
    by_contra hne1
    have hx_mem : x ∈ nonOne := Finset.mem_filter.mpr ⟨Finset.mem_univ x, hne1⟩
    rw [hnonOne_eq] at hx_mem
    simp [hxp, hxq] at hx_mem
  -- Pick one incoming edge `pred x → x` for every agent `x`:
  -- `g`-champion if `x ∈ {p, q}`, envy edge if `x ∉ {p, q}`!
  have hin_ex : ∀ x : ι, ∃ y : ι,
      (x = p ∨ x = q → ∃ T, Champions u A g y x T) ∧
      (x ≠ p ∧ x ≠ q → Envies u A y x) := by
    intro x
    by_cases hxpq : x = p ∨ x = q
    · obtain ⟨y, T, hch⟩ := exists_champion hsm hg_mem x
      exact ⟨y, fun _ => ⟨T, hch⟩, fun ⟨h1, h2⟩ => (hxpq.elim h1 h2).elim⟩
    · push Not at hxpq
      have hnot_un := h1_envied x (hcard1_of_ne x hxpq.1 hxpq.2)
      unfold IsUnenvied at hnot_un; push Not at hnot_un
      obtain ⟨y, hyx⟩ := hnot_un
      exact ⟨y, fun h => (h.elim hxpq.1 hxpq.2).elim, fun _ => hyx⟩
  choose pred hpred_ch hpred_env using hin_ex
  have hch_p_ex := hpred_ch p (Or.inl rfl)
  have hch_q_ex := hpred_ch q (Or.inr rfl)
  choose Tp hTp using hch_p_ex
  choose Tq hTq using hch_q_ex
  -- Follow `pred` backwards from `p` to extract a simple directed cycle `cyc` oriented FORWARD!
  let n := Fintype.card ι
  let seq : ℕ → ι := fun k => Nat.rec p (fun _ ih => pred ih) k
  have hseq_step : ∀ k, seq (k + 1) = pred (seq k) := fun _ => rfl
  have hex_rep : ∃ d : ℕ, 0 < d ∧ ∃ r : ℕ, seq r = seq (r + d) := by
    -- By pigeonhole on `Fin (n + 1) → ι`, there exist `r₁ < r₂ ≤ n` with `seq r₁ = seq r₂`!
    have hnot_inj : ¬ Function.Injective (fun k : Fin (n + 1) => seq k.val) := by
      intro hinj
      have := Fintype.card_le_of_injective _ hinj
      simp [n] at this
    simp only [Function.Injective] at hnot_inj; push Not at hnot_inj
    obtain ⟨a, b, hab_eq, hab_ne⟩ := hnot_inj
    have hne : a.val ≠ b.val := fun h => hab_ne (Fin.ext h)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact ⟨b.val - a.val, by omega, a.val, by simpa [Nat.add_sub_cancel' (le_of_lt hlt)] using hab_eq⟩
    · exact ⟨a.val - b.val, by omega, b.val, by simpa [Nat.add_sub_cancel' (le_of_lt hgt)] using hab_eq.symm⟩
  let P_rep : ℕ → Prop := fun d => 0 < d ∧ ∃ r : ℕ, seq r = seq (r + d)
  have : DecidablePred P_rep := Classical.decPred P_rep
  let L := Nat.find hex_rep
  have hL_spec : P_rep L := Nat.find_spec hex_rep
  have hL_pos : 0 < L := hL_spec.1
  obtain ⟨r0, hr0_eq⟩ := hL_spec.2
  -- Orient `cyc` FORWARD: `cyc[t] = seq (r0 + L - t)` so `cyc[t] = pred (cyc[(t + 1) % L])`!
  let cyc : List ι := List.ofFn (fun t : Fin L => seq (r0 + L - t.val))
  have hcyc_len : cyc.length = L := List.length_ofFn
  have hcyc_nodup : cyc.Nodup := by
    rw [List.nodup_iff_injective_getElem]
    intro t₁ t₂ ht
    have h1 : t₁.val < L := by omega
    have h2 : t₂.val < L := by omega
    have heq' : seq (r0 + L - t₁.val) = seq (r0 + L - t₂.val) := by simpa [cyc] using ht
    by_contra hne
    have hnev : t₁.val ≠ t₂.val := fun h => hne (Fin.ext h)
    rcases lt_or_gt_of_ne hnev with h12 | h21
    · have hP : P_rep (t₂.val - t₁.val) :=
        ⟨by omega, r0 + L - t₂.val, by
          have : r0 + L - t₂.val + (t₂.val - t₁.val) = r0 + L - t₁.val := by omega
          simpa [this] using heq'.symm⟩
      exact absurd (Nat.find_min' hex_rep hP) (by omega)
    · have hP : P_rep (t₁.val - t₂.val) :=
        ⟨by omega, r0 + L - t₁.val, by
          have : r0 + L - t₁.val + (t₁.val - t₂.val) = r0 + L - t₂.val := by omega
          simpa [this] using heq'⟩
      exact absurd (Nat.find_min' hex_rep hP) (by omega)
  have hcyc_step : ∀ t (ht : t < L),
      cyc[t]'(by omega) = pred (cyc[(t + 1) % L]'(by rw [hcyc_len]; exact Nat.mod_lt _ hL_pos)) := by
    intro t ht
    have hget1 : cyc[t]'(by omega) = seq (r0 + L - t) := by simp [cyc]
    rw [hget1]
    by_cases ht1 : t + 1 < L
    · have hmod : (t + 1) % L = t + 1 := Nat.mod_eq_of_lt ht1
      have hget2 : cyc[(t + 1) % L]'(by rw [hcyc_len]; exact Nat.mod_lt _ hL_pos) =
          seq (r0 + L - (t + 1)) := by simp [cyc, hmod]
      have hidx : r0 + L - t = (r0 + L - (t + 1)) + 1 := by omega
      rw [hget2, ← hseq_step, hidx]
    · have hteq : t + 1 = L := by omega
      have hmod : (t + 1) % L = 0 := by rw [hteq, Nat.mod_self]
      have hget2 : cyc[(t + 1) % L]'(by rw [hcyc_len]; exact Nat.mod_lt _ hL_pos) = seq (r0 + L) := by
        simp [cyc, hmod]
      have hidx : r0 + L - t = r0 + 1 := by omega
      rw [hget2, ← hr0_eq, ← hseq_step, hidx]
  -- Prove BOTH `p ∈ cyc` AND `q ∈ cyc`!
  -- First, any subset `cyc` with at most ONE element of `{p, q}` closes a `PICycle` (or envy cycle)!
  have hp_and_q_in_cyc : p ∈ cyc ∧ q ∈ cyc := by
    by_contra hnot
    -- At most one of `p, q` lies in `cyc`!
    have hnot_both : ¬ (p ∈ cyc ∧ q ∈ cyc) := hnot
    -- Check if NEITHER `p` nor `q` lies in `cyc` → pure envy cycle → contradicts `hacyc`!
    by_cases hnone : p ∉ cyc ∧ q ∉ cyc
    · have hall_env : ∀ t (ht : t < cyc.length),
          Envies u A (cyc[t]'ht) (cyc[(t + 1) % cyc.length]'(Nat.mod_lt _ (by omega))) := by
        intro t ht
        have hnxt_mem : cyc[(t + 1) % cyc.length]'(Nat.mod_lt _ (by omega)) ∈ cyc := List.getElem_mem _
        have hnp : cyc[(t + 1) % cyc.length]'(Nat.mod_lt _ (by omega)) ≠ p := fun h => hnone.1 (h ▸ hnxt_mem)
        have hnq : cyc[(t + 1) % cyc.length]'(Nat.mod_lt _ (by omega)) ≠ q := fun h => hnone.2 (h ▸ hnxt_mem)
        have hst : cyc[t]'ht = pred (cyc[(t + 1) % cyc.length]'(Nat.mod_lt _ (by omega))) := by
          simpa [hcyc_len] using hcyc_step t (by omega)
        rw [hst]
        exact hpred_env _ ⟨hnp, hnq⟩
      -- Walk around `cyc` gives `TransGen (Envies u A) cyc[0] cyc[0]`!
      have hreach : ∀ k (hk : k ≤ cyc.length), 0 < k →
          Relation.TransGen (Envies u A) (cyc[0]'(by omega)) (cyc[k % cyc.length]'(Nat.mod_lt _ (by omega))) := by
        intro k hk hkp
        induction k with
        | zero => omega
        | succ k' ih =>
          by_cases hk0 : k' = 0
          · subst hk0
            have hstep := hall_env 0 (by omega)
            simpa using Relation.TransGen.single hstep
          · have hprev := ih (by omega) (by omega)
            have hmod' : k' % cyc.length = k' := Nat.mod_eq_of_lt (by omega)
            have hstep := hall_env k' (by omega)
            have hpeq : cyc[k' % cyc.length]'(Nat.mod_lt _ (by omega)) = cyc[k']'(by omega) := by congr 1
            rw [hpeq] at hprev
            exact Relation.TransGen.tail hprev hstep
      have hloop := hreach cyc.length le_rfl (by omega)
      have h0 : cyc[cyc.length % cyc.length]'(Nat.mod_lt _ (by omega)) = cyc[0]'(by omega) := by
        congr 1; exact Nat.mod_self _
      rw [h0] at hloop
      exact hacyc _ hloop
    · -- Exactly ONE of `p, q` lies in `cyc`! Build a `PICycle u A` with at most ONE `some g`!
      let champOf : ι → Finset γ := fun x => if x = p then Tp else Tq
      let C : PICycle u A := {
        verts := cyc
        nodup := hcyc_nodup
        pos_len := by omega
        newBundle := fun k =>
          let nxt := cyc[(k.val + 1) % cyc.length]'(Nat.mod_lt _ (by omega))
          if nxt = p ∨ nxt = q then champOf nxt else A.bundle nxt
        optGood := fun k =>
          let nxt := cyc[(k.val + 1) % cyc.length]'(Nat.mod_lt _ (by omega))
          if nxt = p ∨ nxt = q then some g else none
        improves := fun k => by
          dsimp only
          have hst : cyc[k.val] = pred (cyc[(k.val + 1) % cyc.length]'(Nat.mod_lt _ (by omega))) := by
            simpa [hcyc_len] using hcyc_step k.val (by omega)
          split_ifs with h1
          · rcases h1 with hp' | hq'
            · rw [hst, hp']; simp [champOf]; exact hTp.2.2.1
            · rw [hst, hq']; simp [champOf, Ne.symm hpq]; exact hTq.2.2.1
          · push Not at h1
            rw [hst]
            exact hpred_env _ h1
        not_efx0_envied := fun k x z hz => by
          dsimp only at hz ⊢
          split_ifs at hz ⊢ with h1
          · rcases h1 with hp' | hq'
            · simp only [hp', champOf, ↓reduceIte] at hz ⊢
              exact hTp.2.not_efx0_envied x z hz
            · simp only [hq', champOf, Ne.symm hpq, ↓reduceIte] at hz ⊢
              exact hTq.2.not_efx0_envied x z hz
          · exact hEFX x _ z hz
        subset_next := fun k => by
          dsimp only
          split_ifs with h1
          · rcases h1 with hp' | hq'
            · rw [hp']; simp only [champOf, ↓reduceIte]; exact ⟨hg_mem, hTp.2.1⟩
            · rw [hq']; simp only [champOf, Ne.symm hpq, ↓reduceIte]; exact ⟨hg_mem, hTq.2.1⟩
          · exact Finset.Subset.rfl
        goods_inj := fun k₁ k₂ g' hg1 hg2 => by
          dsimp only at hg1 hg2
          split_ifs at hg1 hg2 with h1 h2
          · -- Both `nxt₁` and `nxt₂` lie in `{p, q}` AND in `cyc`; since `¬ (p ∈ cyc ∧ q ∈ cyc)`, `nxt₁ = nxt₂`!
            have hnxt_eq : cyc[(k₁.val + 1) % cyc.length]'(Nat.mod_lt _ (by omega)) =
                cyc[(k₂.val + 1) % cyc.length]'(Nat.mod_lt _ (by omega)) := by
              have hm1 : cyc[(k₁.val + 1) % cyc.length]'(Nat.mod_lt _ (by omega)) ∈ cyc := List.getElem_mem _
              have hm2 : cyc[(k₂.val + 1) % cyc.length]'(Nat.mod_lt _ (by omega)) ∈ cyc := List.getElem_mem _
              rcases h1 with h1p | h1q <;> rcases h2 with h2p | h2q
              · exact h1p.trans h2p.symm
              · exact absurd ⟨h1p ▸ hm1, h2q ▸ hm2⟩ hnot_both
              · exact absurd ⟨h2p ▸ hm2, h1q ▸ hm1⟩ hnot_both
              · exact h1q.trans h2q.symm
            have hmod := (List.Nodup.getElem_inj_iff hcyc_nodup).mp hnxt_eq
            apply Fin.ext
            have hlt1 := k₁.isLt; have hlt2 := k₂.isLt
            by_cases ha : k₁.val + 1 < cyc.length <;> by_cases hb : k₂.val + 1 < cyc.length
            · rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hmod; omega
            · have : k₂.val + 1 = cyc.length := by omega
              rw [Nat.mod_eq_of_lt ha, this, Nat.mod_self] at hmod; omega
            · have : k₁.val + 1 = cyc.length := by omega
              rw [this, Nat.mod_self, Nat.mod_eq_of_lt hb] at hmod; omega
            · omega
      }
      obtain ⟨B, hB_EFX, hpd, _, _⟩ := exists_paretoDominates_of_piCycle hEFX C
      exact hmax B hB_EFX hpd
  -- Now BOTH `p ∈ cyc` and `q ∈ cyc` (so `2 ≤ L`)!
  have hp_cyc : p ∈ cyc := hp_and_q_in_cyc.1
  have hq_cyc : q ∈ cyc := hp_and_q_in_cyc.2
  have hL_ge2 : 2 ≤ L := by
    by_contra hlt2
    have hL1 : L = 1 := by omega
    have hp0 : p = cyc[0]'(by omega) := by
      obtain ⟨t, ht, htp⟩ := List.getElem_of_mem hp_cyc
      have ht0 : t = 0 := by omega
      subst ht0; exact htp.symm
    have hq0 : q = cyc[0]'(by omega) := by
      obtain ⟨t, ht, htq⟩ := List.getElem_of_mem hq_cyc
      have ht0 : t = 0 := by omega
      subst ht0; exact htq.symm
    exact hpq (hp0.trans hq0.symm)
  -- Define cyclic index, successor, and predecessor on `cyc`!
  let cIdx : (x : ι) → x ∈ cyc → Fin L := fun x hx =>
    ⟨cyc.idxOf x, by rw [← hcyc_len]; exact List.idxOf_lt_length_of_mem hx⟩
  have hcyc_cIdx : ∀ x (hx : x ∈ cyc), cyc[(cIdx x hx).val]'(by omega) = x := fun x hx =>
    List.getElem_idxOf (List.idxOf_lt_length_of_mem hx)
  have hcIdx_get : ∀ t : Fin L, cIdx (cyc[t.val]'(by omega)) (List.getElem_mem _) = t := fun t =>
    Fin.ext (hcyc_nodup.idxOf_getElem t.val (by omega))
  let succC : (x : ι) → x ∈ cyc → ι := fun x hx =>
    cyc[((cIdx x hx).val + 1) % L]'(by rw [hcyc_len]; exact Nat.mod_lt _ hL_pos)
  let predC : (x : ι) → x ∈ cyc → ι := fun x hx =>
    cyc[((cIdx x hx).val + L - 1) % L]'(by rw [hcyc_len]; exact Nat.mod_lt _ hL_pos)
  have hsuccC_mem : ∀ x (hx : x ∈ cyc), succC x hx ∈ cyc := fun _ _ => List.getElem_mem _
  have hpredC_mem : ∀ x (hx : x ∈ cyc), predC x hx ∈ cyc := fun _ _ => List.getElem_mem _
  have hcIdx_congr : ∀ a (ha : a ∈ cyc) b (hb : b ∈ cyc), a = b → cIdx a ha = cIdx b hb :=
    fun _ _ _ _ h => by subst h; rfl
  have hcIdx_predC : ∀ x (hx : x ∈ cyc),
      (cIdx (predC x hx) (hpredC_mem x hx)).val = ((cIdx x hx).val + L - 1) % L := fun x hx => by
    dsimp only [predC]
    exact congrArg Fin.val (hcIdx_get ⟨((cIdx x hx).val + L - 1) % L, Nat.mod_lt _ hL_pos⟩)
  have hcIdx_succC : ∀ x (hx : x ∈ cyc),
      (cIdx (succC x hx) (hsuccC_mem x hx)).val = ((cIdx x hx).val + 1) % L := fun x hx => by
    dsimp only [succC]
    exact congrArg Fin.val (hcIdx_get ⟨((cIdx x hx).val + 1) % L, Nat.mod_lt _ hL_pos⟩)
  have hpredC_eq_pred : ∀ x (hx : x ∈ cyc), predC x hx = pred x := fun x hx => by
    dsimp only [predC]
    have hst := hcyc_step (((cIdx x hx).val + L - 1) % L) (Nat.mod_lt _ hL_pos)
    have hmod : (((cIdx x hx).val + L - 1) % L + 1) % L = (cIdx x hx).val := by
      have hi := (cIdx x hx).isLt
      by_cases hi0 : (cIdx x hx).val = 0
      · simp [hi0, show L - 1 + 1 = L by omega]
      · have : (cIdx x hx).val + L - 1 = ((cIdx x hx).val - 1) + L := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : (cIdx x hx).val - 1 < L)]
        rw [show (cIdx x hx).val - 1 + 1 = (cIdx x hx).val by omega, Nat.mod_eq_of_lt hi]
    have h1 : cyc[(((cIdx x hx).val + L - 1) % L + 1) % L]'(by rw [hcyc_len]; exact Nat.mod_lt _ hL_pos) = x := by
      have h2 : cyc[(((cIdx x hx).val + L - 1) % L + 1) % L]'(by rw [hcyc_len]; exact Nat.mod_lt _ hL_pos) =
          cyc[(cIdx x hx).val]'(by omega) := by congr 1
      exact h2.trans (hcyc_cIdx x hx)
    rw [h1] at hst
    exact hst
  have hpredC_congr : ∀ a (ha : a ∈ cyc) b (hb : b ∈ cyc), a = b → predC a ha = predC b hb :=
    fun a ha b hb h => by rw [hpredC_eq_pred a ha, hpredC_eq_pred b hb, h]
  have hsuccC_predC : ∀ x (hx : x ∈ cyc), succC (predC x hx) (hpredC_mem x hx) = x := fun x hx => by
    dsimp only [succC, predC]
    rw [hcIdx_get ⟨((cIdx x hx).val + L - 1) % L, Nat.mod_lt _ hL_pos⟩]
    have hmod : (((cIdx x hx).val + L - 1) % L + 1) % L = (cIdx x hx).val := by
      have hi := (cIdx x hx).isLt
      by_cases hi0 : (cIdx x hx).val = 0
      · simp [hi0, show L - 1 + 1 = L by omega]
      · have : (cIdx x hx).val + L - 1 = ((cIdx x hx).val - 1) + L := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : (cIdx x hx).val - 1 < L)]
        rw [show (cIdx x hx).val - 1 + 1 = (cIdx x hx).val by omega, Nat.mod_eq_of_lt hi]
    have h2 : cyc[(((cIdx x hx).val + L - 1) % L + 1) % L]'(by rw [hcyc_len]; exact Nat.mod_lt _ hL_pos) =
        cyc[(cIdx x hx).val]'(by omega) := by congr 1
    exact h2.trans (hcyc_cIdx x hx)
  have hpredC_succC : ∀ x (hx : x ∈ cyc), predC (succC x hx) (hsuccC_mem x hx) = x := fun x hx => by
    dsimp only [predC, succC]
    rw [hcIdx_get ⟨((cIdx x hx).val + 1) % L, Nat.mod_lt _ hL_pos⟩]
    have hmod : (((cIdx x hx).val + 1) % L + L - 1) % L = (cIdx x hx).val := by
      have hi := (cIdx x hx).isLt
      by_cases hil : (cIdx x hx).val + 1 < L
      · rw [Nat.mod_eq_of_lt hil]
        have : (cIdx x hx).val + 1 + L - 1 = (cIdx x hx).val + L := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hi]
      · have : (cIdx x hx).val + 1 = L := by omega
        rw [this, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega : L - 1 < L)]; omega
    have h2 : cyc[(((cIdx x hx).val + 1) % L + L - 1) % L]'(by rw [hcyc_len]; exact Nat.mod_lt _ hL_pos) =
        cyc[(cIdx x hx).val]'(by omega) := by congr 1
    exact h2.trans (hcyc_cIdx x hx)
  have hsuccC_inj : ∀ x (hx : x ∈ cyc) y (hy : y ∈ cyc), succC x hx = succC y hy → x = y := by
    intro x hx y hy heq
    have h1 : predC (succC x hx) (hsuccC_mem x hx) = predC (succC y hy) (hsuccC_mem y hy) :=
      hpredC_congr _ (hsuccC_mem x hx) _ (hsuccC_mem y hy) heq
    rwa [hpredC_succC x hx, hpredC_succC y hy] at h1
  have hstep_env : ∀ x (hx : x ∈ cyc), succC x hx ≠ p → succC x hx ≠ q →
      Envies u A x (succC x hx) := by
    intro x hx hnp hnq
    have h1 : pred (succC x hx) = x := by
      rw [← hpredC_eq_pred (succC x hx) (hsuccC_mem x hx), hpredC_succC x hx]
    have h2 := hpred_env (succC x hx) ⟨hnp, hnq⟩
    rwa [h1] at h2
  -- Pick `i` = the LAST agent in `ord` among the champion endpoints `{p, q, predC p, predC q}`!
  let endpts : Finset ι := {p, q, predC p hp_cyc, predC q hq_cyc}
  have hendpts_ne : endpts.Nonempty := ⟨p, by simp [endpts]⟩
  obtain ⟨i, hi_end, hi_last⟩ := endpts.exists_max_image (fun x => (ord.symm x).val) hendpts_ne
  have hord_lt_i : ∀ x ∈ endpts, x ≠ i → (ord.symm x).val < (ord.symm i).val := by
    intro x hx hne
    have hle := hi_last x hx
    have hne_val : (ord.symm x).val ≠ (ord.symm i).val := fun h => hne (ord.symm.injective (Fin.ext h))
    omega
  -- Helper: given an EFX0 allocation `A'` where every `x ≠ i` weakly improves and some `j ∈ endpts`
  -- (`j ≠ i`) strictly improves, contradict `hlexMax`!
  have hkill_lex : ∀ (A' : PartialAlloc ι γ) (j : ι),
      IsEFX0 u A' → j ∈ endpts → j ≠ i →
      (∀ x, x ≠ i → u x (A.bundle x) ≤ u x (A'.bundle x)) →
      u j (A.bundle j) < u j (A'.bundle j) → False := by
    intro A' j hA'_EFX hj_end hji hge hlt
    have hdom : LexDominates u ord A A' := by
      refine lexDominates_of_improve_before (j := ord.symm j) ?_ (by simpa using hlt)
      intro t ht
      have hne_i : ord t ≠ i := by
        intro h
        have ht_eq : t = ord.symm i := ord.injective (by simpa using h)
        have hlt_ji := hord_lt_i j hj_end hji
        have ht_lt : t.val < (ord.symm j).val := ht
        rw [ht_eq] at ht_lt
        omega
      exact hge (ord t) hne_i
    exact hlexMax A' hA'_EFX hdom
  -- Helper: cyclic distance from `a` to `b` on `cyc` (number of `succC` steps from `a` to `b`, in `0..L-1`).
  let cdist : (a b : ι) → a ∈ cyc → b ∈ cyc → ℕ := fun a b ha hb =>
    ((cIdx b hb).val + L - (cIdx a ha).val) % L
  -- Helper: segment `[a, b]` on `cyc` = `{x ∈ cyc | cdist a x ≤ cdist a b}`!
  -- Now split into **Case 2** (`i ∈ {p, q}`) and **Case 1** (`i ∉ {p, q}`)!
  by_cases hi_pq : i = p ∨ i = q
  · -- **CASE 2**: `i ∈ {p, q}`! Let `j` be the OTHER element of `{p, q}`!
    obtain ⟨j, T_i, hji, hj_cyc, hi_cyc, hT_i, hi_unenv, hj_unenv, hpair_ij⟩ :
        ∃ (j : ι) (T_i : Finset γ), j ≠ i ∧ j ∈ cyc ∧ i ∈ cyc ∧
          Champions u A g (pred i) i T_i ∧ IsUnenvied u A i ∧ IsUnenvied u A j ∧
          (∀ x, x ≠ i → x ≠ j → (A.bundle x).card = 1) := by
      rcases hi_pq with rfl | rfl
      · exact ⟨q, Tp, hpq.symm, hq_cyc, hp_cyc, hTp, hp_unenv, hq_unenv,
          fun x h1 h2 => hcard1_of_ne x h1 h2⟩
      · exact ⟨p, Tq, hpq, hp_cyc, hq_cyc, hTq, hq_unenv, hp_unenv,
          fun x h1 h2 => hcard1_of_ne x h2 h1⟩
    have hj_end : j ∈ endpts := by
      rcases hi_pq with rfl | rfl
      · have : j = q := by
          by_contra hne
          have h1 := hcard1_of_ne j hji hne
          exact h1_envied j h1 hj_unenv
        subst this; simp [endpts]
      · have : j = p := by
          by_contra hne
          have h1 := hcard1_of_ne j hne hji
          exact h1_envied j h1 hj_unenv
        subst this; simp [endpts]
    have hpred_i_ne : pred i ≠ i := by
      intro heq
      -- Self-champion `i →_g i` forms a length-1 `PICycle`!
      let C : PICycle u A := {
        verts := [i]
        nodup := List.nodup_singleton i
        pos_len := by simp
        newBundle := fun _ => T_i
        optGood := fun _ => some g
        improves := fun k => by
          have hk0 : k.val = 0 := by have := k.isLt; simp only [List.length_singleton] at this; omega
          simp only [hk0, List.getElem_cons_zero]
          simpa [heq] using hT_i.2.2.1
        not_efx0_envied := fun _ x z hz => hT_i.2.not_efx0_envied x z hz
        subset_next := fun k => by
          dsimp only
          have hmod : (k.val + 1) % ([i] : List ι).length = 0 := by simp
          simp only [hmod, List.getElem_cons_zero]
          exact ⟨hT_i.1, hT_i.2.1⟩
        goods_inj := fun k₁ k₂ _ _ _ => by
          have h1 := k₁.isLt; have h2 := k₂.isLt
          simp only [List.length_singleton] at h1 h2
          exact Fin.ext (by omega)
      }
      obtain ⟨B, hB_EFX, hpd, _, _⟩ := exists_paretoDominates_of_piCycle hEFX C
      exact hmax B hB_EFX hpd
    have hdecomp_i := hT_i.decompose hsm hEFX hmax (hi_unenv (pred i))
    by_cases hcmp : u i (A.bundle j) ≤ u i T_i
    · -- **CASE 2-1**: `u i (A.bundle j) ≤ u i T_i`!
      -- Replace ONLY `i`'s bundle with `T_i`!
      have hdisj_Ti : ∀ x, x ≠ i → Disjoint T_i (A.bundle x) := fun x hxi =>
        Disjoint.mono_left hT_i.2.1 (by
          rw [Finset.disjoint_insert_left]
          exact ⟨A.not_mem_bundle_of_mem_pool hT_i.1 x, A.pairwise_disjoint (Ne.symm hxi)⟩)
      let A' := A.replaceBundle i T_i hdisj_Ti
      have hA'_EFX : IsEFX0 u A' := by
        intro x y h hh
        by_cases hyi : y = i
        · subst y
          have hhT : h ∈ T_i := by simpa [A'] using hh
          rw [PartialAlloc.bundle_replaceBundle_self]
          by_cases hxi : x = i
          · subst x
            rw [PartialAlloc.bundle_replaceBundle_self]
            exact le_of_lt (hsm i (Finset.sdiff_ssubset (Finset.singleton_subset_iff.mpr hhT)
              (Finset.singleton_nonempty h)))
          · rw [PartialAlloc.bundle_replaceBundle_ne _ _ _ _ hxi]
            exact hT_i.2.not_efx0_envied x h hhT
        · rw [PartialAlloc.bundle_replaceBundle_ne _ _ _ _ hyi] at hh ⊢
          by_cases hyj : y = j
          · subst y
            by_cases hxi : x = i
            · subst x
              rw [PartialAlloc.bundle_replaceBundle_self]
              exact le_trans (hsm.monotone i Finset.sdiff_subset) hcmp
            · rw [PartialAlloc.bundle_replaceBundle_ne _ _ _ _ hxi]
              exact hEFX x j h hh
          · exact efx0_of_card_le_one hsm.monotone (le_of_eq (hpair_ij y hyi hyj)) x hh
      -- Pick `g' ∈ A.bundle i \ (T_i \ {g}) ⊆ A'.pool`!
      obtain ⟨g', hg'⟩ := hdecomp_i.2.2.1
      have hg'_in_i : g' ∈ A.bundle i := (Finset.mem_sdiff.mp hg').1
      have hg'_not_Ti : g' ∉ T_i := fun hmem => by
        have hne_g : g' ≠ g := fun h => A.not_mem_bundle_of_mem_pool hT_i.1 i (h ▸ hg'_in_i)
        exact (Finset.mem_sdiff.mp hg').2 (Finset.mem_sdiff.mpr ⟨hmem, by simp [hne_g]⟩)
      have hg'_pool : g' ∈ A'.pool := by
        rw [PartialAlloc.mem_pool_iff]
        intro z
        by_cases hzi : z = i
        · subst z; simpa [A'] using hg'_not_Ti
        · rw [PartialAlloc.bundle_replaceBundle_ne _ _ _ _ hzi]
          exact Finset.disjoint_left.mp (A.pairwise_disjoint (Ne.symm hzi)) hg'_in_i
      -- Pick a `g'`-champion `w` of `j` in `A'`!
      obtain ⟨w, Tw, hTw⟩ := exists_champion hsm hg'_pool j
      -- Build the acyclic subgraph `H x y := Envies u A x y ∨ (x = pred i ∧ y = i)` of `Envies u A'`!
      let H : ι → ι → Prop := fun x y => Envies u A x y ∨ (x = pred i ∧ y = i)
      have hTi_le_Ai : u i T_i ≤ u i (A.bundle i) := by
        by_contra hgt
        push Not at hgt
        let C : PICycle u A := {
          verts := [i]
          nodup := List.nodup_singleton i
          pos_len := by simp
          newBundle := fun _ => T_i
          optGood := fun _ => some g
          improves := fun k => by
            have hk0 : k.val = 0 := by have := k.isLt; simp only [List.length_singleton] at this; omega
            simp only [hk0, List.getElem_cons_zero]; exact hgt
          not_efx0_envied := fun _ x z hz => hT_i.2.not_efx0_envied x z hz
          subset_next := fun k => by
            dsimp only
            have hmod : (k.val + 1) % ([i] : List ι).length = 0 := by simp
            simp only [hmod, List.getElem_cons_zero]
            exact ⟨hT_i.1, hT_i.2.1⟩
          goods_inj := fun k₁ k₂ _ _ _ => by
            have h1 := k₁.isLt; have h2 := k₂.isLt
            simp only [List.length_singleton] at h1 h2
            exact Fin.ext (by omega)
        }
        obtain ⟨B, hB_EFX, hpd, _, _⟩ := exists_paretoDominates_of_piCycle hEFX C
        exact hmax B hB_EFX hpd
      have hH_sub_env : ∀ x y, H x y → Envies u A' x y := by
        rintro x y (hxy | ⟨rfl, rfl⟩)
        · have hyi : y ≠ i := fun h => hi_unenv x (h ▸ hxy)
          unfold Envies
          rw [PartialAlloc.bundle_replaceBundle_ne _ _ _ _ hyi]
          by_cases hxi : x = i
          · subst x
            rw [PartialAlloc.bundle_replaceBundle_self]
            exact lt_of_le_of_lt hTi_le_Ai hxy
          · rw [PartialAlloc.bundle_replaceBundle_ne _ _ _ _ hxi]
            exact hxy
        · unfold Envies
          rw [PartialAlloc.bundle_replaceBundle_ne _ _ _ _ hpred_i_ne, PartialAlloc.bundle_replaceBundle_self]
          exact hT_i.2.2.1
      have hH_acyc : ∀ z, ¬ Relation.TransGen H z z := by
        intro z hloop
        have hH_irrefl : ∀ x, ¬ H x x := fun x hx =>
          hx.elim (envies_irrefl u A x) (fun ⟨h1, h2⟩ => hpred_i_ne (h1.symm.trans h2))
        obtain ⟨c, hcnodup, hclen2, hccyc⟩ := exists_simple_cycle_of_transGen hH_irrefl hloop
        -- Either `c` never uses `(pred i, i)` (contradicting `hacyc`), or it uses it once,
        -- giving a `Envies u A` path `i →* pred i` (contradicting `hmax` via `hT_i`)!
        by_cases huses : ∃ t : ℕ, ∃ ht : t < c.length,
            c[t]'ht = pred i ∧ c[(t + 1) % c.length]'(Nat.mod_lt _ (by omega)) = i
        · obtain ⟨t0, ht0, ht0_p, ht0_i⟩ := huses
          -- Walk around `c` from `(t0 + 1) % c.length` (`i`) to `t0` (`pred i`) in `c.length - 1` steps!
          have hstep_A : ∀ s (hs : s < c.length - 1),
              Envies u A (c[(t0 + 1 + s) % c.length]'(Nat.mod_lt _ (by omega)))
                (c[(t0 + 1 + (s + 1)) % c.length]'(Nat.mod_lt _ (by omega))) := by
            intro s hs
            have hidx_ne : (t0 + 1 + s) % c.length ≠ t0 := by
              intro heq
              have hmodeq : t0 ≡ t0 + 1 + s [MOD c.length] := by
                change t0 % c.length = (t0 + 1 + s) % c.length
                rw [Nat.mod_eq_of_lt ht0]
                exact heq.symm
              have hdiv : c.length ∣ (t0 + 1 + s) - t0 := (Nat.modEq_iff_dvd' (by omega)).mp hmodeq
              have hsub : (t0 + 1 + s) - t0 = s + 1 := by omega
              rw [hsub] at hdiv
              have := Nat.le_of_dvd (by omega) hdiv
              omega
            have hst := hccyc.2 ((t0 + 1 + s) % c.length) (Nat.mod_lt _ (by omega))
            have hmod_nxt : ((t0 + 1 + s) % c.length + 1) % c.length = (t0 + 1 + (s + 1)) % c.length := by
              rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]; congr 1
            have hpeq : c[((t0 + 1 + s) % c.length + 1) % c.length]'(Nat.mod_lt _ (by omega)) =
                c[(t0 + 1 + (s + 1)) % c.length]'(Nat.mod_lt _ (by omega)) := by congr 1
            rw [hpeq] at hst
            rcases hst with henv | ⟨heq_p, _⟩
            · exact henv
            · have hinj := (List.Nodup.getElem_inj_iff hcnodup).mp (heq_p.trans ht0_p.symm)
              exact absurd hinj hidx_ne
          have hreach_i : ∀ s (hs : s ≤ c.length - 1),
              Relation.ReflTransGen (Envies u A) i (c[(t0 + 1 + s) % c.length]'(Nat.mod_lt _ (by omega))) := by
            intro s hs
            induction s with
            | zero =>
              have : c[(t0 + 1 + 0) % c.length]'(Nat.mod_lt _ (by omega)) = i := by
                simpa [add_zero] using ht0_i
              rw [this]
            | succ s' ih =>
              exact (ih (by omega)).tail (hstep_A s' (by omega))
          have hreach_p := hreach_i (c.length - 1) le_rfl
          have hmod_end : (t0 + 1 + (c.length - 1)) % c.length = t0 := by
            have : t0 + 1 + (c.length - 1) = t0 + c.length := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt ht0]
          have hend : c[(t0 + 1 + (c.length - 1)) % c.length]'(Nat.mod_lt _ (by omega)) = pred i := by
            have : c[(t0 + 1 + (c.length - 1)) % c.length]'(Nat.mod_lt _ (by omega)) = c[t0]'ht0 := by congr 1
            exact this.trans ht0_p
          rw [hend] at hreach_p
          obtain ⟨C, _, _⟩ := exists_piCycle_of_envy_path_and_champion hEFX hreach_p hT_i
          obtain ⟨B, hB_EFX, hpd, _, _⟩ := exists_paretoDominates_of_piCycle hEFX C
          exact hmax B hB_EFX hpd
        · push Not at huses
          have hall_A : ∀ t (ht : t < c.length),
              Envies u A (c[t]'ht) (c[(t + 1) % c.length]'(Nat.mod_lt _ (by omega))) := fun t ht => by
            rcases hccyc.2 t ht with henv | ⟨hp', hi'⟩
            · exact henv
            · exact absurd hi' (huses t ht hp')
          have hreach : ∀ k (hk : k ≤ c.length), 0 < k →
              Relation.TransGen (Envies u A) (c[0]'(by omega)) (c[k % c.length]'(Nat.mod_lt _ (by omega))) := by
            intro k hk hkp
            induction k with
            | zero => omega
            | succ k' ih =>
              by_cases hk0 : k' = 0
              · subst hk0; simpa using Relation.TransGen.single (hall_A 0 (by omega))
              · have hprev := ih (by omega) (by omega)
                have hpeq : c[k' % c.length]'(Nat.mod_lt _ (by omega)) = c[k']'(by omega) := by
                  congr 1; exact Nat.mod_eq_of_lt (by omega)
                rw [hpeq] at hprev
                exact Relation.TransGen.tail hprev (hall_A k' (by omega))
          have hloop' := hreach c.length le_rfl (by omega)
          have h0 : c[c.length % c.length]'(Nat.mod_lt _ (by omega)) = c[0]'(by omega) := by
            congr 1; exact Nat.mod_self _
          rw [h0] at hloop'
          exact hacyc _ hloop'
      have hH_in : ∀ x, x ≠ j → ∃ y, H y x := by
        intro x hxj
        by_cases hxi : x = i
        · subst x; exact ⟨pred i, Or.inr ⟨rfl, rfl⟩⟩
        · have hnot_un := h1_envied x (hpair_ij x hxi hxj)
          unfold IsUnenvied at hnot_un; push Not at hnot_un
          obtain ⟨y, hyx⟩ := hnot_un
          exact ⟨y, Or.inl hyx⟩
      have hreach_H : Relation.ReflTransGen H j w := reflTransGen_from_unique_source hH_acyc hH_in w
      have hreach_A' : Relation.ReflTransGen (Envies u A') j w :=
        hreach_H.rec Relation.ReflTransGen.refl (fun _ hstep ih => ih.tail (hH_sub_env _ _ hstep))
      obtain ⟨C', hj_mem, _⟩ := exists_piCycle_of_envy_path_and_champion hA'_EFX hreach_A' hTw
      obtain ⟨A'', hA''_EFX, hpd', hlt', _⟩ := exists_paretoDominates_of_piCycle hA'_EFX C'
      exact hkill_lex A'' j hA''_EFX hj_end hji
        (fun x hxi => by
          rw [← PartialAlloc.bundle_replaceBundle_ne A i T_i hdisj_Ti hxi]
          exact hpd'.1 x)
        (by
          rw [← PartialAlloc.bundle_replaceBundle_ne A i T_i hdisj_Ti hji]
          exact hlt' j hj_mem)
    · -- **CASE 2-2**: `u i T_i < u i (A.bundle j)`!
      push Not at hcmp
      -- Segment `P = [j, predC i]` on `cyc`!
      let d_ji := cdist j (predC i hi_cyc) hj_cyc (hpredC_mem i hi_cyc)
      have hd_ji_lt : d_ji < L - 1 := by
        -- `predC i` is `L - 1` steps after `i`, and `j ≠ i`, so `dist(j, predC i) ≤ L - 2`!
        have hj_ne_i_idx : (cIdx j hj_cyc).val ≠ (cIdx i hi_cyc).val := fun h =>
          hji (by rw [← hcyc_cIdx j hj_cyc, ← hcyc_cIdx i hi_cyc]; congr 1)
        have hpred_idx : (cIdx (predC i hi_cyc) (hpredC_mem i hi_cyc)).val = ((cIdx i hi_cyc).val + L - 1) % L :=
          hcIdx_predC i hi_cyc
        dsimp only [d_ji, cdist]
        rw [hpred_idx]
        have hi_lt := (cIdx i hi_cyc).isLt; have hj_lt := (cIdx j hj_cyc).isLt
        have hmod : (((cIdx i hi_cyc).val + L - 1) % L + L - (cIdx j hj_cyc).val) % L < L - 1 := by
          by_cases hi0 : (cIdx i hi_cyc).val = 0
          · rw [hi0, zero_add, Nat.mod_eq_of_lt (by omega : L - 1 < L)]
            have : L - 1 + L - (cIdx j hj_cyc).val = (L - 1 - (cIdx j hj_cyc).val) + L := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
          · have h1 : (cIdx i hi_cyc).val + L - 1 = ((cIdx i hi_cyc).val - 1) + L := by omega
            rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : (cIdx i hi_cyc).val - 1 < L)]
            by_cases hle : (cIdx j hj_cyc).val ≤ (cIdx i hi_cyc).val - 1
            · have : (cIdx i hi_cyc).val - 1 + L - (cIdx j hj_cyc).val =
                  ((cIdx i hi_cyc).val - 1 - (cIdx j hj_cyc).val) + L := by omega
              rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
            · rw [Nat.mod_eq_of_lt (by omega)]; omega
        exact hmod
      let inSeg : ι → Prop := fun x =>
        ∃ hx : x ∈ cyc, cdist j x hj_cyc hx ≤ d_ji
      have hj_inSeg : inSeg j := ⟨hj_cyc, by simp [cdist]⟩
      have hpred_inSeg : inSeg (predC i hi_cyc) := ⟨hpredC_mem i hi_cyc, le_rfl⟩
      have hi_not_inSeg : ¬ inSeg i := by
        rintro ⟨hi', hle⟩
        have hdi : cdist j i hj_cyc hi' = d_ji + 1 := by
          have hpred_idx : (cIdx (predC i hi_cyc) (hpredC_mem i hi_cyc)).val = ((cIdx i hi_cyc).val + L - 1) % L :=
            hcIdx_predC i hi_cyc
          have hi_lt := (cIdx i hi_cyc).isLt; have hj_lt := (cIdx j hj_cyc).isLt
          have hj_ne_i_idx : (cIdx j hj_cyc).val ≠ (cIdx i hi_cyc).val := fun h =>
            hji (by rw [← hcyc_cIdx j hj_cyc, ← hcyc_cIdx i hi_cyc]; congr 1)
          dsimp only [d_ji, cdist] at hd_ji_lt ⊢
          rw [hpred_idx] at hd_ji_lt ⊢
          by_cases hi0 : (cIdx i hi_cyc).val = 0
          · rw [hi0] at hj_ne_i_idx ⊢
            simp only [zero_add, Nat.mod_eq_of_lt (by omega : L - 1 < L)]
            have h1 : L - 1 + L - (cIdx j hj_cyc).val = (L - 1 - (cIdx j hj_cyc).val) + L := by omega
            rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
          · have h1 : (cIdx i hi_cyc).val + L - 1 = ((cIdx i hi_cyc).val - 1) + L := by omega
            rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : (cIdx i hi_cyc).val - 1 < L)]
            by_cases hle' : (cIdx j hj_cyc).val ≤ (cIdx i hi_cyc).val - 1
            · have h2 : (cIdx i hi_cyc).val - 1 + L - (cIdx j hj_cyc).val =
                  ((cIdx i hi_cyc).val - 1 - (cIdx j hj_cyc).val) + L := by omega
              have h3 : (cIdx i hi_cyc).val + L - (cIdx j hj_cyc).val =
                  ((cIdx i hi_cyc).val - (cIdx j hj_cyc).val) + L := by omega
              rw [h2, h3, Nat.add_mod_right, Nat.add_mod_right,
                Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
            · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
        omega
      have hsucc_inSeg : ∀ x (hx : x ∈ cyc), inSeg x → x ≠ predC i hi_cyc →
          inSeg (succC x hx) ∧ succC x hx ≠ j ∧ succC x hx ≠ i := by
        intro x hx ⟨_, hle⟩ hne_p
        have hdist_lt : cdist j x hj_cyc hx < d_ji := by
          have hne_d : cdist j x hj_cyc hx ≠ d_ji := by
            intro heq
            apply hne_p
            -- Equal distance from `j` mod `L` implies equal index!
            have hidx_eq : (cIdx x hx).val = (cIdx (predC i hi_cyc) (hpredC_mem i hi_cyc)).val := by
              dsimp only [d_ji, cdist] at heq
              have hxlt := (cIdx x hx).isLt; have hplt := (cIdx (predC i hi_cyc) (hpredC_mem i hi_cyc)).isLt
              have hjlt := (cIdx j hj_cyc).isLt
              by_cases ha : (cIdx j hj_cyc).val ≤ (cIdx x hx).val <;>
              by_cases hb : (cIdx j hj_cyc).val ≤ (cIdx (predC i hi_cyc) (hpredC_mem i hi_cyc)).val
              · have h1 : (cIdx x hx).val + L - (cIdx j hj_cyc).val = ((cIdx x hx).val - (cIdx j hj_cyc).val) + L := by omega
                have h2 : (cIdx (predC i hi_cyc) (hpredC_mem i hi_cyc)).val + L - (cIdx j hj_cyc).val =
                    ((cIdx (predC i hi_cyc) (hpredC_mem i hi_cyc)).val - (cIdx j hj_cyc).val) + L := by omega
                rw [h1, h2, Nat.add_mod_right, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at heq; omega
              · have h1 : (cIdx x hx).val + L - (cIdx j hj_cyc).val = ((cIdx x hx).val - (cIdx j hj_cyc).val) + L := by omega
                rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at heq; omega
              · have h2 : (cIdx (predC i hi_cyc) (hpredC_mem i hi_cyc)).val + L - (cIdx j hj_cyc).val =
                    ((cIdx (predC i hi_cyc) (hpredC_mem i hi_cyc)).val - (cIdx j hj_cyc).val) + L := by omega
                rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at heq; omega
              · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at heq; omega
            rw [← hcyc_cIdx x hx, ← hcyc_cIdx (predC i hi_cyc) (hpredC_mem i hi_cyc)]
            congr 1
          omega
        have hdist_succ : cdist j (succC x hx) hj_cyc (hsuccC_mem x hx) = cdist j x hj_cyc hx + 1 := by
          have hsidx : (cIdx (succC x hx) (hsuccC_mem x hx)).val = ((cIdx x hx).val + 1) % L :=
            hcIdx_succC x hx
          dsimp only [cdist] at hdist_lt ⊢
          rw [hsidx]
          have hxlt := (cIdx x hx).isLt; have hjlt := (cIdx j hj_cyc).isLt
          by_cases hxl : (cIdx x hx).val + 1 < L
          · rw [Nat.mod_eq_of_lt hxl]
            by_cases hle' : (cIdx j hj_cyc).val ≤ (cIdx x hx).val
            · have h1 : (cIdx x hx).val + L - (cIdx j hj_cyc).val = ((cIdx x hx).val - (cIdx j hj_cyc).val) + L := by omega
              have h2 : (cIdx x hx).val + 1 + L - (cIdx j hj_cyc).val = ((cIdx x hx).val + 1 - (cIdx j hj_cyc).val) + L := by omega
              rw [h1, h2, Nat.add_mod_right, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
            · by_cases hjeq : (cIdx x hx).val + 1 = (cIdx j hj_cyc).val
              · rw [Nat.mod_eq_of_lt (by omega)] at hdist_lt; omega
              · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
          · have hxe : (cIdx x hx).val + 1 = L := by omega
            rw [hxe, Nat.mod_self, zero_add]
            by_cases hj0 : (cIdx j hj_cyc).val = 0
            · rw [hj0, Nat.sub_zero] at hdist_lt
              have : (cIdx x hx).val + L = (L - 1) + L := by omega
              rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hdist_lt; omega
            · have h1 : (cIdx x hx).val + L - (cIdx j hj_cyc).val = (L - 1 - (cIdx j hj_cyc).val) + L := by omega
              rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
        refine ⟨⟨hsuccC_mem x hx, by omega⟩, ?_, ?_⟩
        · intro heq
          have h0 : cdist j (succC x hx) hj_cyc (hsuccC_mem x hx) = 0 := by
            have : cIdx (succC x hx) (hsuccC_mem x hx) = cIdx j hj_cyc :=
              hcIdx_congr _ (hsuccC_mem x hx) _ hj_cyc heq
            dsimp only [cdist]; rw [this]; simp
          omega
        · intro heq
          exact hi_not_inSeg (heq ▸ ⟨hsuccC_mem x hx, by omega⟩)
      -- Define `A'`: `i ↦ A.bundle j`, `predC i ↦ T_i`, `x ∈ inSeg \ {predC i} ↦ A.bundle (succC x)`, else `A.bundle x`!
      let newB : ι → Finset γ := fun x =>
        if x = i then A.bundle j
        else if x = predC i hi_cyc then T_i
        else if hx : inSeg x then A.bundle (succC x hx.1)
        else A.bundle x
      have hdisj_newB : Pairwise (fun x y => Disjoint (newB x) (newB y)) := by
        -- Every `x ≠ predC i` maps injectively to a source `src x` with `newB x = A.bundle (src x)`,
        -- while `predC i` takes `T_i ⊆ insert g (A.bundle i)` (`src` never hits `i`!)
        let src : ι → ι := fun x =>
          if x = i then j
          else if x = predC i hi_cyc then i
          else if hx : inSeg x then succC x hx.1
          else x
        have hsrc_inj : Function.Injective src := by
          intro x y hxy
          dsimp only [src] at hxy
          split_ifs at hxy with hx1 hy1 hy2 hy3 hx2 hy1' hy2' hy3' hx3 hy1'' hy2'' hy3'' hy1''' hy2''' hy3'''
          · exact hx1.trans hy1.symm
          · exact absurd hxy hji
          · exact absurd hxy.symm (hsucc_inSeg y hy3.1 hy3 hy2).2.1
          · exact absurd (hxy ▸ hj_inSeg) hy3
          · exact absurd hxy.symm hji
          · exact hx2.trans hy2'.symm
          · exact absurd hxy.symm (hsucc_inSeg y hy3'.1 hy3' hy2').2.2
          · exact absurd hxy.symm hy1'
          · exact absurd hxy (hsucc_inSeg x hx3.1 hx3 hx2).2.1
          · exact absurd hxy (hsucc_inSeg x hx3.1 hx3 hx2).2.2
          · exact hsuccC_inj x hx3.1 y hy3''.1 hxy
          · exact absurd (hxy ▸ (hsucc_inSeg x hx3.1 hx3 hx2).1) hy3''
          · exact absurd (hxy.symm ▸ hj_inSeg) hx3
          · exact absurd hxy hx1
          · exact absurd (hxy.symm ▸ (hsucc_inSeg y hy3'''.1 hy3''' hy2''').1) hx3
          · exact hxy
        intro x y hxy
        have hne_s : src x ≠ src y := fun h => hxy (hsrc_inj h)
        have hi_ne_p : i ≠ predC i hi_cyc := fun h =>
          hpred_i_ne ((hpredC_eq_pred i hi_cyc).symm.trans h.symm)
        have hsub_s : ∀ z, (z = predC i hi_cyc ∧ newB z ⊆ insert g (A.bundle (src z))) ∨
            (z ≠ predC i hi_cyc ∧ newB z = A.bundle (src z)) := fun z => by
          dsimp only [newB, src]
          by_cases hz1 : z = i
          · right; subst z; simp [hi_ne_p]
          · by_cases hz2 : z = predC i hi_cyc
            · left; subst z; simp [hi_ne_p.symm]; exact hT_i.2.1
            · right; split_ifs with hz3 <;> simp [hz2]
        rcases hsub_s x with ⟨hxp, hxsub⟩ | ⟨_, hxeq⟩ <;> rcases hsub_s y with ⟨hyp, _⟩ | ⟨_, hyeq⟩
        · exact absurd (hxp.trans hyp.symm) hxy
        · rw [hyeq]
          refine Disjoint.mono_left hxsub ?_
          rw [Finset.disjoint_insert_left]
          exact ⟨A.not_mem_bundle_of_mem_pool hT_i.1 _, A.pairwise_disjoint hne_s⟩
        · rw [hxeq]
          refine Disjoint.mono_right (by assumption) ?_
          rw [Finset.disjoint_insert_right]
          exact ⟨A.not_mem_bundle_of_mem_pool hT_i.1 _, A.pairwise_disjoint hne_s⟩
        · rw [hxeq, hyeq]
          exact A.pairwise_disjoint hne_s
      let A' : PartialAlloc ι γ := ⟨newB, hdisj_newB⟩
      have hA'_ge : ∀ x, x ≠ i → u x (A.bundle x) ≤ u x (A'.bundle x) := by
        intro x hxi
        change u x (A.bundle x) ≤ u x (newB x)
        dsimp only [newB]
        simp only [hxi, ↓reduceIte]
        split_ifs with hxp hxseg
        · subst hxp; rw [hpredC_eq_pred i hi_cyc]; exact le_of_lt hT_i.2.2.1
        · have hs := hsucc_inSeg x hxseg.1 hxseg hxp
          have hnp : succC x hxseg.1 ≠ p := fun h => by
            rcases hi_pq with rfl | rfl
            · exact hs.2.2 h
            · have : j = p := by by_contra hne; exact h1_envied j (hcard1_of_ne j hne hji) hj_unenv
              exact hs.2.1 (this ▸ h)
          have hnq : succC x hxseg.1 ≠ q := fun h => by
            rcases hi_pq with rfl | rfl
            · have : j = q := by by_contra hne; exact h1_envied j (hcard1_of_ne j hji hne) hj_unenv
              exact hs.2.1 (this ▸ h)
            · exact hs.2.2 h
          exact le_of_lt (hstep_env x hxseg.1 hnp hnq)
        · exact le_rfl
      have hA'_lt_j : u j (A.bundle j) < u j (A'.bundle j) := by
        change u j (A.bundle j) < u j (newB j)
        dsimp only [newB]
        simp only [hji, ↓reduceIte]
        by_cases hjp : j = predC i hi_cyc
        · simp only [hjp, ↓reduceIte]
          rw [hpredC_eq_pred i hi_cyc]; exact hT_i.2.2.1
        · simp only [hjp, ↓reduceIte, hj_inSeg, ↓reduceDIte]
          have hs := hsucc_inSeg j hj_cyc hj_inSeg hjp
          have hnp : succC j hj_cyc ≠ p := fun h => by
            rcases hi_pq with rfl | rfl
            · exact hs.2.2 h
            · have : j = p := by by_contra hne; exact h1_envied j (hcard1_of_ne j hne hji) hj_unenv
              exact hs.2.1 (this ▸ h)
          have hnq : succC j hj_cyc ≠ q := fun h => by
            rcases hi_pq with rfl | rfl
            · have : j = q := by by_contra hne; exact h1_envied j (hcard1_of_ne j hji hne) hj_unenv
              exact hs.2.1 (this ▸ h)
            · exact hs.2.2 h
          exact hstep_env j hj_cyc hnp hnq
      have hA'_EFX : IsEFX0 u A' := by
        intro x y h hh
        change u x (newB y \ {h}) ≤ u x (newB x)
        have hh' : h ∈ newB y := hh
        by_cases hyi : y = i
        · subst y
          simp only [newB, ↓reduceIte] at hh' ⊢
          by_cases hxi : x = i
          · subst x; simp only [↓reduceIte]; exact hsm.monotone i Finset.sdiff_subset
          · exact le_trans (hEFX x j h hh') (hA'_ge x hxi)
        · by_cases hyp : y = predC i hi_cyc
          · subst y
            simp only [newB, hyi, ↓reduceIte] at hh' ⊢
            by_cases hxi : x = i
            · subst x; simp only [↓reduceIte]
              exact le_of_lt (lt_of_le_of_lt (hsm.monotone i Finset.sdiff_subset) hcmp)
            · exact le_trans (hT_i.2.not_efx0_envied x h hh') (hA'_ge x hxi)
          · -- `newB y` is a 1-bundle!
            have hcard1_y : (newB y).card = 1 := by
              dsimp only [newB]
              simp only [hyi, hyp, ↓reduceIte]
              split_ifs with hyseg
              · have hs := hsucc_inSeg y hyseg.1 hyseg hyp
                exact hpair_ij (succC y hyseg.1) hs.2.2 hs.2.1
              · have hyj : y ≠ j := fun h => hyseg (h ▸ hj_inSeg)
                exact hpair_ij y hyi hyj
            exact efx0_of_card_le_one hsm.monotone (le_of_eq hcard1_y) x hh'
      exact hkill_lex A' j hA'_EFX hj_end hji hA'_ge hA'_lt_j
  · -- **CASE 1**: `i ∉ {p, q}`! So `i ∈ {predC p, predC q}` is a 1-agent, `s := succC i ∈ {p, q}`,
    -- and `j` is the OTHER element of `{p, q}`!
    push Not at hi_pq
    obtain ⟨s, j, T_j, hsj, hs_cyc, hj_cyc, hs_pq, hj_pq, hi_cyc, hsi_eq, hT_j, hpair_sj⟩ :
        ∃ (s j : ι) (T_j : Finset γ), s ≠ j ∧ s ∈ cyc ∧ j ∈ cyc ∧ (s = p ∨ s = q) ∧ (j = p ∨ j = q) ∧
          ∃ hi_cyc : i ∈ cyc, succC i hi_cyc = s ∧ Champions u A g (pred j) j T_j ∧
          (∀ x, x ≠ s → x ≠ j → (A.bundle x).card = 1) := by
      have hi_pred : i = predC p hp_cyc ∨ i = predC q hq_cyc := by
        simp only [endpts, Finset.mem_insert, Finset.mem_singleton] at hi_end
        rcases hi_end with h | h | h | h
        · exact absurd h hi_pq.1
        · exact absurd h hi_pq.2
        · exact Or.inl h
        · exact Or.inr h
      rcases hi_pred with rfl | rfl
      · exact ⟨p, q, Tq, hpq, hp_cyc, hq_cyc, Or.inl rfl, Or.inr rfl,
          hpredC_mem p hp_cyc, hsuccC_predC p hp_cyc, hTq, fun x h1 h2 => hcard1_of_ne x h1 h2⟩
      · exact ⟨q, p, Tp, hpq.symm, hq_cyc, hp_cyc, Or.inr rfl, Or.inl rfl,
          hpredC_mem q hq_cyc, hsuccC_predC q hq_cyc, hTp, fun x h1 h2 => hcard1_of_ne x h2 h1⟩
    have his : i ≠ s := fun h =>
      hs_pq.elim (fun h1 => hi_pq.1 (h.trans h1)) (fun h2 => hi_pq.2 (h.trans h2))
    have hji : j ≠ i := fun h =>
      hj_pq.elim (fun h1 => hi_pq.1 (h.symm.trans h1)) (fun h2 => hi_pq.2 (h.symm.trans h2))
    have hj_end : j ∈ endpts := by
      rcases hj_pq with rfl | rfl <;> simp [endpts]
    have hstep_env_sj : ∀ x (hx : x ∈ cyc), succC x hx ≠ s → succC x hx ≠ j →
        Envies u A x (succC x hx) := by
      intro x hx hns hnj
      have hnp : succC x hx ≠ p := fun hp' => by
        have h1_p : (A.bundle p).card ≠ 1 := (Finset.mem_filter.mp (by rw [hnonOne_eq]; simp : p ∈ nonOne)).2
        exact h1_p (hp' ▸ hpair_sj (succC x hx) hns hnj)
      have hnq : succC x hx ≠ q := fun hq' => by
        have h1_q : (A.bundle q).card ≠ 1 := (Finset.mem_filter.mp (by rw [hnonOne_eq]; simp : q ∈ nonOne)).2
        exact h1_q (hq' ▸ hpair_sj (succC x hx) hns hnj)
      exact hstep_env x hx hnp hnq
    by_cases hcmp : u i (A.bundle s) ≤ u i T_j
    · -- **CASE 1-1**: `u i (A.bundle s) ≤ u i T_j`!
      -- Walk segment `[j, predC i]` on `cyc` (does NOT contain `i` or `s`!)
      let d_ji := cdist j (predC i hi_cyc) hj_cyc (hpredC_mem i hi_cyc)
      have hd_ji_lt : d_ji < L - 1 := by
        have hj_ne_i_idx : (cIdx j hj_cyc).val ≠ (cIdx i hi_cyc).val := fun h =>
          hji (by rw [← hcyc_cIdx j hj_cyc, ← hcyc_cIdx i hi_cyc]; congr 1)
        have hpred_idx : (cIdx (predC i hi_cyc) (hpredC_mem i hi_cyc)).val = ((cIdx i hi_cyc).val + L - 1) % L :=
          hcIdx_predC i hi_cyc
        dsimp only [d_ji, cdist]; rw [hpred_idx]
        have hi_lt := (cIdx i hi_cyc).isLt; have hj_lt := (cIdx j hj_cyc).isLt
        by_cases hi0 : (cIdx i hi_cyc).val = 0
        · rw [hi0, zero_add, Nat.mod_eq_of_lt (by omega : L - 1 < L)]
          have : L - 1 + L - (cIdx j hj_cyc).val = (L - 1 - (cIdx j hj_cyc).val) + L := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
        · have h1 : (cIdx i hi_cyc).val + L - 1 = ((cIdx i hi_cyc).val - 1) + L := by omega
          rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : (cIdx i hi_cyc).val - 1 < L)]
          by_cases hle : (cIdx j hj_cyc).val ≤ (cIdx i hi_cyc).val - 1
          · have : (cIdx i hi_cyc).val - 1 + L - (cIdx j hj_cyc).val =
                ((cIdx i hi_cyc).val - 1 - (cIdx j hj_cyc).val) + L := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
          · rw [Nat.mod_eq_of_lt (by omega)]; omega
      let inSeg : ι → Prop := fun x => ∃ hx : x ∈ cyc, cdist j x hj_cyc hx ≤ d_ji
      have hj_inSeg : inSeg j := ⟨hj_cyc, by simp [cdist]⟩
      have hdist_i : cdist j i hj_cyc hi_cyc = d_ji + 1 := by
        have hpred_idx : (cIdx (predC i hi_cyc) (hpredC_mem i hi_cyc)).val = ((cIdx i hi_cyc).val + L - 1) % L :=
          hcIdx_predC i hi_cyc
        have hi_lt := (cIdx i hi_cyc).isLt; have hj_lt := (cIdx j hj_cyc).isLt
        have hj_ne_i_idx : (cIdx j hj_cyc).val ≠ (cIdx i hi_cyc).val := fun h =>
          hji (by rw [← hcyc_cIdx j hj_cyc, ← hcyc_cIdx i hi_cyc]; congr 1)
        dsimp only [d_ji, cdist] at hd_ji_lt ⊢
        rw [hpred_idx] at hd_ji_lt ⊢
        by_cases hi0 : (cIdx i hi_cyc).val = 0
        · rw [hi0] at hj_ne_i_idx ⊢
          simp only [zero_add, Nat.mod_eq_of_lt (by omega : L - 1 < L)]
          have h1 : L - 1 + L - (cIdx j hj_cyc).val = (L - 1 - (cIdx j hj_cyc).val) + L := by omega
          rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
        · have h1 : (cIdx i hi_cyc).val + L - 1 = ((cIdx i hi_cyc).val - 1) + L := by omega
          rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : (cIdx i hi_cyc).val - 1 < L)]
          by_cases hle' : (cIdx j hj_cyc).val ≤ (cIdx i hi_cyc).val - 1
          · have h2 : (cIdx i hi_cyc).val - 1 + L - (cIdx j hj_cyc).val =
                ((cIdx i hi_cyc).val - 1 - (cIdx j hj_cyc).val) + L := by omega
            have h3 : (cIdx i hi_cyc).val + L - (cIdx j hj_cyc).val =
                ((cIdx i hi_cyc).val - (cIdx j hj_cyc).val) + L := by omega
            rw [h2, h3, Nat.add_mod_right, Nat.add_mod_right,
              Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
          · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
      have hi_not_inSeg : ¬ inSeg i := fun ⟨_, hle⟩ => by omega
      have hs_not_inSeg : ¬ inSeg s := by
        rintro ⟨hs', hle⟩
        -- `s = succC i`, so `cdist j s = (d_ji + 2) % L`; since `s ≠ j`, `d_ji + 2 < L`, contradicting `≤ d_ji`!
        have hsidx : (cIdx s hs').val = ((cIdx i hi_cyc).val + 1) % L := by
          have h1 : cIdx s hs' = cIdx (succC i hi_cyc) (hsuccC_mem i hi_cyc) :=
            hcIdx_congr _ hs' _ (hsuccC_mem i hi_cyc) hsi_eq.symm
          rw [h1]; exact hcIdx_succC i hi_cyc
        have hds : cdist j s hj_cyc hs' = (d_ji + 2) % L := by
          have hdi' := hdist_i
          dsimp only [cdist] at hdi' ⊢
          rw [hsidx]
          have hi_lt := (cIdx i hi_cyc).isLt; have hj_lt := (cIdx j hj_cyc).isLt
          have h1 : (((cIdx i hi_cyc).val + 1) % L + L - (cIdx j hj_cyc).val) % L =
              (((cIdx i hi_cyc).val + L - (cIdx j hj_cyc).val) % L + 1) % L := by
            by_cases hil : (cIdx i hi_cyc).val + 1 < L
            · rw [Nat.mod_eq_of_lt hil]
              rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
              congr 1; omega
            · have hie : (cIdx i hi_cyc).val + 1 = L := by omega
              rw [hie, Nat.mod_self, zero_add]
              rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
              have : (cIdx i hi_cyc).val + L - (cIdx j hj_cyc).val + 1 = (L - (cIdx j hj_cyc).val) + L := by omega
              rw [this, Nat.add_mod_right]
          rw [h1, hdi']
        have hne_0 : cdist j s hj_cyc hs' ≠ 0 := by
          intro h0
          apply hsj
          have hidx_eq : (cIdx s hs').val = (cIdx j hj_cyc).val := by
            dsimp only [cdist] at h0
            have hslt := (cIdx s hs').isLt; have hjlt := (cIdx j hj_cyc).isLt
            by_cases hle' : (cIdx j hj_cyc).val ≤ (cIdx s hs').val
            · have h1 : (cIdx s hs').val + L - (cIdx j hj_cyc).val = ((cIdx s hs').val - (cIdx j hj_cyc).val) + L := by omega
              rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at h0; omega
            · rw [Nat.mod_eq_of_lt (by omega)] at h0; omega
          rw [← hcyc_cIdx s hs', ← hcyc_cIdx j hj_cyc]; congr 1
        have hltL : d_ji + 2 < L := by
          by_contra hge
          have heqL : d_ji + 2 = L := by omega
          rw [heqL, Nat.mod_self] at hds
          exact hne_0 hds
        rw [Nat.mod_eq_of_lt hltL] at hds
        omega
      have hsucc_seg_props : ∀ x (hx : x ∈ cyc), inSeg x →
          (inSeg (succC x hx) ∨ succC x hx = i) ∧ succC x hx ≠ j ∧ succC x hx ≠ s := by
        intro x hx ⟨_, hle⟩
        have hdist_succ : cdist j (succC x hx) hj_cyc (hsuccC_mem x hx) = cdist j x hj_cyc hx + 1 := by
          have hsidx : (cIdx (succC x hx) (hsuccC_mem x hx)).val = ((cIdx x hx).val + 1) % L :=
            hcIdx_succC x hx
          dsimp only [cdist] at hle ⊢
          rw [hsidx]
          have hxlt := (cIdx x hx).isLt; have hjlt := (cIdx j hj_cyc).isLt
          by_cases hxl : (cIdx x hx).val + 1 < L
          · rw [Nat.mod_eq_of_lt hxl]
            by_cases hle' : (cIdx j hj_cyc).val ≤ (cIdx x hx).val
            · have h1 : (cIdx x hx).val + L - (cIdx j hj_cyc).val = ((cIdx x hx).val - (cIdx j hj_cyc).val) + L := by omega
              have h2 : (cIdx x hx).val + 1 + L - (cIdx j hj_cyc).val = ((cIdx x hx).val + 1 - (cIdx j hj_cyc).val) + L := by omega
              rw [h1, h2, Nat.add_mod_right, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
            · by_cases hjeq : (cIdx x hx).val + 1 = (cIdx j hj_cyc).val
              · rw [Nat.mod_eq_of_lt (by omega)] at hle; omega
              · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
          · have hxe : (cIdx x hx).val + 1 = L := by omega
            rw [hxe, Nat.mod_self, zero_add]
            by_cases hj0 : (cIdx j hj_cyc).val = 0
            · rw [hj0, Nat.sub_zero] at hle
              have : (cIdx x hx).val + L = (L - 1) + L := by omega
              rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hle; omega
            · have h1 : (cIdx x hx).val + L - (cIdx j hj_cyc).val = (L - 1 - (cIdx j hj_cyc).val) + L := by omega
              rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
        refine ⟨?_, ?_, ?_⟩
        · by_cases hlt : cdist j x hj_cyc hx < d_ji
          · left; exact ⟨hsuccC_mem x hx, by omega⟩
          · right
            have heq_d : cdist j (succC x hx) hj_cyc (hsuccC_mem x hx) = cdist j i hj_cyc hi_cyc := by omega
            have hidx_eq : (cIdx (succC x hx) (hsuccC_mem x hx)).val = (cIdx i hi_cyc).val := by
              dsimp only [cdist] at heq_d
              have h1lt := (cIdx (succC x hx) (hsuccC_mem x hx)).isLt
              have h2lt := (cIdx i hi_cyc).isLt; have hjlt := (cIdx j hj_cyc).isLt
              by_cases ha : (cIdx j hj_cyc).val ≤ (cIdx (succC x hx) (hsuccC_mem x hx)).val <;>
              by_cases hb : (cIdx j hj_cyc).val ≤ (cIdx i hi_cyc).val
              · have h1 : (cIdx (succC x hx) (hsuccC_mem x hx)).val + L - (cIdx j hj_cyc).val =
                    ((cIdx (succC x hx) (hsuccC_mem x hx)).val - (cIdx j hj_cyc).val) + L := by omega
                have h2 : (cIdx i hi_cyc).val + L - (cIdx j hj_cyc).val =
                    ((cIdx i hi_cyc).val - (cIdx j hj_cyc).val) + L := by omega
                rw [h1, h2, Nat.add_mod_right, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at heq_d; omega
              · have h1 : (cIdx (succC x hx) (hsuccC_mem x hx)).val + L - (cIdx j hj_cyc).val =
                    ((cIdx (succC x hx) (hsuccC_mem x hx)).val - (cIdx j hj_cyc).val) + L := by omega
                rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at heq_d; omega
              · have h2 : (cIdx i hi_cyc).val + L - (cIdx j hj_cyc).val =
                    ((cIdx i hi_cyc).val - (cIdx j hj_cyc).val) + L := by omega
                rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at heq_d; omega
              · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at heq_d; omega
            rw [← hcyc_cIdx (succC x hx) (hsuccC_mem x hx), ← hcyc_cIdx i hi_cyc]; congr 1
        · intro heq
          have h0 : cdist j (succC x hx) hj_cyc (hsuccC_mem x hx) = 0 := by
            have : cIdx (succC x hx) (hsuccC_mem x hx) = cIdx j hj_cyc :=
              hcIdx_congr _ (hsuccC_mem x hx) _ hj_cyc heq
            dsimp only [cdist]; rw [this]; simp
          omega
        · intro heq
          exact hs_not_inSeg (by
            have hxi : x = i := by
              rw [← hpredC_succC x hx, ← hpredC_succC i hi_cyc]
              exact hpredC_congr _ (hsuccC_mem x hx) _ (hsuccC_mem i hi_cyc) (heq.trans hsi_eq.symm)
            exact absurd (hxi ▸ ⟨hx, hle⟩) hi_not_inSeg)
      -- Define `A'`: `i ↦ T_j`, `x ∈ inSeg ↦ A.bundle (succC x)`, else `A.bundle x`!
      let newB : ι → Finset γ := fun x =>
        if x = i then T_j
        else if hx : inSeg x then A.bundle (succC x hx.1)
        else A.bundle x
      have hdisj_newB : Pairwise (fun x y => Disjoint (newB x) (newB y)) := by
        let src : ι → ι := fun x =>
          if x = i then j
          else if hx : inSeg x then succC x hx.1
          else x
        have hsrc_inj : Function.Injective src := by
          intro x y hxy
          dsimp only [src] at hxy
          split_ifs at hxy with hx1 hy1 hy2 hx2 hy1' hy2' hy1'' hy2''
          · exact hx1.trans hy1.symm
          · exact absurd hxy.symm (hsucc_seg_props y hy2.1 hy2).2.1
          · exact absurd (hxy ▸ hj_inSeg) hy2
          · exact absurd hxy (hsucc_seg_props x hx2.1 hx2).2.1
          · exact hsuccC_inj x hx2.1 y hy2'.1 hxy
          · rcases (hsucc_seg_props x hx2.1 hx2).1 with h1 | h2
            · exact absurd (hxy ▸ h1) hy2'
            · exact absurd (hxy ▸ h2) hy1'
          · exact absurd (hxy.symm ▸ hj_inSeg) hx2
          · rcases (hsucc_seg_props y hy2''.1 hy2'').1 with h1 | h2
            · exact absurd (hxy.symm ▸ h1) hx2
            · exact absurd (hxy.symm ▸ h2) hx1
          · exact hxy
        intro x y hxy
        have hne_s : src x ≠ src y := fun h => hxy (hsrc_inj h)
        have hsub_s : ∀ z, (z = i ∧ newB z ⊆ insert g (A.bundle (src z))) ∨
            (z ≠ i ∧ newB z = A.bundle (src z)) := fun z => by
          dsimp only [newB, src]
          by_cases hz1 : z = i
          · left; simp [hz1]; exact hT_j.2.1
          · right; split_ifs with hz2 <;> simp [hz1]
        rcases hsub_s x with ⟨hxi, hxsub⟩ | ⟨_, hxeq⟩ <;> rcases hsub_s y with ⟨hyi, _⟩ | ⟨_, hyeq⟩
        · exact absurd (hxi.trans hyi.symm) hxy
        · rw [hyeq]; refine Disjoint.mono_left hxsub ?_
          rw [Finset.disjoint_insert_left]
          exact ⟨A.not_mem_bundle_of_mem_pool hT_j.1 _, A.pairwise_disjoint hne_s⟩
        · rw [hxeq]; refine Disjoint.mono_right (by assumption) ?_
          rw [Finset.disjoint_insert_right]
          exact ⟨A.not_mem_bundle_of_mem_pool hT_j.1 _, A.pairwise_disjoint hne_s⟩
        · rw [hxeq, hyeq]; exact A.pairwise_disjoint hne_s
      let A' : PartialAlloc ι γ := ⟨newB, hdisj_newB⟩
      have hA'_ge : ∀ x, x ≠ i → u x (A.bundle x) ≤ u x (A'.bundle x) := by
        intro x hxi
        change u x (A.bundle x) ≤ u x (newB x)
        dsimp only [newB]; simp only [hxi, ↓reduceIte]
        split_ifs with hxseg
        · have hs := hsucc_seg_props x hxseg.1 hxseg
          exact le_of_lt (hstep_env_sj x hxseg.1 hs.2.2 hs.2.1)
        · exact le_rfl
      have hA'_lt_j : u j (A.bundle j) < u j (A'.bundle j) := by
        change u j (A.bundle j) < u j (newB j)
        dsimp only [newB]; simp only [hji, hj_inSeg, ↓reduceIte, ↓reduceDIte]
        have hs := hsucc_seg_props j hj_cyc hj_inSeg
        exact hstep_env_sj j hj_cyc hs.2.2 hs.2.1
      have hA'_EFX : IsEFX0 u A' := by
        intro x y h hh
        change u x (newB y \ {h}) ≤ u x (newB x)
        have hh' : h ∈ newB y := hh
        by_cases hyi : y = i
        · subst y; simp only [newB, ↓reduceIte] at hh' ⊢
          by_cases hxi : x = i
          · subst x; simp only [↓reduceIte]; exact hsm.monotone i Finset.sdiff_subset
          · exact le_trans (hT_j.2.not_efx0_envied x h hh') (hA'_ge x hxi)
        · by_cases hys : y = s
          · subst y; simp only [newB, hyi, hs_not_inSeg, ↓reduceIte, ↓reduceDIte] at hh' ⊢
            by_cases hxi : x = i
            · subst x; simp only [↓reduceIte]
              exact le_trans (hsm.monotone i Finset.sdiff_subset) hcmp
            · exact le_trans (hEFX x s h hh') (hA'_ge x hxi)
          · have hcard1_y : (newB y).card = 1 := by
              dsimp only [newB]; simp only [hyi, ↓reduceIte]
              split_ifs with hyseg
              · have hs := hsucc_seg_props y hyseg.1 hyseg
                exact hpair_sj (succC y hyseg.1) hs.2.2 hs.2.1
              · have hyj : y ≠ j := fun h => hyseg (h ▸ hj_inSeg)
                exact hpair_sj y hys hyj
            exact efx0_of_card_le_one hsm.monotone (le_of_eq hcard1_y) x hh'
      exact hkill_lex A' j hA'_EFX hj_end hji hA'_ge hA'_lt_j
    · -- **CASE 1-2**: `u i T_j < u i (A.bundle s)`!
      -- Rotate ALL of `cyc`: `predC j ↦ T_j`, every `x ∈ cyc \ {predC j} ↦ A.bundle (succC x)`, else `A.bundle x`!
      push Not at hcmp
      have hi_ne_pj : i ≠ predC j hj_cyc := fun heq => by
        have h1 : succC i hi_cyc = succC (predC j hj_cyc) (hpredC_mem j hj_cyc) := by congr 1
        rw [hsi_eq, hsuccC_predC j hj_cyc] at h1
        exact hsj h1
      let newB : ι → Finset γ := fun x =>
        if x = predC j hj_cyc then T_j
        else if hx : x ∈ cyc then A.bundle (succC x hx)
        else A.bundle x
      have hdisj_newB : Pairwise (fun x y => Disjoint (newB x) (newB y)) := by
        let src : ι → ι := fun x =>
          if x = predC j hj_cyc then j
          else if hx : x ∈ cyc then succC x hx
          else x
        have hsrc_inj : Function.Injective src := by
          intro x y hxy
          dsimp only [src] at hxy
          split_ifs at hxy with hx1 hy1 hy2 hx2 hy1' hy2' hy1'' hy2''
          · exact hx1.trans hy1.symm
          · exact absurd ((hpredC_succC y hy2).symm.trans (hpredC_congr _ (hsuccC_mem y hy2) _ hj_cyc hxy.symm)) hy1
          · exact absurd (hxy ▸ hj_cyc) hy2
          · exact absurd ((hpredC_succC x hx2).symm.trans (hpredC_congr _ (hsuccC_mem x hx2) _ hj_cyc hxy)) hx1
          · exact hsuccC_inj x hx2 y hy2' hxy
          · exact absurd (hxy ▸ hsuccC_mem x hx2) hy2'
          · exact absurd (hxy.symm ▸ hj_cyc) hx2
          · exact absurd (hxy.symm ▸ hsuccC_mem y hy2'') hx2
          · exact hxy
        intro x y hxy
        have hne_s : src x ≠ src y := fun h => hxy (hsrc_inj h)
        have hsub_s : ∀ z, (z = predC j hj_cyc ∧ newB z ⊆ insert g (A.bundle (src z))) ∨
            (z ≠ predC j hj_cyc ∧ newB z = A.bundle (src z)) := fun z => by
          dsimp only [newB, src]
          by_cases hz1 : z = predC j hj_cyc
          · left; simp [hz1]; exact hT_j.2.1
          · right; split_ifs with hz2 <;> simp [hz1]
        rcases hsub_s x with ⟨hxp, hxsub⟩ | ⟨_, hxeq⟩ <;> rcases hsub_s y with ⟨hyp, _⟩ | ⟨_, hyeq⟩
        · exact absurd (hxp.trans hyp.symm) hxy
        · rw [hyeq]; refine Disjoint.mono_left hxsub ?_
          rw [Finset.disjoint_insert_left]
          exact ⟨A.not_mem_bundle_of_mem_pool hT_j.1 _, A.pairwise_disjoint hne_s⟩
        · rw [hxeq]; refine Disjoint.mono_right (by assumption) ?_
          rw [Finset.disjoint_insert_right]
          exact ⟨A.not_mem_bundle_of_mem_pool hT_j.1 _, A.pairwise_disjoint hne_s⟩
        · rw [hxeq, hyeq]; exact A.pairwise_disjoint hne_s
      let A' : PartialAlloc ι γ := ⟨newB, hdisj_newB⟩
      have hA'_ge : ∀ x, x ≠ i → u x (A.bundle x) ≤ u x (A'.bundle x) := by
        intro x hxi
        change u x (A.bundle x) ≤ u x (newB x)
        dsimp only [newB]
        split_ifs with hxp hxcyc
        · subst hxp; rw [hpredC_eq_pred j hj_cyc]; exact le_of_lt hT_j.2.2.1
        · have hns : succC x hxcyc ≠ s := fun h =>
            hxi (hsuccC_inj x hxcyc i hi_cyc (h.trans hsi_eq.symm))
          have hnj : succC x hxcyc ≠ j := fun h =>
            hxp ((hpredC_succC x hxcyc).symm.trans (hpredC_congr _ (hsuccC_mem x hxcyc) _ hj_cyc h))
          exact le_of_lt (hstep_env_sj x hxcyc hns hnj)
        · exact le_rfl
      have hA'_lt_j : u j (A.bundle j) < u j (A'.bundle j) := by
        change u j (A.bundle j) < u j (newB j)
        dsimp only [newB]
        by_cases hjp : j = predC j hj_cyc
        · simp only [eq_true hjp, ↓reduceIte]
          have hjeq : pred j = j := (hpredC_eq_pred j hj_cyc).symm.trans hjp.symm
          exact hjeq ▸ hT_j.2.2.1
        · simp only [eq_false hjp, eq_true hj_cyc, ↓reduceIte, ↓reduceDIte]
          have hns : succC j hj_cyc ≠ s := fun h =>
            hji (hsuccC_inj j hj_cyc i hi_cyc (h.trans hsi_eq.symm))
          have hnj : succC j hj_cyc ≠ j := fun h =>
            hjp ((hpredC_succC j hj_cyc).symm.trans (hpredC_congr _ (hsuccC_mem j hj_cyc) _ hj_cyc h))
          exact hstep_env_sj j hj_cyc hns hnj
      have hA'_EFX : IsEFX0 u A' := by
        intro x y h hh
        change u x (newB y \ {h}) ≤ u x (newB x)
        have hh' : h ∈ newB y := hh
        have hnewB_i : newB i = A.bundle s := by
          dsimp only [newB]; simp only [hi_ne_pj, hi_cyc, ↓reduceIte, ↓reduceDIte, hsi_eq]
        have hnewB_pj : newB (predC j hj_cyc) = T_j := by
          dsimp only [newB]; simp only [↓reduceIte]
        by_cases hyp : y = predC j hj_cyc
        · subst y; rw [hnewB_pj] at hh' ⊢
          by_cases hxi : x = i
          · subst x; rw [hnewB_i]
            exact le_of_lt (lt_of_le_of_lt (hsm.monotone i Finset.sdiff_subset) hcmp)
          · exact le_trans (hT_j.2.not_efx0_envied x h hh') (hA'_ge x hxi)
        · by_cases hyi : y = i
          · subst y; rw [hnewB_i] at hh' ⊢
            by_cases hxi : x = i
            · subst x; rw [hnewB_i]; exact hsm.monotone i Finset.sdiff_subset
            · exact le_trans (hEFX x s h hh') (hA'_ge x hxi)
          · have hcard1_y : (newB y).card = 1 := by
              dsimp only [newB]; simp only [hyp, ↓reduceIte]
              split_ifs with hycyc
              · have hns : succC y hycyc ≠ s := fun h =>
                  hyi (hsuccC_inj y hycyc i hi_cyc (h.trans hsi_eq.symm))
                have hnj : succC y hycyc ≠ j := fun h =>
                  hyp ((hpredC_succC y hycyc).symm.trans (hpredC_congr _ (hsuccC_mem y hycyc) _ hj_cyc h))
                exact hpair_sj (succC y hycyc) hns hnj
              · have hys : y ≠ s := fun h => hycyc (h ▸ hs_cyc)
                have hyj : y ≠ j := fun h => hycyc (h ▸ hj_cyc)
                exact hpair_sj y hys hyj
            exact efx0_of_card_le_one hsm.monotone (le_of_eq hcard1_y) x hh'
      exact hkill_lex A' j hA'_EFX hj_end hji hA'_ge hA'_lt_j

end FewNonOneAgents

/-! ## Section 2: Mahara (2021/2024) — Complete Exact `EFX0` for `m ≤ n + 3` -/

section MaharaMLeNAddThree

variable {ι γ R : Type*}

/-- **Mahara (2021/2024, `arXiv:2107.09901`) — Complete Exact `EFX0` for `m ≤ n + 3` (General Monotone)**:
For ALL `n ≥ 1` agents, ALL `m ≤ n + 3` goods, and arbitrary monotone valuations over any linear
order `R`, a complete exact `EFX0` allocation always exists! -/
theorem exists_complete_efx0_m_le_n_add_three
    [Fintype ι] [Nonempty ι] [DecidableEq ι] [Fintype γ] [DecidableEq γ] [LinearOrder R]
    (hm : Fintype.card γ ≤ Fintype.card ι + 3)
    {val : ι → Finset γ → R} (hmono : MonotoneVal val) :
    ∃ A : PartialAlloc ι γ, A.IsComplete ∧ IsEFX0 val A := by
  classical
  let u := ndVal val
  have hsm : StrictMonotoneVal u := ndVal_strictMonotone hmono
  let ord : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  obtain ⟨A, hEFX, hlexMax⟩ := exists_lexMax_efx0 u ord
  refine ⟨A, ?_, isEFX0_of_ndVal hEFX⟩
  by_contra hnot_comp
  have hpool_ne : A.pool.Nonempty := Finset.nonempty_iff_ne_empty.mpr hnot_comp
  have hmax := not_paretoDominates_of_lexMax hlexMax
  have hge1 : ∀ i, 1 ≤ (A.bundle i).card :=
    one_le_card_bundle_of_pool_nonempty hsm hEFX hmax hpool_ne
  let nonOne := Finset.univ.filter (fun i => (A.bundle i).card ≠ 1)
  have hge3 : 3 ≤ nonOne.card :=
    three_le_card_nonOneAgents_of_lexMax hsm ord hEFX hlexMax hpool_ne
  -- Count goods: `∑ i, |X_i| + |pool| = m`, while `|X_i| ≥ 2` on `nonOne` and `≥ 1` everywhere!
  have hsum_ge : Fintype.card ι + nonOne.card ≤ ∑ i, (A.bundle i).card := by
    have h1 : ∀ i : ι, (1 + if (A.bundle i).card ≠ 1 then 1 else 0) ≤ (A.bundle i).card := fun i => by
      have := hge1 i
      split_ifs with hne <;> omega
    calc Fintype.card ι + nonOne.card
        = ∑ _i : ι, (1 : ℕ) + ∑ i : ι, (if (A.bundle i).card ≠ 1 then 1 else 0) := by
          simp [nonOne, Finset.card_filter]
      _ = ∑ i : ι, (1 + if (A.bundle i).card ≠ 1 then 1 else 0) := (Finset.sum_add_distrib).symm
      _ ≤ ∑ i : ι, (A.bundle i).card := Finset.sum_le_sum (fun i _ => h1 i)
  have htot := A.sum_card_add_pool
  have hpool_pos : 1 ≤ A.pool.card := Finset.card_pos.mpr hpool_ne
  omega

/-- **Mahara (2021/2024) — Additive Specialization (`m ≤ n + 3`)**:
For ALL `n ≥ 1`, `m ≤ n + 3`, and nonnegative additive valuations, a complete exact `EFX0`
allocation always exists! -/
theorem exists_complete_efx0_m_le_n_add_three_additive
    [Fintype ι] [Nonempty ι] [DecidableEq ι] [Fintype γ] [DecidableEq γ]
    [AddCommMonoid R] [LinearOrder R] [IsOrderedAddMonoid R]
    (hm : Fintype.card γ ≤ Fintype.card ι + 3)
    {v : ι → γ → R} (hv : NonnegVal v) :
    ∃ A : PartialAlloc ι γ, A.IsComplete ∧ IsEFX0 (bundleVal v) A :=
  exists_complete_efx0_m_le_n_add_three hm (monotoneVal_bundleVal hv)

end MaharaMLeNAddThree

/-! ## Section 3: Exact `m = n + 4` Structural Obstruction Theorem -/

section MEqNAddFourObstruction

variable {ι γ R : Type*}

/-- **Exact `m = n + 4` Structural Obstruction Theorem (General Monotone Valuations)**:
When `m = n + 4`, at ANY lexicographically maximal partial `EFX0` allocation `A` under `ndVal val`,
either `A` is ALREADY complete exact `EFX0`, OR `A` has the rigid extremal structure:
1. `A.pool.card = 1` (exactly one unallocated good),
2. every agent holds a bundle of cardinality `1` or `2`,
3. there are **exactly `3`** agents with bundle size `2` (and `n - 3` agents with bundle size `1`),
4. every `1`-agent is envied under `ndVal val`, and
5. at least `2` of the `3` size-`2` agents are unenvied! -/
theorem m_eq_n_add_four_obstruction
    [Fintype ι] [Nonempty ι] [DecidableEq ι] [Fintype γ] [DecidableEq γ] [LinearOrder R]
    (hm : Fintype.card γ = Fintype.card ι + 4)
    {val : ι → Finset γ → R} (hmono : MonotoneVal val)
    (ord : Fin (Fintype.card ι) ≃ ι)
    {A : PartialAlloc ι γ} (hEFX : IsEFX0 (ndVal val) A)
    (hlexMax : ∀ B : PartialAlloc ι γ, IsEFX0 (ndVal val) B → ¬ LexDominates (ndVal val) ord A B) :
    A.IsComplete ∨
      (A.pool.card = 1 ∧
       (∀ i, 1 ≤ (A.bundle i).card ∧ (A.bundle i).card ≤ 2) ∧
       (Finset.univ.filter (fun i => (A.bundle i).card = 2)).card = 3 ∧
       (∀ i, (A.bundle i).card = 1 → ¬ IsUnenvied (ndVal val) A i) ∧
       ∃ i₁ i₂ : ι, i₁ ≠ i₂ ∧ (A.bundle i₁).card = 2 ∧ (A.bundle i₂).card = 2 ∧
         IsUnenvied (ndVal val) A i₁ ∧ IsUnenvied (ndVal val) A i₂) := by
  classical
  by_cases hcomp : A.IsComplete
  · exact Or.inl hcomp
  · right
    let u := ndVal val
    have hsm : StrictMonotoneVal u := ndVal_strictMonotone hmono
    have hpool_ne : A.pool.Nonempty := Finset.nonempty_iff_ne_empty.mpr hcomp
    have hmax := not_paretoDominates_of_lexMax hlexMax
    have hge1 : ∀ i, 1 ≤ (A.bundle i).card :=
      one_le_card_bundle_of_pool_nonempty hsm hEFX hmax hpool_ne
    have h1_env : ∀ i, (A.bundle i).card = 1 → ¬ IsUnenvied u A i :=
      fun _ h => not_isUnenvied_of_card_bundle_eq_one hsm hEFX hmax hpool_ne h
    let nonOne := Finset.univ.filter (fun i => (A.bundle i).card ≠ 1)
    have hge3 : 3 ≤ nonOne.card :=
      three_le_card_nonOneAgents_of_lexMax hsm ord hEFX hlexMax hpool_ne
    have htot := A.sum_card_add_pool
    have hpool_pos : 1 ≤ A.pool.card := Finset.card_pos.mpr hpool_ne
    -- Excess sum `∑ i, (|X_i| - 1) + |pool| = 4`!
    have hexcess : (∑ i : ι, ((A.bundle i).card - 1)) + A.pool.card = 4 := by
      have hsum_id : (∑ i : ι, ((A.bundle i).card - 1)) + Fintype.card ι = ∑ i : ι, (A.bundle i).card := by
        calc (∑ i : ι, ((A.bundle i).card - 1)) + Fintype.card ι
            = (∑ i : ι, ((A.bundle i).card - 1)) + ∑ _i : ι, (1 : ℕ) := by simp
          _ = ∑ i : ι, (((A.bundle i).card - 1) + 1) := (Finset.sum_add_distrib).symm
          _ = ∑ i : ι, (A.bundle i).card := Finset.sum_congr rfl (fun i _ => Nat.sub_add_cancel (hge1 i))
      omega
    have hnonOne_le : nonOne.card ≤ ∑ i : ι, ((A.bundle i).card - 1) := by
      calc nonOne.card = ∑ i : ι, (if (A.bundle i).card ≠ 1 then 1 else 0) := by
            simp [nonOne, Finset.card_filter]
        _ ≤ ∑ i : ι, ((A.bundle i).card - 1) := Finset.sum_le_sum (fun i _ => by
            have := hge1 i; split_ifs <;> omega)
    have hpool_eq1 : A.pool.card = 1 := by omega
    have hnonOne_eq3 : nonOne.card = 3 := by omega
    have hsum_eq3 : ∑ i : ι, ((A.bundle i).card - 1) = 3 := by omega
    -- Every agent has `(A.bundle i).card ≤ 2` (else `|X_i| - 1 ≥ 2` would force `∑ (|X_j| - 1) ≥ nonOne.card + 1 = 4`!)
    have hle2 : ∀ i, (A.bundle i).card ≤ 2 := by
      intro i
      by_contra hgt2
      have hge3_i : 3 ≤ (A.bundle i).card := by omega
      have hlt_i : (if (A.bundle i).card ≠ 1 then 1 else 0) < (A.bundle i).card - 1 := by
        split_ifs <;> omega
      have hstrict : nonOne.card < ∑ j : ι, ((A.bundle j).card - 1) := by
        rw [show nonOne.card = ∑ j : ι, (if (A.bundle j).card ≠ 1 then 1 else 0) by
          simp [nonOne, Finset.card_filter]]
        exact Finset.sum_lt_sum (fun j _ => by have := hge1 j; split_ifs <;> omega)
          ⟨i, Finset.mem_univ i, hlt_i⟩
      omega
    have htwos_eq : Finset.univ.filter (fun i => (A.bundle i).card = 2) = nonOne := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, nonOne]
      have h1 := hge1 i; have h2 := hle2 i
      omega
    have hunenv_sub : Finset.univ.filter (IsUnenvied u A) ⊆
        Finset.univ.filter (fun i => (A.bundle i).card = 2 ∧ IsUnenvied u A i) := by
      intro i hi
      have hun := (Finset.mem_filter.mp hi).2
      have hne1 : (A.bundle i).card ≠ 1 := fun h1 => h1_env i h1 hun
      have h1 := hge1 i; have h2 := hle2 i
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, by omega, hun⟩
    have hunenv_gt1 := card_pool_lt_card_of_unenvied_subset hsm hEFX hmax
      (S := Finset.univ.filter (fun i => (A.bundle i).card = 2 ∧ IsUnenvied u A i))
      (fun s hs => hunenv_sub (Finset.mem_filter.mpr ⟨Finset.mem_univ s, hs⟩))
    have hex_pair : ∃ i₁ i₂ : ι, i₁ ≠ i₂ ∧ (A.bundle i₁).card = 2 ∧ (A.bundle i₂).card = 2 ∧
        IsUnenvied u A i₁ ∧ IsUnenvied u A i₂ := by
      have hgt1 : 1 < (Finset.univ.filter (fun i => (A.bundle i).card = 2 ∧ IsUnenvied u A i)).card := by omega
      obtain ⟨i₁, hi₁, i₂, hi₂, hne⟩ := Finset.one_lt_card.mp hgt1
      have h1 := (Finset.mem_filter.mp hi₁).2
      have h2 := (Finset.mem_filter.mp hi₂).2
      exact ⟨i₁, i₂, hne, h1.1, h2.1, h1.2, h2.2⟩
    exact ⟨hpool_eq1, fun i => ⟨hge1 i, hle2 i⟩, by rw [htwos_eq]; exact hnonOne_eq3, h1_env, hex_pair⟩

end MEqNAddFourObstruction

/-! ## Section 4: Ghosal et al. (AAAI 2025) — `k` Agent Types with `≤ k - 2` Charity & `k = 2` Complete `EFX0` -/

section BoundedAgentTypes

variable {ι γ R : Type*}

/-- **Ghosal–Kuninal–Nimbhorkar–Vijaya Ramachandran (AAAI 2025, `arXiv:2301.10632`) — `k` Agent
Types with at Most `k - 2` Unallocated Goods**:
For arbitrary `n ≥ 1` agents whose valuations belong to at most `k ≥ 2` strictly cancelable
monotone valuation types (`val i = valType (typeOf i)`), there exists a partial `EFX0` allocation
`A` with exact `NoPoolEnvy` and at most `k - 2` unallocated goods (`A.pool.card + 2 ≤ k`)! -/
theorem exists_efx0_k_types_charity_k_sub_two
    [Fintype ι] [Nonempty ι] [DecidableEq ι] [Fintype γ] [DecidableEq γ] [LinearOrder R]
    {k : ℕ} (hk : 2 ≤ k) (typeOf : ι → Fin k) (valType : Fin k → Finset γ → R)
    {val : ι → Finset γ → R} (htype : ∀ i S, val i S = valType (typeOf i) S)
    (hmono : MonotoneVal val) (hsc : StrictCancelableVal val) :
    ∃ A : PartialAlloc ι γ,
      IsEFX0 val A ∧ NoPoolEnvy val A ∧ A.pool.card + 2 ≤ k := by
  classical
  let u := ndVal val
  have hsm : StrictMonotoneVal u := ndVal_strictMonotone hmono
  have hnd : NonDegenerateVal u := ndVal_nonDegenerate val
  have hsc_u : StrictCancelableVal u := ndVal_strictCancelable hsc
  have hu_type : ∀ i j S, typeOf i = typeOf j → u i S = u j S := by
    intro i j S hij
    unfold u ndVal
    rw [htype i S, htype j S, hij]
  obtain ⟨A, hEFX, hmax⟩ := exists_paretoMax_efx0 u
  have hnoPool := noPoolEnvy_of_paretoMax hEFX hmax
  refine ⟨A, isEFX0_of_ndVal hEFX, noPoolEnvy_of_ndVal hnoPool, ?_⟩
  by_contra hgt
  push Not at hgt
  -- So `A.pool.card ≥ k - 1 ≥ 1`, hence `A.pool.Nonempty` and every bundle is nonempty!
  have hpool_pos : 1 ≤ A.pool.card := by omega
  have hpool_ne : A.pool.Nonempty := Finset.card_pos.mp hpool_pos
  have hcard_ge1 : ∀ i, 1 ≤ (A.bundle i).card :=
    one_le_card_bundle_of_pool_nonempty hsm hEFX hmax hpool_ne
  -- Choose one leading agent `lead t` per nonempty type `t ∈ types`, minimizing `u i (A.bundle i)`!
  let types : Finset (Fin k) := Finset.univ.image typeOf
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
  have hL_card_le : L.card ≤ k := by
    have h1 : L.card ≤ types.attach.card := Finset.card_image_le
    rw [Finset.card_attach] at h1
    have h2 : types.card ≤ k := by simpa using Finset.card_le_univ types
    exact le_trans h1 h2
  have hex_lead : ∀ i : ι, ∃ ℓ ∈ L, typeOf ℓ = typeOf i ∧ u ℓ (A.bundle ℓ) ≤ u i (A.bundle i) := by
    intro i
    have ht : typeOf i ∈ types := Finset.mem_image_of_mem typeOf (Finset.mem_univ i)
    exact ⟨lead (typeOf i) ht,
      Finset.mem_image.mpr ⟨⟨typeOf i, ht⟩, Finset.mem_attach _ _, rfl⟩,
      hlead_type (typeOf i) ht, hlead_min (typeOf i) ht i rfl⟩
  -- Every unenvied agent belongs to `L` (`Ghosal et al. Proposition 1`)!
  have hunenv_in_L : ∀ s, IsUnenvied u A s → s ∈ L := by
    intro s hs
    obtain ⟨ℓ, hℓ_L, hℓ_t, hℓ_le⟩ := hex_lead s
    by_cases hEq : s = ℓ
    · exact hEq ▸ hℓ_L
    · exfalso
      -- Since `s ≠ ℓ` and both bundles are nonempty and disjoint, `A.bundle ℓ ≠ A.bundle s`!
      have hne_B : A.bundle ℓ ≠ A.bundle s := by
        intro heq
        obtain ⟨g0, hg0⟩ := Finset.card_pos.mp (hcard_ge1 ℓ)
        exact Finset.disjoint_left.mp (A.pairwise_disjoint (Ne.symm hEq)) hg0 (heq ▸ hg0)
      have hne_u : u ℓ (A.bundle ℓ) ≠ u ℓ (A.bundle s) := hnd ℓ hne_B
      have hle' : u ℓ (A.bundle ℓ) ≤ u ℓ (A.bundle s) := by
        rw [hu_type ℓ s (A.bundle s) hℓ_t]; exact hℓ_le
      have hlt : Envies u A ℓ s := lt_of_le_of_ne hle' hne_u
      exact hs ℓ hlt
  -- By `card_pool_lt_card_of_unenvied_subset`, `L.card > A.pool.card ≥ 1`, so `2 ≤ L.card`!
  have hL_ge2 : 2 ≤ L.card := by
    have hlt := card_pool_lt_card_of_unenvied_subset hsm hEFX hmax hunenv_in_L
    omega
  -- Restrict to sub-instance `(ιL, γL)` on leading agents `L` and goods `γL = (L.biUnion A.bundle) ∪ A.pool`!
  let γL : Finset γ := L.biUnion A.bundle ∪ A.pool
  let embG : {g : γ // g ∈ γL} ↪ γ := Function.Embedding.subtype _
  let uL : {i : ι // i ∈ L} → Finset {g : γ // g ∈ γL} → R ×ₗ ℕ := fun i S =>
    u i.1 (S.map embG)
  have hsm_L : StrictMonotoneVal uL := fun i S T hST =>
    hsm i.1 (Finset.map_ssubset_map.mpr hST)
  have hsc_L : StrictCancelableVal uL := by
    intro i S T g hS hT
    have hgS : g.1 ∉ S.map embG := by simp [embG, hS]
    have hgT : g.1 ∉ T.map embG := by simp [embG, hT]
    have h1 : (insert g S).map embG = insert g.1 (S.map embG) := Finset.map_insert _ _ _
    have h2 : (insert g T).map embG = insert g.1 (T.map embG) := Finset.map_insert _ _ _
    dsimp only [uL]
    rw [h1, h2]
    exact hsc_u i.1 (S.map embG) (T.map embG) g.1 hgS hgT
  -- Define restricted allocation `AL : PartialAlloc {i // i ∈ L} {g // g ∈ γL}`!
  let AL : PartialAlloc {i : ι // i ∈ L} {g : γ // g ∈ γL} :=
    { bundle := fun i => Finset.univ.filter (fun g : {g : γ // g ∈ γL} => g.1 ∈ A.bundle i.1)
      pairwise_disjoint := fun i j hij => by
        dsimp only
        rw [Finset.disjoint_left]
        intro g hgi hgj
        have hne : i.1 ≠ j.1 := fun h => hij (Subtype.ext h)
        exact Finset.disjoint_left.mp (A.pairwise_disjoint hne)
          (Finset.mem_filter.mp hgi).2 (Finset.mem_filter.mp hgj).2 }
  have hAL_map : ∀ i : {i : ι // i ∈ L}, (AL.bundle i).map embG = A.bundle i.1 := by
    intro i
    ext g
    simp only [AL, embG, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Function.Embedding.subtype_apply, Subtype.exists]
    constructor
    · rintro ⟨_, _, hmem, rfl⟩; exact hmem
    · intro hmem
      have hg_γL : g ∈ γL := Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨i.1, i.2, hmem⟩)
      exact ⟨g, hg_γL, hmem, rfl⟩
  have hAL_pool_map : AL.pool.map embG = A.pool := by
    ext g
    simp only [Finset.mem_map, PartialAlloc.mem_pool_iff, AL, embG, Finset.mem_filter,
      Finset.mem_univ, true_and, Function.Embedding.subtype_apply, Subtype.exists]
    constructor
    · rintro ⟨g', hg'γL, hnot, rfl⟩ j
      rcases Finset.mem_union.mp hg'γL with hbi | hgp
      · obtain ⟨ℓ, hℓ_L, hg'ℓ⟩ := Finset.mem_biUnion.mp hbi
        exact absurd hg'ℓ (hnot ⟨ℓ, hℓ_L⟩)
      · exact A.not_mem_bundle_of_mem_pool hgp j
    · intro hg_not
      have hg_pool : g ∈ A.pool := (A.mem_pool_iff g).mpr hg_not
      refine ⟨g, Finset.mem_union_right _ hg_pool, fun i => hg_not i.1, rfl⟩
  have hAL_pool_card : AL.pool.card = A.pool.card := by
    rw [← Finset.card_map embG, hAL_pool_map]
  have hAL_EFX : IsEFX0 uL AL := by
    intro i j g hg
    dsimp only [uL]
    rw [hAL_map i]
    have hmap_sdiff : (AL.bundle j \ {g}).map embG = A.bundle j.1 \ {g.1} := by
      ext z
      simp only [Finset.mem_map, Finset.mem_sdiff, Finset.mem_singleton, embG,
        Function.Embedding.subtype_apply, Subtype.exists]
      constructor
      · rintro ⟨z', hz'γL, ⟨hz'j, hne⟩, rfl⟩
        have hz'A : z' ∈ A.bundle j.1 := (Finset.mem_filter.mp hz'j).2
        exact ⟨hz'A, fun h => hne (Subtype.ext h)⟩
      · rintro ⟨hzA, hne⟩
        have hzγL : z ∈ γL := Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨j.1, j.2, hzA⟩)
        exact ⟨z, hzγL, ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzA⟩, fun h => hne (congrArg Subtype.val h)⟩, rfl⟩
    rw [hmap_sdiff]
    exact hEFX i.1 j.1 g.1 (Finset.mem_filter.mp hg).2
  -- Apply **Section 8 BCFF Pareto-Dominating EFX-Safe `n - 2` Lemma** to `AL`!
  have hcard_L_ge2 : 2 ≤ Fintype.card {i : ι // i ∈ L} := by rw [Fintype.card_coe]; exact hL_ge2
  have hpool_AL_ge : Fintype.card {i : ι // i ∈ L} ≤ AL.pool.card + 1 := by
    rw [Fintype.card_coe, hAL_pool_card]; omega
  obtain ⟨BL, _, hBL_pd, hBL_safe⟩ :=
    exists_paretoDominates_efxSafe_of_card_pool_ge_n_sub_one hcard_L_ge2 hsm_L hsc_L hAL_EFX hpool_AL_ge
  -- Lift `BL` back to all `n` agents (`Ghosal et al. Lemma: replacing_core`)!
  let newB : ι → Finset γ := fun x =>
    if hx : x ∈ L then (BL.bundle ⟨x, hx⟩).map embG else A.bundle x
  have hdisj_newB : Pairwise (fun x y => Disjoint (newB x) (newB y)) := by
    intro x y hxy
    rw [Finset.disjoint_left]
    intro g hgx hgy
    dsimp only [newB] at hgx hgy
    by_cases hx : x ∈ L <;> by_cases hy : y ∈ L
    · simp only [hx, hy, ↓reduceDIte] at hgx hgy
      obtain ⟨gx, hgx', rfl⟩ := Finset.mem_map.mp hgx
      obtain ⟨gy, hgy', heq⟩ := Finset.mem_map.mp hgy
      have hge : gx = gy := embG.injective heq.symm
      subst hge
      have hneL : (⟨x, hx⟩ : {i : ι // i ∈ L}) ≠ ⟨y, hy⟩ := fun h => hxy (congrArg Subtype.val h)
      exact Finset.disjoint_left.mp (BL.pairwise_disjoint hneL) hgx' hgy'
    · simp only [hx, hy, ↓reduceDIte] at hgx hgy
      obtain ⟨gx, _, rfl⟩ := Finset.mem_map.mp hgx
      rcases Finset.mem_union.mp gx.2 with hbi | hgp
      · obtain ⟨ℓ, hℓ_L, hgℓ⟩ := Finset.mem_biUnion.mp hbi
        have hne : ℓ ≠ y := fun h => hy (h ▸ hℓ_L)
        exact Finset.disjoint_left.mp (A.pairwise_disjoint hne) hgℓ hgy
      · exact A.not_mem_bundle_of_mem_pool hgp y hgy
    · simp only [hx, hy, ↓reduceDIte] at hgx hgy
      obtain ⟨gy, _, rfl⟩ := Finset.mem_map.mp hgy
      rcases Finset.mem_union.mp gy.2 with hbi | hgp
      · obtain ⟨ℓ, hℓ_L, hgℓ⟩ := Finset.mem_biUnion.mp hbi
        have hne : ℓ ≠ x := fun h => hx (h ▸ hℓ_L)
        exact Finset.disjoint_left.mp (A.pairwise_disjoint hne) hgℓ hgx
      · exact A.not_mem_bundle_of_mem_pool hgp x hgx
    · simp only [hx, hy, ↓reduceDIte] at hgx hgy
      exact Finset.disjoint_left.mp (A.pairwise_disjoint hxy) hgx hgy
  let B : PartialAlloc ι γ := ⟨newB, hdisj_newB⟩
  have hB_ge : ∀ x, u x (A.bundle x) ≤ u x (B.bundle x) := fun x => by
    change u x (A.bundle x) ≤ u x (newB x)
    by_cases hx : x ∈ L
    · simp only [newB, hx, ↓reduceDIte]
      have h := hBL_pd.1 ⟨x, hx⟩
      dsimp only [uL] at h
      rwa [hAL_map ⟨x, hx⟩] at h
    · simp only [newB, hx, ↓reduceDIte]; exact le_rfl
  have hB_lt : ∃ x, u x (A.bundle x) < u x (B.bundle x) := by
    obtain ⟨i0, hi0_lt⟩ := hBL_pd.2
    refine ⟨i0.1, ?_⟩
    change u i0.1 (A.bundle i0.1) < u i0.1 (newB i0.1)
    simp only [newB, i0.2, ↓reduceDIte]
    dsimp only [uL] at hi0_lt
    rwa [hAL_map i0] at hi0_lt
  have hB_EFX : IsEFX0 u B := by
    intro x y h hh
    by_cases hy : y ∈ L
    · have hh' : h ∈ (BL.bundle ⟨y, hy⟩).map embG := by simpa [B, newB, hy] using hh
      obtain ⟨h', hh'B, rfl⟩ := Finset.mem_map.mp hh'
      have hBy : B.bundle y \ {embG h'} = (BL.bundle ⟨y, hy⟩ \ {h'}).map embG := by
        change newB y \ {embG h'} = _
        simp only [newB, hy, ↓reduceDIte]
        ext z
        simp only [Finset.mem_sdiff, Finset.mem_map, Finset.mem_singleton]
        constructor
        · rintro ⟨⟨a, ha, rfl⟩, hne⟩
          exact ⟨a, ⟨ha, fun h => hne (congrArg embG h)⟩, rfl⟩
        · rintro ⟨a, ⟨ha, hne⟩, rfl⟩
          exact ⟨⟨a, ha, rfl⟩, fun h => hne (embG.injective h)⟩
      rw [hBy]
      obtain ⟨ℓ, hℓ_L, hℓ_t, hℓ_le⟩ := hex_lead x
      have hsafe := hBL_safe ⟨ℓ, hℓ_L⟩ ⟨y, hy⟩ h' hh'B
      dsimp only [uL] at hsafe
      rw [hAL_map ⟨ℓ, hℓ_L⟩] at hsafe
      rw [← hu_type ℓ x _ hℓ_t]
      exact le_trans (le_trans hsafe hℓ_le) (hB_ge x)
    · have hBy : B.bundle y = A.bundle y := by change newB y = _; simp [newB, hy]
      rw [hBy] at hh ⊢
      exact le_trans (hEFX x y h hh) (hB_ge x)
  exact hmax B hB_EFX ⟨hB_ge, hB_lt⟩

/-- **Ghosal et al. (AAAI 2025) — Additive Specialization (`k` Types, `≤ k - 2` Charity)**:
For arbitrary `n ≥ 1` agents having at most `k ≥ 2` nonnegative additive valuation types, there
exists a partial `EFX0` allocation with exact `NoPoolEnvy` and at most `k - 2` unallocated goods! -/
theorem exists_efx0_k_types_charity_k_sub_two_additive
    [Fintype ι] [Nonempty ι] [DecidableEq ι] [Fintype γ] [DecidableEq γ]
    [AddCommMonoid R] [LinearOrder R] [IsOrderedCancelAddMonoid R]
    {k : ℕ} (hk : 2 ≤ k) (typeOf : ι → Fin k) (vType : Fin k → γ → R)
    {v : ι → γ → R} (htype : ∀ i g, v i g = vType (typeOf i) g) (hv : NonnegVal v) :
    ∃ A : PartialAlloc ι γ,
      IsEFX0 (bundleVal v) A ∧ NoPoolEnvy (bundleVal v) A ∧ A.pool.card + 2 ≤ k :=
  exists_efx0_k_types_charity_k_sub_two hk typeOf (bundleVal vType)
    (fun i _S => Finset.sum_congr rfl (fun g _ => htype i g))
    (monotoneVal_bundleVal hv) (strictCancelableVal_bundleVal v)

/-- **Immediate Corollary — Complete Exact `EFX0` for 2 Valuation Types (Arbitrary `n` Agents!)**:
For arbitrary `n ≥ 1` agents having at most `2` strictly cancelable monotone valuation types, a
**complete** exact `EFX0` allocation always exists! (Mahara 2023 / Ghosal et al. 2025 `k = 2`.) -/
theorem exists_complete_efx0_two_types
    [Fintype ι] [Nonempty ι] [DecidableEq ι] [Fintype γ] [DecidableEq γ] [LinearOrder R]
    (typeOf : ι → Fin 2) (valType : Fin 2 → Finset γ → R)
    {val : ι → Finset γ → R} (htype : ∀ i S, val i S = valType (typeOf i) S)
    (hmono : MonotoneVal val) (hsc : StrictCancelableVal val) :
    ∃ A : PartialAlloc ι γ, A.IsComplete ∧ IsEFX0 val A := by
  obtain ⟨A, hEFX, _, hcard⟩ :=
    exists_efx0_k_types_charity_k_sub_two (k := 2) le_rfl typeOf valType htype hmono hsc
  exact ⟨A, Finset.card_eq_zero.mp (by omega), hEFX⟩

/-- **Complete Exact `EFX0` for 2 Additive Valuation Types (Arbitrary `n` Agents)**:
For arbitrary `n ≥ 1` agents having at most `2` nonnegative additive valuation types, a complete
exact `EFX0` allocation always exists! -/
theorem exists_complete_efx0_two_types_additive
    [Fintype ι] [Nonempty ι] [DecidableEq ι] [Fintype γ] [DecidableEq γ]
    [AddCommMonoid R] [LinearOrder R] [IsOrderedCancelAddMonoid R]
    (typeOf : ι → Fin 2) (vType : Fin 2 → γ → R)
    {v : ι → γ → R} (htype : ∀ i g, v i g = vType (typeOf i) g) (hv : NonnegVal v) :
    ∃ A : PartialAlloc ι γ, A.IsComplete ∧ IsEFX0 (bundleVal v) A :=
  exists_complete_efx0_two_types typeOf (bundleVal vType)
    (fun i _S => Finset.sum_congr rfl (fun g _ => htype i g))
    (monotoneVal_bundleVal hv) (strictCancelableVal_bundleVal v)

end BoundedAgentTypes

/-! ## Section 5: Concrete Nontrivial Witnesses (Kernel-Verified, Zero `native_decide`) -/

section FewGoodsWitnesses

/-- Concrete heterogeneous 4-agent, 7-good (`m = n + 3`) additive `ℕ`-valuation profile with
distinct agent rankings (non-IDO). -/
def witnessFourAgentsSevenGoods : Fin 4 → Fin 7 → ℕ := fun i g =>
  match i.val with
  | 0 => g.val + 1
  | 1 => 7 - g.val
  | 2 => (g.val + 3) % 7 + 1
  | _ => (2 * g.val + 1) % 7 + 1

/-- Instantiation of Mahara's `m ≤ n + 3` theorem on `witnessFourAgentsSevenGoods`. -/
theorem witness_complete_efx0_four_seven :
    ∃ A : PartialAlloc (Fin 4) (Fin 7),
      A.IsComplete ∧ IsEFX0 (bundleVal witnessFourAgentsSevenGoods) A :=
  exists_complete_efx0_m_le_n_add_three_additive (by simp) (fun _ _ => Nat.zero_le _)

/-- Concrete 5-agent, 9-good instance with `3` distinct nonnegative additive valuation types
(confirming Ghosal et al. AAAI 2025 gives at most `3 - 2 = 1` unallocated good + `NoPoolEnvy`). -/
def witnessFiveAgentsThreeTypes : Fin 5 → Fin 9 → ℕ := fun i g =>
  match i.val % 3 with
  | 0 => g.val + 1
  | 1 => 9 - g.val
  | _ => (3 * g.val + 2) % 9 + 1

theorem witness_efx0_five_agents_three_types :
    ∃ A : PartialAlloc (Fin 5) (Fin 9),
      IsEFX0 (bundleVal witnessFiveAgentsThreeTypes) A ∧
      NoPoolEnvy (bundleVal witnessFiveAgentsThreeTypes) A ∧
      A.pool.card ≤ 1 := by
  let typeOf : Fin 5 → Fin 3 := fun i => ⟨i.val % 3, Nat.mod_lt _ (by omega)⟩
  let vType : Fin 3 → Fin 9 → ℕ := fun t g =>
    match t.val with
    | 0 => g.val + 1
    | 1 => 9 - g.val
    | _ => (3 * g.val + 2) % 9 + 1
  obtain ⟨A, hEFX, hnoPool, hcard⟩ :=
    exists_efx0_k_types_charity_k_sub_two_additive (k := 3) (by omega) typeOf vType
      (fun _ _ => rfl) (fun _ _ => Nat.zero_le _)
  exact ⟨A, hEFX, hnoPool, by omega⟩

/-- Concrete 6-agent, 11-good instance with `2` distinct nonnegative additive valuation types
(confirming complete exact `EFX0` exists!). -/
def witnessSixAgentsTwoTypes : Fin 6 → Fin 11 → ℕ := fun i g =>
  if i.val < 3 then g.val + 1 else 11 - g.val

theorem witness_complete_efx0_six_agents_two_types :
    ∃ A : PartialAlloc (Fin 6) (Fin 11),
      A.IsComplete ∧ IsEFX0 (bundleVal witnessSixAgentsTwoTypes) A := by
  let typeOf : Fin 6 → Fin 2 := fun i => if i.val < 3 then 0 else 1
  let vType : Fin 2 → Fin 11 → ℕ := fun t g => if t = 0 then g.val + 1 else 11 - g.val
  exact exists_complete_efx0_two_types_additive typeOf vType
    (fun i g => by dsimp only [witnessSixAgentsTwoTypes, vType, typeOf]; split_ifs <;> simp_all)
    (fun _ _ => Nat.zero_le _)

end FewGoodsWitnesses

end EfxGoods
