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
# Kernel Foundation & Semantic Fidelity Audit (`EfxGoods.Audit`)

This module performs kernel-level `#print axioms` verification and explicit type-ascription
checks across the headline theorems and concrete non-vacuity witnesses of the `EfxGoods` library,
confirming that every theorem depends strictly on `{propext, Classical.choice, Quot.sound}`
with zero compiler-trust shortcuts and exact fair-division statement fidelity.
-/

@[expose] public section

namespace EfxGoods.Audit

/-! ## 1. Core Foundations & Envy-Cycle Elimination (`EfxGoods.Basic`) -/

#print axioms EfxGoods.envyCycleElimination
#print axioms EfxGoods.exists_complete_isEF1
#print axioms EfxGoods.exists_complete_isEF1_additive

example {ι γ : Type} [Fintype ι] [Nonempty ι] [DecidableEq ι] [Fintype γ] [DecidableEq γ]
    {v : ι → γ → ℚ} (hv : NonnegVal v) :
    ∃ A : PartialAlloc ι γ,
      A.IsComplete ∧ IsEF1 (bundleVal v) A ∧ EnvyAcyclic (bundleVal v) A :=
  exists_complete_isEF1_additive hv

/-! ## 2. Classical Exact `EFX0` Regimes (`EfxGoods.Classical`) -/

#print axioms EfxGoods.exists_complete_isEFX0_of_card_le
#print axioms EfxGoods.exists_complete_isEFX0_identical
#print axioms EfxGoods.exists_complete_isEFX0_identical_additive
#print axioms EfxGoods.exists_complete_isEFX0_two_agents
#print axioms EfxGoods.exists_complete_isEFX0_two_agents_fin2
#print axioms EfxGoods.exists_complete_isEFX0_two_agents_additive
#print axioms EfxGoods.exists_complete_isEFX0_IDO
#print axioms EfxGoods.dump_universal_zeros_preserves_isEFX0
#print axioms EfxGoods.exists_complete_isEFX0_zero_pos
#print axioms EfxGoods.exists_complete_isEFX0_binary
#print axioms EfxGoods.exists_complete_isEFX0_bivalued_pos
#print axioms EfxGoods.exists_complete_isEFX0_bivalued
#print axioms EfxGoods.exists_complete_isEFX0_isPO_lexicographic
#print axioms EfxGoods.exists_complete_isEFX0_twoTypes
#print axioms EfxGoods.witness_isIdenticalAdditive
#print axioms EfxGoods.witness_isIDO
#print axioms EfxGoods.witness_isBinary
#print axioms EfxGoods.witness_isBivalued
#print axioms EfxGoods.witness_isLexicographic
#print axioms EfxGoods.witness_isTwoTypeVal

/-! ## 3. Three-Agent Exact `EFX0` & `EFX` (`EfxGoods.ThreeAgents`) -/

#print axioms EfxGoods.exists_complete_isEFX0_three_agents_fin3_mmsFeasible
#print axioms EfxGoods.exists_complete_isEFX0_three_agents_mmsFeasible
#print axioms EfxGoods.exists_complete_isEFX0_three_agents_cancelable
#print axioms EfxGoods.exists_complete_isEFX0_three_agents_additive
#print axioms EfxGoods.exists_complete_isEFX0_three_agents_fin3
#print axioms EfxGoods.exists_complete_isEFX_three_agents_additive
#print axioms EfxGoods.witness_isMMSFeasible_unitDemand

example {ι γ : Type} [Fintype ι] [DecidableEq ι] [Fintype γ] [DecidableEq γ]
    {v : ι → γ → ℚ} (hv : NonnegVal v) (hcard : Fintype.card ι = 3) :
    ∃ A : PartialAlloc ι γ, A.IsComplete ∧ IsEFX0 (bundleVal v) A :=
  exists_complete_isEFX0_three_agents_additive hv hcard

/-! ## 4. Four Agents, `EF2X0`, & Infinite Exact Subclasses (`EfxGoods.FourAgents`) -/

#print axioms EfxGoods.exists_complete_isEFX0_allButOneIDO
#print axioms EfxGoods.exists_complete_isEFX0_allButOneIDO_additive
#print axioms EfxGoods.exists_complete_isEFX0_four_threeIDO_oneArbitrary
#print axioms EfxGoods.exists_complete_isEFX_allButOnePosIDO_additive
#print axioms EfxGoods.exists_complete_isEFX_restrictedAdditive
#print axioms EfxGoods.exists_complete_isEFX0_twoOppositeOrderings
#print axioms EfxGoods.exists_complete_isEFX0_twoOppositeOrderings_additive
#print axioms EfxGoods.exists_complete_isEFX0_four_twoOpposite
#print axioms EfxGoods.exists_complete_isEFX0_twoGoodTypes
#print axioms EfxGoods.exists_complete_isEF2X0_four_fin4_cancelable
#print axioms EfxGoods.exists_complete_isEF2X0_four_cancelable
#print axioms EfxGoods.exists_complete_isEF2X0_four_additive
#print axioms EfxGoods.exists_complete_isEF2X_four_additive
#print axioms EfxGoods.witness_isAllButOneIDOAdditive_nonvacuous
#print axioms EfxGoods.witness_isRestrictedAdditive_nonvacuous
#print axioms EfxGoods.witness_isTwoOppositeOrderings_separated
#print axioms EfxGoods.witness_isTwoGoodTypes_separated

example {ι γ : Type} [Fintype ι] [DecidableEq ι] [Fintype γ] [DecidableEq γ]
    (hcard : Fintype.card ι = 4) {v : ι → γ → ℚ} (hv : NonnegVal v) :
    ∃ A : PartialAlloc ι γ, A.IsComplete ∧ IsEF2X0 (bundleVal v) A :=
  exists_complete_isEF2X0_four_additive hcard hv

/-! ## 5. Structural Reductions, Perturbation Transfer, & Obstructions (`EfxGoods.Reductions`) -/

#print axioms EfxGoods.exists_complete_isEFX0_of_equiv
#print axioms EfxGoods.exists_complete_isEFX0_additive_of_equiv
#print axioms EfxGoods.exists_complete_isEFX_of_equiv
#print axioms EfxGoods.isEFX0_positive_scaling
#print axioms EfxGoods.isEFX_positive_scaling
#print axioms EfxGoods.exists_complete_isEFX0_of_card_le_add_one
#print axioms EfxGoods.exists_complete_isEFX0_of_topGoodMatching
#print axioms EfxGoods.exists_complete_isEFX0_of_topGoodMatching_card_le_two_mul_add_one
#print axioms EfxGoods.exists_complete_isEFX0_four_of_card_le_nine_distinctFavorites
#print axioms EfxGoods.exists_complete_isEFX0_of_topGoodMatching_card_le_two_mul_add_three
#print axioms EfxGoods.exists_complete_isEFX0_four_of_card_le_eleven_distinctFavorites
#print axioms EfxGoods.exists_complete_isEFX0_of_singletonDominance
#print axioms EfxGoods.exists_complete_isEFX0_four_of_singletonDominance
#print axioms EfxGoods.exists_complete_isEFX0_four_of_support_le_two
#print axioms EfxGoods.exists_complete_isEFX_of_support_le_three
#print axioms EfxGoods.exists_complete_isEFX_four_of_support_le_three
#print axioms EfxGoods.exists_complete_isEFX0_of_universalZeroGood
#print axioms EfxGoods.exists_complete_isEFX0_of_zeroAgent
#print axioms EfxGoods.exists_complete_isEFX0_zeroPadding
#print axioms EfxGoods.exists_posVal_perturbation_isEFX_implies_isEFX0
#print axioms EfxGoods.exists_complete_isEFX0_of_posVal_isEFX
#print axioms EfxGoods.minimal_counterexample_obstructions
#print axioms EfxGoods.minimal_counterexample_four_has_EF2X0
#print axioms EfxGoods.minimal_counterexample_four_card_ge_eight
#print axioms EfxGoods.witnessObstructionProfile_satisfies_structural_obstructions

/-! ## 6. Certified Counterexamples, Separations, & Barriers (`EfxGoods.Counterexamples`) -/

#print axioms EfxGoods.exists_additive_isEFX_and_isPO_not_isEFX0
#print axioms EfxGoods.prZeroVal_no_isEFX0_and_isPO
#print axioms EfxGoods.mnwFailAlloc_isMNW
#print axioms EfxGoods.mnwFailAlloc_isEF1_and_isPO
#print axioms EfxGoods.mnwFailVal_no_isMNW_and_isEFX
#print axioms EfxGoods.mixedAddVal_no_complete_isEFX0
#print axioms EfxGoods.SubmodularVal.toSubadditiveVal
#print axioms EfxGoods.submodularVal_expSubmodLift
#print axioms EfxGoods.Mask8.checkTree_eight_eq_true
#print axioms EfxGoods.ammSubmodVal_no_complete_isEFX
#print axioms EfxGoods.ammSubmodVal_no_complete_isEFX0
#print axioms EfxGoods.not_cancelableVal_ammSubmodVal
#print axioms EfxGoods.ammSubaddApproxVal_no_complete_isAlphaEFX0
#print axioms EfxGoods.ammExtendedVal_no_complete_isEFX0
#print axioms EfxGoods.idoCounterAlloc_isEF_on_sorted_not_isEFX_on_orig
#print axioms EfxGoods.idoCounterAlloc_unpermute_not_disjoint
#print axioms EfxGoods.isEFX0_not_preserved_by_ido_alignment
#print axioms EfxGoods.roundRobin_always_fails_isEFX
#print axioms EfxGoods.eceSWFail_trajectory_and_not_isEFX
#print axioms EfxGoods.charityBarrier_naive_give_fails_alphaEFX

example : ∀ A : PartialAlloc (Fin 3) (Fin 8), A.IsComplete → ¬ IsEFX ammSubmodVal A :=
  ammSubmodVal_no_complete_isEFX

/-! ## 7. Multiplicative Approximate `EFX0` & `EFkX0` (`EfxGoods.ApproxEFX`) -/

#print axioms EfxGoods.p2fa_isAlphaEFkX0_of_no_critical
#print axioms EfxGoods.p2fa_isAlphaEFX0_of_no_critical
#print axioms EfxGoods.p2fa_isAlphaEFX0_boundedRatio
#print axioms EfxGoods.exists_complete_half_EFX0
#print axioms EfxGoods.ucg_eliminate_critical
#print axioms EfxGoods.exists_amn_preprocess
#print axioms EfxGoods.exists_complete_draft_and_eliminate
#print axioms EfxGoods.exists_complete_phi_sub_one_EFX0
#print axioms EfxGoods.exists_complete_draft_and_eliminate_boundedRatio
#print axioms EfxGoods.exists_complete_two_r_div_EFX0_of_boundedRatio
#print axioms EfxGoods.exists_complete_three_fourths_EFX0_of_boundedRatio_three
#print axioms EfxGoods.exists_complete_two_thirds_EFX0_of_boundedRatio_nine
#print axioms EfxGoods.exists_complete_strictly_gt_phi_sub_one_of_boundedRatio
#print axioms EfxGoods.exists_complete_distinctTopK_EFX0
#print axioms EfxGoods.exists_complete_two_thirds_EFX0_distinctFavorites
#print axioms EfxGoods.exists_complete_three_fourths_EFX0_distinctTopTwo
#print axioms EfxGoods.exists_complete_four_fifths_EFX0_distinctTopThree
#print axioms EfxGoods.exists_complete_two_thirds_EFX0_commonTopNSet
#print axioms EfxGoods.exists_complete_commonTopRanking_EFX0
#print axioms EfxGoods.exists_complete_two_thirds_EFX0_commonTopTwoN
#print axioms EfxGoods.exists_complete_three_fourths_EFX0_commonTopThreeN
#print axioms EfxGoods.exists_g3pa_plus
#print axioms EfxGoods.aec_eliminate_critical
#print axioms EfxGoods.exists_complete_efkx_approx
#print axioms EfxGoods.exists_complete_three_fourths_EF2X0
#print axioms EfxGoods.exists_complete_two_thirds_EFX0_multigraph
#print axioms EfxGoods.g3pa_complete_of_contested_le_sources
#print axioms EfxGoods.g3pa_complete_of_unique_source_two_contested
#print axioms EfxGoods.g3pa_complete_of_unique_source_pure_singleton
#print axioms EfxGoods.g3pa_complete_of_two_sources_three_contested
#print axioms EfxGoods.g3pa_complete_of_unique_source_one_size2
#print axioms EfxGoods.exists_complete_two_thirds_EFX0_eight_agents
#print axioms EfxGoods.exists_complete_two_thirds_EFX0_seven_agents
#print axioms EfxGoods.witnessBoundedRatio3_three_fourths_EFX0
#print axioms EfxGoods.witnessBoundedRatio9_two_thirds_EFX0
#print axioms EfxGoods.witnessBoundedRatio9_not_ratio8
#print axioms EfxGoods.witnessDistinctTop2_three_fourths_EFX0
#print axioms EfxGoods.witnessCommonTopN_two_thirds_EFX0
#print axioms EfxGoods.witnessCommonTop2N_two_thirds_EFX0
#print axioms EfxGoods.witnessMultigraph_two_thirds_EFX0

example {ι γ : Type} [Fintype ι] [Nonempty ι] [DecidableEq ι] [Fintype γ] [DecidableEq γ]
    {v : ι → γ → ℝ} (hv : NonnegVal v) :
    ∃ A : PartialAlloc ι γ,
      A.IsComplete ∧ IsAlphaEFX0 (bundleVal v) ((Real.sqrt 5 - 1) / 2) A ∧
      IsEF1 (bundleVal v) A ∧ EnvyAcyclic (bundleVal v) A :=
  exists_complete_phi_sub_one_EFX0 hv

example {ι γ : Type} [Fintype ι] [Nonempty ι] [DecidableEq ι] [Fintype γ] [DecidableEq γ]
    {v : ι → γ → ℚ} (hv : NonnegVal v) (hcard : Fintype.card ι ≤ 8) :
    ∃ A : PartialAlloc ι γ, A.IsComplete ∧ IsAlphaEFX0 (bundleVal v) (2 / 3) A :=
  exists_complete_two_thirds_EFX0_eight_agents hv hcard

/-! ## 8. Charity, Rainbow Cycle Number `R(d)`, & Sublinear Charity (`EfxGoods.Charity`) -/

#print axioms EfxGoods.exists_paretoDominates_of_piCycle
#print axioms EfxGoods.exists_efx0_charity_n_sub_one
#print axioms EfxGoods.exists_efx0_charity_n_sub_one_additive
#print axioms EfxGoods.exists_efx0_charity_n_sub_two
#print axioms EfxGoods.exists_efx0_charity_n_sub_two_additive
#print axioms EfxGoods.RainbowDigraph.packing_ineq
#print axioms EfxGoods.RainbowDigraph.factorial_le_pow_of_rainbowFree
#print axioms EfxGoods.RainbowDigraph.card_parts_lt_exp_mul
#print axioms EfxGoods.le_rainbowCycleNumber
#print axioms EfxGoods.le_rainbowCycleNumber_of_rainbowFree
#print axioms EfxGoods.hasRainbowFreeGraph_rainbowCycleNumber
#print axioms EfxGoods.rainbowCycleNumber_lt_exp_mul
#print axioms EfxGoods.rainbowReach_packing_refined
#print axioms EfxGoods.rainbowPathDegree_lower_bound
#print axioms EfxGoods.rainbow_bipartition_ineq
#print axioms EfxGoods.rainbow_bipartition_uniform
#print axioms EfxGoods.rainbowPathDegree_two
#print axioms EfxGoods.rainbowPathDegree_three
#print axioms EfxGoods.rainbowPathDegree_four
#print axioms EfxGoods.rainbowCycleNumber_one
#print axioms EfxGoods.rainbowCycleNumber_two
#print axioms EfxGoods.rainbowCycleNumber_three
#print axioms EfxGoods.rainbowCycleNumber_four_le_five
#print axioms EfxGoods.rainbowPathDegree_le_of_universalPermSeq
#print axioms EfxGoods.isUniversalPermSeq_koutasHuSeq
#print axioms EfxGoods.rainbowPathDegree_le_quad_improved
#print axioms EfxGoods.rainbowPathDegree_five_le_twelve
#print axioms EfxGoods.exists_approx_efx0_fewTypes_charity_via_R
#print axioms EfxGoods.exists_approx_efx0_fewTypes_sublinear_charity
#print axioms EfxGoods.exists_approx_efx0_charity_via_R
#print axioms EfxGoods.exists_approx_efx0_sublinear_charity
#print axioms EfxGoods.exists_paretoDominates_efxSafe_of_card_pool_ge_n_sub_one
#print axioms EfxGoods.witness_koutasHuSeq_four
#print axioms EfxGoods.witness_descentGraph_three
#print axioms EfxGoods.witness_sublinear_charity_twoTypes

example (d : ℕ) (hd : 1 ≤ d) : (rainbowCycleNumber d : ℝ) < Real.exp 1 * (d : ℝ) :=
  rainbowCycleNumber_lt_exp_mul d hd

example : rainbowCycleNumber 3 = 3 ∧ rainbowCycleNumber 4 ≤ 5 ∧ rainbowPathDegree 5 ≤ 12 :=
  ⟨rainbowCycleNumber_three, rainbowCycleNumber_four_le_five, rainbowPathDegree_five_le_twelve⟩

/-! ## 9. Few-Goods `m ≤ n + 3` & `k`-Type Charity Frontier (`EfxGoods.FewGoods`) -/

#print axioms EfxGoods.three_le_card_nonOneAgents_of_lexMax
#print axioms EfxGoods.exists_complete_efx0_m_le_n_add_three
#print axioms EfxGoods.exists_complete_efx0_m_le_n_add_three_additive
#print axioms EfxGoods.m_eq_n_add_four_obstruction
#print axioms EfxGoods.exists_efx0_k_types_charity_k_sub_two
#print axioms EfxGoods.exists_efx0_k_types_charity_k_sub_two_additive
#print axioms EfxGoods.exists_complete_efx0_two_types
#print axioms EfxGoods.exists_complete_efx0_two_types_additive
#print axioms EfxGoods.witness_complete_efx0_four_seven
#print axioms EfxGoods.witness_efx0_five_agents_three_types
#print axioms EfxGoods.witness_complete_efx0_six_agents_two_types

example {ι γ : Type} [Fintype ι] [Nonempty ι] [DecidableEq ι] [Fintype γ] [DecidableEq γ]
    (hm : Fintype.card γ ≤ Fintype.card ι + 3) {v : ι → γ → ℚ} (hv : NonnegVal v) :
    ∃ A : PartialAlloc ι γ, A.IsComplete ∧ IsEFX0 (bundleVal v) A :=
  exists_complete_efx0_m_le_n_add_three_additive hm hv

end EfxGoods.Audit

end
