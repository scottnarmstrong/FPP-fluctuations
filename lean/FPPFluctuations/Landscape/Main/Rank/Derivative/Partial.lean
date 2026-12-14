module

public import FPPFluctuations.Landscape.Main.Rank.Finite.GridTest
public import FPPFluctuations.Landscape.Main.Rank.Lift.Side
public import Mathlib.Analysis.Calculus.Deriv.Basic
import FPPFluctuations.Landscape.Main.Rank.Derivative.AnchoredIncrement
import FPPFluctuations.Landscape.Main.Rank.Derivative.SideContinuity
import FPPFluctuations.Landscape.Prereq.Brownian.Bridge.Halves
import FPPFluctuations.Landscape.Prereq.Brownian.Fdd.Symmetry
import FPPFluctuations.Landscape.Prereq.Brownian.Tilt.Clipped
import Mathlib.Probability.Independence.Integration
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! The coordinate derivative of the finite-grid transform and its continuity
in the entire height vector (ls:423–428, equation (4.4)). The normalized
endpoint tilts on independent Brownian rays give the integrand for the
oriented height increment. -/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace FPPFluctuations.Landscape.Rank

open Brownian

private noncomputable abbrev Wiener : Measure C(ℝ, ℝ) := brownianLaw 2 0

private theorem indep_rank_readRay :
    IndepFun (rankReadRay .left) (rankReadRay .right) Wiener := by
  have hW := is_two_sided_brownian_brownianLaw 2 0
  have hi := ((is_two_sided_brownian_iff_standardized_halves 2 (by norm_num) 0
    (brownianLaw 2 0)).mp hW).2.2.symm
  let scale (q : ℝ≥0 → ℝ) (s : ℝ≥0) := Real.sqrt 2 * q s
  have hm : Measurable scale :=
    Measurable.of_eval fun s => (measurable_pi_apply s).const_mul _
  apply (hi.comp hm hm).congr <;> filter_upwards [hW.1] with B hB <;> funext s
  all_goals
    simp only [Function.comp_apply, scale, standardizedHalf, NNReal.coe_ofNat, zero_mul,
      sub_zero, rankReadRay]
    rw [← mul_assoc, mul_inv_cancel₀ (Real.sqrt_ne_zero'.2 (by norm_num)), one_mul]

private noncomputable def rankRayDensity (nu : PositiveParameter) (T : ℝ≥0)
    (q : ℝ≥0 → ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (nu.1 * q T - nu.1 ^ 2 * T))

private theorem rank_measurable_rayDensity (nu : PositiveParameter) (T : ℝ≥0) :
    Measurable (rankRayDensity nu T) :=
  (((measurable_pi_apply T).const_mul _).sub_const _).exp.ennreal_ofReal

private theorem lintegral_rank_rayDensity (side : ContactSide) (nu : PositiveParameter)
    (x : ℝ) (J : Finset ℝ) (g : J → ℝ) (z : ℝ) (T : ℝ≥0)
    (hT : ∀ j : J, rankSideTime side x j ≤ T) :
    (∫⁻ B, (rankRayEvent side x J g z 0).indicator (rankRayDensity nu T)
      (rankReadRay .right B) ∂Wiener) =
    Wiener (rankReadRay .right ⁻¹' rankRayEvent side x J g z (2 * nu.1)) := by
  let A (m : ℝ) := rankReadRay .right ⁻¹' rankRayEvent side x J g z m
  have hm (m : ℝ) : MeasurableSet (A m) :=
    rank_measurable_readRay .right (rank_measurableSet_rayEvent ..)
  let F := addClippedDrifts T 0 (2 * nu.1)
  have hmap : Wiener.map F = Wiener.withDensity (rankRayDensity nu T ∘ rankReadRay .right) := by
    refine (map_addClippedDrifts_eq_withDensity
      (is_two_sided_brownian_brownianLaw 2 0) T 0 (2 * nu.1)).trans ?_
    congr 1
    funext B
    simp only [Function.comp_apply, rankReadRay, rankRayDensity]
    congr 2
    ring
  have hpre : F ⁻¹' A 0 = A (2 * nu.1) := by
    ext B
    change (∀ j : J, 0 < rankSideTime side x j →
      g j < z + F B (Real.toNNReal (rankSideTime side x j)) + 0 * rankSideTime side x j) ↔ _
    change _ ↔ ∀ j : J, 0 < rankSideTime side x j →
      g j < z + B (Real.toNNReal (rankSideTime side x j)) + 2 * nu.1 * rankSideTime side x j
    apply forall_congr'
    intro j
    let s := rankSideTime side x j
    by_cases hs : 0 < s
    · have hF : F B (Real.toNNReal s) = B s + 2 * nu.1 * s := by
        change B (Real.toNNReal s) +
          (0 * min (T : ℝ) (max 0 (-(Real.toNNReal s : ℝ≥0) : ℝ)) +
            (2 * nu.1) * min (T : ℝ) (max 0 (Real.toNNReal s : ℝ≥0))) = _
        rw [Real.coe_toNNReal _ hs.le, zero_mul, zero_add, max_eq_right hs.le,
          min_eq_right (hT j)]
      change (0 < s → g j < z + F B (Real.toNNReal s) + 0 * s) ↔
        (0 < s → g j < z + B (Real.toNNReal s) + 2 * nu.1 * s)
      rw [hF]
      simp only [Real.coe_toNNReal _ hs.le, zero_mul, add_zero, add_assoc]
    · change (0 < s → _) ↔ (0 < s → _)
      simp [hs]
  calc
    _ = ∫⁻ B in A 0, (rankRayDensity nu T ∘ rankReadRay .right) B ∂Wiener := by
      rw [← lintegral_indicator (hm 0)]
      exact lintegral_congr fun B => (indicator_comp_right (rankReadRay .right)).symm
    _ = (Wiener.map F) (A 0) := by rw [hmap, withDensity_apply _ (hm 0)]
    _ = _ := by rw [Measure.map_apply (measurable_addClippedDrifts ..) (hm 0), hpre]

private theorem lintegral_rank_rayDensity_reflect (H : (ℝ≥0 → ℝ) → ℝ≥0∞)
    (hH : Measurable H) :
    (∫⁻ B, H (rankReadRay .left B) ∂Wiener) =
      ∫⁻ B, H (rankReadRay .right B) ∂Wiener := by
  have hW := is_two_sided_brownian_brownianLaw 2 0
  have h := hasLaw_time_reverse hW (V := brownianLaw 2 0) (by simpa only [neg_zero] using hW)
  calc
    _ = ∫⁻ B, H (rankReadRay .right B) ∂Wiener.map (fun f => f.comp ⟨Neg.neg, continuous_neg⟩) := by
      have htest : Measurable (fun B => H (rankReadRay .right B)) :=
        hH.comp (rank_measurable_readRay .right)
      have hrev : Measurable (fun f : C(ℝ, ℝ) => f.comp ⟨Neg.neg, continuous_neg⟩) :=
        ContinuousMap.measurable_iff_eval.2 fun t => ContinuousMap.measurable_eval (-t)
      exact (lintegral_map htest hrev).symm
    _ = _ := by rw [h.map_eq]

private theorem rank_mem_otherSites_iff {J : Finset ℝ} (g : J → ℝ) (x : J)
    (z : ℝ) (B : C(ℝ, ℝ)) :
    B ∈ rankOtherSites g x z ↔
      rankReadRay .left B ∈ rankRayEvent .left x J g z 0 ∧
        rankReadRay .right B ∈ rankRayEvent .right x J g z 0 := by
  constructor
  · intro h
    constructor
    · intro j hj
      change 0 < (x : ℝ) - j at hj
      have hne : j ≠ x := fun he => (sub_pos.mp hj).ne (congrArg Subtype.val he)
      simpa only [rankSideTime, rankReadRay, Real.coe_toNNReal _ hj.le, zero_mul, add_zero,
        neg_sub] using h j hne
    · intro j hj
      change 0 < (j : ℝ) - x at hj
      have hne : j ≠ x := fun he => (sub_pos.mp hj).ne (congrArg Subtype.val he).symm
      simpa only [rankSideTime, rankReadRay, Real.coe_toNNReal _ hj.le, zero_mul, add_zero] using
        h j hne
  · rintro ⟨hl, hr⟩ j hj
    have hne : (j : ℝ) ≠ x := fun he => hj (Subtype.ext he)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have ht := sub_pos.mpr hlt
      simpa only [rankSideTime, rankReadRay, Real.coe_toNNReal _ ht.le, neg_sub,
        zero_mul, add_zero] using hl j ht
    · have ht := sub_pos.mpr hgt
      simpa only [rankSideTime, rankReadRay, Real.coe_toNNReal _ ht.le,
        zero_mul, add_zero] using hr j ht

/-- After the two endpoint tilts the two side events have the outward drifts of (4.3). -/
private theorem rank_lintegral_anchorWeight_eq_sides (lam nu : PositiveParameter) {J : Finset ℝ}
    (g : J → ℝ) (x : J) (z : ℝ) (R : ℝ≥0) (hR : ∀ j : J, |(j : ℝ)| ≤ R) :
    (∫⁻ B, (rankOtherSites g x z).indicator (rankAnchorWeight lam nu R x z) B
      ∂(brownianLaw 2 0 : Measure C(ℝ, ℝ))) =
      ENNReal.ofReal (Real.exp ((x : ℝ) * (lam.1 ^ 2 - nu.1 ^ 2)) *
        rankGridSide .left lam x J g z * rankGridSide .right nu x J g z) := by
  let L : ℝ≥0 := ⟨R + (x : ℝ), by linarith only [(abs_le.mp (hR x)).1]⟩
  let U : ℝ≥0 := ⟨R - (x : ℝ), sub_nonneg.mpr (abs_le.mp (hR x)).2⟩
  let E (side : ContactSide) := rankRayEvent side x J g z 0
  let V (side : ContactSide) (p : PositiveParameter) (T : ℝ≥0) :=
    (E side).indicator (rankRayDensity p T)
  let C₀ := Real.exp ((x : ℝ) * (lam.1 ^ 2 - nu.1 ^ 2) + lam.1 * z + nu.1 * z)
  have hm (side : ContactSide) (p : PositiveParameter) (T : ℝ≥0) :
      Measurable (V side p T) :=
    (rank_measurable_rayDensity p T).indicator (rank_measurableSet_rayEvent ..)
  let f := V .left lam L ∘ rankReadRay .left
  let k := V .right nu U ∘ rankReadRay .right
  have hf : Measurable f := (hm ..).comp (rank_measurable_readRay .left)
  have hk : Measurable k := (hm ..).comp (rank_measurable_readRay .right)
  have hi : IndepFun f k Wiener := indep_rank_readRay.comp (hm ..) (hm ..)
  have hL (j : J) : rankSideTime .left x j ≤ L := by
    change (x : ℝ) - j ≤ R + (x : ℝ)
    linarith only [(abs_le.mp (hR j)).1]
  have hU (j : J) : rankSideTime .right x j ≤ U := by
    change (j : ℝ) - x ≤ R - (x : ℝ)
    linarith only [(abs_le.mp (hR j)).2]
  let P (side : ContactSide) (p : PositiveParameter) :=
    Wiener (rankReadRay .right ⁻¹' rankRayEvent side x J g z (2 * p.1))
  have hfin (side : ContactSide) (p : PositiveParameter) : P side p ≠ ∞ :=
    measure_ne_top Wiener _
  calc
    _ = ∫⁻ B, ENNReal.ofReal C₀ * (f * k) B ∂Wiener := by
      apply lintegral_congr
      intro B
      change _ = ENNReal.ofReal C₀ * (V .left lam L (rankReadRay .left B) *
        V .right nu U (rankReadRay .right B))
      by_cases hl : rankReadRay .left B ∈ E .left
      · by_cases hr : rankReadRay .right B ∈ E .right
        · rw [indicator_of_mem ((rank_mem_otherSites_iff g x z B).2 ⟨hl, hr⟩)]
          simp only [V, indicator_of_mem hl, indicator_of_mem hr, rankAnchorWeight,
            rankRayDensity, rankReadRay, ← ENNReal.ofReal_mul (Real.exp_nonneg _),
            C₀, ← Real.exp_add]
          congr 2
          have hLc : (L : ℝ) = (R : ℝ) + x := rfl
          have hUc : (U : ℝ) = (R : ℝ) - x := rfl
          rw [hLc, hUc, show -(↑R + (x : ℝ)) = -↑R - x by ring]
          ring
        · rw [indicator_of_notMem (fun h => hr ((rank_mem_otherSites_iff g x z B).1 h).2)]
          simp only [V, indicator_of_notMem hr, mul_zero]
      · rw [indicator_of_notMem (fun h => hl ((rank_mem_otherSites_iff g x z B).1 h).1)]
        simp only [V, indicator_of_notMem hl, zero_mul, mul_zero]
    _ = ENNReal.ofReal C₀ * (P .left lam * P .right nu) := by
      rw [lintegral_const_mul _ (hf.mul hk),
        lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun hf hk hi]
      change _ * ((∫⁻ B, V .left lam L (rankReadRay .left B) ∂Wiener) *
        ∫⁻ B, V .right nu U (rankReadRay .right B) ∂Wiener) = _
      rw [lintegral_rank_rayDensity_reflect _ (hm ..),
        lintegral_rank_rayDensity .left lam x J g z L hL,
        lintegral_rank_rayDensity .right nu x J g z U hU]
    _ = _ := by
      rw [rank_gridSide_eq_measure_ray, rank_gridSide_eq_measure_ray]
      change _ = ENNReal.ofReal (_ * (Real.exp (lam.1 * z) * (P .left lam).toReal) *
        (Real.exp (nu.1 * z) * (P .right nu).toReal))
      rw [← ENNReal.ofReal_toReal (hfin .left lam), ← ENNReal.ofReal_toReal (hfin .right nu),
        ← ENNReal.ofReal_mul ENNReal.toReal_nonneg, ← ENNReal.ofReal_mul (Real.exp_nonneg _)]
      congr 1
      simp only [Real.exp_add, ENNReal.toReal_ofReal ENNReal.toReal_nonneg]
      ring

private noncomputable def rankGridDerivative (lam nu : PositiveParameter) {J : Finset ℝ}
    (g : J → ℝ) (x : J) (z : ℝ) : ℝ :=
  Real.exp ((x : ℝ) * (lam.1 ^ 2 - nu.1 ^ 2)) *
    rankGridSide .left lam x J g z * rankGridSide .right nu x J g z

private theorem rank_continuous_gridDerivative (lam nu : PositiveParameter) {J : Finset ℝ}
    (x : J) : Continuous (fun p : (J → ℝ) × ℝ => rankGridDerivative lam nu p.1 x p.2) :=
  (continuous_const.mul (rank_continuous_gridSide_joint .left lam x J)).mul
    (rank_continuous_gridSide_joint .right nu x J)

private theorem rank_gridDerivative_nonneg (lam nu : PositiveParameter) {J : Finset ℝ}
    (g : J → ℝ) (x : J) (z : ℝ) : 0 ≤ rankGridDerivative lam nu g x z := by
  unfold rankGridDerivative rankGridSide
  positivity

private theorem rank_mono_gridTest_update (lam nu : PositiveParameter) {J : Finset ℝ}
    (g : J → ℝ) (x : J) :
    Monotone (fun z => rankGridTest lam nu J (Function.update g x z)) := by
  classical
  intro a b hab
  unfold rankGridTest
  refine mul_le_mul' le_rfl (lintegral_mono fun B => iSup_mono fun j => ?_)
  have h : Function.update g x a j ≤ Function.update g x b j := by
    by_cases hj : j = x
    · subst j
      simpa only [Function.update_self] using hab
    · simp only [Function.update_of_ne hj, le_refl]
  unfold rankPayoff
  refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
  exact mul_le_mul_of_nonneg_left
    (sub_le_sub_right (sub_le_sub_right (sub_le_sub_right h _) _) _)
    (add_nonneg lam.property.le nu.property.le)

private theorem rank_gridTest_update_eq_intervalIntegral (lam nu : PositiveParameter)
    (J : Finset ℝ) (g : J → ℝ) (x : J) (a b : ℝ) :
    (rankGridTest lam nu J (Function.update g x b)).toReal -
        (rankGridTest lam nu J (Function.update g x a)).toReal =
      ∫ z in a..b, rankGridDerivative lam nu g x z := by
  let R : ℝ≥0 := ⟨1 + ∑ j ∈ J, |j|, by positivity⟩
  have hR (j : J) : |(j : ℝ)| ≤ R := by
    have h := Finset.single_le_sum (f := fun t => |t|) (fun t _ => abs_nonneg t) j.property
    change |(j : ℝ)| ≤ 1 + ∑ t ∈ J, |t|
    linarith only [h]
  let F := rankGridDerivative lam nu g x
  have hF : Continuous F :=
    (rank_continuous_gridDerivative lam nu x).comp (continuous_const.prodMk continuous_id)
  have hinc (u v : ℝ) (huv : u ≤ v) :
      (rankGridTest lam nu J (Function.update g x v)).toReal -
        (rankGridTest lam nu J (Function.update g x u)).toReal = ∫ z in u..v, F z := by
    rw [← ENNReal.toReal_sub_of_le (rank_mono_gridTest_update lam nu g x huv)
      (rank_gridTest_lt_top lam nu J _).ne,
      rank_gridTest_update_tsub_eq_lintegral lam nu J g x huv R hR,
      intervalIntegral.integral_of_le huv]
    simp_rw [rank_lintegral_anchorWeight_eq_sides lam nu g x _ R hR]
    change (∫⁻ z in Ioc u v, ENNReal.ofReal (F z)).toReal = ∫ z in Ioc u v, F z
    rw [← ofReal_integral_eq_lintegral_ofReal ((hF.intervalIntegrable u v).1)
      (Eventually.of_forall (rank_gridDerivative_nonneg lam nu g x))]
    exact ENNReal.toReal_ofReal (integral_nonneg (rank_gridDerivative_nonneg lam nu g x))
  rcases le_total a b with hab | hba
  · exact hinc a b hab
  · change _ = ∫ z in a..b, F z
    rw [intervalIntegral.integral_symm b a, ← hinc b a hba]
    ring

/-- Differentiation at a grid height, with the other heights fixed. -/
theorem rank_hasDerivAt_gridTest_update (lam nu : PositiveParameter) (J : Finset ℝ)
    (g : J → ℝ) (x : J) :
    HasDerivAt (fun z => (rankGridTest lam nu J (Function.update g x z)).toReal)
      (Real.exp ((x : ℝ) * (lam.1 ^ 2 - nu.1 ^ 2)) *
        rankGridSide .left lam x J g (g x) * rankGridSide .right nu x J g (g x)) (g x) := by
  let F := rankGridDerivative lam nu g x
  have hF : Continuous F :=
    (rank_continuous_gridDerivative lam nu x).comp (continuous_const.prodMk continuous_id)
  have hd := intervalIntegral.integral_hasDerivAt_right (hF.intervalIntegrable (g x) (g x))
    hF.stronglyMeasurable.stronglyMeasurableAtFilter hF.continuousAt
  have he (z : ℝ) :
      (∫ t in g x..z, F t) + (rankGridTest lam nu J (Function.update g x (g x))).toReal =
        (rankGridTest lam nu J (Function.update g x z)).toReal := by
    rw [← rank_gridTest_update_eq_intervalIntegral lam nu J g x (g x) z]
    ring
  rw [← funext he]
  exact hd.add_const _

/-- The coordinate derivative is continuous as a function of all grid heights. -/
theorem rank_continuous_gridTest_partial (lam nu : PositiveParameter) (J : Finset ℝ)
    (x : J) :
    Continuous (fun g : J → ℝ =>
      Real.exp ((x : ℝ) * (lam.1 ^ 2 - nu.1 ^ 2)) *
        rankGridSide .left lam x J g (g x) * rankGridSide .right nu x J g (g x)) :=
  (rank_continuous_gridDerivative lam nu x).comp
    (continuous_id.prodMk (continuous_apply x))

end FPPFluctuations.Landscape.Rank
