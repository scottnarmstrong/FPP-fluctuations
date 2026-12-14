module

public import FPPFluctuations.Landscape.Main.Rank.Lift.Side
public import FPPFluctuations.Landscape.Main.Rank.Finite.GridTest

import FPPFluctuations.Landscape.Main.Rank.Derivative.SideContinuity
import FPPFluctuations.Landscape.Main.Rank.Ratio.LogRatio
import FPPFluctuations.Landscape.Main.Rank.Ratio.SideOrder
import FPPFluctuations.Landscape.Prereq.Brownian.Fdd.Symmetry
import FPPFluctuations.Landscape.Prereq.Brownian.Hit.Eventual
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

/-! A constant floor one unit below the lifted height gives a uniform survival bound
for the reference side law, as used in ls:491–494. -/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace FPPFluctuations.Landscape.Rank

open Brownian

private theorem decay_floor_pos (alpha : PositiveParameter) :
    0 < 1 - Real.exp (-(2 * alpha.1)) := by
  apply sub_pos.mpr
  rw [Real.exp_lt_one_iff, neg_neg_iff_pos]
  exact mul_pos two_pos alpha.2

private theorem decay_floor_le_survival (alpha : PositiveParameter) (side : ContactSide)
    (x : ℝ) (J : Finset ℝ) (g : J → ℝ) (w : ℝ)
    (hg : ∀ j : J, 0 < rankSideTime side x j → g j ≤ w - 1) :
    1 - Real.exp (-(2 * alpha.1)) ≤
      (brownianLaw 2 (2 * alpha.1) : Measure C(ℝ, ℝ)).real
        (rankReadRay .right ⁻¹' rankRayEvent side x J g w 0) := by
  let W := brownianLaw 2 (2 * alpha.1)
  let A := rankReadRay .right ⁻¹' rankRayEvent side x J g w 0
  let H : Set C(ℝ, ℝ) := {B | ∃ t : ℝ, 0 ≤ t ∧ B (0 + t) - B 0 ≤ -1}
  have hW : is_two_sided_brownian 2 (2 * alpha.1) W :=
    is_two_sided_brownian_brownianLaw _ _
  have hA : MeasurableSet A :=
    (rank_measurableSet_rayEvent side x J g w 0).preimage (rank_measurable_readRay .right)
  have hsub : Aᶜ ≤ᵐ[(W : Measure C(ℝ, ℝ))] H := by
    filter_upwards [hW.1] with B hB
    intro hfail
    by_contra hno
    apply hfail
    change ∀ j : J, 0 < rankSideTime side x j →
      g j < w + B (Real.toNNReal (rankSideTime side x j)) + 0 * rankSideTime side x j
    intro j hj
    have ht := not_le.mp (fun hhit => hno ⟨_, hj.le, hhit⟩)
    rw [zero_add, hB, sub_zero] at ht
    rw [Real.coe_toNNReal _ hj.le, zero_mul, add_zero]
    exact (hg j hj).trans_lt (by linarith only [ht])
  have hH : (W : Measure C(ℝ, ℝ)) H = ENNReal.ofReal (Real.exp (-(2 * alpha.1))) := by
    simpa only [mul_one] using measure_hits_lower_eq hW (mul_pos two_pos alpha.2) 0 zero_lt_one
  have hle := ENNReal.toReal_mono (measure_ne_top (W : Measure C(ℝ, ℝ)) H) (measure_mono_ae hsub)
  rw [← measureReal_def, probReal_compl_eq_one_sub hA, hH,
    ENNReal.toReal_ofReal (Real.exp_pos _).le] at hle
  change _ ≤ (W : Measure C(ℝ, ℝ)).real A
  linarith only [hle]

private theorem decay_gridSide_eq_tilted (nu : PositiveParameter) (side : ContactSide)
    (x : ℝ) (J : Finset ℝ) (g : J → ℝ) (w : ℝ) :
    rankGridSide side nu x J g w = Real.exp (nu.1 * w) *
      (brownianLaw 2 (2 * nu.1) : Measure C(ℝ, ℝ)).real
        (rankReadRay .right ⁻¹' rankRayEvent side x J g w 0) := by
  have hW := is_two_sided_brownian_map_addDrift (is_two_sided_brownian_brownianLaw 2 0)
    (2 * nu.1)
  rw [zero_add] at hW
  have hlaw := congrArg ProbabilityMeasure.toMeasure (eq_brownianLaw_of_is_two_sided_brownian hW)
  rw [rank_gridSide_eq_measure_ray, ← hlaw, ProbabilityMeasure.toMeasure_map,
    measureReal_def, measureReal_def, Measure.map_apply (measurable_addDrift _)
      ((rank_measurableSet_rayEvent side x J g w 0).preimage (rank_measurable_readRay .right))]
  · congr 3
    ext B
    change (∀ j : J, 0 < rankSideTime side x j →
      g j < w + B (Real.toNNReal (rankSideTime side x j)) + 2 * nu.1 * rankSideTime side x j) ↔
      (∀ j : J, 0 < rankSideTime side x j →
        g j < w + (B (Real.toNNReal (rankSideTime side x j)) +
          2 * nu.1 * (Real.toNNReal (rankSideTime side x j) : ℝ)) + 0 * rankSideTime side x j)
    constructor <;> intro h j hj <;>
      simpa only [Real.coe_toNNReal _ hj.le, zero_mul, add_zero, add_assoc] using h j hj

/-- A lift above a constant side envelope bounds the ratio at any lower starting height. -/
theorem rank_decay_gridSide_ratio_le (side : ContactSide) (alpha nu : PositiveParameter)
    (hanu : alpha.1 < nu.1) (x : ℝ) (J : Finset ℝ) (g : J → ℝ) {z w : ℝ}
    (hzw : z ≤ w) (hg : ∀ (s : ℝ), 0 < s → ∀ j : J,
      (j : ℝ) = contactPoint side x s → g j ≤ w - 1) :
    rankGridSide side nu x J g z / rankGridSide side alpha x J g z ≤
      (1 - Real.exp (-(2 * alpha.1)))⁻¹ * Real.exp ((nu.1 - alpha.1) * w) := by
  let r (a : ℝ) := rankGridSide side nu x J g a / rankGridSide side alpha x J g a
  have hr (a : ℝ) : 0 < r a :=
    div_pos (rank_gridSide_pos side nu x J g a) (rank_gridSide_pos side alpha x J g a)
  have hlog := (rank_log_gridSide_ratio_bounds side alpha nu hanu x J g z (w - z)
    (sub_nonneg.mpr hzw)).1
  change 0 ≤ Real.log (r (z + (w - z))) - Real.log (r z) at hlog
  rw [add_sub_cancel z w] at hlog
  have hmono := Real.exp_monotone (sub_nonneg.mp hlog)
  rw [Real.exp_log (hr z), Real.exp_log (hr w)] at hmono
  have hfloor := decay_floor_le_survival alpha side x J g w fun j hj =>
    hg _ hj j ((rank_eq_contactPoint_iff side x j _).2 rfl)
  have hpos := decay_floor_pos alpha
  change r z ≤ _
  calc
    r z ≤ r w := hmono
    _ ≤ Real.exp (nu.1 * w) / (Real.exp (alpha.1 * w) *
        (1 - Real.exp (-(2 * alpha.1)))) := by
      unfold r
      rw [decay_gridSide_eq_tilted nu, decay_gridSide_eq_tilted alpha]
      exact div_le_div₀
        (by positivity)
        (mul_le_of_le_one_right (Real.exp_pos _).le measureReal_le_one)
        (mul_pos (Real.exp_pos _) hpos)
        (mul_le_mul_of_nonneg_left hfloor (Real.exp_pos _).le)
    _ = _ := by
      rw [div_mul_eq_div_div, ← Real.exp_sub, ← sub_mul, div_eq_mul_inv, mul_comm]

end FPPFluctuations.Landscape.Rank
