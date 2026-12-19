module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import FPPFluctuations.Frozen.Lattice.Defs.MinWeight
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! One explicit weight law satisfying the hypotheses of the planar theorems: the uniform law
on the unit interval (used for landscape.tex lines 744–767 through the lattice). -/

public section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace FPPFluctuations.Landscape.Converse

open FPPLattice

/-- The uniform law on `[0, 1]` has an exponential moment, infimum zero and no atom at zero. -/
theorem exists_uniform_weight_law :
    ∃ (F : Measure ℝ≥0) (_ : IsProbabilityMeasure F),
      (∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F) ∧
        minWeight F = 0 ∧ F {0} = 0 := by
  let U : Measure ℝ := volume.restrict (Icc 0 1)
  have hU : IsProbabilityMeasure U := ⟨by simp [U]⟩
  have hm : Measurable Real.toNNReal := measurable_real_toNNReal
  let F : Measure ℝ≥0 := U.map Real.toNNReal
  have hF : IsProbabilityMeasure F :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr hU
  refine ⟨F, hF, ⟨1, one_pos, ?_⟩, ?_, ?_⟩
  · have he : Measurable (fun x : ℝ≥0 => Real.exp (1 * x)) := by fun_prop
    refine (integrable_map_measure he.aestronglyMeasurable hm.aemeasurable).mpr ?_
    refine Integrable.of_bound (he.comp hm).aestronglyMeasurable (Real.exp 1) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    rw [Function.comp_apply, Real.norm_of_nonneg (Real.exp_nonneg _), one_mul,
      Real.coe_toNNReal x hx.1]
    exact Real.exp_le_exp.mpr hx.2
  · refine le_antisymm (csSup_le ⟨0, ?_⟩ fun a ha => ?_) zero_le
    · simp
    · by_contra! hpos
      have hzero : F (Iio a) = 0 := ha
      rw [Measure.map_apply hm measurableSet_Iio] at hzero
      have hsub : Ioo (0 : ℝ) (min a 1) ⊆ Real.toNNReal ⁻¹' Iio a ∩ Icc 0 1 := by
        intro x hx
        refine ⟨?_, hx.1.le, hx.2.le.trans (min_le_right _ _)⟩
        rw [mem_preimage, mem_Iio, ← NNReal.coe_lt_coe, Real.coe_toNNReal x hx.1.le]
        exact hx.2.trans_le (min_le_left _ _)
      rw [Measure.restrict_apply (hm measurableSet_Iio)] at hzero
      have hvol := measure_mono_null hsub hzero
      rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero, sub_zero] at hvol
      exact hvol.not_gt (lt_min (NNReal.coe_pos.mpr hpos) one_pos)
  · rw [Measure.map_apply hm (measurableSet_singleton 0),
      Measure.restrict_apply (hm (measurableSet_singleton 0))]
    refine measure_mono_null (t := {0}) (fun x hx => ?_) (by simp)
    exact le_antisymm (Real.toNNReal_eq_zero.mp hx.1) hx.2.1

end FPPFluctuations.Landscape.Converse

end
