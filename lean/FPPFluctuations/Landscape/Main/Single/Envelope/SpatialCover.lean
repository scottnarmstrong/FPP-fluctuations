module

public import FPPFluctuations.Frozen.Landscape.Defs.CriterionGeometry
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! Integer translates of the source interval for the envelope in ls:231–236. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology BigOperators

namespace FPPFluctuations.Landscape.Single

open KPZDirectedLandscape

private theorem log_abs_floor_le (z : ℝ) :
    Real.log (2 + |(⌊z⌋ : ℝ)|) ≤ 2 * Real.log (2 + |z|) := by
  have hlo := Int.floor_le z
  have hhi := Int.lt_floor_add_one z
  have habs : |(⌊z⌋ : ℝ)| ≤ |z| + 1 := by
    refine abs_le.mpr ⟨?_, ?_⟩
    · linarith only [hhi, neg_abs_le z]
    · linarith only [hlo, le_abs_self z]
  have hpos : 0 < 2 + |z| := by positivity
  have hsq : 2 + |(⌊z⌋ : ℝ)| ≤ (2 + |z|) * (2 + |z|) := by
    nlinarith only [habs, abs_nonneg z, sq_nonneg |z|]
  calc
    _ ≤ Real.log ((2 + |z|) * (2 + |z|)) :=
      (Real.log_le_log_iff (by positivity) (mul_pos hpos hpos)).2 hsq
    _ = _ := by rw [Real.log_mul hpos.ne' hpos.ne', two_mul]

/-- Every source coordinate lies in a scaled integer interval whose logarithmic
threshold is controlled by the envelope at that coordinate. -/
theorem exists_single_envelope_interval (x s v A C : ℝ)
    (hs : 0 < s) (hv : 1 ≤ v) (hA : 0 ≤ A) (hC : 1 + 2 * A ≤ C) :
    ∃ k : ℤ, x ∈ Icc ((k : ℝ) * s) ((k : ℝ) * s + s) ∧
      v + A * Real.log (2 + |(k : ℝ)|) ≤ C * (v + Real.log (2 + |x| / s)) := by
  let k : ℤ := ⌊x / s⌋
  have hlo : (k : ℝ) ≤ x / s := Int.floor_le _
  have hhi : x / s < (k : ℝ) + 1 := Int.lt_floor_add_one _
  refine ⟨k, ⟨(le_div_iff₀ hs).mp hlo, ?_⟩, ?_⟩
  · simpa only [add_mul, one_mul] using ((div_lt_iff₀ hs).mp hhi).le
  have hlog : Real.log (2 + |(k : ℝ)|) ≤ 2 * Real.log (2 + |x| / s) := by
    simpa only [abs_div, abs_of_pos hs] using log_abs_floor_le (x / s)
  have hlog_nonneg : 0 ≤ Real.log (2 + |x| / s) :=
    Real.log_nonneg (by linarith only [div_nonneg (abs_nonneg x) hs.le])
  have hCv : v ≤ C * v :=
    le_mul_of_one_le_left (by linarith only [hv]) (by linarith only [hC, hA])
  calc
    _ ≤ v + A * (2 * Real.log (2 + |x| / s)) :=
      add_le_add_right (mul_le_mul_of_nonneg_left hlog hA) v
    _ = v + (2 * A) * Real.log (2 + |x| / s) := by ring
    _ ≤ C * v + C * Real.log (2 + |x| / s) :=
      add_le_add hCv (mul_le_mul_of_nonneg_right (by linarith only [hC]) hlog_nonneg)
    _ = _ := (mul_add _ _ _).symm

end FPPFluctuations.Landscape.Single

end
