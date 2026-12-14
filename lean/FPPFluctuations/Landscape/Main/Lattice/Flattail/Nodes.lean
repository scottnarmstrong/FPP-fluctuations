module

public import FPPFluctuations.Landscape.Main.Lattice.Profile.Domain
import FPPFluctuations.Curvature.Brownian.Defs.Response
import FPPFluctuations.Curvature.Profile.Compact.Finw08
import FPPFluctuations.Lattice.RegFlat.Symmetry

/-! The attained profile at integer starts in the centered coordinates of [P],
and stationarity of the corresponding planar tail event. -/

public section

open MeasureTheory ProbabilityTheory CurvatureVariance FPPLattice FPPCurvature
open scoped ENNReal NNReal

namespace FPPFluctuations.Landscape.Lattice

/-- At a chart derivative, the supporting line has intercept given by the dual cost. -/
theorem km4_flattail_dual_eq
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (hU : UsefulLaw F) (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) (v : ℝ) (hv : |v| ≤ 5 / 4) :
    let q := deriv (slopeCost μ) v
    dualSlopeCost μ q = slopeCost μ v - q * v := by
  dsimp only
  obtain ⟨κ, hκ, hgap⟩ := abs_deriv_slopeCost_add_lt_of_useful F hU P hP μ hμ
  have hp : |deriv (slopeCost μ) v| < μ.1 (pt2 0 1) := by
    simpa only [add_zero] using hgap v hv 0 (by simpa only [abs_zero] using hκ.le)
  obtain ⟨t, ht, _, hdual, _⟩ :=
    dualSlopeCost_hasDerivAt_of_useful F hU P hP μ hμ _ hp
  rwa [← (ht v).mp rfl] at hdual

/-- The attained nodal value is the reduced planar minimum plus the support intercept. -/
theorem km4_flattail_node_eq (μ : PtNorm 1) (v q : ℝ) (N : ℕ+)
    (w : flatProfileLocus N q) (i : ℤ) :
    tiltedStripProfile N q i ⟨w.1, w.2 i⟩ =
      (regFlat μ v q 0 (N : ℕ) i w.1).toReal + (N : ℕ) * (slopeCost μ v - q * v) := by
  have hN : 1 ≤ (N : ℕ) := N.pos
  have h := km4_tiltedStripProfile_eq_corLinearExit N q i ⟨w.1, w.2 i⟩
  rw [corLinearExit_eq_regFlat_add μ v q (N : ℕ) hN i w.1] at h
  have hsub := congrArg (fun a : EReal => a - ((((N : ℕ) : ℝ) *
    (slopeCost μ v - q * v) : ℝ) : EReal)) h
  rw [← EReal.coe_sub, EReal.add_sub_cancel_right] at hsub
  have hreal := congrArg EReal.toReal hsub
  rw [EReal.toReal_coe] at hreal
  linarith only [hreal]

/-- Every deterministic start has the same reduced-profile tail as the origin. -/
theorem km4_flattail_regFlat_tail_eq
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (v q : ℝ) (N : ℕ) (i : ℤ) (r : ℝ) :
    P {w | r < |(regFlat μ v q 0 N i w).toReal|} =
      P {w | r < |(regFlat μ v q 0 N 0 w).toReal|} := by
  have h := identDistrib_regFlat_add_vertical F P hP μ v q 0 N 0 i
  simpa only [zero_add, Set.preimage_ofPred_eq] using h.measure_mem_eq
    (measurableSet_lt measurable_const (continuous_abs.measurable.comp measurable_id.ereal_toReal) :
      MeasurableSet {a : EReal | r < |a.toReal|})

end FPPFluctuations.Landscape.Lattice
