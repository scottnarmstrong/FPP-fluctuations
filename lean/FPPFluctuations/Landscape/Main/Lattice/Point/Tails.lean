module

public import FPPFluctuations.Curvature.Found.Useful.Defs
public import FPPFluctuations.Lattice.Strip.Defs
public import CurvatureVariance.Statements.Space.Point
public import CurvatureVariance.Statements.TimeConstant.IsTimeConstant
public import CurvatureVariance.Statements.Weights.IsIIDWeights
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import CurvatureVariance.Infra.FPP.Model
import FPPFluctuations.Curvature.Profile.Strip.Finw08
import FPPFluctuations.Frozen.Curvature.MeasureAbsPassageTimeSubGtLeOfUseful
import FPPFluctuations.Landscape.Main.Lattice.Point.Finiteness

/-! Point and strip comparison tails from landscape.tex, lines 789–795 and 806. -/

public section

namespace FPPFluctuations.Landscape.Lattice

open MeasureTheory ProbabilityTheory Filter Set CurvatureVariance FPPLattice FPPCurvature
open CurvatureVariance.Infra.FPP
open scoped ENNReal NNReal Topology

private theorem km4_measure_point_event_translate
    {F : Measure ℝ≥0} [IsProbabilityMeasure F] {P : Measure (Config 1)}
    (hP : IsIIDWeights P F) (u v : Vertex 1) (threshold center : ℝ) :
    P {w | threshold < |(passageTime w u v : ℝ) - center|} =
      P {w | threshold < |(passageTime w 0 (v - u) : ℝ) - center|} := by
  let E : Set (Config 1) := {w | threshold < |(passageTime w 0 (v - u) : ℝ) - center|}
  have hE : MeasurableSet E :=
    measurableSet_lt measurable_const
      (continuous_abs.measurable.comp ((measurable_passageTime_real 0 (v - u)).sub_const center))
  have hpreimage : translate u ⁻¹' E =
      {w | threshold < |(passageTime w u v : ℝ) - center|} := by
    ext w
    simp only [E, Set.mem_preimage, Set.mem_ofPred_eq, passageTime_translate, zero_add,
      sub_add_cancel]
  rw [← hpreimage]
  exact (IsIIDWeights.measurePreserving_translate hP u).measure_preimage hE.nullMeasurableSet

/-- The point tail is uniform over distinct sites. The strip tail is uniform over chords
with the prescribed slope bound and a horizontal gap of at least two. -/
theorem km4_point_and_strip_tails
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (_hU : UsefulLaw F) (_hP : IsIIDWeights P F)
    (g : PtNorm 1) (_hg : IsTimeConstant P g) :
    (∃ c C β : ℝ, 0 < c ∧ 0 < C ∧ 0 < β ∧
      ∀ u v : Vertex 1, u ≠ v → ∀ z : ℝ, 1 ≤ z →
        P {w | z * ‖point (v - u)‖ ^ ((1 : ℝ) / 3) <
                |(passageTime w u v : ℝ) - g.1 (point (v - u))|}
          ≤ ENNReal.ofReal (C * Real.exp (-(c * z ^ β)))) ∧
    ∀ A : ℝ, 0 ≤ A → ∃ c C β : ℝ, 0 < c ∧ 0 < C ∧ 0 < β ∧
      ∀ u v : Vertex 1, u.1 + 2 ≤ v.1 → |((v.2 0 - u.2 0 : ℤ) : ℝ)| ≤ A * (v.1 - u.1 : ℤ) →
      (∀ w, stripTime u.1 v.1 w u v < ⊤) ∧
      ∀ z : ℝ, 1 ≤ z → P {w | z < (stripTime u.1 v.1 w u v).toReal - (passageTime w u v : ℝ)}
        ≤ ENNReal.ofReal (C * Real.exp (-(c * z ^ β))) := by
  constructor
  · obtain ⟨K, hK, htail⟩ := measure_abs_passageTime_sub_gt_le_of_useful F
      _hU.exp_moment _hU.atom_zero _hU.atom_min P _hP g _hg
    have hsqrtK : 0 < Real.sqrt K := Real.sqrt_pos.2 hK
    refine ⟨(Real.sqrt K)⁻¹, Real.exp 1, 1 / 2, inv_pos.mpr hsqrtK, Real.exp_pos _, ?_, ?_⟩
    · norm_num
    intro u v huv z hz
    rw [km4_measure_point_event_translate _hP]
    let t : ℝ := (Real.sqrt K)⁻¹ * z ^ ((1 : ℝ) / 2)
    change P {w | z * ‖point (v - u)‖ ^ ((1 : ℝ) / 3) <
      |(passageTime w 0 (v - u) : ℝ) - g.1 (point (v - u))|} ≤
      ENNReal.ofReal (Real.exp 1 * Real.exp (-t))
    by_cases ht : 1 ≤ t
    · have ht_eq : t = Real.sqrt z / Real.sqrt K := by
        rw [Real.sqrt_eq_rpow, div_eq_mul_inv]
        exact mul_comm _ _
      have hscale : K * t ^ 2 = z := by
        rw [ht_eq, div_pow, Real.sq_sqrt (zero_le_one.trans hz), Real.sq_sqrt hK.le]
        field_simp [hK.ne']
      have hd : v - u ≠ 0 := sub_ne_zero.mpr huv.symm
      simpa only [hscale] using (htail (v - u) hd t ht).trans
        (ENNReal.ofReal_le_ofReal (le_mul_of_one_le_left (Real.exp_pos _).le
          (Real.one_le_exp_iff.mpr zero_le_one)))
    · refine prob_le_one.trans ?_
      rw [← ENNReal.ofReal_one, ← Real.exp_add]
      exact ENNReal.ofReal_le_ofReal (Real.one_le_exp_iff.mpr (by linarith only [lt_of_not_ge ht]))
  · intro A _
    obtain ⟨c, C, β, hc, hC, hβ, htail⟩ :=
      measure_stripTime_sub_passageTime_stretched_of_useful F _hU P _hP g _hg A
    refine ⟨c, C, β, hc, hC, hβ, ?_⟩
    intro u v hgap hchord
    exact ⟨fun w => km4_strip_time_finite w u v hgap, htail u v hgap hchord⟩

end FPPFluctuations.Landscape.Lattice
