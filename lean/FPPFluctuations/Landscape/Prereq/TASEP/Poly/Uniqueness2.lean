module

public import FPPFluctuations.Landscape.Prereq.TASEP.Poly.Intervals
import FPPFluctuations.Landscape.Prereq.TASEP.Poly.Intervals2
import FPPFluctuations.Landscape.Prereq.TASEP.Poly.Uniqueness
import Mathlib.Probability.ConditionalProbability

/-! Existence and uniqueness of the anchored antidifference. -/

public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators Classical ENNReal NNReal Topology

namespace FPPFluctuations.Landscape.TASEP

theorem anchoredDifferenceInverse_unique (a : ℤ) (f : ℤ → ℝ) :
    ∃! g : ℤ → ℝ, g a = 0 ∧ (∀ z, g (z - 1) - g z = f z) ∧
      g = anchoredDifferenceInverse a f := by
  refine ⟨anchoredDifferenceInverse a f, ?_, ?_⟩
  · exact ⟨anchoredDifferenceInverse_apply_anchor a f, anchoredDifferenceInverse_sub a f, rfl⟩
  · rintro g ⟨hanchor, hdiff, _⟩
    apply anchoredDifference_ext (hanchor.trans (anchoredDifferenceInverse_apply_anchor a f).symm)
    intro z
    rw [hdiff z, anchoredDifferenceInverse_sub]

end FPPFluctuations.Landscape.TASEP
