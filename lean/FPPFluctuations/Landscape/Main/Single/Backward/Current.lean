module

public import FPPFluctuations.Landscape.Main.Single.Backward.Center

/-! The drift-current identity for the real height change at zero (ls:214–219). -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology BigOperators

namespace FPPFluctuations.Landscape.Single

open KPZDirectedLandscape

theorem single_current_of_criterion (μ : FieldLaw) (hμ : criterion_brownian μ)
    (W : ProbabilityMeasure C(ℝ, ℝ)) (hW : isTwoSidedWienerVar2 W) :
    ∃ d₀ : ℝ, 0 < d₀ ∧ ∀ (t : ℝ) (ht : 0 < t) (d : ℝ), |d| ≤ d₀ →
      Integrable (fun w => (heightChange t ht univ d 0 w).toReal) (singleProductLaw μ W) ∧
      (∫ w, (heightChange t ht univ d 0 w).toReal ∂singleProductLaw μ W) = t * d ^ 2 / 4 := by
  obtain ⟨U, d₀, hU, hd₀, hcriterion⟩ := hμ
  have hUW := single_wiener_law_unique hU hW
  subst U
  refine ⟨d₀, hd₀, fun t ht d hd => ?_⟩
  obtain ⟨J, hJ, hback, hmean⟩ := (hcriterion t ht).2 d hd
  have heq : (fun w => (heightChange t ht univ d 0 w).toReal) =ᵐ[singleProductLaw μ W]
      (fun w => -J w) := by
    filter_upwards [hback, ae_single_path_zero μ W hW] with w hw hzero
    rw [heightChange_eq_of_backward_value t ht d 0 (J w) w hw, EReal.toReal_coe,
      hzero, mul_zero, add_zero, zero_sub]
  refine ⟨hJ.neg.congr heq.symm, ?_⟩
  rw [integral_congr_ae heq, integral_neg]
  exact hmean

end FPPFluctuations.Landscape.Single

end
