module

public import FPPFluctuations.Landscape.Main.Single.Reference.Integrands
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! Uniqueness of the centered path and comparison on the central parameter axis. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology BigOperators

namespace FPPFluctuations.Landscape.Single

open KPZDirectedLandscape

/-- Two centered backward paths with the same height correction agree almost everywhere. -/
theorem single_split_path_ae_eq (μ : FieldLaw) (W : ProbabilityMeasure C(ℝ, ℝ))
    (t : ℝ) (ht : 0 < t) {Y Z : BrownianField → C(ℝ, ℝ)}
    (hY : ∀ᵐ w ∂singleProductLaw μ W, ∀ x : ℝ,
      IsGLB (range fun z : ℝ => w.2 z - fieldAt w.1 0 t ht x z)
        (Y w x - (heightChange t ht univ 0 0 w).toReal))
    (hZ : ∀ᵐ w ∂singleProductLaw μ W, ∀ x : ℝ,
      IsGLB (range fun z : ℝ => w.2 z - fieldAt w.1 0 t ht x z)
        (Z w x - (heightChange t ht univ 0 0 w).toReal)) :
    Y =ᵐ[singleProductLaw μ W] Z := by
  filter_upwards [hY, hZ] with w hwY hwZ
  ext x
  exact sub_left_inj.mp ((hwY x).unique (hwZ x))

/-- The generating and reference means coincide when both endpoint parameters vanish. -/
theorem single_split_central_mean (μ : FieldLaw) (W : ProbabilityMeasure C(ℝ, ℝ))
    (t : ℝ) (ht : 0 < t) (f : FiniteWedge) {Y : BrownianField → C(ℝ, ℝ)}
    (hY : Measurable Y) (hLaw : (singleProductLaw μ W).map Y = (W : Measure C(ℝ, ℝ)))
    (hmax : Measurable (centeredWedgeMaximum f)) (R : ℕ) (S : ℝ) (z : ℂ) :
    (∫ w, singleGeneratingIntegrand t ht f Y R (0, 0, z) w ∂singleProductLaw μ W) =
      ∫ B, singleReferenceIntegrand f S (0, 0, z) B ∂(W : Measure C(ℝ, ℝ)) := by
  have hm : Measurable (fun B => Complex.exp (z * (centeredWedgeMaximum f B : ℂ))) :=
    Complex.continuous_exp.measurable.comp
      ((Complex.continuous_ofReal.measurable.comp hmax).const_mul z)
  simpa only [singleGeneratingIntegrand, singleReferenceIntegrand, singleEndpointExponent,
    zero_mul, zero_pow (by decide : (2 : ℕ) ≠ 0), add_zero, mul_zero, sub_zero, zero_add, hLaw]
    using (integral_map (μ := singleProductLaw μ W) hY.aemeasurable hm.aestronglyMeasurable).symm

end FPPFluctuations.Landscape.Single

end
