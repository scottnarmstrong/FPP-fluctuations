module

public import KPZDirectedLandscape.Frozen.Defs.WedgeScatterIntegrand
public import KPZDirectedLandscape.Frozen.Defs.WedgeTransformIntegrand
import KPZDirectedLandscape.KPZFixedPoint.Scatter.AnchorIntegral
import KPZDirectedLandscape.KPZFixedPoint.Scatter.ContourProduct
import Mathlib.MeasureTheory.Integral.Prod

/-! Section, iterated, and product integral witnesses for the finite-wedge comparison. -/

public section

open MeasureTheory ProbabilityTheory Set

namespace FPPFluctuations.Landscape.Provider

open KPZDirectedLandscape
open KPZDirectedLandscape.KPZFixedPoint

/-- All three integrability witnesses for the finite-grid transform. -/
theorem formula_wedgeTransform_integrals (h : FiniteWedge) (lam mu : RightHalfPlane) :
    (∀ z : ℝ, Integrable (wedgeTransformIntegrand h lam mu z) (gridGaussian (wedgeGrid h))) ∧
    Integrable (fun z : ℝ => ∫ w, wedgeTransformIntegrand h lam mu z w ∂gridGaussian (wedgeGrid h)) ∧
    Integrable (fun p => wedgeTransformIntegrand h lam mu p.1 p.2)
      (volume.prod (gridGaussian (wedgeGrid h))) := by
  let : IsProbabilityMeasure (gridGaussian (wedgeGrid h)) := by
    unfold gridGaussian
    infer_instance
  have hprod := integrable_wedgeTransform_prod h lam mu
  exact ⟨integrable_wedgeTransform_section h lam mu, hprod.integral_prod_left, hprod⟩

/-- All three integrability witnesses for the scattering contour integral. -/
theorem formula_wedgeScatter_integrals {m : ℕ} (h : FiniteWedge) (r : Set.Ioi (0 : ℝ))
    (ξ : Fin m → ℝ) (u v : Fin m × ℝ) :
    (∀ a : ℝ, Integrable (wedgeScatterIntegrand h r ξ u v a)) ∧
    Integrable (fun a : ℝ => ∫ z : ℝ, wedgeScatterIntegrand h r ξ u v a z) ∧
    Integrable (fun p : ℝ × ℝ => wedgeScatterIntegrand h r ξ u v p.1 p.2)
      (volume.prod volume) := by
  have hprod := integrable_wedgeScatter_prod h r ξ u v
  exact ⟨integrable_wedgeScatter_section h r ξ u v, hprod.integral_prod_left, hprod⟩

end FPPFluctuations.Landscape.Provider
