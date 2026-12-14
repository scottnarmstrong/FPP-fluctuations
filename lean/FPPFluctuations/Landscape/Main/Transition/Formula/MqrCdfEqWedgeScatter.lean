module

public import KPZDirectedLandscape.Frozen.Defs.FiniteWedge
public import KPZDirectedLandscape.Frozen.Defs.GridGaussian
public import KPZDirectedLandscape.Frozen.Defs.AiryIntegrand
public import KPZDirectedLandscape.Frozen.Defs.HittingAiryIntegrand
public import KPZDirectedLandscape.Frozen.Defs.MqrHeightIntegrand
public import KPZDirectedLandscape.Frozen.Defs.MqrExtendedKernel
public import KPZDirectedLandscape.Frozen.Defs.FredholmMinorMeasure
public import KPZDirectedLandscape.Frozen.Defs.FredholmMinor
public import KPZDirectedLandscape.Frozen.Defs.FredholmTerm
public import KPZDirectedLandscape.Frozen.Defs.MqrCdf
public import KPZDirectedLandscape.Frozen.Defs.WedgeGrid
public import KPZDirectedLandscape.Frozen.Defs.RightHalfPlane
public import KPZDirectedLandscape.Frozen.Defs.WedgeTransformIntegrand
public import KPZDirectedLandscape.Frozen.Defs.WedgeScatterIntegrand
public import KPZDirectedLandscape.Frozen.Defs.WedgeScatterKernel
import FPPFluctuations.Landscape.Main.Transition.Formula.IntegralWitnesses
import KPZDirectedLandscape.Fredholm.Thresholds.Measure
import KPZDirectedLandscape.KPZFixedPoint.AiryHit.AiryMajorant
import KPZDirectedLandscape.KPZFixedPoint.AiryHit.GaussianHit
import KPZDirectedLandscape.KPZFixedPoint.Domains.Admissibility
import KPZDirectedLandscape.KPZFixedPoint.Domains.HitProduct
import KPZDirectedLandscape.KPZFixedPoint.Scatter.KernelIdentity

/-! Finite-wedge MQR and scattering series on the frozen Fredholm tuple measures. -/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace FPPFluctuations.Landscape.Provider

open KPZDirectedLandscape
open KPZDirectedLandscape.KPZFixedPoint

/-- The finite-wedge formula comparison and its integrability and summability witnesses. -/
theorem mqrCdf_eq_wedge_scatter {m : ℕ} (h : FiniteWedge) (r : Set.Ioi (0 : ℝ))
    (ξ : Fin m → ℝ) (hξ : StrictMono ξ) (b : Fin m → ℝ) :
    (∀ x z v : ℝ, Integrable (airyIntegrand r x z v)) ∧
    (∀ (left : Bool) (x z v : ℝ) (i : h.sites),
      Integrable (hittingAiryIntegrand h left r x z v i) (gridGaussian h.sites)) ∧
    (∀ u v : Fin m × ℝ, Integrable (mqrHeightIntegrand h r ξ u v)) ∧
    (∀ lam mu : RightHalfPlane,
      (∀ z : ℝ, Integrable (wedgeTransformIntegrand h lam mu z) (gridGaussian (wedgeGrid h))) ∧
      Integrable (fun z : ℝ => ∫ w, wedgeTransformIntegrand h lam mu z w ∂gridGaussian (wedgeGrid h)) ∧
      Integrable (fun p => wedgeTransformIntegrand h lam mu p.1 p.2)
        (volume.prod (gridGaussian (wedgeGrid h)))) ∧
    (∀ u v : Fin m × ℝ,
      (∀ a : ℝ, Integrable (wedgeScatterIntegrand h r ξ u v a)) ∧
      Integrable (fun a : ℝ => ∫ z : ℝ, wedgeScatterIntegrand h r ξ u v a z) ∧
      Integrable (fun p : ℝ × ℝ => wedgeScatterIntegrand h r ξ u v p.1 p.2) (volume.prod volume)) ∧
    let mqr := mqrExtendedKernel h r ξ hξ
    let scatter := wedgeScatterKernel h r ξ hξ
    (∀ k, Integrable (fredholmMinor mqr) (fredholmMinorMeasure b k)) ∧
    ∃ hscatter : ∀ k, Integrable (fredholmMinor scatter) (fredholmMinorMeasure b k),
      Summable (fun k : ℕ => (k.factorial : ℝ)⁻¹ *
        ∫ z, |fredholmMinor mqr z| ∂fredholmMinorMeasure b k) ∧
      Summable (fun k : ℕ => (k.factorial : ℝ)⁻¹ *
        ∫ z, |fredholmMinor scatter z| ∂fredholmMinorMeasure b k) ∧
      mqrCdf h r ξ hξ b = ∑' k, fredholmTerm b scatter k (hscatter k) := by
  refine ⟨integrable_mqr_airyIntegrand r, fun left => integrable_mqr_hittingAiryIntegrand h left r,
    integrable_mqr_heightIntegrand h r ξ, formula_wedgeTransform_integrals h,
    formula_wedgeScatter_integrals h r ξ, ?_⟩
  let : SigmaFinite (fredholmMeasure b) := Fredholm.sigmaFinite_fredholmMeasure b
  have hadm := isAdmissible_mqrExtendedKernel h r ξ hξ b
  have hkernel := mqrExtendedKernel_eq_wedgeScatterKernel h r ξ hξ
  have hmqr (k : ℕ) :
      Integrable (fredholmMinor (mqrExtendedKernel h r ξ hξ)) (fredholmMinorMeasure b k) :=
    hadm.integrable_minor k
  have hscatter (k : ℕ) :
      Integrable (fredholmMinor (wedgeScatterKernel h r ξ hξ)) (fredholmMinorMeasure b k) := by
    rw [← hkernel]
    exact hmqr k
  have hmqrSum : Summable (fun k : ℕ => (k.factorial : ℝ)⁻¹ *
      ∫ z, |fredholmMinor (mqrExtendedKernel h r ξ hξ) z| ∂fredholmMinorMeasure b k) := by
    have hsum : Summable (fun k : ℕ =>
        (∫ z, ‖fredholmMinor (mqrExtendedKernel h r ξ hξ) z‖ ∂fredholmMinorMeasure b k) /
          (k.factorial : ℝ)) := hadm.summable_abs_integrals
    simpa only [Real.norm_eq_abs, div_eq_inv_mul] using hsum
  have hscatterSum : Summable (fun k : ℕ => (k.factorial : ℝ)⁻¹ *
      ∫ z, |fredholmMinor (wedgeScatterKernel h r ξ hξ) z| ∂fredholmMinorMeasure b k) := by
    rw [← hkernel]
    exact hmqrSum
  refine ⟨hmqr, hscatter, hmqrSum, hscatterSum, ?_⟩
  unfold mqrCdf
  apply tsum_congr
  intro k
  unfold fredholmTerm
  rw [hkernel]

end FPPFluctuations.Landscape.Provider
