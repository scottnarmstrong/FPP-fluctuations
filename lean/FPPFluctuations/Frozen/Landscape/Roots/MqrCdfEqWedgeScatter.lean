module
-- FROZEN_ANCHOR_PREFIX_BEGIN

import FPPFluctuations.Provider.Landscape.MqrCdfEqWedgeScatter
public import Mathlib.MeasureTheory.Measure.Tight
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace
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

/-! Landscape campaign frozen theorem (D-K2). -/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology

namespace FPPFluctuations.Landscape

open KPZDirectedLandscape

/-- The finite-wedge part of `lem:formula`. MQR's transition CDF equals the scattering
series. The nested integrals and every determinant minor are absolutely integrable,
and the factorial-weighted integrals of the absolute minors are summable
(landscape.tex lines 632–640 and 685–705). -/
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
      mqrCdf h r ξ hξ b = ∑' k, fredholmTerm b scatter k (hscatter k) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact FPPFluctuations.Landscape.Provider.mqrCdf_eq_wedge_scatter h r ξ hξ b
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end FPPFluctuations.Landscape

end
-- FROZEN_ANCHOR_SUFFIX_END
