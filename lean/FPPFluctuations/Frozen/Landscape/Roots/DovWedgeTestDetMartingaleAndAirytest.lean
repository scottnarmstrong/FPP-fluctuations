module
-- FROZEN_ANCHOR_PREFIX_BEGIN

import FPPFluctuations.Provider.Landscape.DovWedgeTestDetMartingaleAndAirytest
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import KPZDirectedLandscape.Frozen.Defs.RestrictSlab
public import KPZIdentification.Frozen.Defs.DovFieldLaw
public import PathLaws.Frozen.DL.Headline.IsDirectedLandscapeLaw
public import FPPFluctuations.Frozen.Landscape.Defs.IsTwoSidedWienerVar2
public import FPPFluctuations.Frozen.Landscape.Defs.WedgeTest

/-! Landscape campaign frozen theorem (D-32, landscape.tex Corollary 6.3). -/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology

namespace FPPFluctuations.Landscape

open KPZDirectedLandscape KPZIdentification PathLaws.DL.Draft

/-- **Corollary 6.3** (`cor:intrinsic`, landscape.tex lines 748–755). For the KPZ fixed point
from a finite maximum of narrow wedges, driven by the DOV landscape, the discounted
determinants `eq:minors` are martingales for the natural slab filtration, for every pair of
positive parameter lists of equal length; in particular `eq:airytest`, with `𝒜₂(y) - y²`
read as `𝓛(0,0;y,1)` (the MQR (4.14) identification is cited). -/
theorem dov_wedgeTest_det_martingale_and_airytest
    (Λ : ProbabilityMeasure C(DirectedLandscapeDomain, ℝ)) (hΛ : IsDirectedLandscapeLaw Λ)
    (ν : ProbabilityMeasure C(ℝ, ℝ)) (hν : isTwoSidedWienerVar2 ν) :
    (∀ (f : FiniteWedge) (k : ℕ) (lam mu : Fin k → Ioi (0 : ℝ)),
      let M := fun (t : ℝ) (K : Field) =>
        Real.exp (-(t / 3) * ∑ i, (((lam i : ℝ)) ^ 3 + ((mu i : ℝ)) ^ 3)) *
          (Matrix.of fun i j => (wedgeTest ν (lam i) (mu j) f t K).toReal).det
      (∀ t : ℝ, 0 ≤ t → ∀ᵐ K ∂(dovFieldLaw Λ : Measure Field),
        ∀ i j, wedgeTest ν (lam i) (mu j) f t K ≠ ∞) ∧
      (∀ t : ℝ, 0 ≤ t →
        Measurable[MeasurableSpace.comap (restrictSlab 0 t) inferInstance] (M t)) ∧
      ∀ s t : ℝ, 0 ≤ s → s ≤ t →
        Integrable (M t) (dovFieldLaw Λ : Measure Field) ∧
        ∀ A : Set Field,
          MeasurableSet[MeasurableSpace.comap (restrictSlab 0 s) inferInstance] A →
          ∫ K in A, M t K ∂(dovFieldLaw Λ : Measure Field) =
            ∫ K in A, M s K ∂(dovFieldLaw Λ : Measure Field)) ∧
    ∀ lam mu : ℝ, 0 < lam → 0 < mu →
      ∫⁻ q, ⨆ y : ℝ, ENNReal.ofReal (Real.exp ((lam + mu) *
          (fieldAt q.1 0 1 zero_lt_one 0 y -
            (q.2 y + 2 * lam * max (-y) 0 + 2 * mu * max y 0))))
        ∂((dovFieldLaw Λ : Measure Field).prod (ν : Measure C(ℝ, ℝ))) =
        ENNReal.ofReal (Real.exp ((lam ^ 3 + mu ^ 3) / 3)) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact FPPFluctuations.Landscape.Provider.dov_wedgeTest_det_martingale_and_airytest Λ hΛ ν hν
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end FPPFluctuations.Landscape

end
-- FROZEN_ANCHOR_SUFFIX_END
