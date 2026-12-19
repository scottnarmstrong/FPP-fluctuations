module

public import FPPFluctuations.Frozen.Landscape.Defs.IsTwoSidedWienerVar2
public import FPPFluctuations.Frozen.Landscape.Defs.WedgeTest
public import KPZDirectedLandscape.Frozen.Defs.RestrictSlab
public import KPZIdentification.Frozen.Defs.DovFieldLaw
public import PathLaws.Frozen.DL.Headline.IsDirectedLandscapeLaw
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import FPPFluctuations.Landscape.Converse.AiryTest
import FPPFluctuations.Landscape.Converse.Criterion
import FPPFluctuations.Landscape.Converse.Martingale

/-! Corollary 6.3 (landscape.tex lines 744–767) for the Dauvergne–Ortmann–Virág law: the
determinant martingales of the KPZ fixed point and the identity `eq:airytest`. -/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology

namespace FPPFluctuations.Landscape.Converse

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
  ⟨wedgeTest_det_martingale_of_continuum_criterion _ (continuum_criterion_dovFieldLaw Λ hΛ) ν hν,
    lintegral_airytest_of_continuum_criterion _ (continuum_criterion_dovFieldLaw Λ hΛ) ν hν⟩

end FPPFluctuations.Landscape.Converse

end
