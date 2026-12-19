module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import KPZDirectedLandscape.Frozen.Defs.RestrictSlab
public import KPZIdentification.Frozen.Defs.DovFieldLaw
public import PathLaws.Frozen.DL.Headline.IsDirectedLandscapeLaw
public import FPPFluctuations.Frozen.Landscape.Defs.IsTwoSidedWienerVar2
public import FPPFluctuations.Frozen.Landscape.Defs.WedgeTest
import FPPFluctuations.Landscape.Converse.Main

/-! Provider for `FPPFluctuations.Landscape.dov_wedgeTest_det_martingale_and_airytest`
(Corollary 6.3, landscape.tex lines 744–767; D-32). -/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology

namespace FPPFluctuations.Landscape.Provider

open KPZDirectedLandscape KPZIdentification PathLaws.DL.Draft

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
  Converse.dov_wedgeTest_det_martingale_and_airytest Λ hΛ ν hν

end FPPFluctuations.Landscape.Provider

end
