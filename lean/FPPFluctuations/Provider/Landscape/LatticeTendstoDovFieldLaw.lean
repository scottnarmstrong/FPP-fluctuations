module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace
public import Mathlib.Data.PNat.Basic
public import CurvatureVariance.Statements.Lattice.Config
public import CurvatureVariance.Statements.Space.PtNorm
public import CurvatureVariance.Statements.Weights.IsIIDWeights
public import CurvatureVariance.Statements.TimeConstant.IsTimeConstant
public import KPZDirectedLandscape.Frozen.Defs.FieldLaw
public import KPZIdentification.Frozen.Defs.DovFieldLaw
public import PathLaws.Frozen.DL.Headline.IsDirectedLandscapeLaw
public import FPPFluctuations.Frozen.Landscape.Defs.LatticeLaw
public import FPPFluctuations.Frozen.Landscape.Defs.Slope
public import FPPFluctuations.Frozen.Landscape.Defs.SmoothSlopeCost
public import FPPFluctuations.Frozen.Landscape.Defs.ProbeExponent
public import FPPFluctuations.Frozen.Landscape.Defs.IsSigma
public import FPPFluctuations.Frozen.Landscape.Defs.SlopeCurvature
public import FPPFluctuations.Frozen.Landscape.Defs.LatticeUnitsFormula
public import FPPFluctuations.Frozen.Lattice.Defs.SlopeCost
public import FPPFluctuations.Frozen.Lattice.Defs.MinWeight
public import FPPFluctuations.Frozen.Curvature.Defs.OrientedCriticalProb
import FPPFluctuations.Frozen.Landscape.Roots.LatticeTightSubseqIsDLLawAndObservables
import KPZIdentification.Frozen.Roots.IsDLLawIffEqDovFieldLaw

/-! Provider for `FPPFluctuations.Landscape.lattice_tendsto_dovFieldLaw` (R12; landscape.tex
lines 123–130, Theorem A).

A-K3′ gives convergence of every observable whose value is the same under all laws satisfying
`IsDLLaw`. A-K4 says that the Dauvergne–Ortmann–Virág law is the only such law, so the identity
observable converges. -/

public section

open MeasureTheory ProbabilityTheory Filter Set CurvatureVariance FPPLattice FPPCurvature
open scoped ENNReal NNReal Topology

namespace FPPFluctuations.Landscape.Provider

open KPZDirectedLandscape KPZIdentification PathLaws.DL.Draft

theorem lattice_tendsto_dovFieldLaw (F : Measure ℝ≥0)
    [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (huse₀ : minWeight F = 0 → F {0} < 1 / 2)
    (huse : 0 < minWeight F → F {minWeight F} < ENNReal.ofReal orientedCriticalProb)
    (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (g : PtNorm 1) (hg : IsTimeConstant P g)
    (Λ : ProbabilityMeasure C(DirectedLandscapeDomain, ℝ)) (hΛ : IsDirectedLandscapeLaw Λ) :
    ∃ hgC₂ : ContDiff ℝ 2 (slopeCost g),
      let chart : SmoothSlopeCost := ⟨g, hgC₂⟩
      ∃ (ζ : ProbeExponent) (σ : Slope → ℝ) (hσ : is_sigma P chart ζ σ)
        (hg₂ : ∀ θ : Slope, 0 < slopeCurvature chart θ),
        let units := fun θ : Slope => latticeUnits chart σ θ (hσ.2.1 θ) (hg₂ θ)
        Continuous (fun θ => (units θ).transverse) ∧
        Continuous (fun θ => (units θ).height) ∧
        ∀ θ : ℕ+ → Slope,
          Tendsto (fun n => latticeLaw P n chart (θ n) (units (θ n))) atTop
            (𝓝 (dovFieldLaw Λ)) :=
  by
  obtain ⟨hgC₂, ζ, σ, hσ, hg₂, -, ha, hb, -, hθ⟩ :=
    lattice_tight_subseq_isDLLaw_and_observables F hexp huse₀ huse P hP g hg
  refine ⟨hgC₂, ζ, σ, hσ, hg₂, ha, hb, fun θ => ?_⟩
  have hDL : IsDLLaw (dovFieldLaw Λ) := (isDLLaw_iff_eq_dovFieldLaw Λ hΛ _).2 rfl
  obtain ⟨-, -, hobs⟩ := hθ θ
  obtain ⟨-, -, hinv⟩ := hobs (dovFieldLaw Λ) hDL
  exact hinv FieldLaw id (fun _ _ => continuousAt_id)
    (fun ν hν => (isDLLaw_iff_eq_dovFieldLaw Λ hΛ ν).1 hν)

end FPPFluctuations.Landscape.Provider

end
