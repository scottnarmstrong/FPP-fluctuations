module
-- FROZEN_ANCHOR_PREFIX_BEGIN

import FPPFluctuations.Provider.Landscape.LatticeTendstoDovFieldLaw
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

/-! Landscape campaign frozen theorem (D-27). -/

public section

open MeasureTheory ProbabilityTheory Filter Set CurvatureVariance FPPLattice FPPCurvature
open scoped ENNReal NNReal Topology

namespace FPPFluctuations.Landscape

open KPZDirectedLandscape KPZIdentification PathLaws.DL.Draft

/-- **Theorem A** (landscape.tex lines 123–130). Under the planar hypotheses, with the
positive continuous units of `eq:units`, for every deterministic slope sequence the
interpolated lattice field laws converge weakly, in the compact-open topology, to the
directed landscape of Dauvergne–Ortmann–Virág read on `R4up`. -/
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
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact FPPFluctuations.Landscape.Provider.lattice_tendsto_dovFieldLaw F hexp huse₀ huse P hP g hg Λ hΛ
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end FPPFluctuations.Landscape

end
-- FROZEN_ANCHOR_SUFFIX_END
