module

public import FPPFluctuations.Curvature.Found.Useful.Defs
public import FPPFluctuations.Frozen.Landscape.Defs.IsSigma
public import FPPFluctuations.Frozen.Landscape.Defs.LatticeLaw
public import FPPFluctuations.Frozen.Landscape.Defs.LatticeUnitsFormula
public import FPPFluctuations.Frozen.Landscape.Defs.HolderNorm
public import KPZDirectedLandscape.Frozen.Defs.FieldAt
public import CurvatureVariance.Statements.Weights.IsIIDWeights
public import CurvatureVariance.Statements.TimeConstant.IsTimeConstant
import FPPFluctuations.Landscape.Main.Lattice.Interp.Moments
import FPPFluctuations.Landscape.Main.Lattice.Regular.Regularity

/-! Polynomially weighted spatial Hölder regularity of lattice weak limits (ls:928). -/

public section

namespace FPPFluctuations.Landscape.Lattice

open KPZDirectedLandscape
open MeasureTheory ProbabilityTheory Filter Set CurvatureVariance FPPLattice FPPCurvature
open scoped ENNReal NNReal Topology

/-- Each lattice weak limit has a weighted spatial Hölder bound uniform on compact
positive time intervals. -/
theorem km4_limit_regular
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (g : SmoothSlopeCost) (ζ : ProbeExponent) (σ : Slope → ℝ)
    (hσ : is_sigma P g ζ σ) (hg₂ : ∀ θ : Slope, 0 < slopeCurvature g θ)
    (θ : ℕ+ → Slope) (μ : FieldLaw) (subseq : ℕ+ → ℕ+)
    (_hU : UsefulLaw F) (_hP : IsIIDWeights P F)
    (_hg : IsTimeConstant P g.1) (_hs : StrictMono subseq)
    (_hl : Tendsto (fun j => let v := θ (subseq j)
      latticeLaw P (subseq j) g v (latticeUnits g σ v (hσ.2.1 v) (hg₂ v))) atTop (𝓝 μ)) :
    ∃ γ m : ℝ, 0 < γ ∧ γ < 1 ∧ ∀ (x δ T : ℝ), 0 < δ → δ < T →
    ∀ᵐ K ∂(μ : Measure Field), ∃ A : ℝ, 0 ≤ A ∧
      ∀ (t : ℝ) (ht : 0 < t), δ ≤ t → t ≤ T → ∀ k : ℤ,
        holderNorm γ k (fieldAt K 0 t ht x) ≤ ENNReal.ofReal (A * (1 + |(k : ℝ)|) ^ m) :=
  km4_limit_regular_of_inputs km4_field_moment_bound F P g ζ σ hσ hg₂ θ μ subseq
    _hU _hP _hg _hs _hl

end FPPFluctuations.Landscape.Lattice

end
