module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace
public import Mathlib.Data.PNat.Basic
public import CurvatureVariance.Statements.Lattice.Config
public import CurvatureVariance.Statements.Space.PtNorm
public import CurvatureVariance.Statements.Weights.IsIIDWeights
public import CurvatureVariance.Statements.TimeConstant.IsTimeConstant
public import KPZIdentification.Frozen.Defs.DovFieldLaw
public import PathLaws.Frozen.DL.Headline.IsDirectedLandscapeLaw
public import FPPFluctuations.Frozen.Landscape.Defs.LatticeField
public import FPPFluctuations.Frozen.Landscape.Defs.ProbeExponent
public import FPPFluctuations.Frozen.Landscape.Defs.IsSigma
public import FPPFluctuations.Frozen.Landscape.Defs.SlopeCurvature
public import FPPFluctuations.Frozen.Landscape.Defs.LatticeUnitsFormula
public import FPPFluctuations.Frozen.Lattice.Defs.SlopeCost
public import FPPFluctuations.Frozen.Lattice.Defs.MinWeight
public import FPPFluctuations.Frozen.Curvature.Defs.OrientedCriticalProb
public import FPPFluctuations.Frozen.Landscape.Defs.InstLocallyCompactSpaceR4up
public import FPPFluctuations.Frozen.Landscape.Defs.ShearField
import FPPFluctuations.Frozen.Landscape.Roots.LatticeTendstoDovFieldLaw
import FPPFluctuations.Landscape.Angles.Bounded
import FPPFluctuations.Landscape.Angles.Divergent
import KPZIdentification.Frozen.Roots.IsDLLawIffEqDovFieldLaw

/-! Corollary 10.3 (landscape.tex lines 1134–1147, proof lines 1174–1184): two slope charts of
one environment converge jointly to a landscape and its shear, or to independent landscapes. -/

public section

open MeasureTheory ProbabilityTheory Filter Set CurvatureVariance FPPLattice FPPCurvature
open scoped ENNReal NNReal Topology

namespace FPPFluctuations.Landscape.Angles

open KPZDirectedLandscape KPZIdentification PathLaws.DL.Draft

/-- **cor:angles** (landscape.tex lines 1134–1147). Two slope sequences, the same edge
weights. With `c_n = n^{1/3}(θ'_n - θ_n)/a_{θ_n}`: if `c_n → c` the pair of fields converges
jointly to `(𝓛, 𝓛_c)`; if `|c_n| → ∞` it converges to two independent landscapes. -/
theorem lattice_two_slopes_tendsto (F : Measure ℝ≥0)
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
        ∀ θ θ' : ℕ+ → Slope,
          let c := fun n : ℕ+ =>
            ((n : ℕ) : ℝ) ^ ((1 : ℝ) / 3) * ((θ' n : ℝ) - θ n) / (units (θ n)).transverse
          let pairLaw := fun n : ℕ+ =>
            ProbabilityMeasure.map (⟨P, inferInstance⟩ : ProbabilityMeasure (Config 1))
              (fun w => (latticeField n chart (θ n) (units (θ n)) w,
                latticeField n chart (θ' n) (units (θ' n)) w))
          (∀ c₀ : ℝ, Tendsto c atTop (𝓝 c₀) →
            Tendsto pairLaw atTop
              (𝓝 ((dovFieldLaw Λ).map (fun K => (K, shearField c₀ K))))) ∧
          (Tendsto (fun n => |c n|) atTop atTop →
            Tendsto pairLaw atTop (𝓝 ((dovFieldLaw Λ).prod (dovFieldLaw Λ)))) := by
  obtain ⟨hgC₂, ζ, σ, hσ, hg₂, -, -, hlim⟩ :=
    lattice_tendsto_dovFieldLaw F hexp huse₀ huse P hP g hg Λ hΛ
  have hU : UsefulLaw F := .mk' hexp huse₀ huse
  have hDL : IsDLLaw (dovFieldLaw Λ) := (isDLLaw_iff_eq_dovFieldLaw Λ hΛ _).2 rfl
  refine ⟨hgC₂, ζ, σ, hσ, hg₂, fun θ θ' => ⟨fun c₀ hc => ?_, fun hc => ?_⟩⟩
  · exact angles_pair_bounded F P ⟨g, hgC₂⟩ ζ σ hσ hg₂ hU hP hg θ θ' (dovFieldLaw Λ) (hlim θ) hc
  · exact angles_pair_divergent F P ⟨g, hgC₂⟩ ζ σ hσ hg₂ hU hP hg θ θ' (dovFieldLaw Λ)
      hDL.2.1 (hlim θ) (hlim θ') hc

end FPPFluctuations.Landscape.Angles

end
