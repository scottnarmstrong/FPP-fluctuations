module

public import Mathlib.MeasureTheory.Measure.Tight
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace
public import Mathlib.Data.PNat.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import CurvatureVariance.Statements.Lattice.Config
public import CurvatureVariance.Statements.Space.PtNorm
public import CurvatureVariance.Statements.Weights.IsIIDWeights
public import CurvatureVariance.Statements.TimeConstant.IsTimeConstant
public import FPPFluctuations.Frozen.Landscape.Defs.ContinuumCriterion
public import KPZDirectedLandscape.Frozen.Defs.FieldRow
public import KPZDirectedLandscape.Frozen.Defs.FieldColumn
public import KPZDirectedLandscape.Frozen.Defs.EvolveWedgeProfile
public import KPZDirectedLandscape.Frozen.Defs.IsDLLaw
public import KPZDirectedLandscape.Frozen.Defs.Field
public import KPZDirectedLandscape.Frozen.Defs.FieldLaw
public import KPZDirectedLandscape.Frozen.Defs.FieldAt
public import KPZDirectedLandscape.Frozen.Defs.FiniteWedge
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
import FPPFluctuations.Frozen.Landscape.Roots.LatticeTightAndSubseqCriterion
import FPPFluctuations.Frozen.Landscape.Roots.IsDLLawOfContinuumCriterion
import FPPFluctuations.Landscape.Main.Profiles.Assemble.Provider

/-! Provider for `FPPFluctuations.Landscape.lattice_tight_subseq_isDLLaw_and_observables`
(landscape.tex lines 123–154, 225–229 and 1081–1083): the characterization-form assembly
`lattice_tight_subseq_isDLLaw_and_observables_of_inputs`, with its two inputs discharged by the
sealed roots `lattice_tight_and_subseq_criterion` (A-K1) and `isDLLaw_of_continuum_criterion`
(A-K2). -/

public section

open MeasureTheory ProbabilityTheory Filter Set CurvatureVariance FPPLattice FPPCurvature
open scoped ENNReal NNReal Topology

universe u

namespace FPPFluctuations.Landscape.Provider

open KPZDirectedLandscape FPPFluctuations.Landscape

theorem lattice_tight_subseq_isDLLaw_and_observables (F : Measure ℝ≥0)
    [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (huse₀ : minWeight F = 0 → F {0} < 1 / 2)
    (huse : 0 < minWeight F → F {minWeight F} < ENNReal.ofReal orientedCriticalProb)
    (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (g : PtNorm 1) (hg : IsTimeConstant P g) :
    ∃ hgC₂ : ContDiff ℝ 2 (slopeCost g),
      let chart : SmoothSlopeCost := ⟨g, hgC₂⟩
      ∃ (ζ : ProbeExponent) (σ : Slope → ℝ) (hσ : is_sigma P chart ζ σ)
        (hg₂ : ∀ θ : Slope, 0 < slopeCurvature chart θ),
        let units := fun θ : Slope => latticeUnits chart σ θ (hσ.2.1 θ) (hg₂ θ)
        Continuous (slopeCurvature chart) ∧
        Continuous (fun θ => (units θ).transverse) ∧
        Continuous (fun θ => (units θ).height) ∧
        (∃ μ : FieldLaw, IsDLLaw μ) ∧
        ∀ θ : ℕ+ → Slope,
          let laws := fun n => latticeLaw P n chart (θ n) (units (θ n))
          IsTightMeasureSet (range fun n => (laws n : Measure Field)) ∧
          (∀ (μ : FieldLaw) (subseq : ℕ+ → ℕ+), StrictMono subseq →
            Tendsto (laws ∘ subseq) atTop (𝓝 μ) → continuum_criterion μ ∧ IsDLLaw μ) ∧
          ∀ (μ : FieldLaw), IsDLLaw μ →
            (∀ (k : ℕ) (s t : Fin k → ℝ) (hst : ∀ i, s i < t i)
              (h : Fin k → FiniteWedge),
              ((∃ (s₀ : ℝ) (h₀ : FiniteWedge), (∀ i, s i = s₀ ∧ h i = h₀) ∧ StrictMono t) ∨
                Pairwise (fun i j => Disjoint (Icc (s i) (t i)) (Icc (s j) (t j)))) →
              let profiles := fun (K : Field) i => evolveWedgeProfile (h i) (s i) (t i) (hst i) K
              Tendsto (fun n => (laws n).map profiles) atTop (𝓝 (μ.map profiles))) ∧
            (∀ (s t : ℝ) (hst : s < t) (x y : ℝ),
              Tendsto (fun n => (laws n).map (fieldAt · s t hst x y)) atTop
                  (𝓝 (μ.map (fieldAt · s t hst x y))) ∧
              Tendsto (fun n => (laws n).map (fieldRow s t hst x)) atTop
                  (𝓝 (μ.map (fieldRow s t hst x))) ∧
              Tendsto (fun n => (laws n).map (fieldColumn s t hst y)) atTop
                  (𝓝 (μ.map (fieldColumn s t hst y)))) ∧
            ∀ (E : Type u) [TopologicalSpace E] (observe : FieldLaw → E),
              (∀ ν : FieldLaw, IsDLLaw ν → ContinuousAt observe ν) →
              (∀ ν : FieldLaw, IsDLLaw ν → observe ν = observe μ) →
              Tendsto (observe ∘ laws) atTop (𝓝 (observe μ)) :=
  lattice_tight_subseq_isDLLaw_and_observables_of_inputs
    FPPFluctuations.Landscape.lattice_tight_and_subseq_criterion
    FPPFluctuations.Landscape.isDLLaw_of_continuum_criterion F hexp huse₀ huse P hP g hg

end FPPFluctuations.Landscape.Provider

end
