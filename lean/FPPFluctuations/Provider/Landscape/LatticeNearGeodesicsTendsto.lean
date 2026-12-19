module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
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
public import FPPFluctuations.Frozen.Landscape.Defs.LatticeCoordinates
public import FPPFluctuations.Frozen.Landscape.Defs.InstMeasurableSpaceNonemptyCompactsPlane
public import FPPFluctuations.Frozen.Landscape.Defs.InstBorelSpaceNonemptyCompactsPlane
public import FPPFluctuations.Frozen.Landscape.Defs.IsNearGeodesic
public import FPPFluctuations.Frozen.Landscape.Defs.NearGeodesicSet
public import FPPFluctuations.Frozen.Landscape.Defs.WalkColumnTrace
public import FPPFluctuations.Frozen.Landscape.Defs.IsUniqueGeodesic
import FPPFluctuations.Landscape.NearGeodesics.Main
import KPZIdentification.Geodesics.Main

/-! Provider for `FPPFluctuations.Landscape.lattice_nearGeodesics_tendsto`
(Corollary 10.2, landscape.tex lines 1105–1132; D-32). The almost sure existence and uniqueness of
the landscape geodesic comes from `KPZIdentification.Geodesics.ae_exists_unique_geodesic`. -/

public section

open MeasureTheory ProbabilityTheory Filter Set CurvatureVariance FPPLattice FPPCurvature
open scoped ENNReal NNReal Topology

namespace FPPFluctuations.Landscape.Provider

open KPZDirectedLandscape KPZIdentification PathLaws.DL.Draft TopologicalSpace

theorem lattice_nearGeodesics_tendsto (F : Measure ℝ≥0)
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
        ∀ (θ : ℕ+ → Slope) (k : ℕ) (x s y t : Fin k → ℝ) (hst : ∀ i, s i < t i)
          (u v : Fin k → ℕ+ → Vertex 1) (ε : ℕ+ → ℝ),
          (∀ i, Tendsto (fun n => latticeCoordinates n (θ n) (units (θ n)) (u i n)) atTop
            (𝓝 (x i, s i))) →
          (∀ i, Tendsto (fun n => latticeCoordinates n (θ n) (units (θ n)) (v i n)) atTop
            (𝓝 (y i, t i))) →
          (∀ n, 0 ≤ ε n) → Tendsto ε atTop (𝓝 0) →
          let Pw : ProbabilityMeasure (Config 1) := ⟨P, inferInstance⟩
          (∃ ν : ProbabilityMeasure (Field × (Fin k → NonemptyCompacts (ℝ × ℝ))),
            ν.map Prod.fst = dovFieldLaw Λ ∧
            (∀ᵐ q ∂(ν : Measure (Field × (Fin k → NonemptyCompacts (ℝ × ℝ)))), ∀ i,
              ∃ π : ℝ → ℝ, IsUniqueGeodesic q.1 (x i) (s i) (y i) (t i) (hst i) π ∧
                ((q.2 i : Set (ℝ × ℝ)) = (fun r => (π r, r)) '' Icc (s i) (t i))) ∧
            Tendsto (fun n => Pw.map (fun w =>
                (latticeField n chart (θ n) (units (θ n)) w,
                  fun i => nearGeodesicSet n (θ n) (units (θ n)) w (u i n) (v i n) (ε n))))
              atTop (𝓝 ν)) ∧
          ∀ sel : ∀ (n : ℕ+) (i : Fin k), Config 1 → (latticeGraph 1).Walk (u i n) (v i n),
            (∀ n i (p : (latticeGraph 1).Walk (u i n) (v i n)),
              MeasurableSet {w | sel n i w = p}) →
            (∀ n i, ∀ᵐ w ∂P, IsNearGeodesic n (units (θ n)) w (ε n) (sel n i w)) →
            ∃ ν : ProbabilityMeasure (Field × ((i : Fin k) → C(Icc (s i) (t i), ℝ))),
              ν.map Prod.fst = dovFieldLaw Λ ∧
              (∀ᵐ q ∂(ν : Measure (Field × ((i : Fin k) → C(Icc (s i) (t i), ℝ)))), ∀ i,
                ∃ π : ℝ → ℝ, IsUniqueGeodesic q.1 (x i) (s i) (y i) (t i) (hst i) π ∧
                  ∀ r : Icc (s i) (t i), q.2 i r = π r) ∧
              Tendsto (fun n => Pw.map (fun w =>
                  (latticeField n chart (θ n) (units (θ n)) w,
                    fun i => walkColumnTrace n (θ n) (units (θ n)) (sel n i w) (s i) (t i))))
                atTop (𝓝 ν) :=
  lattice_nearGeodesics_tendsto_of_geodesicFacts F hexp huse₀ huse P hP g hg Λ hΛ
    fun x _ y _ hst => Geodesics.ae_exists_unique_geodesic hΛ x y hst

end FPPFluctuations.Landscape.Provider

end
