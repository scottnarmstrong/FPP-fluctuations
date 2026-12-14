module

public import Mathlib.MeasureTheory.Measure.Tight
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace
public import Mathlib.Data.PNat.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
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
import FPPFluctuations.Landscape.Main.Profiles.Disjoint.ProfileLaw
import FPPFluctuations.Landscape.Main.Profiles.Observe.TightSequence
import FPPFluctuations.Landscape.Main.Profiles.SameStart.JointLaw
import FPPFluctuations.Landscape.Main.Profiles.Single.Slices
import KPZDirectedLandscape.FieldProbability.Weak.Polish
import KPZDirectedLandscape.FieldProbability.Weak.Sequence
import Mathlib.Order.Filter.AtTopBot.Map
import Mathlib.Topology.Compactness.LocallyCompact
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.Order.Lattice

/-! Assembly of the characterization-form lattice limit and its observable convergence
(landscape.tex lines 123–154, 225–229, and 1081–1083). -/

public section

open MeasureTheory ProbabilityTheory Filter Set CurvatureVariance FPPLattice FPPCurvature
open scoped ENNReal NNReal Topology

universe u

namespace FPPFluctuations.Landscape.Provider

open KPZDirectedLandscape KPZDirectedLandscape.FieldProbability
open FPPFluctuations.Landscape.Profiles

private theorem assemble_exists_subseq (laws : ℕ+ → FieldLaw)
    (htight : IsTightMeasureSet (range fun n => (laws n : Measure Field))) :
    ∃ (μ : FieldLaw) (subseq : ℕ+ → ℕ+), StrictMono subseq ∧
      Tendsto (laws ∘ subseq) atTop (𝓝 μ) := by
  have hopen : IsOpen {z : ℝ × ℝ × ℝ × ℝ | z.2.1 < z.2.2.2} :=
    isOpen_lt (continuous_fst.comp continuous_snd)
      (continuous_snd.comp (continuous_snd.comp continuous_snd))
  let : LocallyCompactSpace R4up := hopen.locallyCompactSpace
  let : PolishSpace Field := polishSpace_continuousMap_real R4up
  let e := OrderIso.pnatIsoNat
  have htightNat : IsTightMeasureSet (range fun n => ((laws ∘ e.symm) n : Measure Field)) :=
    htight.subset (range_comp_subset_range e.symm (fun n => (laws n : Measure Field)))
  obtain ⟨μ, k, hk, hlim⟩ := exists_subseq_tendsto_of_tight (laws ∘ e.symm) htightNat
  exact ⟨μ, e.symm ∘ k ∘ e, e.symm.strictMono.comp (hk.comp e.strictMono),
    hlim.comp e.tendsto_atTop⟩

private theorem assemble_continuous_row (s t : ℝ) (hst : s < t) (x : ℝ) :
    Continuous (fieldRow s t hst x) :=
  ContinuousMap.continuous_precomp _

private theorem assemble_continuous_column (s t : ℝ) (hst : s < t) (y : ℝ) :
    Continuous (fieldColumn s t hst y) :=
  ContinuousMap.continuous_precomp _

private theorem assemble_continuous_profile (h : FiniteWedge) (s t : ℝ) (hst : s < t) :
    Continuous (evolveWedgeProfile h s t hst) := by
  apply ContinuousMap.continuous_of_continuous_uncurry _
  change Continuous (fun p : Field × ℝ => evolveWedge p.1 h s t hst p.2)
  unfold evolveWedge
  refine Continuous.finset_sup'_apply _ fun x _ => continuous_const.add ?_
  exact ((assemble_continuous_row s t hst x).comp continuous_fst).eval continuous_snd

private theorem assemble_map_profiles_eq (μ ν : FieldLaw) (hμ : IsDLLaw μ) (hν : IsDLLaw ν)
    (k : ℕ) (s t : Fin k → ℝ) (hst : ∀ i, s i < t i) (h : Fin k → FiniteWedge)
    (hpattern :
      (∃ (s₀ : ℝ) (h₀ : FiniteWedge), (∀ i, s i = s₀ ∧ h i = h₀) ∧ StrictMono t) ∨
        Pairwise (fun i j => Disjoint (Icc (s i) (t i)) (Icc (s j) (t j)))) :
    let profiles := fun (K : Field) i => evolveWedgeProfile (h i) (s i) (t i) (hst i) K
    μ.map profiles = ν.map profiles := by
  rcases hpattern with ⟨s₀, h₀, hcommon, ht⟩ | hdisjoint
  · have hs : s = fun _ => s₀ := funext fun i => (hcommon i).1
    have hh : h = fun _ => h₀ := funext fun i => (hcommon i).2
    subst s
    subst h
    exact map_same_start_wedge_profiles_eq_of_isDLLaw μ ν hμ hν k s₀ t hst ht h₀
  · exact map_disjoint_wedge_profiles_eq_of_isDLLaw μ ν hμ hν k s t hst h hdisjoint

private theorem assemble_tendsto_map {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [BorelSpace X] (laws : ℕ+ → FieldLaw)
    (htight : IsTightMeasureSet (range fun n => (laws n : Measure Field)))
    (hcluster : ∀ (ν : FieldLaw) (subseq : ℕ+ → ℕ+), StrictMono subseq →
      Tendsto (laws ∘ subseq) atTop (𝓝 ν) → IsDLLaw ν)
    (μ : FieldLaw) (hμ : IsDLLaw μ) {f : Field → X} (hf : Continuous f)
    (hconst : ∀ ν : FieldLaw, IsDLLaw ν → ν.map f = μ.map f) :
    Tendsto (fun n => (laws n).map f) atTop (𝓝 (μ.map f)) :=
  tendsto_observe_of_tight_of_subseq_mem laws htight {ν | IsDLLaw ν} hcluster μ hμ
    (ProbabilityMeasure X) (fun ν => ν.map f)
    (fun _ _ => (ProbabilityMeasure.continuous_map hf).continuousAt) hconst

/-- Assemble the exact observable characterization from the lattice criterion and
its continuum identification. -/
theorem lattice_tight_subseq_isDLLaw_and_observables_of_inputs
    (h_lattice_tight_and_subseq_criterion :
      ∀ (F : Measure ℝ≥0)
        [IsProbabilityMeasure F]
        (_hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
        (_huse₀ : minWeight F = 0 → F {0} < 1 / 2)
        (_huse : 0 < minWeight F → F {minWeight F} < ENNReal.ofReal orientedCriticalProb)
        (P : Measure (Config 1)) [IsProbabilityMeasure P]
        (_hP : IsIIDWeights P F) (g : PtNorm 1) (_hg : IsTimeConstant P g),
        ∃ hgC₂ : ContDiff ℝ 2 (slopeCost g),
          let chart : SmoothSlopeCost := ⟨g, hgC₂⟩
          ∃ (ζ : ProbeExponent) (σ : Slope → ℝ) (hσ : is_sigma P chart ζ σ)
            (hg₂ : ∀ θ : Slope, 0 < slopeCurvature chart θ),
            let units := fun θ : Slope => latticeUnits chart σ θ (hσ.2.1 θ) (hg₂ θ)
            Continuous (slopeCurvature chart) ∧
            Continuous (fun θ => (units θ).transverse) ∧
            Continuous (fun θ => (units θ).height) ∧
            ∀ θ : ℕ+ → Slope,
              let laws := fun n => latticeLaw P n chart (θ n) (units (θ n))
              IsTightMeasureSet (range fun n => (laws n : Measure Field)) ∧
              ∀ (μ : FieldLaw) (subseq : ℕ+ → ℕ+), StrictMono subseq →
                Tendsto (laws ∘ subseq) atTop (𝓝 μ) → continuum_criterion μ)
    (h_isDLLaw_of_continuum_criterion : ∀ (μ : FieldLaw), continuum_criterion μ → IsDLLaw μ)
    (F : Measure ℝ≥0)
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
              Tendsto (observe ∘ laws) atTop (𝓝 (observe μ)) := by
  obtain ⟨hgC₂, ζ, σ, hσ, hg₂, hcurvature, htransverse, hheight, hcriteria⟩ :=
    h_lattice_tight_and_subseq_criterion F hexp huse₀ huse P hP g hg
  refine ⟨hgC₂, ζ, σ, hσ, hg₂, hcurvature, htransverse, hheight, ?_, ?_⟩
  · let zeroSlope : Slope := ⟨0, neg_nonpos.mpr zero_le_one, zero_le_one⟩
    obtain ⟨htight, hcriterion⟩ := hcriteria (fun _ => zeroSlope)
    obtain ⟨μ, subseq, hmono, hlim⟩ := assemble_exists_subseq _ htight
    exact ⟨μ, h_isDLLaw_of_continuum_criterion μ (hcriterion μ subseq hmono hlim)⟩
  · intro θ laws
    obtain ⟨htight, hcriterion⟩ := hcriteria θ
    have hcluster (ν : FieldLaw) (subseq : ℕ+ → ℕ+) (hmono : StrictMono subseq)
        (hlim : Tendsto (laws ∘ subseq) atTop (𝓝 ν)) : IsDLLaw ν :=
      h_isDLLaw_of_continuum_criterion ν (hcriterion ν subseq hmono hlim)
    refine ⟨htight, fun ν subseq hmono hlim =>
      ⟨hcriterion ν subseq hmono hlim, hcluster ν subseq hmono hlim⟩, ?_⟩
    intro μ hμ
    refine ⟨?_, ?_, ?_⟩
    · intro k s t hst h hpattern profiles
      have hp : Continuous profiles :=
        continuous_pi fun i => assemble_continuous_profile (h i) (s i) (t i) (hst i)
      exact assemble_tendsto_map laws htight hcluster μ hμ hp fun ν hν =>
        assemble_map_profiles_eq ν μ hν hμ k s t hst h hpattern
    · intro s t hst x y
      have hpoint : Continuous (fieldAt · s t hst x y) :=
        continuous_eval_const (⟨(x, s, y, t), hst⟩ : R4up)
      refine ⟨assemble_tendsto_map laws htight hcluster μ hμ hpoint ?_,
        assemble_tendsto_map laws htight hcluster μ hμ (assemble_continuous_row s t hst x) ?_,
        assemble_tendsto_map laws htight hcluster μ hμ (assemble_continuous_column s t hst y) ?_⟩
      · exact fun ν hν => (map_point_row_column_eq_of_isDLLaw ν μ hν hμ s t hst x y).1
      · exact fun ν hν => (map_point_row_column_eq_of_isDLLaw ν μ hν hμ s t hst x y).2.1
      · exact fun ν hν => (map_point_row_column_eq_of_isDLLaw ν μ hν hμ s t hst x y).2.2
    · intro E _ observe hcont hconst
      exact tendsto_observe_of_tight_of_subseq_mem laws htight {ν | IsDLLaw ν}
        hcluster μ hμ E observe hcont hconst

end FPPFluctuations.Landscape.Provider
