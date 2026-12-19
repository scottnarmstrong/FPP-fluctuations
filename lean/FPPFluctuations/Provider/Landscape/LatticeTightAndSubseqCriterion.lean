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
public import KPZDirectedLandscape.Frozen.Defs.Field
public import KPZDirectedLandscape.Frozen.Defs.FieldLaw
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
import FPPFluctuations.Curvature.Found.Useful.Defs
import FPPFluctuations.Landscape.Main.Lattice.Chart.Curvature
import FPPFluctuations.Landscape.Main.Lattice.Units.Equations
import FPPFluctuations.Landscape.Main.Lattice.Tight.CompactOpen
import FPPFluctuations.Landscape.Main.Lattice.Stationary.Limit
import FPPFluctuations.Landscape.Main.Lattice.Slabs.Independence
import FPPFluctuations.Landscape.Main.Lattice.Compose.Composition
import FPPFluctuations.Landscape.Main.Lattice.Geometry.Limit
import FPPFluctuations.Landscape.Main.Lattice.Tube.Criterion
import FPPFluctuations.Landscape.Main.Lattice.Currentcrit.Brownian

/-! Provider for `FPPFluctuations.Landscape.lattice_tight_and_subseq_criterion` (landscape.tex
§§7–8): the chart and units come from the curvature and unit equations, tightness from the
compact-open estimate, and the six parts of `continuum_criterion` from the subsequential-limit
theorems. The witnesses `ζ σ hσ` are those of `km4_lattice_brownian`, the only existential one. -/

public section

open MeasureTheory ProbabilityTheory Filter Set CurvatureVariance FPPLattice FPPCurvature
open scoped ENNReal NNReal Topology

namespace FPPFluctuations.Landscape.Provider

open KPZDirectedLandscape FPPFluctuations.Landscape FPPFluctuations.Landscape.Lattice

theorem lattice_tight_and_subseq_criterion (F : Measure ℝ≥0)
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
        ∀ θ : ℕ+ → Slope,
          let laws := fun n => latticeLaw P n chart (θ n) (units (θ n))
          IsTightMeasureSet (range fun n => (laws n : Measure Field)) ∧
          ∀ (μ : FieldLaw) (subseq : ℕ+ → ℕ+), StrictMono subseq →
            Tendsto (laws ∘ subseq) atTop (𝓝 μ) → continuum_criterion μ :=
  by
  have hU : UsefulLaw F := UsefulLaw.mk' hexp huse₀ huse
  obtain ⟨hC2, hcurv⟩ := km4_compact_slope_curvature F P hU hP g hg
  refine ⟨hC2, ?_⟩
  intro chart
  obtain ⟨ζ, σ, hσ, hbrown⟩ := km4_lattice_brownian F P hU hP chart hg
  obtain ⟨c, _, hc, _, hcC⟩ := hcurv 1 zero_le_one
  have hg₂ : ∀ θ : Slope, 0 < slopeCurvature chart θ := fun θ =>
    hc.trans_le (hcC θ (abs_le.mpr θ.2)).1
  refine ⟨ζ, σ, hσ, hg₂, ?_⟩
  intro units
  obtain ⟨hT, hH, -⟩ := km4_units P chart ζ σ hσ hg₂
  refine ⟨(chart.2.continuous_iteratedDeriv' 2).comp continuous_subtype_val, hT, hH, ?_⟩
  intro θ laws
  refine ⟨km4_lattice_tight F P chart ζ σ hσ hg₂ hU hP hg θ, fun μ subseq hs hl => ?_⟩
  exact ⟨km4_limit_stationary F P chart ζ σ hσ hg₂ θ μ subseq hU hP hg hs hl,
    km4_limit_slab_independent F P chart ζ σ hσ hg₂ θ μ subseq hU hP hg hs hl,
    km4_limit_composition F P chart ζ σ hσ hg₂ θ μ subseq hU hP hg hs hl,
    km4_limit_geometry F P chart ζ σ hσ hg₂ θ μ subseq hU hP hg hs hl,
    km4_limit_local F P chart ζ σ hσ hg₂ θ μ subseq hU hP hg hs hl,
    hbrown hg₂ θ μ subseq hs hl⟩

end FPPFluctuations.Landscape.Provider

end
