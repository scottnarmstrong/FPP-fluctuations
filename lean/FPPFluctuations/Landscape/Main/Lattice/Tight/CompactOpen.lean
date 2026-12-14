module

public import FPPFluctuations.Frozen.Landscape.Defs.IsSigma
public import FPPFluctuations.Frozen.Landscape.Defs.LatticeLaw
public import FPPFluctuations.Frozen.Landscape.Defs.LatticeUnitsFormula
public import FPPFluctuations.Curvature.Found.Useful.Defs
public import CurvatureVariance.Statements.Weights.IsIIDWeights
public import CurvatureVariance.Statements.TimeConstant.IsTimeConstant
public import Mathlib.MeasureTheory.Measure.Tight
import FPPFluctuations.Landscape.Main.Lattice.Interp.Moments
import FPPFluctuations.Landscape.Main.Lattice.Tight.Tightness

/-! Compact-open tightness of the lattice field laws (landscape.tex, ls:901–903 and 928). -/

public section

namespace FPPFluctuations.Landscape.Lattice

open KPZDirectedLandscape
open MeasureTheory ProbabilityTheory Filter Set CurvatureVariance FPPLattice FPPCurvature
open scoped ENNReal NNReal Topology

theorem km4_lattice_tight
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (g : SmoothSlopeCost) (ζ : ProbeExponent) (σ : Slope → ℝ)
    (hσ : is_sigma P g ζ σ) (hg₂ : ∀ θ : Slope, 0 < slopeCurvature g θ)
    (_hU : UsefulLaw F) (_hP : IsIIDWeights P F)
    (_hg : IsTimeConstant P g.1) (θ : ℕ+ → Slope) :
    let U := fun θ : Slope => latticeUnits g σ θ (hσ.2.1 θ) (hg₂ θ)
    IsTightMeasureSet (range fun n => (latticeLaw P n g (θ n) (U (θ n)) : Measure Field)) :=
  km4_lattice_tight_of_inputs km4_field_moment_bound F P g ζ σ hσ hg₂ _hU _hP _hg θ

end FPPFluctuations.Landscape.Lattice
