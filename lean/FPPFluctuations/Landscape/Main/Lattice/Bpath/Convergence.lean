module

public import FPPFluctuations.Frozen.Landscape.Defs.IsSigma
public import FPPFluctuations.Curvature.Found.Useful.Defs
public import FPPFluctuations.Frozen.Landscape.Defs.LatticeUnitsFormula
public import FPPFluctuations.Landscape.Main.Lattice.Grid.Nearest
public import FPPFluctuations.Landscape.Main.Lattice.Positivity.Grid
public import FPPFluctuations.Landscape.Main.Lattice.Profile.Paths
public import KPZDirectedLandscape.Brownian.Glue.Law
import FPPFluctuations.Landscape.Main.Lattice.Bpath.Limit
import FPPFluctuations.Landscape.Main.Lattice.Sigma.Limit

/-! Compact-open Brownian convergence of the anchored flat profiles
in physical units (Corollary BM, ls:875–889). -/

public section

open MeasureTheory ProbabilityTheory Filter Set CurvatureVariance FPPLattice FPPCurvature
open scoped ENNReal NNReal Topology

namespace FPPFluctuations.Landscape.Lattice

open KPZDirectedLandscape

/-- The physically rescaled anchored flat profiles converge to variance-two Brownian motion. -/
theorem km4_flat_paths_tendsto
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (_hU : UsefulLaw F) (_hP : IsIIDWeights P F)
    (g : SmoothSlopeCost) (_hg : IsTimeConstant P g.1) :
    ∃ (ζ : ProbeExponent) (σ : Slope → ℝ) (hσ : is_sigma P g ζ σ) (c₀ : ℝ),
      0 < c₀ ∧ ∀ (hg₂ : ∀ θ : Slope, 0 < slopeCurvature g θ),
        ∀ (θ : ℕ+ → Slope) (m : ℕ+ → ℕ+) (q : ℕ+ → ℝ)
          (j : ℕ+ → ℤ),
          (∀ᶠ n in atTop, admissibleLayers ζ (nearestPowerBase n) (m n) ∧
            |q n - slopeTilt g (θ n)| ≤
              c₀ * (((nearestPowerBase n : ℕ+) : ℕ) : ℝ) ^ (-(20 : ℝ) / 3)) →
          ∃ laws : ℕ+ → ProbabilityMeasure C(ℝ, ℝ),
            (∀ᶠ n in atTop,
              let N := layerLength (nearestPowerBase n) (m n)
              let U := latticeUnits g σ (θ n) (hσ.2.1 (θ n)) (hg₂ (θ n))
              (laws n : Measure _) = (P.comap Subtype.val).map
                (anchoredFlatPath N (q n) (j n)
                  ⟨U.transverse * ((n : ℕ) : ℝ) ^ ((2 : ℝ) / 3),
                    mul_pos U.transverse_pos (by positivity)⟩
                  ⟨U.height * ((n : ℕ) : ℝ) ^ ((1 : ℝ) / 3),
                    mul_pos U.height_pos (by positivity)⟩)) ∧
            Tendsto laws atTop (𝓝 (Brownian.brownianLaw 2 0)) :=
  km4_flat_paths_tendsto_of_inputs km4_sigma F P _hU _hP g _hg

end FPPFluctuations.Landscape.Lattice
