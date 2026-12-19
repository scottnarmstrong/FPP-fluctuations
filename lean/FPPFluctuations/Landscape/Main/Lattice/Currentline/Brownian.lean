module

public import FPPFluctuations.Landscape.Main.Lattice.Bpath.Convergence

/-! The Brownian limit of the anchored flat profiles as a named proposition
(Corollary BM, ls:875–889, used at ls:1031). -/

public section

open MeasureTheory ProbabilityTheory Filter Set CurvatureVariance FPPLattice FPPCurvature
open scoped ENNReal NNReal Topology

namespace FPPFluctuations.Landscape.Lattice

open KPZDirectedLandscape

/-- The conclusion of `km4_flat_paths_tendsto` after its constant `0 < c₀`: along admissible layer
counts and tilts within `c₀ n^{-20/3}` of the slope tilt, the physically rescaled anchored flat
profiles converge in law to variance-two Brownian motion. -/
@[expose] def Km4FlatBrownian (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (g : SmoothSlopeCost) (ζ : ProbeExponent) (σ : Slope → ℝ) (hσ : is_sigma P g ζ σ)
    (c₀ : ℝ) : Prop :=
  ∀ (hg₂ : ∀ θ : Slope, 0 < slopeCurvature g θ),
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
        Tendsto laws atTop (𝓝 (Brownian.brownianLaw 2 0))

/-- The anchored flat profiles converge to variance-two Brownian motion. -/
theorem km4_flat_brownian (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (hU : UsefulLaw F) (hP : IsIIDWeights P F)
    (g : SmoothSlopeCost) (hg : IsTimeConstant P g.1) :
    ∃ (ζ : ProbeExponent) (σ : Slope → ℝ) (hσ : is_sigma P g ζ σ) (c₀ : ℝ),
      0 < c₀ ∧ Km4FlatBrownian P g ζ σ hσ c₀ :=
  km4_flat_paths_tendsto F P hU hP g hg

end FPPFluctuations.Landscape.Lattice
