module
-- FROZEN_ANCHOR_PREFIX_BEGIN

import FPPFluctuations.Provider.Landscape.TiltedStripProfileTendstoBrownian
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Data.PNat.Basic
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import CurvatureVariance.Statements.Lattice.Config
public import CurvatureVariance.Statements.Space.PtNorm
public import CurvatureVariance.Statements.Weights.IsIIDWeights
public import CurvatureVariance.Statements.TimeConstant.IsTimeConstant
public import FPPFluctuations.Frozen.Landscape.Defs.Slope
public import FPPFluctuations.Frozen.Landscape.Defs.SmoothSlopeCost
public import FPPFluctuations.Frozen.Landscape.Defs.ProbeExponent
public import FPPFluctuations.Frozen.Landscape.Defs.IsSigma
public import FPPFluctuations.Frozen.Landscape.Defs.SlopeTilt
public import FPPFluctuations.Frozen.Landscape.Defs.SlopeCurvature
public import FPPFluctuations.Frozen.Landscape.Defs.LatticeUnitsFormula
public import FPPFluctuations.Frozen.Landscape.Defs.IsTwoSidedWienerVar2
public import FPPFluctuations.Frozen.Landscape.Defs.HasTiltedStripMinimum
public import FPPFluctuations.Frozen.Lattice.Defs.SlopeCost
public import FPPFluctuations.Frozen.Lattice.Defs.MinWeight
public import FPPFluctuations.Frozen.Curvature.Defs.OrientedCriticalProb
public import FPPFluctuations.Frozen.Landscape.Defs.IsNearestTwentiethBase
public import FPPFluctuations.Frozen.Landscape.Defs.IsAdmissibleStripLength
public import FPPFluctuations.Frozen.Landscape.Defs.TiltedStripRow

/-! Landscape campaign frozen theorem (D-33). -/

public section

open MeasureTheory ProbabilityTheory Filter Set CurvatureVariance FPPLattice FPPCurvature
open scoped ENNReal NNReal Topology

universe u

namespace FPPFluctuations.Landscape

/-- **Corollary BM, `eq:functional`** (landscape.tex lines 875–889). Same hypotheses and the same
units formula (`latticeUnits` from `is_sigma`) as the other lattice roots, in a separate
existential. `B` is two-sided Brownian motion of variance two, pinned at zero; `c₀` and `ζ` are
the constants of `eq:lengths` and `eq:Brownian`, fixed before the slopes, tilts, lengths and
origins. `(k n) ^ 20` is the twentieth power nearest to `n`; convergence is in law in `C(ℝ, ℝ)`
(compact-open = `C_loc`).
* For all large `n` every profile `F_{N,q}` has finite attained minima at all integers, a.s.
* Convergence along every choice `N = N_n` of admissible lengths.
* Convergence when `N_n` is random, admissible a.s. and independent of the weights. -/
theorem tilted_strip_profile_tendsto_brownian (F : Measure ℝ≥0)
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
        ∃ (c₀ : ℝ) (B : ProbabilityMeasure C(ℝ, ℝ)), 0 < c₀ ∧ isTwoSidedWienerVar2 B ∧
          ∀ (θ : ℕ+ → Slope) (k : ℕ+ → ℕ+), (∀ n, IsNearestTwentiethBase n (k n)) →
          ∀ (q : ℕ+ → ℝ) (j₀ : ℕ+ → ℤ),
            (∀ᶠ n in atTop, |q n - slopeTilt chart (θ n)| ≤
              c₀ * (((k n : ℕ) : ℝ) ^ 20) ^ (-(1 : ℝ) / 3)) →
            let Pw : ProbabilityMeasure (Config 1) := ⟨P, inferInstance⟩
            let X := fun (n N : ℕ+) => tiltedStripRow n N (q n) (j₀ n) (units (θ n))
            (∀ᶠ n in atTop, ∀ N : ℕ+, ∀ᵐ w ∂P, ∀ i : ℤ,
              has_tilted_strip_minimum N (q n) i w) ∧
            (∀ N : ℕ+ → ℕ+, (∀ᶠ n in atTop, IsAdmissibleStripLength ζ (k n) (N n)) →
              Tendsto (fun n => Pw.map (X n (N n))) atTop (𝓝 B)) ∧
            ∀ (Ω : Type u) [MeasurableSpace Ω] (Q : ProbabilityMeasure Ω)
              (W : Ω → Config 1) (N : ℕ+ → Ω → ℕ+),
              HasLaw W P (Q : Measure Ω) →
              (∀ n, Measurable fun ω => (N n ω : ℕ)) →
              (∀ n, IndepFun W (fun ω => (N n ω : ℕ)) (Q : Measure Ω)) →
              (∀ᶠ n in atTop, ∀ᵐ ω ∂(Q : Measure Ω),
                IsAdmissibleStripLength ζ (k n) (N n ω)) →
              Tendsto (fun n => Q.map fun ω => X n (N n ω) (W ω)) atTop (𝓝 B) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact FPPFluctuations.Landscape.Provider.tilted_strip_profile_tendsto_brownian F hexp huse₀ huse P hP g hg
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end FPPFluctuations.Landscape

end
-- FROZEN_ANCHOR_SUFFIX_END
