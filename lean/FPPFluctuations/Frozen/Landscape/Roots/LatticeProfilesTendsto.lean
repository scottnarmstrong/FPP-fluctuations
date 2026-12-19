module
-- FROZEN_ANCHOR_PREFIX_BEGIN

import FPPFluctuations.Provider.Landscape.LatticeProfilesTendsto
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
public import KPZDirectedLandscape.Frozen.Defs.FieldAt
public import FPPFluctuations.Frozen.Landscape.Defs.InstLocallyCompactSpaceIoiZero
public import FPPFluctuations.Frozen.Landscape.Defs.LatticeProfileValue
public import FPPFluctuations.Frozen.Landscape.Defs.LatticeProfile

/-! Landscape campaign frozen theorem (D-32, landscape.tex Corollary 10.1). -/

public section

open MeasureTheory ProbabilityTheory Filter Set CurvatureVariance FPPLattice FPPCurvature
open scoped ENNReal NNReal Topology

namespace FPPFluctuations.Landscape

open KPZDirectedLandscape KPZIdentification PathLaws.DL.Draft

/-- **cor:profiles** (landscape.tex lines 1088–1103). For continuous `f` with
`f(x) ≤ C(1+|x|)`, jointly with Theorem A, the lattice profiles of any finite list converge
locally uniformly in law on `ℝ × (0, ∞)` to `sup_x {f(x) + 𝓛(x,0;y,t)}`. The limit is the
unique law on `Field × (Fin k → C(ℝ × (0,∞), ℝ))` with first marginal the landscape and
second coordinates almost surely equal to the variational formula (`IsLUB`, so no junk). -/
theorem lattice_profiles_tendsto (F : Measure ℝ≥0)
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
        ∀ (k : ℕ) (f : Fin k → C(ℝ, ℝ)), (∀ i, ∃ C : ℝ, ∀ x, f i x ≤ C * (1 + |x|)) →
        ∀ θ : ℕ+ → Slope,
          ∃ ν : ProbabilityMeasure (Field × (Fin k → C(ℝ × Ioi (0 : ℝ), ℝ))),
            ν.map Prod.fst = dovFieldLaw Λ ∧
            (∀ᵐ p ∂(ν : Measure (Field × (Fin k → C(ℝ × Ioi (0 : ℝ), ℝ)))),
              ∀ (i : Fin k) (y : ℝ) (t : Ioi (0 : ℝ)),
                IsLUB (range fun x : ℝ => f i x + fieldAt p.1 0 t t.2 x y) (p.2 i (y, t))) ∧
            Tendsto (fun n => ProbabilityMeasure.map
                (⟨P, inferInstance⟩ : ProbabilityMeasure (Config 1))
                (fun w => (latticeField n chart (θ n) (units (θ n)) w,
                  fun i => latticeProfile n chart (θ n) (units (θ n)) (f i) w)))
              atTop (𝓝 ν) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact FPPFluctuations.Landscape.Provider.lattice_profiles_tendsto F hexp huse₀ huse P hP g hg Λ hΛ
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end FPPFluctuations.Landscape

end
-- FROZEN_ANCHOR_SUFFIX_END
