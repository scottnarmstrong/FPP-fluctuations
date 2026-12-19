module
-- FROZEN_ANCHOR_PREFIX_BEGIN

import FPPFluctuations.Provider.Lattice.StripContactMassLeExpOfAtomLtHalf
public import Mathlib.Algebra.Order.Round
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Convex.Strict
public import CurvatureVariance.Statements.Lattice.PassageTime
public import CurvatureVariance.Statements.Space.Point
public import CurvatureVariance.Statements.TimeConstant.IsTimeConstant
public import CurvatureVariance.Statements.Weights.IsIIDWeights
public import FPPFluctuations.Frozen.Lattice.Defs.MinWeight
public import FPPFluctuations.Frozen.Lattice.Defs.CorOrderedOffers
public import FPPFluctuations.Frozen.Lattice.Defs.CorVertical
public import FPPFluctuations.Frozen.Lattice.Defs.CorContactMass

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace FPPLattice

open CurvatureVariance

/-- **corridors.tex Theorem main (l.118–124; setup l.83–116)** — in the D regime (D-16(1); (U) of corridors.tex
holds for every law with an exponential moment and `ν({τ_*}) < 1/2`). In the strip
`Σ_N = [0,N] × ℝ` (`N ≥ 2`, vertical face edges omitted; `corTime 0 0 N`), with starting offers
`G`, `H + c` on a finite integer interval (Lipschitz constants `≤ μ(e₂) − κ`, `G − H` strictly
increasing), or two single starts with the first strictly below the second, and a terminal cost
`f` with Lipschitz constant `≤ μ(e₂) − κ`: for every `ε > 0` the contact mass
`J(h) = ∫_ℝ Σ_p P(E_p(h,c)) dc` satisfies `J(h) ≤ C_ε e^{εh}` (`h ≥ 1`), uniformly in `N`, the
interval and the offers. -/
theorem stripContactMass_le_exp_of_atom_lt_half (F : Measure ℝ≥0)
    [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (hatom : F {minWeight F} < 1 / 2) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ)
    (κ ε : ℝ) (hκ : 0 < κ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℤ, 2 ≤ N →
      ∀ (S T : Finset ℤ) (G H f : ℤ → ℝ),
        corOrderedOffers S T G H (corVertical μ 0 - κ) →
        (∀ x y : ℤ, |f x - f y| ≤ (corVertical μ 0 - κ) * |(x : ℝ) - y|) →
        ∀ h : ℝ, 1 ≤ h →
          corContactMass P 0 N S T G H f h ≤ ENNReal.ofReal (C * Real.exp (ε * h)) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact FPPLattice.Provider.stripContactMass_le_exp_of_atom_lt_half F hexp hatom P hP μ hμ κ ε hκ hε
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end FPPLattice

end
-- FROZEN_ANCHOR_SUFFIX_END
