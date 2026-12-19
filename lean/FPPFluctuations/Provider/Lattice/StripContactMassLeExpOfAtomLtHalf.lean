module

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
import FPPFluctuations.Lattice.CorMain.Uniform

/-! Provider for
`FPPLattice.stripContactMass_le_exp_of_atom_lt_half`
(corridors.tex:83-124; D-30). -/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace FPPLattice.Provider

open CurvatureVariance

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
  by
    obtain ⟨C, hC, h⟩ := corContactMass_le_exp F hexp hatom P hP μ hμ κ ε hκ hε
    exact ⟨C, hC, fun N hN => h 0 N (by norm_num) hN⟩

end FPPLattice.Provider

end
