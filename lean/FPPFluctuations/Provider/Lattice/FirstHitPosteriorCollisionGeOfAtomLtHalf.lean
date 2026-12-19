module

public import Mathlib.Algebra.Order.Round
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Convex.Strict
public import CurvatureVariance.Statements.Lattice.PassageTime
public import CurvatureVariance.Statements.Space.Point
public import CurvatureVariance.Statements.TimeConstant.IsTimeConstant
public import CurvatureVariance.Statements.Weights.IsIIDWeights
public import FPPFluctuations.Frozen.Lattice.Defs.MinWeight
public import FPPFluctuations.Frozen.Lattice.Defs.Vtx
public import FPPFluctuations.Frozen.Lattice.Defs.ScaleR
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import FPPFluctuations.Lattice.RegCollision.Finishing
import FPPFluctuations.Lattice.RegPaths
import FPPFluctuations.Lattice.StrictCmp.HighEdges

/-! Provider for
`FPPLattice.firstHitPosterior_collision_ge_of_atom_lt_half`
(regularity.tex:117-137; D-30). -/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology BigOperators

namespace FPPLattice.Provider

open CurvatureVariance

theorem firstHitPosterior_collision_ge_of_atom_lt_half (F : Measure ℝ≥0)
    [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (hatom : F {minWeight F} < 1 / 2) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ) :
    ∃ θ c : ℝ, 0 < θ ∧ 0 < c ∧ ∃ N : ℕ, ∀ t : ℝ, |t| ≤ 1 → ∀ n : ℕ, N ≤ n →
      (∃ γ : Config 1 → (latticeGraph 1).Walk 0 (vtx n (round ((n : ℝ) * t))),
        (∀ p, MeasurableSet {ω | γ ω = p}) ∧
        ∀ᵐ ω ∂P, (γ ω).IsPath ∧
          walkCost ω (γ ω) = passageTime ω 0 (vtx n (round ((n : ℝ) * t)))) ∧
      ∀ γ : Config 1 → (latticeGraph 1).Walk 0 (vtx n (round ((n : ℝ) * t))),
        (∀ p, MeasurableSet {ω | γ ω = p}) →
        (∀ᵐ ω ∂P, (γ ω).IsPath ∧
          walkCost ω (γ ω) = passageTime ω 0 (vtx n (round ((n : ℝ) * t)))) →
        c * (n : ℝ) ^ θ / scaleR μ n t ^ 2 ≤
          (∑ i ∈ Finset.Icc (((n : ℤ) + 2) / 3) (2 * (n : ℤ) / 3), ∑' y : ℤ,
            ∫ ω, (P[({ω' | (γ ω').support.find? (fun x => x.1 == i) = some (vtx i y)} :
                  Set (Config 1)).indicator (fun _ => (1 : ℝ)) |
                ⨆ e : {e : Edge 1 // ∀ x ∈ (e : Sym2 (Vertex 1)), x.1 ≤ i},
                  MeasurableSpace.comap (fun ω' : Config 1 => ω' e.1) inferInstance] ω) ^ 2 ∂P) /
            (Finset.Icc (((n : ℤ) + 2) / 3) (2 * (n : ℤ) / 3)).card :=
  by
    obtain ⟨θ, c, hθ, hc, N, -, h⟩ :=
      exists_reg_collision_of_atom_lt_half F hexp hatom P hP μ hμ
    refine ⟨θ, c, hθ, hc, N, fun t ht n hn => ⟨?_, fun γ hγ hopt => h t ht n hn γ hγ hopt⟩⟩
    exact exists_reg_measurable_geodesic_of_atom_lt_half F hexp
      (zero_atom_lt_bondCriticalProb_of_minWeight hatom) P hP 0 _

end FPPLattice.Provider

end
