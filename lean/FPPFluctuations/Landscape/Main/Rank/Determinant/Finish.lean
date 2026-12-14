module

public import FPPFluctuations.Frozen.Landscape.Defs.ContinuumCriterion
public import FPPFluctuations.Landscape.Main.Rank.Step.Filtration
public import FPPFluctuations.Landscape.Main.Rank.Step.TestIdentities
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.Probability.Martingale.Basic
import FPPFluctuations.Landscape.Main.Rank.Bracket.Finish
import FPPFluctuations.Landscape.Main.Rank.Determinant.Martingale

/-! The continuous determinant martingale with the source discount (ls:600–619). -/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace FPPFluctuations.Landscape.Rank

open KPZDirectedLandscape

/-- The determinant of the simultaneous wedge-test versions is a continuous martingale
with finite maximum moments and the all-times discount identity. -/
theorem rank_wedgeTest_det_martingale {k : ℕ} (μ : FieldLaw) (hμ : continuum_criterion μ)
    (f : FiniteWedge) (lam nu : Fin k → PositiveParameter) :
    ∃ M : ℝ≥0 → Field → Matrix (Fin k) (Fin k) ℝ,
      IsRankWedgeTestVersion μ f lam nu M ∧
      Martingale (fun t K => (M t K).det) (rankFieldFiltration μ) (μ : Measure Field).completion ∧
      (∀ K, Continuous (fun t => (M t K).det)) ∧
      (∀ (T : ℝ≥0) (p : ℝ), 0 < p →
        Integrable (fun K => (⨆ t : Icc (0 : ℝ≥0) T, |(M t K).det|) ^ p)
          (μ : Measure Field).completion) ∧
      ∀ᵐ K ∂(μ : Measure Field), ∀ t : ℝ≥0,
        (M t K).det =
          Real.exp (-(t : ℝ) / 3 * ∑ i, ((lam i).1 ^ 3 + (nu i).1 ^ 3)) *
          (Matrix.of fun i j =>
            if ht : 0 < (t : ℝ) then
              (rankProfileTest (lam i) (nu j) (evolveWedgeProfile f 0 t ht K)).toReal
            else (rankGridTest (lam i) (nu j) f.sites f.height).toReal).det := by
  exact rank_wedgeTest_det_martingale_of_inputs
    @rank_exists_wedgeTest_versions @rank_wedgeTest_brackets_eq μ hμ f lam nu

end FPPFluctuations.Landscape.Rank
