module

public import FPPFluctuations.Frozen.Landscape.Defs.ContinuumCriterion
public import FPPFluctuations.Landscape.Main.Rank.Partition.Interval
public import FPPFluctuations.Landscape.Main.Rank.Step.Filtration
public import FPPFluctuations.Landscape.Main.Rank.Step.TestIdentities
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.Probability.Martingale.Basic
import FPPFluctuations.Landscape.Main.Rank.Bracket.Brackets
import FPPFluctuations.Landscape.Main.Rank.Step.Finish
import FPPFluctuations.Landscape.Main.Single.Martingale.Finish

/-! Simultaneous wedge-test martingale versions and equality of their swapped covariations
(ls:387–391, 505–509, 610–616). -/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace FPPFluctuations.Landscape.Rank

open KPZDirectedLandscape

/-- The finite array of wedge tests has simultaneous continuous martingale versions with finite
maximum moments on compact time intervals. -/
theorem rank_exists_wedgeTest_versions {p q : ℕ} (μ : FieldLaw) (hμ : continuum_criterion μ)
    (f : FiniteWedge) (lam : Fin p → PositiveParameter) (nu : Fin q → PositiveParameter) :
    ∃ M : ℝ≥0 → Field → Matrix (Fin p) (Fin q) ℝ,
      IsRankWedgeTestVersion μ f lam nu M ∧
      ∀ (i : Fin p) (j : Fin q),
        Martingale (fun t K => M t K i j) (rankFieldFiltration μ) (μ : Measure Field).completion ∧
        (∀ K, Continuous (fun t => M t K i j)) ∧
        ∀ (T : ℝ≥0) (r : ℝ≥0∞), r < ∞ →
          MemLp (fun K => ⨆ t : Icc (0 : ℝ≥0) T, |M t K i j|) r
            (μ : Measure Field).completion := by
  exact rank_exists_wedgeTest_versions_of_inputs
    Single.exists_continuous_singleTest_martingale μ hμ f lam nu

/-- The two swapped pairs of wedge-test entries have a common continuous covariation. -/
theorem rank_wedgeTest_brackets_eq {p q : ℕ} (μ : FieldLaw) (hμ : continuum_criterion μ)
    (f : FiniteWedge) (lam : Fin p → PositiveParameter) (nu : Fin q → PositiveParameter)
    (M : ℝ≥0 → Field → Matrix (Fin p) (Fin q) ℝ) (hM : IsRankWedgeTestVersion μ f lam nu M)
    (i k : Fin p) (j l : Fin q) :
    ∃ Q : ℝ≥0 → Field → ℝ,
      IsRankCovariation (μ : Measure Field) (fun t K => M t K i j) (fun t K => M t K k l) Q ∧
      IsRankCovariation (μ : Measure Field) (fun t K => M t K i l) (fun t K => M t K k j) Q := by
  exact rank_wedgeTest_brackets_eq_of_inputs
    (h_rank_condExp_stepCovariance := rank_condExp_stepCovariance)
    Single.exists_continuous_singleTest_martingale μ hμ f lam nu M hM i k j l

end FPPFluctuations.Landscape.Rank
