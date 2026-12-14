module

public import FPPFluctuations.Frozen.Landscape.Defs.ContinuumCriterion
public import FPPFluctuations.Landscape.Main.Rank.Step.Filtration
public import FPPFluctuations.Landscape.Main.Rank.Step.TestIdentities
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.Probability.Moments.Covariance
import FPPFluctuations.Landscape.Main.Rank.Step.ConditionalCovariance
import FPPFluctuations.Landscape.Main.Single.Markov.Finish

/-! Conditional covariance of discounted rank-test increments (ls:610–614). -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace FPPFluctuations.Landscape.Rank

open KPZDirectedLandscape

theorem rank_condExp_stepCovariance {p q : ℕ} (μ : FieldLaw) (hμ : continuum_criterion μ)
    (f : FiniteWedge) (lam : Fin p → PositiveParameter) (nu : Fin q → PositiveParameter)
    (M : ℝ≥0 → Field → Matrix (Fin p) (Fin q) ℝ) (hM : IsRankWedgeTestVersion μ f lam nu M)
    (s t : ℝ≥0) (hs : 0 < s) (hst : s < t)
    (i k : Fin p) (j l : Fin q) :
    let τ : ℝ := (t : ℝ) - s
    let hτ : 0 < τ := sub_pos.mpr (show (s : ℝ) < (t : ℝ) from hst)
    let H := fun K => evolveWedgeProfile f 0 s hs K
    let Z := fun a b K K' => (rankStepTest a b (H K) τ hτ K').toReal
    let d := fun a b : PositiveParameter => Real.exp (-(t : ℝ) * (a.1 ^ 3 + b.1 ^ 3) / 3)
    let Δ := fun K i j => M t K i j - M s K i j
    (μ : Measure Field).completion[(fun K => Δ K i j * Δ K k l) | rankFieldFiltration μ s]
      =ᵐ[(μ : Measure Field).completion] fun K =>
        (d (lam i) (nu j) * d (lam k) (nu l)) *
          cov[Z (lam i) (nu j) K, Z (lam k) (nu l) K; (μ : Measure Field)] := by
  exact rank_condExp_stepCovariance_of_inputs
    Single.singleTestProcess_ae_condExp μ hμ f lam nu M hM s t hs hst i k j l

end FPPFluctuations.Landscape.Rank
