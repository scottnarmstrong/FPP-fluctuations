module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.Independence.Basic

/-! Landscape campaign frozen definition (D-K2). -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace FPPFluctuations.Landscape

/-- The law of two-sided continuous Brownian motion of variance two, pinned at zero
(landscape.tex lines 214–219). Finite families of disjoint increments are tested jointly. -/
def isTwoSidedWienerVar2 (ν : ProbabilityMeasure C(ℝ, ℝ)) : Prop :=
  (∀ᵐ B ∂(ν : Measure C(ℝ, ℝ)), B 0 = 0) ∧
  (∀ s t : ℝ, s < t → (ν : Measure C(ℝ, ℝ)).map (fun B => B t - B s) =
    gaussianReal 0 (Real.toNNReal (2 * (t - s)))) ∧
  ∀ (k : ℕ) (s t : Fin k → ℝ), (∀ i, s i < t i) →
    Pairwise (fun i j => Disjoint (Ioo (s i) (t i)) (Ioo (s j) (t j))) →
    iIndepFun (fun i (B : C(ℝ, ℝ)) => B (t i) - B (s i)) (ν : Measure C(ℝ, ℝ))

end FPPFluctuations.Landscape

end
