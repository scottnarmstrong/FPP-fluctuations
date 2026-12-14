module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.Independence.Basic
public import FPPFluctuations.Frozen.Landscape.Defs.LocalIndices
public import KPZDirectedLandscape.Frozen.Defs.Field
public import KPZDirectedLandscape.Frozen.Defs.FieldLaw
public import KPZDirectedLandscape.Frozen.Defs.FieldAt

/-! Landscape campaign frozen definition (D-K2). -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace FPPFluctuations.Landscape

open KPZDirectedLandscape

/-- The finite-list coupling, monotonicity and two error bounds
(landscape.tex lines 202–212). The same coupling works for every interval and tail power. -/
def criterion_local (μ : FieldLaw) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ Cp : ℝ → ℝ, (∀ p > 0, 0 < Cp p) ∧
    ∀ (t : ℝ) (ht : 0 < t) (ρ : ℝ), 1 ≤ ρ →
      let r := ρ * t ^ ((2 : ℝ) / 3)
      ∀ (k : ℕ) (x y : Fin k → ℝ), (∀ j, |x j - y j| ≤ r) →
      ∀ ε > (0 : ℝ),
        ∃ (N : ℕ) (z : Fin N → ℝ)
          (Q : ProbabilityMeasure (Field × (Fin N → ℝ)))
          (F : ∀ j : Fin k, (LocalIndices z (x j) (C * r) → ℝ) → ℝ),
          (Q : Measure (Field × (Fin N → ℝ))).map Prod.fst = (μ : Measure Field) ∧
          iIndepFun (fun i w => w.2 i) (Q : Measure (Field × (Fin N → ℝ))) ∧
          (∀ j, Measurable (F j) ∧ Monotone (F j)) ∧
          let S := fun (w : Field × (Fin N → ℝ)) j => F j (fun i => w.2 i)
          (Q : Measure (Field × (Fin N → ℝ)))
            {w | ∃ j, fieldAt w.1 0 t ht (x j) (y j) + ε < S w j}
              ≤ ENNReal.ofReal ε ∧
          ∀ (a p : ℝ), 0 < p →
            (Q : Measure (Field × (Fin N → ℝ)))
              {w | ∃ j, x j ∈ Icc a (a + t ^ ((2 : ℝ) / 3)) ∧
                S w j + ε < fieldAt w.1 0 t ht (x j) (y j)}
                  ≤ ENNReal.ofReal (Cp p * ρ ^ (-p) + ε)

end FPPFluctuations.Landscape

end
