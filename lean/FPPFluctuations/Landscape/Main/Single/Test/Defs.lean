module

public import FPPFluctuations.Landscape.Main.Single.Action.Actions
public import Mathlib.Analysis.SpecialFunctions.Log.ERealExp

/-! The two outward drifts and the nonnegative Brownian transform (ls:252–264). -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology BigOperators

namespace FPPFluctuations.Landscape.Single

open KPZDirectedLandscape

/-- Brownian height with the two outward drifts (ls:252–254). -/
def outwardPath (B : C(ℝ, ℝ)) (lam mu x : ℝ) : ℝ :=
  B x + 2 * lam * max (-x) 0 + 2 * mu * max x 0

/-- The transform Z as a nonnegative integral, including the empty barrier value (ls:255–264). -/
noncomputable def singleTest (W : ProbabilityMeasure C(ℝ, ℝ))
    (lam mu : Set.Ioi (0 : ℝ)) (h : Barrier) : ℝ≥0∞ :=
  (ENNReal.ofReal ((lam : ℝ) + mu))⁻¹ *
    ∫⁻ B, EReal.exp
      ((((lam : ℝ) + mu : ℝ) : EReal) *
        (⨆ x : ℝ, h x - (outwardPath B lam mu x : EReal))) ∂(W : Measure C(ℝ, ℝ))

end FPPFluctuations.Landscape.Single
