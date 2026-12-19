module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-! Landscape campaign frozen definition (D-32, landscape.tex Corollary 6.3). -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology

namespace FPPFluctuations.Landscape

/-- The Brownian test `Z_{λ,μ}` of `eq:transform` (landscape.tex lines
252–258) on profiles given at the points of a set `D` (all of `ℝ` for a continuous profile,
the sites for a finite wedge; height `-∞` elsewhere contributes `0`). Valued in `[0, ∞]`,
with `exp(a sup …) = sup exp(a …)`, so no real-supremum junk. `ν` is the law of `B`. -/
noncomputable def brownianTest (ν : ProbabilityMeasure C(ℝ, ℝ)) (lam mu : Ioi (0 : ℝ))
    {D : Type*} (pt : D → ℝ) (h : D → ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (1 / ((lam : ℝ) + mu)) *
    ∫⁻ B, ⨆ d : D, ENNReal.ofReal (Real.exp (((lam : ℝ) + mu) *
      (h d - (B (pt d) + 2 * lam * max (-pt d) 0 + 2 * mu * max (pt d) 0))))
      ∂(ν : Measure C(ℝ, ℝ))

end FPPFluctuations.Landscape

end
