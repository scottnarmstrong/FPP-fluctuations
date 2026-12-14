module

public import FPPFluctuations.Lattice.CorContact.Defs
public import FPPFluctuations.Lattice.CorRate.Defs
public import FPPFluctuations.Frozen.Curvature.Defs.StripCost

/-! Strip costs, contact mass bounds and rate flatness for the planar campaign. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace FPPCurvature

open CurvatureVariance FPPLattice

/-- `(cts_a)` (pl:386–389, `c:bound`): for every `κ > 0` the contact mass `J(h)` of every system of
offers of pl:345–356 (`c:lip` with `mv - κ`), in every chart and strip length, is at most
`C exp(C h / (log (2 + h))^a)` for `h ≥ 1`, with `C` depending only on `κ` (and the law). -/
def ContactBound (P : Measure (Config 1)) (μ : PtNorm 1) (a : ℝ) : Prop :=
  ∀ κ : ℝ, 0 < κ → ∃ C : ℝ, 0 < C ∧ ∀ (k N : ℤ), |k| ≤ 1 → 2 ≤ N →
    ∀ (S T : Finset ℤ) (G H f : ℤ → ℝ),
      corOrderedOffers S T G H (corVertical μ k - κ) →
      (∀ x y : ℤ, |f x - f y| ≤ (corVertical μ k - κ) * |(x : ℝ) - y|) →
      ∀ h : ℝ, 1 ≤ h →
        corContactMass P k N S T G H f h ≤
          ENNReal.ofReal (C * Real.exp (C * h / Real.log (2 + h) ^ a))

/-- `(R_K)` (pl:508–511, `r:flat`): uniformly in the direction (chart `k`, rational direction `z`),
for all large integers `s`, the rate `I_v` of pl:497–501 has secant slopes at most `(log s)^{-K}` on
`[0, 1/s]` (and is finite there). -/
def RateFlat (P : Measure (Config 1)) (μ : PtNorm 1) (K : ℝ) : Prop :=
  ∃ s₀ : ℕ, ∀ s : ℕ, s₀ ≤ s → ∀ k : ℤ, |k| ≤ 1 → ∀ z : {z : Vertex 1 // z ≠ 0},
    ∀ x y : ℝ, 0 ≤ x → x ≤ y → y ≤ 1 / (s : ℝ) →
      corRate P μ k z y < ⊤ ∧
      corRate P μ k z y ≤ corRate P μ k z x + ((Real.log s ^ (-K) * (y - x) : ℝ) : EReal)

end FPPCurvature
