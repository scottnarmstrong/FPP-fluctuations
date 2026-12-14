module

public import KPZDirectedLandscape.Brownian.Glue.Law
public import Mathlib.Analysis.SpecialFunctions.Exp

/-! Side coordinates and the grid and continuum survival factors of ls:417–423, 473. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace FPPFluctuations.Landscape.Rank

open KPZDirectedLandscape

inductive ContactSide where
  | left
  | right

/-- The spatial point at positive time along the chosen side of the contact. -/
def contactPoint : ContactSide → ℝ → ℝ → ℝ
  | .left, x, s => x - s
  | .right, x, s => x + s

/-- The grid survival probability weighted by the starting height. -/
noncomputable def rankGridSide (side : ContactSide) (nu : Set.Ioi (0 : ℝ)) (x : ℝ)
    (J : Finset ℝ) (g : J → ℝ) (z : ℝ) : ℝ :=
  Real.exp (nu.1 * z) * (Brownian.brownianLaw 2 0 : Measure C(ℝ, ℝ)).real
    {B | ∀ (s : ℝ), 0 < s → ∀ j : J, (j : ℝ) = contactPoint side x s →
      g j < z + B s + 2 * nu.1 * s}

/-- The continuum survival probability with strict inequalities at all positive times. -/
noncomputable def rankProfileSide (side : ContactSide) (nu : Set.Ioi (0 : ℝ)) (x : ℝ)
    (h : C(ℝ, ℝ)) (z : ℝ) : ℝ :=
  Real.exp (nu.1 * z) * (Brownian.brownianLaw 2 0 : Measure C(ℝ, ℝ)).real
    {B | ∀ s > 0, h (contactPoint side x s) < z + B s + 2 * nu.1 * s}

end FPPFluctuations.Landscape.Rank
