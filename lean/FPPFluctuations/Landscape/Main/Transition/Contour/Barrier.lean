module

public import Mathlib.Topology.ContinuousMap.Basic
public import KPZDirectedLandscape.Frozen.Defs.FiniteWedge

/-!
# Parabolically bounded barriers

The continuous profile carrier and the common upper bound for profiles and finite wedges
in the scattering argument (ls:225–233, ls:632–635).
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace FPPFluctuations.Landscape.Transition

open KPZDirectedLandscape

/-- Continuous profiles bounded above by a strictly downward parabola. -/
abbrev ParabolicBarrier := {h : C(ℝ, ℝ) // ∃ M c : ℝ, 0 < c ∧ ∀ x, h x ≤ M - c * x ^ 2}

/-- A common parabola bounds either the real heights of a finite wedge or a continuous profile. -/
def barrier_below_parabola (h : FiniteWedge ⊕ ParabolicBarrier) (M c : ℝ) : Prop :=
  h.elim (fun f => ∀ x : f.sites, f.height x ≤ M - c * (x : ℝ) ^ 2)
    (fun g => ∀ x, g.val x ≤ M - c * x ^ 2)

end FPPFluctuations.Landscape.Transition
