module

public import FPPFluctuations.Landscape.Prereq.TASEP.Array.Constraints2
import Mathlib.Probability.ConditionalProbability

/-! The optional sites in the finite rectangle of BFPS (3.32). -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators Classical ENNReal NNReal Topology

namespace FPPFluctuations.Landscape.TASEP

/-- An optional point consists of its level and its site in the finite window. -/
abbrev RectanglePoint (N : ℕ) (L U : ℤ) := Fin N × ↥(Finset.Icc L U)

/-- The array has an entry at the given level and site. -/
def arrayHasPoint {N : ℕ} (A : ParticleArray N) (p : Fin N × ℤ) : Prop :=
  ∃ i : Fin (p.1.val + 1), A p.1 i = p.2

end FPPFluctuations.Landscape.TASEP
