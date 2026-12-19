module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import FPPFluctuations.Frozen.Lattice.Defs.ScaleR

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace FPPLattice

open CurvatureVariance

/-- The envelope `B(s,t) = sup_{1 ≤ m ≤ s} (s/m)^ρ R(m,t)` of scales.tex (base), l.90–92, for a
fixed exponent `0 < ρ < 1/2`. For `s ≥ 1` the set is nonempty and bounded above, so `scaleB` is
its least upper bound (`isLUB_scaleB`). The landed code writes it `envelopeB μ ρ 1 s t`. -/
noncomputable def scaleB (μ : PtNorm 1) (ρ s t : ℝ) : ℝ :=
  sSup ((fun m : ℝ => (s / m) ^ ρ * scaleR μ m t) '' Icc 1 s)

end FPPLattice

end
