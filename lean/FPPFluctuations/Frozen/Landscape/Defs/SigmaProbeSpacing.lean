module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Data.PNat.Basic
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! Landscape campaign frozen definition (D-K2). -/

@[expose] public section

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

namespace FPPFluctuations.Landscape

/-- The separation in the two-point variance probe, rounded up to an integer
(landscape.tex lines 843–849). -/
noncomputable def sigmaProbeSpacing (k : ℕ+) : ℤ :=
  ⌈(((k : ℕ) ^ 20 : ℕ) : ℝ) ^ ((2 : ℝ) / 3)⌉

end FPPFluctuations.Landscape

end
