module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Data.PNat.Basic
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import FPPFluctuations.Frozen.Landscape.Defs.ProbeExponent

/-! Landscape campaign frozen definition (D-K2). -/

@[expose] public section

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

namespace FPPFluctuations.Landscape

/-- The shortest positive length in the admissible strip grid at the fixed exponent
(landscape.tex lines 821–833 and 843–849). -/
noncomputable def sigmaProbeLength (ζ : ProbeExponent) (k : ℕ+) : ℕ+ := by
  let L : ℕ := (k : ℕ) ^ 19
  let n : ℕ := (k : ℕ) ^ 20
  have hk : 0 < (k : ℕ) := k.2
  have hL : 0 < L := pow_pos hk _
  have hn : 0 < n := pow_pos hk _
  have hM : 0 < ⌈(n : ℝ) ^ (1 + (ζ : ℝ)) / L⌉₊ :=
    Nat.ceil_pos.mpr (div_pos (Real.rpow_pos_of_pos (by exact_mod_cast hn) _)
      (by exact_mod_cast hL))
  exact ⟨_, Nat.mul_pos hM hL⟩

end FPPFluctuations.Landscape

end
