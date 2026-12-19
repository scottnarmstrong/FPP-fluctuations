module

public import Mathlib.Data.PNat.Basic
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import FPPFluctuations.Frozen.Landscape.Defs.ProbeExponent

/-! Landscape campaign frozen definition (root `tilted_strip_profile_tendsto_brownian`). -/

@[expose] public section

namespace FPPFluctuations.Landscape

/-- The admissible lengths of `eq:lengths` at the twentieth power `n = k ^ 20`:
`N = m L` with `L = k ^ 19`, `M = ⌈n ^ (1 + ζ) / L⌉` and `M ≤ m < 2 M`
(landscape.tex lines 822–826). -/
def IsAdmissibleStripLength (ζ : ProbeExponent) (k N : ℕ+) : Prop :=
  let n : ℝ := ((k : ℕ) : ℝ) ^ 20
  let L : ℕ := (k : ℕ) ^ 19
  let M : ℕ := ⌈n ^ (1 + (ζ : ℝ)) / (L : ℝ)⌉₊
  ∃ m : ℕ, M ≤ m ∧ m < 2 * M ∧ (N : ℕ) = m * L

end FPPFluctuations.Landscape

end
