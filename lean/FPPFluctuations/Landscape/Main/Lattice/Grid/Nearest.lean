module

public import Mathlib.Data.PNat.Defs
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Rounding to the nearest positive twentieth power in landscape.tex, ls:876 and 990. -/

@[expose] public section

namespace FPPFluctuations.Landscape.Lattice

/-- The base of the nearest positive twentieth power, choosing the lower base at a tie. -/
noncomputable def nearestPowerBase (n : ℕ+) : ℕ+ :=
  let k := max 1 ⌊((n : ℕ) : ℝ) ^ ((1 : ℝ) / 20)⌋₊
  let l := if (n : ℕ) - k ^ 20 ≤ (k + 1) ^ 20 - (n : ℕ) then k else k + 1
  ⟨l, by
    have hk : 0 < k := lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
    dsimp [l]
    split <;> omega⟩

end FPPFluctuations.Landscape.Lattice
