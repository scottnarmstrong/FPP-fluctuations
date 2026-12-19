module

public import Mathlib.Data.PNat.Basic
public import Mathlib.Algebra.Order.Group.Unbundled.Abs
public import Mathlib.Algebra.Order.Ring.Int

/-! Landscape campaign frozen definition (root `tilted_strip_profile_tendsto_brownian`). -/

@[expose] public section

namespace FPPFluctuations.Landscape

/-- `k ^ 20` is the nearest twentieth power of a positive integer to `n`: the `n̂` of
`cor:BM` is `k ^ 20` (landscape.tex line 876). -/
def IsNearestTwentiethBase (n k : ℕ+) : Prop :=
  ∀ l : ℕ+, |((k : ℕ) : ℤ) ^ 20 - ((n : ℕ) : ℤ)| ≤ |((l : ℕ) : ℤ) ^ 20 - ((n : ℕ) : ℤ)|

end FPPFluctuations.Landscape

end
