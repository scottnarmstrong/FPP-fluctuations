module

public import Mathlib.Data.Int.Interval
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Monotone.Defs

/-! Ordered offers for the corridor contact estimate (corridors.tex, lines 96–101). -/

public section

namespace FPPLattice

/-- The admissible starting offers of corridors.tex (lip), l.96–101, with Lipschitz bound `v`
(the root takes `v = μ(e₂) − κ`). Either the two families share a finite integer interval
`S = T = [i, j]`, both offer functions are `v`-Lipschitz and `G − H` is strictly increasing on it
(l.96–100); or each family has a single start, `S = {i}`, `T = {j}` with `i < j` (the first
strictly below the second), and the offers are arbitrary (l.101). -/
@[expose] def corOrderedOffers (S T : Finset ℤ) (G H : ℤ → ℝ) (v : ℝ) : Prop :=
  (∃ i j : ℤ, i ≤ j ∧ S = Finset.Icc i j ∧ T = S ∧
    (∀ x y : ℤ, |G x - G y| ≤ v * |(x : ℝ) - y|) ∧
    (∀ x y : ℤ, |H x - H y| ≤ v * |(x : ℝ) - y|) ∧
    StrictMonoOn (fun x => G x - H x) (↑S : Set ℤ)) ∨
  (∃ i j : ℤ, i < j ∧ S = {i} ∧ T = {j})

end FPPLattice

end
