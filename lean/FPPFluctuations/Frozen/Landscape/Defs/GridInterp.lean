module

public import Mathlib.Topology.ContinuousMap.Basic
public import Mathlib.Topology.Algebra.Order.Field
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Data.Int.Interval
public import Mathlib.Algebra.Order.Floor.Ring
public import FPPFluctuations.Frozen.Landscape.Defs.LinearGridWeight

/-! Landscape campaign frozen definition (D-27 root `lattice_airy_row_and_one_point_moments`). -/

@[expose] public section

open MeasureTheory Set Filter
open scoped BigOperators ENNReal NNReal Topology

namespace FPPFluctuations.Landscape

/-- Linear interpolation, along the affine map `y ↦ c + A * y`, of a sequence
indexed by the integers: the value at `y` mixes the two neighbouring integer sites of
`c + A * y` (landscape.tex line 141, "we interpolate in `y` between lattice sites"). -/
noncomputable def gridInterp (c A : ℝ) (r : ℤ → ℝ) : C(ℝ, ℝ) :=
  ⟨fun y => ∑ᶠ j : ℤ, linearGridWeight j (c + A * y) * r j, by
    have hF : Continuous (fun x : ℝ => ∑ᶠ j : ℤ, linearGridWeight j x * r j) := by
      refine continuous_finsum (fun j => ?_) ?_
      · unfold linearGridWeight
        fun_prop
      · intro x₀
        refine ⟨Ioo (x₀ - 1) (x₀ + 1), Ioo_mem_nhds (by linarith) (by linarith), ?_⟩
        refine (Set.finite_Icc (⌊x₀⌋ - 2) (⌈x₀⌉ + 2)).subset ?_
        rintro j ⟨x, hx, hxU⟩
        have hw : linearGridWeight j x ≠ 0 := left_ne_zero_of_mul hx
        have hj : |x - j| < 1 := by
          by_contra h
          exact hw (max_eq_left (by linarith [not_lt.mp h]))
        rw [abs_lt] at hj
        obtain ⟨h1, h2⟩ := hxU
        have hf := Int.floor_le x₀
        have hc := Int.le_ceil x₀
        constructor
        · have : ((⌊x₀⌋ - 2 : ℤ) : ℝ) ≤ j := by push_cast; linarith
          exact_mod_cast this
        · have : (j : ℝ) ≤ ((⌈x₀⌉ + 2 : ℤ) : ℝ) := by push_cast; linarith
          exact_mod_cast this
    exact hF.comp (by fun_prop)⟩

end FPPFluctuations.Landscape

end
