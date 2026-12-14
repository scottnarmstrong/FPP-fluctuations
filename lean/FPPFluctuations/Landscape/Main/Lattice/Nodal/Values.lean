module

public import FPPFluctuations.Landscape.Main.Lattice.Nodal.Coordinates
public import FPPFluctuations.Frozen.Landscape.Defs.LatticeField
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.Order.Group.Unbundled.Int

/-! The frozen interpolated field recovers the unrestricted reward at each
strictly ordered lattice pair, as in ls:118–121 and ls:893–897. -/

public section

namespace FPPFluctuations.Landscape.Lattice

open CurvatureVariance FPPLattice KPZDirectedLandscape
open scoped BigOperators

private theorem gridWeight_at_int (i j : ℤ) :
    linearGridWeight i (j : ℝ) = if i = j then 1 else 0 := by
  split_ifs with h
  · subst i
    simp [linearGridWeight]
  · have hdist : 1 ≤ |(j : ℝ) - (i : ℝ)| := by
      exact_mod_cast (Int.one_le_abs (sub_ne_zero.mpr (fun he => h he.symm)))
    exact max_eq_left (sub_nonpos.mpr hdist)

private theorem vtx_coordinates (u : Vertex 1) : vtx u.1 (u.2 0) = u := by
  apply Prod.ext
  · rfl
  · funext j
    fin_cases j
    rfl

/-- At the point associated with a forward lattice pair, the only nonzero
stencil weight is one and belongs to that pair. -/
theorem km4_field_at_lattice_pair (n : ℕ+) (g : SmoothSlopeCost) (θ : Slope) (U : LatticeUnits)
    (w : Config 1) (u v : Vertex 1) (h : u.1 < v.1) :
    latticeField n g θ U w (latticePairPoint n θ U u v h) = latticeReward n g θ U w u v := by
  classical
  let N := ((n : ℕ) : ℝ)
  let a := U.transverse * N ^ ((2 : ℝ) / 3)
  let z := latticePairPoint n θ U u v h
  let index : Fin 4 → ℤ := ![u.1, u.2 0, v.1, v.2 0]
  have hn : 0 < N := by dsimp [N]; positivity
  have ha : 0 < a := mul_pos U.transverse_pos (Real.rpow_pos_of_pos hn _)
  have hu_time : N * z.1.2.1 = (u.1 : ℝ) := by
    change N * ((u.1 : ℝ) / N) = _
    exact mul_div_cancel₀ _ hn.ne'
  have hv_time : N * z.1.2.2.2 = (v.1 : ℝ) := by
    change N * ((v.1 : ℝ) / N) = _
    exact mul_div_cancel₀ _ hn.ne'
  have hu_height : a * z.1.1 + (θ : ℝ) * u.1 = (u.2 0 : ℝ) := by
    change a * (((u.2 0 : ℝ) - (θ : ℝ) * u.1) / a) + (θ : ℝ) * u.1 = _
    rw [mul_div_cancel₀ _ ha.ne', sub_add_cancel]
  have hv_height : a * z.1.2.2.1 + (θ : ℝ) * v.1 = (v.2 0 : ℝ) := by
    change a * (((v.2 0 : ℝ) - (θ : ℝ) * v.1) / a) + (θ : ℝ) * v.1 = _
    rw [mul_div_cancel₀ _ ha.ne', sub_add_cancel]
  have hweight (i : Fin 4 → ℤ) : latticeStencil n θ U i z =
      linearGridWeight (i 0) (u.1 : ℝ) *
        linearGridWeight (i 1) (a * z.1.1 + (θ : ℝ) * i 0) *
        linearGridWeight (i 2) (v.1 : ℝ) *
        linearGridWeight (i 3) (a * z.1.2.2.1 + (θ : ℝ) * i 2) := by
    rw [latticeStencil, Fin.prod_univ_four]
    change linearGridWeight (i 0) (N * z.1.2.1) *
        linearGridWeight (i 1) (a * z.1.1 + (θ : ℝ) * i 0) *
        linearGridWeight (i 2) (N * z.1.2.2.2) *
        linearGridWeight (i 3) (a * z.1.2.2.1 + (θ : ℝ) * i 2) = _
    rw [hu_time, hv_time]
  have hone : latticeStencil n θ U index z = 1 := by
    rw [hweight]
    change linearGridWeight u.1 (u.1 : ℝ) *
        linearGridWeight (u.2 0) (a * z.1.1 + (θ : ℝ) * u.1) *
        linearGridWeight v.1 (v.1 : ℝ) *
        linearGridWeight (v.2 0) (a * z.1.2.2.1 + (θ : ℝ) * v.1) = _
    simp [hu_height, hv_height, gridWeight_at_int]
  have hzero (i : Fin 4 → ℤ) (hi : i ≠ index) : latticeStencil n θ U i z = 0 := by
    rw [hweight, gridWeight_at_int (i 0), gridWeight_at_int (i 2)]
    by_cases hc : i 0 = u.1
    · by_cases hd : i 2 = v.1
      · rw [ite_eq_left hc, ite_eq_left hd, hc, hd, hu_height, hv_height, gridWeight_at_int,
          gridWeight_at_int, one_mul, mul_one]
        by_cases hj : i 1 = u.2 0
        · have hk : i 3 ≠ v.2 0 := by
            intro hk
            apply hi
            funext j
            fin_cases j
            · exact hc
            · exact hj
            · exact hd
            · exact hk
          rw [ite_eq_right hk, mul_zero]
        · rw [ite_eq_right hj, zero_mul]
      · rw [ite_eq_right hd, mul_zero, zero_mul]
    · rw [ite_eq_right hc, zero_mul, zero_mul, zero_mul]
  change (∑ᶠ i, latticeStencil n θ U i z *
    latticeReward n g θ U w (vtx (i 0) (i 1)) (vtx (i 2) (i 3))) = _
  rw [finsum_eq_single _ index (fun i hi => by rw [hzero i hi, zero_mul]), hone, one_mul]
  change latticeReward n g θ U w (vtx u.1 (u.2 0)) (vtx v.1 (v.2 0)) = _
  rw [vtx_coordinates, vtx_coordinates]

end FPPFluctuations.Landscape.Lattice

end
