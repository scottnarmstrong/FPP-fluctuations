module

public import FPPFluctuations.Frozen.Landscape.Defs.LocalIndices
public import Mathlib.Topology.ContinuousMap.Basic
public import FPPFluctuations.Landscape.Main.Rank.Clip.Interpolation
import Mathlib.Tactic.Linarith

/-! The clipped node perturbation and its continuous tapered extension
(landscape.tex lines 555–560). -/

public section

namespace FPPFluctuations.Landscape.Rank

open Set
open scoped Topology

/-- Subtract the initial height after maximizing over the admissible starts,
then clip the resulting perturbation. -/
@[expose] noncomputable def rankClippedNode {N : ℕ} {z : Fin N → ℝ} {X Y : Finset ℝ} {r c : ℝ}
    (d : ℝ) (h : C(ℝ, ℝ))
    (S : ∀ y : Y, ∀ x : {x : X // |(x : ℝ) - (y : ℝ)| ≤ r},
      (LocalIndices z (x.1 : ℝ) (c * r) → ℝ) → ℝ)
    (w : Fin N → ℝ) (y : Y) : ℝ :=
  max (-d) (min d ((⨆ x : {x : X // |(x : ℝ) - (y : ℝ)| ≤ r},
    h x.1 + S y x (fun i => w i)) - h y))

theorem rank_clippedNode_bounds {N : ℕ} {z : Fin N → ℝ} {X Y : Finset ℝ} {r c d : ℝ}
    (hd : 0 ≤ d) (h : C(ℝ, ℝ))
    (S : ∀ y : Y, ∀ x : {x : X // |(x : ℝ) - (y : ℝ)| ≤ r},
      (LocalIndices z (x.1 : ℝ) (c * r) → ℝ) → ℝ)
    (w : Fin N → ℝ) (y : Y) :
    -d ≤ rankClippedNode d h S w y ∧ rankClippedNode d h S w y ≤ d := by
  unfold rankClippedNode
  exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

/-- The spatial taper equals one on the central interval and zero beyond the grid. -/
@[expose] noncomputable def rankGridTaper (L y : ℝ) : ℝ :=
  max 0 (min 1 (L + 1 - |y|))

theorem rank_gridTaper_nonneg (L y : ℝ) : 0 ≤ rankGridTaper L y :=
  le_max_left _ _

theorem rank_gridTaper_le_one (L y : ℝ) : rankGridTaper L y ≤ 1 :=
  max_le zero_le_one (min_le_left _ _)

theorem rank_gridTaper_eq_zero {L y : ℝ} (hy : L + 1 ≤ |y|) :
    rankGridTaper L y = 0 := by
  exact max_eq_left ((min_le_right _ _).trans (sub_nonpos.mpr hy))

theorem rank_grid_mem_Icc_of_abs_lt {L y : ℝ} (hy : |y| < L + 1) :
    y ∈ Icc (-(L + 1)) (L + 1) :=
  ⟨(abs_lt.mp hy).1.le, (abs_lt.mp hy).2.le⟩

variable {Y : Finset ℝ} {L r : ℝ}
  (hL : 0 ≤ L)
  (hY : (↑Y : Set ℝ) ⊆ Icc (-(L + 1)) (L + 1))
  (hmesh : ∀ y ∈ Icc (-(L + 1)) (L + 1),
    ∃ u ∈ Y, ∃ v ∈ Y, u ≤ y ∧ y ≤ v ∧ v - u ≤ r)

theorem rank_grid_bounds_order {L : ℝ} (hL : 0 ≤ L) : -(L + 1) ≤ L + 1 := by
  linarith only [hL]

/-- Add the tapered grid interpolation to the initial continuous height. -/
@[expose] noncomputable def rankGridProfile (h : C(ℝ, ℝ)) (f : Y → ℝ) : C(ℝ, ℝ) where
  toFun y := h y + rankGridTaper L y *
    rankGridInterpolate (rank_grid_bounds_order hL) hmesh f y
  continuous_toFun := by
    have ht : Continuous (rankGridTaper L) := by
      unfold rankGridTaper
      fun_prop
    exact h.continuous.add
      (ht.mul (rank_continuous_gridInterpolate (rank_grid_bounds_order hL) hmesh hY f))

theorem rank_gridProfile_apply (h : C(ℝ, ℝ)) (f : Y → ℝ) (y : ℝ) :
    rankGridProfile hL hY hmesh h f y = h y + rankGridTaper L y *
      rankGridInterpolate (rank_grid_bounds_order hL) hmesh f y := rfl

theorem rank_gridProfile_eq_outside (h : C(ℝ, ℝ)) (f : Y → ℝ) {y : ℝ}
    (hy : L + 1 ≤ |y|) : rankGridProfile hL hY hmesh h f y = h y := by
  rw [rank_gridProfile_apply, rank_gridTaper_eq_zero hy, zero_mul, add_zero]

theorem rank_gridProfile_eq_at_node (h : C(ℝ, ℝ)) (f : Y → ℝ) (y : Y) :
    rankGridProfile hL hY hmesh h f y = h y + rankGridTaper L y * f y := by
  rw [rank_gridProfile_apply,
    rank_gridInterpolate_eq_at_node (rank_grid_bounds_order hL) hmesh f y (hY y.property)]

theorem rank_gridProfile_sub_eq_on_gap (h : C(ℝ, ℝ)) (f : Y → ℝ) {u v : Y}
    (hgap : Disjoint (↑Y : Set ℝ) (Ioo (u : ℝ) v)) {y : ℝ}
    (hy : y ∈ Icc (u : ℝ) v) :
    rankGridProfile hL hY hmesh h f y - h y = rankGridTaper L y *
      ((1 - (y - u) / (v - u)) * f u + ((y - u) / (v - u)) * f v) := by
  rw [rank_gridProfile_apply, add_sub_cancel_left,
    rank_gridInterpolate_eq_on_gap (rank_grid_bounds_order hL) hmesh f
      (hY u.property) (hY v.property) hgap hy]

/-- Inside the grid the perturbation is a tapered convex combination of two
node values at distance at most one mesh width. -/
theorem rank_gridProfile_eq_weights {y : ℝ} (hy : y ∈ Icc (-(L + 1)) (L + 1)) :
    ∃ (u v : Y) (t : ℝ), |y - u| ≤ r ∧ |y - v| ≤ r ∧ 0 ≤ t ∧ t ≤ 1 ∧
      ∀ (h : C(ℝ, ℝ)) (f : Y → ℝ), rankGridProfile hL hY hmesh h f y =
        h y + rankGridTaper L y * ((1 - t) * f u + t * f v) := by
  obtain ⟨u, v, t, hu, hv, ht0, ht1, heq⟩ :=
    rank_gridInterpolate_eq_weights (rank_grid_bounds_order hL) hmesh hy
  exact ⟨u, v, t, hu, hv, ht0, ht1, fun h f ↦ by rw [rank_gridProfile_apply, heq]⟩

private theorem abs_affine_le {d t x y : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hx : |x| ≤ d) (hy : |y| ≤ d) : |(1 - t) * x + t * y| ≤ d := by
  have ht : 0 ≤ 1 - t := sub_nonneg.mpr ht1
  calc
    _ ≤ |(1 - t) * x| + |t * y| := abs_add_le _ _
    _ = (1 - t) * |x| + t * |y| := by rw [abs_mul, abs_mul, abs_of_nonneg ht, abs_of_nonneg ht0]
    _ ≤ (1 - t) * d + t * d :=
      add_le_add (mul_le_mul_of_nonneg_left hx ht) (mul_le_mul_of_nonneg_left hy ht0)
    _ = d := by rw [← add_mul, sub_add_cancel, one_mul]

theorem rank_gridProfile_abs_sub_le {d : ℝ} (hd : 0 ≤ d) (h : C(ℝ, ℝ)) (f : Y → ℝ)
    (hf : ∀ u, |f u| ≤ d) (y : ℝ) : |rankGridProfile hL hY hmesh h f y - h y| ≤ d := by
  rcases le_or_gt (L + 1) |y| with hy | hy
  · rw [rank_gridProfile_eq_outside hL hY hmesh h f hy, sub_self, abs_zero]
    exact hd
  · obtain ⟨u, v, t, _, _, ht0, ht1, heq⟩ :=
      rank_gridProfile_eq_weights hL hY hmesh (rank_grid_mem_Icc_of_abs_lt hy)
    rw [heq, add_sub_cancel_left, abs_mul, abs_of_nonneg (rank_gridTaper_nonneg L y)]
    calc
      _ ≤ rankGridTaper L y * d :=
        mul_le_mul_of_nonneg_left (abs_affine_le ht0 ht1 (hf u) (hf v))
          (rank_gridTaper_nonneg L y)
      _ ≤ d := mul_le_of_le_one_left hd (rank_gridTaper_le_one L y)

end FPPFluctuations.Landscape.Rank

end
