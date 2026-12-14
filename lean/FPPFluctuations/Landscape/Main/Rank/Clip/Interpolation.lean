module

public import Mathlib.Data.Finset.Defs
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Data.Finset.Max
import Mathlib.Topology.Order.ProjIcc
import Mathlib.Topology.LocallyFinite
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Tactic.Linarith

/-! Piecewise affine interpolation on a finite output grid, as in landscape.tex
lines 555–560. The interpolant is extended constantly at each end. -/

public section

namespace FPPFluctuations.Landscape.Rank

open Set

/-- The two neighboring grid nodes, allowing both to be the evaluation point. -/
private structure GridNeighbors (Y : Finset ℝ) (y : ℝ) where
  left : Y
  right : Y
  left_le : (left : ℝ) ≤ y
  le_right : y ≤ (right : ℝ)
  le_left : ∀ u : Y, (u : ℝ) ≤ y → (u : ℝ) ≤ left
  right_le : ∀ v : Y, y ≤ (v : ℝ) → (right : ℝ) ≤ v

private noncomputable def gridNeighbors (Y : Finset ℝ) (y : ℝ)
    (hy : ∃ u ∈ Y, ∃ v ∈ Y, u ≤ y ∧ y ≤ v) : GridNeighbors Y y := by
  classical
  let A := Y.filter (· ≤ y)
  let B := Y.filter (y ≤ ·)
  have hA : A.Nonempty := by
    obtain ⟨u, hu, v, hv, huy, hyv⟩ := hy
    exact ⟨u, Finset.mem_filter.mpr ⟨hu, huy⟩⟩
  have hB : B.Nonempty := by
    obtain ⟨u, hu, v, hv, huy, hyv⟩ := hy
    exact ⟨v, Finset.mem_filter.mpr ⟨hv, hyv⟩⟩
  have hl := Finset.mem_filter.mp (A.max'_mem hA)
  have hr := Finset.mem_filter.mp (B.min'_mem hB)
  exact ⟨⟨_, hl.1⟩, ⟨_, hr.1⟩, hl.2, hr.2,
    fun u hu ↦ A.le_max' u (Finset.mem_filter.mpr ⟨u.property, hu⟩),
    fun v hv ↦ B.min'_le v (Finset.mem_filter.mpr ⟨v.property, hv⟩)⟩

private theorem gridNeighbors_disjoint {Y : Finset ℝ} {y : ℝ} (n : GridNeighbors Y y) :
    Disjoint (↑Y : Set ℝ) (Ioo (n.left : ℝ) n.right) := by
  refine Set.disjoint_left.mpr ?_
  intro x hx hgap
  rcases le_total x y with hxy | hyx
  · exact (not_lt_of_ge (n.le_left ⟨x, hx⟩ hxy)) hgap.1
  · exact (not_lt_of_ge (n.right_le ⟨x, hx⟩ hyx)) hgap.2

private theorem gridNeighbors_eq_of_mem {Y : Finset ℝ} (u : Y)
    (n : GridNeighbors Y (u : ℝ)) : n.left = u ∧ n.right = u :=
  ⟨Subtype.ext (le_antisymm n.left_le (n.le_left u le_rfl)),
    Subtype.ext (le_antisymm (n.right_le u le_rfl) n.le_right)⟩

variable {Y : Finset ℝ} {a b r : ℝ}
  (hab : a ≤ b)
  (hmesh : ∀ y ∈ Icc a b, ∃ u ∈ Y, ∃ v ∈ Y, u ≤ y ∧ y ≤ v ∧ v - u ≤ r)

private noncomputable def gridNeighborsAt (x : Icc a b) : GridNeighbors Y x :=
  gridNeighbors Y x (by
    obtain ⟨u, hu, v, hv, hu', hv', _⟩ := hmesh x x.property
    exact ⟨u, hu, v, hv, hu', hv'⟩)

/-- At each point use the two extremal bracketing grid nodes and their affine weights. -/
noncomputable def rankGridInterpolate (f : Y → ℝ) (y : ℝ) : ℝ :=
  let x := projIcc a b hab y
  let n := gridNeighborsAt hmesh x
  let t := ((x : ℝ) - n.left) / ((n.right : ℝ) - n.left)
  (1 - t) * f n.left + t * f n.right

theorem rank_gridInterpolate_eq_on_gap (f : Y → ℝ) {u v : Y}
    (hu : (u : ℝ) ∈ Icc a b) (hv : (v : ℝ) ∈ Icc a b)
    (hgap : Disjoint (↑Y : Set ℝ) (Ioo (u : ℝ) v)) {y : ℝ}
    (hy : y ∈ Icc (u : ℝ) v) :
    rankGridInterpolate hab hmesh f y =
      (1 - (y - u) / (v - u)) * f u + ((y - u) / (v - u)) * f v := by
  have hyab : y ∈ Icc a b := ⟨hu.1.trans hy.1, hy.2.trans hv.2⟩
  rw [rankGridInterpolate, projIcc_of_mem hab hyab]
  let n := gridNeighborsAt hmesh ⟨y, hyab⟩
  change (1 - (y - n.left) / (n.right - n.left)) * f n.left +
    ((y - n.left) / (n.right - n.left)) * f n.right = _
  rcases hy.1.eq_or_lt with hleft | hleft
  · subst y
    obtain ⟨hl, hr⟩ := gridNeighbors_eq_of_mem u n
    simp [hl, hr]
  rcases hy.2.eq_or_lt with hright | hright
  · subst y
    obtain ⟨hl, hr⟩ := gridNeighbors_eq_of_mem v n
    have hne : (v : ℝ) - u ≠ 0 := sub_ne_zero.mpr hleft.ne'
    simp [hl, hr, div_self hne]
  have hl : n.left = u := by
    apply Subtype.ext
    apply le_antisymm _ (n.le_left u hleft.le)
    by_contra! hlt
    exact (Set.disjoint_left.mp hgap n.left.property)
      ⟨hlt, n.left_le.trans_lt hright⟩
  have hr : n.right = v := by
    apply Subtype.ext
    apply le_antisymm (n.right_le v hright.le)
    by_contra! hlt
    exact (Set.disjoint_left.mp hgap n.right.property)
      ⟨hleft.trans_le n.le_right, hlt⟩
  rw [hl, hr]

theorem rank_gridInterpolate_eq_at_node (f : Y → ℝ) (u : Y)
    (hu : (u : ℝ) ∈ Icc a b) : rankGridInterpolate hab hmesh f u = f u := by
  have hgap : Disjoint (↑Y : Set ℝ) (Ioo (u : ℝ) u) := by simp
  rw [rank_gridInterpolate_eq_on_gap hab hmesh f hu hu hgap ⟨le_rfl, le_rfl⟩]
  simp

/-- At each point in the grid interval the evaluation uses two nearby nodes with
nonnegative, realization-independent weights summing to one. -/
theorem rank_gridInterpolate_eq_weights {y : ℝ} (hy : y ∈ Icc a b) :
    ∃ (u v : Y) (t : ℝ), |y - u| ≤ r ∧ |y - v| ≤ r ∧ 0 ≤ t ∧ t ≤ 1 ∧
      ∀ f : Y → ℝ, rankGridInterpolate hab hmesh f y = (1 - t) * f u + t * f v := by
  let n := gridNeighborsAt hmesh ⟨y, hy⟩
  let t := (y - (n.left : ℝ)) / ((n.right : ℝ) - n.left)
  have hn : (n.right : ℝ) - n.left ≤ r := by
    obtain ⟨u, hu, v, hv, huy, hyv, hlen⟩ := hmesh y hy
    exact (sub_le_sub (n.right_le ⟨v, hv⟩ hyv) (n.le_left ⟨u, hu⟩ huy)).trans hlen
  have hle : (n.left : ℝ) ≤ n.right := n.left_le.trans n.le_right
  refine ⟨n.left, n.right, t, ?_, ?_, ?_, ?_, ?_⟩
  · rw [abs_of_nonneg (sub_nonneg.mpr n.left_le)]
    exact (sub_le_sub_right n.le_right _).trans hn
  · rw [abs_of_nonpos (sub_nonpos.mpr n.le_right), neg_sub]
    exact (sub_le_sub_left n.left_le _).trans hn
  · exact div_nonneg (sub_nonneg.mpr n.left_le) (sub_nonneg.mpr hle)
  · rcases hle.eq_or_lt with heq | hlt
    · dsimp [t]
      rw [← heq, sub_self, div_zero]
      exact zero_le_one
    · exact (div_le_one (sub_pos.mpr hlt)).2 (sub_le_sub_right n.le_right _)
  · intro f
    rw [rankGridInterpolate, projIcc_of_mem hab hy]

theorem rank_continuous_gridInterpolate (hY : (↑Y : Set ℝ) ⊆ Icc a b) (f : Y → ℝ) :
    Continuous (rankGridInterpolate hab hmesh f) := by
  classical
  let J := {p : Y × Y // Disjoint (↑Y : Set ℝ) (Ioo (p.1 : ℝ) p.2)}
  let segment (p : J) : Set ℝ := Icc (p.1.1 : ℝ) p.1.2
  have hcover : (⋃ p : J, segment p) = Icc a b := by
    ext y
    constructor
    · intro hy
      obtain ⟨p, hp⟩ := mem_iUnion.mp hy
      exact ⟨(hY p.1.1.property).1.trans hp.1, hp.2.trans (hY p.1.2.property).2⟩
    · intro hy
      let n := gridNeighborsAt hmesh ⟨y, hy⟩
      exact mem_iUnion.mpr ⟨⟨(n.left, n.right), gridNeighbors_disjoint n⟩,
        n.left_le, n.le_right⟩
  have hlocal : ContinuousOn (rankGridInterpolate hab hmesh f) (Icc a b) := by
    rw [← hcover]
    refine (locallyFinite_of_finite segment).continuousOn_iUnion
      (fun _ ↦ isClosed_Icc) fun p ↦ ?_
    have hline : Continuous (fun y : ℝ ↦
        (1 - (y - (p.1.1 : ℝ)) / ((p.1.2 : ℝ) - p.1.1)) * f p.1.1 +
        ((y - (p.1.1 : ℝ)) / ((p.1.2 : ℝ) - p.1.1)) * f p.1.2) := by
      fun_prop
    exact hline.continuousOn.congr fun y hy ↦
      rank_gridInterpolate_eq_on_gap hab hmesh f
        (hY p.1.1.property) (hY p.1.2.property) p.property hy
  have hcomp := hlocal.comp_continuous (continuous_subtype_val.comp
    (continuous_projIcc (a := a) (b := b) (h := hab))) (fun y ↦ (projIcc a b hab y).property)
  refine hcomp.congr ?_
  intro y
  change rankGridInterpolate hab hmesh f (projIcc a b hab y : ℝ) = _
  rw [rankGridInterpolate, projIcc_of_mem hab (projIcc a b hab y).property]
  rfl

end FPPFluctuations.Landscape.Rank

end
