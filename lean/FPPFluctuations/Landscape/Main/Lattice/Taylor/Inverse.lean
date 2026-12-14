module

public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.Order.IntermediateValue

/-! Quantitative inversion on a compact slope chart with positive curvature. -/

public section

namespace FPPFluctuations.Landscape.Lattice

open Filter Set
open scoped Topology

private theorem taylor_chart_growth {f k : ℝ → ℝ} {a b c : ℝ}
    (hd : ∀ x : ℝ, HasDerivAt f (k x) x)
    (hk : ∀ x ∈ Icc a b, c ≤ k x) :
    ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, x ≤ y → c * (y - x) ≤ f y - f x := by
  have hf : Differentiable ℝ f := fun x => (hd x).differentiableAt
  apply (convex_Icc a b).mul_sub_le_image_sub_of_le_deriv hf.continuous.continuousOn
    hf.differentiableOn
  intro x hx
  rw [(hd x).deriv]
  exact hk x (interior_subset hx)

/-- A positive curvature lower bound gives a quantitative inverse estimate on the chart. -/
theorem km4_taylor_chart_abs_sub_le {f k : ℝ → ℝ} {a b c : ℝ}
    (hd : ∀ x : ℝ, HasDerivAt f (k x) x) (hk : ∀ x ∈ Icc a b, c ≤ k x) (hc : 0 < c)
    {x y : ℝ} (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) :
    |x - y| ≤ |f x - f y| / c := by
  rw [le_div_iff₀ hc, mul_comm]
  rcases le_total x y with hxy | hyx
  · rw [abs_sub_comm x y, abs_of_nonneg (sub_nonneg.mpr hxy), abs_sub_comm (f x) (f y)]
    exact (taylor_chart_growth hd hk x hx y hy hxy).trans (le_abs_self _)
  · rw [abs_of_nonneg (sub_nonneg.mpr hyx)]
    exact (taylor_chart_growth hd hk y hy x hx hyx).trans (le_abs_self _)

/-- The tilt interval contains a ball of radius `c * r` at each slope with margin `r`. -/
theorem km4_taylor_mem_tilt_interval {f k : ℝ → ℝ} {a b c r t q : ℝ}
    (hd : ∀ x : ℝ, HasDerivAt f (k x) x) (hk : ∀ x ∈ Icc a b, c ≤ k x)
    (hc : 0 < c) (ht : t ∈ Icc a b) (ha : r ≤ t - a) (hb : r ≤ b - t)
    (hq : |q - f t| < c * r) : q ∈ Ioo (f a) (f b) := by
  have h₁ := taylor_chart_growth hd hk a ⟨le_rfl, ht.1.trans ht.2⟩ t ht ht.1
  have h₂ := taylor_chart_growth hd hk t ht b ⟨ht.1.trans ht.2, le_rfl⟩ ht.2
  have h₁' := (mul_le_mul_of_nonneg_left ha hc.le).trans h₁
  have h₂' := (mul_le_mul_of_nonneg_left hb hc.le).trans h₂
  exact ⟨by linarith only [h₁', (abs_lt.mp hq).1], by linarith only [h₂', (abs_lt.mp hq).2]⟩

/-- Within the open tilt interval the derivative takes each tilt at a unique interior slope. -/
theorem km4_taylor_existsUnique_slope {f k : ℝ → ℝ} {a b c : ℝ}
    (hab : a ≤ b) (hd : ∀ x : ℝ, HasDerivAt f (k x) x)
    (hk : ∀ x ∈ Icc a b, c ≤ k x) (hc : 0 < c)
    {q : ℝ} (hq : q ∈ Ioo (f a) (f b)) :
    ∃! v : Ioo a b, f v = q := by
  have hf : Continuous f := continuous_iff_continuousAt.mpr fun x => (hd x).continuousAt
  obtain ⟨v, hv, heq⟩ := intermediate_value_Ioo hab hf.continuousOn hq
  refine ⟨⟨v, hv⟩, heq, fun w hw => Subtype.ext ?_⟩
  have h := km4_taylor_chart_abs_sub_le hd hk hc
    (Ioo_subset_Icc_self w.property) (Ioo_subset_Icc_self hv)
  rw [hw, heq, sub_self, abs_zero, zero_div] at h
  exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm h (abs_nonneg _)))

/-- The locally defined inverse has derivative given by reciprocal curvature. -/
theorem km4_taylor_inverse_hasDerivAt {f k v : ℝ → ℝ} {a b c : ℝ}
    (hd : ∀ x : ℝ, HasDerivAt f (k x) x) (hk : ∀ x ∈ Icc a b, c ≤ k x) (hc : 0 < c)
    (hv : ∀ q ∈ Ioo (f a) (f b), v q ∈ Ioo a b ∧ f (v q) = q)
    {q : ℝ} (hq : q ∈ Ioo (f a) (f b)) :
    HasDerivAt v (k (v q))⁻¹ q := by
  have hn := isOpen_Ioo.mem_nhds hq
  have hvr := hv q hq
  have hcont : ContinuousAt v q := by
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hn
    refine Metric.continuousAt_iff.mpr fun ε hε =>
      ⟨min r (ε * c), lt_min hr (mul_pos hε hc), ?_⟩
    intro x hx
    obtain ⟨hvin, hvx⟩ := hv x (hball (hx.trans_le (min_le_left _ _)))
    have h := km4_taylor_chart_abs_sub_le hd hk hc (Ioo_subset_Icc_self hvin)
      (Ioo_subset_Icc_self hvr.1)
    rw [hvx, hvr.2] at h
    rw [Real.dist_eq]
    exact h.trans_lt ((div_lt_iff₀ hc).mpr
      (by simpa only [Real.dist_eq] using hx.trans_le (min_le_right _ _)))
  exact HasDerivAt.of_local_left_inverse hcont (hd _) (hc.trans_le (hk _
    (Ioo_subset_Icc_self hvr.1))).ne' (Filter.mem_of_superset hn fun x hx => (hv x hx).2)

end FPPFluctuations.Landscape.Lattice
