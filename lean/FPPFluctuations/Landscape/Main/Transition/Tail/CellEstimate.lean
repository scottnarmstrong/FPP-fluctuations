module

public import FPPFluctuations.Landscape.Main.Transition.Cells.Anchor
public import KPZDirectedLandscape.Frozen.Defs.ScatterContour
import FPPFluctuations.Landscape.Main.Transition.Contour.Estimates
import FPPFluctuations.Landscape.Main.Transition.Tail.Reflection
import FPPFluctuations.Landscape.Main.Transition.Tail.RightEstimate
import Mathlib.Topology.Order.Compact

/-! The two finite-cell estimates used in the scattering tail summation
(landscape.tex lines 653–661). -/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace FPPFluctuations.Landscape.Transition

open KPZDirectedLandscape

private theorem norm_gridBarrierTransform_add_cell_oriented (h : ℝ → ℝ) (M c q : ℝ)
    (hc : 0 < c) (hq : 0 ≤ q) (hh : ∀ x, h x ≤ M - c * x ^ 2)
    (S J : Finset ℝ) (left : Bool)
    (hS : ∀ x ∈ S, if left then x ∈ Icc (-q) (q + 1) else x ∈ Icc (-q) q)
    (hJ : ∀ x ∈ J, if left then x ∈ Ico (-q - 1) (-q) else x ∈ Ioc q (q + 1))
    (lam mu : RightHalfPlane) :
    let l := ((if left then mu else lam) : RightHalfPlane).val
    let m := ((if left then lam else mu) : RightHalfPlane).val
    let a := l.re + m.re
    ‖gridBarrierTransform h (S ∪ J) lam mu - gridBarrierTransform h S lam mu‖ ≤
      (4 / a + 4 / m.re) * Real.exp (a * M + 4 * a ^ 2 - m.re * c * q ^ 2 +
        q * ((l ^ 2).re - (m ^ 2).re) + (2 * q + 1) * max 0 (-(l ^ 2).re) +
        max 0 (-(m ^ 2).re)) := by
  let T : ℝ≥0 := ⟨2 * q + 1, by linarith⟩
  have ht : q ≤ (T : ℝ) := by change q ≤ 2 * q + 1; linarith
  cases left
  · simp only [Bool.false_eq_true, ite_false] at hS hJ ⊢
    exact norm_gridBarrierTransform_add_right_le h M c q hc hq hh S J T ht (fun x hx =>
      ⟨by have := (hS x hx).1; change q - (2 * q + 1) ≤ x; linarith, (hS x hx).2⟩) hJ lam mu
  · simp only [ite_true] at hS hJ ⊢
    have hh' (x : ℝ) : h (-x) ≤ M - c * x ^ 2 := by simpa only [neg_sq] using hh (-x)
    have hS' (x : ℝ) (hx : x ∈ S.image Neg.neg) : x ∈ Icc (q - (T : ℝ)) q := by
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
      have hy' := hS y hy
      exact ⟨by change q - (2 * q + 1) ≤ -y; linarith [hy'.2], by linarith [hy'.1]⟩
    have hJ' (x : ℝ) (hx : x ∈ J.image Neg.neg) : x ∈ Ioc q (q + 1) := by
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
      exact ⟨by linarith [(hJ y hy).2], by linarith [(hJ y hy).1]⟩
    have hr := norm_gridBarrierTransform_add_right_le (fun x => h (-x)) M c q hc hq hh'
      (S.image Neg.neg) (J.image Neg.neg) T ht hS' hJ' mu lam
    rwa [← Finset.image_union, gridBarrierTransform_reflect, gridBarrierTransform_reflect] at hr

theorem norm_gridBarrierTransform_add_cell_le :
    ∃ C : ℝ, 0 < C ∧
      ∀ (h : ℝ → ℝ) (M c q : ℝ), 0 < c → 0 ≤ q →
        (∀ x, h x ≤ M - c * x ^ 2) →
        ∀ (S J : Finset ℝ) (left : Bool),
          (∀ x ∈ S, if left then x ∈ Icc (-q) (q + 1) else x ∈ Icc (-q) q) →
          (∀ x ∈ J, if left then x ∈ Ico (-q - 1) (-q) else x ∈ Ioc q (q + 1)) →
          ∀ u v : ℝ,
            let lam := scatterContour u
            let mu := scatterContour v
            let a := lam.val.re + mu.val.re
            ‖gridBarrierTransform h (S ∪ J) lam mu - gridBarrierTransform h S lam mu‖ ≤
              C * Real.exp (a * M + C * a ^ 2 -
                (if left then lam.val.re else mu.val.re) * c * q ^ 2) := by
  refine ⟨8, by norm_num, ?_⟩
  intro h M c q hc hq hh S J left hS hJ u v
  obtain ⟨_, _, _, _, hcontour⟩ := scatterContour_estimates
  have aux (l m : RightHalfPlane) (hl : 1 ≤ l.val.re) (hm : 1 ≤ m.val.re)
      (hl₂ : (l.val ^ 2).re = 1) (hm₂ : (m.val ^ 2).re = 1) :
      let a := l.val.re + m.val.re
      (4 / a + 4 / m.val.re) * Real.exp (a * M + 4 * a ^ 2 - m.val.re * c * q ^ 2 +
        q * ((l.val ^ 2).re - (m.val ^ 2).re) + (2 * q + 1) * max 0 (-(l.val ^ 2).re) +
        max 0 (-(m.val ^ 2).re)) ≤
      8 * Real.exp (a * M + 8 * a ^ 2 - m.val.re * c * q ^ 2) := by
    dsimp only
    rw [hl₂, hm₂]
    norm_num
    have ha : 1 ≤ l.val.re + m.val.re := by linarith only [hl, hm]
    refine mul_le_mul ?_ (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le (by norm_num)
    · have h₁ : 4 / (l.val.re + m.val.re) ≤ 4 :=
        (div_le_iff₀ (by linarith only [ha])).mpr (by linarith only [ha])
      have h₂ : 4 / m.val.re ≤ 4 :=
        (div_le_iff₀ (by linarith only [hm])).mpr (by linarith only [hm])
      linarith only [h₁, h₂]
    · linarith only [sq_nonneg (l.val.re + m.val.re)]
  have he := norm_gridBarrierTransform_add_cell_oriented h M c q hc hq hh S J left hS hJ
    (scatterContour u) (scatterContour v)
  cases left
  · exact he.trans (aux _ _ (hcontour u).1 (hcontour v).1 (hcontour u).2.1 (hcontour v).2.1)
  · simp only [ite_true] at he ⊢
    have hu := aux (scatterContour v) (scatterContour u)
      (hcontour v).1 (hcontour u).1 (hcontour v).2.1 (hcontour u).2.1
    have hs : (scatterContour v).val.re + (scatterContour u).val.re =
        (scatterContour u).val.re + (scatterContour v).val.re := add_comm _ _
    exact he.trans (by simpa only [hs] using hu)

/-- A positive real-part lower bound and a common norm bound on a compact tilt set. -/
theorem tail_compact_tilt_bounds (L U : Set RightHalfPlane) (hL : IsCompact L) (hU : IsCompact U) :
    ∃ r N : ℝ, 0 < r ∧ 0 < N ∧
      ∀ z ∈ L ∪ U, r ≤ z.val.re ∧ ‖z.val‖ ≤ N := by
  let Z := insert (scatterContour 0) (L ∪ U)
  have hc : IsCompact Z := (hL.union hU).insert _
  have hn : Z.Nonempty := insert_nonempty _ _
  have hRe : Continuous (fun z : RightHalfPlane => z.val.re) :=
    Complex.continuous_re.comp continuous_subtype_val
  have hNorm : Continuous (fun z : RightHalfPlane => ‖z.val‖) :=
    continuous_norm.comp continuous_subtype_val
  obtain ⟨l, _, hl⟩ := hc.exists_isMinOn hn hRe.continuousOn
  obtain ⟨m, _, hm⟩ := hc.exists_isMaxOn hn hNorm.continuousOn
  refine ⟨l.val.re, ‖m.val‖ + 1, l.property, by positivity, ?_⟩
  intro z hz
  have hz' : z ∈ Z := mem_insert_of_mem _ hz
  exact ⟨hl hz', (hm hz').trans (le_add_of_nonneg_right zero_le_one)⟩

theorem norm_gridBarrierTransform_add_cell_le_compact {M c : ℝ} (hc : 0 < c)
    (L U : Set RightHalfPlane) (hL : IsCompact L) (hU : IsCompact U) :
    ∃ A d B : ℝ, 0 < A ∧ 0 < d ∧ 0 ≤ B ∧
      ∀ (h : ℝ → ℝ), (∀ x, h x ≤ M - c * x ^ 2) → ∀ q : ℝ, 0 ≤ q →
        ∀ (S J : Finset ℝ) (left : Bool),
          (∀ x ∈ S, if left then x ∈ Icc (-q) (q + 1) else x ∈ Icc (-q) q) →
          (∀ x ∈ J, if left then x ∈ Ico (-q - 1) (-q) else x ∈ Ioc q (q + 1)) →
          ∀ lam ∈ L, ∀ mu ∈ U,
            ‖gridBarrierTransform h (S ∪ J) lam mu - gridBarrierTransform h S lam mu‖ ≤
              A * Real.exp (-d * q ^ 2 + B * (q + 1)) := by
  obtain ⟨r, N, hr, hN, hz⟩ := tail_compact_tilt_bounds L U hL hU
  let C := 2 * N * |M| + 16 * N ^ 2
  refine ⟨(8 / r) * Real.exp C, r * c, 4 * N ^ 2, by positivity, mul_pos hr hc, by positivity, ?_⟩
  intro h hh q hq S J left hS hJ lam hlam mu hmu
  let l := ((if left then mu else lam) : RightHalfPlane).val
  let m := ((if left then lam else mu) : RightHalfPlane).val
  let a := l.re + m.re
  have hl : r ≤ l.re ∧ ‖l‖ ≤ N := by
    cases left
    · exact hz lam (Or.inl hlam)
    · exact hz mu (Or.inr hmu)
  have hm : r ≤ m.re ∧ ‖m‖ ≤ N := by
    cases left
    · exact hz mu (Or.inr hmu)
    · exact hz lam (Or.inl hlam)
  have ha : 0 ≤ a := by dsimp [a]; linarith only [hl.1, hm.1, hr]
  have har : r ≤ a := by dsimp [a]; linarith only [hl.1, hm.1, hr]
  have hre (z : ℂ) (h : ‖z‖ ≤ N) : z.re ≤ N :=
    ((le_abs_self _).trans (Complex.abs_re_le_norm _)).trans h
  have haN : a ≤ 2 * N := by dsimp [a]; linarith only [hre l hl.2, hre m hm.2]
  have haM : a * M ≤ 2 * N * |M| :=
    (mul_le_mul_of_nonneg_left (le_abs_self _) ha).trans
      (mul_le_mul_of_nonneg_right haN (abs_nonneg _))
  have hasq := pow_le_pow_left₀ ha haN 2
  have hs (z : ℂ) (h : ‖z‖ ≤ N) : |(z ^ 2).re| ≤ N ^ 2 := by
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) h 2
  have hp := mul_le_mul_of_nonneg_left (sub_le_sub ((abs_le.mp (hs l hl.2)).2)
    ((abs_le.mp (hs m hm.2)).1)) hq
  have hcost (z : ℂ) (h : ‖z‖ ≤ N) : max 0 (-(z ^ 2).re) ≤ N ^ 2 :=
    max_le (sq_nonneg _) (neg_le.mpr (abs_le.mp (hs z h)).1)
  have hpl := mul_le_mul_of_nonneg_left (hcost l hl.2) (by linarith only [hq] : 0 ≤ 2 * q + 1)
  have hdecay := mul_le_mul_of_nonneg_right hm.1 (mul_nonneg hc.le (sq_nonneg q))
  have he := norm_gridBarrierTransform_add_cell_oriented h M c q hc hq hh S J left hS hJ lam mu
  refine he.trans ?_
  change (4 / a + 4 / m.re) * Real.exp (a * M + 4 * a ^ 2 - m.re * c * q ^ 2 +
        q * ((l ^ 2).re - (m ^ 2).re) + (2 * q + 1) * max 0 (-(l ^ 2).re) +
        max 0 (-(m ^ 2).re)) ≤ _
  conv_rhs => rw [mul_assoc, ← Real.exp_add]
  refine mul_le_mul ?_ (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le (by positivity)
  · calc
      4 / a + 4 / m.re ≤ 4 / r + 4 / r :=
        add_le_add (div_le_div_of_nonneg_left (by norm_num) hr har)
          (div_le_div_of_nonneg_left (by norm_num) hr hm.1)
      _ = 8 / r := by ring
  · dsimp only [C]
    nlinarith only [haM, hasq, hp, hpl, hcost m hm.2, hdecay, sq_nonneg N]

end FPPFluctuations.Landscape.Transition
