module

public import FPPFluctuations.Landscape.Main.Transition.Window.WindowAnalytic
public import FPPFluctuations.Landscape.Main.Transition.Contour.Barrier
public import FPPFluctuations.Landscape.Main.Transition.Tail.WindowBounds
public import KPZDirectedLandscape.Frozen.Defs.ScatterContour
import FPPFluctuations.Landscape.Main.Transition.Contour.Estimates
import FPPFluctuations.Landscape.Main.Transition.Tail.CellEstimate
import FPPFluctuations.Landscape.Main.Transition.Tail.Reflection
import FPPFluctuations.Landscape.Main.Transition.Tail.WedgeAnalytic

/-! Summing the finite-cell estimates from the origin proves the uniform
finite-wedge bounds of landscape.tex lines 632–663. -/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace FPPFluctuations.Landscape.Transition

open KPZDirectedLandscape

private theorem norm_gridBarrierTransform_le_tail_sum (h : ℝ → ℝ) (S : Finset ℝ)
    (lam mu : RightHalfPlane) (E : ℕ → ℝ) (hE : Summable E) (hnn : ∀ n, 0 ≤ E n)
    (K : ℝ) (hbase : ‖gridBarrierTransform h (tailGridAt S 0) lam mu‖ ≤ K)
    (hcell : ∀ (n : ℕ) (I J : Finset ℝ) (left : Bool),
      (∀ x ∈ I, if left then x ∈ Icc (-(n : ℝ)) ((n : ℝ) + 1) else x ∈ Icc (-(n : ℝ)) n) →
      (∀ x ∈ J, if left then x ∈ Ico (-(n : ℝ) - 1) (-(n : ℝ)) else x ∈ Ioc (n : ℝ) ((n : ℝ) + 1)) →
      ‖gridBarrierTransform h (I ∪ J) lam mu - gridBarrierTransform h I lam mu‖ ≤ E n) :
    ‖gridBarrierTransform h S lam mu‖ ≤ K + 2 * ∑' n, E n := by
  classical
  have hn (n : ℕ) :
      ‖gridBarrierTransform h (tailGridAt S n) lam mu‖ ≤ K + 2 * ∑ j ∈ Finset.range n, E j := by
    induction n with
    | zero => simpa only [Finset.range_zero, Finset.sum_empty, mul_zero, add_zero] using hbase
    | succ n ih =>
      have hi := norm_tailGridAt_succ_sub_le h S lam mu n (E n) (hcell n)
      calc
        _ ≤ ‖gridBarrierTransform h (tailGridAt S (n + 1)) lam mu -
                gridBarrierTransform h (tailGridAt S n) lam mu‖ +
              ‖gridBarrierTransform h (tailGridAt S n) lam mu‖ := norm_le_norm_sub_add _ _
        _ ≤ 2 * E n + (K + 2 * ∑ j ∈ Finset.range n, E j) := add_le_add hi ih
        _ = _ := by rw [Finset.sum_range_succ]; ring
  obtain ⟨n, hn'⟩ := exists_nat_ge (∑ x ∈ S, |x|)
  have hfull : tailGridAt S n = S := by
    apply Finset.filter_eq_self.mpr
    intro x hx
    exact abs_le.mp ((Finset.single_le_sum (f := fun x => |x|) (fun _ _ => abs_nonneg _) hx).trans hn')
  rw [← hfull]
  exact (hn n).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (hE.sum_le_tsum (Finset.range n) (fun j _ => hnn j)) (by norm_num)))

private theorem norm_tailGridAt_zero_le (h : ℝ → ℝ) (S : Finset ℝ) (M : ℝ)
    (hM : h 0 ≤ M) (lam mu : RightHalfPlane) :
    ‖gridBarrierTransform h (tailGridAt S 0) lam mu‖ ≤
      Real.exp (((lam : ℂ).re + (mu : ℂ).re) * M) / ((lam : ℂ).re + (mu : ℂ).re) := by
  apply norm_gridBarrierTransform_zero_base h _ _ M hM lam mu
  intro x hx
  have hb : x ∈ Icc (-(0 : ℝ)) 0 := by
    simpa only [Nat.cast_zero] using (Finset.mem_filter.mp hx).2
  exact le_antisymm hb.2 (by simpa only [neg_zero] using hb.1)

private noncomputable def tailWedgeHeight (w : FiniteWedge) (M c x : ℝ) : ℝ := by
  classical
  exact if hx : x ∈ w.sites then w.height ⟨x, hx⟩ else M - c * x ^ 2

private theorem tailWedgeHeight_le (w : FiniteWedge) (M c : ℝ)
    (hw : barrier_below_parabola (.inl w) M c) (x : ℝ) :
    tailWedgeHeight w M c x ≤ M - c * x ^ 2 := by
  classical
  unfold tailWedgeHeight
  split_ifs with hx
  · exact hw ⟨x, hx⟩
  · exact le_rfl

private theorem wedgeTransform_eq_tailGrid (w : FiniteWedge) (M c : ℝ)
    (lam mu : RightHalfPlane) :
    wedgeTransform w lam mu = gridBarrierTransform (tailWedgeHeight w M c) w.sites lam mu := by
  classical
  rw [gridBarrierTransform, dite_eq_left w.nonempty]
  congr 1
  cases w with
  | mk sites hne height =>
    simp only [tailWedgeHeight, dite_eq_left (Subtype.property _)]

theorem wedgeTransform_analytic_and_bound (c : ℝ) (hc : 0 < c) :
    (∀ (f : FiniteWedge) (lam mu : RightHalfPlane),
      halfPlaneHolomorphic (fun z => wedgeTransform f z mu) ∧
        halfPlaneHolomorphic (wedgeTransform f lam)) ∧
    (∀ (M : ℝ) (L U : Set RightHalfPlane), IsCompact L → IsCompact U →
      ∃ K : ℝ, ∀ (f : FiniteWedge), barrier_below_parabola (.inl f) M c →
        ∀ lam ∈ L, ∀ mu ∈ U, ‖wedgeTransform f lam mu‖ ≤ K) ∧
    ∃ Cb C : ℝ, 0 < Cb ∧ 0 < C ∧
      ∀ (M : ℝ) (f : FiniteWedge), barrier_below_parabola (.inl f) M c →
      ∀ u v : ℝ,
        let a := (scatterContour u).val.re + (scatterContour v).val.re
        ‖wedgeTransform f (scatterContour u) (scatterContour v)‖ ≤
          Cb * Real.exp (a * M + C * a ^ 2) := by
  refine ⟨wedgeTransform_tail_holomorphic, ?_, ?_⟩
  · intro M L U hL hU
    obtain ⟨A, d, B, hA, hd, _, hcell⟩ := norm_gridBarrierTransform_add_cell_le_compact (M := M)
      hc L U hL hU
    obtain ⟨r, N, hr, _, htilt⟩ := tail_compact_tilt_bounds L U hL hU
    let E (n : ℕ) := A * Real.exp (-d * (n : ℝ) ^ 2 + B * ((n : ℝ) + 1))
    let K := Real.exp (2 * N * |M|) / r
    refine ⟨K + 2 * ∑' n, E n, ?_⟩
    intro f hf lam hlam mu hmu
    let h := tailWedgeHeight f M c
    have hh := tailWedgeHeight_le f M c hf
    let a := (lam : ℂ).re + (mu : ℂ).re
    have hl := htilt lam (Or.inl hlam)
    have hm := htilt mu (Or.inr hmu)
    have ha : 0 < a := add_pos lam.property mu.property
    have har : r ≤ a := by dsimp [a]; linarith only [hl.1, hm.1, hr]
    have hre (z : ℂ) : z.re ≤ ‖z‖ := (le_abs_self _).trans (Complex.abs_re_le_norm _)
    have haN : a ≤ 2 * N := by
      dsimp [a]
      linarith only [hre lam, hre mu, hl.2, hm.2]
    have haM : a * M ≤ 2 * N * |M| :=
      (mul_le_mul_of_nonneg_left (le_abs_self _) ha.le).trans
        (mul_le_mul_of_nonneg_right haN (abs_nonneg _))
    have hbase := norm_tailGridAt_zero_le h f.sites M (by simpa using hh 0) lam mu
    have hb : Real.exp (a * M) / a ≤ K := by
      exact ((div_le_div_iff_of_pos_right ha).mpr (Real.exp_le_exp.mpr haM)).trans
        (div_le_div_of_nonneg_left (Real.exp_pos _).le hr har)
    rw [wedgeTransform_eq_tailGrid f M c]
    exact norm_gridBarrierTransform_le_tail_sum h f.sites lam mu E
      (summable_tail_cellMajorant A d B hA.le hd) (fun _ => by dsimp [E]; positivity) K
      (hbase.trans hb) (fun n I J left hi hj =>
        hcell h hh n (Nat.cast_nonneg _) I J left hi hj lam hlam mu hmu)
  · obtain ⟨C, hC, hcell⟩ := norm_gridBarrierTransform_add_cell_le
    obtain ⟨_, _, _, _, hcontour⟩ := scatterContour_estimates
    let E (n : ℕ) := C * Real.exp (-(c * (n : ℝ) ^ 2))
    have hE : Summable E := by
      convert summable_tail_cellMajorant C c 0 hC.le hc using 1
      funext n
      simp only [E, zero_mul, add_zero, neg_mul]
    have hnn (n : ℕ) : 0 ≤ E n := by dsimp [E]; positivity
    have ht : 0 ≤ ∑' n, E n := tsum_nonneg hnn
    refine ⟨1 + 2 * ∑' n, E n, C, by linarith only [ht], hC, ?_⟩
    intro M f hf u v
    dsimp only
    let lam := scatterContour u
    let mu := scatterContour v
    let a := (lam : ℂ).re + (mu : ℂ).re
    let R := Real.exp (a * M + C * a ^ 2)
    let h := tailWedgeHeight f M c
    have hh := tailWedgeHeight_le f M c hf
    have h₁ : 1 ≤ lam.val.re := (hcontour u).1
    have h₂ : 1 ≤ mu.val.re := (hcontour v).1
    have ha : 1 ≤ a := by dsimp only [a]; linarith only [h₁, h₂]
    have hb : Real.exp (a * M) / a ≤ R := by
      calc
        _ ≤ Real.exp (a * M) / 1 :=
          div_le_div_of_nonneg_left (Real.exp_pos _).le zero_lt_one ha
        _ ≤ R := by
          rw [div_one]
          exact Real.exp_le_exp.mpr (le_add_of_nonneg_right (mul_nonneg hC.le (sq_nonneg _)))
    rw [wedgeTransform_eq_tailGrid f M c]
    have hg := norm_gridBarrierTransform_le_tail_sum h f.sites lam mu (fun n => R * E n)
      (hE.mul_left R) (fun n => mul_nonneg (Real.exp_pos _).le (hnn n)) R
      ((norm_tailGridAt_zero_le h f.sites M (by simpa using hh 0) lam mu).trans hb) ?_
    · change _ ≤ (1 + 2 * ∑' n, E n) * R
      refine hg.trans_eq ?_
      rw [tsum_mul_left]
      ring
    · intro n I J left hi hj
      have hh' := hcell h M c n hc (Nat.cast_nonneg _) hh I J left hi hj u v
      refine hh'.trans ?_
      have htilt : 1 ≤ if left then lam.val.re else mu.val.re := by
        cases left
        · exact h₂
        · exact h₁
      have hdecay := mul_le_mul_of_nonneg_right htilt (mul_nonneg hc.le (sq_nonneg (n : ℝ)))
      change C * Real.exp (a * M + C * a ^ 2 -
        (if left then lam.val.re else mu.val.re) * c * (n : ℝ) ^ 2) ≤ R * E n
      unfold R E
      conv_rhs => rw [← mul_assoc, mul_comm (Real.exp _) C, mul_assoc, ← Real.exp_add]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [hdecay])) hC.le

end FPPFluctuations.Landscape.Transition
