module

public import FPPFluctuations.Landscape.Main.Rank.Uniform.ContactDecay
public import FPPFluctuations.Landscape.Main.Rank.Finite.GridTest
import FPPFluctuations.Landscape.Main.Rank.Derivative.Partial
import FPPFluctuations.Landscape.Main.Rank.Ratio.SideOrder
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Interpolation of grid heights and integration of the relative derivative bounds
in the proof of Proposition 4.1 (ls:499–502). -/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace FPPFluctuations.Landscape.Rank

private theorem rank_compare_line_hasDerivAt {ι : Type*} [Fintype ι] [DecidableEq ι]
    (F : (ι → ℝ) → ℝ) (P : (ι → ℝ) → ι → ℝ)
    (hP : ∀ i, Continuous fun v => P v i)
    (hpart : ∀ v i, HasDerivAt (fun z => F (Function.update v i z)) (P v i) (v i))
    (a d : ι → ℝ) (t : ℝ) :
    HasDerivAt (fun u => F (fun i => a i + u * d i))
      (∑ i, P (fun j => a j + t * d j) i * d i) t := by
  classical
  let v (s : Finset ι) (u : ℝ) (i : ι) := a i + (if i ∈ s then u else t) * d i
  have ht (s) : v s t = fun i => a i + t * d i := by
    funext i
    simp [v]
  have hstep (i : ι) (s : Finset ι) (hi : i ∉ s) (u : ℝ) :
      ∃ w ∈ uIcc t u, F (v (insert i s) u) - F (v s u) =
        (P (Function.update (v s u) i (a i + w * d i)) i * d i) * (u - t) := by
    let V (w : ℝ) := Function.update (v s u) i (a i + w * d i)
    have hVt : V t = v s u := by
      funext j
      by_cases hj : j = i
      · subst j
        simp [V, v, hi]
      · simp [V, Function.update_of_ne hj]
    have hVu : V u = v (insert i s) u := by
      funext j
      by_cases hj : j = i
      · subst j
        simp [V, v]
      · simp [V, v, hj]
    have hd (w : ℝ) : HasDerivAt (fun z => F (V z)) (P (V w) i * d i) w := by
      have ha : HasDerivAt (fun z : ℝ => a i + z * d i) (d i) w := by
        simpa using ((hasDerivAt_id w).mul_const (d i)).const_add (a i)
      have hd' := (hpart (V w) i)
      have hw : V w i = a i + w * d i := Function.update_self ..
      rw [hw] at hd'
      convert hd'.comp w ha using 1
      funext z
      simp only [Function.comp_apply, V, Function.update_idem]
    change ∃ w ∈ uIcc t u, F (v (insert i s) u) - F (v s u) =
      (P (V w) i * d i) * (u - t)
    rw [← hVt, ← hVu]
    rcases lt_trichotomy t u with h | rfl | h
    · obtain ⟨w, hw, he⟩ := exists_hasDerivAt_eq_slope (f := fun z => F (V z))
        (f' := fun w => P (V w) i * d i) h
        (fun z _ => (hd z).continuousAt.continuousWithinAt) (fun z _ => hd z)
      exact ⟨w, by simpa only [uIcc_of_le h.le] using Ioo_subset_Icc_self hw,
        ((eq_div_iff (sub_ne_zero.mpr h.ne')).mp he).symm⟩
    · exact ⟨t, left_mem_uIcc, by simp only [sub_self, mul_zero]⟩
    · obtain ⟨w, hw, he⟩ := exists_hasDerivAt_eq_slope (f := fun z => F (V z))
        (f' := fun w => P (V w) i * d i) h
        (fun z _ => (hd z).continuousAt.continuousWithinAt) (fun z _ => hd z)
      refine ⟨w, by simpa only [uIcc_of_ge h.le] using Ioo_subset_Icc_self hw, ?_⟩
      have he' := (eq_div_iff (sub_ne_zero.mpr h.ne')).mp he
      linear_combination he'
  have hind (s : Finset ι) :
      HasDerivAt (fun u => F (v s u)) (∑ i ∈ s, P (v s t) i * d i) t := by
    induction s using Finset.induction_on with
    | empty =>
      simpa only [v, Finset.notMem_empty, ite_false, Finset.sum_empty] using
        hasDerivAt_const t (F (fun i => a i + t * d i))
    | @insert i s hi ih =>
      choose w hw he using hstep i s hi
      have hwt : Tendsto w (𝓝[≠] t) (𝓝 t) := by
        apply tendsto_nhdsWithin_of_tendsto_nhds
        refine tendsto_const_nhds.congr_dist ?_
        have hu : Tendsto (fun u : ℝ => dist u t) (𝓝 t) (𝓝 0) := by
          have h := ((continuous_id.dist (continuous_const (y := t))).continuousAt
            (x := t)).tendsto
          simpa only [id_eq, dist_self] using h
        refine tendsto_const_nhds.squeeze hu (fun _ => dist_nonneg) (fun u => ?_)
        rw [dist_comm t (w u), Real.dist_eq, Real.dist_eq]
        exact abs_sub_left_of_mem_uIcc (hw u)
      have hv : Tendsto (fun u => Function.update (v s u) i (a i + w u * d i))
          (𝓝[≠] t) (𝓝 (v s t)) := by
        apply tendsto_pi_nhds.mpr
        intro j
        by_cases hj : j = i
        · subst j
          simpa [v] using (hwt.mul_const (d i)).const_add (a i)
        · simp only [Function.update_of_ne hj, v]
          split
          · exact ((continuous_const.add (continuous_id.mul continuous_const)).continuousAt
              (x := t)).tendsto.mono_left nhdsWithin_le_nhds
          · exact tendsto_const_nhds
      have hp := ((hP i).continuousAt.tendsto.comp hv).mul_const (d i)
      have hs := ih.tendsto_slope
      rw [hasDerivAt_iff_tendsto_slope, Finset.sum_insert hi, ht (insert i s), ← ht s]
      apply (hp.add hs).congr'
      filter_upwards [self_mem_nhdsWithin] with u hu
      have hne : u - t ≠ 0 := sub_ne_zero.mpr hu
      simp only [Function.comp_apply, slope_def_module, smul_eq_mul]
      rw [show v (insert i s) t = v s t from (ht _).trans (ht _).symm]
      rw [← div_eq_inv_mul, ← div_eq_inv_mul, ← mul_div_cancel_right₀
        (P (Function.update (v s u) i (a i + w u * d i)) i * d i) hne, ← he u, ← add_div]
      congr 1
      ring
  simpa only [v, Finset.mem_univ, ite_true] using hind Finset.univ

private noncomputable def rankComparePartial (lam nu : PositiveParameter) {J : Finset ℝ}
    (g : J → ℝ) (x : J) : ℝ :=
  Real.exp ((x : ℝ) * (lam.1 ^ 2 - nu.1 ^ 2)) *
    rankGridSide .left lam x J g (g x) * rankGridSide .right nu x J g (g x)

private theorem rank_compare_partial_pos (lam nu : PositiveParameter) {J : Finset ℝ}
    (g : J → ℝ) (x : J) : 0 < rankComparePartial lam nu g x :=
  mul_pos (mul_pos (Real.exp_pos _) (rank_gridSide_pos .left lam x J g (g x)))
    (rank_gridSide_pos .right nu x J g (g x))

private theorem rank_compare_partial_factor (lam nu alpha : PositiveParameter) (J : Finset ℝ)
    (g : C(ℝ, ℝ)) (x : J) :
    rankComparePartial lam nu (fun j => g j) x =
      rankGridRatioProduct lam nu alpha J g x * rankComparePartial alpha alpha (fun j => g j) x := by
  unfold rankComparePartial rankGridRatioProduct
  rw [sub_self, mul_zero, Real.exp_zero, one_mul]
  have hl := (rank_gridSide_pos .left alpha x J (fun j => g j) (g x)).ne'
  have hr := (rank_gridSide_pos .right alpha x J (fun j => g j) (g x)).ne'
  field_simp

private theorem rank_compare_grid_line_integral (lam nu : PositiveParameter) (J : Finset ℝ)
    (g₀ g₁ : C(ℝ, ℝ)) :
    let v := fun t : ℝ => g₀ + t • (g₁ - g₀)
    (∫ t in (0 : ℝ)..1, ∑ j : J, rankComparePartial lam nu (fun k => v t k) j * (g₁ j - g₀ j)) =
      (rankGridTest lam nu J (fun j => g₁ j)).toReal - (rankGridTest lam nu J (fun j => g₀ j)).toReal := by
  dsimp only [ContinuousMap.add_apply, ContinuousMap.smul_apply, ContinuousMap.sub_apply, smul_eq_mul]
  have hc : Continuous (fun t : ℝ => ∑ j : J, rankComparePartial lam nu
      (fun k => g₀ k + t * (g₁ k - g₀ k)) j * (g₁ j - g₀ j)) := by
    exact continuous_finsetSum _ fun j _ =>
      ((rank_continuous_gridTest_partial lam nu J j).comp
        (continuous_pi fun k => continuous_const.add (continuous_id.mul continuous_const))).mul
          continuous_const
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := 0) (b := 1) (fun t _ => rank_compare_line_hasDerivAt
      (fun g => (rankGridTest lam nu J g).toReal) (rankComparePartial lam nu)
      (rank_continuous_gridTest_partial lam nu J) (rank_hasDerivAt_gridTest_update lam nu J)
      (fun j => g₀ j) (fun j => g₁ j - g₀ j) t) (hc.intervalIntegrable 0 1)
  simpa [ContinuousMap.add_apply, ContinuousMap.smul_apply, ContinuousMap.sub_apply, smul_eq_mul]
    using he

/-- A relative bound on changing-site derivatives integrates to the same grid increment bound. -/
theorem rank_grid_increment_comparison (lam nu alpha : PositiveParameter) (J : Finset ℝ)
    (g₀ g₁ : C(ℝ, ℝ)) (hle : ∀ y, g₀ y ≤ g₁ y) (v ε : ℝ)
    (hbound : ∀ t ∈ Icc (0 : ℝ) 1, ∀ j : J, g₀ j < g₁ j →
      |rankGridRatioProduct lam nu alpha J (g₀ + t • (g₁ - g₀)) j - v| ≤ ε) :
    let Δ := fun a b => (rankGridTest a b J (fun j => g₁ j)).toReal -
      (rankGridTest a b J (fun j => g₀ j)).toReal
    0 ≤ Δ alpha alpha ∧ |Δ lam nu - v * Δ alpha alpha| ≤ ε * Δ alpha alpha := by
  let w (t : ℝ) := g₀ + t • (g₁ - g₀)
  let F (a b : PositiveParameter) (t : ℝ) :=
    ∑ j : J, rankComparePartial a b (fun k => w t k) j * (g₁ j - g₀ j)
  have hc (a b) : Continuous (F a b) := by
    apply continuous_finsetSum
    intro j _
    apply Continuous.mul _ continuous_const
    apply (rank_continuous_gridTest_partial a b J j).comp
    exact continuous_pi fun k => by
      change Continuous (fun t : ℝ => g₀ k + t * (g₁ k - g₀ k))
      fun_prop
  have hpos (t : ℝ) : 0 ≤ F alpha alpha t :=
    Finset.sum_nonneg fun j _ =>
      mul_nonneg (rank_compare_partial_pos alpha alpha _ j).le (sub_nonneg.mpr (hle j))
  have hsum (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      (v - ε) * F alpha alpha t ≤ F lam nu t ∧
        F lam nu t ≤ (v + ε) * F alpha alpha t := by
    have hterm (j : J) :
        (v - ε) * (rankComparePartial alpha alpha (fun k => w t k) j * (g₁ j - g₀ j)) ≤
          rankComparePartial lam nu (fun k => w t k) j * (g₁ j - g₀ j) ∧
        rankComparePartial lam nu (fun k => w t k) j * (g₁ j - g₀ j) ≤
          (v + ε) * (rankComparePartial alpha alpha (fun k => w t k) j * (g₁ j - g₀ j)) := by
      rcases (hle j).lt_or_eq with hj | hj
      · have hb' := abs_le.mp (hbound t ht j hj)
        rw [rank_compare_partial_factor lam nu alpha J (w t) j, mul_assoc]
        have hn := mul_nonneg (rank_compare_partial_pos alpha alpha (fun k => w t k) j).le
          (sub_nonneg.mpr (hle j))
        exact ⟨mul_le_mul_of_nonneg_right (by linarith only [hb'.1]) hn,
          mul_le_mul_of_nonneg_right (by linarith only [hb'.2]) hn⟩
      · simp only [← hj, sub_self, mul_zero, le_refl, and_self]
    constructor <;> simp only [F, Finset.mul_sum]
    · exact Finset.sum_le_sum fun j _ => (hterm j).1
    · exact Finset.sum_le_sum fun j _ => (hterm j).2
  have hlow := intervalIntegral.integral_mono_on (μ := volume) zero_le_one
    (((hc alpha alpha).const_mul (v - ε)).intervalIntegrable 0 1)
    ((hc lam nu).intervalIntegrable 0 1) fun t ht => (hsum t ht).1
  have hupp := intervalIntegral.integral_mono_on (μ := volume) zero_le_one
    ((hc lam nu).intervalIntegrable 0 1)
    (((hc alpha alpha).const_mul (v + ε)).intervalIntegrable 0 1)
    fun t ht => (hsum t ht).2
  rw [intervalIntegral.integral_const_mul] at hlow hupp
  have hnon := intervalIntegral.integral_nonneg (μ := volume) zero_le_one fun t _ => hpos t
  have hI (a b : PositiveParameter) :
      (∫ t in (0 : ℝ)..1, F a b t) =
        (rankGridTest a b J (fun j => g₁ j)).toReal - (rankGridTest a b J (fun j => g₀ j)).toReal :=
    rank_compare_grid_line_integral a b J g₀ g₁
  dsimp only
  rw [← hI lam nu, ← hI alpha alpha]
  change 0 ≤ (∫ t in (0 : ℝ)..1, F alpha alpha t) ∧
    |(∫ t in (0 : ℝ)..1, F lam nu t) - v * (∫ t in (0 : ℝ)..1, F alpha alpha t)| ≤
      ε * (∫ t in (0 : ℝ)..1, F alpha alpha t)
  exact ⟨hnon, abs_le.mpr ⟨by linarith only [hlow], by linarith only [hupp]⟩⟩

end FPPFluctuations.Landscape.Rank
