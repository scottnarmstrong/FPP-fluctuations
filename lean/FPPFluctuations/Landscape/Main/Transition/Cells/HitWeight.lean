module

public import KPZDirectedLandscape.Brownian.Glue.Law
public import KPZDirectedLandscape.Frozen.Defs.RightHalfPlane
import FPPFluctuations.Landscape.Main.Transition.Window.WindowMaximum
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Prod

/-! Absolute integrability of a finite hit indicator times the two endpoint
exponentials. The finite height bound cuts off the upper Lebesgue tail. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace FPPFluctuations.Landscape.Transition

open KPZDirectedLandscape

noncomputable def cellPathHit (h : ℝ → ℝ) (S : Finset ℝ) (a l r : ℝ)
    (lam mu : RightHalfPlane) (c : ℂ) (z : ℝ) (B : C(ℝ, ℝ)) : ℂ := by
  classical
  exact if ∃ x : S, z + B ((x : ℝ) - a) ≤ h x then
    Complex.exp ((lam : ℂ) * (z + B (l - a)) + (mu : ℂ) * (z + B (r - a)) + c)
  else 0

theorem measurable_cellPathHit (h : ℝ → ℝ) (S : Finset ℝ) (a l r : ℝ)
    (lam mu : RightHalfPlane) (c : ℂ) :
    Measurable (Function.uncurry (cellPathHit h S a l r lam mu c)) := by
  classical
  let V (t : ℝ) (p : ℝ × C(ℝ, ℝ)) := p.1 + p.2 (t - a)
  have hv (t : ℝ) : Measurable (V t) :=
    measurable_fst.add ((ContinuousMap.measurable_eval (t - a)).comp measurable_snd)
  apply Measurable.ite
  · rw [← Set.iUnion_ofPred]
    exact MeasurableSet.iUnion fun x : S => measurableSet_le (hv x) measurable_const
  · simp only [← Complex.ofReal_add]
    exact (((measurable_const.mul (Complex.continuous_ofReal.measurable.comp (hv l))).add
      (measurable_const.mul (Complex.continuous_ofReal.measurable.comp (hv r)))).add
        measurable_const).cexp
  · exact measurable_const

theorem integrable_cellPathHit (h : ℝ → ℝ) (S : Finset ℝ) (a l r : ℝ)
    (lam mu : RightHalfPlane) (c : ℂ) :
    let W := (Brownian.brownianLaw 2 0 : Measure C(ℝ, ℝ))
    let F := cellPathHit h S a l r lam mu c
    (∀ z, Integrable (F z) W) ∧ Integrable (Function.uncurry F) (volume.prod W) := by
  classical
  dsimp only
  let W := (Brownian.brownianLaw 2 0 : Measure C(ℝ, ℝ))
  let F := cellPathHit h S a l r lam mu c
  let T := insert l (insert r S)
  let R : ℝ≥0 := ⟨∑ t ∈ T, |t - a|, Finset.sum_nonneg fun _ _ => abs_nonneg _⟩
  let P := windowPathBound R
  let H := ∑ x ∈ S, |h x|
  let b := (lam : ℂ).re + (mu : ℂ).re
  have hb : 0 < b := add_pos lam.property mu.property
  have hm := measurable_cellPathHit h S a l r lam mu c
  have hP (B : C(ℝ, ℝ)) (t : ℝ) (ht : t ∈ T) : |B (t - a)| ≤ P B := by
    refine abs_eval_le_windowPathBound R B (abs_le.mp ?_)
    exact Finset.single_le_sum (f := fun t => |t - a|) (fun _ _ => abs_nonneg _) ht
  have hh (x : S) : h x ≤ H :=
    (le_abs_self _).trans (Finset.single_le_sum (f := fun x => |h x|)
      (fun _ _ => abs_nonneg _) x.property)
  have hcut (z : ℝ) (B : C(ℝ, ℝ)) (hx : ∃ x : S, z + B ((x : ℝ) - a) ≤ h x) :
      z ≤ H + P B := by
    obtain ⟨x, hx⟩ := hx
    have hp := hP B x (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem x.property))
    linarith [(abs_le.mp hp).1, hh x]
  have hnorm (z : ℝ) (B : C(ℝ, ℝ)) : ‖F z B‖ ≤
      Real.exp (b * z) * (Real.exp c.re * Real.exp (b * P B)) := by
    unfold F cellPathHit
    split_ifs
    · rw [Complex.norm_exp, ← Real.exp_add, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      simp only [← Complex.ofReal_add, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        mul_zero, sub_zero, b]
      have hl := mul_le_mul_of_nonneg_left
        ((le_abs_self _).trans (hP B l (Finset.mem_insert_self _ _))) lam.property.le
      have hr := mul_le_mul_of_nonneg_left
        ((le_abs_self _).trans (hP B r (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))))
        mu.property.le
      linarith only [hl, hr]
    · rw [norm_zero]
      positivity
  have hzero (z : ℝ) (B : C(ℝ, ℝ)) (hz : z ∉ Iic (H + P B)) : F z B = 0 := by
    exact ite_eq_right fun hx => hz (hcut z B hx)
  let G (p : ℝ × C(ℝ, ℝ)) :=
    (Iic (H + P p.2)).indicator (fun z => Real.exp (b * z) *
      (Real.exp c.re * Real.exp (b * P p.2))) p.1
  have hmG : Measurable G := by
    have hset : MeasurableSet {p : ℝ × C(ℝ, ℝ) | p.1 ≤ H + P p.2} :=
      measurableSet_le measurable_fst
        (measurable_const.add ((measurable_windowPathBound R).comp measurable_snd))
    exact (((Real.continuous_exp.measurable.comp (measurable_const.mul measurable_fst)).mul
      (measurable_const.mul (Real.continuous_exp.measurable.comp
        (measurable_const.mul ((measurable_windowPathBound R).comp measurable_snd))))).indicator hset)
  have hG (B : C(ℝ, ℝ)) : Integrable (fun z : ℝ => G (z, B)) volume := by
    dsimp only [G]
    apply (integrable_indicator_iff measurableSet_Iic).mpr
    exact (integrableOn_exp_mul_Iic hb _).mul_const _
  have hGnorm (B : C(ℝ, ℝ)) :
      (∫ z, ‖G (z, B)‖) = (Real.exp (b * H) * Real.exp c.re / b) *
        Real.exp ((2 * b) * P B) := by
    have hnn (z : ℝ) : 0 ≤ G (z, B) := by
      dsimp only [G]
      exact indicator_nonneg (fun _ _ => by positivity) z
    simp_rw [Real.norm_of_nonneg (hnn _)]
    dsimp only [G]
    rw [integral_indicator measurableSet_Iic, integral_mul_const, integral_exp_mul_Iic hb,
      mul_add, Real.exp_add, show 2 * b * P B = b * P B + b * P B by ring, Real.exp_add]
    ring
  constructor
  · intro z
    refine (((integrable_exp_windowPathBound R b).const_mul (Real.exp c.re)).const_mul
      (Real.exp (b * z))).mono' (hm.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable ?_
    exact Eventually.of_forall (hnorm z)
  · have hi : Integrable G (volume.prod W) := by
      refine (integrable_prod_iff' hmG.aestronglyMeasurable).mpr
        ⟨Eventually.of_forall hG, ?_⟩
      simp_rw [hGnorm]
      exact (integrable_exp_windowPathBound R (2 * b)).const_mul _
    refine hi.mono' hm.aestronglyMeasurable (Eventually.of_forall fun p => ?_)
    obtain ⟨z, B⟩ := p
    change ‖F z B‖ ≤ G (z, B)
    dsimp only [G]
    by_cases hz : z ∈ Iic (H + P B)
    · rw [indicator_of_mem hz]
      exact hnorm z B
    · rw [hzero z B hz, norm_zero, indicator_of_notMem hz]

end FPPFluctuations.Landscape.Transition
