module

public import FPPFluctuations.Landscape.Main.Transition.Cells.RightCell
import FPPFluctuations.Landscape.Main.Transition.Tail.FirstHit
import KPZDirectedLandscape.Brownian.Fdd.Symmetry
import KPZDirectedLandscape.Brownian.Window.Independence
import Mathlib.Probability.Independence.Integration

/-! Splitting the cell integral at its spatial anchor, and reversing the old side. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace FPPFluctuations.Landscape.Transition

open KPZDirectedLandscape

private noncomputable abbrev W := (Brownian.brownianLaw 2 0 : Measure C(ℝ, ℝ))

private theorem wiener : Brownian.is_two_sided_wiener₂ (Brownian.brownianLaw 2 0) :=
  Brownian.is_two_sided_brownian_brownianLaw 2 0

/-- Old-height avoidance with the normalized exponential at the left endpoint. -/
noncomputable def tailOldWeight (h : ℝ → ℝ) (S : Finset ℝ) (q : ℝ) (T : ℝ≥0)
    (lam : RightHalfPlane) (z : ℝ) (f : C(ℝ, ℝ)) : ℂ := by
  classical
  exact if ∀ x ∈ S, h x < z + (f (x - q) - f 0) then
    Complex.exp ((lam : ℂ) * (z + (f (-(T : ℝ)) - f 0)) - (T : ℝ) * (lam : ℂ) ^ 2)
  else 0

/-- New-height hit with the normalized exponential at the right endpoint. -/
noncomputable def tailNewWeight (h : ℝ → ℝ) (J : Finset ℝ) (q : ℝ)
    (mu : RightHalfPlane) (z : ℝ) (f : C(ℝ, ℝ)) : ℂ := by
  classical
  exact if ∃ x ∈ J, z + (f (x - q) - f 0) ≤ h x then
    Complex.exp ((mu : ℂ) * (z + (f 1 - f 0)) - (mu : ℂ) ^ 2)
  else 0

theorem measurable_tailNewWeight (h : ℝ → ℝ) (J : Finset ℝ) (q : ℝ)
    (mu : RightHalfPlane) :
    Measurable (Function.uncurry (tailNewWeight h J q mu)) := by
  classical
  let V (t : ℝ) (p : ℝ × C(ℝ, ℝ)) := p.1 + (p.2 t - p.2 0)
  have hv (t : ℝ) : Measurable (V t) :=
    measurable_fst.add (((ContinuousMap.measurable_eval t).comp measurable_snd).sub
      ((ContinuousMap.measurable_eval 0).comp measurable_snd))
  unfold Function.uncurry tailNewWeight
  apply Measurable.ite
  · rw [show {p : ℝ × C(ℝ, ℝ) | ∃ x ∈ J, V (x - q) p ≤ h x} =
        ⋃ x : J, {p | V (x - q) p ≤ h x} by
      ext p
      simp only [mem_iUnion, mem_ofPred_eq]
      exact ⟨fun ⟨x, hx, hp⟩ => ⟨⟨x, hx⟩, hp⟩, fun ⟨x, hp⟩ => ⟨x, x.property, hp⟩⟩]
    exact MeasurableSet.iUnion fun x => measurableSet_le (hv _) measurable_const
  · simp only [← Complex.ofReal_sub, ← Complex.ofReal_add]
    exact Complex.continuous_exp.measurable.comp
      ((measurable_const.mul (Complex.continuous_ofReal.measurable.comp (hv 1))).sub_const _)
  · exact measurable_const

theorem integrable_tailNewWeight (h : ℝ → ℝ) (J : Finset ℝ) (q : ℝ)
    (mu : RightHalfPlane) (z : ℝ) :
    Integrable (tailNewWeight h J q mu z) (Brownian.brownianLaw 2 0 : Measure C(ℝ, ℝ)) := by
  classical
  let A : Set C(ℝ, ℝ) := {f | ∃ x ∈ J, z + (f (x - q) - f 0) ≤ h x}
  have hA : MeasurableSet A := by
    rw [show A = ⋃ x : J, {f | z + (f (x - q) - f 0) ≤ h x} by
      ext f
      simp only [A, mem_iUnion, mem_ofPred_eq]
      exact ⟨fun ⟨x, hx, hp⟩ => ⟨⟨x, hx⟩, hp⟩, fun ⟨x, hp⟩ => ⟨x, x.property, hp⟩⟩]
    exact MeasurableSet.iUnion fun x => measurableSet_le
      (measurable_const.add ((ContinuousMap.measurable_eval _).sub
        (ContinuousMap.measurable_eval _))) measurable_const
  refine (((Brownian.integrable_endpointWeight wiener 0 1 mu).const_mul
    (Complex.exp ((mu : ℂ) * z))).indicator hA).congr (Eventually.of_forall fun f => ?_)
  unfold tailNewWeight
  by_cases hf : ∃ x ∈ J, z + (f (x - q) - f 0) ≤ h x
  · rw [indicator_of_mem (show f ∈ A from hf), ite_eq_left hf]
    simp only [Brownian.endpointWeight, NNReal.coe_one, zero_add, Complex.ofReal_one, one_mul,
      ← Complex.exp_add]
    congr 1
    push_cast
    ring
  · rw [indicator_of_notMem (show f ∉ A from hf), ite_eq_right hf]

private theorem indepFun_tailWindows (T : ℝ≥0) :
    IndepFun (Brownian.window (-(T : ℝ)) T) (Brownian.window 0 1) W := by
  let starts : Fin 2 → ℝ := ![-(T : ℝ), 0]
  let lengths : Fin 2 → ℝ≥0 := ![T, 1]
  have hsep : Disjoint (Ioo (-(T : ℝ)) (-(T : ℝ) + T)) (Ioo (0 : ℝ) (0 + (↑(1 : ℝ≥0) : ℝ))) := by
    rw [neg_add_cancel]
    exact Set.disjoint_left.mpr fun _ hx hy => hx.2.not_gt hy.1
  have hd : Pairwise fun i j =>
      Disjoint (Ioo (starts i) (starts i + lengths i)) (Ioo (starts j) (starts j + lengths j)) := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · exact hsep
    · exact hsep.symm
    · exact (hij rfl).elim
  exact (Brownian.iIndepFun_windows wiener 2 starts lengths hd).indepFun
    (i := 0) (j := 1) (by decide)

private theorem tail_window_eval (s : ℝ) (T : ℝ≥0) (f : C(ℝ, ℝ))
    (t : Icc (0 : ℝ) (T : ℝ)) :
    Brownian.window s T f t = f (s + t) - f s := rfl

theorem integral_rightCellIntegrand_factor (h : ℝ → ℝ) (S J : Finset ℝ) (q : ℝ) (T : ℝ≥0)
    (hS : ∀ x ∈ S, x ∈ Icc (q - (T : ℝ)) q) (hJ : ∀ x ∈ J, x ∈ Ioc q (q + 1))
    (lam mu : RightHalfPlane) (z : ℝ) :
    let P := (Brownian.brownianLaw 2 0 : Measure C(ℝ, ℝ))
    (∫ f, rightCellIntegrand h S J q T lam mu z f ∂P) =
      (∫ f, tailOldWeight h S q T lam z f ∂P) * (∫ f, tailNewWeight h J q mu z f ∂P) := by
  classical
  dsimp only
  let t (x : S) : Icc (0 : ℝ) (T : ℝ) :=
    ⟨(x : ℝ) - q + T, by linarith [(hS x x.property).1], by linarith [(hS x x.property).2]⟩
  let u (x : J) : Icc (0 : ℝ) (↑(1 : ℝ≥0) : ℝ) :=
    ⟨(x : ℝ) - q, sub_nonneg.mpr (hJ x x.property).1.le, by
      rw [NNReal.coe_one]
      linarith [(hJ x x.property).2]⟩
  let tT : Icc (0 : ℝ) (T : ℝ) := ⟨T, T.coe_nonneg, le_rfl⟩
  let u1 : Icc (0 : ℝ) (↑(1 : ℝ≥0) : ℝ) := ⟨1, zero_le_one, by rw [NNReal.coe_one]⟩
  let A (g : C(Icc (0 : ℝ) (T : ℝ), ℝ)) :=
    if ∀ x : S, h x < z + (g (t x) - g tT) then
      Complex.exp ((lam : ℂ) * (z - g tT) - (T : ℝ) * (lam : ℂ) ^ 2)
    else 0
  let N (g : C(Icc (0 : ℝ) (↑(1 : ℝ≥0) : ℝ), ℝ)) :=
    if ∃ x : J, z + g (u x) ≤ h x then
      Complex.exp ((mu : ℂ) * (z + g u1) - (mu : ℂ) ^ 2)
    else 0
  have hA : Measurable A := by
    unfold A
    apply Measurable.ite
    · rw [← Set.iInter_ofPred]
      exact MeasurableSet.iInter fun x => measurableSet_lt measurable_const
        (measurable_const.add ((ContinuousMap.measurable_eval (t x)).sub
          (ContinuousMap.measurable_eval tT)))
    · simp only [← Complex.ofReal_sub]
      exact Complex.continuous_exp.measurable.comp ((measurable_const.mul
        (Complex.continuous_ofReal.measurable.comp (measurable_const.sub
          (ContinuousMap.measurable_eval tT)))).sub_const _)
    · exact measurable_const
  have hN : Measurable N := by
    unfold N
    apply Measurable.ite
    · rw [← Set.iUnion_ofPred]
      exact MeasurableSet.iUnion fun x => measurableSet_le
        (measurable_const.add (ContinuousMap.measurable_eval (u x))) measurable_const
    · simp only [← Complex.ofReal_add]
      exact Complex.continuous_exp.measurable.comp ((measurable_const.mul
        (Complex.continuous_ofReal.measurable.comp (measurable_const.add
          (ContinuousMap.measurable_eval u1)))).sub_const _)
    · exact measurable_const
  have heA (f : C(ℝ, ℝ)) :
      A (Brownian.window (-(T : ℝ)) T f) = tailOldWeight h S q T lam z f := by
    have ht (x : S) : -(T : ℝ) + (t x : ℝ) = (x : ℝ) - q := by dsimp [t]; ring
    simp only [A, tailOldWeight, tail_window_eval, ht, show (tT : ℝ) = T from rfl, neg_add_cancel]
    have he (x : S) : f ((x : ℝ) - q) - f (-(T : ℝ)) -
        (f 0 - f (-(T : ℝ))) = f ((x : ℝ) - q) - f 0 := by ring
    simp only [he]
    simp only [show (∀ x : S, h x < z + (f ((x : ℝ) - q) - f 0)) ↔
      (∀ x ∈ S, h x < z + (f (x - q) - f 0)) from
        ⟨fun H x hx => H ⟨x, hx⟩, fun H x => H x x.property⟩]
    congr 2
    push_cast
    ring
  have heN (f : C(ℝ, ℝ)) :
      N (Brownian.window 0 1 f) = tailNewWeight h J q mu z f := by
    simp only [N, tailNewWeight, tail_window_eval, show ∀ x, (u x : ℝ) = x.val - q from
      fun _ => rfl, show (u1 : ℝ) = 1 from rfl, zero_add]
    simp only [show (∃ x : J, z + (f ((x : ℝ) - q) - f 0) ≤ h x) ↔
      (∃ x ∈ J, z + (f (x - q) - f 0) ≤ h x) from
        ⟨fun ⟨x, hx⟩ => ⟨x, x.property, hx⟩, fun ⟨x, hx, hh⟩ => ⟨⟨x, hx⟩, hh⟩⟩, Complex.ofReal_sub]
  have he : rightCellIntegrand h S J q T lam mu z =ᵐ[W]
      fun f => tailOldWeight h S q T lam z f * tailNewWeight h J q mu z f := by
    filter_upwards [wiener.1] with f hf
    simp only [rightCellIntegrand, tailOldWeight, tailNewWeight, hf, sub_zero, Complex.ofReal_zero]
    by_cases hs : ∀ x ∈ S, h x < z + f (x - q) <;>
      by_cases hj : ∃ x ∈ J, z + f (x - q) ≤ h x <;>
      simp [hs, hj]
    rw [← Complex.exp_add]
    congr 1
    ring
  rw [integral_congr_ae he]
  have hi := (indepFun_tailWindows T).comp hA hN
  simp_rw [← heA, ← heN]
  exact hi.integral_fun_mul_eq_mul_integral
    (hA.comp (Brownian.measurable_window _ _)).aestronglyMeasurable
    (hN.comp (Brownian.measurable_window _ _)).aestronglyMeasurable

private def tailReverse (f : C(ℝ, ℝ)) : C(ℝ, ℝ) :=
  f.comp ⟨Neg.neg, continuous_neg⟩

private theorem tailReverse_law : HasLaw tailReverse W W :=
  Brownian.hasLaw_time_reverse (m := 0) wiener (by
    simpa only [neg_zero] using Brownian.is_two_sided_brownian_brownianLaw 2 0)

theorem norm_integral_tailOldWeight_le (h : ℝ → ℝ) (S : Finset ℝ) (q : ℝ) (T : ℝ≥0)
    (hS : ∀ x ∈ S, x ∈ Icc (q - (T : ℝ)) q) (lam : RightHalfPlane)
    (M z : ℝ) (hh : ∀ x ∈ S, h x ≤ M) :
    ‖∫ f, tailOldWeight h S q T lam z f ∂(Brownian.brownianLaw 2 0 : Measure C(ℝ, ℝ))‖ ≤
      Real.exp ((lam : ℂ).re * z) +
        Real.exp ((lam : ℂ).re * M + (T : ℝ) * max 0 (-((lam : ℂ) ^ 2).re)) := by
  classical
  let P := S.image fun x => Real.toNNReal (q - x)
  let H (t : ℝ≥0) := h (q - t)
  have hsite {x : ℝ} (hx : x ∈ S) : (↑(Real.toNNReal (q - x)) : ℝ) = q - x :=
    Real.coe_toNNReal _ (sub_nonneg.mpr (hS x hx).2)
  have hback {x : ℝ} (hx : x ∈ S) : q - (↑(Real.toNNReal (q - x)) : ℝ) = x := by
    rw [hsite hx, sub_sub_cancel]
  have ht (t : ℝ≥0) (ht : t ∈ P) : t ≤ T := by
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ht
    apply NNReal.coe_le_coe.mp
    rw [hsite hx]
    linarith [(hS x hx).1]
  have hh' (t : ℝ≥0) (ht : t ∈ P) : H t ≤ M := by
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ht
    change h (q - (↑(Real.toNNReal (q - x)) : ℝ)) ≤ M
    rw [hback hx]
    exact hh x hx
  let E : Set C(ℝ, ℝ) := {f | ∀ t ∈ P, H t < z + (f t - f 0)}
  let F (f : C(ℝ, ℝ)) := Complex.exp ((lam : ℂ) * z) * Brownian.endpointWeight 0 T lam f
  have hE : MeasurableSet E := by
    rw [show E = ⋂ t : P, {f | H t < z + (f t - f 0)} by
      ext f
      simp only [E, mem_iInter, mem_ofPred_eq]
      exact ⟨fun hf t => hf t t.property, fun hf t ht => hf ⟨t, ht⟩⟩]
    exact MeasurableSet.iInter fun _ => measurableSet_lt measurable_const
      (measurable_const.add ((ContinuousMap.measurable_eval _).sub
        (ContinuousMap.measurable_eval _)))
  have hF : Integrable F W := (Brownian.integrable_endpointWeight wiener 0 T _).const_mul _
  have he (f : C(ℝ, ℝ)) : tailOldWeight h S q T lam z f = E.indicator F (tailReverse f) := by
    have htest : tailReverse f ∈ E ↔ ∀ x ∈ S, h x < z + (f (x - q) - f 0) := by
      change (∀ t ∈ P, h (q - t) < z + (f (-(t : ℝ)) - f (-0))) ↔ _
      rw [neg_zero]
      constructor
      · intro hp x hx
        have htest := hp _ (Finset.mem_image_of_mem (fun x => Real.toNNReal (q - x)) hx)
        rwa [hback hx, hsite hx, neg_sub] at htest
      · intro hp t ht
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ht
        rw [hback hx, hsite hx, neg_sub]
        exact hp x hx
    unfold tailOldWeight
    by_cases hf : tailReverse f ∈ E
    · rw [indicator_of_mem hf, ite_eq_left (htest.mp hf)]
      simp only [F, tailReverse, Brownian.endpointWeight, zero_add, ContinuousMap.comp_apply,
        ContinuousMap.coe_mk, neg_zero, ← Complex.exp_add]
      congr 1
      push_cast
      ring
    · rw [indicator_of_notMem hf, ite_eq_right (htest.not.mp hf)]
  simp_rw [he]
  have hmap : (∫ f, E.indicator F (tailReverse f) ∂W) = ∫ f, E.indicator F f ∂W := by
    conv_rhs => rw [← tailReverse_law.map_eq]
    apply (integral_map tailReverse_law.aemeasurable ?_).symm
    rw [tailReverse_law.map_eq]
    exact (hF.indicator hE).aestronglyMeasurable
  change ‖∫ f, E.indicator F (tailReverse f) ∂W‖ ≤ _
  rw [hmap]
  exact norm_integral_oldAvoidWeight_le P T ht H M z hh' lam

end FPPFluctuations.Landscape.Transition
