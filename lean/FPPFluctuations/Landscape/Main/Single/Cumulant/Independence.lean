module

public import FPPFluctuations.Landscape.Main.Single.Moment.Polynomial
public import Mathlib.Probability.Independence.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import FPPFluctuations.Landscape.Main.Single.Cumulant.LogSeries
import FPPFluctuations.Landscape.Main.Single.Cumulant.Partition
import FPPFluctuations.Landscape.Main.Single.Moment.Perturbation
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.Probability.Independence.Integration

/-!
Independent nonempty groups give a zero joint cumulant (ls:363). Coordinatewise
truncation preserves independence and allows passage to finite moments.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology BigOperators

namespace FPPFluctuations.Landscape.Single

private noncomputable def cumulantMgf {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) {n : ℕ} (X : Fin n → Ω → ℝ) (z : Fin n → ℂ) : ℂ :=
  ∫ w, Complex.exp (∑ i, z i * (X i w : ℂ)) ∂P

private theorem cumulantMgf_zero {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {n : ℕ} (X : Fin n → Ω → ℝ) : cumulantMgf P X 0 = 1 := by
  simp [cumulantMgf]

private theorem cumulant_expMoment_of_bounded {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {n : ℕ} (X : Fin n → Ω → ℝ)
    (hX : ∀ i, Measurable (X i)) (K : ℝ) (hK : ∀ i w, |X i w| ≤ K) :
    ∃ c > (0 : ℝ), Integrable (fun w => Real.exp (c * ∑ i, |X i w|)) P := by
  refine ⟨1, zero_lt_one, (integrable_const (Real.exp (n * K))).mono' ?_ ?_⟩
  · exact (Real.continuous_exp.measurable.comp
      (measurable_const.mul (Finset.measurable_sum _ fun i _ => (continuous_abs.measurable.comp (hX i))))).aestronglyMeasurable
  · exact Eventually.of_forall fun w => by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le, one_mul, Real.exp_le_exp]
      simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using
        (Finset.sum_le_sum (s := Finset.univ) fun i _ => hK i w)

private def cumulantMask {Ω : Type*} {n : ℕ} (I : Finset (Fin n)) (X : Fin n → Ω → ℝ)
    (i : Fin n) (w : Ω) : ℝ := if i ∈ I then X i w else 0

private theorem cumulant_zero_of_zero_entry {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {n : ℕ} (X : Fin n → Ω → ℝ) (i : Fin n) (hi : ∀ w, X i w = 0) :
    singleCumulantPolynomial (fun J => ∫ w, ∏ j ∈ J, X j w ∂P) = 0 := by
  unfold singleCumulantPolynomial
  refine Finset.sum_eq_zero fun p _ => ?_
  obtain ⟨J, hJ, hiJ⟩ := p.exists_mem (Finset.mem_univ i)
  have hz : (∫ w, ∏ j ∈ J, X j w ∂P) = 0 := by
    have hh (w : Ω) : (∏ j ∈ J, X j w) = 0 := Finset.prod_eq_zero hiJ (hi w)
    simp only [hh, integral_zero]
  rw [Finset.prod_eq_zero hJ hz, mul_zero]

private theorem cumulantMgf_mask_eq {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {n : ℕ} (I : Finset (Fin n)) (X : Fin n → Ω → ℝ) (z : Fin n → ℂ) :
    cumulantMgf P (cumulantMask I X) z =
      ∫ w, Complex.exp (∑ i : I, z i * (X i w : ℂ)) ∂P := by
  unfold cumulantMgf
  apply integral_congr_ae
  refine Eventually.of_forall fun w => congrArg Complex.exp ?_
  simp only [cumulantMask, apply_ite Complex.ofReal, Complex.ofReal_zero, mul_ite, mul_zero]
  rw [Finset.sum_ite_mem_eq]
  exact (Finset.sum_attach I _).symm

private theorem cumulantMgf_split {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {n : ℕ} (I : Finset (Fin n)) (X : Fin n → Ω → ℝ)
    (hX : ∀ i, Measurable (X i)) (K : ℝ) (hBound : ∀ i w, |X i w| ≤ K)
    (hInd : IndepFun (fun w (i : I) => X i w)
      (fun w (i : (Iᶜ : Finset (Fin n))) => X i w) P) (z : Fin n → ℂ) :
    cumulantMgf P X z = cumulantMgf P (cumulantMask I X) z *
      cumulantMgf P (cumulantMask Iᶜ X) z := by
  let f (x : I → ℝ) := Complex.exp (∑ i : I, z i * (x i : ℂ))
  let g (x : (Iᶜ : Finset (Fin n)) → ℝ) :=
    Complex.exp (∑ i : (Iᶜ : Finset (Fin n)), z i * (x i : ℂ))
  have hf : Continuous f := by unfold f; fun_prop
  have hg : Continuous g := by unfold g; fun_prop
  have hInt (S : Finset (Fin n)) : Integrable
      (fun w => Complex.exp (∑ i : S, z i * (X i w : ℂ))) P := by
    refine (integrable_const (Real.exp (∑ i : S, ‖z i‖ * K))).mono' ?_ ?_
    · have hcont : Continuous (fun x : S → ℝ =>
          Complex.exp (∑ i : S, z i * (x i : ℂ))) := by fun_prop
      exact (hcont.measurable.comp (Measurable.of_eval fun i : S => hX i)).aestronglyMeasurable
    · exact Eventually.of_forall fun w => (Complex.norm_exp_le_exp_norm _).trans
        (Real.exp_le_exp.mpr ((norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_left (hBound i w) (norm_nonneg _))))
  rw [cumulantMgf_mask_eq, cumulantMgf_mask_eq]
  change cumulantMgf P X z = (∫ w, f (fun i => X i w) ∂P) * ∫ w, g (fun i => X i w) ∂P
  have hFactor : (∫ w, f (fun i => X i w) * g (fun i => X i w) ∂P) =
      (∫ w, f (fun i => X i w) ∂P) * ∫ w, g (fun i => X i w) ∂P :=
    (hInd.comp hf.measurable hg.measurable).integral_fun_mul_eq_mul_integral
      (hInt I).aestronglyMeasurable (hInt Iᶜ).aestronglyMeasurable
  rw [← hFactor]
  apply integral_congr_ae
  exact Eventually.of_forall fun w => by
    change Complex.exp (∑ i, z i * (X i w : ℂ)) =
      Complex.exp (∑ i : I, z i * (X i w : ℂ)) *
        Complex.exp (∑ i : (Iᶜ : Finset (Fin n)), z i * (X i w : ℂ))
    rw [← Complex.exp_add]
    congr 1
    let term (i : Fin n) := z i * (X i w : ℂ)
    exact (Finset.sum_add_sum_compl I term).symm.trans
      (congrArg₂ (· + ·) (Finset.sum_attach I term).symm
        (Finset.sum_attach Iᶜ term).symm)

private theorem cumulant_log_mul_eventually {E : Type*} [TopologicalSpace E]
    {A B : E → ℂ} {o : E} (hA : ContinuousAt A o) (hB : ContinuousAt B o)
    (hA0 : A o = 1) (hB0 : B o = 1) :
    (fun z => Complex.log (A z * B z)) =ᶠ[𝓝 o] fun z => Complex.log (A z) + Complex.log (B z) := by
  have hAn : ∀ᶠ z in 𝓝 o, A z ≠ 0 :=
    hA.eventually_ne (by simp [hA0])
  have hBn : ∀ᶠ z in 𝓝 o, B z ≠ 0 :=
    hB.eventually_ne (by simp [hB0])
  have hargA : ContinuousAt (fun z => Complex.arg (A z)) o :=
    (Complex.continuousAt_arg (hA0 ▸ Complex.one_mem_slitPlane)).comp hA
  have hargB : ContinuousAt (fun z => Complex.arg (B z)) o :=
    (Complex.continuousAt_arg (hB0 ▸ Complex.one_mem_slitPlane)).comp hB
  have harg : ∀ᶠ z in 𝓝 o, Complex.arg (A z) + Complex.arg (B z) ∈
      Set.Ioo (-Real.pi) Real.pi :=
    (hargA.add hargB).eventually_mem (Ioo_mem_nhds (by simp [hA0, hB0, Real.pi_pos])
      (by simp [hA0, hB0, Real.pi_pos]))
  filter_upwards [hAn, hBn, harg] with z hza hzb hz
  exact Complex.log_mul hza hzb ⟨hz.1, hz.2.le⟩

private theorem cumulant_zero_of_bounded_indep {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {n : ℕ}
    (X : Fin n → Ω → ℝ) (hX : ∀ i, Measurable (X i)) (K : ℝ) (hK : 0 ≤ K)
    (hBound : ∀ i w, |X i w| ≤ K)
    (I : Finset (Fin n)) (hI : I.Nonempty) (hIc : Iᶜ.Nonempty)
    (hInd : IndepFun (fun w (i : I) => X i w)
      (fun w (i : (Iᶜ : Finset (Fin n))) => X i w) P) :
    singleCumulantPolynomial (fun J => ∫ w, ∏ i ∈ J, X i w ∂P) = 0 := by
  let left := cumulantMask I X
  let right := cumulantMask Iᶜ X
  let G (Y : Fin n → Ω → ℝ) := Complex.log ∘ cumulantMgf P Y
  let v (i j : Fin n) : ℂ := if j = i then 1 else 0
  have hn : 0 < n := by obtain ⟨i, _⟩ := hI; exact Nat.zero_lt_of_lt i.isLt
  have hmaskMeas (S : Finset (Fin n)) (i : Fin n) : Measurable (cumulantMask S X i) := by
    by_cases h : i ∈ S
    · rw [show cumulantMask S X i = X i from funext fun _ => ite_eq_left h]
      exact hX i
    · rw [show cumulantMask S X i = fun _ => 0 from funext fun _ => ite_eq_right h]
      exact measurable_const
  have hmaskBound (S : Finset (Fin n)) (i : Fin n) (w : Ω) : |cumulantMask S X i w| ≤ K := by
    by_cases h : i ∈ S
    · simpa [cumulantMask, h] using hBound i w
    · simp [cumulantMask, h, hK]
  have hExp (S : Finset (Fin n)) :=
    cumulant_expMoment_of_bounded P (cumulantMask S X) (hmaskMeas S) K (hmaskBound S)
  have hA (S : Finset (Fin n)) : AnalyticAt ℂ (cumulantMgf P (cumulantMask S X)) 0 :=
    single_analyticAt_exp_moment P _ (hmaskMeas S) (hExp S)
  have hG (S : Finset (Fin n)) : AnalyticAt ℂ (G (cumulantMask S X)) 0 :=
    (hA S).clog (by simp only [cumulantMgf_zero, Complex.one_mem_slitPlane])
  have heq : G X =ᶠ[𝓝 0] G left + G right := by
    filter_upwards [cumulant_log_mul_eventually (hA I).continuousAt (hA Iᶜ).continuousAt
      (cumulantMgf_zero P left) (cumulantMgf_zero P right)] with z hz
    change Complex.log (cumulantMgf P X z) = _
    rw [cumulantMgf_split P I X hX K hBound hInd]
    exact hz
  have hDeriv (S : Finset (Fin n)) (hS : Sᶜ.Nonempty) :
      iteratedFDeriv ℂ n (G (cumulantMask S X)) 0 v = 0 := by
    obtain ⟨i, hi⟩ := hS
    have hz := cumulant_zero_of_zero_entry P (cumulantMask S X) i
      (fun _ => ite_eq_right (Finset.mem_compl.mp hi))
    have hpoly := single_cumulant_eq_iteratedFDeriv P hn _ (hmaskMeas S) (hExp S)
    change iteratedFDeriv ℂ n (G (cumulantMask S X)) 0 v = _ at hpoly
    simpa only [hz, Complex.ofReal_zero] using hpoly
  have h0 : iteratedFDeriv ℂ n (G X) 0 v = 0 := by
    rw [(heq.iteratedFDeriv ℂ n).eq_of_nhds, iteratedFDeriv_add_apply
      (hG I).contDiffAt (hG Iᶜ).contDiffAt, add_apply,
      hDeriv I hIc, hDeriv Iᶜ (by simpa only [compl_compl] using hI), add_zero]
  have hpoly := single_cumulant_eq_iteratedFDeriv P hn X hX
    (cumulant_expMoment_of_bounded P X hX K hBound)
  change iteratedFDeriv ℂ n (G X) 0 v = _ at hpoly
  rw [h0] at hpoly
  exact_mod_cast hpoly.symm

private noncomputable def cumulantCut (k : ℕ) (x : ℝ) : ℝ := if |x| ≤ (k : ℝ) then x else 0

private theorem measurable_cumulantCut (k : ℕ) : Measurable (cumulantCut k) :=
  measurable_id.piecewise (measurableSet_le continuous_abs.measurable measurable_const) measurable_const

private theorem cumulantCut_abs_le (k : ℕ) (x : ℝ) : |cumulantCut k x| ≤ |x| := by
  by_cases h : |x| ≤ (k : ℝ) <;> simp [cumulantCut, h]

private theorem cumulantCut_abs_le_cut (k : ℕ) (x : ℝ) : |cumulantCut k x| ≤ (k : ℝ) := by
  by_cases h : |x| ≤ (k : ℝ) <;> simp [cumulantCut, h]

private theorem cumulantCut_eventual_eLpNorm_le {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {n : ℕ} (hn : 0 < n) {f : Ω → ℝ}
    (hf : Measurable f) (hMom : MemLp f (n : ℝ≥0∞) P) {δ : ℝ≥0} (hδ : 0 < δ) :
    ∀ᶠ k : ℕ in atTop, eLpNorm (fun w => f w - cumulantCut k (f w)) (n : ℝ≥0∞) P ≤ δ := by
  let tail (k : ℕ) := {w : Ω | (k : ℝ) < |f w|}
  have ht (k : ℕ) : MeasurableSet (tail k) := measurableSet_lt measurable_const (continuous_abs.measurable.comp hf)
  have hInter : (⋂ k, tail k) = ∅ := by
    refine Set.eq_empty_iff_forall_notMem.mpr fun w hw => ?_
    obtain ⟨k, hk⟩ := exists_nat_gt |f w|
    exact (not_lt_of_ge hk.le) (mem_iInter.mp hw k)
  have hTail : Tendsto (fun k => P (tail k)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, hInter, measure_empty] using
      (tendsto_measure_iInter_atTop (μ := P) (s := tail) (fun k => (ht k).nullMeasurableSet)
        (fun i j hij w hw => show (i : ℝ) < |f w| from (Nat.cast_le.mpr hij).trans_lt hw) ⟨0, measure_ne_top _ _⟩)
  obtain ⟨ε, hε, hSmall⟩ := hMom.eLpNorm_indicator_le
    (by exact_mod_cast hn) (ENNReal.natCast_ne_top n) (ε := δ) (by exact_mod_cast hδ)
  filter_upwards [(ENNReal.tendsto_nhds_zero.mp hTail ε hε)] with k hk
  have heq : (fun w => f w - cumulantCut k (f w)) = (tail k).indicator f := by
    funext w
    by_cases h : (k : ℝ) < |f w|
    · rw [indicator_of_mem (show w ∈ tail k from h)]
      simp [cumulantCut, not_le.mpr h]
    · rw [indicator_of_notMem (show w ∉ tail k from h)]
      simp [cumulantCut, le_of_not_gt h]
  rw [heq]
  exact hSmall (tail k) (ht k) hk

/-- Two nonempty independent groups have zero joint cumulant under the required finite moments
(ls:363). -/
theorem single_cumulant_eq_zero_of_indep {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {n : ℕ}
    (X : Fin n → Ω → ℝ) (hX : ∀ i, Measurable (X i))
    (hMom : ∀ i, MemLp (X i) (n : ℝ≥0∞) P)
    (I : Finset (Fin n)) (hI : I.Nonempty) (hIc : Iᶜ.Nonempty)
    (hInd : IndepFun (fun w (i : I) => X i w) (fun w (i : (Iᶜ : Finset (Fin n))) => X i w) P) :
    singleCumulantPolynomial (fun J => ∫ w, ∏ i ∈ J, X i w ∂P) = 0 := by
  have hn : 0 < n := by obtain ⟨i, _⟩ := hI; exact Nat.zero_lt_of_lt i.isLt
  let M : ℝ≥0 := ∑ i, (eLpNorm (X i) (n : ℝ≥0∞) P).toNNReal
  have hM (i : Fin n) : eLpNorm (X i) (n : ℝ≥0∞) P ≤ M := by
    rw [← ENNReal.coe_toNNReal (hMom i).eLpNorm_ne_top]
    apply ENNReal.coe_le_coe.mpr
    exact Finset.single_le_sum (f := fun j => (eLpNorm (X j) (n : ℝ≥0∞) P).toNNReal)
      (fun _ _ => zero_le) (Finset.mem_univ i)
  obtain ⟨C, hC, hPert⟩ := single_cumulant_polynomial_perturbation P hn
  let L : ℝ := C * max 1 (M : ℝ) ^ (n - 1)
  have hL : 0 < L := by dsimp [L]; positivity
  let a := singleCumulantPolynomial (fun J => ∫ w, ∏ i ∈ J, X i w ∂P)
  change a = 0
  by_contra ha
  have hap : 0 < |a| := abs_pos.mpr ha
  let δ : ℝ≥0 := ⟨|a| / (2 * L), by positivity⟩
  have hδ : 0 < δ := by exact div_pos hap (mul_pos two_pos hL)
  have hApprox : ∀ᶠ k : ℕ in atTop,
      ∀ i, eLpNorm (fun w => X i w - cumulantCut k (X i w)) (n : ℝ≥0∞) P ≤ δ :=
    eventually_all.mpr fun i => cumulantCut_eventual_eLpNorm_le P hn (hX i) (hMom i) hδ
  obtain ⟨k, hk⟩ := hApprox.exists
  let Y (i : Fin n) (w : Ω) := cumulantCut k (X i w)
  have hY (i : Fin n) : Measurable (Y i) := (measurable_cumulantCut k).comp (hX i)
  have hYNorm (i : Fin n) : eLpNorm (Y i) (n : ℝ≥0∞) P ≤ eLpNorm (X i) (n : ℝ≥0∞) P :=
    eLpNorm_mono (hY i).aestronglyMeasurable fun w => by
      simpa only [Real.norm_eq_abs] using cumulantCut_abs_le k (X i w)
  have hYMom (i : Fin n) : MemLp (Y i) (n : ℝ≥0∞) P :=
    (hYNorm i).trans_lt (hMom i).eLpNorm_lt_top
  have hYInd : IndepFun (fun w (i : I) => Y i w)
      (fun w (i : (Iᶜ : Finset (Fin n))) => Y i w) P :=
    hInd.comp (Measurable.of_eval fun _ => (measurable_cumulantCut k).comp (measurable_pi_apply _))
      (Measurable.of_eval fun _ => (measurable_cumulantCut k).comp (measurable_pi_apply _))
  have hZero := cumulant_zero_of_bounded_indep P Y hY k (Nat.cast_nonneg k)
    (fun i w => cumulantCut_abs_le_cut k (X i w)) I hI hIc hYInd
  have hb := hPert X Y M δ fun i => ⟨hMom i, hYMom i, hM i, (hYNorm i).trans (hM i), hk i⟩
  rw [hZero, sub_zero] at hb
  change |a| ≤ L * (|a| / (2 * L)) at hb
  have hhalf : L * (|a| / (2 * L)) = |a| / 2 := by field_simp
  linarith only [hb, hhalf, hap]

end FPPFluctuations.Landscape.Single
