module

public import FPPFluctuations.Landscape.Main.Single.Cumulant.LogSeries
public import FPPFluctuations.Landscape.Main.Single.Moment.Polynomial
public import FPPFluctuations.Landscape.Main.Single.Reference.Integrands
import FPPFluctuations.Landscape.Main.Single.Moment.Perturbation
import FPPFluctuations.Landscape.Main.Single.Cumulant.Partition
import Mathlib.LinearAlgebra.Multilinear.Basic
import Mathlib.Analysis.Analytic.IteratedFDeriv

/-! Multilinear expansion and the identification of mixed derivatives at the origin. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology BigOperators

namespace FPPFluctuations.Landscape.Single

open KPZDirectedLandscape

/-- The cumulant of a tuple, with distinct slots even when two entries coincide. -/
noncomputable def singleGapCumulant {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (P : Measure Ω) (X : Fin n → Ω → ℝ) : ℝ :=
  singleCumulantPolynomial (fun I => ∫ w, ∏ i ∈ I, X i w ∂P)

private def gapMomentSubmodule {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (n : ℕ) : Submodule ℝ (Ω → ℝ) where
  carrier := {u | MemLp u (n : ℝ≥0∞) P}
  zero_mem' := MemLp.zero
  add_mem' := MemLp.add
  smul_mem' c _ hu := hu.const_smul c

private theorem gap_update_coe {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n : ℕ}
    [DecidableEq (Fin n)] (Z : Fin n → gapMomentSubmodule P n) (i : Fin n) (u : gapMomentSubmodule P n) :
    (fun j => ((Function.update Z i u j : gapMomentSubmodule P n) : Ω → ℝ)) =
      Function.update (fun j => (Z j : Ω → ℝ)) i (u : Ω → ℝ) := by
  funext j
  by_cases h : j = i
  · subst j
    rw [Function.update_self, Function.update_self]
  · rw [Function.update_of_ne h, Function.update_of_ne h]

private noncomputable def gapMultilinear {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {n : ℕ} (hn : 0 < n) :
    MultilinearMap ℝ (fun _ : Fin n => gapMomentSubmodule P n) ℝ where
  toFun Z := singleGapCumulant P (fun j => Z j)
  map_update_add' := by
    intro inst Z i u v
    have h : inst = instDecidableEqFin n := Subsingleton.elim _ _
    subst inst
    simp only [gap_update_coe]
    rw [Submodule.coe_add, show (u : Ω → ℝ) + (v : Ω → ℝ) = fun q => (u : Ω → ℝ) q + (v : Ω → ℝ) q from
      funext fun _ => Pi.add_apply ..]
    simpa only [singleGapCumulant, one_mul] using
      single_cumulant_polynomial_update_linear P hn (fun j => Z j) i
        (u : Ω → ℝ) (v : Ω → ℝ) 1 1 (fun j => (Z j).property) u.property v.property
  map_update_smul' := by
    intro inst Z i c u
    have h : inst = instDecidableEqFin n := Subsingleton.elim _ _
    subst inst
    simp only [gap_update_coe]
    rw [Submodule.coe_smul, show c • (u : Ω → ℝ) = fun q => c * (u : Ω → ℝ) q from
      funext fun _ => Pi.smul_apply ..]
    simpa only [singleGapCumulant, smul_eq_mul, zero_mul, add_zero] using
      single_cumulant_polynomial_update_linear P hn (fun j => Z j) i
        (u : Ω → ℝ) (u : Ω → ℝ) c 0 (fun j => (Z j).property) u.property u.property

/-- Expand chosen summands independently in every slot of the cumulant. -/
theorem single_gap_cumulant_sum {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {n : ℕ} (hn : 0 < n)
    {α : Fin n → Type*} [∀ i, Fintype (α i)]
    (X : ∀ i, α i → Ω → ℝ) (hX : ∀ i j, MemLp (X i j) (n : ℝ≥0∞) P) :
    singleGapCumulant P (fun i w => ∑ j, X i j w) =
      ∑ a : (∀ i, α i), singleGapCumulant P (fun i => X i (a i)) := by
  let Z (i) (j : α i) : gapMomentSubmodule P n := ⟨X i j, hX i j⟩
  have he (i) : ((∑ j, Z i j : gapMomentSubmodule P n) : Ω → ℝ) = fun w => ∑ j, X i j w := by
    funext w
    simp [Z, Finset.sum_apply]
  simpa only [gapMultilinear, MultilinearMap.coe_mk, he] using (gapMultilinear P hn).map_sum Z

/-- Differences of cumulants after adding endpoint corrections to a tuple. -/
theorem single_gap_cumulant_sub {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {n : ℕ} (hn : 0 < n)
    (X D : Fin n → Ω → ℝ) (hX : ∀ i, MemLp (X i) (n : ℝ≥0∞) P)
    (hD : ∀ i, MemLp (D i) (n : ℝ≥0∞) P) :
    singleGapCumulant P (X + D) - singleGapCumulant P X =
      ∑ b ∈ Finset.univ.erase (fun _ : Fin n => false),
        singleGapCumulant P (fun i => if b i then D i else X i) := by
  classical
  let F (i : Fin n) (j : Bool) := if j then D i else X i
  have hf (i j) : MemLp (F i j) (n : ℝ≥0∞) P := by
    cases j
    · exact hX i
    · exact hD i
  have he : (fun i w => ∑ j, F i j w) = X + D := by
    funext i w
    simp [F, add_comm]
  rw [← he, single_gap_cumulant_sum P hn F hf,
    ← Finset.sum_erase_add _ _ (Finset.mem_univ (fun _ : Fin n => false))]
  simp [F]

private noncomputable def gapLogMgf {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Fin 3 → Ω → ℝ) (p : SingleParameters) : ℂ :=
  Complex.log (∫ w, Complex.exp
    (p.1 * (X 0 w : ℂ) + p.2.1 * (X 1 w : ℂ) + p.2.2 * (X 2 w : ℂ)) ∂P)

private noncomputable def gapParameterCoords : SingleParameters →L[ℂ] (Fin 3 → ℂ) :=
  ContinuousLinearMap.pi (Fin.cases (ContinuousLinearMap.fst ℂ ℂ (ℂ × ℂ))
    (Fin.cases ((ContinuousLinearMap.fst ℂ ℂ ℂ).comp (ContinuousLinearMap.snd ℂ ℂ (ℂ × ℂ)))
      (fun _ => (ContinuousLinearMap.snd ℂ ℂ ℂ).comp (ContinuousLinearMap.snd ℂ ℂ (ℂ × ℂ)))))

private theorem gapParameterCoords_apply (p : SingleParameters) (i : Fin 3) :
    gapParameterCoords p i = if i = 0 then p.1 else if i = 1 then p.2.1 else p.2.2 := by
  fin_cases i <;> rfl

private theorem gap_logMgf_analytic {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : Fin 3 → Ω → ℝ) (hX : ∀ i, Measurable (X i))
    (hExp : ∃ c > (0 : ℝ), Integrable (fun w => Real.exp (c * ∑ i, |X i w|)) P) :
    AnalyticAt ℂ (gapLogMgf P X) 0 := by
  let M := fun z : Fin 3 → ℂ => ∫ w, Complex.exp (∑ i, z i * (X i w : ℂ)) ∂P
  have hM : AnalyticAt ℂ M 0 := single_analyticAt_exp_moment P X hX hExp
  have hM0 : M 0 = 1 := by simp [M]
  have hlog : AnalyticAt ℂ Complex.log (M 0) := by
    rw [hM0]
    exact analyticAt_clog Complex.one_mem_slitPlane
  have h : AnalyticAt ℂ (Complex.log ∘ M) (gapParameterCoords 0) := by
    rw [map_zero]
    exact hlog.comp hM
  convert h.compContinuousLinearMap (u := gapParameterCoords) using 1
  funext p
  simp [Function.comp_def, M, gapLogMgf, Fin.sum_univ_three, gapParameterCoords_apply]

private noncomputable def gapBasis (j : Fin 3) : SingleParameters :=
  (if j = 0 then 1 else 0, if j = 1 then 1 else 0, if j = 2 then 1 else 0)

private noncomputable def gapDirections {n : ℕ} (a : Fin n → Fin 3) :
    (Fin n → ℂ) →L[ℂ] SingleParameters :=
  ∑ i, (ContinuousLinearMap.proj i).smulRight (gapBasis (a i))

private theorem gapDirections_basis {n : ℕ} (a : Fin n → Fin 3) (i : Fin n) :
    gapDirections a (fun j => if j = i then 1 else 0) = gapBasis (a i) := by
  simp [gapDirections, Finset.sum_ite_eq']

private theorem gapDirections_exponent {Ω : Type*} {n : ℕ} (a : Fin n → Fin 3)
    (X : Fin 3 → Ω → ℝ) (z : Fin n → ℂ) (w : Ω) :
    (gapDirections a z).1 * (X 0 w : ℂ) + (gapDirections a z).2.1 * (X 1 w : ℂ) +
      (gapDirections a z).2.2 * (X 2 w : ℂ) = ∑ i, z i * (X (a i) w : ℂ) := by
  simp only [gapDirections, sum_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.proj_apply, Prod.fst_sum, Prod.snd_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  generalize a i = j
  fin_cases j <;> simp [gapBasis]

private theorem gap_logMgf_derivative {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {n : ℕ} (hn : 0 < n) (a : Fin n → Fin 3)
    (X : Fin 3 → Ω → ℝ) (hX : ∀ i, Measurable (X i))
    (hExp : ∃ c > (0 : ℝ), Integrable (fun w => Real.exp (c * ∑ i, |X i w|)) P)
    (hExp' : ∃ c > (0 : ℝ), Integrable (fun w => Real.exp (c * ∑ i, |X (a i) w|)) P) :
    iteratedFDeriv ℂ n (gapLogMgf P X) 0 (fun i => gapBasis (a i)) =
      (singleGapCumulant P (fun i => X (a i)) : ℂ) := by
  have hfun : gapLogMgf P X ∘ gapDirections a = fun z =>
      Complex.log (∫ w, Complex.exp (∑ i, z i * (X (a i) w : ℂ)) ∂P) := by
    funext z
    simp only [Function.comp_apply, gapLogMgf, gapDirections_exponent]
  have han := gap_logMgf_analytic P X hX hExp
  obtain ⟨p, r, hp⟩ := han
  have hp' : HasFPowerSeriesAt (gapLogMgf P X) p (gapDirections a 0) := by
    rw [map_zero]
    exact ⟨r, hp⟩
  obtain ⟨s, hs⟩ := hp'.compContinuousLinearMap (u := gapDirections a)
  have he := hp.iteratedFDeriv_eq_sum_of_completeSpace (n := n) (fun i => gapBasis (a i))
  have he' := hs.iteratedFDeriv_eq_sum_of_completeSpace (n := n) (fun i j => if j = i then 1 else 0)
  rw [hfun] at he'
  have hc := single_cumulant_eq_iteratedFDeriv P hn (fun i => X (a i)) (fun i => hX (a i)) hExp'
  dsimp only at hc
  unfold singleGapCumulant
  rw [he, ← hc, he']
  simp only [FormalMultilinearSeries.compContinuousLinearMap,
    ContinuousMultilinearMap.compContinuousLinearMap_apply, gapDirections_basis]

private theorem gap_mgf_normalization {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : Fin 3 → Ω → ℝ) (hX : ∀ i, Measurable (X i))
    (hExp : ∃ c > (0 : ℝ), Integrable (fun w => Real.exp (c * ∑ i, |X i w|)) P)
    (q : SingleParameters → ℂ) (hq : ContinuousAt q 0) (hq0 : q 0 = 0) :
    (fun p => Complex.log (∫ w, Complex.exp
      (p.1 * (X 0 w : ℂ) + p.2.1 * (X 1 w : ℂ) + p.2.2 * (X 2 w : ℂ) + q p) ∂P))
      =ᶠ[𝓝 0] fun p => gapLogMgf P X p + q p := by
  let M := fun p : SingleParameters => ∫ w, Complex.exp
    (p.1 * (X 0 w : ℂ) + p.2.1 * (X 1 w : ℂ) + p.2.2 * (X 2 w : ℂ)) ∂P
  have hM0 : M 0 = 1 := by simp [M]
  have hM : ContinuousAt M 0 := by
    have han := single_analyticAt_exp_moment P X hX hExp
    have he : M = (fun z : Fin 3 → ℂ => ∫ w, Complex.exp (∑ i, z i * (X i w : ℂ)) ∂P)
        ∘ gapParameterCoords := by
      funext p
      simp [M, Fin.sum_univ_three, gapParameterCoords_apply]
    rw [he]
    apply ContinuousAt.comp _ gapParameterCoords.continuous.continuousAt
    simpa only [map_zero] using han.continuousAt
  have hne : ∀ᶠ p in 𝓝 0, M p ≠ 0 := hM.eventually_ne (by rw [hM0]; exact one_ne_zero)
  have hl : ContinuousAt (fun p => Complex.log (M p) + q p) 0 :=
    (hM.clog (by rw [hM0]; exact Complex.one_mem_slitPlane)).add hq
  have him : (Complex.log (M 0) + q 0).im = 0 := by simp [hM0, hq0]
  have hb : ∀ᶠ p in 𝓝 0, (Complex.log (M p) + q p).im ∈ Ioo (-Real.pi) Real.pi := by
    apply (Complex.continuous_im.continuousAt.comp hl).eventually_mem
    change Ioo (-Real.pi) Real.pi ∈ 𝓝 ((Complex.log (M 0) + q 0).im)
    rw [him]
    exact Ioo_mem_nhds (neg_neg_of_pos Real.pi_pos) Real.pi_pos
  filter_upwards [hne, hb] with p hp hpi
  have he (w : Ω) : Complex.exp
      (p.1 * (X 0 w : ℂ) + p.2.1 * (X 1 w : ℂ) + p.2.2 * (X 2 w : ℂ) + q p) =
      Complex.exp (p.1 * (X 0 w : ℂ) + p.2.1 * (X 1 w : ℂ) + p.2.2 * (X 2 w : ℂ)) *
      Complex.exp (q p) := Complex.exp_add _ _
  simp_rw [he, integral_mul_const]
  change Complex.log (M p * Complex.exp (q p)) = Complex.log (M p) + q p
  calc
    _ = Complex.log (Complex.exp (Complex.log (M p) + q p)) := by
      rw [Complex.exp_add, Complex.exp_log hp]
    _ = _ := Complex.log_exp hpi.1 hpi.2.le

/-- For two generating functions with the same quadratic normalizer, their mixed
derivative difference is the difference of the corresponding tuple cumulants. -/
theorem single_gap_derivative_sub {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {n : ℕ} (hn : 0 < n) (a : Fin n → Fin 3)
    (X Y : Fin 3 → Ω → ℝ) (hX : ∀ i, Measurable (X i)) (hY : ∀ i, Measurable (Y i))
    (hEX : ∃ c > (0 : ℝ), Integrable (fun w => Real.exp (c * ∑ i, |X i w|)) P)
    (hEY : ∃ c > (0 : ℝ), Integrable (fun w => Real.exp (c * ∑ i, |Y i w|)) P)
    (hEX' : ∃ c > (0 : ℝ), Integrable (fun w => Real.exp (c * ∑ i, |X (a i) w|)) P)
    (hEY' : ∃ c > (0 : ℝ), Integrable (fun w => Real.exp (c * ∑ i, |Y (a i) w|)) P)
    (q : SingleParameters → ℂ) (hq : ContinuousAt q 0) (hq0 : q 0 = 0) :
    iteratedFDeriv ℂ n (fun p =>
      Complex.log (∫ w, Complex.exp
        (p.1 * (X 0 w : ℂ) + p.2.1 * (X 1 w : ℂ) + p.2.2 * (X 2 w : ℂ) + q p) ∂P) -
      Complex.log (∫ w, Complex.exp
        (p.1 * (Y 0 w : ℂ) + p.2.1 * (Y 1 w : ℂ) + p.2.2 * (Y 2 w : ℂ) + q p) ∂P)) 0
      (fun i => (if a i = 0 then 1 else 0, if a i = 1 then 1 else 0, if a i = 2 then 1 else 0)) =
      (singleGapCumulant P (fun i => X (a i)) : ℂ) - (singleGapCumulant P (fun i => Y (a i)) : ℂ) := by
  have h := (gap_mgf_normalization P X hX hEX q hq hq0).sub
    (gap_mgf_normalization P Y hY hEY q hq hq0)
  have he : (fun p =>
      Complex.log (∫ w, Complex.exp
        (p.1 * (X 0 w : ℂ) + p.2.1 * (X 1 w : ℂ) + p.2.2 * (X 2 w : ℂ) + q p) ∂P) -
      Complex.log (∫ w, Complex.exp
        (p.1 * (Y 0 w : ℂ) + p.2.1 * (Y 1 w : ℂ) + p.2.2 * (Y 2 w : ℂ) + q p) ∂P))
      =ᶠ[𝓝 0] gapLogMgf P X - gapLogMgf P Y :=
    h.trans (Eventually.of_forall fun p => add_sub_add_right_eq_sub _ _ _)
  rw [(he.iteratedFDeriv ℂ n).eq_of_nhds]
  rw [iteratedFDeriv_sub_apply (𝕜 := ℂ) (gap_logMgf_analytic P X hX hEX).contDiffAt
    (gap_logMgf_analytic P Y hY hEY).contDiffAt]
  exact congrArg₂ (· - ·)
    (gap_logMgf_derivative P hn a X hX hEX hEX') (gap_logMgf_derivative P hn a Y hY hEY hEY')

end FPPFluctuations.Landscape.Single

end
