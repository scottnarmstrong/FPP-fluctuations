module

public import FPPFluctuations.Frozen.Landscape.Defs.CriterionGeometry
public import FPPFluctuations.Landscape.Main.Rank.Bridge.Profile
public import Mathlib.Probability.Moments.Covariance
import FPPFluctuations.Landscape.Main.Single.Output.Output
import FPPFluctuations.Landscape.Main.Single.Test.Measurable
import FPPFluctuations.Landscape.Main.Single.TestTail.Tail
import FPPFluctuations.Landscape.Main.Single.Wiener.Bridge
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-! Uniform second moments and transfer of covariance on the joint law in Lemma 5.1
(ls:539–545, 591–595). -/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace FPPFluctuations.Landscape.Rank

open KPZDirectedLandscape

theorem rank_short_step_measurable (a b : PositiveParameter) (h : C(ℝ, ℝ))
    (t : ℝ) (ht : 0 < t) : Measurable (rankStepTest a b h t ht) := by
  rw [funext (rank_stepTest_eq_singleTest_forwardAction a b h t ht)]
  exact Single.measurable_singleTest_forwardAction (Brownian.brownianLaw 2 0) a b 0 t ht
    (fun x => (h x : EReal))

private theorem short_memLp_envelope (μ : Measure Field) {V : Field → ℝ} (hV : Measurable V)
    (hmoment : ∀ a > (0 : ℝ), Integrable (fun K => Real.exp (a * V K)) μ)
    (B D C s : ℝ) (hD : 0 < D) (hC : 0 < C) (hs : 0 < s) :
    MemLp (fun K => C * Real.exp (s * (B + D * V K))) 2 μ := by
  let H (K : Field) := C * Real.exp (s * (B + D * V K))
  have hH : Measurable H := measurable_const.mul
    ((measurable_const.mul (measurable_const.add (measurable_const.mul hV))).exp)
  apply (memLp_norm_rpow_iff (p := 2) (q := 2) hH.aestronglyMeasurable (by norm_num)
    (by norm_num)).mp
  have hdiv : (2 : ℝ≥0∞) / 2 = 1 := ENNReal.div_self (by norm_num) ENNReal.ofNat_ne_top
  rw [hdiv, memLp_one_iff_integrable]
  have hm := (hmoment (2 * s * D) (by positivity)).const_mul
    (C ^ 2 * Real.exp (2 * s * B))
  convert hm using 1
  funext K
  change ‖H K‖ ^ (2 : ℝ≥0∞).toReal = _
  rw [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs,
    abs_of_nonneg (by dsimp [H]; positivity)]
  dsimp only [H]
  rw [mul_pow, ← Real.exp_nat_mul, mul_assoc (C ^ 2), ← Real.exp_add]
  congr 2
  push_cast
  ring

/-- For each positive spectral pair, the geometry criterion supplies one second moment
bound uniform over the barrier class and over times up to one. -/
theorem rank_short_step_moments (μ : FieldLaw) (hgeom : criterion_geometry μ)
    (a b : PositiveParameter) (A γ m : ℝ) (hA : 1 ≤ A) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (t : ℝ) (ht : 0 < t), t ≤ 1 →
      ∀ h ∈ rankBarrierClass A γ m,
        (∀ᵐ K ∂(μ : Measure Field), rankStepTest a b h t ht K < ∞) ∧
        MemLp (fun K => (rankStepTest a b h t ht K).toReal) 2 (μ : Measure Field) ∧
        eLpNorm (fun K => (rankStepTest a b h t ht K).toReal) 2 (μ : Measure Field) ≤
          ENNReal.ofReal B := by
  let κ := A⁻¹
  have hκ : 0 < κ := inv_pos.mpr (zero_lt_one.trans_le hA)
  obtain ⟨κ', D, hκ', hD, V, hV, _, hmoment, henv⟩ :=
    Single.exists_single_output_envelope μ hgeom κ 1 hκ one_pos
  let W := Brownian.brownianLaw 2 0
  have hW : isTwoSidedWienerVar2 W := (Single.isTwoSidedWienerVar2_iff_kp2 W).mpr
    (Brownian.is_two_sided_brownian_brownianLaw 2 0)
  obtain ⟨_, C, _, hC, htail⟩ := Single.singleTest_tail W hW a b κ' hκ'
  let s := a.1 + b.1
  let H (K : Field) := C * Real.exp (s * (A + D + D * V K))
  have hH : MemLp H 2 (μ : Measure Field) :=
    short_memLp_envelope _ hV hmoment (A + D) D C s hD hC (add_pos a.property b.property)
  refine ⟨(eLpNorm H 2 (μ : Measure Field)).toReal, ENNReal.toReal_nonneg, ?_⟩
  intro t ht ht₁ h hh
  have hu (x : ℝ) : (h x : EReal) ≤ ((A - κ * x ^ 2 : ℝ) : EReal) := by
    apply EReal.coe_le_coe
    rw [mul_comm, ← div_eq_mul_inv]
    exact hh.1 x
  have hbound : ∀ᵐ K ∂(μ : Measure Field),
      rankStepTest a b h t ht K ≤ ENNReal.ofReal (H K) := by
    filter_upwards [henv] with K hK
    rw [rank_stepTest_eq_singleTest_forwardAction]
    have heq : A + D * (1 + V K) = A + D + D * V K := by ring
    exact (htail _ _ (fun y => heq ▸ hK t ht ht₁ _ A hu y)).1
  have hm : AEStronglyMeasurable (fun K => (rankStepTest a b h t ht K).toReal)
      (μ : Measure Field) := (rank_short_step_measurable a b h t ht).ennreal_toReal.aestronglyMeasurable
  have hn : ∀ᵐ K ∂(μ : Measure Field), ‖(rankStepTest a b h t ht K).toReal‖ ≤ H K := by
    filter_upwards [hbound] with K hK
    rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
    simpa only [ENNReal.toReal_ofReal (show 0 ≤ H K by dsimp [H]; positivity)] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top hK
  refine ⟨hbound.mono (fun _ hK => hK.trans_lt ENNReal.ofReal_lt_top), hH.mono' hm hn, ?_⟩
  rw [ENNReal.ofReal_toReal hH.eLpNorm_ne_top]
  exact eLpNorm_mono_ae_real hm hn

private theorem short_abs_integral_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} (hX : Integrable X P) {B : ℝ}
    (hB : eLpNorm X 1 P ≤ ENNReal.ofReal B) (hB₀ : 0 ≤ B) :
    |∫ w, X w ∂P| ≤ B := by
  calc
    _ ≤ ∫ w, ‖X w‖ ∂P := by simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm X
    _ = (eLpNorm X 1 P).toReal := by
      rw [integral_norm_eq_lintegral_enorm hX.aestronglyMeasurable,
        eLpNorm_one_eq_lintegral_enorm hX.aestronglyMeasurable]
    _ ≤ B := by
      simpa only [ENNReal.toReal_ofReal hB₀] using ENNReal.toReal_mono ENNReal.ofReal_ne_top hB

private theorem short_abs_covariance_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X Y : Ω → ℝ}
    (hX : MemLp X 2 P) (hY : MemLp Y 2 P) {B D : ℝ} (hB : 0 ≤ B) (hD : 0 ≤ D)
    (hBX : eLpNorm X 2 P ≤ ENNReal.ofReal B) (hDY : eLpNorm Y 2 P ≤ ENNReal.ofReal D) :
    |cov[X, Y; P]| ≤ 2 * B * D := by
  have hmean {F : Ω → ℝ} (hF : MemLp F 2 P) {E : ℝ} (hE : 0 ≤ E)
      (hn : eLpNorm F 2 P ≤ ENNReal.ofReal E) : |∫ w, F w ∂P| ≤ E :=
    short_abs_integral_le (hF.integrable (by norm_num))
      ((eLpNorm_le_eLpNorm_of_exponent_le (by norm_num : (1 : ℝ≥0∞) ≤ 2)).trans hn) hE
  have hprod : eLpNorm (X * Y) 1 P ≤ ENNReal.ofReal (B * D) := by
    have hh := eLpNorm_le_eLpNorm_mul_eLpNorm_of_norm
      (p := 2) (q := 2) (r := 1) (· * ·) (1 : ℝ≥0)
      (continuous_fst.mul continuous_snd) hX.aestronglyMeasurable hY.aestronglyMeasurable
      (Eventually.of_forall fun w => by simp only [NNReal.coe_one, one_mul, norm_mul, le_rfl])
    rw [ENNReal.coe_one, one_mul] at hh
    exact hh.trans ((mul_le_mul' hBX hDY).trans_eq (ENNReal.ofReal_mul hB).symm)
  have hxy := short_abs_integral_le (hX.integrable_mul hY) hprod (mul_nonneg hB hD)
  have hm := mul_le_mul (hmean hX hB hBX) (hmean hY hD hDY) (abs_nonneg _) hB
  rw [covariance_eq_sub hX hY]
  calc
    _ ≤ |∫ w, (X * Y) w ∂P| + |(∫ w, X w ∂P) * (∫ w, Y w ∂P)| := by
      simpa only [sub_zero, zero_sub, abs_neg] using abs_sub_le (∫ w, (X * Y) w ∂P) 0
        ((∫ w, X w ∂P) * (∫ w, Y w ∂P))
    _ ≤ 2 * B * D := by rw [abs_mul]; linarith only [hxy, hm]

/-- Covariance transfer costs two products of a second moment bound and a joint error bound. -/
theorem rank_short_covariance_transfer {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X X' Y Y' : Ω → ℝ}
    (hX : MemLp X 2 P) (hX' : MemLp X' 2 P) (hY : MemLp Y 2 P) (hY' : MemLp Y' 2 P)
    {B E : ℝ} (hB : 0 ≤ B) (hE : 0 ≤ E)
    (hNX : eLpNorm X' 2 P ≤ ENNReal.ofReal B)
    (hNY : eLpNorm Y 2 P ≤ ENNReal.ofReal B)
    (hEX : eLpNorm (X - X') 2 P ≤ ENNReal.ofReal E)
    (hEY : eLpNorm (Y - Y') 2 P ≤ ENNReal.ofReal E) :
    |cov[X, Y; P] - cov[X', Y'; P]| ≤ 4 * B * E := by
  have hsplit : cov[X, Y; P] - cov[X', Y'; P] =
      cov[X - X', Y; P] + cov[X', Y - Y'; P] := by
    rw [covariance_sub_left hX hX' hY, covariance_sub_right hX' hY hY']
    ring
  rw [hsplit]
  exact (abs_add_le ..).trans (by
    have hx := short_abs_covariance_le (hX.sub hX') hY hE hB hEX hNY
    have hy := short_abs_covariance_le hX' (hY.sub hY') hB hE hNX hEY
    linarith only [hx, hy])

end FPPFluctuations.Landscape.Rank
