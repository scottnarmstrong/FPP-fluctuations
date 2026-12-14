module

public import FPPFluctuations.Landscape.Main.Single.Grid.Mesh
import FPPFluctuations.Landscape.Main.Single.Localize.Localization
import FPPFluctuations.Landscape.Main.Single.Positive.Moment
import FPPFluctuations.Landscape.Main.Single.Negative.NegativeMoment
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality

/-! Exponential height moments and Gaussian localization control the clipping and window
errors uniformly at every center (ls:293–295). -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology BigOperators

namespace FPPFluctuations.Landscape.Single

open KPZDirectedLandscape

private theorem single_grid_power_le_exp {q b u : ℝ} (hq : 0 < q)
    (hb : 0 < b) (hu : 0 ≤ u) :
    (2 * u) ^ q ≤ (2 * q / b) ^ q * Real.exp (b * u) := by
  have hbase : b * u / q ≤ Real.exp (b * u / q) :=
    (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
  have hle : 2 * u ≤ (2 * q / b) * Real.exp (b * u / q) := by
    calc
      2 * u = (2 * q / b) * (b * u / q) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hbase (by positivity)
  have hscale : 0 ≤ 2 * q / b := by positivity
  calc
    (2 * u) ^ q ≤ ((2 * q / b) * Real.exp (b * u / q)) ^ q :=
      Real.rpow_le_rpow (by positivity) hle hq.le
    _ = _ := by
      rw [Real.mul_rpow hscale (Real.exp_pos _).le, ← Real.exp_mul, div_mul_cancel₀ _ hq.ne']

private theorem single_grid_uniform_exp_abs (μ : FieldLaw) (hμ : continuum_criterion μ)
    (W : ProbabilityMeasure C(ℝ, ℝ)) (hW : isTwoSidedWienerVar2 W) (t : ℝ) (ht : 0 < t) :
    ∃ a B : ℝ, 0 < a ∧ 0 < B ∧ ∀ x : ℝ,
      Integrable (fun w => Real.exp (a * |(heightChange t ht univ 0 x w).toReal|))
        (singleProductLaw μ W) ∧
      (∫ w, Real.exp (a * |(heightChange t ht univ 0 x w).toReal|)
        ∂singleProductLaw μ W) ≤ B := by
  obtain ⟨b, B, hb, hB, hneg⟩ := single_heightChange_negative_moment μ hμ W hW t ht
  let a := min b 1
  have ha : 0 < a := lt_min hb zero_lt_one
  obtain ⟨D, hD, hpos⟩ :=
    single_heightChange_positive_moments μ hμ.2.2.2.1 W hW t ht a ha
  refine ⟨a, D + B, ha, add_pos hD hB, fun x => ?_⟩
  let ν := singleProductLaw μ W
  let H (w : BrownianField) := (heightChange t ht univ 0 x w).toReal
  let F (w : BrownianField) := Real.exp (a * |H w|)
  let P (w : BrownianField) := Real.exp (a * H w)
  let N (w : BrownianField) := Real.exp (-b * H w)
  have hF : Measurable F := (measurable_const.mul
    (continuous_abs.measurable.comp (measurable_heightChange t ht univ 0 x).ereal_toReal)).exp
  obtain ⟨hPI, hP⟩ := hpos x
  obtain ⟨hNI, hN⟩ := hneg x
  have hdom (w : BrownianField) : ‖F w‖ ≤ P w + N w := by
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_pos _).le]
    rcases le_or_gt 0 (H w) with hw | hw
    · rw [abs_of_nonneg hw]
      change P w ≤ P w + N w
      exact le_add_of_nonneg_right (Real.exp_pos _).le
    · have hFN : F w ≤ N w := by
        change Real.exp (a * |H w|) ≤ Real.exp (-b * H w)
        rw [abs_of_neg hw, neg_mul, ← mul_neg]
        exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (min_le_left b 1)
          (neg_nonneg.mpr hw.le))
      exact hFN.trans (le_add_of_nonneg_left (Real.exp_pos _).le)
  have hsum : Integrable (P + N) ν := hPI.add hNI
  have hFI : Integrable F ν := hsum.mono' hF.aestronglyMeasurable (ae_of_all _ hdom)
  refine ⟨hFI, ?_⟩
  calc
    _ ≤ ∫ w, (P + N) w ∂ν :=
      integral_mono_ae hFI hsum (ae_of_all _ fun w => (le_abs_self (F w)).trans
        (by simpa only [Real.norm_eq_abs, Pi.add_apply] using hdom w))
    _ = (∫ w, P w ∂ν) + ∫ w, N w ∂ν := integral_add hPI hNI
    _ ≤ _ := add_le_add hP hN

private theorem single_grid_clipped_power_error {ν : Measure BrownianField} [IsFiniteMeasure ν]
    {Y H : BrownianField → ℝ} (hmeas : Measurable (Y - H)) {s : Set BrownianField}
    (hs : MeasurableSet s) {q a b B D R : ℝ} (hq : 0 < q) (hb : 0 < b)
    (hba : b + b ≤ a) (hD : 0 ≤ D)
    (hY : ∀ w, |Y w| ≤ R ^ 2)
    (hagree : ∀ w ∉ s, |H w| ≤ R ^ 2 → Y w = H w)
    (hprob : ν s ≤ ENNReal.ofReal (D * Real.exp (-(b + b) * R ^ 2)))
    (hI : Integrable (fun w => Real.exp (a * |H w|)) ν)
    (hB : (∫ w, Real.exp (a * |H w|) ∂ν) ≤ B) :
    Integrable (fun w => |Y w - H w| ^ q) ν ∧
      (∫ w, |Y w - H w| ^ q ∂ν) ≤ (2 * q / b) ^ q * (D + B) * Real.exp (-b * R ^ 2) := by
  let K := (2 * q / b) ^ q
  have hK : 0 ≤ K := Real.rpow_nonneg (by positivity) _
  let M := K * Real.exp (-b * R ^ 2)
  have hM : 0 ≤ M := mul_nonneg hK (Real.exp_pos _).le
  let L := (2 * R ^ 2) ^ q
  have hL : 0 ≤ L := Real.rpow_nonneg (by positivity) _
  let J := s.indicator (fun _ : BrownianField => L)
  let E (w : BrownianField) := M * Real.exp (a * |H w|)
  have hE (w : BrownianField) : 0 ≤ E w := mul_nonneg hM (Real.exp_pos _).le
  have hJ (w : BrownianField) : 0 ≤ J w := indicator_nonneg (fun _ _ => hL) _
  have hbound (w : BrownianField) : |Y w - H w| ^ q ≤ J w + E w := by
    by_cases hw : |H w| ≤ R ^ 2
    · by_cases hws : w ∈ s
      · have habs : |Y w - H w| ≤ 2 * R ^ 2 :=
          (abs_sub _ _).trans (by linarith only [hY w, hw])
        rw [show J w = L from indicator_of_mem hws _]
        exact (Real.rpow_le_rpow (abs_nonneg _) habs hq.le).trans (le_add_of_nonneg_right (hE w))
      · rw [hagree w hws hw, sub_self, abs_zero, Real.zero_rpow hq.ne']
        exact add_nonneg (hJ w) (hE w)
    · have hlarge := le_of_lt (lt_of_not_ge hw)
      have habs : |Y w - H w| ≤ 2 * |H w| :=
        (abs_sub _ _).trans (by linarith only [hY w, hlarge])
      have hexp : b * |H w| ≤ -b * R ^ 2 + a * |H w| := by
        have h₁ := mul_le_mul_of_nonneg_left hlarge hb.le
        have h₂ := mul_le_mul_of_nonneg_right hba (abs_nonneg (H w))
        linarith only [h₁, h₂]
      calc
        _ ≤ (2 * |H w|) ^ q := Real.rpow_le_rpow (abs_nonneg _) habs hq.le
        _ ≤ K * Real.exp (b * |H w|) := single_grid_power_le_exp hq hb (abs_nonneg _)
        _ ≤ E w := by
          calc
            _ ≤ K * Real.exp (-b * R ^ 2 + a * |H w|) :=
              mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp) hK
            _ = E w := by rw [Real.exp_add]; exact (mul_assoc _ _ _).symm
        _ ≤ _ := le_add_of_nonneg_left (hJ w)
  have hJI : Integrable J ν := (integrable_const L).indicator hs
  have hEI : Integrable E ν := hI.const_mul M
  let G (w : BrownianField) := |Y w - H w| ^ q
  have hG : Measurable G :=
    ((continuous_abs.rpow_const (fun _ => Or.inr hq.le)).measurable).comp hmeas
  have hnorm (w : BrownianField) : ‖G w‖ = G w :=
    Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
  have hGI : Integrable G ν := (hJI.add hEI).mono' hG.aestronglyMeasurable
    (ae_of_all _ fun w => (hnorm w).trans_le (hbound w))
  have hsprob : ν.real s ≤ D * Real.exp (-(b + b) * R ^ 2) :=
    ENNReal.toReal_le_of_le_ofReal (mul_nonneg hD (Real.exp_pos _).le) hprob
  have hJint : (∫ w, J w ∂ν) ≤ M * D := by
    rw [integral_indicator_const L hs, smul_eq_mul]
    calc
      _ ≤ (D * Real.exp (-(b + b) * R ^ 2)) * L :=
        mul_le_mul_of_nonneg_right hsprob hL
      _ ≤ (D * Real.exp (-(b + b) * R ^ 2)) * (K * Real.exp (b * R ^ 2)) :=
        mul_le_mul_of_nonneg_left (single_grid_power_le_exp hq hb (sq_nonneg R))
          (mul_nonneg hD (Real.exp_pos _).le)
      _ = M * D := by
        dsimp only [M]
        calc
          _ = K * (Real.exp (-(b + b) * R ^ 2) * Real.exp (b * R ^ 2)) * D := by ring
          _ = _ := by rw [← Real.exp_add, show -(b + b) * R ^ 2 + b * R ^ 2 = -b * R ^ 2 by ring]
  refine ⟨hGI, ?_⟩
  calc
    _ ≤ ∫ w, J w + E w ∂ν := integral_mono_ae hGI (hJI.add hEI) (ae_of_all _ hbound)
    _ = (∫ w, J w ∂ν) + M * ∫ w, Real.exp (a * |H w|) ∂ν := by
      rw [integral_add hJI hEI, integral_const_mul]
    _ ≤ M * D + M * B := add_le_add hJint (mul_le_mul_of_nonneg_left hB hM)
    _ = _ := by dsimp only [M, K]; ring

private theorem single_grid_window_error (μ : FieldLaw) (hμ : continuum_criterion μ)
    (W : ProbabilityMeasure C(ℝ, ℝ)) (hW : isTwoSidedWienerVar2 W) (t : ℝ) (ht : 0 < t)
    {η q A : ℝ} (hη : 0 < η) (hq : 0 < q) :
    ∃ R₀ : ℝ, 0 < R₀ ∧ ∀ R ≥ R₀, ∀ x : ℝ,
      eLpNorm (fun w => singleClippedWindow R x (η * R) t ht w -
        (heightChange t ht univ 0 x w).toReal) (ENNReal.ofReal q) (singleProductLaw μ W) ≤
          ENNReal.ofReal (R ^ (-A)) := by
  obtain ⟨r₀, c, D, hr₀, hc, hD, hloc⟩ := measure_heightChange_ne_restrict μ hμ W hW t ht
  obtain ⟨a, B, ha, hB, hexp⟩ := single_grid_uniform_exp_abs μ hμ W hW t ht
  let b := min (a / 2) (c * η ^ 2 / 2)
  have hb : 0 < b := lt_min (by positivity) (by positivity)
  have hba : b + b ≤ a := by linarith only [min_le_left (a / 2) (c * η ^ 2 / 2)]
  have hbc : b + b ≤ c * η ^ 2 := by linarith only [min_le_right (a / 2) (c * η ^ 2 / 2)]
  let K := (2 * q / b) ^ q * (D + B)
  have hK : 0 ≤ K := mul_nonneg (Real.rpow_nonneg (by positivity) _) (by positivity)
  have hdecay := ((isLittleO_exp_neg_mul_rpow_atTop hb ((-A) * q)).const_mul_left K).eventuallyLE
  obtain ⟨R₁, hR₁⟩ := eventually_atTop.mp hdecay
  refine ⟨max 1 (max R₁ (r₀ / η)), (zero_lt_one.trans_le (le_max_left _ _)), ?_⟩
  intro R hR x
  have hRone : 1 ≤ R := (le_max_left _ _).trans hR
  have hRpos : 0 < R := zero_lt_one.trans_le hRone
  have hηR : r₀ ≤ η * R := by
    rw [mul_comm η]
    exact (div_le_iff₀ hη).mp ((le_max_right R₁ _).trans ((le_max_right 1 _).trans hR))
  let ν := singleProductLaw μ W
  let : IsProbabilityMeasure ν := by dsimp only [ν, singleProductLaw]; infer_instance
  let Y := singleClippedWindow R x (η * R) t ht
  let H (w : BrownianField) := (heightChange t ht univ 0 x w).toReal
  let s := {w | heightChange t ht univ 0 x w ≠
    heightChange t ht (Icc (x - η * R) (x + η * R)) 0 x w}
  have hs : MeasurableSet s := (measurableSet_eq_fun
    (measurable_heightChange t ht univ 0 x)
    (measurable_heightChange t ht (Icc (x - η * R) (x + η * R)) 0 x)).compl
  have hmeas : Measurable (Y - H) := (measurable_singleClippedWindow _ _ _ _ _).sub
    (measurable_heightChange t ht univ 0 x).ereal_toReal
  have hprob : ν s ≤ ENNReal.ofReal (D * Real.exp (-(b + b) * R ^ 2)) := by
    refine (hloc x (η * R) hηR).trans (ENNReal.ofReal_le_ofReal ?_)
    apply mul_le_mul_of_nonneg_left _ hD.le
    apply Real.exp_le_exp.mpr
    have hh := mul_le_mul_of_nonneg_right hbc (sq_nonneg R)
    calc
      -c * (η * R) ^ 2 = -(c * η ^ 2 * R ^ 2) := by ring
      _ ≤ -(b + b) * R ^ 2 := by linarith only [hh]
  have hagree (w : BrownianField) (hw : w ∉ s) (hclip : |H w| ≤ R ^ 2) : Y w = H w := by
    have heq : heightChange t ht univ 0 x w =
        heightChange t ht (Icc (x - η * R) (x + η * R)) 0 x w := not_ne_iff.mp hw
    obtain ⟨hl, hu⟩ := abs_le.mp hclip
    unfold Y singleClippedWindow
    rw [← heq]
    change max (-R ^ 2) (min (R ^ 2) (H w)) = H w
    rw [min_eq_right hu, max_eq_right hl]
  obtain ⟨hI, herr⟩ := single_grid_clipped_power_error hmeas hs hq hb hba hD.le
    (fun w => abs_single_grid_clip_le R _) hagree hprob (hexp x).1 (hexp x).2
  have hpow : (∫ w, |Y w - H w| ^ q ∂ν) ≤ (R ^ (-A)) ^ q := by
    refine herr.trans ?_
    change K * Real.exp (-b * R ^ 2) ≤ _
    have hexp_le : Real.exp (-b * R ^ 2) ≤ Real.exp (-b * R) := by
      have hh := mul_nonneg hRpos.le (sub_nonneg.mpr hRone)
      have hsquare : R ≤ R ^ 2 := by nlinarith only [hh]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hsquare (neg_nonpos.mpr hb.le))
    have hlinear := hR₁ R ((le_max_left R₁ (r₀ / η)).trans ((le_max_right 1 _).trans hR))
    rw [Real.norm_of_nonneg (mul_nonneg hK (Real.exp_pos _).le),
      Real.norm_of_nonneg (Real.rpow_nonneg hRpos.le _), Real.rpow_mul hRpos.le] at hlinear
    exact (mul_le_mul_of_nonneg_left hexp_le hK).trans hlinear
  change eLpNorm (Y - H) _ ν ≤ _
  rw [single_grid_eLpNorm_eq_integral hmeas hq hI]
  calc
    _ ≤ (ENNReal.ofReal ((R ^ (-A)) ^ q)) ^ (1 / q) :=
      ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hpow) (by positivity)
    _ = _ := by
      rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (Real.rpow_nonneg hRpos.le _) _)
        (by positivity), ← Real.rpow_mul (Real.rpow_nonneg hRpos.le _),
        mul_one_div_cancel hq.ne', Real.rpow_one]

theorem exists_single_clipped_grid (μ : FieldLaw) (hμ : continuum_criterion μ)
    (W : ProbabilityMeasure C(ℝ, ℝ)) (hW : isTwoSidedWienerVar2 W) (t : ℝ) (ht : 0 < t)
    (η p A : ℝ) (hη : 0 < η) (hp : 0 < p) (_hA : 0 < A) :
    ∃ C R₀ : ℝ, 0 < C ∧ 0 < R₀ ∧ ∀ R ≥ R₀, ∀ x : ℝ,
      ∃ (n : ℕ) (z : Fin (n + 1) → ℝ),
        (∀ j, z j ∈ Icc (x - η * R) (x + η * R)) ∧
        eLpNorm (fun w => singleClippedGridMaximum R x z t ht w -
          (heightChange t ht univ 0 x w).toReal) (ENNReal.ofReal p) (singleProductLaw μ W) ≤
          ENNReal.ofReal (C * R ^ (-A)) := by
  let q := max p 1
  have hq : 0 < q := hp.trans_le (le_max_left _ _)
  have hq1 : 1 ≤ ENNReal.ofReal q := by
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal (le_max_right p 1)
  obtain ⟨R₀, hR₀, htail⟩ := single_grid_window_error μ hμ W hW t ht hη hq (A := A)
  refine ⟨2, R₀, by norm_num, hR₀, fun R hR x => ?_⟩
  have hRpos := hR₀.trans_le hR
  let ν := singleProductLaw μ W
  let : IsProbabilityMeasure ν := by dsimp only [ν, singleProductLaw]; infer_instance
  let ε := R ^ (-A)
  have hε : 0 < ε := Real.rpow_pos_of_pos hRpos _
  obtain ⟨n, z, hz, hmesh⟩ :=
    exists_single_grid_window_approx ν R x (η * R) t (mul_nonneg hη.le hRpos.le) ht hq hε
  refine ⟨n, z, hz, ?_⟩
  let Y := singleClippedWindow R x (η * R) t ht
  let H (w : BrownianField) := (heightChange t ht univ 0 x w).toReal
  let F := singleClippedGridMaximum R x z t ht
  change eLpNorm (F - H) _ ν ≤ _
  have heq : F - H = (F - Y) - (H - Y) := by ext w; change F w - H w = _; simp only [Pi.sub_apply]; ring
  calc
    _ ≤ eLpNorm (F - H) (ENNReal.ofReal q) ν :=
      eLpNorm_le_eLpNorm_of_exponent_le (ENNReal.ofReal_le_ofReal (le_max_left p 1))
    _ ≤ eLpNorm (F - Y) (ENNReal.ofReal q) ν + eLpNorm (Y - H) (ENNReal.ofReal q) ν := by
      rw [heq]
      have hneg : H - Y = -(Y - H) := by ext w; simp only [Pi.sub_apply, Pi.neg_apply, neg_sub]
      exact (eLpNorm_sub_le hq1).trans_eq (by rw [hneg, eLpNorm_neg])
    _ ≤ ENNReal.ofReal ε + ENNReal.ofReal ε := add_le_add hmesh (htail R hR x)
    _ = _ := by rw [← ENNReal.ofReal_add hε.le hε.le, two_mul]

end FPPFluctuations.Landscape.Single

end
