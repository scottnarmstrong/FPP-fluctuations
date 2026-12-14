module

public import FPPFluctuations.Landscape.Main.Rank.Bridge.Profile
import FPPFluctuations.Landscape.Main.Rank.Bridge.TestLaws
import FPPFluctuations.Landscape.Main.Single.TestTail.Tail
import FPPFluctuations.Landscape.Main.Single.Wiener.Bridge
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
import Mathlib.MeasureTheory.Function.LpSpace.Basic

/-! Transfer from uniform approximation on a window to the Brownian test,
using the parabolic tail and fourth moments (ls:591–595). -/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace FPPFluctuations.Landscape.Rank

open KPZDirectedLandscape

theorem rank_couple_profileTest_eq_single (lam nu : PositiveParameter) (h : C(ℝ, ℝ)) :
    rankProfileTest lam nu h = Single.singleTest (Brownian.brownianLaw 2 0) lam nu
      (fun x => (h x : EReal)) := by
  rw [rankProfileTest, rank_singleTest_eq_lintegral_exp]
  simp only [rank_ereal_exp_eq_payoff]

private theorem couple_restrict_eq (lam nu : PositiveParameter) (L : ℝ) (f : ℝ → ℝ) :
    Single.singleTest (Brownian.brownianLaw 2 0) lam nu
      (Single.restrictBarrier (Icc (-L) L) (fun x => (f x : EReal))) =
      ENNReal.ofReal (1 / (lam.1 + nu.1)) *
        ∫⁻ B, ⨆ x : Icc (-L) L, rankPayoff lam nu (f x) x B
          ∂(Brownian.brownianLaw 2 0 : Measure C(ℝ, ℝ)) := by
  classical
  rw [rank_singleTest_eq_lintegral_exp]
  congr 1
  apply lintegral_congr
  intro B
  apply le_antisymm
  · apply iSup_le
    intro x
    by_cases hx : x ∈ Icc (-L) L
    · simp only [Single.restrictBarrier, ite_eq_left hx, rank_ereal_exp_eq_payoff]
      exact le_iSup (fun x : Icc (-L) L => rankPayoff lam nu (f x) x B) ⟨x, hx⟩
    · simp only [Single.restrictBarrier, ite_eq_right hx, EReal.bot_sub,
        EReal.coe_mul_bot_of_pos (add_pos lam.property nu.property), EReal.exp_bot, zero_le]
  · apply iSup_le
    intro x
    refine le_iSup_of_le (x : ℝ) ?_
    simp only [Single.restrictBarrier, ite_eq_left x.property, rank_ereal_exp_eq_payoff, le_rfl]

private theorem couple_restrict_compare (lam nu : PositiveParameter) (L η : ℝ) (f g : ℝ → ℝ)
    (hfg : ∀ x ∈ Icc (-L) L, f x ≤ g x + η) :
    Single.singleTest (Brownian.brownianLaw 2 0) lam nu
      (Single.restrictBarrier (Icc (-L) L) (fun x => (f x : EReal))) ≤
      ENNReal.ofReal (Real.exp ((lam.1 + nu.1) * η)) *
        Single.singleTest (Brownian.brownianLaw 2 0) lam nu
          (Single.restrictBarrier (Icc (-L) L) (fun x => (g x : EReal))) := by
  rw [couple_restrict_eq, couple_restrict_eq, mul_left_comm]
  rw [← lintegral_const_mul' (ENNReal.ofReal (Real.exp ((lam.1 + nu.1) * η))) _
    ENNReal.ofReal_ne_top]
  refine mul_le_mul_right (lintegral_mono fun B => ?_) _
  rw [ENNReal.mul_iSup]
  refine iSup_mono fun x => ?_
  unfold rankPayoff
  rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
  apply ENNReal.ofReal_le_ofReal
  apply Real.exp_le_exp.mpr
  have hh : f x ≤ g x + η := hfg x x.property
  have hh' : f x - B x - 2 * lam.1 * max (-(x : ℝ)) 0 - 2 * nu.1 * max (x : ℝ) 0 ≤
      η + (g x - B x - 2 * lam.1 * max (-(x : ℝ)) 0 - 2 * nu.1 * max (x : ℝ) 0) := by
    linarith only [hh]
  simpa only [mul_add] using mul_le_mul_of_nonneg_left hh'
    (add_pos lam.property nu.property).le

/-- Two profiles within η on the central window have tests differing by
at most a multiplicative central error plus a Gaussian spatial tail. -/
theorem rank_couple_test_bounds (lam nu : PositiveParameter) (b : ℝ) (hb : 0 < b) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ (M : ℝ) (f g : ℝ → ℝ),
      (∀ x, f x ≤ M - b * x ^ 2) → (∀ x, g x ≤ M - b * x ^ 2) →
      let Z := fun v : ℝ → ℝ => (Single.singleTest (Brownian.brownianLaw 2 0)
        lam nu (fun x => (v x : EReal))).toReal
      let H := C * Real.exp ((lam.1 + nu.1) * M)
      |Z f - Z g| ≤ H ∧
      ∀ (L η : ℝ), 0 ≤ L → 0 ≤ η →
        (∀ x, |x| ≤ L → |f x - g x| ≤ η) →
        |Z f - Z g| ≤
          (Real.exp ((lam.1 + nu.1) * η) - 1 + Real.exp (-c * L ^ 2)) * H := by
  let W := Brownian.brownianLaw 2 0
  have hW : isTwoSidedWienerVar2 W := (Single.isTwoSidedWienerVar2_iff_kp2 W).mpr
    (Brownian.is_two_sided_brownian_brownianLaw 2 0)
  obtain ⟨c, C, hc, hC, htail⟩ := Single.singleTest_tail W hW lam nu b hb
  refine ⟨c, C, hc, hC, ?_⟩
  intro M f g hf hg Z H
  let a := lam.1 + nu.1
  have ha := add_pos lam.property nu.property
  let T (v : ℝ → ℝ) := Single.singleTest W lam nu (fun x => (v x : EReal))
  have hfull (v : ℝ → ℝ) (hv : ∀ x, v x ≤ M - b * x ^ 2) : T v ≤ ENNReal.ofReal H :=
    (htail M _ (fun x => EReal.coe_le_coe (hv x))).1
  have hH : 0 ≤ H := by dsimp [H]; positivity
  have hbound (v : ℝ → ℝ) (hv : ∀ x, v x ≤ M - b * x ^ 2) : Z v ≤ H := by
    have hh := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hfull v hv)
    rwa [ENNReal.toReal_ofReal hH] at hh
  refine ⟨abs_le.mpr ⟨by linarith only [hbound g hg, ENNReal.toReal_nonneg (a := T f)],
    by linarith only [hbound f hf, ENNReal.toReal_nonneg (a := T g)]⟩, ?_⟩
  intro L η hL hη hclose
  let short (v : ℝ → ℝ) := Single.singleTest W lam nu
    (Single.restrictBarrier (Icc (-L) L) (fun x => (v x : EReal)))
  let R := C * Real.exp (a * M - c * L ^ 2)
  let k := Real.exp (a * η)
  have hk : 1 ≤ k := Real.one_le_exp (mul_nonneg ha.le hη)
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have diff (u v : ℝ → ℝ) (hu : ∀ x, u x ≤ M - b * x ^ 2)
      (hv : ∀ x, v x ≤ M - b * x ^ 2)
      (huv : ∀ x ∈ Icc (-L) L, u x ≤ v x + η) :
      Z u - Z v ≤ (k - 1 + Real.exp (-c * L ^ 2)) * H := by
    have htailu := (htail M _ (fun x => EReal.coe_le_coe (hu x))).2 L hL
    have htailv := (htail M _ (fun x => EReal.coe_le_coe (hv x))).2 L hL
    have hle : T u ≤ ENNReal.ofReal k * T v + ENNReal.ofReal R :=
      htailu.2.trans (add_le_add
        ((couple_restrict_compare lam nu L η u v huv).trans
          (mul_le_mul_right htailv.1 _)) le_rfl)
    have htop : T v ≠ ⊤ := ((hfull v hv).trans_lt ENNReal.ofReal_lt_top).ne
    have htop₁ : ENNReal.ofReal k * T v ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top htop
    have hn := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨htop₁, ENNReal.ofReal_ne_top⟩) hle
    rw [ENNReal.toReal_add htop₁ ENNReal.ofReal_ne_top, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (zero_le_one.trans hk), ENNReal.toReal_ofReal hR] at hn
    have hR' : R = Real.exp (-c * L ^ 2) * H := by
      dsimp only [R, H, a]
      rw [sub_eq_add_neg, Real.exp_add]
      ring
    change Z u ≤ k * Z v + R at hn
    calc
      _ ≤ (k - 1) * Z v + R := by linarith only [hn]
      _ ≤ _ := by
        rw [hR', add_mul]
        exact add_le_add (mul_le_mul_of_nonneg_left (hbound v hv) (sub_nonneg.mpr hk)) le_rfl
  refine abs_le.mpr ⟨?_, diff f g hf hg fun x hx => ?_⟩
  · have hh := diff g f hg hf fun x hx => by
      have hh := (abs_le.mp (hclose x (abs_le.mpr hx))).1
      linarith only [hh]
    linarith only [hh]
  · have hh := (abs_le.mp (hclose x (abs_le.mpr hx))).2
    linarith only [hh]

/-- Fourth moments bound the cost of the exceptional event by its probability
to the one-quarter power. -/
theorem rank_couple_eLpNorm_error {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {f H : Ω → ℝ} (hf : Measurable f) (hH : Measurable H) (hH₀ : ∀ w, 0 ≤ H w)
    (s : Set Ω) (hs : MeasurableSet s) (k : ℝ) (hk : 0 ≤ k)
    (hfull : ∀ᵐ w ∂P, |f w| ≤ H w)
    (hgood : ∀ᵐ w ∂P, w ∉ s → |f w| ≤ k * H w) :
    eLpNorm f 2 P ≤ ENNReal.ofReal k * eLpNorm H 2 P +
      eLpNorm H 4 P * (P s) ^ ((1 : ℝ) / 4) := by
  classical
  let kH (w : Ω) := k * H w
  have hdom : ∀ᵐ w ∂P, ‖f w‖ ≤ kH w + s.indicator H w := by
    filter_upwards [hfull, hgood] with w hw hg
    rw [Real.norm_eq_abs]
    by_cases h : w ∈ s
    · rw [indicator_of_mem h]
      exact hw.trans (le_add_of_nonneg_left (mul_nonneg hk (hH₀ w)))
    · rw [indicator_of_notMem h, add_zero]
      exact hg h
  have hscalar : eLpNorm kH 2 P = ENNReal.ofReal k * eLpNorm H 2 P := by
    have hh := eLpNorm_const_smul k H 2 P
    change eLpNorm (k • H) 2 P = _
    simpa only [Real.enorm_eq_ofReal_abs, abs_of_nonneg hk] using hh
  have hind : eLpNorm (s.indicator H) 2 P ≤ eLpNorm H 4 P * (P s) ^ ((1 : ℝ) / 4) := by
    rw [eLpNorm_indicator_eq_eLpNorm_restrict hs]
    calc
      _ ≤ eLpNorm H 4 (P.restrict s) * (P s) ^ ((1 : ℝ) / 4) := by
        have hh := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ := P.restrict s)
          (p := 2) (q := 4) (by norm_num) hH.aestronglyMeasurable
        norm_num [Measure.restrict_apply_univ] at hh ⊢
        exact hh
      _ ≤ _ := mul_le_mul_left (eLpNorm_mono_measure H Measure.restrict_le_self) _
  calc
    _ ≤ eLpNorm (kH + s.indicator H) 2 P :=
      eLpNorm_mono_ae_real hf.aestronglyMeasurable hdom
    _ ≤ eLpNorm kH 2 P + eLpNorm (s.indicator H) 2 P :=
      eLpNorm_add_le (by norm_num : (1 : ℝ≥0∞) ≤ 2)
    _ ≤ _ := add_le_add (le_of_eq hscalar) hind

end FPPFluctuations.Landscape.Rank
