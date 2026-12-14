module

public import Mathlib.Algebra.Order.Round
public import FPPFluctuations.Landscape.Main.Lattice.Grid.Ratio
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-! Rounding a fixed finite set of transverse coordinates onto the comparison grid
in the proof of Corollary BM (ls:885). -/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace FPPFluctuations.Landscape.Lattice

/-- Rounding in physical units has an error of at most half a lattice spacing. -/
theorem km4_bpath_round_error (a x : ℝ) (ha : 0 < a) :
    |(round (a * x) : ℝ) / a - x| ≤ (1 / 2 : ℝ) / a := by
  have he : x = (a * x) / a := by field_simp
  conv_lhs => rw [show (round (a * x) : ℝ) / a - x = ((round (a * x) : ℝ) - a * x) / a by rw [sub_div, ← he]]
  rw [abs_div, abs_of_pos ha, abs_sub_comm]
  exact div_le_div_of_nonneg_right (abs_sub_round _) ha.le

/-- The nearest-power base tends to infinity together with the original index. -/
theorem km4_bpath_nearestPowerBase_atTop :
    Tendsto nearestPowerBase atTop atTop := by
  have hh := km4_nearest_power_ratio.eventually (lt_mem_nhds (show (1 / 2 : ℝ) < 1 by norm_num))
  apply tendsto_atTop.2
  intro K
  let L : ℕ+ := ⟨2 * (K : ℕ) ^ 20 + 1, Nat.succ_pos _⟩
  filter_upwards [hh, eventually_ge_atTop L] with n hn hnL
  by_contra! h
  have hK : ((nearestPowerBase n : ℕ) : ℝ) ≤ ((K : ℕ) : ℝ) := by
    exact_mod_cast (show (nearestPowerBase n : ℕ) ≤ (K : ℕ) from h.le)
  have hn' : 0 < ((n : ℕ) : ℝ) := by exact_mod_cast n.pos
  have hL : 2 * ((K : ℕ) : ℝ) ^ 20 + 1 ≤ ((n : ℕ) : ℝ) := by
    exact_mod_cast (show 2 * (K : ℕ) ^ 20 + 1 ≤ (n : ℕ) from hnL)
  have hpow := pow_le_pow_left₀ (Nat.cast_nonneg _) hK 20
  have hd := (lt_div_iff₀ hn').mp hn
  linarith only [hL, hpow, hd]

/-- Rounded sites converge to their real arguments in the rescaled coordinates. -/
theorem km4_bpath_tendsto_round_div {ι : Type*} {l : Filter ι} {a : ι → ℝ}
    (ha : ∀ i, 0 < a i) (hlarge : Tendsto a l atTop) (x : ℝ) :
    Tendsto (fun i => (round (a i * x) : ℝ) / a i) l (𝓝 x) := by
  apply Metric.tendsto_nhds.2
  intro ε hε
  have h := (tendsto_inv_atTop_zero.comp hlarge).const_mul (1 / 2 : ℝ)
  simp only [mul_zero] at h
  filter_upwards [h.eventually (gt_mem_nhds hε)] with i hi
  rw [Real.dist_eq]
  exact (km4_bpath_round_error (a i) x (ha i)).trans_lt (by simpa only [div_eq_mul_inv, Function.comp_apply] using hi)

/-- The rounded image of a fixed increasing vector obeys the Gaussian comparison window
and the minimum separation, whenever the physical scale is comparable to the window. -/
theorem km4_bpath_eventually_round_grid {ι : Type*} {l : Filter ι} {a s : ι → ℝ}
    {d c C : ℝ} (hd : 0 < d) (hc : 0 < c) (hC : 0 < C)
    (hs : ∀ i, 0 < s i) (ht : Tendsto s l atTop)
    (ha : ∀ᶠ i in l, c * s i ^ (2 / 3 : ℝ) ≤ a i ∧ a i ≤ C * s i ^ (2 / 3 : ℝ))
    {m : ℕ} (x : Fin m → ℝ) (hx : StrictMono x) :
    ∃ R : ℝ, 0 < R ∧ ∀ᶠ i in l,
      (∀ j, |(round (a i * x j) : ℝ)| ≤ R * s i ^ (2 / 3 : ℝ)) ∧
      ∀ j k, j < k →
        s i ^ (2 / 3 - d : ℝ) ≤ (round (a i * x k) : ℝ) - (round (a i * x j) : ℝ) := by
  classical
  let R := C * (∑ j, |x j|) + 1
  have hsum : 0 ≤ ∑ j, |x j| := Finset.sum_nonneg fun j _ => abs_nonneg (x j)
  have hR : 0 < R := by dsimp [R]; positivity
  have hpow : Tendsto (fun i => s i ^ (2 / 3 : ℝ)) l atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 2 / 3)).comp ht
  have hdecay : Tendsto (fun i => s i ^ (-d)) l (𝓝 0) :=
    (tendsto_rpow_neg_atTop hd).comp ht
  have hb (j k : Fin m) : ∀ᶠ i in l, j < k →
      s i ^ (2 / 3 - d : ℝ) ≤ (round (a i * x k) : ℝ) - (round (a i * x j) : ℝ) := by
    by_cases hjk : j < k
    · have hδ := sub_pos.mpr (hx hjk)
      filter_upwards [ha, (tendsto_atTop.1 hpow) (2 / (c * (x k - x j))),
        hdecay.eventually (gt_mem_nhds (show 0 < c * (x k - x j) / 2 by positivity))] with i hi hbig hsmall _
      have hbig' := (div_le_iff₀ (mul_pos hc hδ)).mp hbig
      have hsep := mul_le_mul_of_nonneg_right hi.1 hδ.le
      have hround₁ := (abs_le.mp (abs_sub_round (a i * x j))).1
      have hround₂ := (abs_le.mp (abs_sub_round (a i * x k))).2
      have hscale : s i ^ (2 / 3 - d : ℝ) ≤ s i ^ (2 / 3 : ℝ) * (c * (x k - x j) / 2) := by
        rw [sub_eq_add_neg, Real.rpow_add (hs i)]
        exact mul_le_mul_of_nonneg_left hsmall.le (Real.rpow_nonneg (hs i).le _)
      calc
        _ ≤ _ := hscale
        _ ≤ _ := by linarith only [hbig', hsep, hround₁, hround₂]
    · exact Eventually.of_forall fun _ h => (hjk h).elim
  refine ⟨R, hR, ?_⟩
  filter_upwards [ha, (tendsto_atTop.1 hpow) 1,
    (eventually_all.2 fun j => eventually_all.2 (hb j))] with i hi hi₁ hij
  refine ⟨fun j => ?_, hij⟩
  have ha₀ : 0 ≤ a i := (by positivity : 0 ≤ c * s i ^ (2 / 3 : ℝ)).trans hi.1
  have hj : |x j| ≤ ∑ k, |x k| := Finset.single_le_sum (fun k _ => abs_nonneg (x k))
    (Finset.mem_univ j)
  calc
    |(round (a i * x j) : ℝ)| ≤ |a i * x j| + 1 / 2 := by
      have h := abs_sub_round (a i * x j)
      rw [abs_sub_comm] at h
      linarith only [h, abs_sub_abs_le_abs_sub (round (a i * x j) : ℝ) (a i * x j)]
    _ ≤ R * s i ^ (2 / 3 : ℝ) := by
      rw [abs_mul, abs_of_nonneg ha₀]
      have h := mul_le_mul hi.2 hj (abs_nonneg _) (by positivity)
      dsimp [R]
      linarith only [h, hi₁]
/-- A stretched exponential bound above level one gives a uniform scaled moment. -/
theorem km4_bpath_moment_of_tail {c C β p : ℝ} (hc : 0 < c) (hC : 0 < C)
    (hβ : 0 < β) (hp : 0 < p) :
    ∃ M : ℝ≥0, ∀ {Ω : Type} [MeasurableSpace Ω] (Q : Measure Ω) [IsProbabilityMeasure Q]
      (Y : Ω → ℝ) (s : ℝ), 0 < s → Measurable Y →
      (∀ z : ℝ, 1 ≤ z → Q {w | z * s < |Y w|} ≤ ENNReal.ofReal (C * Real.exp (-(c * z ^ β)))) →
      (∫⁻ w, ENNReal.ofReal (|Y w| ^ p) ∂Q) ≤ (M : ℝ≥0∞) * ENNReal.ofReal (s ^ p) := by
  let G (t : ℝ) := (Ioc (0 : ℝ) 1).indicator (fun t => t ^ (p - 1)) t +
    C * (t ^ (p - 1) * Real.exp (-(c * t ^ β)))
  have hG : IntegrableOn G (Ioi 0) := by
    have hi : IntegrableOn (fun t : ℝ => t ^ (p - 1)) (Ioc 0 1) := by
      exact (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1)
        (by linarith : -1 < p - 1)).1
    have hj : Integrable ((Ioc (0 : ℝ) 1).indicator (fun t => t ^ (p - 1))) :=
      (integrable_indicator_iff measurableSet_Ioc).2 hi
    have hk : IntegrableOn (fun t : ℝ => C * (t ^ (p - 1) * Real.exp (-(c * t ^ β)))) (Ioi 0) := by
      change Integrable _ (volume.restrict (Ioi 0))
      simpa only [neg_mul] using (integrableOn_rpow_mul_exp_neg_mul_rpow (by linarith : -1 < p - 1) hβ hc).const_mul C
    exact hj.integrableOn.add hk
  let Mext := ENNReal.ofReal p * ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (G t)
  have hG₀ : 0 ≤ᵐ[volume.restrict (Ioi 0)] G := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
    have h := Set.indicator_nonneg (s := Ioc (0 : ℝ) 1)
      (fun z hz => Real.rpow_nonneg (show 0 ≤ z from hz.1.le) (p - 1)) t
    exact add_nonneg h (by positivity)
  have hM : Mext ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    ((hasFiniteIntegral_iff_ofReal hG₀).1 hG.hasFiniteIntegral).ne
  refine ⟨Mext.toNNReal, ?_⟩
  intro Ω _ Q _ Y s hs hY htail
  let U (w : Ω) := |Y w| / s
  have hU (w : Ω) : 0 ≤ U w := div_nonneg (abs_nonneg _) hs.le
  have hUm : Measurable U := (continuous_abs.measurable.comp hY).div_const _
  have hbound : (∫⁻ w, ENNReal.ofReal (U w ^ p) ∂Q) ≤ Mext := by
    rw [lintegral_rpow_eq_lintegral_meas_lt_mul Q (ae_of_all _ hU) hUm.aemeasurable hp]
    dsimp only [Mext]
    gcongr 1
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
    by_cases h : 1 ≤ t
    · have he : {w | t < U w} = {w | t * s < |Y w|} := by
        ext w
        exact lt_div_iff₀ hs
      rw [he]
      refine (mul_le_mul_of_nonneg_right (htail t h) (by positivity)).trans ?_
      rw [← ENNReal.ofReal_mul (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      dsimp only [G]
      have hnon : 0 ≤ (Ioc (0 : ℝ) 1).indicator (fun t => t ^ (p - 1)) t :=
        Set.indicator_nonneg (fun t ht => Real.rpow_nonneg (show 0 ≤ t from ht.1.le) _) _
      nlinarith only [hnon]
    · have hm : Q {w | t < U w} ≤ 1 := by
        simpa only [measure_univ] using (measure_mono (subset_univ {w | t < U w}) : Q {w | t < U w} ≤ Q univ)
      refine (mul_le_mul_of_nonneg_right hm (by positivity)).trans ?_
      rw [one_mul]
      apply ENNReal.ofReal_le_ofReal
      simp only [G, Set.indicator_of_mem (show t ∈ Ioc (0 : ℝ) 1 from ⟨ht, le_of_not_ge h⟩)]
      exact le_add_of_nonneg_right (by positivity)
  have he (w : Ω) : |Y w| = s * U w := by dsimp [U]; field_simp
  have hm : Measurable (fun w => ENNReal.ofReal (U w ^ p)) := by fun_prop
  simp_rw [he, Real.mul_rpow hs.le (hU _), ENNReal.ofReal_mul (Real.rpow_nonneg hs.le _)]
  rw [lintegral_const_mul _ hm, ENNReal.coe_toNNReal hM, mul_comm Mext]
  exact mul_le_mul_of_nonneg_left hbound (by positivity)

end FPPFluctuations.Landscape.Lattice
