module

public import FPPFluctuations.Landscape.Main.Rank.Lift.Side
public import FPPFluctuations.Landscape.Main.Rank.Finite.GridTest
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import FPPFluctuations.Landscape.Main.Rank.Ratio.SideOrder
import KPZDirectedLandscape.Brownian.Tilt.Window
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Probability.Distributions.Gaussian.Real

/-! Endpoint tilt and the logarithmic comparison of finite-grid survival factors. -/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace FPPFluctuations.Landscape.Rank

open KPZDirectedLandscape.Brownian

private noncomputable def terminalMoment {n : ℕ} (a : PositiveParameter)
    (t : Fin (n + 1) → ℝ) (g : Fin n → ℝ) (z c : ℝ) : ℝ≥0∞ :=
  ∫⁻ v, ENNReal.ofReal (Real.exp (c * v (Fin.last n))) ∂rankSurvivorChain a t g z

private theorem measurable_path_terminal_exp (T z c : ℝ) :
    Measurable (fun B : C(ℝ, ℝ) => ENNReal.ofReal (Real.exp (c * (z + B T)))) :=
  (measurable_const.mul (measurable_const.add (ContinuousMap.measurable_eval _))).exp.ennreal_ofReal

private theorem terminalMoment_eq_path {n : ℕ} (a : PositiveParameter)
    (t : Fin (n + 1) → ℝ) (g : Fin n → ℝ) (z c : ℝ) :
    terminalMoment a t g z c =
      ∫⁻ B, ENNReal.ofReal (Real.exp (c * (z + B (t (Fin.last n)))))
        ∂rankSideConditionedLaw a t g z := by
  have hf : Measurable (fun v : Fin (n + 1) → ℝ =>
      ENNReal.ofReal (Real.exp (c * v (Fin.last n)))) :=
    (measurable_const.mul (measurable_pi_apply _)).exp.ennreal_ofReal
  have hm : Measurable (fun (B : C(ℝ, ℝ)) i => z + B (t i)) :=
    measurable_pi_iff.mpr fun _ => measurable_const.add (ContinuousMap.measurable_eval _)
  rw [terminalMoment, ← rank_map_sideConditionedLaw, lintegral_map hf hm]

private theorem terminalMoment_lt_top {n : ℕ} (a : PositiveParameter)
    (t : Fin (n + 1) → ℝ) (ht : StrictMono t) (ht₀ : 0 < t 0) (g : Fin n → ℝ)
    (z c : ℝ) : terminalMoment a t g z c < ⊤ := by
  let W := brownianLaw 2 (2 * a.1)
  let T := t (Fin.last n)
  have h := is_two_sided_brownian_brownianLaw 2 (2 * a.1)
  have hLaw := hasLaw_increment h 0 T
  have hEval := hLaw.congr (Y := fun B => B T) (by
    filter_upwards [h.1] with B hB
    rw [hB, sub_zero])
  have hi := hEval.integrable_comp (integrable_exp_mul_gaussianReal c)
  have hfull : Integrable (fun B : C(ℝ, ℝ) => Real.exp (c * (z + B T)))
      (W : Measure C(ℝ, ℝ)) := by
    convert hi.const_mul (Real.exp (c * z)) using 1
    ext B
    simp only [Function.comp_apply, mul_add, Real.exp_add]
  rw [terminalMoment_eq_path, rankSideConditionedLaw, lintegral_smul_measure, smul_eq_mul]
  apply ENNReal.mul_lt_top
  · exact ENNReal.inv_lt_top.mpr (rank_sideSurvival_pos a t ht ht₀ g z)
  · exact (hasFiniteIntegral_iff_ofReal
      (Eventually.of_forall fun _ => (Real.exp_pos _).le)).1 hfull.restrict.2

private theorem terminalMoment_compare {n : ℕ} (a : PositiveParameter)
    (t : Fin (n + 1) → ℝ) (ht : StrictMono t) (ht₀ : 0 < t 0)
    {g h : Fin n → ℝ} (hgh : g ≤ h) {z w c : ℝ} (hzw : z ≤ w) (hc : 0 ≤ c) :
    terminalMoment a t g z c ≤ terminalMoment a t h w c := by
  let f (k : ℕ) (v : Fin (n + 1) → ℝ) := min (Real.exp (c * v (Fin.last n))) (k : ℝ)
  let F (k : ℕ) (v : Fin (n + 1) → ℝ) := ENNReal.ofReal (f k v)
  have hf (k : ℕ) : Measurable (f k) :=
    (measurable_const.mul (measurable_pi_apply _)).exp.min measurable_const
  have hFm : Monotone F := fun _ _ hab v =>
    ENNReal.ofReal_le_ofReal (min_le_min_left _ (Nat.cast_le.mpr hab))
  have hsup (v : Fin (n + 1) → ℝ) :
      (⨆ k, F k v) = ENNReal.ofReal (Real.exp (c * v (Fin.last n))) := by
    apply le_antisymm (iSup_le fun _ => ENNReal.ofReal_le_ofReal (min_le_left _ _))
    obtain ⟨k, hk⟩ := exists_nat_ge (Real.exp (c * v (Fin.last n)))
    exact (show ENNReal.ofReal (Real.exp (c * v (Fin.last n))) = F k v
      by dsimp only [F, f]; rw [min_eq_left hk]).le.trans (le_iSup (F · v) k)
  have hF (k : ℕ) : Measurable (F k) := (hf k).ennreal_ofReal
  simp only [terminalMoment, ← hsup, lintegral_iSup hF hFm]
  apply iSup_mono
  intro k
  have hfm : Monotone (f k) := fun _ _ hvw =>
    min_le_min_right _ (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hvw _) hc))
  have hfn : ∀ v, 0 ≤ f k v := fun _ => le_min (Real.exp_pos _).le (Nat.cast_nonneg _)
  have hfb (v) : |f k v| ≤ (k : ℝ) := by
    rw [abs_of_nonneg (hfn v)]
    exact min_le_right _ _
  have ⟨hprob, hassoc⟩ := rank_survivorChain_assoc a t ht ht₀ g
  have : IsProbabilityMeasure (rankSurvivorChain a t g z) := hprob z
  have : IsProbabilityMeasure (rankSurvivorChain a t h w) :=
    (rank_survivorChain_assoc a t ht ht₀ h).1 w
  dsimp only [F]
  rw [← ofReal_integral_eq_lintegral_ofReal
      (Integrable.of_bound (hf k).aestronglyMeasurable _ (Eventually.of_forall hfb))
      (Eventually.of_forall hfn),
    ← ofReal_integral_eq_lintegral_ofReal
      (Integrable.of_bound (hf k).aestronglyMeasurable _ (Eventually.of_forall hfb))
      (Eventually.of_forall hfn)]
  exact ENNReal.ofReal_le_ofReal
    (((hassoc _ (hf k) hfm ⟨_, hfb⟩).1 hzw).trans
      (rank_survivorChain_integral_le_of_threshold_le a t ht ht₀ hgh w (hf k) hfm hfb))

private theorem terminalMoment_translate {n : ℕ} (a : PositiveParameter)
    (t : Fin (n + 1) → ℝ) (g : Fin n → ℝ) (z b c : ℝ) :
    terminalMoment a t g (z + b) c =
      ENNReal.ofReal (Real.exp (c * b)) * terminalMoment a t (fun i => g i - b) z c := by
  have hE : rankSideSurvivalEvent t g (z + b) =
      rankSideSurvivalEvent t (fun i => g i - b) z := by
    ext B
    change (∀ i : Fin n, g i < z + b + B (t i.castSucc)) ↔
      (∀ i : Fin n, g i - b < z + B (t i.castSucc))
    exact ⟨fun h i => by have := h i; linarith, fun h i => by have := h i; linarith⟩
  have hμ : rankSideConditionedLaw a t g (z + b) =
      rankSideConditionedLaw a t (fun i => g i - b) z := by
    simp only [rankSideConditionedLaw, hE]
  rw [terminalMoment_eq_path, terminalMoment_eq_path, hμ, ← lintegral_const_mul _ (measurable_path_terminal_exp _ _ _)]
  apply lintegral_congr
  intro B
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
  congr 2
  ring

private noncomputable def windowDensity (T : ℝ≥0) (a : ℝ)
    (q : C(Icc (0 : ℝ) (T : ℝ), ℝ)) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (a * q ⟨T, T.property, le_rfl⟩ - a ^ 2 * T))

private theorem measurable_windowDensity (T : ℝ≥0) (a : ℝ) :
    Measurable (windowDensity T a) :=
  (((measurable_const.mul (ContinuousMap.measurable_eval _)).sub
    measurable_const).exp).ennreal_ofReal

private theorem map_window_tilt_from_reference (alpha nu : PositiveParameter) (T : ℝ≥0) :
    ((brownianLaw 2 (2 * nu.1) : Measure C(ℝ, ℝ)).map (window 0 T)) =
    (((brownianLaw 2 (2 * alpha.1) : Measure C(ℝ, ℝ)).map (window 0 T))).withDensity
      (fun q => ENNReal.ofReal (Real.exp ((nu.1 - alpha.1) * q ⟨T, T.property, le_rfl⟩ -
        (nu.1 ^ 2 - alpha.1 ^ 2) * T))) := by
  let Z := (brownianLaw 2 0 : Measure C(ℝ, ℝ)).map (window 0 T)
  let D (q : C(Icc (0 : ℝ) (T : ℝ), ℝ)) :=
    ENNReal.ofReal (Real.exp ((nu.1 - alpha.1) * q ⟨T, T.property, le_rfl⟩ -
      (nu.1 ^ 2 - alpha.1 ^ 2) * T))
  have hD : Measurable D :=
    ((measurable_const.mul (ContinuousMap.measurable_eval _)).sub
      measurable_const).exp.ennreal_ofReal
  have he (a : ℝ) : (brownianLaw 2 (2 * a) : Measure C(ℝ, ℝ)).map (window 0 T) =
      Z.withDensity (windowDensity T a) := by
    rw [map_window_eq_withDensity (is_two_sided_brownian_brownianLaw 2 0)
      (is_two_sided_brownian_brownianLaw 2 (2 * a))]
    congr 1
    funext q
    unfold windowDensity
    congr 2
    ring
  change _ = ((brownianLaw 2 (2 * alpha.1) : Measure C(ℝ, ℝ)).map (window 0 T)).withDensity D
  rw [he nu.1, he alpha.1, ← withDensity_mul Z (measurable_windowDensity T _) hD]
  congr 1
  funext q
  rw [Pi.mul_apply, windowDensity, windowDensity]
  dsimp only [D]
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
  congr 2
  ring

private theorem tilted_survival {n : ℕ} (alpha nu : PositiveParameter)
    (t : Fin (n + 1) → ℝ) (ht : StrictMono t) (ht₀ : 0 < t 0) (g : Fin n → ℝ) (z : ℝ) :
    (brownianLaw 2 (2 * nu.1) : Measure C(ℝ, ℝ)) (rankSideSurvivalEvent t g z) =
      ENNReal.ofReal (Real.exp (-(nu.1 ^ 2 - alpha.1 ^ 2) * t (Fin.last n) -
        (nu.1 - alpha.1) * z)) *
        ∫⁻ B in rankSideSurvivalEvent t g z,
          ENNReal.ofReal (Real.exp ((nu.1 - alpha.1) * (z + B (t (Fin.last n)))))
            ∂(brownianLaw 2 (2 * alpha.1) : Measure C(ℝ, ℝ)) := by
  let ℓ := t (Fin.last n)
  have hℓ : 0 ≤ ℓ := ht₀.le.trans (ht.monotone (Fin.zero_le _))
  let T := Real.toNNReal ℓ
  have hT : (T : ℝ) = ℓ := Real.coe_toNNReal _ hℓ
  let u (i : Fin (n + 1)) : Icc (0 : ℝ) (T : ℝ) :=
    ⟨t i, ht₀.le.trans (ht.monotone (Fin.zero_le i)), hT ▸ ht.monotone (Fin.le_last i)⟩
  let E := rankSideSurvivalEvent t g z
  let A := {q : C(Icc (0 : ℝ) (T : ℝ), ℝ) | ∀ i : Fin n, g i < z + q (u i.castSucc)}
  let W (a : PositiveParameter) : Measure C(ℝ, ℝ) := brownianLaw 2 (2 * a.1)
  let D (q : C(Icc (0 : ℝ) (T : ℝ), ℝ)) :=
    ENNReal.ofReal (Real.exp ((nu.1 - alpha.1) * q ⟨T, T.property, le_rfl⟩ -
      (nu.1 ^ 2 - alpha.1 ^ 2) * T))
  have hD : Measurable D :=
    ((measurable_const.mul (ContinuousMap.measurable_eval _)).sub
      measurable_const).exp.ennreal_ofReal
  have hA : MeasurableSet A := by
    rw [show A = ⋂ i : Fin n, {q | g i < z + q (u i.castSucc)} by ext q; simp [A]]
    exact MeasurableSet.iInter fun _ =>
      measurableSet_lt measurable_const (measurable_const.add (ContinuousMap.measurable_eval _))
  have hw (B : C(ℝ, ℝ)) (p : Icc (0 : ℝ) (T : ℝ)) :
      window 0 T B p = B p - B 0 := by
    change B (0 + (p : ℝ)) - B 0 = _
    rw [zero_add]
  have hae (a : PositiveParameter) : ∀ᵐ B ∂W a, B 0 = 0 :=
    (is_two_sided_brownian_brownianLaw 2 (2 * a.1)).1
  have hpre (a : PositiveParameter) : window 0 T ⁻¹' A =ᵐ[W a] E := by
    filter_upwards [hae a] with B hB
    apply propext
    change (∀ i : Fin n, g i < z + window 0 T B (u i.castSucc)) ↔ _
    simp only [hw, hB, sub_zero, E, rankSideSurvivalEvent, mem_ofPred_eq, u]
  have hprob : (W nu) E = ((W nu).map (window 0 T)) A := by
    rw [Measure.map_apply (measurable_window _ _) hA, measure_congr (hpre nu)]
  change (W nu) E = _
  rw [hprob, map_window_tilt_from_reference, withDensity_apply _ hA,
    setLIntegral_map hA hD (measurable_window _ _), Measure.restrict_congr_set (hpre alpha),
    ← lintegral_const_mul _ (measurable_path_terminal_exp _ _ _)]
  apply lintegral_congr_ae
  filter_upwards [(ae_restrict_le (s := E)) (hae alpha)] with B hB
  dsimp only [D]
  rw [hw, hB, sub_zero]
  change ENNReal.ofReal (Real.exp ((nu.1 - alpha.1) * B (T : ℝ) -
    (nu.1 ^ 2 - alpha.1 ^ 2) * T)) = _
  rw [hT, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
  congr 2
  ring

private theorem ordered_side_ratio_eq_moment {n : ℕ} (alpha nu : PositiveParameter)
    (t : Fin (n + 1) → ℝ) (ht : StrictMono t) (ht₀ : 0 < t 0) (g : Fin n → ℝ) (z : ℝ) :
    let H (a : PositiveParameter) := Real.exp (a.1 * z) *
      (brownianLaw 2 (2 * a.1) : Measure C(ℝ, ℝ)).real (rankSideSurvivalEvent t g z)
    H nu / H alpha = Real.exp (-(nu.1 ^ 2 - alpha.1 ^ 2) * t (Fin.last n)) *
      (terminalMoment alpha t g z (nu.1 - alpha.1)).toReal := by
  let E := rankSideSurvivalEvent t g z
  let W (a : PositiveParameter) : Measure C(ℝ, ℝ) := brownianLaw 2 (2 * a.1)
  let I := ∫⁻ B in E, ENNReal.ofReal (Real.exp ((nu.1 - alpha.1) * (z + B (t (Fin.last n)))))
    ∂W alpha
  let k := -(nu.1 ^ 2 - alpha.1 ^ 2) * t (Fin.last n)
  have hp : (W alpha).real E ≠ 0 :=
    (ENNReal.toReal_pos (rank_sideSurvival_pos alpha t ht ht₀ g z).ne'
      (measure_ne_top _ _)).ne'
  have htilt : (W nu).real E = Real.exp (k - (nu.1 - alpha.1) * z) * I.toReal := by
    rw [measureReal_def, tilted_survival alpha nu t ht ht₀ g z, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (Real.exp_pos _).le]
  have hm : (terminalMoment alpha t g z (nu.1 - alpha.1)).toReal =
      ((W alpha).real E)⁻¹ * I.toReal := by
    rw [terminalMoment_eq_path, rankSideConditionedLaw, lintegral_smul_measure, smul_eq_mul,
      ENNReal.toReal_mul, ENNReal.toReal_inv]
    rfl
  change Real.exp (nu.1 * z) * (W nu).real E / (Real.exp (alpha.1 * z) * (W alpha).real E) = _
  rw [htilt, hm, ← mul_assoc, ← Real.exp_add,
    show nu.1 * z + (k - (nu.1 - alpha.1) * z) = k + alpha.1 * z by ring, Real.exp_add]
  field_simp [Real.exp_ne_zero _, hp]
  rw [← neg_mul]
  exact mul_comm (Real.exp k) I.toReal

theorem rank_log_gridSide_ratio_bounds (side : ContactSide) (alpha nu : PositiveParameter)
    (hanu : alpha.1 < nu.1) (x : ℝ) (J : Finset ℝ) (g : J → ℝ) (z b : ℝ)
    (hb : 0 ≤ b) :
    let d := Real.log (rankGridSide side nu x J g (z + b) /
        rankGridSide side alpha x J g (z + b)) -
      Real.log (rankGridSide side nu x J g z / rankGridSide side alpha x J g z)
    0 ≤ d ∧ d ≤ (nu.1 - alpha.1) * b := by
  obtain ⟨n, t, h, ht, ht₀, he⟩ := rank_gridSide_exists_ordered side x J g
  let c := nu.1 - alpha.1
  let K := Real.exp (-(nu.1 ^ 2 - alpha.1 ^ 2) * t (Fin.last n))
  let R (w : ℝ) := rankGridSide side nu x J g w / rankGridSide side alpha x J g w
  have hc : 0 ≤ c := sub_nonneg.mpr hanu.le
  have hK : 0 ≤ K := (Real.exp_pos _).le
  have hR (w : ℝ) : R w = K * (terminalMoment alpha t h w c).toReal := by
    simp only [R, he]
    exact ordered_side_ratio_eq_moment alpha nu t ht ht₀ h w
  have hpos (w : ℝ) : 0 < R w :=
    div_pos (rank_gridSide_pos side nu x J g w) (rank_gridSide_pos side alpha x J g w)
  have hlo : R z ≤ R (z + b) := by
    rw [hR z, hR (z + b)]
    exact mul_le_mul_of_nonneg_left
      (ENNReal.toReal_mono (terminalMoment_lt_top alpha t ht ht₀ h (z + b) c).ne
        (terminalMoment_compare alpha t ht ht₀ le_rfl (le_add_of_nonneg_right hb) hc)) hK
  have hhi : R (z + b) ≤ Real.exp (c * b) * R z := by
    rw [hR (z + b), hR z, terminalMoment_translate, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (Real.exp_pos _).le, mul_left_comm K]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (ENNReal.toReal_mono (terminalMoment_lt_top alpha t ht ht₀ h z c).ne
        (terminalMoment_compare alpha t ht ht₀ (fun i => sub_le_self (h i) hb) le_rfl hc))
      hK) (Real.exp_pos _).le
  change 0 ≤ Real.log (R (z + b)) - Real.log (R z) ∧
    Real.log (R (z + b)) - Real.log (R z) ≤ c * b
  refine ⟨sub_nonneg.mpr (Real.log_le_log (hpos z) hlo), ?_⟩
  have hlog := Real.log_le_log (hpos (z + b)) hhi
  rw [Real.log_mul (Real.exp_ne_zero _) (hpos z).ne', Real.log_exp] at hlog
  exact sub_le_iff_le_add.mpr hlog

end FPPFluctuations.Landscape.Rank
