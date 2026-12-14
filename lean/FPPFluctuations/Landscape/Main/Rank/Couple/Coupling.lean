module

public import FPPFluctuations.Frozen.Landscape.Defs.CriterionGeometry
public import FPPFluctuations.Frozen.Landscape.Defs.CriterionLocal
public import FPPFluctuations.Landscape.Main.Rank.Bridge.Profile
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import FPPFluctuations.Landscape.Main.Rank.Bridge.TestLaws
import FPPFluctuations.Landscape.Main.Rank.Confine.SmallTime
import FPPFluctuations.Landscape.Main.Rank.Couple.Approximation
import FPPFluctuations.Landscape.Main.Rank.Couple.TestTransfer
import FPPFluctuations.Landscape.Main.Single.Output.Output
import FPPFluctuations.Landscape.Main.Single.Profile.Attainment
import FPPFluctuations.Landscape.Main.Single.Test.Measurable
import Mathlib.MeasureTheory.Function.LpSpace.Basic

/-! One small-time coupling for a finite family of Brownian tests
(ls:586–595). -/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace FPPFluctuations.Landscape.Rank

open KPZDirectedLandscape

private theorem couple_memLp_exp (μ : Measure Field) {V : Field → ℝ} (hV : Measurable V)
    (hmoment : ∀ a > (0 : ℝ), Integrable (fun K => Real.exp (a * V K)) μ)
    (C a B D : ℝ) (hC : 0 < C) (ha : 0 < a) (hD : 0 < D)
    (q : ℝ≥0∞) (hq : q ≠ 0) (hqt : q ≠ ⊤) :
    MemLp (fun K => C * Real.exp (a * (B + D * V K))) q μ := by
  let H (K : Field) := C * Real.exp (a * (B + D * V K))
  have hH : Measurable H := measurable_const.mul
    ((measurable_const.mul (measurable_const.add (measurable_const.mul hV))).exp)
  apply (memLp_norm_rpow_iff (p := q) hH.aestronglyMeasurable hq hqt).mp
  rw [ENNReal.div_self hq hqt, memLp_one_iff_integrable]
  have hq' := ENNReal.toReal_pos hq hqt
  have hm := (hmoment (a * D * q.toReal) (by positivity)).const_mul
    (C ^ q.toReal * Real.exp (a * B * q.toReal))
  convert hm using 1
  funext K
  change ‖H K‖ ^ q.toReal = _
  rw [Real.norm_eq_abs, abs_of_nonneg (by dsimp [H]; positivity)]
  dsimp only [H]
  rw [Real.mul_rpow hC.le (Real.exp_nonneg _), ← Real.exp_mul]
  rw [mul_assoc (C ^ q.toReal), ← Real.exp_add]
  congr 2
  ring

private theorem couple_small_precision {n : ℕ} (a : Fin n → ℝ) {v : ℝ} (hv : 0 < v) :
    ∃ η > (0 : ℝ), ∀ j, Real.exp (a j * η) - 1 ≤ v := by
  have he : ∀ j, ∀ᶠ η : ℝ in 𝓝[>] 0, Real.exp (a j * η) - 1 < v := by
    intro j
    have hc : Continuous (fun η : ℝ => Real.exp (a j * η) - 1) :=
      (Real.continuous_exp.comp (continuous_const.mul
        (continuous_id : Continuous (fun x : ℝ => x)))).sub continuous_const
    have hlim : Tendsto (fun η : ℝ => Real.exp (a j * η) - 1) (𝓝[>] 0) (𝓝 0) := by
      have h := hc.continuousWithinAt (s := Ioi (0 : ℝ)) (x := 0)
      unfold ContinuousWithinAt at h
      simpa only [mul_zero, Real.exp_zero, sub_self] using h
    exact hlim.eventually (gt_mem_nhds hv)
  have hpos : ∀ᶠ η : ℝ in 𝓝[>] 0, 0 < η := self_mem_nhdsWithin
  obtain ⟨η, hη, hj⟩ := (hpos.and (eventually_all.mpr he)).exists
  exact ⟨η, hη, fun j => (hj j).le⟩

private theorem couple_norm_budget {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) {f H : Ω → ℝ} (hf : Measurable f) (hH : Measurable H)
    (hH₀ : ∀ w, 0 ≤ H w) (s : Set Ω) (hs : MeasurableSet s) (D t p K₂ K₄ : ℝ)
    (hD : 0 < D) (ht : 0 < t) (hK₂ : 0 ≤ K₂) (hK₄ : 0 ≤ K₄)
    (h₂ : eLpNorm H 2 P ≤ ENNReal.ofReal K₂) (h₄ : eLpNorm H 4 P ≤ ENNReal.ofReal K₄)
    (hb : P s ≤ ENNReal.ofReal (D * t ^ (4 * p)))
    (hfull : ∀ᵐ w ∂P, |f w| ≤ H w)
    (hgood : ∀ᵐ w ∂P, w ∉ s → |f w| ≤ (2 * t ^ p) * H w) :
    eLpNorm f 2 P ≤ ENNReal.ofReal ((2 * K₂ + K₄ * D ^ ((1 : ℝ) / 4)) * t ^ p) := by
  refine (rank_couple_eLpNorm_error P hf hH hH₀ s hs _ (by positivity) hfull hgood).trans ?_
  have hpow : (P s) ^ ((1 : ℝ) / 4) ≤ ENNReal.ofReal (D ^ ((1 : ℝ) / 4) * t ^ p) := by
    refine (ENNReal.rpow_le_rpow hb (by norm_num)).trans_eq ?_
    rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num), Real.mul_rpow hD.le
      (Real.rpow_nonneg ht.le _), ← Real.rpow_mul ht.le]
    congr 3
    ring
  calc
    _ ≤ ENNReal.ofReal (2 * t ^ p) * ENNReal.ofReal K₂ +
        ENNReal.ofReal K₄ * ENNReal.ofReal (D ^ ((1 : ℝ) / 4) * t ^ p) := by gcongr
    _ = _ := by
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hK₄,
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      ring

theorem rank_exists_shortTime_testCoupling {n : ℕ} (lam nu : Fin n → PositiveParameter)
    (μ : FieldLaw) (hgeom : criterion_geometry μ) (hloc : criterion_local μ)
    (A γ m : ℝ) (hA : 1 ≤ A) (hγ : 0 < γ) (hγ₁ : γ < 1) :
    ∃ C₀ > (0 : ℝ), ∀ p > (0 : ℝ),
      ∃ (C t₀ : ℝ), 0 < C ∧ 0 < t₀ ∧
        ∀ (t : ℝ) (ht : 0 < t), t < t₀ → ∀ h ∈ rankBarrierClass A γ m,
          let r := t ^ ((1 : ℝ) / 4)
          let d := t ^ (γ / 8)
          ∃ (N : ℕ) (z : Fin N → ℝ)
            (Q : ProbabilityMeasure (Field × (Fin N → ℝ)))
            (G : (Fin N → ℝ) → C(ℝ, ℝ)),
            let P := (Q : Measure (Field × (Fin N → ℝ)))
            P.map Prod.fst = (μ : Measure Field) ∧
            iIndepFun (fun i w => w.2 i) P ∧ Measurable G ∧
            (∀ w w', w ≤ w' → ∀ y, G w y ≤ G w' y) ∧
            (∀ w y, |G w y - h y| ≤ d) ∧
            (∀ i w w', (∀ j, j ≠ i → w j = w' j) →
              ∀ y, C₀ * r < |y - z i| → G w y = G w' y) ∧
            ∀ j,
              eLpNorm (fun w => (rankProfileTest (lam j) (nu j) (G w.2)).toReal -
                (rankStepTest (lam j) (nu j) h t ht w.1).toReal) 2 P ≤
                ENNReal.ofReal (C * t ^ p) := by
  classical
  have hApos := zero_lt_one.trans_le hA
  let b := A⁻¹
  have hb : 0 < b := inv_pos.mpr hApos
  obtain ⟨b', D', hb', hD', V, hV, hV₀, hmoment, henv⟩ :=
    Single.exists_single_output_envelope μ hgeom b 1 hb one_pos
  let b₀ := min b b'
  have hb₀ : 0 < b₀ := lt_min hb hb'
  choose c C hc hC htests using fun j : Fin n => rank_couple_test_bounds (lam j) (nu j) b₀ hb₀
  let a (j : Fin n) : ℝ := (lam j).1 + (nu j).1
  let M (K : Field) := A + 1 + D' + D' * V K
  let H (j : Fin n) (K : Field) := C j * Real.exp (a j * M K)
  have hH (j : Fin n) : Measurable (H j) :=
    measurable_const.mul ((measurable_const.mul
      (measurable_const.add (measurable_const.mul hV))).exp)
  have hH₀ (j : Fin n) (K : Field) : 0 ≤ H j K :=
    mul_nonneg (hC j).le (Real.exp_nonneg _)
  have hLp (j : Fin n) (q : ℝ≥0∞) (hq : q ≠ 0) (hqt : q ≠ ⊤) :
      MemLp (H j) q (μ : Measure Field) :=
    couple_memLp_exp (μ : Measure Field) hV hmoment (C j) (a j) (A + 1 + D') D'
      (hC j) (add_pos (lam j).property (nu j).property) hD' q hq hqt
  obtain ⟨C₀, hC₀, hcentral⟩ := rank_exists_central_coupling μ hgeom hloc A γ m hA hγ hγ₁
  refine ⟨C₀, hC₀, fun p hp => ?_⟩
  obtain ⟨D, t₁, hD, ht₁, hcentral⟩ := hcentral (4 * p) (by positivity)
  have htail : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ j, Real.exp (-c j * (Real.log (1 / t) ^ 2) ^ 2) ≤ t ^ p :=
    eventually_all.mpr fun j =>
      (rank_confine_envelope_tail (c j) 2 p (hc j) (by norm_num)).mono fun _ ht => by
        simpa only [Real.rpow_two] using ht.2
  obtain ⟨t₂, ht₂, htail⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp htail
  let K₂ (j : Fin n) := (eLpNorm (H j) 2 (μ : Measure Field)).toReal
  let K₄ (j : Fin n) := (eLpNorm (H j) 4 (μ : Measure Field)).toReal
  let B (j : Fin n) := 2 * K₂ j + K₄ j * D ^ ((1 : ℝ) / 4)
  have hB (j : Fin n) : 0 ≤ B j := by dsimp [B, K₂, K₄]; positivity
  let C' := 1 + ∑ j, B j
  have hC' : 0 < C' := add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg fun j _ => hB j)
  refine ⟨C', min t₁ (min t₂ 1), hC', lt_min ht₁ (lt_min ht₂ one_pos), ?_⟩
  intro t ht htt h hh r d
  have ht1 : t ≤ 1 := (htt.trans_le ((min_le_right _ _).trans (min_le_right _ _))).le
  have ht2 : t < t₂ := htt.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have htp : 0 < t ^ p := Real.rpow_pos_of_pos ht _
  obtain ⟨η, hη, hprec⟩ := couple_small_precision a htp
  obtain ⟨N, z, Q, G, hmap, hind, hGm, hmono, hGd, hlocG, hbad⟩ :=
    hcentral t ht (htt.trans_le (min_le_left _ _)) h hh η hη
  refine ⟨N, z, Q, G, hmap, hind, hGm, hmono, hGd, hlocG, fun j => ?_⟩
  let P := (Q : Measure (Field × (Fin N → ℝ)))
  let L := Real.log (1 / t) ^ 2
  let W := Brownian.brownianLaw 2 0
  let Hh (x : ℝ) : EReal := (h x : EReal)
  let g (K : Field) (y : ℝ) := (Single.forwardAction K 0 t ht Hh y).toReal
  have hd1 : d ≤ 1 := Real.rpow_le_one ht.le ht1 (by positivity)
  have hupper (x : ℝ) : h x ≤ A - b * x ^ 2 := by
    rw [mul_comm, ← div_eq_mul_inv]
    exact hh.1 x
  have hpara : Single.parabolic_barrier Hh :=
    ⟨(continuous_coe_real_ereal.comp h.continuous).upperSemicontinuous, ⟨0, h 0, rfl⟩,
      ⟨A, b, hb, fun x => EReal.coe_le_coe (hupper x)⟩⟩
  have houtput : ∀ᵐ K ∂(μ : Measure Field),
      (∀ y, (g K y : EReal) = Single.forwardAction K 0 t ht Hh y) ∧
      ∀ y, g K y ≤ M K - b₀ * y ^ 2 := by
    filter_upwards [henv, Single.ae_single_forwardAction_continuous μ hgeom Hh hpara]
      with K henvK ⟨path, hpath⟩
    have hval (y : ℝ) : (g K y : EReal) = Single.forwardAction K 0 t ht Hh y := by
      have hh := (hpath ⟨t, ht⟩ y).1
      dsimp only [g]
      rw [← hh, EReal.toReal_coe]
    refine ⟨hval, fun y => ?_⟩
    have hu := henvK t ht ht1 Hh A (fun x => EReal.coe_le_coe (hupper x)) y
    rw [← hval y, EReal.coe_le_coe_iff] at hu
    have hb'₀ := mul_le_mul_of_nonneg_right (min_le_right b b') (sq_nonneg y)
    dsimp only [M]
    linarith only [hu, hb'₀]
  have houtP : ∀ᵐ w ∂P, (∀ y, (g w.1 y : EReal) = Single.forwardAction w.1 0 t ht Hh y) ∧
      ∀ y, g w.1 y ≤ M w.1 - b₀ * y ^ 2 := by
    refine ae_of_ae_map (μ := P) (f := Prod.fst)
      (p := fun K => (∀ y, (g K y : EReal) = Single.forwardAction K 0 t ht Hh y) ∧
        ∀ y, g K y ≤ M K - b₀ * y ^ 2) measurable_fst.aemeasurable ?_
    have hmap' : P.map Prod.fst = (μ : Measure Field) := hmap
    rwa [hmap']
  have hGupper (w : Field × (Fin N → ℝ)) (y : ℝ) : G w.2 y ≤ M w.1 - b₀ * y ^ 2 := by
    have hd' := (abs_le.mp (hGd w.2 y)).2
    have hb₀' := mul_le_mul_of_nonneg_right (min_le_left b b') (sq_nonneg y)
    have hV' := mul_nonneg hD'.le (hV₀ w.1)
    dsimp only [M]
    linarith only [hd', hd1, hupper y, hb₀', hV', hD']
  let f (w : Field × (Fin N → ℝ)) := (rankProfileTest (lam j) (nu j) (G w.2)).toReal -
    (rankStepTest (lam j) (nu j) h t ht w.1).toReal
  have hstep : Measurable (rankStepTest (lam j) (nu j) h t ht) := by
    have heq : rankStepTest (lam j) (nu j) h t ht =
        fun K => Single.singleTest W (lam j) (nu j) (Single.forwardAction K 0 t ht Hh) :=
      funext (rank_stepTest_eq_singleTest_forwardAction (lam j) (nu j) h t ht)
    rw [heq]
    exact Single.measurable_singleTest_forwardAction W (lam j) (nu j) 0 t ht Hh
  have hf : Measurable f := (ENNReal.measurable_toReal.comp
    ((rank_measurable_profileTest (lam j) (nu j)).comp (hGm.comp measurable_snd))).sub
      (ENNReal.measurable_toReal.comp (hstep.comp measurable_fst))
  let bad : Set (Field × (Fin N → ℝ)) :=
    {w | ∃ y, |y| ≤ L ∧ η < |G w.2 y - g w.1 y|}
  let s := toMeasurable P bad
  have hs : MeasurableSet s := measurableSet_toMeasurable _ _
  have hsP : P s ≤ ENNReal.ofReal (D * t ^ (4 * p)) := by
    rw [measure_toMeasurable]
    exact hbad
  have hpoint : ∀ᵐ w ∂P, |f w| ≤ H j w.1 ∧
      (w ∉ s → |f w| ≤ (2 * t ^ p) * H j w.1) := by
    filter_upwards [houtP] with w ⟨hval, hu⟩
    have heq : f w =
        (Single.singleTest W (lam j) (nu j) (fun y => (G w.2 y : EReal))).toReal -
        (Single.singleTest W (lam j) (nu j) (fun y => (g w.1 y : EReal))).toReal := by
      dsimp only [f]
      rw [rank_couple_profileTest_eq_single, rank_stepTest_eq_singleTest_forwardAction, funext hval]
    have hh := htests j (M w.1) (G w.2) (g w.1) (hGupper w) hu
    rw [heq]
    refine ⟨hh.1, fun hws => ?_⟩
    have hws' : w ∉ bad := fun hmem => hws (subset_toMeasurable _ _ hmem)
    have hdiff := hh.2 L η (sq_nonneg _) hη.le fun y hy =>
      le_of_not_gt fun hlt => hws' ⟨y, hy, hlt⟩
    refine hdiff.trans (mul_le_mul_of_nonneg_right ?_ (hH₀ j w.1))
    have htbound := (htail (show t ∈ Ioo (0 : ℝ) t₂ from ⟨ht, ht2⟩)) j
    linarith only [hprec j, htbound]
  have hLp_map (q : ℝ≥0∞) (hq : q ≠ 0) (hqt : q ≠ ⊤) :
      eLpNorm (fun w : Field × (Fin N → ℝ) => H j w.1) q P =
        ENNReal.ofReal (eLpNorm (H j) q (μ : Measure Field)).toReal := by
    have hmap' : P.map Prod.fst = (μ : Measure Field) := hmap
    change eLpNorm (H j ∘ Prod.fst) q P = _
    rw [← eLpNorm_map_measure (hH j).aestronglyMeasurable measurable_fst.aemeasurable,
      hmap', ENNReal.ofReal_toReal (hLp j q hq hqt).eLpNorm_ne_top]
  have hnorm := couple_norm_budget P hf ((hH j).comp measurable_fst) (fun w => hH₀ j w.1)
    s hs D t p (K₂ j) (K₄ j) hD ht ENNReal.toReal_nonneg ENNReal.toReal_nonneg
    (hLp_map 2 (by norm_num) (by norm_num)).le (hLp_map 4 (by norm_num) (by norm_num)).le
    hsP (hpoint.mono fun _ hw => hw.1) (hpoint.mono fun _ hw => hw.2)
  have hcoef : B j ≤ C' := by
    refine (Finset.single_le_sum (fun k _ => hB k) (Finset.mem_univ j)).trans ?_
    exact le_add_of_nonneg_left zero_le_one
  exact hnorm.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hcoef htp.le))

end FPPFluctuations.Landscape.Rank
