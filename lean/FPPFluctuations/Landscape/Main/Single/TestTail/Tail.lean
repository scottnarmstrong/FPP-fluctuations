module

public import FPPFluctuations.Frozen.Landscape.Defs.IsTwoSidedWienerVar2
public import FPPFluctuations.Landscape.Main.Single.Test.Defs
import FPPFluctuations.Landscape.Main.Single.BrownianTail.Parabola
import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Topology.Semicontinuity.Basic

/-! Uniform bounds for the Brownian test and its restriction error (ls:259–264). -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology BigOperators

namespace FPPFluctuations.Landscape.Single

open KPZDirectedLandscape

private theorem exp_mul_iSup {ι : Type*} (a : ℝ) (ha : 0 < a) (f : ι → EReal) :
    EReal.exp ((a : EReal) * ⨆ i, f i) = ⨆ i, EReal.exp ((a : EReal) * f i) := by
  have hc : Continuous (fun r : EReal => (a : EReal) * r) := by
    refine continuous_iff_continuousAt.mpr fun r => ?_
    have hn : (a : EReal) ≠ 0 := (EReal.coe_pos.mpr ha).ne'
    exact (EReal.continuousAt_mul (p := ((a : EReal), r)) (.inl hn) (.inl hn)
      (.inl (EReal.coe_ne_bot a)) (.inl (EReal.coe_ne_top a))).comp
        (continuous_const.prodMk continuous_id).continuousAt
  exact Monotone.map_iSup_of_continuousAt (EReal.expOrderIso.continuous.comp hc).continuousAt
    (EReal.exp_monotone.comp fun _ _ hle => mul_le_mul_of_nonneg_left hle
      (EReal.coe_nonneg.mpr ha.le)) (by simp [EReal.coe_mul_bot_of_pos ha])

private noncomputable def testWeight (a : ℝ) (lam mu : Set.Ioi (0 : ℝ))
    (h : Barrier) (B : C(ℝ, ℝ)) : ℝ≥0∞ :=
  ⨆ x, EReal.exp ((a : EReal) * (h x - (outwardPath B lam mu x : EReal)))

private theorem centeredWeight_measurable (a b L : ℝ) :
    Measurable (fun B : C(ℝ, ℝ) => ⨆ x : {x : ℝ // L ≤ |x|},
      ENNReal.ofReal (Real.exp (a * (B 0 - B x - b * (x : ℝ) ^ 2)))) := by
  apply LowerSemicontinuous.measurable
  apply lowerSemicontinuous_iSup
  intro x
  apply Continuous.lowerSemicontinuous
  apply ENNReal.continuous_ofReal.comp
  fun_prop

private theorem testWeight_point_le (lam mu : Set.Ioi (0 : ℝ)) (a : ℝ) (ha : 0 < a)
    (b M : ℝ) (h : Barrier) (hh : ∀ x, h x ≤ ((M - b * x ^ 2 : ℝ) : EReal))
    (B : C(ℝ, ℝ)) (hB : B 0 = 0) (x : ℝ) :
    EReal.exp ((a : EReal) * (h x - (outwardPath B lam mu x : EReal))) ≤
      ENNReal.ofReal (Real.exp (a * M)) *
        ENNReal.ofReal (Real.exp (a * (B 0 - B x - b * x ^ 2))) := by
  have hd : B x ≤ outwardPath B lam mu x := by
    unfold outwardPath
    have hl := mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) lam.property.le)
      (le_max_right (-x) 0)
    have hm := mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) mu.property.le)
      (le_max_right x 0)
    linarith only [hl, hm]
  have hx : h x - (outwardPath B lam mu x : EReal) ≤
      ((M + (B 0 - B x - b * x ^ 2) : ℝ) : EReal) := by
    calc
      _ ≤ ((M - b * x ^ 2 : ℝ) : EReal) - (outwardPath B lam mu x : EReal) := by
        simpa only [sub_eq_add_neg] using add_le_add_left (hh x) (-(outwardPath B lam mu x : EReal))
      _ ≤ _ := by
        rw [← EReal.coe_sub, EReal.coe_le_coe_iff, hB]
        linarith only [hd]
  apply (EReal.exp_monotone (mul_le_mul_of_nonneg_left hx (EReal.coe_nonneg.mpr ha.le))).trans_eq
  rw [← EReal.coe_mul, EReal.exp_coe, mul_add, Real.exp_add, ENNReal.ofReal_mul (Real.exp_nonneg _)]

/-- The two inequalities of eq:tailZ in their additive, nonnegative form. -/
theorem singleTest_tail (W : ProbabilityMeasure C(ℝ, ℝ)) (hW : isTwoSidedWienerVar2 W)
    (lam mu : Set.Ioi (0 : ℝ)) (b : ℝ) (hb : 0 < b) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ (M : ℝ) (h : Barrier),
      (∀ x : ℝ, h x ≤ ((M - b * x ^ 2 : ℝ) : EReal)) →
      singleTest W lam mu h ≤ ENNReal.ofReal (C * Real.exp (((lam : ℝ) + mu) * M)) ∧
      ∀ L : ℝ, 0 ≤ L →
        let short := singleTest W lam mu (restrictBarrier (Icc (-L) L) h)
        short ≤ singleTest W lam mu h ∧ singleTest W lam mu h ≤
          short + ENNReal.ofReal (C * Real.exp (((lam : ℝ) + mu) * M - c * L ^ 2)) := by
  classical
  let a := (lam : ℝ) + mu
  have ha : 0 < a := add_pos lam.property mu.property
  obtain ⟨c, C, hc, hC, htail⟩ := single_brownian_parabola_moment W hW a b ha hb 0
  refine ⟨c, a⁻¹ * C, hc, mul_pos (inv_pos.mpr ha) hC, fun M h hh => ?_⟩
  let P (L : ℝ) (B : C(ℝ, ℝ)) :=
    ⨆ x : {x : ℝ // L ≤ |x|}, ENNReal.ofReal (Real.exp (a * (B 0 - B x - b * (x : ℝ) ^ 2)))
  let E := ENNReal.ofReal (Real.exp (a * M))
  let k := (ENNReal.ofReal a)⁻¹
  have hP (L : ℝ) (hL : 0 ≤ L) :
      k * (∫⁻ B, E * P L B ∂(W : Measure C(ℝ, ℝ))) ≤
        ENNReal.ofReal ((a⁻¹ * C) * Real.exp (a * M - c * L ^ 2)) := by
    have hbound : (∫⁻ B, P L B ∂(W : Measure C(ℝ, ℝ))) ≤
        ENNReal.ofReal (C * Real.exp (-c * L ^ 2)) := by
      refine (lintegral_mono fun B => iSup_le fun x => ?_).trans (htail 0 L hL)
      let z : {z : ℝ // L ≤ |z - 0|} := ⟨x, by simpa only [sub_zero] using x.property⟩
      refine le_trans (le_of_eq ?_) (le_iSup (fun y : {z : ℝ // L ≤ |z - 0|} =>
        ENNReal.ofReal (Real.exp (a * (B 0 - B y - b * |(y : ℝ) - 0| ^ 2 +
          0 * |(y : ℝ) - 0|)))) z)
      simp only [z, sub_zero, sq_abs, zero_mul, add_zero]
    rw [lintegral_const_mul E (centeredWeight_measurable a b L)]
    refine (mul_le_mul_right (mul_le_mul_right hbound E) k).trans_eq ?_
    dsimp only [k, E]
    rw [← ENNReal.ofReal_inv_of_pos ha, ← ENNReal.ofReal_mul (Real.exp_nonneg _),
      ← ENNReal.ofReal_mul (inv_nonneg.mpr ha.le)]
    rw [sub_eq_add_neg, Real.exp_add]
    congr 1
    ring
  have htest (g : Barrier) :
      singleTest W lam mu g = k * (∫⁻ B, testWeight a lam mu g B ∂(W : Measure C(ℝ, ℝ))) := by
    simp only [singleTest, testWeight, ← exp_mul_iSup a ha, k, a]
  have hpoint (L : ℝ) (B : C(ℝ, ℝ)) (hB : B 0 = 0) (x : ℝ) (hx : L ≤ |x|) :
      EReal.exp ((a : EReal) * (h x - (outwardPath B lam mu x : EReal))) ≤ E * P L B :=
    (testWeight_point_le lam mu a ha b M h hh B hB x).trans
      (mul_le_mul_right (le_iSup (fun z : {z : ℝ // L ≤ |z|} =>
        ENNReal.ofReal (Real.exp (a * (B 0 - B z - b * (z : ℝ) ^ 2)))) ⟨x, hx⟩) E)
  constructor
  · rw [htest]
    have hzero := hP 0 le_rfl
    simp only [zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero, sub_zero] at hzero
    refine le_trans (mul_le_mul_right (lintegral_mono_ae ?_) k) hzero
    filter_upwards [hW.1] with B hB
    exact iSup_le fun x => hpoint 0 B hB x (abs_nonneg _)
  · intro L hL
    dsimp only
    rw [htest, htest]
    refine ⟨mul_le_mul_right (lintegral_mono fun B => ?_) k, ?_⟩
    · apply iSup_le
      intro x
      by_cases hx : x ∈ Icc (-L) L
      · rw [restrictBarrier, ite_eq_left hx]
        exact le_iSup (fun x => EReal.exp ((a : EReal) *
          (h x - (outwardPath B lam mu x : EReal)))) x
      · rw [restrictBarrier, ite_eq_right hx, EReal.bot_sub, EReal.coe_mul_bot_of_pos ha, EReal.exp_bot]
        exact zero_le
    · have hsplit : ∀ᵐ B ∂(W : Measure C(ℝ, ℝ)),
          testWeight a lam mu h B ≤
            E * P L B + testWeight a lam mu (restrictBarrier (Icc (-L) L) h) B := by
        filter_upwards [hW.1] with B hB
        apply iSup_le
        intro x
        by_cases hx : x ∈ Icc (-L) L
        · refine le_trans ?_ (le_add_of_nonneg_left zero_le)
          refine le_trans (le_of_eq ?_) (le_iSup (fun x => EReal.exp ((a : EReal) *
            (restrictBarrier (Icc (-L) L) h x - (outwardPath B lam mu x : EReal)))) x)
          rw [restrictBarrier, ite_eq_left hx]
        · refine (hpoint L B hB x ?_).trans (le_add_of_nonneg_right zero_le)
          exact le_of_not_ge (fun hle => hx (abs_le.mp hle))
      refine (mul_le_mul_right (lintegral_mono_ae hsplit) k).trans ?_
      have hm : Measurable (fun B => E * P L B) :=
        measurable_const.mul (centeredWeight_measurable a b L)
      rw [lintegral_add_left hm, mul_add, add_comm]
      exact add_le_add_right (hP L hL) _

end FPPFluctuations.Landscape.Single
