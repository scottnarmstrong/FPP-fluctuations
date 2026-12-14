module

public import FPPFluctuations.Landscape.Main.Single.TiltLimit.TiltedLaw
public import FPPFluctuations.Frozen.Landscape.Defs.CriterionGeometry
import FPPFluctuations.Landscape.Main.Single.Output.Output
import FPPFluctuations.Landscape.Main.Single.BrownianTail.Parabola
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Topology.Semicontinuity.Basic

/-! A common integrable bound and pathwise localization for the outward tilts (ls:380). -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology BigOperators

namespace FPPFluctuations.Landscape.Single

open KPZDirectedLandscape

def singleOutwardPath (lam mu : Set.Ioi (0 : ℝ)) (B : C(ℝ, ℝ)) : C(ℝ, ℝ) :=
  ⟨outwardPath B lam mu, by unfold outwardPath; fun_prop⟩

theorem measurable_singleOutwardPath (lam mu : Set.Ioi (0 : ℝ)) :
    Measurable (singleOutwardPath lam mu) :=
  ContinuousMap.measurable_iff_eval.2 fun x =>
    ((ContinuousMap.measurable_eval x).add_const _).add_const _

private theorem single_clipped_ge (R : ℝ≥0) (lam mu : Set.Ioi (0 : ℝ))
    (B : C(ℝ, ℝ)) (x : ℝ) :
    B x ≤ Brownian.addClippedDrifts R (2 * lam) (2 * mu) B x := by
  change B x ≤ B x + (2 * (lam : ℝ) * min (R : ℝ) (max 0 (-x)) +
    2 * (mu : ℝ) * min (R : ℝ) (max 0 x))
  exact le_add_of_nonneg_right (add_nonneg
    (mul_nonneg (mul_nonneg zero_le_two lam.property.le)
      (le_min R.property (le_max_left _ _)))
    (mul_nonneg (mul_nonneg zero_le_two mu.property.le)
      (le_min R.property (le_max_left _ _))))

private theorem single_outward_ge (lam mu : Set.Ioi (0 : ℝ)) (B : C(ℝ, ℝ)) (x : ℝ) :
    B x ≤ singleOutwardPath lam mu B x := by
  let R : ℝ≥0 := ⟨|x|, abs_nonneg _⟩
  rw [show singleOutwardPath lam mu B x =
    Brownian.addClippedDrifts R (2 * lam) (2 * mu) B x from
      (single_clipped_eq_outward R lam mu x B le_rfl).symm]
  exact single_clipped_ge R lam mu B x

theorem measurable_single_forward_maximum (t : ℝ) (ht : 0 < t) (f : FiniteWedge) :
    Measurable (singleForwardMaximum t ht f univ) := by
  rw [show singleForwardMaximum t ht f univ = (fun w : BrownianField =>
    ⨆ (z : (univ : Set ℝ)) (x : f.sites),
      ((f.height x + fieldAt w.1 0 t ht x z - w.2 z : ℝ) : EReal)) from
    funext (singleForwardMaximum_eq_iSup_sites t ht f univ)]
  apply LowerSemicontinuous.measurable
  apply lowerSemicontinuous_iSup
  intro z
  apply lowerSemicontinuous_iSup
  intro x
  apply Continuous.lowerSemicontinuous
  apply continuous_coe_real_ereal.comp
  exact (continuous_const.add ((continuous_eval_const (⟨((x : ℝ), 0, (z : ℝ), t), ht⟩ : R4up)).comp
    continuous_fst)).sub ((continuous_eval_const (z : ℝ)).comp continuous_snd)

noncomputable def singleForwardWeight (a t : ℝ) (ht : 0 < t) (f : FiniteWedge)
    (w : BrownianField) : ℝ≥0∞ :=
  EReal.exp ((a : EReal) * singleForwardMaximum t ht f univ w)

theorem measurable_singleForwardWeight {a : ℝ} (ha : 0 < a) (t : ℝ)
    (ht : 0 < t) (f : FiniteWedge) : Measurable (singleForwardWeight a t ht f) :=
  ((EReal.exp_monotone.comp fun _ _ hle =>
    mul_le_mul_of_nonneg_left hle (EReal.coe_nonneg.mpr ha.le)).measurable).comp
    (measurable_single_forward_maximum t ht f)

theorem single_forward_maximum_ne_bot (t : ℝ) (ht : 0 < t) (f : FiniteWedge)
    (w : BrownianField) : singleForwardMaximum t ht f univ w ≠ ⊥ := by
  have h := le_iSup (fun x : (univ : Set ℝ) =>
    ((evolveWedge w.1 f 0 t ht x - w.2 x : ℝ) : EReal)) ⟨0, mem_univ _⟩
  exact ((EReal.bot_lt_coe _).trans_le h).ne'

theorem single_forward_weight_eq_ofReal {a t : ℝ} {ht : 0 < t} {f : FiniteWedge}
    {w : BrownianField} (ha : 0 < a) (h : singleForwardWeight a t ht f w ≠ ⊤) :
    singleForwardWeight a t ht f w =
      ENNReal.ofReal (Real.exp (a * (singleForwardMaximum t ht f univ w).toReal)) := by
  have htop : singleForwardMaximum t ht f univ w ≠ ⊤ := by
    intro he
    exact h (by simp [singleForwardWeight, he, EReal.coe_mul_top_of_pos ha])
  unfold singleForwardWeight
  rw [← EReal.coe_toReal htop (single_forward_maximum_ne_bot t ht f w), ← EReal.coe_mul,
    EReal.exp_coe, EReal.toReal_coe]

private theorem single_forward_weight_mono_path {a t : ℝ} (ha : 0 < a) (ht : 0 < t)
    (f : FiniteWedge) (K : Field) {B C : C(ℝ, ℝ)} (h : ∀ x, B x ≤ C x) :
    singleForwardWeight a t ht f (K, C) ≤ singleForwardWeight a t ht f (K, B) := by
  apply EReal.exp_monotone
  apply mul_le_mul_of_nonneg_left _ (EReal.coe_nonneg.mpr ha.le)
  exact iSup_le fun x => le_iSup_of_le x (EReal.coe_le_coe (sub_le_sub_left (h x) _))

private theorem single_clipped_max_eventually_eq {t b A : ℝ} (ht : 0 < t) (hb : 0 < b)
    (f : FiniteWedge) (K : Field) (B : C(ℝ, ℝ)) (lam mu : Set.Ioi (0 : ℝ))
    (hbound : ∀ x, evolveWedge K f 0 t ht x - B x ≤ A - b * x ^ 2) :
    ∀ᶠ n : ℕ in atTop,
      singleForwardMaximum t ht f univ
        (K, Brownian.addClippedDrifts (n : ℝ≥0) (2 * lam) (2 * mu) B) =
      singleForwardMaximum t ht f univ (K, singleOutwardPath lam mu B) := by
  let U := evolveWedge K f 0 t ht 0 - B 0
  obtain ⟨N, hN⟩ := exists_nat_gt (max 1 ((A - U) / b))
  filter_upwards [eventually_ge_atTop N] with n hn
  have hle : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  let C := Brownian.addClippedDrifts (n : ℝ≥0) (2 * lam) (2 * mu) B
  let D := singleOutwardPath lam mu B
  have hzero : C 0 = B 0 ∧ D 0 = B 0 := by
    change B 0 + (2 * (lam : ℝ) * min (n : ℝ) (max 0 (-0)) +
      2 * (mu : ℝ) * min (n : ℝ) (max 0 0)) = B 0 ∧ outwardPath B lam mu 0 = B 0
    simp [outwardPath]
  have heq (x : ℝ) (hx : |x| ≤ (n : ℝ)) : C x = D x :=
    single_clipped_eq_outward (n : ℝ≥0) lam mu x B (by simpa only [NNReal.coe_natCast] using hx)
  have hfar (x : ℝ) (hx : (n : ℝ) < |x|) : A - b * x ^ 2 ≤ U := by
    have hNx : (N : ℝ) < |x| := hle.trans_lt hx
    have hone : 1 ≤ |x| := (le_max_left _ _).trans (hN.trans hNx).le
    have hsq : |x| ≤ x ^ 2 := by
      rw [← sq_abs x, pow_two]
      exact le_mul_of_one_le_left (abs_nonneg x) hone
    have hdiv : (A - U) / b ≤ x ^ 2 :=
      (le_max_right _ _).trans ((hN.trans hNx).le.trans hsq)
    have h := (div_le_iff₀ hb).mp hdiv
    linarith only [h, mul_comm b (x ^ 2)]
  have hcompare (P Q : C(ℝ, ℝ)) (hP : ∀ x, B x ≤ P x) (hQ : Q 0 = B 0)
      (hPQ : ∀ x, |x| ≤ (n : ℝ) → P x = Q x) :
      singleForwardMaximum t ht f univ (K, P) ≤ singleForwardMaximum t ht f univ (K, Q) := by
    apply iSup_le
    intro x
    by_cases hx : |(x : ℝ)| ≤ (n : ℝ)
    · exact le_iSup_of_le x (by rw [hPQ x hx])
    · refine le_iSup_of_le (⟨0, mem_univ _⟩ : (univ : Set ℝ)) (EReal.coe_le_coe ?_)
      change evolveWedge K f 0 t ht x - P x ≤ evolveWedge K f 0 t ht 0 - Q 0
      rw [hQ]
      exact (sub_le_sub_left (hP x) _).trans ((hbound x).trans (hfar x (lt_of_not_ge hx)))
  exact le_antisymm (hcompare C D (single_clipped_ge _ lam mu B) hzero.2 heq)
    (hcompare D C (single_outward_ge lam mu B) hzero.1 fun x hx => (heq x hx).symm)

/-- The same integrable envelope bounds the original, clipped and full transforms.
On the good event the clipped maximum is eventually exactly the full maximum. -/
theorem exists_single_tilt_domination (μ : FieldLaw) (hμ : criterion_geometry μ)
    (W : ProbabilityMeasure C(ℝ, ℝ)) (hW : isTwoSidedWienerVar2 W)
    (t : ℝ) (ht : 0 < t) (f : FiniteWedge) (lam mu : Set.Ioi (0 : ℝ)) :
    let a := (lam : ℝ) + mu
    ∃ D : BrownianField → ℝ≥0∞, Measurable D ∧
      (∫⁻ w, D w ∂singleProductLaw μ W) < ⊤ ∧
      ∀ᵐ w ∂singleProductLaw μ W,
        singleForwardWeight a t ht f w ≤ D w ∧
        (∀ R : ℝ≥0, singleForwardWeight a t ht f
          (w.1, Brownian.addClippedDrifts R (2 * lam) (2 * mu) w.2) ≤ D w) ∧
        singleForwardWeight a t ht f (w.1, singleOutwardPath lam mu w.2) ≤ D w ∧
        ∀ᶠ n : ℕ in atTop, singleForwardWeight a t ht f
          (w.1, Brownian.addClippedDrifts (n : ℝ≥0) (2 * lam) (2 * mu) w.2) =
          singleForwardWeight a t ht f (w.1, singleOutwardPath lam mu w.2) := by
  let a := (lam : ℝ) + mu
  have ha : 0 < a := add_pos lam.property mu.property
  obtain ⟨M, b₀, hb₀, hbarrier⟩ := (wedgeBarrier_parabolic f).2.2
  obtain ⟨b, C, hb, hC, V, hV, _, hmoment, hevent⟩ :=
    exists_single_output_envelope μ hμ b₀ t hb₀ ht
  let P (B : C(ℝ, ℝ)) := ⨆ x : ℝ, ENNReal.ofReal
    (Real.exp (a * (B 0 - B x - (b / 2) * x ^ 2)))
  have hP : Measurable P := by
    apply LowerSemicontinuous.measurable
    apply lowerSemicontinuous_iSup
    intro x
    apply Continuous.lowerSemicontinuous
    apply ENNReal.continuous_ofReal.comp
    fun_prop
  obtain ⟨c, C', _, _, htail⟩ :=
    single_brownian_parabola_moment W hW a (b / 2) ha (half_pos hb) 0
  have hPfinite : (∫⁻ B, P B ∂(W : Measure C(ℝ, ℝ))) < ⊤ := by
    refine lt_of_le_of_lt ?_ (ENNReal.ofReal_lt_top (r := C' * Real.exp (-c * 0 ^ 2)))
    refine (lintegral_mono fun B => iSup_le fun x => ?_).trans (htail 0 0 le_rfl)
    exact le_iSup_of_le ⟨x, abs_nonneg (x - 0)⟩
      (by simp only [sub_zero, sq_abs, zero_mul, add_zero, le_refl])
  let A (K : Field) := M + C * (1 + V K)
  let E (K : Field) := ENNReal.ofReal (Real.exp (a * A K))
  have hE : Measurable E := by
    unfold E A
    fun_prop
  have hi : Integrable (fun K => Real.exp (a * A K)) (μ : Measure Field) := by
    have he (K : Field) : a * A K = a * (M + C) + (a * C) * V K := by
      unfold A
      ring
    simp only [he, Real.exp_add]
    exact (hmoment _ (mul_pos ha hC)).const_mul _
  have hEfinite : (∫⁻ K, E K ∂(μ : Measure Field)) < ⊤ :=
    (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ => Real.exp_nonneg _)).mp
      hi.hasFiniteIntegral
  let D (w : BrownianField) := E w.1 * P w.2
  refine ⟨D, (hE.comp measurable_fst).mul (hP.comp measurable_snd), ?_, ?_⟩
  · change (∫⁻ w, E w.1 * P w.2 ∂(μ : Measure Field).prod (W : Measure C(ℝ, ℝ))) < ⊤
    rw [lintegral_prod_mul hE.aemeasurable hP.aemeasurable]
    exact ENNReal.mul_lt_top hEfinite hPfinite
  have hfield : ∀ᵐ K ∂(μ : Measure Field), ∀ x,
      evolveWedge K f 0 t ht x ≤ A K - b * x ^ 2 := by
    filter_upwards [hevent] with K hK x
    have h := hK t ht le_rfl (wedgeBarrier f) M hbarrier x
    rwa [forwardAction_wedgeBarrier, EReal.coe_le_coe_iff] at h
  have hpath : ∀ᵐ B ∂(W : Measure C(ℝ, ℝ)), B 0 = 0 ∧ P B ≠ ⊤ :=
    hW.1.and ((ae_lt_top hP hPfinite.ne).mono fun _ h => h.ne)
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hfield,
    Measure.quasiMeasurePreserving_snd.ae hpath] with w hw hB
  have hp (x : ℝ) : Real.exp (a * (-w.2 x - (b / 2) * x ^ 2)) ≤ (P w.2).toReal := by
    have hh := ENNReal.toReal_mono hB.2
      (le_iSup (fun x : ℝ => ENNReal.ofReal
        (Real.exp (a * (w.2 0 - w.2 x - (b / 2) * x ^ 2)))) x)
    simpa only [hB.1, zero_sub, ENNReal.toReal_ofReal (Real.exp_nonneg _)] using hh
  have hpos : 0 < (P w.2).toReal := (Real.exp_pos _).trans_le (hp 0)
  let r := Real.log (P w.2).toReal / a
  have hobj (x : ℝ) : evolveWedge w.1 f 0 t ht x - w.2 x ≤ A w.1 + r - (b / 2) * x ^ 2 := by
    have hlog := (Real.le_log_iff_exp_le hpos).mpr (hp x)
    have h : -w.2 x - b / 2 * x ^ 2 ≤ r :=
      (le_div_iff₀ ha).mpr (by rwa [mul_comm])
    linarith only [h, hw x]
  have hmain : singleForwardWeight a t ht f w ≤ D w := by
    have hsup : singleForwardMaximum t ht f univ w ≤ ((A w.1 + r : ℝ) : EReal) :=
      iSup_le fun x => EReal.coe_le_coe ((hobj x).trans
        (sub_le_self _ (mul_nonneg (half_pos hb).le (sq_nonneg _))))
    refine (EReal.exp_monotone (mul_le_mul_of_nonneg_left hsup
      (EReal.coe_nonneg.mpr ha.le))).trans_eq ?_
    rw [← EReal.coe_mul, EReal.exp_coe, mul_add, Real.exp_add, ENNReal.ofReal_mul (Real.exp_nonneg _)]
    dsimp only [D, E, r]
    rw [mul_div_cancel₀ _ ha.ne', Real.exp_log hpos, ENNReal.ofReal_toReal hB.2]
  refine ⟨hmain, fun R => (single_forward_weight_mono_path ha ht f w.1
    (single_clipped_ge R lam mu w.2)).trans hmain,
    (single_forward_weight_mono_path ha ht f w.1 (single_outward_ge lam mu w.2)).trans hmain, ?_⟩
  exact (single_clipped_max_eventually_eq ht (half_pos hb) f w.1 w.2 lam mu hobj).mono
    fun _ h => by simp only [singleForwardWeight, h]

end FPPFluctuations.Landscape.Single

end
