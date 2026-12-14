module

public import FPPFluctuations.Landscape.Main.Single.Reference.Integrands
public import FPPFluctuations.Frozen.Landscape.Defs.ContinuumCriterion
import FPPFluctuations.Landscape.Main.Single.Positive.Moment
import FPPFluctuations.Landscape.Main.Single.Wiener.Bridge
import KPZDirectedLandscape.Brownian.Fdd.Increment
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Topology.Semicontinuity.Basic

/-! Finite forward maxima and their positive exponential moments (ls:382). -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology BigOperators

namespace FPPFluctuations.Landscape.Single

open KPZDirectedLandscape

theorem measurable_singleForwardMaximum_on (t : ℝ) (ht : 0 < t) (f : FiniteWedge)
    (S : Set ℝ) : Measurable (singleForwardMaximum t ht f S) := by
  simp_rw [show singleForwardMaximum t ht f S = (fun w : BrownianField =>
    ⨆ (z : S) (x : f.sites), ((f.height x + fieldAt w.1 0 t ht x z - w.2 z : ℝ) : EReal)) from
    funext (singleForwardMaximum_eq_iSup_sites t ht f S)]
  apply LowerSemicontinuous.measurable
  apply lowerSemicontinuous_iSup
  intro z
  apply lowerSemicontinuous_iSup
  intro x
  apply Continuous.lowerSemicontinuous
  apply continuous_coe_real_ereal.comp
  exact (continuous_const.add ((continuous_eval_const (⟨((x : ℝ), 0, (z : ℝ), t), ht⟩ : R4up)).comp
    continuous_fst)).sub ((continuous_eval_const (z : ℝ)).comp continuous_snd)

theorem singleForwardMaximum_mono_window (t : ℝ) (ht : 0 < t) (f : FiniteWedge)
    {S T : Set ℝ} (h : S ⊆ T) (w : BrownianField) :
    singleForwardMaximum t ht f S w ≤ singleForwardMaximum t ht f T w := by
  unfold singleForwardMaximum
  exact iSup_le fun z => le_iSup_of_le (⟨z, h z.property⟩ : T) le_rfl

theorem singleForwardMaximum_eq_iSup_heightChange (t : ℝ) (ht : 0 < t) (f : FiniteWedge)
    (S : Set ℝ) (w : BrownianField) :
    singleForwardMaximum t ht f S w =
      ⨆ x : f.sites, (↑(f.height x - w.2 x) : EReal) + heightChange t ht S 0 x w := by
  rw [singleForwardMaximum_eq_iSup_sites, iSup_comm]
  apply iSup_congr
  intro x
  let c := f.height x - w.2 x
  let v (z : S) := fieldAt w.1 0 t ht x z - w.2 z + w.2 x
  have he (z : S) :
      (↑(f.height x + fieldAt w.1 0 t ht x z - w.2 z) : EReal) =
        (c : EReal) + ↑(v z) := by
    rw [← EReal.coe_add]
    congr 1
    dsimp [c, v]
    ring
  simp only [heightChange, zero_mul, sub_zero, he]
  change (⨆ z : S, (c : EReal) + ↑(v z)) = (c : EReal) + ⨆ z : S, (↑(v z) : EReal)
  apply le_antisymm
  · exact iSup_le fun z => add_le_add_right (le_iSup (fun y : S => (↑(v y) : EReal)) z) _
  · rw [add_comm]
    apply EReal.add_le_of_le_sub
    apply iSup_le
    intro z
    apply (EReal.le_sub_iff_add_le (.inl (EReal.coe_ne_bot c)) (.inl (EReal.coe_ne_top c))).2
    rw [add_comm]
    exact le_iSup (fun y : S => (c : EReal) + ↑(v y)) z

private noncomputable def forwardSiteValue (t : ℝ) (ht : 0 < t) (f : FiniteWedge)
    (w : BrownianField) (x : f.sites) : ℝ :=
  f.height x - w.2 x + (heightChange t ht univ 0 x w).toReal

private theorem ae_singleForwardMaximum_eq_finset_sup (μ : FieldLaw) (hμ : criterion_geometry μ)
    (W : ProbabilityMeasure C(ℝ, ℝ)) (hW : isTwoSidedWienerVar2 W)
    (t : ℝ) (ht : 0 < t) (f : FiniteWedge) :
    ∀ᵐ w ∂singleProductLaw μ W, singleForwardMaximum t ht f univ w =
      (↑(f.sites.attach.sup' (Finset.attach_nonempty_iff.mpr f.nonempty)
        (forwardSiteValue t ht f w)) : EReal) := by
  classical
  filter_upwards [ae_heightChange_finite μ hμ W hW t ht] with w hw
  rw [singleForwardMaximum_eq_iSup_heightChange]
  have hx (x : f.sites) : (↑(f.height x - w.2 x) : EReal) + heightChange t ht univ 0 x w =
      (↑(forwardSiteValue t ht f w x) : EReal) := by
    obtain ⟨r, hr⟩ := hw 0 x
    simp only [forwardSiteValue, hr, EReal.toReal_coe, EReal.coe_add]
  simp only [hx]
  apply le_antisymm
  · exact iSup_le fun x => EReal.coe_le_coe (Finset.le_sup' _ (Finset.mem_attach _ x))
  · obtain ⟨x, _, he⟩ := Finset.exists_mem_eq_sup' (Finset.attach_nonempty_iff.mpr f.nonempty)
      (forwardSiteValue t ht f w)
    rw [he]
    exact le_iSup (fun x : f.sites => (↑(forwardSiteValue t ht f w x) : EReal)) x

theorem ae_singleForwardMaximum_real (μ : FieldLaw) (hμ : criterion_geometry μ)
    (W : ProbabilityMeasure C(ℝ, ℝ)) (hW : isTwoSidedWienerVar2 W)
    (t : ℝ) (ht : 0 < t) (f : FiniteWedge) :
    ∀ᵐ w ∂singleProductLaw μ W, ∀ S : Set ℝ, S.Nonempty →
      (↑(singleForwardMaximum t ht f S w).toReal : EReal) = singleForwardMaximum t ht f S w := by
  filter_upwards [ae_singleForwardMaximum_eq_finset_sup μ hμ W hW t ht f] with w hw
  rintro S ⟨z, hz⟩
  have htop : singleForwardMaximum t ht f S w < ⊤ :=
    (singleForwardMaximum_mono_window t ht f (subset_univ S) w).trans_lt
      (by rw [hw]; exact EReal.coe_lt_top _)
  have hbot : ⊥ < singleForwardMaximum t ht f S w :=
    (EReal.bot_lt_coe _).trans_le (le_iSup (fun y : S =>
      ((evolveWedge w.1 f 0 t ht y - w.2 y : ℝ) : EReal)) ⟨z, hz⟩)
  exact EReal.coe_toReal htop.ne hbot.ne'

theorem single_brownian_eval_law (W : ProbabilityMeasure C(ℝ, ℝ))
    (hW : isTwoSidedWienerVar2 W) (x : ℝ) :
    HasLaw (fun B : C(ℝ, ℝ) => B x) (gaussianReal 0 (2 * Real.toNNReal |x|))
      (W : Measure C(ℝ, ℝ)) := by
  have h := Brownian.hasLaw_increment ((isTwoSidedWienerVar2_iff_kp2 W).mp hW) 0 x
  have he : (fun B : C(ℝ, ℝ) => B x - B 0) =ᵐ[(W : Measure C(ℝ, ℝ))] fun B => B x := by
    filter_upwards [hW.1] with B hB
    rw [hB, sub_zero]
  simpa only [sub_zero, zero_mul] using h.congr he.symm

theorem single_integrable_prod_brownian_exp (μ : FieldLaw) (W : ProbabilityMeasure C(ℝ, ℝ))
    (hW : isTwoSidedWienerVar2 W) (x c : ℝ) :
    Integrable (fun w : BrownianField => Real.exp (c * w.2 x)) (singleProductLaw μ W) :=
  measurePreserving_snd.integrable_comp_of_integrable
    ((single_brownian_eval_law W hW x).integrable_fun_comp (integrable_exp_mul_gaussianReal c))

theorem single_exp_memLp_two {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} {u : Ω → ℝ}
    (hu : Measurable u) (hi : Integrable (fun w => Real.exp (2 * u w)) ν) :
    MemLp (fun w => Real.exp (u w)) 2 ν := by
  apply (integrable_norm_rpow_iff hu.exp.aestronglyMeasurable (by norm_num) (by simp)).mp
  simpa only [ENNReal.toReal_ofNat, Real.norm_of_nonneg (Real.exp_pos _).le,
    ← Real.exp_mul, mul_comm (2 : ℝ)] using hi

theorem integrable_singleForwardMaximum_positive_exp (μ : FieldLaw) (hμ : criterion_geometry μ)
    (W : ProbabilityMeasure C(ℝ, ℝ)) (hW : isTwoSidedWienerVar2 W)
    (t : ℝ) (ht : 0 < t) (f : FiniteWedge) (a : ℝ) (ha : 0 < a) :
    Integrable (fun w => Real.exp (a * (singleForwardMaximum t ht f univ w).toReal))
      (singleProductLaw μ W) := by
  classical
  obtain ⟨_, _, hD⟩ := single_heightChange_positive_moments μ hμ W hW t ht (2 * a) (by positivity)
  let g (x : f.sites) (w : BrownianField) := Real.exp (a * forwardSiteValue t ht f w x)
  have hg (x : f.sites) : Integrable (g x) (singleProductLaw μ W) := by
    have hB := single_exp_memLp_two (u := fun w : BrownianField => -a * w.2 x)
      (measurable_const.mul ((ContinuousMap.measurable_eval (x : ℝ)).comp measurable_snd))
      (by simpa only [← mul_assoc] using single_integrable_prod_brownian_exp μ W hW x (2 * -a))
    have hX := single_exp_memLp_two
      (u := fun w => a * (heightChange t ht univ 0 x w).toReal)
      (measurable_const.mul (measurable_ereal_toReal.comp (measurable_heightChange t ht univ 0 x)))
      (by simpa only [← mul_assoc] using (hD x).1)
    have hI := (hB.integrable_mul hX).const_mul (Real.exp (a * f.height x))
    convert hI using 1
    ext w
    simp only [g, forwardSiteValue, Pi.mul_apply, ← Real.exp_add]
    congr 1
    ring
  apply (integrable_finsetSum f.sites.attach (fun x _ => hg x)).mono'
  · exact (measurable_const.mul (measurable_ereal_toReal.comp
      (measurable_singleForwardMaximum_on t ht f univ))).exp.aestronglyMeasurable
  · filter_upwards [ae_singleForwardMaximum_eq_finset_sup μ hμ W hW t ht f] with w hw
    obtain ⟨x, hx, he⟩ := Finset.exists_mem_eq_sup' (Finset.attach_nonempty_iff.mpr f.nonempty)
      (forwardSiteValue t ht f w)
    rw [hw, EReal.toReal_coe, he, Real.norm_of_nonneg (Real.exp_nonneg _)]
    exact Finset.single_le_sum (f := fun x => g x w) (fun i _ => Real.exp_nonneg _) hx

def singlePositiveHalfPlanes : Set (ℂ × ℂ) := {p | 0 < p.1.re ∧ 0 < p.2.re}

noncomputable def singleHalfPlaneIntegrand (t : ℝ) (ht : 0 < t) (f : FiniteWedge)
    (r : ℝ) (S : Set ℝ) (p : ℂ × ℂ) (w : BrownianField) : ℂ :=
  singleDiagonalIntegrand r (w.2 (-r)) (w.2 r) (singleForwardMaximum t ht f S w).toReal p

theorem measurable_singleHalfPlaneIntegrand (t : ℝ) (ht : 0 < t) (f : FiniteWedge)
    (r : ℝ) (S : Set ℝ) (p : ℂ × ℂ) : Measurable (singleHalfPlaneIntegrand t ht f r S p) := by
  have hm := measurable_ereal_toReal.comp (measurable_singleForwardMaximum_on t ht f S)
  have hl := (ContinuousMap.measurable_eval (-r)).comp
    (measurable_snd : Measurable (Prod.snd : BrownianField → C(ℝ, ℝ)))
  have hr := (ContinuousMap.measurable_eval r).comp
    (measurable_snd : Measurable (Prod.snd : BrownianField → C(ℝ, ℝ)))
  unfold singleHalfPlaneIntegrand singleDiagonalIntegrand singleEndpointExponent
  exact Complex.continuous_exp.measurable.comp (by fun_prop)

noncomputable def singleHalfPlaneEnvelope (t : ℝ) (ht : 0 < t) (f : FiniteWedge)
    (b r : ℝ) (w : BrownianField) : ℝ :=
  Real.exp (2 * r * b ^ 2) *
    (Real.exp (3 * b * |w.2 (-r)|) + Real.exp (3 * b * |w.2 r|) +
      (1 + Real.exp (6 * b * (singleForwardMaximum t ht f univ w).toReal)))

private theorem diag_exp_sum_le (x y z : ℝ) :
    Real.exp (x + y + z) ≤ Real.exp (3 * x) + Real.exp (3 * y) + Real.exp (3 * z) := by
  rcases le_total x y with hxy | hyx
  · rcases le_total y z with hyz | hzy
    · have h := Real.exp_le_exp.mpr (show x + y + z ≤ 3 * z by linarith)
      linarith only [h, Real.exp_nonneg (3 * x), Real.exp_nonneg (3 * y)]
    · have h := Real.exp_le_exp.mpr (show x + y + z ≤ 3 * y by linarith)
      linarith only [h, Real.exp_nonneg (3 * x), Real.exp_nonneg (3 * z)]
  · rcases le_total x z with hxz | hzx
    · have h := Real.exp_le_exp.mpr (show x + y + z ≤ 3 * z by linarith)
      linarith only [h, Real.exp_nonneg (3 * x), Real.exp_nonneg (3 * y)]
    · have h := Real.exp_le_exp.mpr (show x + y + z ≤ 3 * x by linarith)
      linarith only [h, Real.exp_nonneg (3 * y), Real.exp_nonneg (3 * z)]

private theorem diag_norm_exp_bound {r b l u v V : ℝ} (hr : 0 ≤ r) (_hb : 0 < b)
    {p : ℂ × ℂ} (hp : p ∈ singlePositiveHalfPlanes) (h₁ : ‖p.1‖ ≤ b) (h₂ : ‖p.2‖ ≤ b)
    (hv : v ≤ V) :
    ‖singleDiagonalIntegrand r l u v p‖ ≤
      Real.exp (2 * r * b ^ 2 + (b * |l| + b * |u| + 2 * b * max 0 V)) := by
  have hre (z : ℂ) (x : ℝ) : (z * x).re = z.re * x := by simp [Complex.mul_re]
  have hlin (z : ℂ) (x : ℝ) (hz : ‖z‖ ≤ b) : z.re * x ≤ b * |x| := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right ((Complex.abs_re_le_norm z).trans hz) (abs_nonneg _)
  have hquad (z : ℂ) (hz : ‖z‖ ≤ b) : -(z ^ 2).re ≤ b ^ 2 := by
    refine ((neg_le_abs _).trans (Complex.abs_re_le_norm _)).trans ?_
    rw [norm_pow]
    gcongr
  have hpos : 0 ≤ p.1.re + p.2.re := add_nonneg hp.1.le hp.2.le
  have hsum : p.1.re + p.2.re ≤ 2 * b := by
    linarith only [(le_abs_self p.1.re).trans ((Complex.abs_re_le_norm _).trans h₁),
      (le_abs_self p.2.re).trans ((Complex.abs_re_le_norm _).trans h₂)]
  have hcenter := (mul_le_mul_of_nonneg_left (hv.trans (le_max_right 0 V)) hpos).trans
    (mul_le_mul_of_nonneg_right hsum (le_max_left 0 V))
  have hnorm := mul_le_mul_of_nonneg_right (add_le_add (hquad p.1 h₁) (hquad p.2 h₂)) hr
  simp only [singleDiagonalIntegrand, singleEndpointExponent, Complex.ofReal_zero, mul_zero,
    add_zero, Complex.norm_exp, Complex.add_re, Complex.sub_re, hre, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  apply Real.exp_le_exp.mpr
  nlinarith only [hlin p.1 l h₁, hlin p.2 u h₂, hcenter, hnorm]

private theorem ae_rpow_norm_singleHalfPlaneIntegrand_le (μ : FieldLaw) (hμ : criterion_geometry μ)
    (W : ProbabilityMeasure C(ℝ, ℝ)) (hW : isTwoSidedWienerVar2 W) (t : ℝ) (ht : 0 < t)
    (f : FiniteWedge) {r b k : ℝ} (hr : 0 ≤ r) (hb : 0 < b) (hk : 1 ≤ k) {S : Set ℝ} (hS : S.Nonempty)
    {p : ℂ × ℂ} (hp : p ∈ singlePositiveHalfPlanes) (h₁ : ‖p.1‖ ≤ b) (h₂ : ‖p.2‖ ≤ b) :
    ∀ᵐ w ∂singleProductLaw μ W, ‖singleHalfPlaneIntegrand t ht f r S p w‖ ^ k ≤
      singleHalfPlaneEnvelope t ht f (k * b) r w := by
  filter_upwards [ae_singleForwardMaximum_real μ hμ W hW t ht f] with w hw
  have hv := singleForwardMaximum_mono_window t ht f (subset_univ S) w
  rw [← hw S hS, ← hw univ univ_nonempty] at hv
  have hk₀ : 0 ≤ k := zero_le_one.trans hk
  have hnorm := diag_norm_exp_bound (l := w.2 (-r)) (u := w.2 r) hr hb hp h₁ h₂ (EReal.coe_le_coe_iff.mp hv)
  have he : Real.exp (2 * r * b ^ 2 +
      (b * |w.2 (-r)| + b * |w.2 r| + 2 * b * max 0 (singleForwardMaximum t ht f univ w).toReal))
      ^ k ≤ Real.exp (2 * r * (k * b) ^ 2 +
      (k * b * |w.2 (-r)| + k * b * |w.2 r| +
        2 * (k * b) * max 0 (singleForwardMaximum t ht f univ w).toReal)) := by
    rw [← Real.exp_mul]
    apply Real.exp_le_exp.mpr
    have hsq := mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hk₀ hk)
      (mul_nonneg (by positivity : 0 ≤ 2 * r) (sq_nonneg b))
    nlinarith only [hsq]
  refine ((Real.rpow_le_rpow (norm_nonneg _) hnorm hk₀).trans he).trans ?_
  rw [Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_nonneg _)
  refine (diag_exp_sum_le _ _ _).trans ?_
  have hmax (v : ℝ) : Real.exp (3 * (2 * (k * b) * max 0 v)) ≤ 1 + Real.exp (6 * (k * b) * v) := by
    rcases le_total 0 v with h | h
    · rw [max_eq_right h, show 3 * (2 * (k * b) * v) = 6 * (k * b) * v by ring]
      exact le_add_of_nonneg_left zero_le_one
    · rw [max_eq_left h, mul_zero, mul_zero, Real.exp_zero]
      exact le_add_of_nonneg_right (Real.exp_nonneg _)
  simp only [← mul_assoc]
  simpa only [mul_assoc] using add_le_add_right (hmax
    (singleForwardMaximum t ht f univ w).toReal)
    (Real.exp (3 * (k * b * |w.2 (-r)|)) + Real.exp (3 * (k * b * |w.2 r|)))

theorem ae_norm_singleHalfPlaneIntegrand_le (μ : FieldLaw) (hμ : criterion_geometry μ)
    (W : ProbabilityMeasure C(ℝ, ℝ)) (hW : isTwoSidedWienerVar2 W) (t : ℝ) (ht : 0 < t)
    (f : FiniteWedge) {r b : ℝ} (hr : 0 ≤ r) (hb : 0 < b) {S : Set ℝ} (hS : S.Nonempty)
    {p : ℂ × ℂ} (hp : p ∈ singlePositiveHalfPlanes) (h₁ : ‖p.1‖ ≤ b) (h₂ : ‖p.2‖ ≤ b) :
    ∀ᵐ w ∂singleProductLaw μ W, ‖singleHalfPlaneIntegrand t ht f r S p w‖ ≤
      singleHalfPlaneEnvelope t ht f b r w := by
  simpa only [one_mul, Real.rpow_one] using
    ae_rpow_norm_singleHalfPlaneIntegrand_le μ hμ W hW t ht f hr hb le_rfl hS hp h₁ h₂

theorem ae_sq_norm_singleHalfPlaneIntegrand_le (μ : FieldLaw) (hμ : criterion_geometry μ)
    (W : ProbabilityMeasure C(ℝ, ℝ)) (hW : isTwoSidedWienerVar2 W) (t : ℝ) (ht : 0 < t)
    (f : FiniteWedge) {r b : ℝ} (hr : 0 ≤ r) (hb : 0 < b) {S : Set ℝ} (hS : S.Nonempty)
    {p : ℂ × ℂ} (hp : p ∈ singlePositiveHalfPlanes) (h₁ : ‖p.1‖ ≤ b) (h₂ : ‖p.2‖ ≤ b) :
    ∀ᵐ w ∂singleProductLaw μ W, ‖singleHalfPlaneIntegrand t ht f r S p w‖ ^ 2 ≤
      singleHalfPlaneEnvelope t ht f (2 * b) r w := by
  simpa only [Real.rpow_two] using
    ae_rpow_norm_singleHalfPlaneIntegrand_le μ hμ W hW t ht f hr hb (by norm_num : (1 : ℝ) ≤ 2)
      hS hp h₁ h₂

private theorem diag_integrable_exp_abs (μ : FieldLaw) (W : ProbabilityMeasure C(ℝ, ℝ))
    (hW : isTwoSidedWienerVar2 W) (x c : ℝ) :
    Integrable (fun w : BrownianField => Real.exp (c * |w.2 x|)) (singleProductLaw μ W) := by
  apply ((single_integrable_prod_brownian_exp μ W hW x c).add
    (single_integrable_prod_brownian_exp μ W hW x (-c))).mono'
  · exact (measurable_const.mul
      (continuous_abs.measurable.comp ((ContinuousMap.measurable_eval x).comp measurable_snd))).exp.aestronglyMeasurable
  · filter_upwards with w
    rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
    rcases le_total 0 (w.2 x) with h | h
    · rw [abs_of_nonneg h]
      exact le_add_of_nonneg_right (Real.exp_nonneg _)
    · rw [abs_of_nonpos h, mul_neg, ← neg_mul]
      exact le_add_of_nonneg_left (Real.exp_nonneg _)

theorem integrable_singleHalfPlaneEnvelope (μ : FieldLaw) (hμ : criterion_geometry μ)
    (W : ProbabilityMeasure C(ℝ, ℝ)) (hW : isTwoSidedWienerVar2 W) (t : ℝ) (ht : 0 < t)
    (f : FiniteWedge) {b : ℝ} (hb : 0 < b) (r : ℝ) :
    Integrable (singleHalfPlaneEnvelope t ht f b r) (singleProductLaw μ W) := by
  let : IsProbabilityMeasure (singleProductLaw μ W) := by unfold singleProductLaw; infer_instance
  exact (((diag_integrable_exp_abs μ W hW (-r) (3 * b)).add
    (diag_integrable_exp_abs μ W hW r (3 * b))).add ((integrable_const 1).add
    (integrable_singleForwardMaximum_positive_exp μ hμ W hW t ht f (6 * b)
      (by positivity)))).const_mul _

theorem integrable_singleHalfPlaneIntegrand (μ : FieldLaw) (hμ : criterion_geometry μ)
    (W : ProbabilityMeasure C(ℝ, ℝ)) (hW : isTwoSidedWienerVar2 W) (t : ℝ) (ht : 0 < t)
    (f : FiniteWedge) {r : ℝ} (hr : 0 ≤ r) {S : Set ℝ} (hS : S.Nonempty)
    {p : ℂ × ℂ} (hp : p ∈ singlePositiveHalfPlanes) :
    Integrable (singleHalfPlaneIntegrand t ht f r S p) (singleProductLaw μ W) := by
  let b := ‖p.1‖ + ‖p.2‖ + 1
  have hb : 0 < b := by dsimp [b]; positivity
  exact (integrable_singleHalfPlaneEnvelope μ hμ W hW t ht f hb r).mono'
    (measurable_singleHalfPlaneIntegrand t ht f r S p).aestronglyMeasurable
    (ae_norm_singleHalfPlaneIntegrand_le μ hμ W hW t ht f hr hb hS hp
      (by dsimp [b]; linarith only [norm_nonneg p.2])
      (by dsimp [b]; linarith only [norm_nonneg p.1]))

private theorem integral_prod_brownian_exp (μ : FieldLaw) (W : ProbabilityMeasure C(ℝ, ℝ))
    (hW : isTwoSidedWienerVar2 W) (x c : ℝ) :
    (∫ w : BrownianField, Real.exp (c * w.2 x) ∂singleProductLaw μ W) =
      Real.exp (|x| * c ^ 2) := by
  have hn := mgf_gaussianReal (single_brownian_eval_law W hW x) c
  rw [mgf, NNReal.coe_mul, NNReal.coe_ofNat, Real.coe_toNNReal _ (abs_nonneg _)] at hn
  unfold singleProductLaw
  rw [integral_fun_snd (fun B : C(ℝ, ℝ) => Real.exp (c * B x))]
  simpa only [probReal_univ, one_smul,
    show 0 * c + 2 * |x| * c ^ 2 / 2 = |x| * c ^ 2 by ring] using hn


theorem integral_singleHalfPlaneEnvelope_le (μ : FieldLaw) (hμ : criterion_geometry μ)
    (W : ProbabilityMeasure C(ℝ, ℝ)) (hW : isTwoSidedWienerVar2 W) (t : ℝ) (ht : 0 < t)
    (f : FiniteWedge) {b : ℝ} (hb : 0 < b) :
    ∃ C : ℝ, 0 < C ∧ ∀ r : ℝ, 0 ≤ r →
      (∫ w, singleHalfPlaneEnvelope t ht f b r w ∂singleProductLaw μ W)
        ≤ C * Real.exp (11 * b ^ 2 * r) := by
  let ν := singleProductLaw μ W
  let : IsProbabilityMeasure ν := by unfold ν singleProductLaw; infer_instance
  let X (w : BrownianField) := Real.exp (6 * b * (singleForwardMaximum t ht f univ w).toReal)
  have hX := integrable_singleForwardMaximum_positive_exp μ hμ W hW t ht f (6 * b)
    (by positivity)
  have hX₀ : 0 ≤ ∫ w, X w ∂ν := integral_nonneg fun _ => Real.exp_nonneg _
  have habs (x : ℝ) :
      (∫ w : BrownianField, Real.exp (3 * b * |w.2 x|) ∂ν) ≤ 2 * Real.exp (|x| * (3 * b) ^ 2) := by
    have h₁ := single_integrable_prod_brownian_exp μ W hW x (3 * b)
    have h₂ := single_integrable_prod_brownian_exp μ W hW x (-(3 * b))
    refine (integral_mono (diag_integrable_exp_abs μ W hW x (3 * b)) (h₁.add h₂)
      (fun w => ?_)).trans_eq ?_
    · rcases le_total 0 (w.2 x) with h | h
      · rw [abs_of_nonneg h]
        exact le_add_of_nonneg_right (Real.exp_nonneg _)
      · rw [abs_of_nonpos h, mul_neg, ← neg_mul]
        exact le_add_of_nonneg_left (Real.exp_nonneg _)
    · simp only [Pi.add_apply]
      rw [integral_add h₁ h₂, integral_prod_brownian_exp μ W hW,
        integral_prod_brownian_exp μ W hW, neg_sq, two_mul]
  refine ⟨5 + ∫ w, X w ∂ν, by positivity, fun r hr => ?_⟩
  have he : 1 ≤ Real.exp (r * (3 * b) ^ 2) := Real.one_le_exp (by positivity)
  simp only [singleHalfPlaneEnvelope, integral_const_mul]
  have hends : Integrable (fun w : BrownianField =>
      Real.exp (3 * b * |w.2 (-r)|) + Real.exp (3 * b * |w.2 r|)) ν :=
    (diag_integrable_exp_abs μ W hW (-r) (3 * b)).add (diag_integrable_exp_abs μ W hW r (3 * b))
  have hheight : Integrable (fun w => 1 + X w) ν := (integrable_const 1).add hX
  rw [integral_add hends hheight,
    integral_add (diag_integrable_exp_abs μ W hW (-r) (3 * b))
      (diag_integrable_exp_abs μ W hW r (3 * b)), integral_add (integrable_const 1 : Integrable
        (fun _ : BrownianField => (1 : ℝ)) ν) (show Integrable X ν from hX)]
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
  have hl := habs (-r)
  have hh := habs r
  rw [abs_neg, abs_of_nonneg hr] at hl
  rw [abs_of_nonneg hr] at hh
  have hm := mul_le_mul_of_nonneg_left he (add_nonneg zero_le_one hX₀)
  rw [show 11 * b ^ 2 * r = 2 * r * b ^ 2 + r * (3 * b) ^ 2 by ring, Real.exp_add,
    mul_left_comm (5 + ∫ w, X w ∂ν)]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_nonneg _)
  nlinarith only [hl, hh, hm]

end FPPFluctuations.Landscape.Single

end
