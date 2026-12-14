module

public import FPPFluctuations.Landscape.Main.Single.HalfPlanes.PositiveMoments
import FPPFluctuations.Landscape.Main.Single.Localize.Localization
import FPPFluctuations.Landscape.Main.Single.Wiener.Bridge
import KPZDirectedLandscape.Brownian.Window.Independence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Integration
import Mathlib.Tactic.FinCases
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-! The Gaussian error and the Brownian increment cancellation in the
successive-radius comparison (ls:382). -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology BigOperators

namespace FPPFluctuations.Landscape.Single

open KPZDirectedLandscape

theorem measure_singleForwardMaximum_ne_window (μ : FieldLaw) (hμ : continuum_criterion μ)
    (W : ProbabilityMeasure C(ℝ, ℝ)) (hW : isTwoSidedWienerVar2 W) (t : ℝ) (ht : 0 < t)
    (f : FiniteWedge) :
    ∃ r₀ c C : ℝ, 0 < r₀ ∧ 0 < c ∧ 0 < C ∧ ∀ r : ℝ, r₀ ≤ r →
      singleProductLaw μ W {w |
        singleForwardMaximum t ht f (Icc (-r) r) w ≠ singleForwardMaximum t ht f univ w}
          ≤ ENNReal.ofReal (C * Real.exp (-c * r ^ 2)) := by
  classical
  obtain ⟨r₀, c, C, hr₀, hc, hC, hloc⟩ := measure_heightChange_ne_restrict μ hμ W hW t ht
  let ρ := wedgeRadius f
  have hρ : 0 ≤ ρ := Finset.le_max' _ _ (Finset.mem_insert_self _ _)
  have hsite (x : f.sites) : |(x : ℝ)| ≤ ρ :=
    Finset.le_max' _ _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem abs x.property))
  let C' := (f.sites.card : ℝ) * C
  have hcard : 0 < (f.sites.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr f.nonempty
  refine ⟨2 * max r₀ ρ, c / 4, C', by positivity, by positivity, mul_pos hcard hC, ?_⟩
  intro r hr
  have hhalf : r₀ ≤ r / 2 := by linarith only [hr, le_max_left r₀ ρ]
  let E (x : f.sites) : Set BrownianField := {w | heightChange t ht univ 0 x w ≠
    heightChange t ht (Icc (x - r / 2) (x + r / 2)) 0 x w}
  have hsubset : {w | singleForwardMaximum t ht f (Icc (-r) r) w ≠
      singleForwardMaximum t ht f univ w} ⊆ ⋃ x, E x := by
    intro w hw
    by_contra hn
    apply hw
    simp only [mem_iUnion, not_exists, E, mem_ofPred_eq, not_not] at hn
    have hwin (x : f.sites) : Icc ((x : ℝ) - r / 2) (x + r / 2) ⊆ Icc (-r) r := by
      intro z hz
      have ⟨hx₁, hx₂⟩ := abs_le.mp (hsite x)
      have hρ' := le_max_right r₀ ρ
      exact ⟨by linarith only [hr, hρ', hx₁, hz.1], by linarith only [hr, hρ', hx₂, hz.2]⟩
    refine le_antisymm (singleForwardMaximum_mono_window t ht f (subset_univ _) w) ?_
    rw [singleForwardMaximum_eq_iSup_heightChange, singleForwardMaximum_eq_iSup_heightChange]
    apply iSup_mono
    intro x
    rw [hn x]
    apply add_le_add_right
    unfold heightChange
    exact iSup_le fun z => le_iSup_of_le (⟨z, hwin x z.property⟩ : Icc (-r) r) le_rfl
  calc
    _ ≤ singleProductLaw μ W (⋃ x, E x) := measure_mono hsubset
    _ ≤ ∑' x, singleProductLaw μ W (E x) := measure_iUnion_le _
    _ ≤ ∑' _x : f.sites, ENNReal.ofReal (C * Real.exp (-c * (r / 2) ^ 2)) :=
      ENNReal.tsum_le_tsum fun x => hloc x (r / 2) hhalf
    _ = _ := by
      rw [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_coe,
        nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      congr 1
      dsimp only [C']
      rw [mul_assoc, show -c * (r / 2) ^ 2 = -(c / 4) * r ^ 2 by ring]

private theorem halfPlane_endpoint_mean {W : Brownian.PathLaw}
    (hW : Brownian.is_two_sided_brownian 2 0 W) (s t : ℝ) (z : ℂ) :
    (∫ B : C(ℝ, ℝ), Complex.exp (z * (B t - B s) - (|t - s| : ℝ) * z ^ 2)
        ∂(W : Measure C(ℝ, ℝ))) = 1 := by
  have hg := complexMGF_gaussianReal (Brownian.hasLaw_increment hW s t) z
  have hcast : ((↑(2 * Real.toNNReal |t - s|) : ℝ≥0) : ℂ) = (2 : ℂ) * (|t - s| : ℝ) := by
    push_cast
    rw [Real.coe_toNNReal _ (abs_nonneg _)]
  rw [hcast, zero_mul, Complex.ofReal_zero, mul_zero, zero_add] at hg
  have he : (2 : ℂ) * (|t - s| : ℝ) * z ^ 2 / 2 = (|t - s| : ℝ) * z ^ 2 := by ring
  rw [he] at hg
  simp_rw [← Complex.ofReal_sub, sub_eq_add_neg, Complex.exp_add]
  rw [integral_mul_const]
  change complexMGF (fun B : C(ℝ, ℝ) ↦ B t - B s) (W : Measure C(ℝ, ℝ)) z *
    Complex.exp (-((|t - s| : ℝ) * z ^ 2)) = 1
  rw [hg, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero]

private def halfPlane_window_coord (s t x : ℝ) (hx : s ≤ x ∧ x ≤ t) :
    Icc (0 : ℝ) (Real.toNNReal (t - s) : ℝ) :=
  ⟨x - s, sub_nonneg.mpr hx.1,
    (sub_le_sub_right hx.2 s).trans (Real.le_coe_toNNReal _)⟩

private theorem halfPlane_window_eval (s t x : ℝ) (hx : s ≤ x ∧ x ≤ t) (B : C(ℝ, ℝ)) :
    Brownian.window s (Real.toNNReal (t - s)) B (halfPlane_window_coord s t x hx) =
      B x - B s := by
  change B (s + (x - s)) - B s = _
  rw [show s + (x - s) = x by ring]

private def halfPlane_middle_eval {R : ℝ} (hR : 0 ≤ R)
    (b : C(Icc (0 : ℝ) (Real.toNNReal (R - -R) : ℝ), ℝ)) (x : ℝ) (hx : -R ≤ x ∧ x ≤ R) : ℝ :=
  b (halfPlane_window_coord (-R) R x hx) -
    b (halfPlane_window_coord (-R) R 0 ⟨neg_nonpos.mpr hR, hR⟩)

private theorem halfPlane_middle_eval_eq {R : ℝ} (hR : 0 ≤ R) (B : C(ℝ, ℝ))
    (hB : B 0 = 0) (x : ℝ) (hx : -R ≤ x ∧ x ≤ R) :
    halfPlane_middle_eval hR (Brownian.window (-R) (Real.toNNReal (R - -R)) B) x hx =
      B x := by
  unfold halfPlane_middle_eval
  rw [halfPlane_window_eval (-R) R x hx,
    halfPlane_window_eval (-R) R 0 ⟨neg_nonpos.mpr hR, hR⟩, hB]
  ring

private noncomputable def halfPlane_middle_factor (K : Field) (t : ℝ) (ht : 0 < t)
    (f : FiniteWedge) (R : ℝ) (hR : 0 ≤ R) (p : ℂ × ℂ)
    (b : C(Icc (0 : ℝ) (Real.toNNReal (R - -R) : ℝ), ℝ)) : ℂ :=
  let v := halfPlane_middle_eval hR b
  singleDiagonalIntegrand R (v (-R) ⟨le_rfl, (neg_nonpos.mpr hR).trans hR⟩)
    (v R ⟨(neg_nonpos.mpr hR).trans hR, le_rfl⟩)
    (⨆ z : Icc (-R) R, ((evolveWedge K f 0 t ht z - v z z.property : ℝ) : EReal)).toReal p

private theorem halfPlane_middle_measurable (K : Field) (t : ℝ) (ht : 0 < t)
    (f : FiniteWedge) (R : ℝ) (hR : 0 ≤ R) (p : ℂ × ℂ) :
    Measurable (halfPlane_middle_factor K t ht f R hR p) := by
  have he (z : ℝ) (hz : z ∈ Icc (-R) R) :
      Continuous (fun b => halfPlane_middle_eval hR b z hz) :=
    (continuous_eval_const _).sub (continuous_eval_const _)
  have hM : Measurable (fun b => (⨆ z : Icc (-R) R,
      ((evolveWedge K f 0 t ht z - halfPlane_middle_eval hR b z z.property : ℝ) : EReal)).toReal) := by
    apply measurable_ereal_toReal.comp
    apply LowerSemicontinuous.measurable
    apply lowerSemicontinuous_iSup
    intro z
    exact (continuous_coe_real_ereal.comp (continuous_const.sub (he z z.property))).lowerSemicontinuous
  have hm (z : ℝ) (hz : z ∈ Icc (-R) R) := (he z hz).measurable
  unfold halfPlane_middle_factor singleDiagonalIntegrand singleEndpointExponent
  exact Complex.continuous_exp.measurable.comp (by fun_prop)

private noncomputable def halfPlane_added_factor (s t : ℝ) (z : ℂ) (B : C(ℝ, ℝ)) : ℂ :=
  Complex.exp (z * (B t - B s) - (|t - s| : ℝ) * z ^ 2)

private theorem halfPlane_path_integral_radius {W : Brownian.PathLaw}
    (hW : Brownian.is_two_sided_brownian 2 0 W) (K : Field)
    (time : ℝ) (htime : 0 < time) (f : FiniteWedge)
    {R S : ℝ} (hr : 0 ≤ R) (hRS : R ≤ S) (p : ℂ × ℂ) :
    (∫ B, singleHalfPlaneIntegrand time htime f R (Icc (-R) R) p (K, B)
      ∂(W : Measure C(ℝ, ℝ))) =
      ∫ B, singleHalfPlaneIntegrand time htime f S (Icc (-R) R) p (K, B)
        ∂(W : Measure C(ℝ, ℝ)) := by
  let μ : Measure C(ℝ, ℝ) := W
  -- The three open intervals are disjoint, including when the middle window is a singleton.
  let s : Fin 3 → ℝ := ![-S, -R, R]
  let t : Fin 3 → ℝ := ![-R, R, S]
  let T (i : Fin 3) : ℝ≥0 := Real.toNNReal (t i - s i)
  have hst (i : Fin 3) : s i ≤ t i := by
    fin_cases i <;> simp [s, t, hRS, (neg_nonpos.mpr hr).trans hr]
  have hend (i : Fin 3) : s i + T i = t i := by
    change s i + ((Real.toNNReal (t i - s i) : ℝ≥0) : ℝ) = t i
    rw [Real.coe_toNNReal _ (sub_nonneg.mpr (hst i))]
    ring
  have hd : Pairwise (fun i j ↦ Disjoint (Ioo (s i) (s i + T i)) (Ioo (s j) (s j + T j))) := by
    simp only [hend]
    have hsep {a b c d : ℝ} (h : b ≤ c) : Disjoint (Ioo a b) (Ioo c d) :=
      Set.disjoint_left.mpr fun x hx hy ↦ (not_lt_of_ge (hx.2.le.trans h) : ¬ c < x) hy.1
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      first | exact (hij rfl).elim
            | exact hsep (show t _ ≤ s _ from le_rfl)
            | exact (hsep (show t _ ≤ s _ from le_rfl)).symm
            | exact hsep ((neg_nonpos.mpr hr).trans hr)
            | exact (hsep ((neg_nonpos.mpr hr).trans hr)).symm
  let X : Fin 3 → C(ℝ, ℝ) → ℂ :=
    ![halfPlane_added_factor (-R) (-S) p.1, (fun B => singleHalfPlaneIntegrand time htime f R (Icc (-R) R) p (K, B)),
      halfPlane_added_factor R S p.2]
  let g (i : Fin 3) : C(Icc (0 : ℝ) (T i : ℝ), ℝ) → ℂ := by
    refine Fin.cases (motive := fun j ↦ C(Icc (0 : ℝ) (T j : ℝ), ℝ) → ℂ) ?_
      (Fin.cases ?_ (Fin.cases ?_ (fun j ↦ Fin.elim0 j))) i
    · exact fun b ↦ Complex.exp (p.1 * -(b (halfPlane_window_coord (-S) (-R) (-R)
        ⟨neg_le_neg hRS, le_rfl⟩)) - (S - R : ℝ) * p.1 ^ 2)
    · exact halfPlane_middle_factor K time htime f R hr p
    · exact fun b ↦ Complex.exp (p.2 * b (halfPlane_window_coord R S S
        ⟨hRS, le_rfl⟩) - (S - R : ℝ) * p.2 ^ 2)
  have hgm (i : Fin 3) : Measurable (g i) := by
    fin_cases i
    · dsimp [g]
      have h := Complex.continuous_ofReal.measurable.comp (ContinuousMap.measurable_eval
        (halfPlane_window_coord (-S) (-R) (-R) ⟨neg_le_neg hRS, le_rfl⟩))
      exact Complex.continuous_exp.measurable.comp
        ((measurable_const.mul h.neg).sub measurable_const)
    · exact halfPlane_middle_measurable K time htime f R hr p
    · dsimp [g]
      have h := Complex.continuous_ofReal.measurable.comp
        (ContinuousMap.measurable_eval (halfPlane_window_coord R S S ⟨hRS, le_rfl⟩))
      exact Complex.continuous_exp.measurable.comp
        ((measurable_const.mul h).sub measurable_const)
  have hX (i : Fin 3) : (g i ∘ Brownian.window (s i) (T i)) =ᵐ[μ] X i := by
    filter_upwards [hW.1] with B hB
    fin_cases i
    · change Complex.exp (p.1 * -(Brownian.window (-S) (Real.toNNReal (-R - -S)) B
          (halfPlane_window_coord (-S) (-R) (-R) ⟨neg_le_neg hRS, le_rfl⟩)) -
          (S - R : ℝ) * p.1 ^ 2) = halfPlane_added_factor (-R) (-S) p.1 B
      rw [halfPlane_window_eval (-S) (-R) (-R) _ B, halfPlane_added_factor,
        abs_of_nonpos (by linarith : -S - -R ≤ 0), show -(-S - -R) = S - R by ring]
      push_cast
      rw [neg_sub]
    · change halfPlane_middle_factor K time htime f R hr p (Brownian.window (-R)
          (Real.toNNReal (R - -R)) B) = (fun B => singleHalfPlaneIntegrand time htime f R (Icc (-R) R) p (K, B)) B
      have he (z : Icc (-R) R) := halfPlane_middle_eval_eq hr B hB z z.property
      simp only [halfPlane_middle_factor, he, halfPlane_middle_eval_eq _ _ hB,
        singleHalfPlaneIntegrand, singleForwardMaximum]
    · change Complex.exp (p.2 * Brownian.window R (Real.toNNReal (S - R)) B
          (halfPlane_window_coord R S S ⟨hRS, le_rfl⟩) - (S - R : ℝ) * p.2 ^ 2) =
          halfPlane_added_factor R S p.2 B
      rw [halfPlane_window_eval R S S _ B, halfPlane_added_factor, abs_of_nonneg (sub_nonneg.mpr hRS)]
      push_cast
      rfl
  have hind : iIndepFun X μ :=
    ((Brownian.iIndepFun_windows hW 3 s T hd).comp g hgm).congr hX
  have hm (i : Fin 3) : AEMeasurable (X i) μ :=
    ((hgm i).comp (Brownian.measurable_window _ _)).aemeasurable.congr (hX i)
  have hleft : (∫ B, X 0 B ∂μ) = 1 := halfPlane_endpoint_mean hW (-R) (-S) p.1
  have hright : (∫ B, X 2 B ∂μ) = 1 := halfPlane_endpoint_mean hW R S p.2
  have hmul := IndepFun.integral_mul_eq_mul_integral
    (hind.indepFun_mul_right₀ hm 1 0 2 (by decide) (by decide))
    (hm 1).aestronglyMeasurable ((hm 0).mul (hm 2)).aestronglyMeasurable
  have hext := IndepFun.integral_mul_eq_mul_integral
    (hind.indepFun (show (0 : Fin 3) ≠ 2 by decide))
    (hm 0).aestronglyMeasurable (hm 2).aestronglyMeasurable
  rw [hleft, hright, mul_one] at hext
  calc
    (∫ B, (fun B => singleHalfPlaneIntegrand time htime f R (Icc (-R) R) p (K, B)) B ∂μ) = ∫ B, X 1 B * (X 0 B * X 2 B) ∂μ := by
      change (∫ B, X 1 B ∂μ) = ∫ B, (X 1 * (X 0 * X 2)) B ∂μ
      rw [hmul, hext, mul_one]
    _ = ∫ B, singleHalfPlaneIntegrand time htime f S (Icc (-R) R) p (K, B) ∂μ := by
      apply integral_congr_ae
      filter_upwards with B
      change (fun B => singleHalfPlaneIntegrand time htime f R (Icc (-R) R) p (K, B)) B *
        (halfPlane_added_factor (-R) (-S) p.1 B * halfPlane_added_factor R S p.2 B) = _
      simp only [singleHalfPlaneIntegrand, singleDiagonalIntegrand, halfPlane_added_factor,
        ← Complex.exp_add, singleEndpointExponent, abs_of_nonpos (show -S - -R ≤ 0 by linarith),
        abs_of_nonneg (sub_nonneg.mpr hRS)]
      congr 1
      push_cast
      ring

theorem integral_singleHalfPlane_restricted_radius (μ : FieldLaw) (hμ : criterion_geometry μ)
    (W : ProbabilityMeasure C(ℝ, ℝ)) (hW : isTwoSidedWienerVar2 W) (t : ℝ) (ht : 0 < t)
    (f : FiniteWedge) {R S : ℝ} (hR : 0 ≤ R) (hRS : R ≤ S)
    {p : ℂ × ℂ} (hp : p ∈ singlePositiveHalfPlanes) :
    (∫ w, singleHalfPlaneIntegrand t ht f R (Icc (-R) R) p w ∂singleProductLaw μ W) =
      ∫ w, singleHalfPlaneIntegrand t ht f S (Icc (-R) R) p w ∂singleProductLaw μ W := by
  have hne : (Icc (-R) R).Nonempty := ⟨0, neg_nonpos.mpr hR, hR⟩
  have h₁ := integrable_singleHalfPlaneIntegrand μ hμ W hW t ht f hR hne hp
  have h₂ := integrable_singleHalfPlaneIntegrand μ hμ W hW t ht f (hR.trans hRS) hne hp
  unfold singleProductLaw at *
  rw [integral_prod _ h₁, integral_prod _ h₂]
  exact integral_congr_ae (Eventually.of_forall fun K =>
    halfPlane_path_integral_radius ((isTwoSidedWienerVar2_iff_kp2 W).mp hW) K t ht f hR hRS p)

private theorem halfPlane_integral_restrict_error (μ : FieldLaw) (hμ : criterion_geometry μ)
    (W : ProbabilityMeasure C(ℝ, ℝ)) (hW : isTwoSidedWienerVar2 W) (t : ℝ) (ht : 0 < t)
    (f : FiniteWedge) {r R b d : ℝ} (hr : 0 ≤ r) (hR : 0 ≤ R) (hb : 0 < b) (hd : 0 < d)
    {p : ℂ × ℂ} (hp : p ∈ singlePositiveHalfPlanes) (h₁ : ‖p.1‖ ≤ b) (h₂ : ‖p.2‖ ≤ b) :
    let ν := singleProductLaw μ W
    let U := singleHalfPlaneIntegrand t ht f R univ p
    let V := singleHalfPlaneIntegrand t ht f R (Icc (-r) r) p
    let E := {w | singleForwardMaximum t ht f (Icc (-r) r) w ≠
      singleForwardMaximum t ht f univ w}
    ‖(∫ w, U w ∂ν) - (∫ w, V w ∂ν)‖ ≤
      2 * d * (∫ w, singleHalfPlaneEnvelope t ht f (2 * b) R w ∂ν) +
        2 / d * (ν E).toReal := by
  intro ν U V E
  let : IsProbabilityMeasure ν := by unfold ν singleProductLaw; infer_instance
  let D := singleHalfPlaneEnvelope t ht f (2 * b) R
  let G := E.indicator (fun _ : BrownianField => 2 / d)
  have hE : MeasurableSet E := (measurableSet_eq_fun
    (measurable_singleForwardMaximum_on t ht f (Icc (-r) r))
    (measurable_singleForwardMaximum_on t ht f univ)).compl
  have hne : (Icc (-r) r).Nonempty := ⟨0, neg_nonpos.mpr hr, hr⟩
  have hU := integrable_singleHalfPlaneIntegrand μ hμ W hW t ht f hR univ_nonempty hp
  have hV := integrable_singleHalfPlaneIntegrand μ hμ W hW t ht f hR hne hp
  have hD : Integrable D ν := integrable_singleHalfPlaneEnvelope μ hμ W hW t ht f (by positivity) R
  have hG : Integrable G ν := (integrable_const _).indicator hE
  have hbound : ∀ᵐ w ∂ν, ‖U w - V w‖ ≤ 2 * d * D w + G w := by
    filter_upwards [ae_sq_norm_singleHalfPlaneIntegrand_le μ hμ W hW t ht f hR hb
      univ_nonempty hp h₁ h₂, ae_sq_norm_singleHalfPlaneIntegrand_le μ hμ W hW t ht f hR hb
      hne hp h₁ h₂] with w hu hv
    by_cases hw : w ∈ E
    · have hquad (x : ℝ) : x ≤ d * x ^ 2 + 1 / d := by
        have hs := sq_nonneg (d * x - 1)
        apply (le_of_mul_le_mul_right ?_ hd)
        calc
          x * d ≤ (d * x) ^ 2 + 1 := by nlinarith only [hs]
          _ = (d * x ^ 2 + 1 / d) * d := by rw [add_mul, div_mul_cancel₀ _ hd.ne']; ring
      rw [show G w = 2 / d by exact indicator_of_mem hw _]
      exact (norm_sub_le _ _).trans (by
        linarith only [hquad ‖U w‖, hquad ‖V w‖,
          mul_le_mul_of_nonneg_left hu hd.le, mul_le_mul_of_nonneg_left hv hd.le,
          show 2 / d = 2 * (1 / d) by ring])
    · have he : U w = V w := by
        have h := not_ne_iff.mp hw
        simp only [U, V, singleHalfPlaneIntegrand, h]
      rw [he, sub_self, norm_zero, show G w = 0 by exact indicator_of_notMem hw _]
      have hD₀ : 0 ≤ D w := by unfold D singleHalfPlaneEnvelope; positivity
      positivity
  rw [← integral_sub hU hV]
  refine (norm_integral_le_of_norm_le ((hD.const_mul (2 * d)).add hG) hbound).trans_eq ?_
  simp only [Pi.add_apply]
  rw [integral_add (hD.const_mul (2 * d)) hG, integral_const_mul]
  dsimp only [G]
  rw [integral_indicator hE,
    setIntegral_const, smul_eq_mul, mul_comm (ν.real E)]
  rfl

noncomputable def singleHalfPlaneMean (μ : FieldLaw) (W : ProbabilityMeasure C(ℝ, ℝ))
    (t : ℝ) (ht : 0 < t) (f : FiniteWedge) (R : ℕ) (p : ℂ × ℂ) : ℂ :=
  ∫ w, singleHalfPlaneIntegrand t ht f R univ p w ∂singleProductLaw μ W

theorem singleHalfPlaneMean_dist_succ_le (μ : FieldLaw) (hμ : continuum_criterion μ)
    (W : ProbabilityMeasure C(ℝ, ℝ)) (hW : isTwoSidedWienerVar2 W) (t : ℝ) (ht : 0 < t)
    (f : FiniteWedge) {b : ℝ} (hb : 0 < b) :
    ∃ (N : ℕ) (M : ℝ), 0 < M ∧ ∀ n : ℕ, N ≤ n → ∀ p ∈ singlePositiveHalfPlanes,
      ‖p.1‖ ≤ b → ‖p.2‖ ≤ b →
      dist (singleHalfPlaneMean μ W t ht f n p) (singleHalfPlaneMean μ W t ht f (n + 1) p) ≤
        M * Real.exp (-(n : ℝ)) := by
  obtain ⟨r₀, c, C, _, hc, hC, hloc⟩ := measure_singleForwardMaximum_ne_window μ hμ W hW t ht f
  obtain ⟨A, hA, henv⟩ := integral_singleHalfPlaneEnvelope_le μ hμ.2.2.2.1 W hW t ht f
    (show 0 < 2 * b by positivity)
  let k := 11 * (2 * b) ^ 2
  have hk : 0 ≤ k := by unfold k; positivity
  obtain ⟨N, hN⟩ := exists_nat_ge (max r₀ ((k + 2) / c))
  refine ⟨N, 2 * (2 * A * Real.exp k + 2 * C), by positivity, ?_⟩
  intro n hn p hp h₁ h₂
  let r : ℝ := n
  let d := Real.exp (-(k + 1) * r)
  have hr : 0 ≤ r := Nat.cast_nonneg n
  have hnr : (N : ℝ) ≤ r := Nat.cast_le.mpr hn
  have hloc' := ENNReal.toReal_mono ENNReal.ofReal_ne_top
    (hloc r ((le_max_left _ _).trans (hN.trans hnr)))
  rw [ENNReal.toReal_ofReal (by positivity)] at hloc'
  have hexp : Real.exp ((k + 1) * r - c * r ^ 2) ≤ Real.exp (-r) := by
    apply Real.exp_le_exp.mpr
    have hc' := (div_le_iff₀ hc).mp ((le_max_right _ _).trans (hN.trans hnr))
    nlinarith only [mul_le_mul_of_nonneg_right hc' hr]
  have hcompare (R : ℝ) (hR : r ≤ R) (hR' : R ≤ r + 1) :
      ‖(∫ w, singleHalfPlaneIntegrand t ht f R univ p w ∂singleProductLaw μ W) -
        (∫ w, singleHalfPlaneIntegrand t ht f R (Icc (-r) r) p w ∂singleProductLaw μ W)‖ ≤
          (2 * A * Real.exp k + 2 * C) * Real.exp (-r) := by
    refine (halfPlane_integral_restrict_error μ hμ.2.2.2.1 W hW t ht f hr (hr.trans hR)
      hb (show 0 < d from Real.exp_pos _) hp h₁ h₂).trans ?_
    have henv' : (∫ w, singleHalfPlaneEnvelope t ht f (2 * b) R w ∂singleProductLaw μ W) ≤
        A * Real.exp (k * (r + 1)) :=
      (henv R (hr.trans hR)).trans (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hR' hk)) hA.le)
    refine (add_le_add (mul_le_mul_of_nonneg_left henv' (by positivity))
      (mul_le_mul_of_nonneg_left hloc' (by positivity))).trans ?_
    have hfirst : 2 * d * (A * Real.exp (k * (r + 1))) = (2 * A * Real.exp k) * Real.exp (-r) := by
      unfold d
      calc
        _ = 2 * A * Real.exp (-(k + 1) * r + k * (r + 1)) := by rw [Real.exp_add]; ring
        _ = _ := by
          rw [show -(k + 1) * r + k * (r + 1) = k + -r by ring, Real.exp_add]
          ring
    have hsecond : 2 / d * (C * Real.exp (-c * r ^ 2)) =
        2 * C * Real.exp ((k + 1) * r - c * r ^ 2) := by
      dsimp only [d]
      rw [div_eq_mul_inv, ← Real.exp_neg, sub_eq_add_neg, Real.exp_add]
      rw [show -(-(k + 1) * r) = (k + 1) * r by ring]
      ring_nf
    rw [hfirst, hsecond, add_mul (2 * A * Real.exp k) (2 * C) (Real.exp (-r))]
    exact add_le_add_right (mul_le_mul_of_nonneg_left hexp (by positivity)) _
  have hcancel := integral_singleHalfPlane_restricted_radius μ hμ.2.2.2.1 W hW t ht f
    hr (le_add_of_nonneg_right zero_le_one) hp
  have he₁ := hcompare r le_rfl (le_add_of_nonneg_right zero_le_one)
  have he₂ := hcompare (r + 1) (le_add_of_nonneg_right zero_le_one) le_rfl
  rw [← hcancel] at he₂
  let m := ∫ w, singleHalfPlaneIntegrand t ht f r (Icc (-r) r) p w ∂singleProductLaw μ W
  unfold singleHalfPlaneMean
  rw [Nat.cast_add, Nat.cast_one]
  change dist (∫ w, singleHalfPlaneIntegrand t ht f r univ p w ∂singleProductLaw μ W)
    (∫ w, singleHalfPlaneIntegrand t ht f (r + 1) univ p w ∂singleProductLaw μ W) ≤ _
  refine (dist_triangle _ m _).trans ?_
  rw [dist_comm m, dist_eq_norm, dist_eq_norm]
  linarith only [he₁, he₂]

end FPPFluctuations.Landscape.Single

end
