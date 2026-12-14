module

public import FPPFluctuations.Landscape.Main.Single.Gaps.UnusedInterval
public import FPPFluctuations.Frozen.Landscape.Defs.ContinuumCriterion
import FPPFluctuations.Landscape.Main.Single.Backward.Center
import FPPFluctuations.Landscape.Main.Single.Stabilize.Compare
import FPPFluctuations.Landscape.Main.Single.Grid.Mesh

/-! Exponential integrability and fixed-degree moment bounds for the gap expansion. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology BigOperators

namespace FPPFluctuations.Landscape.Single

open KPZDirectedLandscape

/-- Write the real height changes as a function of the site. -/
noncomputable def singleGapHeight (t : ℝ) (ht : 0 < t) (w : BrownianField) (x : ℝ) : ℝ :=
  (heightChange t ht univ 0 x w).toReal

theorem measurable_singleGapHeight (t : ℝ) (ht : 0 < t) (x : ℝ) :
    Measurable (fun w => singleGapHeight t ht w x) :=
  (measurable_heightChange t ht univ 0 x).ereal_toReal

/-- The Brownian part of every readout can be reconstructed from increments. -/
theorem single_gap_backward_identity (μ : FieldLaw) (W : ProbabilityMeasure C(ℝ, ℝ))
    (hW : isTwoSidedWienerVar2 W) (t : ℝ) (ht : 0 < t) (Y : BrownianField → C(ℝ, ℝ))
    (hY : ∀ᵐ w ∂singleProductLaw μ W, ∀ x : ℝ,
      IsGLB (range fun z : ℝ => w.2 z - fieldAt w.1 0 t ht x z)
        (Y w x - (heightChange t ht univ 0 0 w).toReal)) :
    ∀ᵐ w ∂singleProductLaw μ W, ∀ x : ℝ,
      Y w x = w.2 x - w.2 0 - (singleGapHeight t ht w x - singleGapHeight t ht w 0) := by
  filter_upwards [hY, ae_single_path_zero μ W hW] with w hw h0 x
  have hh : is_backward_value w.1 w.2 t ht 0 x
      (Y w x - singleGapHeight t ht w 0) := by
    simpa [is_backward_value, singleGapHeight] using hw x
  have he := congrArg EReal.toReal (heightChange_eq_of_backward_value t ht 0 x _ w hh)
  simp only [EReal.toReal_coe, zero_mul, add_zero] at he
  change singleGapHeight t ht w x = _ at he
  rw [h0, sub_zero, he]
  ring

/-- Integrability of the exponential of a finite sum of absolute values. -/
theorem single_gap_exp_sum {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [Nonempty ι]
    (P : Measure Ω) (X : ι → Ω → ℝ) (hX : ∀ i, Measurable (X i))
    {c : ℝ} (hc : 0 < c)
    (hE : ∀ i, Integrable (fun w => Real.exp (c * |X i w|)) P) :
    Integrable (fun w => Real.exp ((c / Fintype.card ι) * ∑ i, |X i w|)) P := by
  classical
  have hn : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have hm := ((Finset.measurable_sum Finset.univ fun i _ =>
    (continuous_abs.measurable.comp (hX i))).const_mul (c / Fintype.card ι)).exp
  refine (integrable_finsetSum Finset.univ (fun i _ => hE i)).mono' hm.aestronglyMeasurable ?_
  filter_upwards with w
  let F (i : ι) := |X i w|
  obtain ⟨i, hi, he⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty F
  have hsum : ∑ j, F j ≤ (Fintype.card ι : ℝ) * F i := by
    calc
      _ ≤ ∑ _j : ι, F i := Finset.sum_le_sum fun j hj => he ▸ Finset.le_sup' F hj
      _ = _ := by simp
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  calc
    _ ≤ Real.exp (c * F i) := by
      apply Real.exp_le_exp.mpr
      exact (mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq (by field_simp)
    _ ≤ _ := Finset.single_le_sum (fun j _ => (Real.exp_pos (c * F j)).le) hi

/-- A common exponential bound for two summands implies one for their sum. -/
theorem single_gap_exp_add {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Y : Ω → ℝ} {c : ℝ} (hc : 0 < c) (hX : Measurable X) (hY : Measurable Y)
    (hEX : Integrable (fun w => Real.exp (c * |X w|)) P)
    (hEY : Integrable (fun w => Real.exp (c * |Y w|)) P) :
    Integrable (fun w => Real.exp ((c / 2) * |X w + Y w|)) P := by
  have hm := ((continuous_abs.measurable.comp (hX.add hY)).const_mul (c / 2)).exp
  refine (hEX.add hEY).mono' hm.aestronglyMeasurable ?_
  filter_upwards with w
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  rcases le_total |X w| |Y w| with h | h
  · have hb := Real.exp_le_exp.mpr (show c / 2 * |X w + Y w| ≤ c * |Y w| from
      le_trans (mul_le_mul_of_nonneg_left (abs_add_le ..) (by positivity))
        (by nlinarith only [mul_le_mul_of_nonneg_left h hc.le]))
    exact hb.trans (le_add_of_nonneg_left (Real.exp_pos _).le)
  · have hb := Real.exp_le_exp.mpr (show c / 2 * |X w + Y w| ≤ c * |X w| from
      le_trans (mul_le_mul_of_nonneg_left (abs_add_le ..) (by positivity))
        (by nlinarith only [mul_le_mul_of_nonneg_left h hc.le]))
    exact hb.trans (le_add_of_nonneg_right (Real.exp_pos _).le)

theorem single_gap_exp_mono {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} (hX : Measurable X) {a b : ℝ} (hab : a ≤ b)
    (h : Integrable (fun w => Real.exp (b * |X w|)) P) :
    Integrable (fun w => Real.exp (a * |X w|)) P := by
  refine h.mono' ((continuous_abs.measurable.comp hX).const_mul a).exp.aestronglyMeasurable ?_
  exact Eventually.of_forall fun w => by
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hab (abs_nonneg _))

/-- A bound for the exponential at scale c yields an Lⁿ bound proportional to c⁻¹. -/
theorem single_gap_moment_of_exp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} (hX : Measurable X) {n : ℕ} (hn : 0 < n) {c : ℝ} (hc : 0 < c)
    {A : ℝ} (hA : 0 ≤ A) (hE : Integrable (fun w => Real.exp (c * |X w|)) P)
    (hI : (∫ w, Real.exp (c * |X w|) ∂P) ≤ A) :
    MemLp X (n : ℝ≥0∞) P ∧
      eLpNorm X (n : ℝ≥0∞) P ≤ ENNReal.ofReal ((n.factorial * A) ^ (1 / (n : ℝ)) / c) := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  let T (w : Ω) : ℝ := |X w| ^ n
  let K : ℝ := n.factorial / c ^ n
  have hK : 0 ≤ K := by positivity
  have ht (w : Ω) : T w ≤ K * Real.exp (c * |X w|) := by
    have h := Real.pow_div_factorial_le_exp (c * |X w|) (by positivity) n
    rw [mul_pow, div_le_iff₀ (by positivity : 0 < (n.factorial : ℝ))] at h
    dsimp [K, T]
    rw [div_mul_eq_mul_div, le_div_iff₀ (pow_pos hc n), mul_comm (|X w| ^ n)]
    simpa only [mul_comm (Real.exp (c * |X w|))] using h
  have hTint : Integrable T P := (hE.const_mul K).mono'
    ((continuous_abs.measurable.comp hX).pow_const n).aestronglyMeasurable
    (Eventually.of_forall fun w => by rw [Real.norm_of_nonneg (by positivity : 0 ≤ T w)]; exact ht w)
  have hT : (∫ w, T w ∂P) ≤ K * A := by
    refine (integral_mono hTint (hE.const_mul K) ht).trans ?_
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left hI hK
  have hcoe : ENNReal.ofReal (n : ℝ) = (n : ℝ≥0∞) := by simp
  have hi : Integrable (fun w => |X w| ^ (n : ℝ)) P := by
    simpa only [Real.rpow_natCast] using hTint
  refine ⟨?_, ?_⟩
  · apply (integrable_norm_rpow_iff hX.aestronglyMeasurable
      (by exact_mod_cast hn.ne') (ENNReal.natCast_ne_top n)).mp
    simpa only [ENNReal.toReal_natCast, Real.norm_eq_abs] using hi
  · rw [← hcoe, single_grid_eLpNorm_eq_integral hX hn' hi]
    simp only [Real.rpow_natCast]
    have hKA : K * A = n.factorial * A / c ^ n := by dsimp [K]; ring
    rw [ENNReal.ofReal_rpow_of_nonneg (by positivity : 0 ≤ (∫ w, T w ∂P))
      (by positivity : 0 ≤ 1 / (n : ℝ))]
    apply ENNReal.ofReal_le_ofReal
    calc
      _ ≤ (K * A) ^ (1 / (n : ℝ)) := Real.rpow_le_rpow
        (integral_nonneg (fun _ => by positivity)) hT (by positivity)
      _ = _ := by
        rw [hKA, Real.div_rpow (by positivity) (by positivity), ← Real.rpow_natCast c,
          ← Real.rpow_mul hc.le]
        simp [hn'.ne']

theorem measurable_single_gap_eval (t : ℝ) (ht : 0 < t) (f : FiniteWedge)
    (Y : BrownianField → C(ℝ, ℝ)) (hY : Measurable Y) (A : SingleGapReadout) :
    Measurable (fun w => A.eval f (Y w) (singleGapHeight t ht w)) := by
  cases A with
  | height x => exact measurable_singleGapHeight t ht x
  | increment x y =>
    exact ((ContinuousMap.measurable_eval x).comp hY).sub ((ContinuousMap.measurable_eval y).comp hY)
  | central => exact (measurable_single_stabilize_maximum f).comp hY

/-- Uniform fixed-degree norms for the height, the path sites and the wedge maximum. -/
theorem single_gap_base_moments (μ : FieldLaw) (hμ : continuum_criterion μ)
    (W : ProbabilityMeasure C(ℝ, ℝ)) (hW : isTwoSidedWienerVar2 W)
    (t : ℝ) (ht : 0 < t) (f : FiniteWedge) {n : ℕ} (hn : 0 < n)
    (Y : BrownianField → C(ℝ, ℝ)) (hY : Measurable Y)
    (hlaw : (singleProductLaw μ W).map Y = (W : Measure C(ℝ, ℝ))) :
    ∃ K : ℝ, 0 < K ∧ ∀ R ≥ 1,
      (∀ x, MemLp (fun w => singleGapHeight t ht w x) (n : ℝ≥0∞) (singleProductLaw μ W) ∧
        eLpNorm (fun w => singleGapHeight t ht w x) (n : ℝ≥0∞) (singleProductLaw μ W) ≤
          ENNReal.ofReal (K * R)) ∧
      (∀ x, |x| ≤ R →
        MemLp (fun w => Y w x) (n : ℝ≥0∞) (singleProductLaw μ W) ∧
        eLpNorm (fun w => Y w x) (n : ℝ≥0∞) (singleProductLaw μ W) ≤ ENNReal.ofReal (K * R)) ∧
      (MemLp (fun w => centeredWedgeMaximum f (Y w)) (n : ℝ≥0∞) (singleProductLaw μ W) ∧
        eLpNorm (fun w => centeredWedgeMaximum f (Y w)) (n : ℝ≥0∞) (singleProductLaw μ W) ≤
          ENNReal.ofReal (K * R)) := by
  let P := singleProductLaw μ W
  let H : MeasurePreserving Y P (W : Measure C(ℝ, ℝ)) := ⟨hY, hlaw⟩
  obtain ⟨c, A, hc, hA, hD⟩ := single_stabilize_abs_height_moment μ hμ W hW t ht
  have hM := single_stabilize_maximum_exp W hW f
  let AM : ℝ := ∫ B, Real.exp (8 * |centeredWedgeMaximum f B|) ∂(W : Measure C(ℝ, ℝ))
  have hAM : 0 ≤ AM := integral_nonneg (fun _ => (Real.exp_pos _).le)
  let C₁ := (n.factorial * A) ^ (1 / (n : ℝ)) / c
  let C₂ := (n.factorial * (2 * Real.exp 1)) ^ (1 / (n : ℝ))
  let C₃ := (n.factorial * AM) ^ (1 / (n : ℝ)) / 8
  let K := 1 + C₁ + C₂ + C₃
  have hC₁ : 0 ≤ C₁ := by dsimp [C₁]; positivity
  have hC₂ : 0 ≤ C₂ := by dsimp [C₂]; positivity
  have hC₃ : 0 ≤ C₃ := by dsimp [C₃]; positivity
  have hK : 0 < K := by dsimp only [K]; positivity
  refine ⟨K, hK, fun R hR => ⟨?_, ?_, ?_⟩⟩
  · intro x
    have hx := single_gap_moment_of_exp (measurable_singleGapHeight t ht x) hn hc hA.le
      (hD x).1 (hD x).2
    exact ⟨hx.1, hx.2.trans (ENNReal.ofReal_le_ofReal
      ((show C₁ ≤ K by dsimp only [K]; linarith).trans (le_mul_of_one_le_right hK.le hR)))⟩
  · intro x hx
    have hRp : 0 < R := zero_lt_one.trans_le hR
    have hB := single_stabilize_brownian_exp W hW x (1 / R)
    have hB' : (∫ B, Real.exp ((1 / R) * |B x|) ∂(W : Measure C(ℝ, ℝ))) ≤ 2 * Real.exp 1 := by
      refine hB.2.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num))
      calc
        _ ≤ (1 / R) ^ 2 * R := mul_le_mul_of_nonneg_left hx (sq_nonneg _)
        _ = 1 / R := by field_simp
        _ ≤ 1 := (div_le_one hRp).mpr hR
    have hs := single_gap_moment_of_exp (ContinuousMap.measurable_eval x) hn
      (one_div_pos.mpr hRp) (by positivity) hB.1 hB'
    refine ⟨hs.1.comp_measurePreserving H, ?_⟩
    change eLpNorm ((fun B : C(ℝ, ℝ) => B x) ∘ Y) _ P ≤ _
    rw [eLpNorm_comp_measurePreserving (ContinuousMap.measurable_eval x).aestronglyMeasurable H]
    refine hs.2.trans (ENNReal.ofReal_le_ofReal ?_)
    change C₂ / (1 / R) ≤ K * R
    rw [one_div, div_inv_eq_mul]
    exact mul_le_mul_of_nonneg_right (by dsimp only [K]; linarith) hRp.le
  · have hs := single_gap_moment_of_exp (measurable_single_stabilize_maximum f) hn
      (by norm_num) hAM hM le_rfl
    refine ⟨hs.1.comp_measurePreserving H, ?_⟩
    change eLpNorm (centeredWedgeMaximum f ∘ Y) _ P ≤ _
    rw [eLpNorm_comp_measurePreserving (measurable_single_stabilize_maximum f).aestronglyMeasurable H]
    exact hs.2.trans (ENNReal.ofReal_le_ofReal
      ((show C₃ ≤ K by dsimp only [K]; linarith).trans (le_mul_of_one_le_right hK.le hR)))

end FPPFluctuations.Landscape.Single

end
