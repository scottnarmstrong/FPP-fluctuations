module

public import FPPFluctuations.Landscape.Main.Lattice.Cut.Estimate
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import FPPFluctuations.Lattice.CorChart.PassageTime
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! The cut error of ls:1025–1033 (eq:cut) for every configuration, at the slope tilt, and its
vanishing in probability after division by the height unit (ls:1059). -/

public section

namespace FPPFluctuations.Landscape.Lattice

open MeasureTheory ProbabilityTheory Filter Set CurvatureVariance FPPLattice FPPCurvature
open scoped ENNReal NNReal Topology

/-- The tilted flat profile of a strip of length `D` at the integer start `i`, read off the
strip costs of any configuration; on the attained locus it is `tiltedStripProfile`. -/
@[expose] noncomputable def km4CbNode (D : ℕ) (q : ℝ) (i : ℤ) (w : Config 1) : ℝ :=
  (⨅ j : ℤ, (stripCost 0 D w i j).toEReal - ((q * ((j : ℝ) - i) : ℝ) : EReal)).toReal

theorem km4_cb_measurable_node (D : ℕ) (q : ℝ) (i : ℤ) : Measurable (km4CbNode D q i) := by
  refine (Measurable.iInf fun j => ?_).ereal_toReal
  simp_rw [sub_eq_add_neg, ← EReal.coe_neg]
  exact ((measurable_corTimeIn _ _ _ : Measurable fun w : Config 1 => stripCost 0 D w i j)
    |>.coe_ereal_ennreal).add_const _

/-- Inserting one cut at the slope tilt raises the flat profile of the combined strip by a
nonnegative amount of mean `O(k^{20/12})` (eq:cut), for every configuration. -/
theorem km4_cb_cut_error (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (hU : UsefulLaw F) (hP : IsIIDWeights P F)
    (g : SmoothSlopeCost) (hg : IsTimeConstant P g.1) (ζ : ProbeExponent) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ k : ℕ+ in atTop,
      ∀ (θ : Slope) (m j : ℕ+), admissibleLayers ζ k (m + j) → ∀ i : ℤ,
        let e := fun w => (oneCutProfile (layerLength k j) (layerLength k m) (slopeTilt g θ) i
          w).toReal - km4CbNode (layerLength k (m + j) : ℕ) (slopeTilt g θ) i w
        Measurable e ∧ (∀ᵐ w ∂P, 0 ≤ e w) ∧ Integrable e P ∧
          ∫ w, e w ∂P ≤ C * (((k : ℕ) : ℝ) ^ 20) ^ ((1 : ℝ) / 12) := by
  obtain ⟨c₀, C, hc₀, hC, hev⟩ := km4_one_cut_bound F P hU hP g hg ζ
  refine ⟨C, hC, hev.mono fun k hk θ m j hmj i => ?_⟩
  have h := hk θ m j hmj (slopeTilt g θ) (by
    rw [sub_self, abs_zero]
    exact mul_nonneg hc₀.le (Real.rpow_nonneg (by positivity) _)) i
  intro e
  obtain ⟨hS, hfull, hnn, hint, hle⟩ := h
  have hlen : (layerLength k j : ℕ) + (layerLength k m : ℕ) = (layerLength k (m + j) : ℕ) := by
    simp only [layerLength, PNat.mk_coe, PNat.add_coe]
    ring
  have he : Measurable e :=
    ((km4_measurable_oneCutProfile _ _ _ i).ereal_toReal).sub (km4_cb_measurable_node _ _ i)
  have hfe : ∀ w : km4OneCutLocus (layerLength k j) (layerLength k m) (slopeTilt g θ) i,
      (oneCutProfile (layerLength k j) (layerLength k m) (slopeTilt g θ) i w.1).toReal -
        flatProfilePath ⟨(layerLength k j : ℕ) + (layerLength k m : ℕ),
          Nat.add_pos_left (layerLength k j).2 _⟩ (slopeTilt g θ) ⟨w.1, w.2.2⟩ i = e w.1 := by
    intro w
    simp only [e, flatProfilePath, ContinuousMap.coe_mk, linInterp_intCast, tiltedStripProfile,
      tiltedStripCost, km4CbNode, PNat.mk_coe, hlen]
  have hval : (P.comap (Subtype.val : km4OneCutLocus (layerLength k j) (layerLength k m)
      (slopeTilt g θ) i → Config 1)).map Subtype.val = P := by
    rw [map_comap_subtype_coe hS, Measure.restrict_eq_self_of_ae_mem hfull]
  simp only [hfe] at hnn hint hle
  refine ⟨he, ?_, ?_, ?_⟩
  · rw [← hval]
    exact (ae_map_iff measurable_subtype_coe.aemeasurable
      (measurableSet_le measurable_const he)).mpr hnn
  · rw [← hval]
    exact (integrable_map_measure he.aestronglyMeasurable
      measurable_subtype_coe.aemeasurable).mpr hint
  · rw [← hval, integral_map measurable_subtype_coe.aemeasurable he.aestronglyMeasurable]
    exact hle

/-- Nonnegative errors of mean `o(b)` give a vanishing difference in probability after division
by `b`. -/
theorem km4_cb_tendstoInMeasure {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {l : ℕ}
    (err : ℕ+ → Fin l → Ω → ℝ) (err₀ : ℕ+ → Ω → ℝ) (b c : ℕ+ → ℝ) (hb : ∀ n, 0 < b n)
    (hc : Tendsto (fun n => c n / b n) atTop (𝓝 0))
    (h : ∀ᶠ n in atTop, (∀ e, (∀ᵐ w ∂P, 0 ≤ err n e w) ∧ Integrable (err n e) P ∧
        ∫ w, err n e w ∂P ≤ c n) ∧
      (∀ᵐ w ∂P, 0 ≤ err₀ n w) ∧ Integrable (err₀ n) P ∧ ∫ w, err₀ n w ∂P ≤ c n) :
    TendstoInMeasure P (fun n w e => (err n e w - err₀ n w) / b n) atTop 0 := by
  apply tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero
  have hlim : Tendsto (fun n => ENNReal.ofReal (l * (2 * (c n / b n)))) atTop (𝓝 0) := by
    simpa only [mul_zero, ENNReal.ofReal_zero] using
      ENNReal.tendsto_ofReal ((hc.const_mul 2).const_mul (l : ℝ))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ => bot_le) ?_
  filter_upwards [h] with n ⟨he, h0nn, h0int, h0le⟩
  let H : Ω → ℝ := fun w => ∑ e, (err n e w + err₀ n w) / b n
  have hHint : Integrable H P :=
    integrable_finsetSum _ fun e _ => ((he e).2.1.add h0int).div_const _
  have hHnn : 0 ≤ᵐ[P] H := by
    filter_upwards [ae_all_iff.mpr fun e => (he e).1, h0nn] with w hw hw0
    exact Finset.sum_nonneg fun e _ => div_nonneg (add_nonneg (hw e) hw0) (hb n).le
  have hmeas : AEStronglyMeasurable (fun w e => (err n e w - err₀ n w) / b n) P :=
    (AEMeasurable.of_eval fun e =>
      ((he e).2.1.aemeasurable.sub h0int.aemeasurable).div_const _).aestronglyMeasurable
  rw [sub_zero, eLpNorm_one_eq_lintegral_enorm hmeas]
  calc
    _ ≤ ∫⁻ w, ENNReal.ofReal (H w) ∂P := by
      refine lintegral_mono_ae ?_
      filter_upwards [ae_all_iff.mpr fun e => (he e).1, h0nn] with w hw hw0
      rw [← ofReal_norm]
      refine ENNReal.ofReal_le_ofReal ((pi_norm_le_iff_of_nonneg
        (Finset.sum_nonneg fun e _ => div_nonneg (add_nonneg (hw e) hw0) (hb n).le)).mpr
        fun e => ?_)
      refine le_trans ?_ (Finset.single_le_sum
        (f := fun e => (err n e w + err₀ n w) / b n)
        (fun e _ => div_nonneg (add_nonneg (hw e) hw0) (hb n).le) (Finset.mem_univ e))
      rw [Real.norm_eq_abs, abs_div, abs_of_pos (hb n)]
      refine div_le_div_of_nonneg_right ?_ (hb n).le
      rw [abs_le]
      constructor <;> linarith [hw e, hw0]
    _ = ENNReal.ofReal (∫ w, H w ∂P) := (ofReal_integral_eq_lintegral_ofReal hHint hHnn).symm
    _ ≤ _ := by
      refine ENNReal.ofReal_le_ofReal ?_
      rw [show (∫ w, H w ∂P) = ∫ w, ∑ e, (err n e w + err₀ n w) / b n ∂P from rfl,
        integral_finsetSum (f := fun e w => (err n e w + err₀ n w) / b n) _
          fun e _ => ((he e).2.1.add h0int).div_const _]
      calc
        _ ≤ ∑ _e : Fin l, 2 * (c n / b n) := by
          refine Finset.sum_le_sum fun e _ => ?_
          rw [integral_div, integral_add (he e).2.1 h0int, ← mul_div_assoc]
          exact div_le_div_of_nonneg_right (by linarith [(he e).2.2]) (hb n).le
        _ = _ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

end FPPFluctuations.Landscape.Lattice
