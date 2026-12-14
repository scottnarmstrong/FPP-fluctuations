module

public import FPPFluctuations.Frozen.Landscape.Defs.ContinuumCriterion
public import FPPFluctuations.Landscape.Main.Single.Backward.Height
import FPPFluctuations.Landscape.Main.Single.Backward.Center
import FPPFluctuations.Landscape.Main.Single.Diagonal.Tail
import FPPFluctuations.Landscape.Main.Single.Wiener.Bridge
import KPZDirectedLandscape.Brownian.Tail.Exponential
import KPZDirectedLandscape.Brownian.Tail.WindowMax

/-! The lower tail of the height change from the coupled Brownian oscillations (ls:291). -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology BigOperators

namespace FPPFluctuations.Landscape.Single

open KPZDirectedLandscape

private theorem single_measure_window_bad (W : ProbabilityMeasure C(ℝ, ℝ))
    (hW : isTwoSidedWienerVar2 W) (u : ℝ) (hu : 0 < u) :
    (W : Measure C(ℝ, ℝ))
      {f | u / 4 ≤ Brownian.windowAbsMax 0 0 ⟨u, hu.le⟩ f} ≤
      ENNReal.ofReal (4 * Real.exp (-(1 / 64 : ℝ) * u)) := by
  let T : ℝ≥0 := ⟨u, hu.le⟩
  have hT : 0 < T := hu
  have hthreshold : 0 < u / 4 := div_pos hu (by norm_num)
  have heq : -(u / 4) ^ 2 / (4 * (T : ℝ)) = -(1 / 64 : ℝ) * u := by
    change -(u / 4) ^ 2 / (4 * u) = _
    field_simp
    ring
  rw [← heq]
  refine (measure_mono ?_).trans
    (Brownian.measure_abs_max_le ((isTwoSidedWienerVar2_iff_kp2 W).mp hW) 0 hT hthreshold)
  intro f hf
  obtain ⟨z, hz, heval⟩ := (Brownian.isGreatest_windowAbsMax 0 0 T f).1
  refine ⟨z, hz, ?_⟩
  change u / 4 ≤ Brownian.windowAbsMax 0 0 T f at hf
  exact heval.ge.trans' hf

private theorem single_window_increment_le (u : ℝ) (hu : 0 ≤ u) (f : C(ℝ, ℝ))
    {z : ℝ} (hz : z ∈ Icc 0 u) :
    |f z - f 0| ≤ Brownian.windowAbsMax 0 0 ⟨u, hu⟩ f := by
  simpa only [zero_add, zero_mul, sub_zero] using
    (Brownian.isGreatest_windowAbsMax 0 0 ⟨u, hu⟩ f).2 (mem_image_of_mem _ hz)

/-- An exponential bound for the lower tail at the origin. -/
theorem measure_single_heightChange_negative (μ : FieldLaw) (hμ : continuum_criterion μ)
    (W : ProbabilityMeasure C(ℝ, ℝ)) (hW : isTwoSidedWienerVar2 W)
    (t : ℝ) (ht : 0 < t) :
    ∃ U a A : ℝ, 0 < U ∧ 0 < a ∧ 0 < A ∧ ∀ u : ℝ, U ≤ u →
      singleProductLaw μ W {w | u ≤ -(heightChange t ht univ 0 0 w).toReal}
        ≤ ENNReal.ofReal (A * Real.exp (-a * u)) := by
  obtain ⟨v₀, b, B, _, hb, hB, hdiag⟩ :=
    measure_single_diagonal_low μ hμ.2.2.2.1 hμ.2.2.2.2.1 t ht
  obtain ⟨Y, hY, hYlaw, hback⟩ := exists_centeredBackwardPath μ hμ.2.2.2.2.2 W hW t ht
  let a := min b (1 / 64 : ℝ)
  refine ⟨max 1 (2 * v₀), a, B + 8, zero_lt_one.trans_le (le_max_left _ _),
    lt_min hb (by norm_num), by linarith only [hB], ?_⟩
  intro u hu
  have hu₁ : 1 ≤ u := (le_max_left _ _).trans hu
  have hu₀ : 0 < u := zero_lt_one.trans_le hu₁
  have hv : 2 * v₀ ≤ u := (le_max_right _ _).trans hu
  let ν := singleProductLaw μ W
  let P : Set C(ℝ, ℝ) := {f | u / 4 ≤ Brownian.windowAbsMax 0 0 ⟨u, hu₀.le⟩ f}
  let E : Set Field := {K | ∀ z ∈ Icc 0 u, fieldAt K 0 t ht z z < -v₀}
  have hP : MeasurableSet P :=
    measurableSet_le measurable_const (Brownian.measurable_windowAbsMax 0 0 ⟨u, hu₀.le⟩)
  have hXlaw : ν.map Prod.snd = (W : Measure C(ℝ, ℝ)) := by simp [ν, singleProductLaw]
  have hX : ν (Prod.snd ⁻¹' P) ≤ ENNReal.ofReal (4 * Real.exp (-(1 / 64 : ℝ) * u)) := by
    rw [← Measure.map_apply measurable_snd hP, hXlaw]
    exact single_measure_window_bad W hW u hu₀
  have hYtail : ν (Y ⁻¹' P) ≤ ENNReal.ofReal (4 * Real.exp (-(1 / 64 : ℝ) * u)) := by
    rw [← Measure.map_apply hY hP, hYlaw]
    exact single_measure_window_bad W hW u hu₀
  have hK : ν (Prod.fst ⁻¹' E) ≤ ENNReal.ofReal (B * Real.exp (-b * u)) := by
    dsimp only [ν, singleProductLaw]
    rw [← Set.prod_univ, Measure.prod_prod, measure_univ, mul_one]
    simpa only [zero_add, E] using hdiag 0 u hu₁
  have hsubset : ∀ᵐ w ∂ν, w ∈ {w | u ≤ -(heightChange t ht univ 0 0 w).toReal} →
      w ∈ (Prod.snd ⁻¹' P ∪ Y ⁻¹' P) ∪ Prod.fst ⁻¹' E := by
    filter_upwards [hback] with w hw hlow
    by_cases hXbad : w.2 ∈ P
    · exact Or.inl (Or.inl hXbad)
    by_cases hYbad : Y w ∈ P
    · exact Or.inl (Or.inr hYbad)
    refine Or.inr fun z hz => ?_
    have hXosc := (single_window_increment_le u hu₀.le w.2 hz).trans_lt (lt_of_not_ge hXbad)
    have hYosc := (single_window_increment_le u hu₀.le (Y w) hz).trans_lt (lt_of_not_ge hYbad)
    obtain ⟨r₀, hr₀, _, hy₀⟩ := hw 0
    obtain ⟨r, _, hglb, hy⟩ := hw z
    have hcompare : fieldAt w.1 0 t ht z z ≤ r := by
      have hh := hglb.1 (mem_range_self z)
      linarith only [hh]
    have hbound : u ≤ -(heightChange t ht univ 0 0 w).toReal := hlow
    rw [hr₀, EReal.toReal_coe] at hy₀ hy hbound
    linarith only [hcompare, hy₀, hy, hbound, hv, (abs_lt.mp hXosc).2, (abs_lt.mp hYosc).1]
  have hsum : ν {w | u ≤ -(heightChange t ht univ 0 0 w).toReal} ≤
      (ENNReal.ofReal (4 * Real.exp (-(1 / 64 : ℝ) * u)) +
        ENNReal.ofReal (4 * Real.exp (-(1 / 64 : ℝ) * u))) +
      ENNReal.ofReal (B * Real.exp (-b * u)) :=
    (measure_mono_ae hsubset).trans ((measure_union_le _ _).trans
      (add_le_add ((measure_union_le _ _).trans (add_le_add hX hYtail)) hK))
  refine hsum.trans ?_
  have hmin (d : ℝ) (hd : a ≤ d) : Real.exp (-d * u) ≤ Real.exp (-a * u) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hd) hu₀.le)
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have h₁ := mul_le_mul_of_nonneg_left (hmin _ (min_le_right _ _)) (by norm_num : (0 : ℝ) ≤ 4)
  have h₂ := mul_le_mul_of_nonneg_left (hmin _ (min_le_left _ _)) hB.le
  linarith only [h₁, h₂]

end FPPFluctuations.Landscape.Single

end
