module

public import FPPFluctuations.Landscape.Main.Rank.Finite.GridTest
public import Mathlib.MeasureTheory.Measure.Prod
import KPZDirectedLandscape.Brownian.Tilt.Clipped
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Group.Measure

/-! Lebesgue integration of the height and the endpoint drift change in ls:412–416. -/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace FPPFluctuations.Landscape.Rank

open KPZDirectedLandscape

private theorem lintegral_rank_exp_Iic {c : ℝ} (hc : 0 < c) (a : ℝ) :
    (∫⁻ z in Iic a, ENNReal.ofReal (Real.exp (c * z))) =
      ENNReal.ofReal (1 / c) * ENNReal.ofReal (Real.exp (c * a)) := by
  let f : ℝ → ℝ≥0∞ := (Iic a).indicator (fun z => ENNReal.ofReal (Real.exp (c * z)))
  have hf : Measurable f :=
    (measurable_const.mul measurable_id).exp.ennreal_ofReal.indicator measurableSet_Iic
  have ht := (measurePreserving_add_right (volume : Measure ℝ) a).comp
    (Measure.measurePreserving_neg (volume : Measure ℝ))
  rw [← lintegral_indicator measurableSet_Iic, ← ht.lintegral_comp hf]
  let pdf : ℝ → ℝ≥0∞ :=
    (Ici 0).indicator (fun y => ENNReal.ofReal (c * Real.exp (-c * y)))
  have hpdf : Measurable pdf :=
    (measurable_const.mul (measurable_const.mul measurable_id).exp).ennreal_ofReal.indicator
      measurableSet_Ici
  have hnorm : (∫⁻ y, pdf y) = 1 := by
    have hexp : IntegrableOn (fun y : ℝ => Real.exp (-c * y)) (Ici 0) :=
      Iff.mpr integrableOn_Ici_iff_integrableOn_Ioi (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hc) 0)
    dsimp only [pdf]
    rw [lintegral_indicator measurableSet_Ici,
      ← ofReal_integral_eq_lintegral_ofReal (hexp.const_mul c)
        (Filter.Eventually.of_forall fun _ => mul_nonneg hc.le (Real.exp_nonneg _)),
      integral_const_mul, integral_Ici_eq_integral_Ioi,
      integral_exp_mul_Ioi (neg_lt_zero.mpr hc)]
    simp only [mul_zero, Real.exp_zero, neg_div_neg_eq]
    rw [mul_one_div_cancel hc.ne', ENNReal.ofReal_one]
  let k := (1 / c) * Real.exp (c * a)
  have hk : 0 ≤ k := by dsimp [k]; positivity
  calc
    (∫⁻ y : ℝ, f (-y + a)) =
        ∫⁻ y : ℝ, ENNReal.ofReal k * pdf y := by
      apply lintegral_congr
      intro y
      dsimp only [f]
      by_cases hy : 0 ≤ y
      · have hm : -y + a ∈ Iic a := by
          exact mem_Iic.mpr (by linarith)
        dsimp only [pdf]
        rw [indicator_of_mem hm, indicator_of_mem (mem_Ici.mpr hy), ← ENNReal.ofReal_mul hk]
        congr 1
        dsimp [k]
        rw [show c * (-y + a) = c * a + -(c * y) by ring, Real.exp_add]
        field_simp
      · have hm : -y + a ∉ Iic a := fun h => hy (by linarith [mem_Iic.mp h])
        dsimp only [pdf]
        rw [indicator_of_notMem hm, indicator_of_notMem (fun hy' => hy (mem_Ici.mp hy')), mul_zero]
    _ = _ := by
      rw [lintegral_const_mul _ hpdf, hnorm, mul_one]
      exact ENNReal.ofReal_mul (by positivity)

private def rankHeightHit {J : Finset ℝ} (g : J → ℝ) : Set (ℝ × C(ℝ, ℝ)) :=
  {w | ∃ j : J, w.1 + w.2 j ≤ g j}

private theorem measurableSet_rankHeightHit {J : Finset ℝ} (g : J → ℝ) :
    MeasurableSet (rankHeightHit g) := by
  rw [show rankHeightHit g = ⋃ j : J, {w : ℝ × C(ℝ, ℝ) | w.1 + w.2 j ≤ g j} by
    ext w
    simp [rankHeightHit]]
  exact MeasurableSet.iUnion fun j =>
    measurableSet_le (measurable_fst.add ((ContinuousMap.measurable_eval _).comp measurable_snd))
      measurable_const

private noncomputable def rankHeightIntegrand (c : ℝ) {J : Finset ℝ} (g : J → ℝ)
    (w : ℝ × C(ℝ, ℝ)) : ℝ≥0∞ :=
  (rankHeightHit g).indicator (fun w => ENNReal.ofReal (Real.exp (c * w.1))) w

private theorem measurable_rankHeightIntegrand (c : ℝ) {J : Finset ℝ} (g : J → ℝ) :
    Measurable (rankHeightIntegrand c g) :=
  (measurable_const.mul measurable_fst).exp.ennreal_ofReal.indicator
    (measurableSet_rankHeightHit g)

private theorem lintegral_rankHeightIntegrand {c : ℝ} (hc : 0 < c)
    {J : Finset ℝ} (g : J → ℝ) (B : C(ℝ, ℝ)) :
    (∫⁻ z, rankHeightIntegrand c g (z, B)) =
      ENNReal.ofReal (1 / c) * ⨆ j : J, ENNReal.ofReal (Real.exp (c * (g j - B j))) := by
  classical
  cases isEmpty_or_nonempty J with
  | inl h =>
    let := h
    simp [rankHeightIntegrand, rankHeightHit]
  | inr h =>
    let := h
    obtain ⟨j, _, hj⟩ :=
      Finset.exists_max_image (Finset.univ : Finset J) (fun i => g i - B i) Finset.univ_nonempty
    have hmax (i : J) : g i - B i ≤ g j - B j := hj i (Finset.mem_univ _)
    have hcut (z : ℝ) : (z, B) ∈ rankHeightHit g ↔ z ∈ Iic (g j - B j) :=
      ⟨fun ⟨i, hi⟩ => (le_sub_iff_add_le.mpr hi).trans (hmax i),
        fun hz => ⟨j, le_sub_iff_add_le.mp hz⟩⟩
    have hsup :
        (⨆ i : J, ENNReal.ofReal (Real.exp (c * (g i - B i)))) =
          ENNReal.ofReal (Real.exp (c * (g j - B j))) := by
      refine le_antisymm (iSup_le fun i => ?_) (le_iSup (fun i => ENNReal.ofReal (Real.exp (c * (g i - B i)))) j)
      exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hmax i) hc.le))
    rw [hsup, ← lintegral_rank_exp_Iic hc (g j - B j), ← lintegral_indicator measurableSet_Iic]
    apply lintegral_congr
    intro z
    by_cases hz : z ∈ Iic (g j - B j)
    · rw [rankHeightIntegrand, indicator_of_mem ((hcut z).mpr hz), indicator_of_mem hz]
    · rw [rankHeightIntegrand, indicator_of_notMem (mt (hcut z).mp hz), indicator_of_notMem hz]

private theorem rank_payoff_eq_clipped (lam nu : PositiveParameter) {R : ℝ≥0}
    {x : ℝ} (hx : |x| ≤ R) (v : ℝ) (B : C(ℝ, ℝ)) :
    rankPayoff lam nu v x B =
      ENNReal.ofReal (Real.exp ((lam.1 + nu.1) *
        (v - Brownian.addClippedDrifts R (2 * lam.1) (2 * nu.1) B x))) := by
  have hleft : max 0 (-x) ≤ (R : ℝ) := max_le R.property (neg_le.mp (abs_le.mp hx).1)
  have hright : max 0 x ≤ (R : ℝ) := max_le R.property (abs_le.mp hx).2
  unfold rankPayoff
  change _ = ENNReal.ofReal (Real.exp ((lam.1 + nu.1) *
    (v - (B x + (2 * lam.1 * min (R : ℝ) (max 0 (-x)) +
      2 * nu.1 * min (R : ℝ) (max 0 x))))))
  rw [min_eq_right hleft, min_eq_right hright, max_comm 0 (-x), max_comm 0 x]
  congr 3
  ring

theorem rank_gridTest_eq_lintegral_hit (lam nu : PositiveParameter) (J : Finset ℝ)
    (g : J → ℝ) (R : ℝ≥0) (hJ : ∀ j : J, |(j : ℝ)| ≤ R) :
    rankGridTest lam nu J g =
      ∫⁻ w : ℝ × C(ℝ, ℝ),
        {w : ℝ × C(ℝ, ℝ) | ∃ j : J, w.1 + w.2 j ≤ g j}.indicator
          (fun w => ENNReal.ofReal (Real.exp (lam.1 * (w.1 + w.2 (-(R : ℝ))) +
            nu.1 * (w.1 + w.2 R) - R * (lam.1 ^ 2 + nu.1 ^ 2)))) w
        ∂(volume.prod (Brownian.brownianLaw 2 0 : Measure C(ℝ, ℝ))) := by
  let W : Measure C(ℝ, ℝ) := Brownian.brownianLaw 2 0
  let c := lam.1 + nu.1
  have hc : 0 < c := add_pos lam.property nu.property
  let T := Brownian.addClippedDrifts R (2 * lam.1) (2 * nu.1)
  have hT : Measurable T := Brownian.measurable_addClippedDrifts _ _ _
  let d (B : C(ℝ, ℝ)) :=
    ENNReal.ofReal (Real.exp (lam.1 * B (-(R : ℝ)) + nu.1 * B R -
      R * (lam.1 ^ 2 + nu.1 ^ 2)))
  have hd : Measurable d :=
    (((measurable_const.mul (ContinuousMap.measurable_eval _)).add
      (measurable_const.mul (ContinuousMap.measurable_eval _))).sub
      measurable_const).exp.ennreal_ofReal
  have hmap : W.map T = W.withDensity d := by
    have ht := Brownian.map_addClippedDrifts_eq_withDensity
      (Brownian.is_two_sided_brownian_brownianLaw 2 0) R (2 * lam.1) (2 * nu.1)
    refine ht.trans (congrArg (Measure.withDensity W) (funext fun B => ?_))
    dsimp [d]
    congr 2
    ring
  let H (B : C(ℝ, ℝ)) := ∫⁻ z, rankHeightIntegrand c g (z, B)
  have hH : Measurable H := (measurable_rankHeightIntegrand c g).lintegral_prod_left'
  calc
    rankGridTest lam nu J g = ∫⁻ B, H (T B) ∂W := by
      unfold rankGridTest
      rw [← lintegral_const_mul _ (Measurable.iSup fun j =>
        (show Measurable (rankPayoff lam nu (g j) j) from
          (measurable_const.mul (((measurable_const.sub
            (ContinuousMap.measurable_eval _)).sub measurable_const).sub
            measurable_const)).exp.ennreal_ofReal))]
      apply lintegral_congr
      intro B
      simp only [H, lintegral_rankHeightIntegrand hc, rank_payoff_eq_clipped lam nu (hJ _), T, c]
    _ = ∫⁻ B, H B ∂(W.map T) := (lintegral_map hH hT).symm
    _ = ∫⁻ B, d B * H B ∂W := by
      rw [hmap]
      exact lintegral_withDensity_eq_lintegral_mul _ hd hH
    _ = ∫⁻ w : ℝ × C(ℝ, ℝ), d w.2 * rankHeightIntegrand c g w ∂(volume.prod W) := by
      rw [lintegral_prod_symm' (fun w : ℝ × C(ℝ, ℝ) => d w.2 * rankHeightIntegrand c g w)
        ((hd.comp measurable_snd).mul
        (measurable_rankHeightIntegrand c g))]
      exact lintegral_congr fun B => (lintegral_const_mul _
        ((measurable_rankHeightIntegrand c g).comp (measurable_id.prodMk measurable_const))).symm
    _ = _ := by
      apply lintegral_congr
      intro w
      change _ = (rankHeightHit g).indicator _ w
      by_cases hw : w ∈ rankHeightHit g
      · rw [rankHeightIntegrand, indicator_of_mem hw, indicator_of_mem hw]
        dsimp only [d]
        rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
        congr 2
        dsimp [c]
        ring
      · rw [rankHeightIntegrand, indicator_of_notMem hw, indicator_of_notMem hw, mul_zero]

end FPPFluctuations.Landscape.Rank
