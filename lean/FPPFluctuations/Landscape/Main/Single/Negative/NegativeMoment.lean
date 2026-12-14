module

public import FPPFluctuations.Frozen.Landscape.Defs.ContinuumCriterion
public import FPPFluctuations.Landscape.Main.Single.Backward.Height
import FPPFluctuations.Landscape.Main.Single.Negative.Oscillation
import FPPFluctuations.Landscape.Main.Single.Wiener.Bridge
import KPZDirectedLandscape.Brownian.Fdd.Symmetry
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-! Spatial stationarity and the negative exponential moment of the height change
(ls:285, 291). -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology BigOperators

namespace FPPFluctuations.Landscape.Single

open KPZDirectedLandscape

private theorem single_heightChange_at_shift (t : ℝ) (ht : 0 < t) (x : ℝ)
    (w : BrownianField) :
    heightChange t ht univ 0 0 (Prod.map (shiftField x 0) (Brownian.reanchor x) w) =
      heightChange t ht univ 0 x w := by
  let e := Equiv.Set.univ ℝ
  let v (z : ℝ) : EReal :=
    ((fieldAt w.1 0 t ht x z - w.2 z + w.2 x : ℝ) : EReal)
  have heval (z : ℝ) :
      fieldAt (shiftField x 0 w.1) 0 t ht 0 z = fieldAt w.1 0 t ht x (x + z) := by
    simp [fieldAt, shiftField, add_comm]
  unfold heightChange
  simp only [zero_mul, sub_zero, Prod.map_fst, Prod.map_snd]
  calc
    _ = ⨆ z : (univ : Set ℝ), v (x + (z : ℝ)) := by
      congr 1
      funext z
      rw [heval]
      change (((fieldAt w.1 0 t ht x (x + (z : ℝ)) - (w.2 (x + (z : ℝ)) - w.2 x) +
        (w.2 (x + 0) - w.2 x) : ℝ)) : EReal) = _
      rw [add_zero, sub_self, add_zero]
      congr 1
      ring
    _ = ⨆ z : ℝ, v (x + z) := e.iSup_comp (g := fun z => v (x + z))
    _ = ⨆ z : ℝ, v z := (Equiv.addLeft x).iSup_comp
    _ = ⨆ z : (univ : Set ℝ), v z := e.iSup_comp.symm

private theorem single_map_shift_reanchor (μ : FieldLaw) (hμ : continuum_criterion μ)
    (W : ProbabilityMeasure C(ℝ, ℝ)) (hW : isTwoSidedWienerVar2 W) (x : ℝ) :
    (singleProductLaw μ W).map (Prod.map (shiftField x 0) (Brownian.reanchor x)) =
      singleProductLaw μ W := by
  have hshift : Measurable (shiftField x 0) := (ContinuousMap.continuous_precomp _).measurable
  simp only [singleProductLaw, ← Measure.map_prod_map _ _ hshift (Brownian.measurable_reanchor x),
    hμ.1 x 0, Brownian.map_reanchor ((isTwoSidedWienerVar2_iff_kp2 W).mp hW) x]

private theorem single_integrable_exp_of_nat_tail {Ω : Type*} [MeasurableSpace Ω]
    (ν : Measure Ω) [IsProbabilityMeasure ν] {Z : Ω → ℝ} (hZ : Measurable Z)
    {A : ℝ} (hA : 0 ≤ A)
    (htail : ∀ n : ℕ, ν {w | (n : ℝ) ≤ Z w} ≤
      ENNReal.ofReal (A * Real.exp (-2 * (n : ℝ)))) :
    Integrable (fun w => Real.exp (Z w)) ν := by
  classical
  let E (n : ℕ) : Set Ω := {w | (n : ℝ) ≤ Z w}
  let f (n : ℕ) : Ω → ℝ≥0∞ :=
    (E n).indicator fun _ => ENNReal.ofReal (Real.exp ((n : ℝ) + 1))
  let p (N : ℕ) (w : Ω) : ℝ≥0∞ := 1 + ∑ n ∈ Finset.range N, f n w
  have hE (n : ℕ) : MeasurableSet (E n) := measurableSet_le measurable_const hZ
  have hf (n : ℕ) : Measurable (f n) := measurable_const.indicator (hE n)
  have hp (N : ℕ) : Measurable (p N) :=
    measurable_const.add (Finset.measurable_fun_sum _ fun n _ => hf n)
  have hpmono : Monotone p := by
    intro N M hNM w
    change 1 + ∑ n ∈ Finset.range N, f n w ≤ 1 + ∑ n ∈ Finset.range M, f n w
    exact add_le_add le_rfl (Finset.sum_le_sum_of_subset (Finset.range_subset_range.mpr hNM))
  have hmajor (w : Ω) : ENNReal.ofReal (Real.exp (Z w)) ≤ ⨆ N, p N w := by
    by_cases hw : Z w ≤ 0
    · have h₁ : ENNReal.ofReal (Real.exp (Z w)) ≤ 1 := by
        simpa only [Real.exp_zero, ENNReal.ofReal_one] using
          ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr hw)
      exact h₁.trans ((by simp [p] : (1 : ℝ≥0∞) ≤ p 0 w).trans (le_iSup (fun N => p N w) 0))
    · have hw₀ : 0 ≤ Z w := (lt_of_not_ge hw).le
      let n := ⌊Z w⌋₊
      have hmem : w ∈ E n := Nat.floor_le hw₀
      have hle : ENNReal.ofReal (Real.exp (Z w)) ≤ f n w := by
        dsimp only [f]
        rw [Set.indicator_of_mem hmem]
        exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (Nat.lt_floor_add_one (Z w)).le)
      refine hle.trans (?_ : f n w ≤ ⨆ N, p N w)
      calc
        f n w ≤ ∑ j ∈ Finset.range (n + 1), f j w :=
          Finset.single_le_sum (fun j _ => (zero_le : 0 ≤ f j w))
            (Finset.mem_range.mpr (Nat.lt_succ_self n))
        _ ≤ p (n + 1) w := le_add_of_nonneg_left zero_le
        _ ≤ ⨆ N, p N w := le_iSup (fun N => p N w) (n + 1)
  let q (n : ℕ) := (A * Real.exp 1) * Real.exp (-(n : ℝ))
  have hq (n : ℕ) : 0 ≤ q n := mul_nonneg (mul_nonneg hA (Real.exp_pos _).le) (Real.exp_pos _).le
  have hqsum : Summable q := Real.summable_exp_neg_nat.mul_left _
  have hterm (n : ℕ) : (∫⁻ w, f n w ∂ν) ≤ ENNReal.ofReal (q n) := by
    dsimp only [f]
    rw [lintegral_indicator_const (hE n)]
    refine (mul_le_mul_right (htail n) _).trans ?_
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
    apply ENNReal.ofReal_le_ofReal
    apply le_of_eq
    dsimp only [q]
    calc
      _ = A * Real.exp (((n : ℝ) + 1) + -2 * (n : ℝ)) := by
        rw [Real.exp_add ((n : ℝ) + 1) (-2 * (n : ℝ))]
        ring
      _ = (A * Real.exp 1) * Real.exp (-(n : ℝ)) := by
        rw [show (n : ℝ) + 1 + -2 * (n : ℝ) = 1 + -(n : ℝ) by ring, Real.exp_add, mul_assoc]
  have hpart (N : ℕ) : (∫⁻ w, p N w ∂ν) ≤ 1 + ENNReal.ofReal (∑' n, q n) := by
    change (∫⁻ w, (1 : ℝ≥0∞) + ∑ n ∈ Finset.range N, f n w ∂ν) ≤ _
    rw [lintegral_add_left measurable_const, lintegral_one, measure_univ,
      lintegral_finsetSum _ (fun n _ => hf n)]
    refine add_le_add le_rfl ((Finset.sum_le_sum fun n _ => hterm n).trans ?_)
    rw [← ENNReal.ofReal_sum_of_nonneg (fun n _ => hq n)]
    exact ENNReal.ofReal_le_ofReal (hqsum.sum_le_tsum _ (fun n _ => hq n))
  have hexp : Measurable (fun w => Real.exp (Z w)) := Real.continuous_exp.measurable.comp hZ
  refine ⟨hexp.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal
    (Eventually.of_forall fun w => (Real.exp_pos (Z w)).le)).mpr ?_⟩
  apply lt_of_le_of_lt (lintegral_mono hmajor)
  rw [lintegral_iSup hp hpmono]
  exact (iSup_le hpart).trans_lt (ENNReal.add_lt_top.mpr ⟨ENNReal.one_lt_top, ENNReal.ofReal_lt_top⟩)

/-- The height change has a uniform negative exponential moment over the spatial coordinate. -/
theorem single_heightChange_negative_moment (μ : FieldLaw) (hμ : continuum_criterion μ)
    (W : ProbabilityMeasure C(ℝ, ℝ)) (hW : isTwoSidedWienerVar2 W)
    (t : ℝ) (ht : 0 < t) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ x : ℝ,
      Integrable (fun w => Real.exp (-c * (heightChange t ht univ 0 x w).toReal))
        (singleProductLaw μ W) ∧
      (∫ w, Real.exp (-c * (heightChange t ht univ 0 x w).toReal) ∂singleProductLaw μ W) ≤ C := by
  obtain ⟨U, a, A, _, ha, hA, htail⟩ := measure_single_heightChange_negative μ hμ W hW t ht
  let c := a / 2
  have hc : 0 < c := div_pos ha (by norm_num)
  let ν := singleProductLaw μ W
  let H (w : BrownianField) := -(heightChange t ht univ 0 0 w).toReal
  let Z (w : BrownianField) := c * (H w - U)
  have hH : Measurable H := (measurable_heightChange t ht univ 0 0).ereal_toReal.neg
  have hZ : Measurable Z := (hH.sub_const U).const_mul c
  have hZtail (n : ℕ) : ν {w | (n : ℝ) ≤ Z w} ≤
      ENNReal.ofReal ((A * Real.exp (-a * U)) * Real.exp (-2 * (n : ℝ))) := by
    let u := U + (n : ℝ) / c
    have hu : U ≤ u := le_add_of_nonneg_right (div_nonneg (Nat.cast_nonneg n) hc.le)
    have hset : {w | (n : ℝ) ≤ Z w} = {w | u ≤ H w} := by
      ext w
      change ((n : ℝ) ≤ c * (H w - U)) ↔ U + (n : ℝ) / c ≤ H w
      rw [mul_comm c, ← div_le_iff₀ hc, add_comm, le_sub_iff_add_le]
    have hpow : -a * u = -a * U + -2 * (n : ℝ) := by
      dsimp only [u, c]
      field_simp [ha.ne']
      ring
    rw [hset, mul_assoc, ← Real.exp_add, ← hpow]
    exact htail u hu
  let : IsProbabilityMeasure ν := by
    dsimp only [ν, singleProductLaw]
    infer_instance
  have hscaled := single_integrable_exp_of_nat_tail ν hZ
    (mul_nonneg hA.le (Real.exp_pos _).le) hZtail
  let g (w : BrownianField) := Real.exp (-c * (heightChange t ht univ 0 0 w).toReal)
  have hg : Measurable g :=
    Real.continuous_exp.measurable.comp ((measurable_heightChange t ht univ 0 0).ereal_toReal.const_mul _)
  have hgi : Integrable g ν := by
    have heq : g = fun w => Real.exp (c * U) * Real.exp (Z w) := by
      funext w
      rw [← Real.exp_add]
      apply congrArg Real.exp
      dsimp only [g, Z, H]
      ring
    rw [heq]
    exact hscaled.const_mul _
  let M := ∫ w, g w ∂ν
  refine ⟨c, |M| + 1, hc, by positivity, fun x => ?_⟩
  let S := Prod.map (shiftField x 0) (Brownian.reanchor x)
  have hS : Measurable S :=
    ((ContinuousMap.continuous_precomp _).measurable : Measurable (shiftField x 0)).prodMap
      (Brownian.measurable_reanchor x)
  have hlaw : ν.map S = ν := single_map_shift_reanchor μ hμ W hW x
  have hgm : AEStronglyMeasurable g (ν.map S) := hg.aestronglyMeasurable
  have heq (w : BrownianField) :
      g (S w) = Real.exp (-c * (heightChange t ht univ 0 x w).toReal) := by
    dsimp only [g]
    rw [single_heightChange_at_shift t ht x w]
  simp_rw [← heq]
  constructor
  · have hgi' : Integrable g (ν.map S) := hlaw.symm ▸ hgi
    exact (integrable_map_measure hgm hS.aemeasurable).mp hgi'
  · change (∫ w, g (S w) ∂ν) ≤ |M| + 1
    rw [← integral_map hS.aemeasurable hgm, hlaw]
    exact (le_abs_self M).trans (le_add_of_nonneg_right zero_le_one)

end FPPFluctuations.Landscape.Single

end
