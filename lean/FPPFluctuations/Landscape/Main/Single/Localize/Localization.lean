module

public import FPPFluctuations.Frozen.Landscape.Defs.ContinuumCriterion
public import FPPFluctuations.Landscape.Main.Single.Backward.Height
import FPPFluctuations.Landscape.Main.Single.Localize.FarObjective
import FPPFluctuations.Landscape.Main.Single.Negative.NegativeMoment
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-! Gaussian localization of the height change to a closed spatial window (ls:293). -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology BigOperators

namespace FPPFluctuations.Landscape.Single

open KPZDirectedLandscape

private theorem heightChange_eq_closed_window_of_far_le {t x r d : ℝ} (ht : 0 < t)
    (w : BrownianField) {cutoff : EReal}
    (hfar : heightChange t ht {z | r ≤ |z - x|} d x w ≤ cutoff)
    (hfull : cutoff < heightChange t ht univ d x w) :
    heightChange t ht univ d x w = heightChange t ht (Icc (x - r) (x + r)) d x w := by
  let value (z : ℝ) : EReal :=
    (↑(fieldAt w.1 0 t ht x z - w.2 z + w.2 x - d * (z - x) : ℝ) : EReal)
  let window := Icc (x - r) (x + r)
  change (⨆ z : {z : ℝ // r ≤ |z - x|}, value z) ≤ cutoff at hfar
  change cutoff < ⨆ z : (univ : Set ℝ), value z at hfull
  change (⨆ z : (univ : Set ℝ), value z) = ⨆ z : window, value z
  have houtside (z : ℝ) (hz : z ∉ window) : value z ≤ cutoff := by
    have hz' : r ≤ |z - x| := by
      by_contra! h
      obtain ⟨hl, hu⟩ := abs_lt.mp h
      exact hz ⟨by linarith only [hl], by linarith only [hu]⟩
    exact (le_iSup (fun y : {y : ℝ // r ≤ |y - x|} => value y) ⟨z, hz'⟩).trans hfar
  obtain ⟨z, hz⟩ := lt_iSup_iff.mp hfull
  have hzWindow : (z : ℝ) ∈ window := by
    by_contra hn
    exact (not_lt_of_ge (houtside z hn)) hz
  have hcut : cutoff ≤ ⨆ y : window, value y :=
    hz.le.trans (le_iSup (fun y : window => value y) ⟨z, hzWindow⟩)
  apply le_antisymm
  · apply iSup_le
    intro y
    by_cases hy : (y : ℝ) ∈ window
    · exact le_iSup (fun v : window => value v) ⟨y, hy⟩
    · exact (houtside y hy).trans hcut
  · exact iSup_le fun y =>
      le_iSup (fun v : (univ : Set ℝ) => value v) ⟨y, mem_univ _⟩

private theorem measure_single_heightChange_lower_of_moment
    (μ : FieldLaw) (W : ProbabilityMeasure C(ℝ, ℝ)) {t : ℝ} (ht : 0 < t)
    (a A x u : ℝ) (ha : 0 < a)
    (hI : Integrable (fun w => Real.exp (-a * (heightChange t ht univ 0 x w).toReal))
      (singleProductLaw μ W))
    (hbound : (∫ w, Real.exp (-a * (heightChange t ht univ 0 x w).toReal)
      ∂singleProductLaw μ W) ≤ A) :
    singleProductLaw μ W {w | u ≤ -(heightChange t ht univ 0 x w).toReal} ≤
      ENNReal.ofReal (A * Real.exp (-a * u)) := by
  let ν := singleProductLaw μ W
  let f (w : BrownianField) := Real.exp (-a * (heightChange t ht univ 0 x w).toReal)
  let ε := ENNReal.ofReal (Real.exp (a * u))
  have hnonneg : 0 ≤ᵐ[ν] f := Eventually.of_forall fun _ => (Real.exp_pos _).le
  have hmass : (∫⁻ w, ENNReal.ofReal (f w) ∂ν) ≤ ENNReal.ofReal A := by
    rw [← ofReal_integral_eq_lintegral_ofReal hI hnonneg]
    exact ENNReal.ofReal_le_ofReal hbound
  calc
    _ ≤ ν {w | ε ≤ ENNReal.ofReal (f w)} := by
      apply measure_mono
      intro w hw
      change u ≤ -(heightChange t ht univ 0 x w).toReal at hw
      apply ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
      rw [neg_mul]
      exact (mul_le_mul_of_nonneg_left hw ha.le).trans_eq (mul_neg _ _)
    _ ≤ (∫⁻ w, ENNReal.ofReal (f w) ∂ν) / ε :=
      meas_ge_le_lintegral_div (ENNReal.measurable_ofReal.comp_aemeasurable hI.aemeasurable)
        (by positivity) ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal A / ε := ENNReal.div_le_div_right hmass _
    _ = _ := by
      dsimp only [ε]
      rw [← ENNReal.ofReal_div_of_pos (Real.exp_pos _), div_eq_mul_inv,
        ← Real.exp_neg, neg_mul]

/-- At fixed positive time, the height change agrees with its closed-window
restriction outside an event of uniformly Gaussian probability. -/
theorem measure_heightChange_ne_restrict (μ : FieldLaw) (hμ : continuum_criterion μ)
    (W : ProbabilityMeasure C(ℝ, ℝ)) (hW : isTwoSidedWienerVar2 W)
    (t : ℝ) (ht : 0 < t) :
    ∃ r₀ c C : ℝ, 0 < r₀ ∧ 0 < c ∧ 0 < C ∧ ∀ x r : ℝ, r₀ ≤ r →
      singleProductLaw μ W {w |
        heightChange t ht univ 0 x w ≠ heightChange t ht (Icc (x - r) (x + r)) 0 x w}
        ≤ ENNReal.ofReal (C * Real.exp (-c * r ^ 2)) := by
  have hgeom : criterion_geometry μ := hμ.2.2.2.1
  obtain ⟨k, b, B, hk, hb, hB, hfar⟩ := measure_single_far_height_objective μ hgeom W hW t ht 0
  obtain ⟨a, A, ha, hA, hnegative⟩ := single_heightChange_negative_moment μ hμ W hW t ht
  let c := min b (a * k)
  refine ⟨1, c, B + A, zero_lt_one, lt_min hb (mul_pos ha hk), add_pos hB hA, ?_⟩
  intro x r hr
  let ν := singleProductLaw μ W
  let E : Set BrownianField := {w |
    ((-k * r ^ 2 : ℝ) : EReal) < heightChange t ht {z | r ≤ |z - x|} 0 x w}
  let L : Set BrownianField := {w | k * r ^ 2 ≤ -(heightChange t ht univ 0 x w).toReal}
  have hE : ν E ≤ ENNReal.ofReal (B * Real.exp (-b * r ^ 2)) :=
    hfar x r 0 (zero_le_one.trans hr) (by rw [abs_zero])
  obtain ⟨hI, hbound⟩ := hnegative x
  have hL : ν L ≤ ENNReal.ofReal (A * Real.exp (-(a * k) * r ^ 2)) := by
    rw [show -(a * k) * r ^ 2 = -a * (k * r ^ 2) by ring]
    exact measure_single_heightChange_lower_of_moment μ W ht a A x (k * r ^ 2) ha hI hbound
  have hsubset : ∀ᵐ w ∂ν, w ∈ {w |
      heightChange t ht univ 0 x w ≠ heightChange t ht (Icc (x - r) (x + r)) 0 x w} →
      w ∈ E ∪ L := by
    filter_upwards [ae_heightChange_finite μ hgeom W hW t ht] with w hw hne
    by_cases hwE : w ∈ E
    · exact Or.inl hwE
    by_cases hwL : w ∈ L
    · exact Or.inr hwL
    exfalso
    apply hne
    refine heightChange_eq_closed_window_of_far_le ht w (le_of_not_gt hwE) ?_
    obtain ⟨v, hv⟩ := hw 0 x
    change ¬ k * r ^ 2 ≤ -(heightChange t ht univ 0 x w).toReal at hwL
    rw [hv, EReal.toReal_coe] at hwL
    rw [hv]
    exact EReal.coe_lt_coe_iff.mpr (by linarith only [lt_of_not_ge hwL])
  have hexp (p : ℝ) (hp : c ≤ p) : Real.exp (-p * r ^ 2) ≤ Real.exp (-c * r ^ 2) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hp) (sq_nonneg r))
  calc
    _ ≤ ν E + ν L := (measure_mono_ae hsubset).trans (measure_union_le _ _)
    _ ≤ ENNReal.ofReal (B * Real.exp (-b * r ^ 2)) +
        ENNReal.ofReal (A * Real.exp (-(a * k) * r ^ 2)) := add_le_add hE hL
    _ ≤ ENNReal.ofReal ((B + A) * Real.exp (-c * r ^ 2)) := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_mul]
      exact ENNReal.ofReal_le_ofReal (add_le_add
        (mul_le_mul_of_nonneg_left (hexp b (min_le_left _ _)) hB.le)
        (mul_le_mul_of_nonneg_left (hexp (a * k) (min_le_right _ _)) hA.le))

end FPPFluctuations.Landscape.Single

end
