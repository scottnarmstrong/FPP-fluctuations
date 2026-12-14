module

public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Measure.Continuity
import Mathlib.MeasureTheory.Measure.Real

/-! Arithmetic of real-valued limits in measure for the partition sums. -/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace FPPFluctuations.Landscape.Rank

variable {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {l : Filter ι} {f g : ι → Ω → ℝ} {a b : Ω → ℝ}

theorem rank_tendstoInMeasure_add
    (hf : TendstoInMeasure P f l a) (hg : TendstoInMeasure P g l b) :
    TendstoInMeasure P (fun n w => f n w + g n w) l (fun w => a w + b w) := by
  rw [tendstoInMeasure_iff_norm] at hf hg ⊢
  intro ε hε
  have h := (hf (ε / 2) (by positivity)).add (hg (ε / 2) (by positivity))
  rw [zero_add] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => bot_le) ?_
  intro n
  refine (measure_mono ?_).trans (measure_union_le _ _)
  intro w hw
  change ε ≤ ‖f n w + g n w - (a w + b w)‖ at hw
  by_contra hn
  rw [Set.mem_union, not_or] at hn
  obtain ⟨hl, hr⟩ := hn
  change ¬ ε / 2 ≤ ‖f n w - a w‖ at hl
  change ¬ ε / 2 ≤ ‖g n w - b w‖ at hr
  rw [add_sub_add_comm] at hw
  linarith only [hw, norm_add_le (f n w - a w) (g n w - b w), lt_of_not_ge hl, lt_of_not_ge hr]

theorem rank_tendstoInMeasure_sub
    (hf : TendstoInMeasure P f l a) (hg : TendstoInMeasure P g l b) :
    TendstoInMeasure P (fun n w => f n w - g n w) l (fun w => a w - b w) := by
  have hn : TendstoInMeasure P (fun n w => -g n w) l (fun w => -b w) := by
    rw [tendstoInMeasure_iff_norm] at hg ⊢
    intro ε hε
    convert hg ε hε using 4 with n w
    funext w
    rw [neg_sub_neg, norm_sub_rev]
  simpa only [sub_eq_add_neg] using rank_tendstoInMeasure_add hf hn

theorem rank_tendstoInMeasure_mul_left [IsFiniteMeasure P] {c : Ω → ℝ}
    (hc : AEMeasurable c P) (hf : TendstoInMeasure P f l a) :
    TendstoInMeasure P (fun n w => c w * f n w) l (fun w => c w * a w) := by
  let S (k : ℕ) := {w | (k : ℝ) + 1 < ‖c w‖}
  have hS (k : ℕ) : NullMeasurableSet (S k) P :=
    hc.norm.nullMeasurableSet_preimage measurableSet_Ioi
  have hanti : Antitone S := by
    intro i j hij w hw
    change (i : ℝ) + 1 < ‖c w‖
    exact lt_of_le_of_lt (add_le_add_left (Nat.cast_le.mpr hij) 1) hw
  have hempty : (⋂ k, S k) = ∅ := by
    ext w
    simp only [Set.mem_iInter, Set.mem_empty_iff_false, iff_false]
    obtain ⟨k, hk⟩ := exists_nat_gt ‖c w‖
    intro h
    have hw : (k : ℝ) + 1 < ‖c w‖ := h k
    linarith only [hw, hk]
  have ht := tendsto_measure_iInter_atTop hS hanti ⟨0, measure_ne_top _ _⟩
  rw [hempty, measure_empty] at ht
  have ht' : Tendsto (fun k => P.real (S k)) atTop (𝓝 0) := by
    simpa only [measureReal_def, ENNReal.toReal_zero, Function.comp_def] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp ht
  rw [tendstoInMeasure_iff_measureReal_norm] at hf ⊢
  intro ε hε
  apply tendsto_order.mpr
  refine ⟨fun x hx => Eventually.of_forall fun _ => hx.trans_le measureReal_nonneg, ?_⟩
  intro δ hδ
  obtain ⟨k, hk⟩ := ((tendsto_order.mp ht').2 (δ / 2) (by positivity)).exists
  have hK : 0 < (k : ℝ) + 1 := by positivity
  filter_upwards [(tendsto_order.mp (hf (ε / ((k : ℝ) + 1)) (div_pos hε hK))).2
    (δ / 2) (by positivity)] with n hn
  let D := {w | ε / ((k : ℝ) + 1) ≤ ‖f n w - a w‖}
  refine lt_of_le_of_lt ((measureReal_mono (s₂ := S k ∪ D) ?_ (measure_ne_top _ _)).trans
    (measureReal_union_le _ _)) ?_
  · intro w hw
    by_cases hwS : w ∈ S k
    · exact Or.inl hwS
    · right
      change ε ≤ ‖c w * f n w - c w * a w‖ at hw
      rw [← mul_sub, norm_mul] at hw
      apply (div_le_iff₀ hK).2
      rw [mul_comm ‖f n w - a w‖]
      exact hw.trans
        (mul_le_mul_of_nonneg_right (le_of_not_gt hwS) (norm_nonneg _))
  · change P.real (S k) + P.real D < δ
    linarith only [hk, hn]

end FPPFluctuations.Landscape.Rank
