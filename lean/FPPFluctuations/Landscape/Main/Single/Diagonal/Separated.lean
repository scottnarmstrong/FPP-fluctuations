module

public import FPPFluctuations.Frozen.Landscape.Defs.CriterionGeometry
public import FPPFluctuations.Frozen.Landscape.Defs.LocalIndices
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Algebra.Order.Floor.Semiring

/-! Uniform one-point lower tails and separated diagonal test points for ls:291. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology BigOperators

namespace FPPFluctuations.Landscape.Single

open KPZDirectedLandscape

theorem single_diagonal_point_tail (μ : FieldLaw) (hgeom : criterion_geometry μ)
    (t : ℝ) (ht : 0 < t) :
    ∃ B : ℝ, 0 < B ∧ ∀ x : ℝ,
      (μ : Measure Field) {K | fieldAt K 0 t ht x x < -B} ≤ ENNReal.ofReal (1 / 8) := by
  obtain ⟨⟨c, C, ω, κ, hc, _hC, hω, _hκ, htail⟩, _⟩ := hgeom
  have hpow : Tendsto (fun v : ℝ => -(c * v ^ ω)) atTop atBot :=
    tendsto_neg_atTop_atBot.comp ((tendsto_rpow_atTop hω).const_mul_atTop hc)
  have hlim : Tendsto (fun v : ℝ => C * Real.exp (-(c * v ^ ω))) atTop (𝓝 0) := by
    simpa only [mul_zero, Function.comp_apply] using (Real.tendsto_exp_atBot.comp hpow).const_mul C
  have he : ∀ᶠ v : ℝ in atTop, C * Real.exp (-(c * v ^ ω)) < 1 / 8 :=
    hlim.eventually (gt_mem_nhds (by norm_num))
  obtain ⟨v, hv, hsmall⟩ := ((eventually_ge_atTop (1 : ℝ)).and he).exists
  refine ⟨v * t ^ ((1 : ℝ) / 3), mul_pos (zero_lt_one.trans_le hv)
    (Real.rpow_pos_of_pos ht _), fun x => ?_⟩
  refine (measure_mono ?_).trans ((htail t ht x v hv).2.trans (ENNReal.ofReal_le_ofReal ?_))
  · intro K hK
    exact ⟨x, ⟨le_rfl, le_add_of_nonneg_right (Real.rpow_nonneg ht.le _)⟩, by
      simpa only [mem_ofPred_eq, neg_mul] using hK⟩
  · simpa only [neg_mul] using hsmall.le

/-- Keeping the initial grid point gives the required density even for short intervals. -/
theorem exists_single_diagonal_grid (x u d : ℝ) (hu : 0 ≤ u) (hd : 0 < d) :
    ∃ (n : ℕ) (g : Fin n → ℝ), u / d ≤ (n : ℝ) ∧
      (∀ j, g j ∈ Icc x (x + u)) ∧
      (∀ i j, i ≠ j → d ≤ |g i - g j|) := by
  let m := ⌊u / d⌋₊
  refine ⟨m + 1, fun j => x + (j.val : ℝ) * d, ?_, ?_, ?_⟩
  · exact_mod_cast (Nat.lt_floor_add_one (u / d)).le
  · intro j
    have hj : j.val ≤ m := Nat.lt_succ_iff.mp j.isLt
    have hj' : (j.val : ℝ) ≤ u / d :=
      (Nat.cast_le.mpr hj).trans (Nat.floor_le (div_nonneg hu hd.le))
    exact ⟨le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hd.le),
      add_le_add_right ((le_div_iff₀ hd).mp hj') x⟩
  · intro i j hij
    change d ≤ |x + (i.val : ℝ) * d - (x + (j.val : ℝ) * d)|
    have hgap : (1 : ℝ) ≤ |(i.val : ℝ) - (j.val : ℝ)| := by
      rcases lt_or_gt_of_ne hij with h | h
      · have hz : (i.val : ℝ) + 1 ≤ (j.val : ℝ) := by exact_mod_cast Nat.succ_le_of_lt h
        exact (le_abs.mpr (Or.inr (by linarith)))
      · have hz : (j.val : ℝ) + 1 ≤ (i.val : ℝ) := by exact_mod_cast Nat.succ_le_of_lt h
        exact (le_abs.mpr (Or.inl (by linarith)))
    rw [show x + (i.val : ℝ) * d - (x + (j.val : ℝ) * d) =
      ((i.val : ℝ) - (j.val : ℝ)) * d by ring, abs_mul, abs_of_pos hd]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hgap hd.le

theorem single_diagonal_labels_disjoint {N : ℕ} (z : Fin N → ℝ) {a b R : ℝ}
    (h : 2 * R < |a - b|) :
    Disjoint {i | |z i - a| ≤ R} {i | |z i - b| ≤ R} := by
  refine Set.disjoint_left.mpr fun i ha hb => ?_
  change |z i - a| ≤ R at ha
  change |z i - b| ≤ R at hb
  have htri : |a - b| ≤ |z i - a| + |z i - b| := by
    simpa only [abs_sub_comm a (z i)] using abs_sub_le a (z i) b
  linarith

end FPPFluctuations.Landscape.Single

end
