module

public import FPPFluctuations.Landscape.Main.Rank.Lift.Side
public import FPPFluctuations.Landscape.Prereq.Brownian.Window.Coordinates
import FPPFluctuations.Landscape.Prereq.Brownian.Support.WindowTube

/-! A pinned template gives positive mass to first-window paths that clear the
side barrier and finish above its global upper bound with a margin (ls:473). -/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace FPPFluctuations.Landscape.Rank

open Brownian

private theorem lift_contactPoint_zero (side : ContactSide) (x : ℝ) :
    contactPoint side x 0 = x := by
  cases side <;> simp [contactPoint]

private theorem lift_continuous_contactPoint (side : ContactSide) (x : ℝ) :
    Continuous (contactPoint side x) := by
  cases side
  · exact continuous_const.sub continuous_id
  · exact continuous_const.add continuous_id

private theorem lift_measurable_tube (D : ℝ≥0) (g : C(ℝ, ℝ)) (ε : ℝ) :
    MeasurableSet {f : C(Icc (0 : ℝ) (D : ℝ), ℝ) | ∀ t, |f t - g t| < ε} := by
  let F (f : C(Icc (0 : ℝ) (D : ℝ), ℝ)) : C(Icc (0 : ℝ) (D : ℝ), ℝ) :=
    ⟨fun t => f t - g t, f.continuous.sub (g.continuous.comp continuous_subtype_val)⟩
  have hF : Measurable F := ContinuousMap.measurable_iff_eval.2 fun t =>
    (ContinuousMap.measurable_eval t).sub measurable_const
  have hOpen := ContinuousMap.isOpen_setOfPred_mapsTo
    (isCompact_univ (X := Icc (0 : ℝ) (D : ℝ))) (isOpen_Ioo (a := -ε) (b := ε))
  convert hF hOpen.measurableSet using 1
  ext f
  change (∀ t, |f t - g t| < ε) ↔ MapsTo (F f) univ (Ioo (-ε) ε)
  exact ⟨fun h t _ => abs_lt.mp (h t), fun h t => abs_lt.mpr (h (mem_univ t))⟩

/-- A positive first-window event that clears the barrier and finishes above
`M + 1` when started at `z`. Heights are expressed using pinned increments. -/
theorem rank_lift_exists_tube {W : PathLaw} {m : ℝ} (hW : is_two_sided_brownian 2 m W)
    (side : ContactSide) (M : ℝ) (h : C(ℝ, ℝ)) (x z : ℝ)
    (hz : h x < z) :
    ∃ A : Set C(Icc (0 : ℝ) ((1 : ℝ≥0) : ℝ), ℝ), MeasurableSet A ∧
      0 < (W : Measure C(ℝ, ℝ)) (window 0 1 ⁻¹' A) ∧
      ∀ f ∈ window 0 1 ⁻¹' A,
        (∀ t ∈ Icc (0 : ℝ) 1, h (contactPoint side x t) < z + (f t - f 0)) ∧
        M + 1 < z + (f 1 - f 0) := by
  let ε := (z - h x) / 4
  have hε : 0 < ε := div_pos (sub_pos.mpr hz) (by norm_num)
  let g : C(ℝ, ℝ) :=
    ⟨fun t => max (h (contactPoint side x t) - z + 2 * ε) ((M + 1 - z + 2 * ε) * t),
      (((h.continuous.comp (lift_continuous_contactPoint side x)).sub continuous_const).add
        continuous_const).max (continuous_const.mul continuous_id)⟩
  have hg : g 0 = 0 := by
    change max (h (contactPoint side x 0) - z + 2 * ε) ((M + 1 - z + 2 * ε) * 0) = 0
    rw [lift_contactPoint_zero, mul_zero, max_eq_right]
    dsimp [ε]
    linarith only [hz]
  let A : Set C(Icc (0 : ℝ) ((1 : ℝ≥0) : ℝ), ℝ) := {f | ∀ t, |f t - g t| < ε}
  have hA (f : C(ℝ, ℝ)) :
      f ∈ window 0 1 ⁻¹' A ↔ ∀ t ∈ Icc (0 : ℝ) 1, |f t - f 0 - g t| < ε := by
    change (∀ t : Icc (0 : ℝ) ((1 : ℝ≥0) : ℝ), |f (0 + (t : ℝ)) - f 0 - g t| < ε) ↔ _
    simp only [zero_add, NNReal.coe_one]
    exact ⟨fun ht t ht' => ht ⟨t, ht'⟩, fun ht t => ht t t.property⟩
  refine ⟨A, lift_measurable_tube 1 g ε, ?_, ?_⟩
  · have hp := measure_window_tube_pos hW 0 1 g hg hε
    simp only [zero_add, NNReal.coe_one] at hp
    exact hp.trans_le (measure_mono fun f hf => (hA f).2 hf)
  · intro f hf
    have ht := (hA f).1 hf
    constructor
    · intro t hmem
      have hclose := (abs_lt.mp (ht t hmem)).1
      have hmargin : h (contactPoint side x t) - z + 2 * ε ≤ g t := le_max_left _ _
      linarith only [hclose, hmargin, hε]
    · have hclose := (abs_lt.mp (ht 1 ⟨zero_le_one, le_rfl⟩)).1
      have hmargin : M + 1 - z + 2 * ε ≤ g 1 := by
        change _ ≤ max _ ((M + 1 - z + 2 * ε) * 1)
        rw [mul_one]
        exact le_max_right _ _
      linarith only [hclose, hmargin, hε]

end FPPFluctuations.Landscape.Rank
