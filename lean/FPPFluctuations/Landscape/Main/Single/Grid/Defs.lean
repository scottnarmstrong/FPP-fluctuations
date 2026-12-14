module

public import FPPFluctuations.Frozen.Landscape.Defs.ContinuumCriterion
public import FPPFluctuations.Landscape.Main.Single.Backward.Height
import Mathlib.MeasureTheory.Order.Lattice

/-! Clipped finite-grid height changes from ls:295. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology BigOperators

namespace FPPFluctuations.Landscape.Single

open KPZDirectedLandscape

/-- The nonempty finite-grid objective with clipping as in ls:295. -/
noncomputable def singleClippedGridMaximum {n : ℕ} (R x : ℝ) (z : Fin (n + 1) → ℝ)
    (t : ℝ) (ht : 0 < t) (w : BrownianField) : ℝ :=
  max (-R ^ 2) (min (R ^ 2) (Finset.univ.sup' Finset.univ_nonempty
    (fun j => fieldAt w.1 0 t ht x (z j) - w.2 (z j) + w.2 x)))

theorem measurable_singleClippedGridMaximum {n : ℕ} (R x : ℝ)
    (z : Fin (n + 1) → ℝ) (t : ℝ) (ht : 0 < t) :
    Measurable (singleClippedGridMaximum R x z t ht) := by
  let value (j : Fin (n + 1)) (w : BrownianField) :=
    fieldAt w.1 0 t ht x (z j) - w.2 (z j) + w.2 x
  have hvalue (j : Fin (n + 1)) : Measurable (value j) := by
    have hfield : Measurable (fun w : BrownianField => fieldAt w.1 0 t ht x (z j)) :=
      (ContinuousMap.measurable_eval _).comp measurable_fst
    have hpath (y : ℝ) : Measurable (fun w : BrownianField => w.2 y) :=
      (ContinuousMap.measurable_eval y).comp measurable_snd
    exact (hfield.sub (hpath (z j))).add (hpath x)
  have hsup := Finset.measurable_sup' Finset.univ_nonempty (fun j _ => hvalue j)
  unfold singleClippedGridMaximum
  simpa only [Finset.sup'_apply, value] using
    (measurable_const.max (measurable_const.min hsup) :
      Measurable (fun w => max (-R ^ 2) (min (R ^ 2)
        ((Finset.univ.sup' Finset.univ_nonempty value) w))))

theorem abs_single_grid_clip_le (R u : ℝ) : |max (-R ^ 2) (min (R ^ 2) u)| ≤ R ^ 2 := by
  apply abs_le.mpr
  exact ⟨le_max_left _ _, max_le (neg_le_self (sq_nonneg R)) (min_le_left _ _)⟩

end FPPFluctuations.Landscape.Single

end
