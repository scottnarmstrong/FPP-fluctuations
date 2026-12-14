module

public import FPPFluctuations.Frozen.Landscape.Defs.LocalIndices
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import FPPFluctuations.Landscape.Main.Rank.Clip.Profile
import Mathlib.Data.Fintype.Order
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.Tactic.Ring

/-! Measurability, order and all-realization coordinate locality of the
clipped grid profile (landscape.tex lines 202–205 and 555–583). -/

public section

namespace FPPFluctuations.Landscape.Rank

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

private theorem gridClip_coord_dist {N : ℕ} (z : Fin N → ℝ)
    {c r x u y : ℝ} (i : LocalIndices z x (c * r))
    (hxu : |x - u| ≤ r) (hyu : |y - u| ≤ r) :
    |y - z i| ≤ (c + 2) * r := by
  have hux : |u - x| ≤ r := by rwa [abs_sub_comm]
  have hxz : |x - z i| ≤ c * r := by rw [abs_sub_comm]; exact i.property
  calc
    |y - z i| ≤ |y - u| + |u - z i| := abs_sub_le _ _ _
    _ ≤ |y - u| + (|u - x| + |x - z i|) := add_le_add le_rfl (abs_sub_le _ _ _)
    _ ≤ r + (r + c * r) := add_le_add hyu (add_le_add hux hxz)
    _ = (c + 2) * r := by ring

/-- Form the clipped finite-grid profile with envelope and coordinate support
valid for every input vector. -/
theorem rank_exists_clipped_gridProfile {N : ℕ} (z : Fin N → ℝ)
    (X Y : Finset ℝ) (L r d c : ℝ) (hL : 0 ≤ L) (_hr : 0 < r) (hd : 0 ≤ d)
    (_hc : 0 ≤ c) (hY : (↑Y : Set ℝ) ⊆ Icc (-(L + 1)) (L + 1))
    (hmesh : ∀ y ∈ Icc (-(L + 1)) (L + 1),
      ∃ u ∈ Y, ∃ v ∈ Y, u ≤ y ∧ y ≤ v ∧ v - u ≤ r)
    (hnear : ∀ y : Y, ∃ x : X, |(x : ℝ) - (y : ℝ)| ≤ r)
    (h : C(ℝ, ℝ))
    (S : ∀ y : Y, ∀ x : {x : X // |(x : ℝ) - (y : ℝ)| ≤ r},
      (LocalIndices z (x.1 : ℝ) (c * r) → ℝ) → ℝ)
    (hS : ∀ y x, Measurable (S y x) ∧ Monotone (S y x)) :
    ∃ G : (Fin N → ℝ) → C(ℝ, ℝ), Measurable G ∧
      (∀ w w', w ≤ w' → ∀ y, G w y ≤ G w' y) ∧
      (∀ w y, |G w y - h y| ≤ d) ∧
      (∀ w y, L + 1 ≤ |y| → G w y = h y) ∧
      (∀ i w w', (∀ j, j ≠ i → w j = w' j) →
        ∀ y, (c + 2) * r < |y - z i| → G w y = G w' y) ∧
      (∀ w (y : Y),
        G w y = h y + max 0 (min 1 (L + 1 - |(y : ℝ)|)) *
          max (-d) (min d ((⨆ x : {x : X // |(x : ℝ) - (y : ℝ)| ≤ r},
            h x.1 + S y x (fun i => w i)) - h y))) ∧
      ∀ w (u v : Y), (u : ℝ) < v → (Disjoint (↑Y : Set ℝ) (Ioo (u : ℝ) v)) →
        ∀ y ∈ Icc (u : ℝ) v,
          G w y - h y = max 0 (min 1 (L + 1 - |y|)) *
            ((1 - (y - u) / (v - u)) *
                max (-d) (min d ((⨆ x : {x : X // |(x : ℝ) - (u : ℝ)| ≤ r},
                  h x.1 + S u x (fun i => w i)) - h u)) +
              ((y - u) / (v - u)) *
                max (-d) (min d ((⨆ x : {x : X // |(x : ℝ) - (v : ℝ)| ≤ r},
                  h x.1 + S v x (fun i => w i)) - h v))) := by
  classical
  let f := rankClippedNode d h S
  let G (w : Fin N → ℝ) := rankGridProfile hL hY hmesh h (f w)
  have hmeas (u : Y) : Measurable (fun w : Fin N → ℝ ↦ f w u) := by
    have hm (x : {x : X // |(x : ℝ) - (u : ℝ)| ≤ r}) :
        Measurable (fun w : Fin N → ℝ ↦ h x.1 + S u x (fun j => w j)) :=
      measurable_const.add ((hS u x).1.comp
        (measurable_pi_iff.mpr fun j ↦ measurable_pi_apply (j : Fin N)))
    have hs : Measurable (fun w : Fin N → ℝ ↦
        ⨆ x : {x : X // |(x : ℝ) - (u : ℝ)| ≤ r},
          h x.1 + S u x (fun j => w j)) :=
      Measurable.iSup hm
    exact measurable_const.max (measurable_const.min (hs.sub_const (h u)))
  have hmono (u : Y) {w w' : Fin N → ℝ} (hw : w ≤ w') : f w u ≤ f w' u := by
    obtain ⟨x, hx⟩ := hnear u
    let : Nonempty {x : X // |(x : ℝ) - (u : ℝ)| ≤ r} := ⟨⟨x, hx⟩⟩
    unfold f rankClippedNode
    refine max_le_max le_rfl (min_le_min le_rfl (sub_le_sub_right ?_ _))
    apply ciSup_le
    intro x
    calc
      h x.1 + S u x (fun j ↦ w j) ≤ h x.1 + S u x (fun j ↦ w' j) :=
        add_le_add le_rfl ((hS u x).2 (fun j ↦ hw j))
      _ ≤ ⨆ k : {k : X // |(k : ℝ) - (u : ℝ)| ≤ r},
          h k.1 + S u k (fun j ↦ w' j) :=
        Finite.le_ciSup (fun k ↦ h k.1 + S u k (fun j ↦ w' j)) x
  have hlocal (i : Fin N) (w w' : Fin N → ℝ)
      (hw : ∀ j, j ≠ i → w j = w' j) {y : ℝ} (hy : (c + 2) * r < |y - z i|)
      (u : Y) (hu : |y - (u : ℝ)| ≤ r) : f w u = f w' u := by
    have heq (x : {x : X // |(x : ℝ) - (u : ℝ)| ≤ r}) :
        (fun j : LocalIndices z (x.1 : ℝ) (c * r) ↦ w j) =
          (fun j : LocalIndices z (x.1 : ℝ) (c * r) ↦ w' j) := by
      funext j
      refine hw j ?_
      intro hji
      have hdist := gridClip_coord_dist z j x.property hu
      exact (not_le_of_gt hy) (hji ▸ hdist)
    unfold f rankClippedNode
    simp only [heq]
  refine ⟨G, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply ContinuousMap.measurable_iff_eval.mpr
    intro y
    rcases le_or_gt (L + 1) |y| with hy | hy
    · have heq : (fun w ↦ G w y) = fun _ ↦ h y := funext fun w ↦
        rank_gridProfile_eq_outside hL hY hmesh h (f w) hy
      rw [heq]
      exact measurable_const
    · obtain ⟨u, v, t, _, _, _, _, heq⟩ :=
        rank_gridProfile_eq_weights hL hY hmesh (rank_grid_mem_Icc_of_abs_lt hy)
      simp only [G, heq]
      exact measurable_const.add (measurable_const.mul
        ((measurable_const.mul (hmeas u)).add (measurable_const.mul (hmeas v))))
  · intro w w' hw y
    rcases le_or_gt (L + 1) |y| with hy | hy
    · simp only [G, rank_gridProfile_eq_outside hL hY hmesh h _ hy, le_rfl]
    · obtain ⟨u, v, t, _, _, ht0, ht1, heq⟩ :=
        rank_gridProfile_eq_weights hL hY hmesh (rank_grid_mem_Icc_of_abs_lt hy)
      simp only [G, heq]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
        (add_le_add (mul_le_mul_of_nonneg_left (hmono u hw) (sub_nonneg.mpr ht1))
          (mul_le_mul_of_nonneg_left (hmono v hw) ht0)) (rank_gridTaper_nonneg L y))
  · intro w y
    exact rank_gridProfile_abs_sub_le hL hY hmesh hd h (f w)
      (fun u ↦ abs_le.mpr (rank_clippedNode_bounds hd h S w u)) y
  · intro w y hy
    exact rank_gridProfile_eq_outside hL hY hmesh h (f w) hy
  · intro i w w' hw y hy
    rcases le_or_gt (L + 1) |y| with hout | hin
    · simp only [G, rank_gridProfile_eq_outside hL hY hmesh h _ hout]
    · obtain ⟨u, v, t, hu, hv, _, _, heq⟩ :=
        rank_gridProfile_eq_weights hL hY hmesh (rank_grid_mem_Icc_of_abs_lt hin)
      simp only [G, heq, hlocal i w w' hw hy u hu, hlocal i w w' hw hy v hv]
  · intro w y
    exact rank_gridProfile_eq_at_node hL hY hmesh h (f w) y
  · intro w u v _ hgap y hy
    exact rank_gridProfile_sub_eq_on_gap hL hY hmesh h (f w) hgap hy

end FPPFluctuations.Landscape.Rank

end
