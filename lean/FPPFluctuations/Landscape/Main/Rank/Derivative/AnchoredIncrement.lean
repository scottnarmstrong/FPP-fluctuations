module

public import FPPFluctuations.Landscape.Main.Rank.Finite.HeightIntegral
import KPZDirectedLandscape.Brownian.Fdd.Symmetry
import Mathlib.MeasureTheory.Group.Measure

/-! The upward increment counts the paths newly hit at the changed site.
Translate the Lebesgue height to that site and reanchor the Brownian increments (ls:423). -/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace FPPFluctuations.Landscape.Rank

open KPZDirectedLandscape.Brownian

private noncomputable abbrev Wiener : Measure C(ℝ, ℝ) := brownianLaw 2 0

private theorem lintegral_rank_reanchor (x : ℝ) {F : ℝ × C(ℝ, ℝ) → ℝ≥0∞}
    (hF : Measurable F) :
    (∫⁻ p, F (p.1 + p.2 x, reanchor x p.2) ∂(volume.prod Wiener)) =
      ∫⁻ p, F p ∂(volume.prod Wiener) := by
  let G (p : ℝ × C(ℝ, ℝ)) := F (p.1 + p.2 x, reanchor x p.2)
  have hG : Measurable G := hF.comp
    ((measurable_fst.add ((ContinuousMap.measurable_eval x).comp measurable_snd)).prodMk
      ((measurable_reanchor x).comp measurable_snd))
  change (∫⁻ p, G p ∂(volume.prod Wiener)) = _
  rw [lintegral_prod_symm' G hG, lintegral_prod_symm' F hF]
  have hmap : Wiener.map (reanchor x) = Wiener :=
    map_reanchor (is_two_sided_brownian_brownianLaw 2 0) x
  calc
    _ = ∫⁻ B, ∫⁻ z, F (z, reanchor x B) ∂volume ∂Wiener := by
      apply lintegral_congr
      intro B
      have hFB : Measurable (fun z : ℝ => F (z, reanchor x B)) :=
        hF.comp (measurable_id.prodMk measurable_const)
      exact (measurePreserving_add_right (volume : Measure ℝ) (B x)).lintegral_comp hFB
    _ = _ := by
      rw [← lintegral_map hF.lintegral_prod_left' (measurable_reanchor x), hmap]

private def rankHitAt {J : Finset ℝ} (g : J → ℝ) : Set (ℝ × C(ℝ, ℝ)) :=
  {p | ∃ j : J, p.1 + p.2 j ≤ g j}

private theorem rank_measurableSet_hitAt {J : Finset ℝ} (g : J → ℝ) :
    MeasurableSet (rankHitAt g) := by
  rw [show rankHitAt g = ⋃ j : J, {p : ℝ × C(ℝ, ℝ) | p.1 + p.2 j ≤ g j} by
    ext p
    simp [rankHitAt]]
  exact MeasurableSet.iUnion fun _ =>
    measurableSet_le
      (measurable_fst.add ((ContinuousMap.measurable_eval _).comp measurable_snd)) measurable_const

/-- Strict survival at every grid site except the anchor, in coordinates centered at the anchor. -/
@[expose] def rankOtherSites {J : Finset ℝ} (g : J → ℝ) (x : J) (z : ℝ) :
    Set C(ℝ, ℝ) :=
  {B | ∀ j : J, j ≠ x → g j < z + B ((j : ℝ) - x)}

/-- The tilted endpoint weight in the reanchored coordinates. -/
@[expose] noncomputable def rankAnchorWeight (lam nu : PositiveParameter) (R x z : ℝ)
    (B : C(ℝ, ℝ)) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (lam.1 * (z + B (-R - x)) + nu.1 * (z + B (R - x)) -
    R * (lam.1 ^ 2 + nu.1 ^ 2)))

private theorem rank_measurable_anchorWeight (lam nu : PositiveParameter) (R x : ℝ) :
    Measurable (fun p : ℝ × C(ℝ, ℝ) => rankAnchorWeight lam nu R x p.1 p.2) := by
  unfold rankAnchorWeight
  exact (((measurable_const.mul
    (measurable_fst.add ((ContinuousMap.measurable_eval _).comp measurable_snd))).add
    (measurable_const.mul
      (measurable_fst.add ((ContinuousMap.measurable_eval _).comp measurable_snd)))).sub_const
        _).exp.ennreal_ofReal

/-- The nonnegative integral for an upward increment, with the height at the changed
site integrated over the interval between the two levels. -/
theorem rank_gridTest_update_tsub_eq_lintegral (lam nu : PositiveParameter) (J : Finset ℝ)
    (g : J → ℝ) (x : J) {a b : ℝ} (hab : a ≤ b) (R : ℝ≥0)
    (hR : ∀ j : J, |(j : ℝ)| ≤ R) :
    rankGridTest lam nu J (Function.update g x b) -
        rankGridTest lam nu J (Function.update g x a) =
      ∫⁻ z in Ioc a b, ∫⁻ B,
        (rankOtherSites g x z).indicator (rankAnchorWeight lam nu R x z) B ∂(brownianLaw 2 0 : Measure C(ℝ, ℝ)) := by
  classical
  let S (c : ℝ) := rankHitAt (Function.update g x c)
  let N (p : ℝ × C(ℝ, ℝ)) := (p.1 + p.2 x, reanchor (x : ℝ) p.2)
  let D (p : ℝ × C(ℝ, ℝ)) := rankAnchorWeight lam nu R (x : ℝ) p.1 p.2
  let E : Set (ℝ × C(ℝ, ℝ)) := {p | p.1 ∈ Ioc a b ∧ p.2 ∈ rankOtherSites g x p.1}
  have hD : Measurable D := rank_measurable_anchorWeight ..
  have hE : MeasurableSet E := by
    have he : E = Prod.fst ⁻¹' Ioc a b ∩
        ⋂ j : J, ⋂ _ : j ≠ x, {p : ℝ × C(ℝ, ℝ) | g j < p.1 + p.2 ((j : ℝ) - x)} := by
      ext p
      simp [E, rankOtherSites]
    rw [he]
    exact (measurable_fst measurableSet_Ioc).inter
      (MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ =>
        measurableSet_lt measurable_const
          (measurable_fst.add ((ContinuousMap.measurable_eval _).comp measurable_snd)))
  have hN : Measurable N :=
    (measurable_fst.add ((ContinuousMap.measurable_eval _).comp measurable_snd)).prodMk
      ((measurable_reanchor _).comp measurable_snd)
  have hread (p : ℝ × C(ℝ, ℝ)) (y : ℝ) :
      (N p).1 + (N p).2 (y - x) = p.1 + p.2 y := by
    change p.1 + p.2 x + (p.2 ((x : ℝ) + (y - x)) - p.2 x) = _
    rw [show (x : ℝ) + (y - x) = y by ring]
    ring
  have htest (c : ℝ) (p : ℝ × C(ℝ, ℝ)) :
      p ∈ S c ↔ (N p).1 ≤ c ∨ ∃ j : J, j ≠ x ∧ p.1 + p.2 j ≤ g j := by
    change (∃ j : J, p.1 + p.2 j ≤ Function.update g x c j) ↔ _
    constructor
    · rintro ⟨j, hj⟩
      by_cases he : j = x
      · subst j
        exact Or.inl (by simpa only [Function.update_self] using hj)
      · exact Or.inr ⟨j, he, by simpa only [Function.update_of_ne he] using hj⟩
    · rintro (hc | ⟨j, hj, h⟩)
      · exact ⟨x, by simpa only [Function.update_self] using hc⟩
      · exact ⟨j, by simpa only [Function.update_of_ne hj] using h⟩
  have hsplit (p : ℝ × C(ℝ, ℝ)) : N p ∈ E ↔ p ∈ S b ∧ p ∉ S a := by
    change ((N p).1 ∈ Ioc a b ∧ ∀ j : J, j ≠ x → g j < (N p).1 + (N p).2 ((j : ℝ) - x)) ↔ _
    simp only [hread, mem_Ioc, htest, not_or, not_le, not_exists, not_and]
    constructor
    · rintro ⟨⟨ha, hb⟩, h⟩
      exact ⟨Or.inl hb, ha, h⟩
    · rintro ⟨hb | ⟨j, hj, h⟩, ha, hs⟩
      · exact ⟨⟨ha, hb⟩, hs⟩
      · exact ((hs j hj).not_ge h).elim
  have hsub : S a ⊆ S b := fun p hp =>
    (htest b p).mpr ((htest a p).mp hp |>.imp (fun h => h.trans hab) id)
  have hrep (c : ℝ) : rankGridTest lam nu J (Function.update g x c) =
      ∫⁻ p, (S c).indicator (D ∘ N) p ∂(volume.prod Wiener) := by
    rw [rank_gridTest_eq_lintegral_hit lam nu J _ R hR]
    apply lintegral_congr
    intro p
    change (S c).indicator _ p = _
    have hw : (D ∘ N) p =
        ENNReal.ofReal (Real.exp (lam.1 * (p.1 + p.2 (-(R : ℝ))) +
          nu.1 * (p.1 + p.2 R) - R * (lam.1 ^ 2 + nu.1 ^ 2))) := by
      simp only [D, Function.comp_apply, rankAnchorWeight, hread]
    by_cases hp : p ∈ S c
    · rw [indicator_of_mem hp, indicator_of_mem hp, hw]
    · rw [indicator_of_notMem hp, indicator_of_notMem hp]
  have hsum (p : ℝ × C(ℝ, ℝ)) :
      (S b).indicator (D ∘ N) p = (S a).indicator (D ∘ N) p + E.indicator D (N p) := by
    by_cases ha : p ∈ S a
    · simp [indicator_of_mem (hsub ha), indicator_of_mem ha, indicator_of_notMem
        (fun h => (hsplit p).mp h |>.2 ha), Function.comp_apply]
    · by_cases hb : p ∈ S b
      · simp [indicator_of_mem hb, indicator_of_notMem ha,
          indicator_of_mem ((hsplit p).mpr ⟨hb, ha⟩), Function.comp_apply]
      · simp [indicator_of_notMem hb, indicator_of_notMem ha,
          indicator_of_notMem (fun h => hb ((hsplit p).mp h).1)]
  have heq : rankGridTest lam nu J (Function.update g x b) =
      rankGridTest lam nu J (Function.update g x a) +
        ∫⁻ p, E.indicator D p ∂(volume.prod Wiener) := by
    rw [hrep b, hrep a, lintegral_congr hsum,
      lintegral_add_left ((hD.comp hN).indicator (rank_measurableSet_hitAt _)),
      lintegral_rank_reanchor _ (hD.indicator hE)]
  rw [heq, ENNReal.add_sub_cancel_left (rank_gridTest_lt_top lam nu J _).ne,
    lintegral_prod _ (hD.indicator hE).aemeasurable, ← lintegral_indicator measurableSet_Ioc]
  apply lintegral_congr
  intro z
  by_cases hz : z ∈ Ioc a b
  · rw [indicator_of_mem hz]
    apply lintegral_congr
    intro B
    by_cases hB : B ∈ rankOtherSites g x z
    · rw [indicator_of_mem (show (z, B) ∈ E from ⟨hz, hB⟩), indicator_of_mem hB]
    · rw [indicator_of_notMem (show (z, B) ∉ E from fun h => hB h.2), indicator_of_notMem hB]
  · rw [indicator_of_notMem hz]
    calc
      _ = ∫⁻ _ : C(ℝ, ℝ), (0 : ℝ≥0∞) ∂Wiener :=
        lintegral_congr fun B => indicator_of_notMem (show (z, B) ∉ E from fun h => hz h.1) _
      _ = 0 := lintegral_zero

end FPPFluctuations.Landscape.Rank
