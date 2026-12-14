module

public import FPPFluctuations.Frozen.Landscape.Defs.CriterionGeometry
public import FPPFluctuations.Landscape.Main.Single.Action.Actions
import FPPFluctuations.Landscape.Main.Single.Profile.Confinement
import Mathlib.Topology.Compactness.LocallyCompact
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Topology.Semicontinuity.Basic

/-! Attainment of the forward action and continuity in positive time and output location
(landscape.tex, line 242). -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology BigOperators

namespace FPPFluctuations.Landscape.Single

open KPZDirectedLandscape

private theorem single_profile_max_on_interval (K : Field) (h : Barrier)
    (husc : UpperSemicontinuous h) (p : Ioi (0 : ℝ) × ℝ)
    (R U x₀ r : ℝ) (hx₀ : x₀ ∈ Icc (-R) R) (hanchor : h x₀ = (r : EReal))
    (hupper : ∀ x : ℝ, h x + (singleProfileKernel K p x : EReal) ≤ (U : EReal))
    (houtside : ∀ x ∉ Icc (-R) R, h x + (singleProfileKernel K p x : EReal) <
      h x₀ + (singleProfileKernel K p x₀ : EReal)) :
    let a := forwardAction K 0 p.1 p.1.property h p.2
    (a.toReal : EReal) = a ∧
      ∃ x ∈ Icc (-R) R, (a.toReal : EReal) = h x + (singleProfileKernel K p x : EReal) := by
  let f (x : ℝ) := h x + (singleProfileKernel K p x : EReal)
  have hc : Continuous (fun x => singleProfileKernel K p x) :=
    (continuous_singleProfileKernel K).comp (continuous_const.prodMk continuous_id)
  have hf : UpperSemicontinuous f :=
    husc.add' (continuous_coe_real_ereal.comp hc).upperSemicontinuous (fun x =>
      EReal.continuousAt_add (Or.inr (EReal.coe_ne_bot _)) (Or.inr (EReal.coe_ne_top _)))
  obtain ⟨x, hx, hmax⟩ := UpperSemicontinuousOn.exists_isMaxOn
    ⟨x₀, hx₀⟩ isCompact_Icc (hf.upperSemicontinuousOn _)
  have hsup : (⨆ z, f z) = f x := by
    refine le_antisymm (iSup_le fun z => ?_) (le_iSup f x)
    by_cases hz : z ∈ Icc (-R) R
    · exact isMaxOn_iff.mp hmax z hz
    · exact (houtside z hz).le.trans (isMaxOn_iff.mp hmax x₀ hx₀)
  have hbot : ⊥ < f x₀ := by
    dsimp only [f]
    rw [hanchor, ← EReal.coe_add]
    exact EReal.bot_lt_coe _
  change (((⨆ z, f z) : EReal).toReal : EReal) = (⨆ z, f z) ∧ _
  have hcoe : (((⨆ z, f z) : EReal).toReal : EReal) = (⨆ z, f z) :=
    EReal.coe_toReal ((iSup_le hupper).trans_lt (EReal.coe_lt_top U)).ne
      (hbot.trans_le (le_iSup f x₀)).ne'
  exact ⟨hcoe, x, hx, hcoe.trans hsup⟩

private theorem eventually_single_profile_kernel_close (K : Field) (p : Ioi (0 : ℝ) × ℝ)
    {I : Set ℝ} (hI : IsCompact I) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ q in 𝓝 p, ∀ x ∈ I, |singleProfileKernel K q x - singleProfileKernel K p x| < ε := by
  apply hI.eventually_forall_of_forall_eventually
  intro x _
  have hc : Continuous (fun z : (Ioi (0 : ℝ) × ℝ) × ℝ =>
      |singleProfileKernel K z.1 z.2 - singleProfileKernel K p z.2|) :=
    ((continuous_singleProfileKernel K).sub ((continuous_singleProfileKernel K).comp
      (continuous_const.prodMk continuous_snd))).abs
  exact hc.continuousAt (gt_mem_nhds (by simpa only [sub_self, abs_zero] using hε))

private theorem single_profile_value_le (K : Field) (h : Barrier)
    (p q : Ioi (0 : ℝ) × ℝ) (a b x ε : ℝ)
    (ha : (a : EReal) = h x + (singleProfileKernel K p x : EReal))
    (hb : (b : EReal) = forwardAction K 0 q.1 q.1.property h q.2)
    (hclose : singleProfileKernel K p x ≤ singleProfileKernel K q x + ε) :
    a ≤ b + ε := by
  apply EReal.coe_le_coe_iff.mp
  rw [ha, EReal.coe_add, hb]
  calc
    _ ≤ h x + ((singleProfileKernel K q x + ε : ℝ) : EReal) :=
      add_le_add_right (EReal.coe_le_coe hclose) _
    _ = (h x + (singleProfileKernel K q x : EReal)) + (ε : EReal) := by
      rw [EReal.coe_add, add_assoc]
    _ ≤ _ := add_le_add_left
      (le_iSup (fun z => h z + (singleProfileKernel K q z : EReal)) x) _

/-- Attainment and joint continuity away from time zero (ls:242). -/
theorem ae_single_forwardAction_continuous (μ : FieldLaw) (hμ : criterion_geometry μ)
    (h : Barrier) (hh : parabolic_barrier h) :
    ∀ᵐ K ∂(μ : Measure Field), ∃ g : C(Set.Ioi (0 : ℝ) × ℝ, ℝ),
      ∀ (q : Set.Ioi (0 : ℝ)) (y : ℝ),
        (g (q, y) : EReal) = forwardAction K 0 q q.property h y ∧
        ∃ x : ℝ, (g (q, y) : EReal) = h x + (fieldAt K 0 q q.property x y : EReal) := by
  obtain ⟨x₀, r, hanchor⟩ := hh.2.1
  filter_upwards [ae_single_profile_window_bounds μ hμ h hh x₀ r hanchor] with K hK
  let value (p : Ioi (0 : ℝ) × ℝ) := (forwardAction K 0 p.1 p.1.property h p.2).toReal
  have hlocal (W : Set (Ioi (0 : ℝ) × ℝ)) (hW : IsCompact W) (hne : W.Nonempty) :
      ∃ R : ℝ, ∀ p ∈ W, (value p : EReal) = forwardAction K 0 p.1 p.1.property h p.2 ∧
        ∃ x ∈ Icc (-R) R, (value p : EReal) = h x + (singleProfileKernel K p x : EReal) := by
    obtain ⟨R, U, hx₀, hbounds⟩ := hK W hW hne
    refine ⟨R, fun p hp => ?_⟩
    exact single_profile_max_on_interval K h hh.1 p R U x₀ r hx₀ hanchor
      (hbounds p hp).1 (hbounds p hp).2
  have hcontinuous : Continuous value := by
    let : LocallyCompactSpace (Ioi (0 : ℝ)) := isOpen_Ioi.locallyCompactSpace
    refine continuous_iff_continuousAt.mpr fun p => ?_
    obtain ⟨W, hW, hnear⟩ := exists_compact_mem_nhds p
    have hp : p ∈ W := mem_of_mem_nhds hnear
    obtain ⟨R, hmax⟩ := hlocal W hW ⟨p, hp⟩
    obtain ⟨hpval, x, hx, hxval⟩ := hmax p hp
    refine Metric.continuousAt_iff'.mpr fun ε hε => ?_
    filter_upwards [hnear, eventually_single_profile_kernel_close K p
      (I := Icc (-R) R) isCompact_Icc (half_pos hε)] with q hq hclose
    obtain ⟨hqval, z, hz, hzval⟩ := hmax q hq
    have hforward : value q ≤ value p + ε / 2 :=
      single_profile_value_le K h q p _ _ z _ hzval hpval
        (sub_le_iff_le_add'.mp (le_of_lt ((abs_lt.mp (hclose z hz)).2)))
    have hbackward : value p ≤ value q + ε / 2 :=
      single_profile_value_le K h p q _ _ x _ hxval hqval
        (by linarith only [(abs_lt.mp (hclose x hx)).1])
    rw [Real.dist_eq]
    exact lt_of_le_of_lt (abs_le.mpr ⟨by linarith only [hbackward],
      by linarith only [hforward]⟩) (half_lt_self hε)
  refine ⟨⟨value, hcontinuous⟩, fun q y => ?_⟩
  let p : Ioi (0 : ℝ) × ℝ := (q, y)
  obtain ⟨_, hmax⟩ := hlocal {p} isCompact_singleton (singleton_nonempty p)
  obtain ⟨hval, x, _, hxval⟩ := hmax p (mem_singleton p)
  exact ⟨hval, x, hxval⟩

end FPPFluctuations.Landscape.Single

end
