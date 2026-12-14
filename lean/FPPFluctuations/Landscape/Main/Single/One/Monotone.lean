module

public import FPPFluctuations.Landscape.Main.Single.Test.Defs
import FPPFluctuations.Landscape.Main.Single.Graph.Wedges
import FPPFluctuations.Landscape.Main.Single.Test.Measurable
import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Topology.Semicontinuity.Basic

/-! Monotone convergence for the graph exhaustion in landscape.tex, line 384. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology BigOperators

namespace FPPFluctuations.Landscape.Single

open KPZDirectedLandscape

private theorem one_iSup_add_coe {ι : Type*} (v : ι → EReal) (a : ℝ) :
    (⨆ i, v i) + (a : EReal) = ⨆ i, v i + (a : EReal) := by
  let translate : EReal ↪o EReal :=
    OrderEmbedding.ofStrictMono (fun x => x + (a : EReal))
      (fun _ _ h => EReal.add_lt_add_right_coe h a)
  let e := OrderIso.ofSurjective translate (by
    intro x
    exact ⟨x - (a : EReal), EReal.sub_add_cancel⟩)
  exact e.map_iSup v

private theorem one_exp_mul_monotone (a : ℝ) (ha : 0 < a) :
    Monotone (fun r : EReal => EReal.exp ((a : EReal) * r)) :=
  EReal.exp_monotone.comp fun _ _ hle =>
    mul_le_mul_of_nonneg_left hle (EReal.coe_nonneg.mpr ha.le)

private theorem one_exp_mul_iSup (a : ℝ) (ha : 0 < a) (f : ℕ → EReal) :
    EReal.exp ((a : EReal) * (⨆ n, f n)) = ⨆ n, EReal.exp ((a : EReal) * f n) := by
  have hc : Continuous (fun r : EReal => (a : EReal) * r) := by
    refine continuous_iff_continuousAt.mpr fun r => ?_
    have hn : (a : EReal) ≠ 0 := (EReal.coe_pos.mpr ha).ne'
    exact (EReal.continuousAt_mul (p := ((a : EReal), r)) (.inl hn) (.inl hn)
      (.inl (EReal.coe_ne_bot a)) (.inl (EReal.coe_ne_top a))).comp
        (continuous_const.prodMk continuous_id).continuousAt
  exact Monotone.map_iSup_of_continuousAt (EReal.expOrderIso.continuous.comp hc).continuousAt
    (one_exp_mul_monotone a ha) (by simp [EReal.coe_mul_bot_of_pos ha])

private noncomputable def one_testHeight (lam mu : Set.Ioi (0 : ℝ)) (h : Barrier)
    (B : C(ℝ, ℝ)) : EReal :=
  ⨆ x, h x - (outwardPath B lam mu x : EReal)

private theorem one_testHeight_mono (lam mu : Set.Ioi (0 : ℝ)) (B : C(ℝ, ℝ)) :
    Monotone (fun h => one_testHeight lam mu h B) := by
  intro g h hle
  exact iSup_mono fun x => by
    simp only [sub_eq_add_neg]
    exact add_le_add_left (hle x) _

private theorem one_testHeight_measurable (lam mu : Set.Ioi (0 : ℝ)) (h : Barrier) :
    Measurable (one_testHeight lam mu h) := by
  apply LowerSemicontinuous.measurable
  apply lowerSemicontinuous_iSup
  intro x
  apply Continuous.lowerSemicontinuous
  rw [continuous_iff_continuousAt]
  intro B
  have hout : Continuous (fun B : C(ℝ, ℝ) => -(outwardPath B lam mu x)) :=
    (((continuous_eval_const x).add_const _).add_const _).neg
  simp only [sub_eq_add_neg]
  exact (EReal.continuousAt_add (.inr (EReal.coe_ne_bot _))
    (.inr (EReal.coe_ne_top _))).comp
      (continuous_const.prodMk (continuous_coe_real_ereal.comp hout)).continuousAt

private theorem one_singleTest_mono (W : ProbabilityMeasure C(ℝ, ℝ))
    (lam mu : Set.Ioi (0 : ℝ)) :
    Monotone (singleTest W lam mu) := by
  intro g h hle
  unfold singleTest
  exact mul_le_mul_right (lintegral_mono fun B =>
    one_exp_mul_monotone _ (add_pos lam.property mu.property)
      (one_testHeight_mono lam mu B hle)) _

private theorem one_singleTest_iSup (W : ProbabilityMeasure C(ℝ, ℝ))
    (lam mu : Set.Ioi (0 : ℝ)) (g : ℕ → Barrier) (hg : Monotone g) (h : Barrier)
    (hheight : ∀ B, (⨆ n, one_testHeight lam mu (g n) B) = one_testHeight lam mu h B) :
    singleTest W lam mu h = ⨆ n, singleTest W lam mu (g n) := by
  let a := (lam : ℝ) + mu
  have ha : 0 < a := add_pos lam.property mu.property
  let F (n : ℕ) (B : C(ℝ, ℝ)) := EReal.exp ((a : EReal) * one_testHeight lam mu (g n) B)
  have hmeas (n : ℕ) : Measurable (F n) :=
    (one_exp_mul_monotone a ha).measurable.comp (one_testHeight_measurable lam mu (g n))
  have hmono : Monotone F := fun _ _ hmn B =>
    one_exp_mul_monotone a ha (one_testHeight_mono lam mu B (hg hmn))
  have hexp (B : C(ℝ, ℝ)) :
      EReal.exp ((a : EReal) * one_testHeight lam mu h B) = ⨆ n, F n B := by
    rw [← hheight B, one_exp_mul_iSup a ha]
  change (ENNReal.ofReal a)⁻¹ *
    (∫⁻ B, EReal.exp ((a : EReal) * one_testHeight lam mu h B) ∂(W : Measure C(ℝ, ℝ))) =
      ⨆ n, (ENNReal.ofReal a)⁻¹ * ∫⁻ B, F n B ∂(W : Measure C(ℝ, ℝ))
  simp_rw [hexp]
  rw [lintegral_iSup hmeas hmono, ENNReal.mul_iSup]

private theorem one_testHeight_forwardAction (lam mu : Set.Ioi (0 : ℝ)) (h : Barrier)
    (B : C(ℝ, ℝ)) (K : Field) (s t : ℝ) (hst : s < t) :
    one_testHeight lam mu (forwardAction K s t hst h) B =
      ⨆ y : ℝ, ⨆ x : ℝ, h x + ((fieldAt K s t hst x y - outwardPath B lam mu y : ℝ) : EReal) := by
  simp only [one_testHeight, forwardAction, sub_eq_add_neg, ← EReal.coe_neg, one_iSup_add_coe,
    EReal.coe_add, add_assoc]

/-- The same finite wedges exhaust the initial test and the integrated evolved test (ls:384). -/
theorem exists_singleTest_wedge_lintegral_exhaustion (ν : Measure Field)
    (W : ProbabilityMeasure C(ℝ, ℝ)) (lam mu : Set.Ioi (0 : ℝ)) (s t : ℝ) (hst : s < t)
    (h : Barrier) (hh : parabolic_barrier h) :
    ∃ f : ℕ → FiniteWedge,
      singleTest W lam mu h = (⨆ n, singleTest W lam mu (wedgeBarrier (f n))) ∧
      (∫⁻ K, singleTest W lam mu (forwardAction K s t hst h) ∂ν) =
        ⨆ n, ∫⁻ K, singleTest W lam mu (forwardAction K s t hst (wedgeBarrier (f n))) ∂ν := by
  obtain ⟨f, hf, _, hgraph⟩ := exists_wedgeBarrier_graph_exhaustion h hh
  refine ⟨f, one_singleTest_iSup W lam mu _ hf h ?_, ?_⟩
  · intro B
    let g : C(ℝ, ℝ) := ⟨fun x => -(outwardPath B lam mu x), by
      unfold outwardPath
      fun_prop⟩
    simp only [one_testHeight, sub_eq_add_neg, ← EReal.coe_neg]
    exact hgraph g
  · have haction (K : Field) : Monotone (fun g => forwardAction K s t hst g) := by
      intro g₁ g₂ hle y
      exact iSup_mono fun x => add_le_add_left (hle x) _
    have htest (K : Field) : singleTest W lam mu (forwardAction K s t hst h) =
        ⨆ n, singleTest W lam mu (forwardAction K s t hst (wedgeBarrier (f n))) := by
      apply one_singleTest_iSup W lam mu _ ((haction K).comp hf)
      intro B
      simp only [Function.comp_apply, one_testHeight_forwardAction]
      refine iSup_comm.trans (iSup_congr fun y => ?_)
      let g : C(ℝ, ℝ) := ⟨fun x => fieldAt K s t hst x y - outwardPath B lam mu y, by
        unfold fieldAt
        exact (K.continuous.comp (Continuous.subtype_mk (by fun_prop) _)).sub continuous_const⟩
      exact hgraph g
    simp_rw [htest]
    exact lintegral_iSup
      (fun n => measurable_singleTest_forwardAction W lam mu s t hst (wedgeBarrier (f n)))
      (fun _ _ hmn K => one_singleTest_mono W lam mu (haction K (hf hmn)))

end FPPFluctuations.Landscape.Single
