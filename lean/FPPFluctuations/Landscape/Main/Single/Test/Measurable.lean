module

public import FPPFluctuations.Landscape.Main.Single.Test.Defs
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Topology.Semicontinuity.Basic

/-! Borel measurability of the Brownian test after the forward action (ls:177–180, 252–258). -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology BigOperators

namespace FPPFluctuations.Landscape.Single

open KPZDirectedLandscape

private theorem singleTest_iSup_sub_coe {ι : Type*} (f : ι → EReal) (r : ℝ) :
    (⨆ i, f i) - (r : EReal) = ⨆ i, f i - (r : EReal) := by
  apply le_antisymm
  · apply EReal.sub_le_of_le_add
    exact iSup_le fun i => by
      refine (EReal.sub_le_iff_le_add (.inl (EReal.coe_ne_bot r))
        (.inl (EReal.coe_ne_top r))).mp ?_
      exact le_iSup (fun i => f i - (r : EReal)) i
  · refine iSup_le fun i => ?_
    rw [sub_eq_add_neg, sub_eq_add_neg]
    exact add_le_add_left (le_iSup f i) _

private theorem continuous_singleTest_add_coe {A : Type*} [TopologicalSpace A]
    {f : A → EReal} {g : A → ℝ} (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun p => f p + (g p : EReal)) := by
  rw [continuous_iff_continuousAt]
  intro p
  exact (EReal.continuousAt_add (.inr (EReal.coe_ne_bot _))
    (.inr (EReal.coe_ne_top _))).comp
      (hf.prodMk (continuous_coe_real_ereal.comp hg)).continuousAt

private theorem measurable_singleTest_forwardAction_of_continuous {A : Type*}
    [TopologicalSpace A] [MeasurableSpace A] [OpensMeasurableSpace A]
    (W : ProbabilityMeasure C(ℝ, ℝ)) (lam mu : Set.Ioi (0 : ℝ))
    (K : A → Field) (hK : Continuous K) (s t : ℝ) (hst : s < t)
    (h : A → Barrier) (hh : ∀ x, Continuous (fun p => h p x)) :
    Measurable (fun p => singleTest W lam mu (forwardAction (K p) s t hst (h p))) := by
  let a := (lam : ℝ) + mu
  have ha : 0 ≤ (a : EReal) := EReal.coe_nonneg.mpr (add_pos lam.property mu.property).le
  let value (x y : ℝ) (p : A × C(ℝ, ℝ)) : EReal :=
    h p.1 x + ((fieldAt (K p.1) s t hst x y - outwardPath p.2 lam mu y : ℝ) : EReal)
  have hc (x y : ℝ) : Continuous (value x y) := by
    have hfield : Continuous (fun p : A × C(ℝ, ℝ) => fieldAt (K p.1) s t hst x y) :=
      (continuous_eval_const ⟨(x, s, y, t), hst⟩).comp (hK.comp continuous_fst)
    have hout : Continuous (fun p : A × C(ℝ, ℝ) => outwardPath p.2 lam mu y) := by
      unfold outwardPath
      exact (((continuous_eval_const y).comp continuous_snd).add_const _).add_const _
    exact continuous_singleTest_add_coe ((hh x).comp continuous_fst) (hfield.sub hout)
  have hsup : Measurable (fun p => ⨆ x, ⨆ y, value x y p) :=
    (lowerSemicontinuous_iSup fun x => lowerSemicontinuous_iSup fun y =>
      (hc x y).lowerSemicontinuous).measurable
  have hExp : Measurable (fun r : EReal => EReal.exp ((a : EReal) * r)) :=
    (EReal.exp_monotone.comp fun _ _ hle => mul_le_mul_of_nonneg_left hle ha).measurable
  have hrepr (p : A) (B : C(ℝ, ℝ)) :
      (⨆ y, forwardAction (K p) s t hst (h p) y - (outwardPath B lam mu y : EReal)) =
        ⨆ x, ⨆ y, value x y (p, B) := by
    simp only [forwardAction, singleTest_iSup_sub_coe]
    rw [iSup_comm]
    simp only [value, sub_eq_add_neg, EReal.coe_neg, EReal.coe_add, add_assoc]
  simp only [singleTest, hrepr]
  exact measurable_const.mul ((hExp.comp hsup).lintegral_prod_right')

theorem measurable_singleTest_forwardAction (W : ProbabilityMeasure C(ℝ, ℝ))
    (lam mu : Set.Ioi (0 : ℝ)) (s t : ℝ) (hst : s < t) (h : Barrier) :
    Measurable (fun K => singleTest W lam mu (forwardAction K s t hst h)) :=
  measurable_singleTest_forwardAction_of_continuous W lam mu id continuous_id s t hst
    (fun _ => h) (fun _ => continuous_const)

theorem measurable_singleTest_forwardAction_profile (W : ProbabilityMeasure C(ℝ, ℝ))
    (lam mu : Set.Ioi (0 : ℝ)) (s t : ℝ) (hst : s < t) :
    Measurable (fun p : Field × C(ℝ, ℝ) =>
      singleTest W lam mu (forwardAction p.1 s t hst (fun x => (p.2 x : EReal)))) :=
  measurable_singleTest_forwardAction_of_continuous W lam mu Prod.fst continuous_fst s t hst
    (fun (p : Field × C(ℝ, ℝ)) x => (p.2 x : EReal)) (fun x => continuous_coe_real_ereal.comp
      ((continuous_eval_const x).comp continuous_snd))

end FPPFluctuations.Landscape.Single
