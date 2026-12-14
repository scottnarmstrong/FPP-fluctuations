module

public import FPPFluctuations.Frozen.Landscape.Defs.IsTwoSidedWienerVar2
public import FPPFluctuations.Landscape.Main.Single.Test.Defs
public import FPPFluctuations.Landscape.Main.Single.Class.Defs
import FPPFluctuations.Landscape.Main.Single.TestTail.RestrictedContinuity
import Mathlib.Topology.UniformSpace.CompactConvergence

/-! Compact-open continuity of the Brownian test on the parabolic profile classes (ls:245–264). -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology BigOperators

namespace FPPFluctuations.Landscape.Single

open KPZDirectedLandscape

theorem continuousOn_singleTest_of_upper_parabola (W : ProbabilityMeasure C(ℝ, ℝ))
    (hW : isTwoSidedWienerVar2 W) (lam mu : Set.Ioi (0 : ℝ)) (b M : ℝ) (hb : 0 < b) :
    ContinuousOn (fun h : C(ℝ, ℝ) => singleTest W lam mu (fun x => (h x : EReal)))
      {h | ∀ x : ℝ, h x ≤ M - b * x ^ 2} := by
  let S : Set C(ℝ, ℝ) := {h | ∀ x : ℝ, h x ≤ M - b * x ^ 2}
  let toBarrier (h : C(ℝ, ℝ)) : Barrier := fun x => (h x : EReal)
  rw [continuousOn_iff_continuous_domRestrict]
  apply continuous_iff_continuousAt.mpr
  intro g
  change Tendsto (fun h : S => singleTest W lam mu (toBarrier h)) (𝓝 g)
    (𝓝 (singleTest W lam mu (toBarrier g)))
  refine tendsto_singleTest_of_barrier_comparison W hW lam mu _ _ b M hb
    (fun h x => EReal.coe_le_coe (h.property x)) (fun x => EReal.coe_le_coe (g.property x)) ?_
  intro L _ ε hε
  have ht : Tendsto (fun h : S => (h : C(ℝ, ℝ))) (𝓝 g) (𝓝 (g : C(ℝ, ℝ))) :=
    continuous_subtype_val.continuousAt
  have hu := ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mp ht
    (Icc (-L) L) isCompact_Icc
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hu ε hε] with h hh
  intro x hx
  have hdist := hh x hx
  rw [Real.dist_eq, abs_lt] at hdist
  rw [show toBarrier h x = ((h : C(ℝ, ℝ)) x : EReal) by rfl,
    show toBarrier g x = ((g : C(ℝ, ℝ)) x : EReal) by rfl,
    ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff, EReal.coe_le_coe_iff]
  exact ⟨by linarith only [hdist.1], by linarith only [hdist.2]⟩

theorem continuousOn_singleTest_holderClass (W : ProbabilityMeasure C(ℝ, ℝ))
    (hW : isTwoSidedWienerVar2 W) (lam mu : Set.Ioi (0 : ℝ))
    (A : Set.Ici (1 : ℝ)) (γ m : ℝ) :
    ContinuousOn (fun h : C(ℝ, ℝ) => singleTest W lam mu (fun x => (h x : EReal)))
      (holderClass A γ m) := by
  have hA : 0 < (A : ℝ) := zero_lt_one.trans_le A.property
  refine (continuousOn_singleTest_of_upper_parabola W hW lam mu (A : ℝ)⁻¹ A
    (inv_pos.mpr hA)).mono ?_
  intro h hh x
  simpa only [div_eq_mul_inv, mul_comm] using hh.1 x

end FPPFluctuations.Landscape.Single
