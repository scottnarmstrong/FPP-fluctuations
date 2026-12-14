module

public import FPPFluctuations.Frozen.Landscape.Defs.IsBackwardValue
public import KPZDirectedLandscape.Frozen.Defs.EvolveWedge
public import KPZDirectedLandscape.Frozen.Defs.FieldAt
public import KPZDirectedLandscape.Frozen.Defs.FiniteWedge
public import Mathlib.Data.EReal.Operations
public import Mathlib.Topology.Semicontinuity.Defs
import Mathlib.Topology.Semicontinuity.Basic

/-! Extended-real barriers and their actions for landscape.tex, lines 176–180 and 225–233. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology BigOperators

namespace FPPFluctuations.Landscape.Single

open KPZDirectedLandscape

abbrev Barrier := ℝ → EReal

/-- Finite upper parabola, upper semicontinuity and a finite height (ls:233). -/
def parabolic_barrier (h : Barrier) : Prop :=
  UpperSemicontinuous h ∧ (∃ x r : ℝ, h x = (r : EReal)) ∧
    ∃ M b : ℝ, 0 < b ∧ ∀ x : ℝ, h x ≤ ((M - b * x ^ 2 : ℝ) : EReal)

/-- The finite wedge used by the roots as an extended-real profile (ls:225–229). -/
noncomputable def wedgeBarrier (f : FiniteWedge) : Barrier := by
  classical
  exact fun x => if hx : x ∈ f.sites then (f.height ⟨x, hx⟩ : EReal) else ⊥

/-- Off the restriction set the barrier has height minus infinity (ls:261–264). -/
noncomputable def restrictBarrier (S : Set ℝ) (h : Barrier) : Barrier := by
  classical
  exact fun x => if x ∈ S then h x else ⊥

/-- The forward action, with its genuine extended-real supremum (ls:177–180). -/
noncomputable def forwardAction (K : Field) (s t : ℝ) (hst : s < t)
    (h : Barrier) : Barrier :=
  fun y => ⨆ x : ℝ, h x + (fieldAt K s t hst x y : EReal)

/-- The backward action, with its genuine extended-real infimum (ls:177–180). -/
noncomputable def backwardAction (K : Field) (s t : ℝ) (hst : s < t)
    (g : Barrier) : Barrier :=
  fun x => ⨅ y : ℝ, g y - (fieldAt K s t hst x y : EReal)

theorem forwardAction_wedgeBarrier (K : Field) (f : FiniteWedge) (s t : ℝ)
    (hst : s < t) (y : ℝ) :
    forwardAction K s t hst (wedgeBarrier f) y = (evolveWedge K f s t hst y : EReal) := by
  unfold forwardAction
  apply le_antisymm
  · apply iSup_le
    intro x
    by_cases hx : x ∈ f.sites
    · rw [wedgeBarrier, dite_eq_left hx, ← EReal.coe_add, EReal.coe_le_coe_iff, evolveWedge]
      exact Finset.le_sup' (fun z : f.sites => f.height z + fieldAt K s t hst z y)
        (Finset.mem_attach f.sites ⟨x, hx⟩)
    · rw [wedgeBarrier, dite_eq_right hx, EReal.bot_add]
      exact bot_le
  · let value (x : f.sites) := f.height x + fieldAt K s t hst x y
    have hmax : evolveWedge K f s t hst y ≤
        f.sites.attach.sup' (Finset.attach_nonempty_iff.mpr f.nonempty) value := le_rfl
    obtain ⟨x, _, hx⟩ := (Finset.le_sup'_iff _).mp hmax
    refine (EReal.coe_le_coe hx).trans ?_
    have hw : wedgeBarrier f x = (f.height x : EReal) := by
      rw [wedgeBarrier, dite_eq_left x.property]
    change (↑(f.height x + fieldAt K s t hst x y) : EReal) ≤ _
    rw [EReal.coe_add, ← hw]
    exact le_iSup (fun x : ℝ => wedgeBarrier f x + (fieldAt K s t hst x y : EReal)) x

theorem wedgeBarrier_parabolic (f : FiniteWedge) : parabolic_barrier (wedgeBarrier f) := by
  refine ⟨?_, ?_, ?_⟩
  · apply upperSemicontinuous_iff_isClosed_preimage.mpr
    intro r
    by_cases hr : r = ⊥
    · subst r
      simpa only [Ici_bot, preimage_univ] using (isClosed_univ : IsClosed (univ : Set ℝ))
    · apply Set.Finite.isClosed
      refine f.sites.finite_toSet.subset ?_
      intro x hx
      change x ∈ f.sites
      by_contra hsite
      change r ≤ wedgeBarrier f x at hx
      rw [wedgeBarrier, dite_eq_right hsite] at hx
      exact hr (le_bot_iff.mp hx)
  · obtain ⟨x, hx⟩ := f.nonempty
    refine ⟨x, f.height ⟨x, hx⟩, ?_⟩
    rw [wedgeBarrier, dite_eq_left hx]
  · let heightWithSquare : f.sites → ℝ := fun x => f.height x + (x : ℝ) ^ 2
    let M := f.sites.attach.sup' (Finset.attach_nonempty_iff.mpr f.nonempty) heightWithSquare
    refine ⟨M, 1, zero_lt_one, fun x => ?_⟩
    by_cases hx : x ∈ f.sites
    · rw [wedgeBarrier, dite_eq_left hx, EReal.coe_le_coe_iff, one_mul, le_sub_iff_add_le]
      exact Finset.le_sup' heightWithSquare (Finset.mem_attach f.sites ⟨x, hx⟩)
    · rw [wedgeBarrier, dite_eq_right hx]
      exact bot_le

theorem backwardAction_eq_coe_of_is_backward_value (K : Field) (B : C(ℝ, ℝ))
    (t : ℝ) (ht : 0 < t) (d x a : ℝ)
    (ha : is_backward_value K B t ht d x a) :
    backwardAction K 0 t ht (fun y => (B y + d * y : ℝ)) x = (a : EReal) := by
  let objective (y : ℝ) := B y + d * y - fieldAt K 0 t ht x y
  change IsGLB (range objective) a at ha
  change (⨅ y : ℝ, ((B y + d * y : ℝ) : EReal) - (fieldAt K 0 t ht x y : EReal)) = _
  simp_rw [← EReal.coe_sub]
  change (⨅ y : ℝ, (objective y : EReal)) = _
  refine isGLB_iInf.unique ⟨?_, ?_⟩
  · rintro _ ⟨y, rfl⟩
    exact EReal.coe_le_coe (ha.1 (mem_range_self y))
  · intro l hl
    by_contra! h
    obtain ⟨r, har, hrl⟩ := EReal.exists_between_coe_real h
    have hr : r ≤ a := ha.2 (by
      rintro _ ⟨y, rfl⟩
      exact EReal.coe_le_coe_iff.mp (hrl.le.trans (hl (mem_range_self y))))
    exact (EReal.coe_lt_coe_iff.mp har).not_ge hr

end FPPFluctuations.Landscape.Single
