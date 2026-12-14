module

public import FPPFluctuations.Landscape.Main.Single.Action.Actions

/-! Composition of extended-real forward actions from the kernel's metric composition
(landscape.tex, lines 181–185). -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology BigOperators

namespace FPPFluctuations.Landscape.Single

open KPZDirectedLandscape

private theorem iSup_add_real {ι : Type*} (v : ι → EReal) (a : ℝ) :
    (⨆ i, v i) + (a : EReal) = ⨆ i, v i + (a : EReal) := by
  let translate : EReal ↪o EReal :=
    OrderEmbedding.ofStrictMono (fun x => x + (a : EReal))
      (fun _ _ h => EReal.add_lt_add_right_coe h a)
  let e := OrderIso.ofSurjective translate (by
    intro x
    exact ⟨x - (a : EReal), EReal.sub_add_cancel⟩)
  exact e.map_iSup v

private theorem iSup_coe_of_real_isLUB {ι : Type*} {v : ι → ℝ} {a : ℝ}
    (ha : IsLUB (range v) a) : (⨆ i, (v i : EReal)) = (a : EReal) := by
  refine isLUB_iSup.unique ⟨?_, ?_⟩
  · rintro _ ⟨i, rfl⟩
    exact EReal.coe_le_coe (ha.1 (mem_range_self i))
  · intro l hl
    by_contra! h
    obtain ⟨r, hlr, hra⟩ := EReal.exists_between_coe_real h
    have hr : a ≤ r := ha.2 (by
      rintro _ ⟨i, rfl⟩
      exact EReal.coe_le_coe_iff.mp ((hl (mem_range_self i)).trans hlr.le))
    exact (EReal.coe_lt_coe_iff.mp hra).not_ge hr

private theorem iSup_height_add_real {ι : Type*} [Nonempty ι] {v : ι → ℝ} {a : ℝ}
    (ha : IsLUB (range v) a) (height : EReal) :
    (⨆ i, height + (v i : EReal)) = height + (a : EReal) := by
  induction height with
  | bot => simp only [EReal.bot_add, iSup_const]
  | coe r =>
    simp only [add_comm (r : EReal), ← iSup_add_real, iSup_coe_of_real_isLUB ha]
  | top => simp only [EReal.top_add_coe, iSup_const]

theorem forwardAction_compose_of_isLUB (K : Field) (s u t : ℝ) (hsu : s < u) (hut : u < t)
    (hK : ∀ x y, IsLUB (range fun z => fieldAt K s u hsu x z + fieldAt K u t hut z y)
      (fieldAt K s t (hsu.trans hut) x y)) (h : Barrier) :
    forwardAction K u t hut (forwardAction K s u hsu h) =
      forwardAction K s t (hsu.trans hut) h := by
  funext y
  simp only [forwardAction]
  simp_rw [iSup_add_real, add_assoc, ← EReal.coe_add]
  rw [iSup_comm]
  exact congrArg iSup (funext fun x => iSup_height_add_real (hK x y) (h x))

end FPPFluctuations.Landscape.Single
