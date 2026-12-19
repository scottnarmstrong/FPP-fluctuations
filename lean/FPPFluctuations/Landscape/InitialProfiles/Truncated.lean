module

public import KPZDirectedLandscape.Frozen.Defs.FieldAt
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace
public import KPZDirectedLandscape.Frozen.Defs.R4up
public import FPPFluctuations.Frozen.Landscape.Defs.InstLocallyCompactSpaceIoiZero
public import FPPFluctuations.Frozen.Landscape.Defs.LatticeProfileValue
public import FPPFluctuations.Frozen.Landscape.Defs.LatticeProfile
import Mathlib.Topology.Order.Compact

/-! The variational formula of `eq:KPZ` with starts restricted to `[-R, R]`
(landscape.tex lines 1097–1103). It is a continuous map from fields to profiles. -/

@[expose] public section

open Set Filter
open scoped Topology

namespace FPPFluctuations.Landscape.InitialProfiles

open KPZDirectedLandscape

local instance : LocallyCompactSpace R4up :=
  (isOpen_lt
    (f := fun z : ℝ × ℝ × ℝ × ℝ => z.2.1)
    (g := fun z => z.2.2.2) (by fun_prop) (by fun_prop)).locallyCompactSpace

/-- The value of the start `x` at the destination `p = (y, t)`. -/
def profileObjective (f : C(ℝ, ℝ)) (K : Field) (p : ℝ × Ioi (0 : ℝ)) (x : ℝ) : ℝ :=
  f x + fieldAt K 0 p.2 p.2.2 x p.1

theorem continuous_profileObjective (f : C(ℝ, ℝ)) :
    Continuous fun a : (Field × (ℝ × Ioi (0 : ℝ))) × ℝ =>
      profileObjective f a.1.1 a.1.2 a.2 := by
  unfold profileObjective fieldAt
  refine (f.continuous.comp continuous_snd).add ?_
  refine continuous_eval.comp ((continuous_fst.comp continuous_fst).prodMk ?_)
  apply Continuous.subtype_mk
  fun_prop

theorem continuous_sSup_profileObjective (f : C(ℝ, ℝ)) (R : ℝ) :
    Continuous fun a : Field × (ℝ × Ioi (0 : ℝ)) =>
      sSup (profileObjective f a.1 a.2 '' Icc (-R) R) :=
  isCompact_Icc.continuous_sSup
    (f := fun (a : Field × (ℝ × Ioi (0 : ℝ))) x => profileObjective f a.1 a.2 x)
    (continuous_profileObjective f)

/-- The supremum over the starts in `[-R, R]`. -/
noncomputable def truncProfile (f : C(ℝ, ℝ)) (R : ℝ) (K : Field) :
    C(ℝ × Ioi (0 : ℝ), ℝ) where
  toFun p := sSup (profileObjective f K p '' Icc (-R) R)
  continuous_toFun :=
    (continuous_sSup_profileObjective f R).comp (by fun_prop : Continuous fun p => (K, p))

theorem truncProfile_apply (f : C(ℝ, ℝ)) (R : ℝ) (K : Field) (p : ℝ × Ioi (0 : ℝ)) :
    truncProfile f R K p = sSup (profileObjective f K p '' Icc (-R) R) := rfl

theorem continuous_truncProfile (f : C(ℝ, ℝ)) (R : ℝ) : Continuous (truncProfile f R) :=
  ContinuousMap.continuous_of_continuous_uncurry _ (continuous_sSup_profileObjective f R)

theorem continuous_profileObjective_start (f : C(ℝ, ℝ)) (K : Field) (p : ℝ × Ioi (0 : ℝ)) :
    Continuous (profileObjective f K p) :=
  (continuous_profileObjective f).comp (by fun_prop : Continuous fun x => ((K, p), x))

theorem le_truncProfile (f : C(ℝ, ℝ)) (K : Field) (p : ℝ × Ioi (0 : ℝ)) {R x : ℝ}
    (hx : |x| ≤ R) : profileObjective f K p x ≤ truncProfile f R K p := by
  rw [truncProfile_apply]
  exact le_csSup
    (isCompact_Icc.bddAbove_image (continuous_profileObjective_start f K p).continuousOn)
    (mem_image_of_mem _ (abs_le.mp hx))

theorem exists_truncProfile_eq (f : C(ℝ, ℝ)) (K : Field) (p : ℝ × Ioi (0 : ℝ)) {R : ℝ}
    (hR : 0 ≤ R) : ∃ x, |x| ≤ R ∧ truncProfile f R K p = profileObjective f K p x := by
  obtain ⟨x, hx, h, _⟩ := isCompact_Icc.exists_sSup_image_eq_and_ge
    (s := Icc (-R) R) ⟨0, by constructor <;> linarith⟩
    (continuous_profileObjective_start f K p).continuousOn
  exact ⟨x, abs_le.mpr hx, (truncProfile_apply f R K p).trans h⟩

theorem truncProfile_le (f : C(ℝ, ℝ)) (K : Field) (p : ℝ × Ioi (0 : ℝ)) {R b : ℝ}
    (hR : 0 ≤ R) (h : ∀ x, |x| ≤ R → profileObjective f K p x ≤ b) :
    truncProfile f R K p ≤ b := by
  obtain ⟨x, hx, he⟩ := exists_truncProfile_eq f K p hR
  exact he ▸ h x hx

end FPPFluctuations.Landscape.InitialProfiles

end
