module

public import FPPFluctuations.Landscape.Main.Single.Backward.Height
public import KPZDirectedLandscape.Frozen.Defs.EvolveWedge

/-! The two maxima in the forward/backward identity (ls:300–305) and their sitewise formulas. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology BigOperators

namespace FPPFluctuations.Landscape.Single

open KPZDirectedLandscape

/-- The finite maximum of the centered backward path test (ls:301–303). -/
noncomputable def centeredWedgeMaximum (f : FiniteWedge) (Y : C(ℝ, ℝ)) : ℝ :=
  f.sites.attach.sup' (Finset.attach_nonempty_iff.mpr f.nonempty) (fun x => f.height x - Y x)

/-- The forward maximum against the auxiliary path (ls:303). -/
noncomputable def singleForwardMaximum (t : ℝ) (ht : 0 < t) (f : FiniteWedge)
    (S : Set ℝ) (w : BrownianField) : EReal :=
  ⨆ z : S, ((evolveWedge w.1 f 0 t ht z - w.2 z : ℝ) : EReal)

private theorem wedgeSup_map (f : FiniteWedge) (v : f.sites → ℝ)
    (g : ℝ → EReal) (hg : Monotone g) :
    g (f.sites.attach.sup' (Finset.attach_nonempty_iff.mpr f.nonempty) v) =
      ⨆ x : f.sites, g (v x) := by
  apply le_antisymm
  · obtain ⟨x, _, hx⟩ := (Finset.le_sup'_iff _).mp
      (le_rfl : f.sites.attach.sup' (Finset.attach_nonempty_iff.mpr f.nonempty) v ≤ _)
    exact (hg hx).trans (le_iSup (fun x => g (v x)) x)
  · exact iSup_le fun x => hg (Finset.le_sup' v (Finset.mem_attach f.sites x))

/-- The forward supremum expressed sitewise before exchanging the two indices. -/
theorem singleForwardMaximum_eq_iSup_sites (t : ℝ) (ht : 0 < t) (f : FiniteWedge)
    (S : Set ℝ) (w : BrownianField) :
    singleForwardMaximum t ht f S w =
      ⨆ (z : S) (x : f.sites), ((f.height x + fieldAt w.1 0 t ht x z - w.2 z : ℝ) : EReal) := by
  unfold singleForwardMaximum
  apply iSup_congr
  intro z
  exact wedgeSup_map f (fun x => f.height x + fieldAt w.1 0 t ht x z)
    (fun r => ((r - w.2 z : ℝ) : EReal))
    (fun _ _ h => EReal.coe_le_coe (sub_le_sub_right h _))

/-- Adding the same finite height at every site translates the centered maximum. -/
theorem centeredWedgeMaximum_add_eq_iSup_sites (f : FiniteWedge) (Y : C(ℝ, ℝ)) (a : ℝ) :
    ((centeredWedgeMaximum f Y + a : ℝ) : EReal) =
      ⨆ x : f.sites, ((f.height x - Y x + a : ℝ) : EReal) := by
  exact wedgeSup_map f (fun x => f.height x - Y x) (fun r => ((r + a : ℝ) : EReal))
    (fun _ _ h => EReal.coe_le_coe (add_le_add_left h _))

end FPPFluctuations.Landscape.Single

end
