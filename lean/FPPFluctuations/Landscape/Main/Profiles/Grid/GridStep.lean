module

public import KPZDirectedLandscape.Frozen.Defs.EvolveWedge
import Mathlib.Topology.Order.Lattice
import Mathlib.Topology.CompactOpen

/-! A finite-grid update by one spatial slice. -/

public section

open scoped Topology

namespace FPPFluctuations.Landscape.Profiles

/-- Apply a spatial slice to the finite wedge with heights given by the grid vector. -/
@[expose] noncomputable def wedgeGridStep {A : Finset ℝ} (hA : A.Nonempty)
    (v : A → ℝ) (S : C(ℝ × ℝ, ℝ)) : A → ℝ :=
  fun y => A.attach.sup' (Finset.attach_nonempty_iff.mpr hA) (fun x => v x + S (x, y))

theorem continuous_wedgeGridStep {A : Finset ℝ} (hA : A.Nonempty) :
    Continuous (fun p : (A → ℝ) × C(ℝ × ℝ, ℝ) => wedgeGridStep hA p.1 p.2) := by
  apply continuous_pi
  intro y
  unfold wedgeGridStep
  refine Continuous.finset_sup'_apply _ fun x _ => ?_
  exact ((continuous_apply x).comp continuous_fst).add
    ((continuous_eval_const (x.val, y.val)).comp continuous_snd)

end FPPFluctuations.Landscape.Profiles
