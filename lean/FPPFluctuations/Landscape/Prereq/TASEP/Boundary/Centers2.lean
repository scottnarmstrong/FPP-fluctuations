module

public import FPPFluctuations.Landscape.Prereq.TASEP.Config.Coordinates
public import Mathlib.Data.Finset.Sort
public import Mathlib.Order.Interval.Finset.Fin
import FPPFluctuations.Landscape.Prereq.TASEP.Boundary.Centers
import Mathlib.Data.List.OfFn

/-! Particle coordinates in the order visited by the backward recursion in MQR (2.14c). -/

public section

namespace FPPFluctuations.Landscape.TASEP

theorem boundary_particle_centers_eq_ofFn {N : ℕ} (y : Config N) (n j : Fin N) :
    ((Finset.Ioc j n).sort (· ≥ ·) |>.map y.val) =
      List.ofFn (fun l : Fin (n.val - j.val) => y.val ⟨n.val - l.val, by omega⟩) := by
  rw [boundary_centers_sort_eq_ofFn, List.map_ofFn, Function.comp_def]

end FPPFluctuations.Landscape.TASEP
