module

public import KPZDirectedLandscape.KPZFixedPoint.Graph.ProfileInfimum
public import KPZDirectedLandscape.KPZFixedPoint.WalkClt.GeometricLaw
public import FPPFluctuations.Landscape.Main.Transition.Contour.Barrier
import KPZDirectedLandscape.KPZFixedPoint.Inversion.BelowThreshold
import KPZDirectedLandscape.KPZFixedPoint.Representation.FiniteWedgeCdf

/-!
# Small-time inversion of a profile below a sampled height

If some threshold lies strictly below the profile at its sample point, the multipoint profile
distribution function tends to zero at time zero (ls:735–742).
-/

public section

open Filter Set
open scoped Topology

namespace FPPFluctuations.Landscape.Transition

open KPZDirectedLandscape

/-- If one threshold lies strictly below the profile at its sample point, the profile
distribution function tends to zero as the time tends to zero. Only the strict inequality at
one site is used; no condition is placed at the other sites.

Adapted from KPZDirectedLandscape@9facc8a (Apache-2.0):
KPZFixedPoint/Inversion/Profile.lean, second branch of `tendsto_profileCdf_atZero`. -/
theorem tendsto_profileCdf_atZero_of_exists_lt {m : ℕ} (h : ParabolicBarrier)
    (ξ : Fin m → ℝ) (hξ : StrictMono ξ) (b : Fin m → ℝ) (hi : ∃ i, b i < h.val (ξ i)) :
    Tendsto (fun r : Set.Ioi (0 : ℝ) => KPZFixedPoint.profileCdf h r ξ hξ b)
      KPZFixedPoint.positiveAtZero (𝓝 0) := by
  obtain ⟨i, hsmall⟩ := hi
  let s : Finset ℝ := {ξ i}
  have hs : s.Nonempty := Finset.singleton_nonempty _
  let w := KPZFixedPoint.graphWedge h.val s hs
  let y : w.sites := ⟨ξ i, Finset.mem_singleton_self _⟩
  refine squeeze_zero (fun r => (KPZFixedPoint.profileCdf_mem_Icc h r ξ hξ b).1) (fun r => ?_)
    (KPZFixedPoint.inversion_tendsto_singleWedge_below (x := ξ i) hsmall)
  exact (KPZFixedPoint.profileCdf_le_graphWedge h r ξ hξ b s hs).trans
    ((KPZFixedPoint.mqrCdf_le_onePoint w r ξ hξ b i).trans
      (KPZFixedPoint.inversion_mqrCdfOne_le_singleWedge w r y (b i)))

end FPPFluctuations.Landscape.Transition

end
