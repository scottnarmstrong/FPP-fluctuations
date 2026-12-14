module

public import FPPFluctuations.Landscape.Main.Lattice.Profile.Paths
public import CurvatureVariance.Infra.FPP.Translation
import FPPFluctuations.Lattice.CorChart.PassageTime

/-! The extended-real one-cut profile and its real domain (ls:1025–1033). -/

@[expose] public section

namespace FPPFluctuations.Landscape.Lattice

open MeasureTheory CurvatureVariance FPPLattice FPPCurvature
open scoped ENNReal

/-- The two strip crossings share the height at the cut. -/
noncomputable def oneCutProfile (r N : ℕ+) (q : ℝ) (i : ℤ) (w : Config 1) : EReal :=
  ⨅ k : ℤ, ⨅ j : ℤ, tiltedStripCost r q i k w + tiltedStripCost N q k j
    (CurvatureVariance.Infra.FPP.translate (vtx (r : ℕ) 0) w)

/-- The one-cut minimum is real and the ordinary profile is attained at every start. -/
def km4OneCutLocus (r N : ℕ+) (q : ℝ) (i : ℤ) : Set (Config 1) :=
  {w | (∃ v : ℝ, oneCutProfile r N q i w = (v : EReal)) ∧
    w ∈ flatProfileLocus ⟨(r : ℕ) + (N : ℕ), Nat.add_pos_left r.2 _⟩ q}

theorem km4_measurable_oneCutProfile (r N : ℕ+) (q : ℝ) (i : ℤ) :
    Measurable (oneCutProfile r N q i) := by
  have hc (L : ℕ+) (a b : ℤ) : Measurable (tiltedStripCost L q a b) := by
    change Measurable (fun w => tiltedStripCost L q a b w)
    simp only [tiltedStripCost, sub_eq_add_neg, ← EReal.coe_neg]
    exact (measurable_corTimeIn _ _ _).coe_ereal_ennreal.add_const _
  exact Measurable.iInf fun k => Measurable.iInf fun j =>
    (hc r i k).add ((hc N k j).comp (CurvatureVariance.Infra.FPP.measurable_translate _))

end FPPFluctuations.Landscape.Lattice
