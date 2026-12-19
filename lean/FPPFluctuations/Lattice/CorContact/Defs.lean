module

public import FPPFluctuations.Lattice.CorChart.Defs
public import FPPFluctuations.Frozen.Lattice.Defs.CorOrderedOffers
public import FPPFluctuations.Frozen.Lattice.Defs.CorContactMass
public import Mathlib.Data.EReal.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! Ordered offers and strict-witness contacts in a corridor chart. -/

@[expose] public section

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology

namespace FPPLattice

open CurvatureVariance

noncomputable def corLocalWeight (k N : ℤ) (ω : Config 1) (p : Vertex 1) : ℝ≥0 :=
  1 + ∑' e : {e // e ∈ corStripEdges k 0 N ∩ corInternalEdges (corBox k p 10)}, ω e

noncomputable def corShiftCharge (k N : ℤ) (S T : Finset ℤ) (G H f : ℤ → ℝ)
    (c : ℝ) (ω : Config 1) : ℝ≥0∞ := by
  classical
  exact ∑' p : Vertex 1,
    if corContact k N S T G H f ↑(corLocalWeight k N ω p) c ω p then
      ↑(corLocalWeight k N ω p) else 0

noncomputable def corLinearExit (k N : ℤ) (q : ℝ) (i : ℤ) (ω : Config 1) : EReal :=
  corExit k N (fun j => -(q * ((j : ℝ) - i))) ω (corVtx k 0 i)

end FPPLattice
