module

public import FPPFluctuations.Frozen.Lattice.Defs.CorBest

/-! The contact event at a vertex (corridors.tex, lines 108–113). -/

public section

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology

namespace FPPLattice

open CurvatureVariance

/-- The contact event `E_p(h,c)` of corridors.tex (contact), l.108–113: `p` lies in the strip,
`D(p) + V(p) ≤ U + h`, and the closed `d`-ball of radius `h` about `p` contains two strip vertices
(the witnesses) `x` of strict type 1 (`A₁(x) < A₂(x)`) and `y` of strict type 2
(`A₂(y) < A₁(y)`). -/
@[expose] noncomputable def corContact (k N : ℤ) (S T : Finset ℤ) (G H f : ℤ → ℝ)
    (h c : ℝ) (ω : Config 1) (p : Vertex 1) : Prop :=
  corInStrip k 0 N p ∧
    corArrivalMin k N (↑S) (↑T) G H c ω p + corExit k N f ω p ≤
      corBest k N (↑S) (↑T) G H f c ω + (h : EReal) ∧
    ∃ x y : Vertex 1, corInStrip k 0 N x ∧ corInStrip k 0 N y ∧
      (corTime k 0 N ω p x : EReal) ≤ (h : EReal) ∧
      (corTime k 0 N ω p y : EReal) ≤ (h : EReal) ∧
      corArrival k N (↑S) G 0 ω x < corArrival k N (↑T) H c ω x ∧
      corArrival k N (↑T) H c ω y < corArrival k N (↑S) G 0 ω y

end FPPLattice

end
