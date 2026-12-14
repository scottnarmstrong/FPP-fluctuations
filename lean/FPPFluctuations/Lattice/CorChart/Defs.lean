module

public import FPPFluctuations.Lattice.Defs
public import CurvatureVariance.Statements.Lattice.WalkCost
public import FPPFluctuations.Frozen.Lattice.Defs.CorColumn
public import FPPFluctuations.Frozen.Lattice.Defs.CorVtx
public import FPPFluctuations.Frozen.Lattice.Defs.CorInStrip
public import FPPFluctuations.Frozen.Lattice.Defs.CorStripEdges
public import FPPFluctuations.Frozen.Lattice.Defs.CorWalkIn
public import FPPFluctuations.Frozen.Lattice.Defs.CorTimeIn
public import FPPFluctuations.Frozen.Lattice.Defs.CorTime

/-! Integer charts and physical edge restrictions for corridors.tex, lines 558–570. -/

@[expose] public section

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology

namespace FPPLattice

open CurvatureVariance

def corRadius (k : ℤ) (z : Vertex 1) : ℕ :=
  max (corColumn k z).natAbs (z.2 0).natAbs

def corBox (k : ℤ) (x : Vertex 1) (r : ℕ) : Set (Vertex 1) :=
  {y | corRadius k (y - x) ≤ r}

def corInternalEdges (B : Set (Vertex 1)) : Set (Edge 1) :=
  {e | ∀ x ∈ (e : Sym2 (Vertex 1)), x ∈ B}

noncomputable def corVertical (μ : PtNorm 1) (k : ℤ) : ℝ :=
  μ.1 (point (corVtx k 0 1))

noncomputable def corPointRadius (k : ℤ) (x : Pt 1) : ℝ :=
  max |x.fst + (k : ℝ) * x.snd 0| |x.snd 0|

def corTube (k : ℤ) (z : Vertex 1) (h : ℝ) : Set (Vertex 1) :=
  {u | ∃ t ∈ Icc (0 : ℝ) 1, corPointRadius k (point u - t • point z) ≤ h}

def corCheapPath (A : Set (Edge 1)) (u v : Vertex 1) (s : ℝ) : Set (Config 1) :=
  {ω | ∃ γ : (latticeGraph 1).Walk u v, γ.IsPath ∧ corWalkIn A γ ∧ (walkCost ω γ : ℝ) ≤ s}

def corCheapPair (μ : PtNorm 1) (A : Set (Edge 1)) (B : Set (Vertex 1))
    (saving : ℝ) : Set (Config 1) :=
  {ω | ∃ (u v u' v' : B) (γ : (latticeGraph 1).Walk u.1 v.1)
      (γ' : (latticeGraph 1).Walk u'.1 v'.1),
      γ.IsPath ∧ γ'.IsPath ∧ corWalkIn A γ ∧ corWalkIn A γ' ∧
      List.Disjoint γ.edges γ'.edges ∧
      (walkCost ω γ : ℝ) ≤ μ.1 (point (v.1 - u.1)) - saving ∧
      (walkCost ω γ' : ℝ) ≤ μ.1 (point (v'.1 - u'.1)) - saving}

noncomputable def corRefill (A : Set (Edge 1)) (ω ξ : Config 1) : Config 1 := by
  classical
  exact fun e => if e ∈ A then ξ e else ω e

end FPPLattice
