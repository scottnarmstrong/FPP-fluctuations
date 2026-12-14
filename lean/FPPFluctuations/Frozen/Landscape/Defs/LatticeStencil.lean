module

public import Mathlib.Topology.Algebra.Monoid
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.Data.PNat.Basic
public import Mathlib.Data.Fin.VecNotation
public import KPZDirectedLandscape.Frozen.Defs.R4up
public import FPPFluctuations.Frozen.Landscape.Defs.LinearGridWeight
public import FPPFluctuations.Frozen.Landscape.Defs.Slope
public import FPPFluctuations.Frozen.Landscape.Defs.LatticeUnits

/-! Landscape campaign frozen definition (D-K2). -/

@[expose] public section

open MeasureTheory Set Filter
open scoped BigOperators ENNReal NNReal Topology

namespace FPPFluctuations.Landscape

open KPZDirectedLandscape

/-- One tensor-product stencil weight. The vertical lattice coordinates are computed
separately on each column while holding the scaled transverse coordinates fixed
(landscape.tex lines 113–121). -/
noncomputable def latticeStencil (n : ℕ+) (θ : Slope) (U : LatticeUnits) (i : Fin 4 → ℤ)
    (z : R4up) : ℝ :=
  let a := U.transverse * ((n : ℕ) : ℝ) ^ ((2 : ℝ) / 3)
  ∏ j : Fin 4, linearGridWeight (i j)
    (![ ((n : ℕ) : ℝ) * z.1.2.1, a * z.1.1 + (θ : ℝ) * i 0,
         ((n : ℕ) : ℝ) * z.1.2.2.2, a * z.1.2.2.1 + (θ : ℝ) * i 2 ] j)

end FPPFluctuations.Landscape

end
