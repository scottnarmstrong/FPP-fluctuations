module

public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import FPPFluctuations.Frozen.Lattice.Defs.CorContact

/-! The contact mass `J(h)` (corridors.tex, lines 114–116). -/

public section

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology

namespace FPPLattice

open CurvatureVariance

/-- The contact mass `J(h) = ∫_ℝ Σ_p P(E_p(h,c)) dc` of corridors.tex (J), l.114–116, as a lower
Lebesgue integral in `ℝ≥0∞` over the lag `c`. The sum runs over all vertices; vertices outside the
strip contribute `0`, since `corContact` requires `p` in the strip. -/
@[expose] noncomputable def corContactMass (P : Measure (Config 1)) (k N : ℤ)
    (S T : Finset ℤ) (G H f : ℤ → ℝ) (h : ℝ) : ℝ≥0∞ :=
  ∫⁻ c : ℝ, ∑' p : Vertex 1, P {ω | corContact k N S T G H f h c ω p}

end FPPLattice

end
