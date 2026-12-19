module

public import FPPFluctuations.Frozen.Landscape.Defs.TiltedStripCost
public import FPPFluctuations.Frozen.Landscape.Defs.LatticeUnits
public import FPPFluctuations.Frozen.Landscape.Defs.GridInterp

/-! Landscape campaign frozen definition (root `tilted_strip_profile_tendsto_brownian`). -/

@[expose] public section

open CurvatureVariance

namespace FPPFluctuations.Landscape

/-- The left side of `eq:functional`,
`x ↦ (F_{N,q}(j₀ + a n^{2/3} x) - F_{N,q}(j₀)) / (b n^{1/3})`, where
`F_{N,q}(i) = min_j {D_N(i,j) - q (j - i)}` at integers `i` and `F_{N,q}` is interpolated
linearly in between (landscape.tex lines 783–787 and 875–881). The infimum is taken in `EReal`;
its real value is used where the minimum is attained (`has_tilted_strip_minimum`). -/
noncomputable def tiltedStripRow (n N : ℕ+) (q : ℝ) (j₀ : ℤ) (U : LatticeUnits)
    (w : Config 1) : C(ℝ, ℝ) :=
  gridInterp (j₀ : ℝ) (U.transverse * ((n : ℕ) : ℝ) ^ ((2 : ℝ) / 3))
    (fun i => ((⨅ j : ℤ, tiltedStripCost N q i j w).toReal -
        (⨅ j : ℤ, tiltedStripCost N q j₀ j w).toReal) /
      (U.height * ((n : ℕ) : ℝ) ^ ((1 : ℝ) / 3)))

end FPPFluctuations.Landscape

end
