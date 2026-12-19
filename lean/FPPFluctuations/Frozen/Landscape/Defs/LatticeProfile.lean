module

public import FPPFluctuations.Frozen.Landscape.Defs.GridInterp
public import FPPFluctuations.Frozen.Landscape.Defs.LatticeProfileValue

/-! Landscape campaign frozen definition (D-32, landscape.tex Corollary 10.1). -/

@[expose] public section

open Set CurvatureVariance FPPLattice
open scoped Topology

namespace FPPFluctuations.Landscape

/-- `H^{(n)}` on `ℝ × (0, ∞)`, "interpolated as before": linearly in the
transverse lattice coordinate on each column, then linearly in the column time
(landscape.tex lines 121 and 1095). -/
noncomputable def latticeProfile (n : ℕ+) (g : SmoothSlopeCost) (θ : Slope) (U : LatticeUnits)
    (f : C(ℝ, ℝ)) (w : Config 1) : C(ℝ × Ioi (0 : ℝ), ℝ) :=
  ⟨fun p => ∑ᶠ m : ℤ, linearGridWeight m ((n : ℕ) * (p.2 : ℝ)) *
      gridInterp ((θ : ℝ) * m) (U.transverse * ((n : ℕ) : ℝ) ^ ((2 : ℝ) / 3))
        (latticeProfileValue n g θ U f w m) p.1, by
    refine continuous_finsum (fun m => ?_) ?_
    · refine Continuous.mul ?_ ((gridInterp _ _ _).continuous.comp continuous_fst)
      unfold linearGridWeight
      fun_prop
    · intro p₀
      let τ : ℝ × Ioi (0 : ℝ) → ℝ := fun p => (n : ℕ) * (p.2 : ℝ)
      have hτ : Continuous τ := by fun_prop
      refine ⟨τ ⁻¹' Ioo (τ p₀ - 1) (τ p₀ + 1),
        hτ.continuousAt.preimage_mem_nhds (Ioo_mem_nhds (by linarith) (by linarith)), ?_⟩
      refine (Set.finite_Icc (⌊τ p₀⌋ - 2) (⌈τ p₀⌉ + 2)).subset ?_
      rintro m ⟨p, hp, hpU⟩
      have hw : linearGridWeight m (τ p) ≠ 0 := left_ne_zero_of_mul hp
      have hm : |τ p - m| < 1 := by
        by_contra h
        exact hw (max_eq_left (by linarith [not_lt.mp h]))
      rw [abs_lt] at hm
      obtain ⟨h1, h2⟩ := hpU
      have hf := Int.floor_le (τ p₀)
      have hc := Int.le_ceil (τ p₀)
      constructor
      · have : ((⌊τ p₀⌋ - 2 : ℤ) : ℝ) ≤ m := by push_cast; linarith
        exact_mod_cast this
      · have : (m : ℝ) ≤ ((⌈τ p₀⌉ + 2 : ℤ) : ℝ) := by push_cast; linarith
        exact_mod_cast this⟩

end FPPFluctuations.Landscape

end
