module

public import FPPFluctuations.Frozen.Landscape.Defs.LatticeStencil
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.Floor.Ring

/-! The two time interpolations and their column-dependent transverse weights
form a partition of unity, as in ls:121 and ls:926. -/

public section

namespace FPPFluctuations.Landscape.Lattice

open KPZDirectedLandscape
open scoped BigOperators

private noncomputable def gridNeighbors (x : ℝ) : Finset ℤ :=
  {⌊x⌋, ⌊x⌋ + 1}

private theorem gridWeight_support (x : ℝ) :
    Function.support (fun i => linearGridWeight i x) ⊆ (gridNeighbors x : Set ℤ) := by
  intro i hi
  by_contra hn
  have hn' : i ≠ ⌊x⌋ ∧ i ≠ ⌊x⌋ + 1 := by
    simpa [gridNeighbors] using hn
  have hfar : 1 ≤ |x - (i : ℝ)| := by
    have hcases : i + 1 ≤ ⌊x⌋ ∨ ⌊x⌋ + 2 ≤ i := by omega
    rcases hcases with hlow | hhigh
    · have hcast : (i : ℝ) + 1 ≤ (⌊x⌋ : ℝ) := by exact_mod_cast hlow
      exact (by linarith only [Int.floor_le x, hcast] : 1 ≤ x - (i : ℝ)).trans
        (le_abs_self _)
    · have hcast : (⌊x⌋ : ℝ) + 2 ≤ (i : ℝ) := by exact_mod_cast hhigh
      exact (by linarith only [Int.lt_floor_add_one x, hcast] : 1 ≤ -(x - (i : ℝ))).trans
        (neg_le_abs _)
  exact hi (max_eq_left (sub_nonpos.mpr hfar))

private theorem gridWeight_sum (x : ℝ) :
    (∑ i ∈ gridNeighbors x, linearGridWeight i x) = 1 := by
  have hlo := Int.floor_le x
  have hhi := Int.lt_floor_add_one x
  have hnext : (⌊x⌋ : ℝ) + 1 = ((⌊x⌋ + 1 : ℤ) : ℝ) := by push_cast; rfl
  have hne : ⌊x⌋ ≠ ⌊x⌋ + 1 := by omega
  rw [gridNeighbors, Finset.sum_insert (by simp [hne]), Finset.sum_singleton]
  unfold linearGridWeight
  rw [← hnext, abs_of_nonneg (sub_nonneg.mpr hlo),
    abs_of_nonpos (sub_nonpos.mpr hhi.le),
    max_eq_right (by linarith only [hhi] : 0 ≤ 1 - (x - (⌊x⌋ : ℝ))),
    max_eq_right (by linarith only [hlo] : 0 ≤ 1 - -(x - ((⌊x⌋ : ℝ) + 1)))]
  ring

private noncomputable def endpointWeight (s : ℝ) (height : ℤ → ℝ)
    (p : Σ _ : ℤ, ℤ) : ℝ :=
  linearGridWeight p.1 s * linearGridWeight p.2 (height p.1)

private noncomputable def endpointNeighbors (s : ℝ) (height : ℤ → ℝ) :
    Finset (Σ _ : ℤ, ℤ) :=
  (gridNeighbors s).sigma fun c => gridNeighbors (height c)

private theorem endpointWeight_support (s : ℝ) (height : ℤ → ℝ) :
    Function.support (endpointWeight s height) ⊆ (endpointNeighbors s height : Set _) := by
  intro p hp
  change p ∈ endpointNeighbors s height
  rw [endpointNeighbors, Finset.mem_sigma]
  have hn : linearGridWeight p.1 s * linearGridWeight p.2 (height p.1) ≠ 0 := hp
  exact ⟨gridWeight_support s (fun h => hn (mul_eq_zero.mpr (Or.inl h))),
    gridWeight_support (height p.1) (fun h => hn (mul_eq_zero.mpr (Or.inr h)))⟩

private theorem endpointWeight_sum (s : ℝ) (height : ℤ → ℝ) :
    (∑ᶠ p, endpointWeight s height p) = 1 := by
  rw [finsum_eq_sum_of_support_subset _ (endpointWeight_support s height), endpointNeighbors,
    Finset.sum_sigma]
  simp_rw [endpointWeight, ← Finset.mul_sum, gridWeight_sum, mul_one]
  exact gridWeight_sum s

private def stencilEndpoints : (Fin 4 → ℤ) ≃ (Σ _ : ℤ, ℤ) × (Σ _ : ℤ, ℤ) where
  toFun i := (⟨i 0, i 1⟩, ⟨i 2, i 3⟩)
  invFun p := ![p.1.1, p.1.2, p.2.1, p.2.2]
  left_inv i := by
    funext j
    fin_cases j <;> rfl
  right_inv := by
    rintro ⟨⟨c, j⟩, ⟨d, k⟩⟩
    rfl

/-- Summing over the heights on each column leaves the two time weights. -/
theorem km4_stencil_sum (n : ℕ+) (θ : Slope) (U : LatticeUnits) (z : R4up) :
    (∑ᶠ i, latticeStencil n θ U i z) = 1 := by
  let a := U.transverse * ((n : ℕ) : ℝ) ^ ((2 : ℝ) / 3)
  let s := ((n : ℕ) : ℝ) * z.1.2.1
  let t := ((n : ℕ) : ℝ) * z.1.2.2.2
  let x := fun c : ℤ => a * z.1.1 + (θ : ℝ) * c
  let y := fun c : ℤ => a * z.1.2.2.1 + (θ : ℝ) * c
  have hsplit (i : Fin 4 → ℤ) : latticeStencil n θ U i z =
      endpointWeight s x (stencilEndpoints i).1 * endpointWeight t y (stencilEndpoints i).2 := by
    rw [latticeStencil, Fin.prod_univ_four]
    change linearGridWeight (i 0) s * linearGridWeight (i 1) (x (i 0)) *
        linearGridWeight (i 2) t * linearGridWeight (i 3) (y (i 2)) =
      (linearGridWeight (i 0) s * linearGridWeight (i 1) (x (i 0))) *
        (linearGridWeight (i 2) t * linearGridWeight (i 3) (y (i 2)))
    exact mul_assoc _ _ _
  let f := fun p : (Σ _ : ℤ, ℤ) × (Σ _ : ℤ, ℤ) =>
    endpointWeight s x p.1 * endpointWeight t y p.2
  let neighbors := endpointNeighbors s x ×ˢ endpointNeighbors t y
  have hfinite : Function.HasFiniteSupport f := by
    apply neighbors.finite_toSet.subset
    intro p hp
    change p ∈ endpointNeighbors s x ×ˢ endpointNeighbors t y
    rw [Finset.mem_product]
    change endpointWeight s x p.1 * endpointWeight t y p.2 ≠ 0 at hp
    exact ⟨endpointWeight_support s x (fun h => hp (by rw [h, zero_mul])),
      endpointWeight_support t y (fun h => hp (by rw [h, mul_zero]))⟩
  calc
    (∑ᶠ i, latticeStencil n θ U i z) = ∑ᶠ i, f (stencilEndpoints i) :=
      finsum_congr hsplit
    _ = ∑ᶠ p, f p := finsum_comp_equiv stencilEndpoints
    _ = ∑ᶠ p, ∑ᶠ q, endpointWeight s x p * endpointWeight t y q := finsum_curry f hfinite
    _ = 1 := by
      simp_rw [← mul_finsum, endpointWeight_sum, mul_one]
      exact endpointWeight_sum s x

end FPPFluctuations.Landscape.Lattice

end
