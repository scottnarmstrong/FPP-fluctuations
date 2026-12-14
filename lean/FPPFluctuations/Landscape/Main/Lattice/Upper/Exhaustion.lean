module

public import KPZDirectedLandscape.Frozen.Defs.FieldLaw
import FPPFluctuations.Landscape.Main.Lattice.Cover.Mesh
import KPZDirectedLandscape.FieldProbability.Weak.Polish
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Measure.Continuity

/-! Countable exhaustion of the endpoint event and the sum over linear scales
in ls:947–952. -/

public section

namespace FPPFluctuations.Landscape.Lattice

open KPZDirectedLandscape
open KPZDirectedLandscape.FieldProbability
open MeasureTheory Set
open scoped ENNReal

/-- A bound for finite unions of open events extends to their whole union in
the continuous field space. The subcover retains the original endpoint set. -/
theorem km4_upper_exhaust {ι : Type*} (μ : FieldLaw) (E : ι → Set Field)
    (hE : ∀ i, IsOpen (E i)) (B : ℝ≥0∞)
    (hfin : ∀ (m : ℕ) (z : Fin m → ι), (μ : Measure Field) (⋃ i, E (z i)) ≤ B) :
    (μ : Measure Field) (⋃ i, E i) ≤ B := by
  classical
  let : LocallyCompactSpace R4up :=
    (isOpen_lt
      (f := fun z : ℝ × ℝ × ℝ × ℝ => z.2.1)
      (g := fun z => z.2.2.2) (by fun_prop) (by fun_prop)).locallyCompactSpace
  let : PolishSpace Field := polishSpace_continuousMap_real _
  obtain ⟨S, hS, hcover⟩ := TopologicalSpace.isOpen_iUnion_countable E hE
  let : Countable S := hS.to_subtype
  let V (s : Finset S) := ⋃ i ∈ s, E (i : ι)
  have heq : (⋃ s, V s) = ⋃ i ∈ S, E i := by
    ext K
    simp only [V, mem_iUnion]
    exact ⟨fun ⟨_, i, _, h⟩ => ⟨i, i.2, h⟩, fun ⟨i, hi, h⟩ =>
      ⟨{⟨i, hi⟩}, ⟨i, hi⟩, Finset.mem_singleton_self _, h⟩⟩
  have hmono : Monotone V := by
    intro a b hab K hK
    simp only [V, mem_iUnion] at hK ⊢
    obtain ⟨i, hi, hKi⟩ := hK
    exact ⟨i, hab hi, hKi⟩
  rw [← hcover, ← heq, hmono.directed_le.measure_iUnion]
  apply iSup_le
  intro s
  let e := (Fintype.equivFin ↥s).symm
  have hset : V s = ⋃ i, E (e i : S) := by
    ext K
    simp only [V, mem_iUnion]
    exact ⟨fun ⟨i, hi, h⟩ => ⟨e.symm ⟨i, hi⟩, by simpa only [e.apply_symm_apply] using h⟩,
      fun ⟨i, hi⟩ => ⟨e i, (e i).2, hi⟩⟩
  rw [hset]
  exact hfin _ fun i => (e i : S)

/-- The union of the failures at all integer scales at or above `N` costs
a geometric tail. -/
theorem km4_upper_scale_sum (μ : FieldLaw) (E : ℕ → Set Field)
    {c C : ℝ} (hc : 0 < c) (hC : 0 < C) (N : ℕ)
    (hE : ∀ j : ℕ, (μ : Measure Field) (E (N + j)) ≤
      ENNReal.ofReal (C * Real.exp (-(c * ((N + j : ℕ) : ℝ))))) :
    (μ : Measure Field) (⋃ j : ℕ, E (N + j)) ≤
      ENNReal.ofReal ((C / (1 - Real.exp (-c))) * Real.exp (-(c * N))) := by
  let r := Real.exp (-c)
  let A := C * Real.exp (-(c * N))
  have hr₀ : 0 ≤ r := Real.exp_nonneg _
  have hr₁ : r < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hc)
  have hA : 0 ≤ A := mul_nonneg hC.le (Real.exp_nonneg _)
  have hsplit (j : ℕ) : C * Real.exp (-(c * ((N + j : ℕ) : ℝ))) = A * r ^ j := by
    rw [Nat.cast_add, mul_add, neg_add, Real.exp_add, mul_assoc]
    simp only [r, ← Real.exp_nat_mul, mul_neg, mul_comm (j : ℝ) c]
  calc
    _ ≤ ∑' j, (μ : Measure Field) (E (N + j)) := measure_iUnion_le _
    _ ≤ ∑' j : ℕ, ENNReal.ofReal (A * r ^ j) :=
      ENNReal.tsum_le_tsum fun j => by simpa only [hsplit] using hE j
    _ = _ := by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity)
        ((summable_geometric_of_lt_one hr₀ hr₁).mul_left A),
        tsum_mul_left, tsum_geometric_of_lt_one hr₀ hr₁]
      congr 1
      simp only [A, r, div_eq_mul_inv]
      ring

/-- Choose a scale at least `⌈w³⌉` whose linear threshold at distance `d`
is below a quadratic envelope. -/
theorem km4_upper_choose_scale {A c w d : ℝ} (hA : 0 < A) (hc : 0 < c)
    (hw : 1 ≤ w) (hd : 0 ≤ d) :
    let α := c / (4 * A)
    ∃ k : ℕ, ⌈w ^ 3⌉₊ ≤ k ∧
      let K := (k : ℝ) ^ ((1 : ℝ) / 3)
      A * K ^ 2 - c * K * d ≤ 8 * A * w ^ 2 - (c * α / 2) * d ^ 2 := by
  let α := c / (4 * A)
  let B := w + α * d
  let k := ⌈B ^ 3⌉₊
  let K := (k : ℝ) ^ ((1 : ℝ) / 3)
  have hα : 0 < α := by dsimp [α]; positivity
  have hw₀ : 0 ≤ w := zero_le_one.trans hw
  have hwB : w ≤ B := le_add_of_nonneg_right (mul_nonneg hα.le hd)
  have hB : 1 ≤ B := hw.trans hwB
  have hB₀ : 0 ≤ B := zero_le_one.trans hB
  have hK : 0 ≤ K := Real.rpow_nonneg (by positivity) _
  have hK₃ : K ^ 3 = k := km4_cover_third_pow (by positivity)
  have hBK : B ≤ K := by
    apply (pow_le_pow_iff_left₀ hB₀ hK (by decide : (3 : ℕ) ≠ 0)).mp
    rw [hK₃]
    exact Nat.le_ceil _
  have hKB : K ≤ B + 1 := by
    apply (pow_le_pow_iff_left₀ hK (by positivity) (by decide : (3 : ℕ) ≠ 0)).mp
    rw [hK₃]
    exact (Nat.ceil_lt_add_one (by positivity : 0 ≤ B ^ 3)).le.trans (by nlinarith [sq_nonneg B])
  have hKsq : K ^ 2 ≤ 8 * w ^ 2 + 2 * α ^ 2 * d ^ 2 := by
    have hK' : K ≤ 2 * w + α * d := hKB.trans (by dsimp only [B]; linarith only [hw])
    calc
      K ^ 2 ≤ (2 * w + α * d) ^ 2 := by gcongr
      _ ≤ _ := by nlinarith only [sq_nonneg (2 * w - α * d)]
  have hKd : α * d ^ 2 ≤ K * d := by
    have h := mul_le_mul_of_nonneg_right
      ((le_add_of_nonneg_left hw₀ : α * d ≤ B).trans hBK) hd
    simpa only [pow_two, mul_assoc] using h
  have hα' : 4 * A * α = c := mul_div_cancel₀ _ (by positivity : 4 * A ≠ 0)
  refine ⟨k, Nat.ceil_mono (by gcongr), ?_⟩
  calc
    A * K ^ 2 - c * K * d ≤ A * (8 * w ^ 2 + 2 * α ^ 2 * d ^ 2) - c * (α * d ^ 2) := by
      rw [mul_assoc c K d]
      exact sub_le_sub (mul_le_mul_of_nonneg_left hKsq hA.le)
        (mul_le_mul_of_nonneg_left hKd hc.le)
    _ = _ := by
      have hcoef : 2 * A * α ^ 2 = c * α / 2 := by
        linear_combination (α / 2) * hα'
      linear_combination d ^ 2 * hcoef

end FPPFluctuations.Landscape.Lattice
