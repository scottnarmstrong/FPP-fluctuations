module

public import FPPFluctuations.Frozen.Landscape.Defs.LatticeLaw
public import FPPFluctuations.Frozen.Landscape.Defs.LatticeCoordinates
public import KPZDirectedLandscape.Frozen.Defs.ShiftField
public import CurvatureVariance.Statements.Weights.IsIIDWeights
public import FPPFluctuations.Landscape.Main.Lattice.Nodal.Coordinates
import CurvatureVariance.Infra.FPP.Model
import CurvatureVariance.Infra.FPP.Translation
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Exact lattice translation of the interpolated law, and approximation of
real space-time translations in the coordinates of ls:893–897 and ls:933. -/

public section

namespace FPPFluctuations.Landscape.Lattice

open KPZDirectedLandscape
open MeasureTheory Filter Set CurvatureVariance FPPLattice
open scoped BigOperators NNReal Topology

/-- The scaled coordinates of the common translation vertex for all readouts. -/
@[expose] noncomputable def km4RoundedShift (n : ℕ+) (θ : Slope) (U : LatticeUnits)
    (a b : ℝ) : ℝ × ℝ :=
  latticeCoordinates n θ U (roundedLatticeVertex n θ U a b)

/-- A rounded shift converges to the given shift as both mesh spacings tend to zero. -/
theorem km4_rounded_shift_tendsto {n : ℕ → ℕ+} {θ : ℕ → Slope} {U : ℕ → LatticeUnits}
    (hn : Tendsto (fun j => (((n j : ℕ+) : ℕ) : ℝ)) atTop atTop)
    {c : ℝ} (hc : 0 < c) (hU : ∀ j, c ≤ (U j).transverse) (a b : ℝ) :
    Tendsto (fun j => km4RoundedShift (n j) (θ j) (U j) a b) atTop (𝓝 (a, b)) := by
  let N := fun j => (((n j : ℕ+) : ℕ) : ℝ)
  let A := fun j => (U j).transverse * N j ^ ((2 : ℝ) / 3)
  have hA : Tendsto A atTop atTop := by
    refine tendsto_atTop_mono (fun j => ?_)
      (((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 2 / 3)).comp hn).const_mul_atTop hc)
    exact mul_le_mul_of_nonneg_right (hU j) (Real.rpow_nonneg (by positivity) _)
  have close {f M : ℕ → ℝ} {x : ℝ} (hM : Tendsto M atTop atTop)
      (h : ∀ j, |f j - x| ≤ (1 / 2) / M j) : Tendsto f atTop (𝓝 x) := by
    have hmesh : Tendsto (fun j => (1 / 2 : ℝ) / M j) atTop (𝓝 0) := by
      simpa only [div_eq_mul_inv, mul_zero, Function.comp_apply] using
        (tendsto_inv_atTop_zero.comp hM).const_mul (1 / 2 : ℝ)
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [hmesh.eventually_lt_const hε] with j hj
    rw [Real.dist_eq]
    exact (h j).trans_lt hj
  exact (close hA (fun j => (km4_rounded_coordinates (n j) (θ j) (U j) a b).1)).prodMk_nhds
    (close hn (fun j => (km4_rounded_coordinates (n j) (θ j) (U j) a b).2))

private theorem stationary_grid_weight_shift (i d : ℤ) (x : ℝ) :
    linearGridWeight (i + d) (x + d) = linearGridWeight i x := by
  rw [linearGridWeight, linearGridWeight, Int.cast_add, add_sub_add_right_eq_sub]

private theorem stationary_reward_translate (n : ℕ+) (g : SmoothSlopeCost) (θ : Slope)
    (U : LatticeUnits) (w : Config 1) (u v d : Vertex 1) :
    latticeReward n g θ U w (u + d) (v + d) =
      latticeReward n g θ U (CurvatureVariance.Infra.FPP.translate d w) u v := by
  rw [latticeReward, latticeReward, add_sub_add_right_eq_sub,
    CurvatureVariance.Infra.FPP.passageTime_translate]

private theorem stationary_field_translate (n : ℕ+) (g : SmoothSlopeCost) (θ : Slope)
    (U : LatticeUnits) (w : Config 1) (d : Vertex 1) :
    shiftField (latticeCoordinates n θ U d).1 (latticeCoordinates n θ U d).2
        (latticeField n g θ U w) =
      latticeField n g θ U (CurvatureVariance.Infra.FPP.translate d w) := by
  let N := ((n : ℕ) : ℝ)
  let A := U.transverse * N ^ ((2 : ℝ) / 3)
  have hN : 0 < N := by dsimp [N]; positivity
  have hA : 0 < A := mul_pos U.transverse_pos (Real.rpow_pos_of_pos hN _)
  let x := (latticeCoordinates n θ U d).1
  let t := (latticeCoordinates n θ U d).2
  have hx : A * x = (d.2 0 : ℝ) - (θ : ℝ) * d.1 :=
    mul_div_cancel₀ _ hA.ne'
  have ht : N * t = (d.1 : ℝ) := mul_div_cancel₀ _ hN.ne'
  let e : (Fin 4 → ℤ) ≃ (Fin 4 → ℤ) := Equiv.addRight ![d.1, d.2 0, d.1, d.2 0]
  ext z
  let q : R4up :=
    ⟨(z.1.1 + x, z.1.2.1 + t, z.1.2.2.1 + x, z.1.2.2.2 + t), add_lt_add_left z.2 t⟩
  let f := fun i : Fin 4 → ℤ =>
    latticeStencil n θ U i q * latticeReward n g θ U w (vtx (i 0) (i 1)) (vtx (i 2) (i 3))
  change (∑ᶠ i, f i) = _
  rw [← finsum_comp_equiv e (f := f)]
  apply finsum_congr
  intro i
  have hweight : latticeStencil n θ U (e i) q = latticeStencil n θ U i z := by
    unfold latticeStencil
    apply Finset.prod_congr rfl
    intro j _
    have time (s : ℝ) : N * (s + t) = N * s + (d.1 : ℝ) := by
      rw [mul_add, ht]
    have height (y : ℝ) (k : ℤ) :
        A * (y + x) + (θ : ℝ) * ((k + d.1 : ℤ) : ℝ) =
          A * y + (θ : ℝ) * k + (d.2 0 : ℝ) := by
      rw [Int.cast_add, mul_add A, hx]
      ring
    fin_cases j
    · change linearGridWeight (i 0 + d.1) (N * (z.1.2.1 + t)) =
        linearGridWeight (i 0) (N * z.1.2.1)
      rw [time, stationary_grid_weight_shift]
    · change linearGridWeight (i 1 + d.2 0)
          (A * (z.1.1 + x) + (θ : ℝ) * ((i 0 + d.1 : ℤ) : ℝ)) =
        linearGridWeight (i 1) (A * z.1.1 + (θ : ℝ) * i 0)
      rw [height, stationary_grid_weight_shift]
    · change linearGridWeight (i 2 + d.1) (N * (z.1.2.2.2 + t)) =
        linearGridWeight (i 2) (N * z.1.2.2.2)
      rw [time, stationary_grid_weight_shift]
    · change linearGridWeight (i 3 + d.2 0)
          (A * (z.1.2.2.1 + x) + (θ : ℝ) * ((i 2 + d.1 : ℤ) : ℝ)) =
        linearGridWeight (i 3) (A * z.1.2.2.1 + (θ : ℝ) * i 2)
      rw [height, stationary_grid_weight_shift]
  have vertex (k l : ℤ) : vtx (k + d.1) (l + d.2 0) = vtx k l + d := by
    apply Prod.ext
    · rfl
    · funext j
      fin_cases j
      rfl
  change latticeStencil n θ U (e i) q *
    latticeReward n g θ U w (vtx (i 0 + d.1) (i 1 + d.2 0)) (vtx (i 2 + d.1) (i 3 + d.2 0)) =
    latticeStencil n θ U i z *
      latticeReward n g θ U (CurvatureVariance.Infra.FPP.translate d w)
        (vtx (i 0) (i 1)) (vtx (i 2) (i 3))
  rw [hweight, vertex, vertex, stationary_reward_translate]

private theorem stationary_stencil_finite (n : ℕ+) (θ : Slope) (U : LatticeUnits)
    (z : R4up) : (Function.support fun i => latticeStencil n θ U i z).Finite := by
  let N := ((n : ℕ) : ℝ)
  let A := U.transverse * N ^ ((2 : ℝ) / 3)
  let T := |N * z.1.2.1| + |N * z.1.2.2.2| + 1
  let B : ℤ := ⌈T + |A * z.1.1| + |A * z.1.2.2.1| + |(θ : ℝ)| * T + 1⌉
  refine (Set.Finite.pi' fun _ : Fin 4 => finite_Icc (-B) B).subset ?_
  intro i hi j
  have hweight (k : Fin 4) :
      |(![N * z.1.2.1, A * z.1.1 + (θ : ℝ) * i 0,
        N * z.1.2.2.2, A * z.1.2.2.1 + (θ : ℝ) * i 2] : Fin 4 → ℝ) k - i k| < 1 := by
    by_contra! h
    apply hi
    unfold latticeStencil
    exact Finset.prod_eq_zero (Finset.mem_univ k) (max_eq_left (sub_nonpos.mpr h))
  have bound (p : ℤ) (r : ℝ) (h : |r - (p : ℝ)| < 1) : |(p : ℝ)| ≤ |r| + 1 := by
    have hle := abs_sub_abs_le_abs_sub (p : ℝ) r
    rw [abs_sub_comm (p : ℝ) r] at hle
    linarith only [hle, h]
  have h0 : |(i 0 : ℝ)| ≤ T := (bound _ _ (hweight 0)).trans
    (by dsimp [T]; linarith only [abs_nonneg (N * z.1.2.2.2)])
  have h2 : |(i 2 : ℝ)| ≤ T := (bound _ _ (hweight 2)).trans
    (by dsimp [T]; linarith only [abs_nonneg (N * z.1.2.1)])
  have hB := Int.le_ceil (T + |A * z.1.1| + |A * z.1.2.2.1| + |(θ : ℝ)| * T + 1)
  change _ ≤ (B : ℝ) at hB
  have hT : 0 ≤ T := by dsimp [T]; positivity
  have cap (y : ℝ) (k l : Fin 4) (hk : |(i k : ℝ)| ≤ T)
      (hy : |A * y| ≤ |A * z.1.1| + |A * z.1.2.2.1|)
      (hl : |A * y + (θ : ℝ) * i k - i l| < 1) : |(i l : ℝ)| ≤ (B : ℝ) := by
    apply (bound _ _ hl).trans
    have hm := mul_le_mul_of_nonneg_left hk (abs_nonneg (θ : ℝ))
    have hadd := abs_add_le (A * y) ((θ : ℝ) * i k)
    rw [abs_mul (θ : ℝ)] at hadd
    linarith only [hB, hT, hy, hm, hadd]
  have hj : |(i j : ℝ)| ≤ (B : ℝ) := by
    have hTB : T ≤ (B : ℝ) := le_trans (by
      linarith only [abs_nonneg (A * z.1.1), abs_nonneg (A * z.1.2.2.1),
        mul_nonneg (abs_nonneg (θ : ℝ)) hT]) hB
    fin_cases j
    · exact h0.trans hTB
    · exact cap _ 0 1 h0 (le_add_of_nonneg_right (abs_nonneg _)) (hweight 1)
    · exact h2.trans hTB
    · exact cap _ 2 3 h2 (le_add_of_nonneg_left (abs_nonneg _)) (hweight 3)
  exact ⟨by exact_mod_cast (abs_le.mp hj).1, by exact_mod_cast (abs_le.mp hj).2⟩

local instance : LocallyCompactSpace R4up :=
  (isOpen_lt
    (f := fun z : ℝ × ℝ × ℝ × ℝ => z.2.1)
    (g := fun z => z.2.2.2) (by fun_prop) (by fun_prop)).locallyCompactSpace

private theorem stationary_measurable_field (n : ℕ+) (g : SmoothSlopeCost) (θ : Slope)
    (U : LatticeUnits) : Measurable (latticeField n g θ U) := by
  classical
  refine ContinuousMap.measurable_iff_eval.mpr fun z => ?_
  let support := stationary_stencil_finite n θ U z
  let value := fun (w : Config 1) (i : Fin 4 → ℤ) =>
    latticeReward n g θ U w (vtx (i 0) (i 1)) (vtx (i 2) (i 3))
  change Measurable (fun w : Config 1 => ∑ᶠ i, latticeStencil n θ U i z * value w i)
  have heq (w : Config 1) : (∑ᶠ i, latticeStencil n θ U i z * value w i) =
      ∑ i ∈ support.toFinset, latticeStencil n θ U i z * value w i := by
    refine finsum_eq_sum_of_support_subset _ fun i hi => ?_
    change i ∈ support.toFinset
    rw [Set.Finite.mem_toFinset]
    exact fun h => hi (by simp [h])
  simp only [heq]
  refine Finset.measurable_sum _ fun i _ => measurable_const.mul ?_
  unfold value latticeReward
  exact (measurable_const.sub (CurvatureVariance.Infra.FPP.measurable_passageTime_real _ _)).div_const _

/-- An exact lattice translation leaves the whole interpolated law invariant. -/
theorem km4_latticeLaw_map_shift
    {F : Measure ℝ≥0} [IsProbabilityMeasure F]
    {P : Measure (Config 1)} [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (n : ℕ+) (g : SmoothSlopeCost) (θ : Slope) (U : LatticeUnits) (d : Vertex 1) :
    let q := latticeCoordinates n θ U d
    (latticeLaw P n g θ U).map (shiftField q.1 q.2) = latticeLaw P n g θ U := by
  let q := latticeCoordinates n θ U d
  let W := latticeField n g θ U
  have hW : Measurable W := stationary_measurable_field n g θ U
  have hS : Measurable (shiftField q.1 q.2) := (ContinuousMap.continuous_precomp _).measurable
  have hτ := CurvatureVariance.Infra.FPP.IsIIDWeights.measurePreserving_translate hP d
  have hcomp : shiftField q.1 q.2 ∘ W = W ∘ CurvatureVariance.Infra.FPP.translate d :=
    funext fun w => stationary_field_translate n g θ U w d
  apply ProbabilityMeasure.toMeasure_injective
  change (((latticeLaw P n g θ U).map (shiftField q.1 q.2)) : Measure Field) =
    (latticeLaw P n g θ U : Measure Field)
  change (P.map W).map (shiftField q.1 q.2) = P.map W
  rw [Measure.map_map hS hW, hcomp, ← Measure.map_map hW hτ.measurable, hτ.map_eq]

end FPPFluctuations.Landscape.Lattice
