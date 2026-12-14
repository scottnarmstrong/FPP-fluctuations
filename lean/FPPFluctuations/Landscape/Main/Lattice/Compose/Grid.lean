module

public import FPPFluctuations.Frozen.Landscape.Defs.LatticeLaw
public import FPPFluctuations.Landscape.Main.Lattice.Hits.Free
public import FPPFluctuations.Landscape.Main.Lattice.Nodal.Values
import FPPFluctuations.Curvature.Found.Useful.Basic
import CurvatureVariance.Infra.FPP.Model
import CurvatureVariance.Infra.FPP.Walks
import CurvatureVariance.Providers.AeExistsIsPathWalkCostEqPassageTime
import Mathlib.Combinatorics.SimpleGraph.Walk.Operations
import Mathlib.Algebra.BigOperators.Finprod

/-! Exact lattice composition at the first visit to the intermediate column
and the measurable field-law representation used at ls:954. -/

public section

namespace FPPFluctuations.Landscape.Lattice

open KPZDirectedLandscape MeasureTheory CurvatureVariance FPPLattice FPPCurvature Set
open CurvatureVariance.Infra.FPP
open scoped ENNReal NNReal

private theorem compose_tangent_add (g : SmoothSlopeCost) (θ : Slope) (u x v : Vertex 1) :
    tangentCost g θ (v - u) = tangentCost g θ (x - u) + tangentCost g θ (v - x) := by
  simp only [tangentCost, Prod.fst_sub, Prod.snd_sub, Pi.sub_apply, Int.cast_sub]
  ring

private theorem compose_first_column {u v : Vertex 1} (π : (latticeGraph 1).Walk u v)
    {k : ℤ} (hu : u.1 ≤ k) (hv : k ≤ v.1) :
    ∃ (x : Vertex 1) (p : (latticeGraph 1).Walk u x) (q : (latticeGraph 1).Walk x v),
      π = p.append q ∧ x.1 = k ∧ ∀ y ∈ p.support, y ≠ x → y.1 < k := by
  induction π with
  | nil =>
    refine ⟨_, .nil, .nil, rfl, le_antisymm hu hv, ?_⟩
    simp
  | @cons a b c e π ih =>
    by_cases heq : a.1 = k
    · exact ⟨a, .nil, .cons e π, rfl, heq, by simp⟩
    have hab : b.1 ≤ a.1 + 1 := by
      rcases latticeGraph_adj.mp e with h | h | ⟨j, h | h⟩ <;>
        rw [h] <;> simp only [Prod.fst_add, Prod.fst_sub] <;> omega
    obtain ⟨x, p, q, rfl, hx, hp⟩ := ih (by omega) hv
    refine ⟨x, .cons e p, q, rfl, hx, ?_⟩
    intro y hy hyx
    rcases List.mem_cons.mp hy with rfl | hy
    · omega
    · exact hp y hy hyx

theorem km4_compose_ae_attainment (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hU : UsefulLaw F)
    (hP : IsIIDWeights P F) :
    ∀ᵐ w ∂P, ∀ u v : Vertex 1, ∃ π : (latticeGraph 1).Walk u v,
      walkCost w π = passageTime w u v := by
  filter_upwards [CurvatureVariance.Providers.ae_exists_isPath_walkCost_eq_passageTime
    le_rfl F hU.assumptionW.2 P hP] with w hw
  intro u v
  obtain ⟨π, _, hπ⟩ := hw u v
  exact ⟨π, hπ⟩

/-- At the first visit to a column the attained cost splits into two free costs. -/
private theorem compose_cut {w : Config 1} {u v : Vertex 1} (π : (latticeGraph 1).Walk u v)
    (hπ : walkCost w π = passageTime w u v) {k : ℤ} (hu : u.1 ≤ k) (hv : k ≤ v.1) :
    ∃ x ∈ π.support, x.1 = k ∧
      (passageTime w u v : ℝ) = passageTime w u x + passageTime w x v := by
  obtain ⟨x, p, q, rfl, hx, _⟩ := compose_first_column π hu hv
  have hm : x ∈ (p.append q).support := by
    rw [SimpleGraph.Walk.mem_support_append_iff]
    exact Or.inl p.end_mem_support
  refine ⟨x, hm, hx, ?_⟩
  have heq : passageTime w u v = passageTime w u x + passageTime w x v := by
    apply le_antisymm (passageTime_triangle w u x v)
    rw [← hπ, walkCost_append]
    exact add_le_add (passageTime_le_walkCost w p) (passageTime_le_walkCost w q)
  exact_mod_cast heq

/-- The triangle inequality gives the upper bound for every intermediate site. -/
theorem km4_compose_reward_le (n : ℕ+) (g : SmoothSlopeCost) (θ : Slope) (U : LatticeUnits)
    (w : Config 1) (a b c : Vertex 1) :
    latticeReward n g θ U w a b + latticeReward n g θ U w b c ≤
      latticeReward n g θ U w a c := by
  have ht : (passageTime w a c : ℝ) ≤ passageTime w a b + passageTime w b c := by
    exact_mod_cast passageTime_triangle w a b c
  have hd : 0 < U.height * ((n : ℕ) : ℝ) ^ ((1 : ℝ) / 3) :=
    mul_pos U.height_pos (Real.rpow_pos_of_pos (by positivity) _)
  simp only [latticeReward, compose_tangent_add g θ a b c, ← add_div]
  exact div_le_div_of_nonneg_right (by linarith only [ht]) hd.le

/-- At the first hit of the cutting column the reward bound is exact. -/
theorem km4_compose_reward_cut (n : ℕ+) (g : SmoothSlopeCost) (θ : Slope) (U : LatticeUnits)
    {w : Config 1} {a c : Vertex 1} (π : (latticeGraph 1).Walk a c)
    (hπ : walkCost w π = passageTime w a c) {k : ℤ} (ha : a.1 ≤ k) (hc : k ≤ c.1) :
    ∃ b ∈ π.support, b.1 = k ∧ latticeReward n g θ U w a c =
      latticeReward n g θ U w a b + latticeReward n g θ U w b c := by
  obtain ⟨b, hb, hcol, hcost⟩ := compose_cut π hπ ha hc
  refine ⟨b, hb, hcol, ?_⟩
  simp only [latticeReward, compose_tangent_add g θ a b c, hcost, ← add_div]
  congr 1
  ring

private theorem compose_stencil_finite (n : ℕ+) (θ : Slope) (U : LatticeUnits)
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

theorem km4_compose_measurable_field (n : ℕ+) (g : SmoothSlopeCost) (θ : Slope)
    (U : LatticeUnits) : Measurable (latticeField n g θ U) := by
  classical
  refine ContinuousMap.measurable_iff_eval.mpr fun z => ?_
  let support := compose_stencil_finite n θ U z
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


theorem km4_compose_measure_latticeLaw (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (n : ℕ+) (g : SmoothSlopeCost) (θ : Slope) (U : LatticeUnits)
    {E : Set Field} (hE : MeasurableSet E) :
    (latticeLaw P n g θ U : Measure Field) E = P (latticeField n g θ U ⁻¹' E) := by
  change (P.map (latticeField n g θ U)) E = _
  exact Measure.map_apply (km4_compose_measurable_field n g θ U) hE

/-- The chord slope differs from the chart slope by the scaled transverse increment
divided by the horizontal increment. -/
theorem km4_compose_chord (n : ℕ+) (θ : Slope) (U : LatticeUnits)
    {a c : Vertex 1} (hac : a.1 < c.1) :
    let N := ((n : ℕ) : ℝ)
    let xy := latticeCoordinates n θ U
    ((c - a).2 0 : ℝ) / (c - a).1 - (θ : ℝ) =
      (U.transverse / N ^ ((1 : ℝ) / 3)) *
        (((xy c).1 - (xy a).1) / ((xy c).2 - (xy a).2)) := by
  dsimp only
  let N := ((n : ℕ) : ℝ)
  let A := U.transverse * N ^ ((2 : ℝ) / 3)
  have hn : 0 < N := by dsimp [N]; positivity
  have ha : 0 < A := mul_pos U.transverse_pos (Real.rpow_pos_of_pos hn _)
  have hca : (a.1 : ℝ) < c.1 := by exact_mod_cast hac
  have he : N ^ ((2 : ℝ) / 3) * N ^ ((1 : ℝ) / 3) = N := by
    rw [← Real.rpow_add hn, show (2 : ℝ) / 3 + 1 / 3 = 1 by norm_num, Real.rpow_one]
  change ((c - a).2 0 : ℝ) / (c - a).1 - (θ : ℝ) =
    (U.transverse / N ^ ((1 : ℝ) / 3)) *
      ((((c.2 0 : ℝ) - (θ : ℝ) * c.1) / A -
        ((a.2 0 : ℝ) - (θ : ℝ) * a.1) / A) / ((c.1 : ℝ) / N - (a.1 : ℝ) / N))
  simp only [Prod.snd_sub, Pi.sub_apply, Prod.fst_sub, Int.cast_sub, ← sub_div]
  have hpos : 0 < N ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos hn _
  have hfactor : U.transverse / N ^ ((1 : ℝ) / 3) * N = A := by
    calc
      _ = (U.transverse / N ^ ((1 : ℝ) / 3)) *
          (N ^ ((2 : ℝ) / 3) * N ^ ((1 : ℝ) / 3)) := congrArg (_ * ·) he.symm
      _ = _ := by dsimp only [A]; field_simp
  calc
    _ = ((c.2 0 : ℝ) - (θ : ℝ) * c.1 - ((a.2 0 : ℝ) - (θ : ℝ) * a.1)) /
        ((c.1 : ℝ) - a.1) := by field_simp [sub_ne_zero.mpr hca.ne']; ring
    _ = _ := by
      rw [div_div_eq_mul_div, ← mul_div_assoc, mul_comm (_ / A) N, ← mul_assoc,
        hfactor, mul_div_cancel₀ _ ha.ne']

/-- In characteristic coordinates the chord is the straight interpolant of the two ends. -/
theorem km4_compose_hit_coordinate (n : ℕ+) (θ : Slope) (U : LatticeUnits)
    {a b c : Vertex 1} (hab : a.1 < b.1) (hbc : b.1 < c.1) :
    let A := U.transverse * ((n : ℕ) : ℝ) ^ ((2 : ℝ) / 3)
    let xy := latticeCoordinates n θ U
    let l := ((b - a).1 : ℝ) / (c - a).1
    let q := ((c - a).2 0 : ℝ) / (c - a).1
    (xy b).1 = (1 - l) * (xy a).1 + l * (xy c).1 + transverseOffset q (b - a) / A := by
  let A := U.transverse * ((n : ℕ) : ℝ) ^ ((2 : ℝ) / 3)
  have hA : 0 < A := mul_pos U.transverse_pos (Real.rpow_pos_of_pos (by positivity) _)
  have hc : (a.1 : ℝ) < c.1 := by exact_mod_cast hab.trans hbc
  have hc' : (c.1 : ℝ) - a.1 ≠ 0 := sub_ne_zero.mpr hc.ne'
  simp only [latticeCoordinates, transverseOffset, Prod.fst_sub, Prod.snd_sub, Pi.sub_apply,
    Int.cast_sub]
  change _ / A = (1 - _) * (_ / A) + _ * (_ / A) + _ / A
  field_simp
  ring

end FPPFluctuations.Landscape.Lattice
