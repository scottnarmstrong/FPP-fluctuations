module

public import Mathlib.Topology.ContinuousMap.SecondCountableSpace
public import FPPFluctuations.Frozen.Landscape.Defs.GridInterp
public import FPPFluctuations.Frozen.Landscape.Defs.InstLocallyCompactSpaceR4up
public import FPPFluctuations.Frozen.Landscape.Defs.LatticeCoordinates
public import FPPFluctuations.Frozen.Landscape.Defs.InstMeasurableSpaceNonemptyCompactsPlane
public import FPPFluctuations.Frozen.Landscape.Defs.InstBorelSpaceNonemptyCompactsPlane
public import FPPFluctuations.Frozen.Landscape.Defs.IsNearGeodesic
public import FPPFluctuations.Frozen.Landscape.Defs.NearGeodesicSet
public import FPPFluctuations.Frozen.Landscape.Defs.WalkColumnTrace
public import FPPFluctuations.Frozen.Landscape.Defs.IsUniqueGeodesic
public import FPPFluctuations.Frozen.Landscape.Defs.LatticeReward
public import FPPFluctuations.Landscape.Main.Lattice.Chart.Coordinates
public import CurvatureVariance.Infra.FPP.Walks

/-! Visits of near-geodesic walks: splitting at a visit and at a return to a column, and the
rewards of the two parts (landscape.tex lines 1107–1126). -/

@[expose] public section

open CurvatureVariance CurvatureVariance.Infra.FPP SimpleGraph

namespace FPPFluctuations.Landscape.NearGeodesics

open FPPFluctuations.Landscape.Lattice

/-- The vertices visited by the walks of `eq:neargeo`. -/
def nearVisits (n : ℕ+) (U : LatticeUnits) (w : Config 1) (u v : Vertex 1) (ε : ℝ) :
    Set (Vertex 1) :=
  {z | ∃ p : (latticeGraph 1).Walk u v, IsNearGeodesic n U w ε p ∧ z ∈ p.support}

/-- The scaled reward of a walk. -/
noncomputable def walkReward (n : ℕ+) (g : SmoothSlopeCost) (θ : Slope) (U : LatticeUnits)
    (w : Config 1) {u v : Vertex 1} (p : (latticeGraph 1).Walk u v) : ℝ :=
  (tangentCost g θ (v - u) - (walkCost w p : ℝ)) / (U.height * ((n : ℕ) : ℝ) ^ ((1 : ℝ) / 3))

theorem scale_pos (n : ℕ+) (U : LatticeUnits) :
    0 < U.height * ((n : ℕ) : ℝ) ^ ((1 : ℝ) / 3) :=
  mul_pos U.height_pos (Real.rpow_pos_of_pos (by positivity) _)

theorem tangentCost_split (g : SmoothSlopeCost) (θ : Slope) (u x v : Vertex 1) :
    tangentCost g θ (v - u) = tangentCost g θ (x - u) + tangentCost g θ (v - x) := by
  simp only [tangentCost, Prod.fst_sub, Prod.snd_sub, Pi.sub_apply, Int.cast_sub]
  ring

theorem walkReward_append (n : ℕ+) (g : SmoothSlopeCost) (θ : Slope) (U : LatticeUnits)
    (w : Config 1) {u x v : Vertex 1} (p : (latticeGraph 1).Walk u x)
    (q : (latticeGraph 1).Walk x v) :
    walkReward n g θ U w (p.append q) = walkReward n g θ U w p + walkReward n g θ U w q := by
  simp only [walkReward, walkCost_append, NNReal.coe_add, tangentCost_split g θ u x v]
  ring

theorem walkReward_le_latticeReward (n : ℕ+) (g : SmoothSlopeCost) (θ : Slope) (U : LatticeUnits)
    (w : Config 1) {u v : Vertex 1} (p : (latticeGraph 1).Walk u v) :
    walkReward n g θ U w p ≤ latticeReward n g θ U w u v := by
  have h : (passageTime w u v : ℝ) ≤ walkCost w p := by exact_mod_cast passageTime_le_walkCost w p
  exact div_le_div_of_nonneg_right (by linarith only [h]) (scale_pos n U).le

/-- A near-geodesic walk loses at most `ε` scaled units. -/
theorem latticeReward_sub_le_walkReward {n : ℕ+} (g : SmoothSlopeCost) (θ : Slope)
    {U : LatticeUnits} {w : Config 1} {u v : Vertex 1} {ε : ℝ}
    {p : (latticeGraph 1).Walk u v} (hp : IsNearGeodesic n U w ε p) :
    latticeReward n g θ U w u v - ε ≤ walkReward n g θ U w p := by
  have hs := scale_pos n U
  unfold IsNearGeodesic at hp
  rw [mul_assoc] at hp
  rw [latticeReward, walkReward, sub_le_iff_le_add, div_add' _ _ _ hs.ne']
  exact div_le_div_of_nonneg_right (by linarith only [hp]) hs.le

/-- Every visit splits its walk. -/
theorem exists_split {u v z : Vertex 1} {p : (latticeGraph 1).Walk u v} (hz : z ∈ p.support) :
    ∃ (a : (latticeGraph 1).Walk u z) (b : (latticeGraph 1).Walk z v), p = a.append b := by
  classical
  exact ⟨p.takeUntil z hz, p.dropUntil z hz, (p.take_spec hz).symm⟩

/-- A walk between two sides of a column splits at a visit to it. -/
theorem exists_column_split {u v : Vertex 1} (p : (latticeGraph 1).Walk u v) {m : ℤ}
    (hu : u.1 ≤ m) (hv : m ≤ v.1) :
    ∃ (x : Vertex 1) (a : (latticeGraph 1).Walk u x) (b : (latticeGraph 1).Walk x v),
      p = a.append b ∧ x.1 = m := by
  induction p with
  | nil => exact ⟨_, .nil, .nil, rfl, le_antisymm hu hv⟩
  | @cons a b c e p ih =>
    by_cases heq : a.1 = m
    · exact ⟨a, .nil, .cons e p, rfl, heq⟩
    have hab : b.1 ≤ a.1 + 1 := by
      rcases latticeGraph_adj.mp e with h | h | ⟨j, h | h⟩ <;>
        rw [h] <;> simp only [Prod.fst_add, Prod.fst_sub] <;> omega
    obtain ⟨x, q, r, rfl, hx⟩ := ih (by omega) hv
    exact ⟨x, .cons e q, r, rfl, hx⟩

/-- Every intermediate column is visited. -/
theorem exists_mem_support_column {u v : Vertex 1} (p : (latticeGraph 1).Walk u v) {m : ℤ}
    (hu : u.1 ≤ m) (hv : m ≤ v.1) : ∃ z ∈ p.support, z.1 = m := by
  obtain ⟨x, a, b, rfl, hx⟩ := exists_column_split p hu hv
  exact ⟨x, (Walk.mem_support_append_iff _ _).2 (Or.inl a.end_mem_support), hx⟩

/-- A visit to the left of the start lies on a prefix that returns to the first column. -/
theorem exists_return_start {u v z : Vertex 1} {p : (latticeGraph 1).Walk u v}
    (hz : z ∈ p.support) (hzu : z.1 ≤ u.1) (huv : u.1 ≤ v.1) :
    ∃ (x : Vertex 1) (a : (latticeGraph 1).Walk u x) (b : (latticeGraph 1).Walk x v),
      p = a.append b ∧ x.1 = u.1 ∧ z ∈ a.support := by
  obtain ⟨a, b, rfl⟩ := exists_split hz
  obtain ⟨x, c, d, rfl, hx⟩ := exists_column_split b hzu huv
  exact ⟨x, a.append c, d, Walk.append_assoc _ _ _, hx,
    (Walk.mem_support_append_iff _ _).2 (Or.inl a.end_mem_support)⟩

/-- A visit to the right of the end lies on a suffix that starts on the last column. -/
theorem exists_return_end {u v z : Vertex 1} {p : (latticeGraph 1).Walk u v}
    (hz : z ∈ p.support) (hzv : v.1 ≤ z.1) (huv : u.1 ≤ v.1) :
    ∃ (x : Vertex 1) (a : (latticeGraph 1).Walk u x) (b : (latticeGraph 1).Walk x v),
      p = a.append b ∧ x.1 = v.1 ∧ z ∈ b.support := by
  obtain ⟨a, b, rfl⟩ := exists_split hz
  obtain ⟨x, c, d, rfl, hx⟩ := exists_column_split a huv hzv
  exact ⟨x, c, d.append b, (Walk.append_assoc _ _ _).symm, hx,
    (Walk.mem_support_append_iff _ _).2 (Or.inl d.end_mem_support)⟩

/-- A visit costs at most the whole walk, from either end. -/
theorem passageTime_le_of_mem {w : Config 1} {u v z : Vertex 1} {p : (latticeGraph 1).Walk u v}
    (hz : z ∈ p.support) (side : Bool) :
    passageTime w (if side then u else v) z ≤ walkCost w p := by
  obtain ⟨a, b, rfl⟩ := exists_split hz
  rw [walkCost_append]
  cases side
  · exact (passageTime_symm w v z).le.trans ((passageTime_le_walkCost w b).trans le_add_self)
  · exact (passageTime_le_walkCost w a).trans le_self_add

theorem coordinates_fst_sub (n : ℕ+) (θ : Slope) (U : LatticeUnits) (u v : Vertex 1) :
    (latticeCoordinates n θ U v).1 - (latticeCoordinates n θ U u).1 =
      transverseOffset θ (v - u) / (U.transverse * ((n : ℕ) : ℝ) ^ ((2 : ℝ) / 3)) := by
  simp only [latticeCoordinates, transverseOffset, Prod.fst_sub, Prod.snd_sub, Pi.sub_apply,
    Int.cast_sub]
  ring

end FPPFluctuations.Landscape.NearGeodesics

end
