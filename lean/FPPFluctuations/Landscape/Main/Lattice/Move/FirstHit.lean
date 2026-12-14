module

public import FPPFluctuations.Frozen.Landscape.Defs.TangentCost
public import FPPFluctuations.Landscape.Main.Lattice.Chart.Coordinates
public import FPPFluctuations.Landscape.Main.Lattice.Hits.Free
import FPPFluctuations.Curvature.Found.Useful.Basic
import FPPFluctuations.Lattice.StrictCmp.Passage
import CurvatureVariance.Providers.AeExistsIsPathWalkCostEqPassageTime
import Mathlib.Combinatorics.SimpleGraph.Walk.Operations

/-! Free geodesic cuts and comparison through two competing prefixes (ls:918–924). -/

@[expose] public section

namespace FPPFluctuations.Landscape.Lattice

open MeasureTheory CurvatureVariance FPPLattice FPPCurvature
open CurvatureVariance.Infra.FPP
open scoped ENNReal NNReal

/-- The passage time after subtraction of the supporting linear functional. -/
noncomputable def km4MoveCost (g : SmoothSlopeCost) (θ : Slope) (w : Config 1)
    (u v : Vertex 1) : ℝ :=
  (passageTime w u v : ℝ) - tangentCost g θ (v - u)

theorem km4_move_measurable_cost (g : SmoothSlopeCost) (θ : Slope) (u v : Vertex 1) :
    Measurable (fun w => km4MoveCost g θ w u v) :=
  (measurable_passageTime_real u v).sub measurable_const

theorem km4_move_offset_sub (θ : ℝ) (u v : Vertex 1) :
    transverseOffset θ (v - u) = transverseOffset θ v - transverseOffset θ u := by
  simp only [transverseOffset, Prod.fst_sub, Prod.snd_sub, Pi.sub_apply, Int.cast_sub]
  ring

private theorem move_support_comp (g : SmoothSlopeCost) (θ : Slope) (u x v : Vertex 1) :
    tangentCost g θ (v - u) = tangentCost g θ (x - u) + tangentCost g θ (v - x) := by
  simp only [tangentCost, Prod.fst_sub, Prod.snd_sub, Pi.sub_apply, Int.cast_sub]
  ring

private theorem move_first_column {u v : Vertex 1} (π : (latticeGraph 1).Walk u v)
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

theorem km4_move_ae_attainment (F : Measure ℝ≥0) [IsProbabilityMeasure F]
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
theorem km4_move_cut {w : Config 1} {u v : Vertex 1} (π : (latticeGraph 1).Walk u v)
    (hπ : walkCost w π = passageTime w u v) {k : ℤ} (hu : u.1 ≤ k) (hv : k ≤ v.1) :
    ∃ x ∈ π.support, x.1 = k ∧
      (passageTime w u v : ℝ) = passageTime w u x + passageTime w x v := by
  obtain ⟨x, p, q, rfl, hx, _⟩ := move_first_column π hu hv
  have hm : x ∈ (p.append q).support := by
    rw [SimpleGraph.Walk.mem_support_append_iff]
    exact Or.inl p.end_mem_support
  refine ⟨x, hm, hx, ?_⟩
  have heq : passageTime w u v = passageTime w u x + passageTime w x v := by
    apply le_antisymm (passageTime_triangle w u x v)
    rw [← hπ, walkCost_append]
    exact add_le_add (passageTime_le_walkCost w p) (passageTime_le_walkCost w q)
  exact_mod_cast heq

/-- Replacing a departure prefix leaves the suffix and its supporting cost unchanged. -/
theorem km4_move_cross (g : SmoothSlopeCost) (θ : Slope) (w : Config 1)
    (u u' x v : Vertex 1)
    (hx : (passageTime w u v : ℝ) = passageTime w u x + passageTime w x v) :
    km4MoveCost g θ w u' v - km4MoveCost g θ w u v ≤
      km4MoveCost g θ w u' x - km4MoveCost g θ w u x := by
  have ht : (passageTime w u' v : ℝ) ≤ passageTime w u' x + passageTime w x v := by
    exact_mod_cast passageTime_triangle w u' x v
  simp only [km4MoveCost, move_support_comp g θ u x v, move_support_comp g θ u' x v]
  linarith only [hx, ht]

theorem km4_move_thirds {l : ℝ} (hl : 0 ≤ l) :
    (l ^ ((1 : ℝ) / 3)) ^ 3 = l ∧ (l ^ ((1 : ℝ) / 3)) ^ 2 = l ^ ((2 : ℝ) / 3) := by
  constructor <;> rw [← Real.rpow_mul_natCast hl] <;> norm_num

theorem km4_move_chord {θ : Slope} {u v : Vertex 1} {D δ R q : ℝ}
    (hD : 0 < D) (hδ : 0 < δ) (hR : 1 ≤ R) (hq : 0 < q)
    (hlarge : 4 * D * R ≤ δ * q) (hlo : δ * q ^ 3 ≤ ((v - u).1 : ℝ))
    (hy : |transverseOffset θ (v - u)| ≤ D * R * q ^ 2) :
    let τ := ((v - u).2 0 : ℝ) / (v - u).1
    |τ - θ| ≤ (D * R / δ) / q ∧ |τ| ≤ 5 / 4 := by
  intro τ
  let d := ((v - u).1 : ℝ)
  have hd : 0 < d := (by positivity : 0 < δ * q ^ 3).trans_le hlo
  have he : τ - θ = transverseOffset θ (v - u) / d := by
    change ((v - u).2 0 : ℝ) / d - θ = (((v - u).2 0 : ℝ) - θ * d) / d
    rw [sub_div, mul_div_cancel_right₀ _ hd.ne']
  have hh : |τ - θ| ≤ (D * R / δ) / q := by
    rw [he, abs_div, abs_of_pos hd]
    calc
      _ ≤ D * R * q ^ 2 / (δ * q ^ 3) := div_le_div₀ (by positivity) hy (by positivity) hlo
      _ = _ := by field_simp
  have hh' : (D * R / δ) / q ≤ 1 / 4 := by
    rw [div_le_iff₀ hq, div_le_iff₀ hδ]
    linarith only [hlarge]
  refine ⟨hh, ?_⟩
  have hab : |(θ : ℝ)| ≤ 1 := abs_le.mpr θ.property
  have ht := abs_add_le (τ - θ) (θ : ℝ)
  rw [sub_add_cancel] at ht
  linarith only [ht, hh, hh', hab]

theorem km4_move_hit_offset {θ : Slope} {τ l q K R z : ℝ} {a x : Vertex 1} {s : ℕ}
    (hl : 1 ≤ l) (hq : 0 < q) (hK : 0 < K) (hR : 1 ≤ R) (hz : 1 ≤ z)
    (hsize : l ^ ((1 : ℝ) / 3) ≤ K * q) (hs : (s : ℝ) ≤ 3 * l)
    (hx : x.1 = a.1 + s) {d : ℝ} (hd : 0 ≤ d)
    (hτ : |τ - θ| ≤ (d * R) / q)
    (hgood : |transverseOffset τ (x - a)| ≤ z * s ^ ((2 : ℝ) / 3)) :
    |transverseOffset θ (x - a)| ≤ (3 + 3 * d * K) * ((1 + R) * z) * l ^ ((2 : ℝ) / 3) := by
  let L := l ^ ((1 : ℝ) / 3)
  obtain ⟨hL3, hL2⟩ := km4_move_thirds (zero_le_one.trans hl)
  have hL : 0 < L := by dsimp [L]; positivity
  have hs' : (s : ℝ) ^ ((2 : ℝ) / 3) ≤ 3 * L ^ 2 := by
    refine (Real.rpow_le_rpow (Nat.cast_nonneg _) hs (by norm_num)).trans ?_
    rw [Real.mul_rpow (by norm_num) (by positivity), hL2]
    exact mul_le_mul_of_nonneg_right
      (by simpa only [Real.rpow_one] using (Real.rpow_le_rpow_of_exponent_le
        (by norm_num : (1 : ℝ) ≤ 3) (by norm_num : (2 : ℝ) / 3 ≤ 1))) (by positivity)
  have he : transverseOffset θ (x - a) =
      transverseOffset τ (x - a) + (τ - θ) * (s : ℝ) := by
    simp only [transverseOffset, Prod.fst_sub, hx, add_sub_cancel_left, Int.cast_natCast]
    ring
  have hprod : |τ - θ| * (s : ℝ) ≤ 3 * d * R * K * L ^ 2 := calc
    _ ≤ (d * R / q) * (3 * l) :=
      mul_le_mul hτ hs (Nat.cast_nonneg _) (by positivity)
    _ = (3 * d * R) * (L / q) * L ^ 2 := by rw [← hL3]; dsimp only [L]; ring
    _ ≤ _ := by
      have hh := (div_le_iff₀ hq).mpr hsize
      nlinarith only [mul_le_mul_of_nonneg_left hh (show 0 ≤ 3 * d * R * L ^ 2 by positivity)]
  rw [he, ← hL2]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul (τ - θ), abs_of_nonneg (show 0 ≤ (s : ℝ) from Nat.cast_nonneg s)]
  have hr : z ≤ (1 + R) * z := le_mul_of_one_le_left (by positivity) (by linarith)
  have hrR : R ≤ (1 + R) * z :=
    (by linarith : R ≤ 1 + R).trans (le_mul_of_one_le_right (by positivity) hz)
  nlinarith only [hprod, hgood, mul_le_mul_of_nonneg_left hs' (show 0 ≤ z by positivity),
    mul_le_mul_of_nonneg_right hr (show 0 ≤ 3 * L ^ 2 by positivity),
    mul_le_mul_of_nonneg_right hrR (show 0 ≤ 3 * d * K * L ^ 2 by positivity)]

theorem km4_move_window_bound {g : SmoothSlopeCost} {θ : Slope} {w : Config 1}
    {a x : Vertex 1} {C l r K Z h : ℝ} (hC : 0 < C) (hl : 1 ≤ l) (hr : 1 ≤ r)
    (hK : 0 < K) (hZ : 1 ≤ Z) (hZr : Z ≤ r)
    (hy : |transverseOffset θ (x - a)| ≤ K * r * l ^ ((2 : ℝ) / 3))
    (ha : |transverseOffset θ a - h| ≤ K * r * l ^ ((2 : ℝ) / 3))
    (hx : |transverseOffset θ x - h| ≤ K * r * l ^ ((2 : ℝ) / 3))
    (hw : |km4MoveCost g θ w a x| ≤ C * (transverseOffset θ (x - a)) ^ 2 / l +
      C * l ^ ((1 : ℝ) / 3) *
        (Z + Real.log (2 + (|transverseOffset θ a - h| + |transverseOffset θ x - h|) /
          l ^ ((2 : ℝ) / 3))) ^ C) :
    |km4MoveCost g θ w a x| ≤
      C * (K ^ 2 + (2 + 2 * K) ^ C) * r ^ (max 2 C) * l ^ ((1 : ℝ) / 3) := by
  let L := l ^ ((1 : ℝ) / 3)
  let W := l ^ ((2 : ℝ) / 3)
  let V := 2 + (|transverseOffset θ a - h| + |transverseOffset θ x - h|) / W
  obtain ⟨hL3, hL2⟩ := km4_move_thirds (zero_le_one.trans hl)
  have hL : 0 < L := by dsimp [L]; positivity
  have hW : 0 < W := by dsimp [W]; positivity
  have hV : 1 ≤ V := by
    dsimp [V]
    linarith only [show 0 ≤ (|transverseOffset θ a - h| +
      |transverseOffset θ x - h|) / W by positivity]
  have hVhi : V ≤ 2 + 2 * K * r := by
    dsimp [V]
    have h := (div_le_iff₀ hW).mpr
      (show |transverseOffset θ a - h| + |transverseOffset θ x - h| ≤ (2 * K * r) * W by
        linarith only [ha, hx])
    linarith only [h]
  have hlog : Z + Real.log V ≤ (2 + 2 * K) * r := by
    nlinarith only [hZr, hVhi, hr, Real.log_le_sub_one_of_pos (zero_lt_one.trans_le hV)]
  have hpow : (Z + Real.log V) ^ C ≤ (2 + 2 * K) ^ C * r ^ (max 2 C) := calc
    _ ≤ ((2 + 2 * K) * r) ^ C :=
      Real.rpow_le_rpow (by linarith only [hZ, Real.log_nonneg hV]) hlog hC.le
    _ = (2 + 2 * K) ^ C * r ^ C := Real.mul_rpow (by positivity) (by positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hr (le_max_right _ _)) (by positivity)
  have hquad : (transverseOffset θ (x - a)) ^ 2 / l ≤ K ^ 2 * r ^ (max 2 C) * L := calc
    _ ≤ (K * r * W) ^ 2 / l := by
      rw [← sq_abs (transverseOffset θ (x - a))]
      exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hy 2) (by positivity)
    _ = K ^ 2 * r ^ 2 * L := by
      rw [← show L ^ 2 = W from hL2, ← show L ^ 3 = l from hL3]
      field_simp
    _ ≤ _ := by
      have hh : r ^ (2 : ℕ) ≤ r ^ max 2 C := by
        exact_mod_cast Real.rpow_le_rpow_of_exponent_le hr (le_max_left (2 : ℝ) C)
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh (sq_nonneg K)) hL.le
  exact hw.trans (by
    change C * (transverseOffset θ (x - a)) ^ 2 / l + C * L * (Z + Real.log V) ^ C ≤ _
    rw [mul_div_assoc]
    calc
      _ ≤ C * (K ^ 2 * r ^ max 2 C * L) + C * L * ((2 + 2 * K) ^ C * r ^ max 2 C) :=
        add_le_add (mul_le_mul_of_nonneg_left hquad hC.le)
          (mul_le_mul_of_nonneg_left hpow (by positivity))
      _ = _ := by change _ = C * (K ^ 2 + (2 + 2 * K) ^ C) * r ^ max 2 C * L; ring)

end FPPFluctuations.Landscape.Lattice
