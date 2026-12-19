module

public import FPPFluctuations.Landscape.NearGeodesics.Walks
public import FPPFluctuations.Curvature.Found.Useful.Defs
public import CurvatureVariance.Statements.Weights.IsIIDWeights
public import CurvatureVariance.Statements.TimeConstant.IsTimeConstant
import CurvatureVariance.Infra.FPP.CheapPaths
import CurvatureVariance.Statements.Inputs.MeasureExistsIsPathWalkCostLtLe
import FPPFluctuations.Curvature.Found.Useful.Basic
import FPPFluctuations.Landscape.Main.Lattice.Walk.Tail

/-! Excursions outside the strip stay within `O(n^{1/3})` sites of the endpoints: the bound at
unit scale for the returns to a column, and a linear lower bound for the passage time to all
distant sites (landscape.tex lines 1124–1126). -/

public section

open MeasureTheory ProbabilityTheory Filter Set CurvatureVariance FPPLattice FPPCurvature
open CurvatureVariance.Infra.FPP
open scoped ENNReal NNReal Topology

namespace FPPFluctuations.Landscape.NearGeodesics

open FPPFluctuations.Landscape.Lattice

/-- A walk between two sites of one column, starting (or ending) at `o`, whose unscaled reward
beats the envelope `B - c |Δ|`. -/
@[expose] def loopBad (g : SmoothSlopeCost) (θ : Slope) (side : Bool) (o : Vertex 1) (B c : ℝ) :
    Set (Config 1) :=
  {w | ∃ (u v : Vertex 1) (p : (latticeGraph 1).Walk u v), (if side then u else v) = o ∧
    u.1 = v.1 ∧ B - c * |transverseOffset θ (v - u)| <
      tangentCost g θ (v - u) - (walkCost w p : ℝ)}

/-- Some site at distance at least `N` is reached from `o` at cost below `a N`. -/
@[expose] def ballBad (o : Vertex 1) (a : ℝ) (N : ℕ) : Set (Config 1) :=
  {w | ∃ z : Vertex 1, N ≤ l1Dist o z ∧ (passageTime w o z : ℝ) < a * N}

theorem exists_loop_envelope
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (hU : UsefulLaw F) (hP : IsIIDWeights P F) (g : SmoothSlopeCost) (hg : IsTimeConstant P g.1)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ B c : ℝ, 0 < B ∧ 0 < c ∧ ∀ (θ : Slope) (side : Bool) (o : Vertex 1),
      P (loopBad g θ side o B c) ≤ ENNReal.ofReal ε := by
  obtain ⟨c, C, hc, hC, hwalk⟩ := km4_walk_window F P hU hP g hg
  have hlim : Tendsto (fun k : ℕ => C * Real.exp (-(c * k))) atTop (𝓝 0) := by
    have h := (Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_natCast_atTop_atTop.const_mul_atTop hc)).const_mul C
    rwa [mul_zero] at h
  obtain ⟨k, hk, hkε⟩ := ((eventually_ge_atTop 1).and (hlim.eventually_le_const hε)).exists
  have hk₁ : (1 : ℝ) ≤ k := by exact_mod_cast hk
  refine ⟨C * k, c, mul_pos hC (zero_lt_one.trans_le hk₁), hc, fun θ side o => ?_⟩
  refine (measure_mono ?_).trans ((hwalk θ 1 o.1 (transverseOffset θ o) k le_rfl hk₁ side).trans
    (ENNReal.ofReal_le_ofReal hkε))
  rintro w ⟨u, v, p, rfl, hcol, hbad⟩
  refine ⟨u, v, p, ⟨le_rfl, by linarith, le_rfl, by rw [Real.one_rpow]; linarith⟩, ?_⟩
  have h₀ : (((v - u).1 : ℤ) : ℝ) = 0 := by rw [Prod.fst_sub, hcol, sub_self, Int.cast_zero]
  rw [h₀]
  simpa using hbad

theorem exists_ball_bound
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hU : UsefulLaw F) (hP : IsIIDWeights P F) :
    ∃ a C : ℝ, 0 < a ∧ 0 < C ∧ ∀ (o : Vertex 1) (N : ℕ), 1 ≤ N →
      P (ballBad o a N) ≤ ENNReal.ofReal (Real.exp (-(C * N))) := by
  classical
  obtain ⟨a, C, ha, hC, h⟩ := measure_exists_isPath_walkCost_lt_le le_rfl F hU.assumptionW.2
  refine ⟨a, C, ha, hC, fun o N hN => ?_⟩
  let Q : ℕ → ℝ → Prop := fun l x => N ≤ l ∧ x < a * N
  have hQ (k : ℕ) : MeasurableSet {x : ℝ | Q k x} :=
    (MeasurableSet.const _).inter measurableSet_Iio
  have hsub : ballBad o a N ⊆ pathEvent o Q := by
    rintro w ⟨z, hz, hT⟩
    have hT' : passageTime w o z < (a * N).toNNReal := by
      rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ (by positivity)]
      exact hT
    have : Nonempty ((latticeGraph 1).Walk o z) := nonempty_walk o z
    obtain ⟨p, hp⟩ := exists_lt_of_ciInf_lt hT'
    refine ⟨z, p.bypass, p.bypass_isPath, hz.trans (l1Dist_le_length _), ?_⟩
    have h₁ := (walkCost_bypass_le w p).trans_lt hp
    rwa [← NNReal.coe_lt_coe, Real.coe_toNNReal _ (by positivity)] at h₁
  refine (measure_mono hsub).trans ((measure_pathEvent_le
    (fun b => IsIIDWeights.measurePreserving_translate hP b) o hQ).trans ?_)
  exact h P hP N hN

/-- A loop with bounded loss stays within a bounded cost. -/
theorem loop_cost_le {g : SmoothSlopeCost} {θ : Slope} {side : Bool} {o : Vertex 1} {B c G L : ℝ}
    {w : Config 1} (hc : 0 < c) (hG : |slopeTilt g θ| ≤ G)
    (hw : w ∉ loopBad g θ side o B c) {u v : Vertex 1} (p : (latticeGraph 1).Walk u v)
    (ho : (if side then u else v) = o) (hcol : u.1 = v.1)
    (hloss : -L ≤ tangentCost g θ (v - u) - (walkCost w p : ℝ)) :
    (walkCost w p : ℝ) ≤ G * ((B + L) / c) + L := by
  have h₁ : tangentCost g θ (v - u) - (walkCost w p : ℝ) ≤
      B - c * |transverseOffset θ (v - u)| :=
    not_lt.1 fun h => hw ⟨u, v, p, ho, hcol, h⟩
  have h₂ : |transverseOffset θ (v - u)| ≤ (B + L) / c := by
    rw [le_div_iff₀ hc, mul_comm]
    linarith only [h₁, hloss]
  have h₃ : tangentCost g θ (v - u) = slopeTilt g θ * transverseOffset θ (v - u) := by
    have h₀ : (((v - u).1 : ℤ) : ℝ) = 0 := by rw [Prod.fst_sub, hcol, sub_self, Int.cast_zero]
    simp only [tangentCost, transverseOffset, h₀, mul_zero, zero_add]
  have h₄ : tangentCost g θ (v - u) ≤ G * ((B + L) / c) := by
    rw [h₃]
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul hG h₂ (abs_nonneg _) ((abs_nonneg _).trans hG)
  linarith only [hloss, h₄]

/-- Scaled coordinates are Lipschitz for the `ℓ¹` distance, at the rate of the finer mesh. -/
theorem dist_coordinates_le (n : ℕ+) (θ : Slope) (U : LatticeUnits) {l : ℝ} (hl : 0 < l)
    (hU : l ≤ U.transverse) (o z : Vertex 1) :
    dist (latticeCoordinates n θ U z) (latticeCoordinates n θ U o) ≤
      (2 / l + 1) * (l1Dist o z / ((n : ℕ) : ℝ) ^ ((2 : ℝ) / 3)) := by
  let N := ((n : ℕ) : ℝ)
  let W := N ^ ((2 : ℝ) / 3)
  let d := (l1Dist o z : ℝ)
  have hN : (1 : ℝ) ≤ N := Nat.one_le_cast.2 n.pos
  have hW : 0 < W := Real.rpow_pos_of_pos (zero_lt_one.trans_le hN) _
  have hWN : W ≤ N := by
    simpa using Real.rpow_le_rpow_of_exponent_le hN (by norm_num : (2 : ℝ) / 3 ≤ 1)
  have hd : d = |((z.1 - o.1 : ℤ) : ℝ)| + |((z.2 0 - o.2 0 : ℤ) : ℝ)| := by
    have h := l1Dist_eq z o
    rw [l1Dist_comm] at h
    simp only [Fin.sum_univ_one] at h
    rw [← Int.cast_abs, ← Int.cast_abs, ← Int.cast_add, ← h]
    rfl
  have hd₀ : 0 ≤ d := Nat.cast_nonneg _
  have hdW : 0 ≤ d / W := div_nonneg hd₀ hW.le
  have ha₁ := abs_nonneg ((z.1 - o.1 : ℤ) : ℝ)
  have ha₂ := abs_nonneg ((z.2 0 - o.2 0 : ℤ) : ℝ)
  rw [Prod.dist_eq]
  refine max_le ?_ ?_
  · rw [Real.dist_eq, coordinates_fst_sub, abs_div,
      abs_of_pos (mul_pos U.transverse_pos hW)]
    have hoff : |transverseOffset θ (z - o)| ≤ 2 * d := by
      change |((z.2 0 - o.2 0 : ℤ) : ℝ) - (θ : ℝ) * ((z.1 - o.1 : ℤ) : ℝ)| ≤ _
      refine (abs_sub _ _).trans ?_
      rw [abs_mul]
      have hθ : |(θ : ℝ)| ≤ 1 := abs_le.2 θ.2
      have := mul_le_mul_of_nonneg_right hθ ha₁
      linarith only [this, hd, ha₁, ha₂]
    calc
      _ ≤ 2 * d / (l * W) := div_le_div₀ (by positivity) hoff (by positivity)
        (mul_le_mul_of_nonneg_right hU hW.le)
      _ = 2 / l * (d / W) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) hdW
  · rw [Real.dist_eq]
    change |(z.1 : ℝ) / N - (o.1 : ℝ) / N| ≤ _
    rw [← sub_div, abs_div, abs_of_pos (zero_lt_one.trans_le hN), ← Int.cast_sub]
    calc
      _ ≤ d / W := div_le_div₀ hd₀ (by linarith only [hd, ha₂]) hW hWN
      _ ≤ _ := le_mul_of_one_le_left hdW (by linarith [div_pos two_pos hl])

end FPPFluctuations.Landscape.NearGeodesics

end
