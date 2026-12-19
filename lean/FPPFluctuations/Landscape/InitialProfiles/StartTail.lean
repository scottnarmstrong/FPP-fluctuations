module

public import FPPFluctuations.Frozen.Landscape.Defs.IsSigma
public import FPPFluctuations.Frozen.Landscape.Defs.LatticeReward
public import FPPFluctuations.Frozen.Landscape.Defs.LatticeCoordinates
public import FPPFluctuations.Frozen.Landscape.Defs.LatticeUnitsFormula
public import FPPFluctuations.Frozen.Lattice.Defs.Vtx
public import FPPFluctuations.Curvature.Found.Useful.Defs
public import CurvatureVariance.Statements.Weights.IsIIDWeights
public import CurvatureVariance.Statements.TimeConstant.IsTimeConstant
import FPPFluctuations.Landscape.Main.Lattice.Cover.Walk
import FPPFluctuations.Landscape.Main.Lattice.Walk.Rectangles
import CurvatureVariance.Infra.FPP.Walks

/-! Distant column-zero starts have rewards below any prescribed linear loss. This is
`eq:linearwalk` with the end in one of finitely many windows (landscape.tex line 1102). -/

public section

open MeasureTheory ProbabilityTheory Filter Set CurvatureVariance FPPLattice FPPCurvature
open scoped ENNReal NNReal Topology

namespace FPPFluctuations.Landscape.InitialProfiles

open FPPFluctuations.Landscape.Lattice

private theorem exists_walk_of_lt_reward (n : ℕ+) (g : SmoothSlopeCost) (θ : Slope)
    (U : LatticeUnits) (w : Config 1) (u v : Vertex 1) {B : ℝ}
    (h : B < latticeReward n g θ U w u v) :
    ∃ π : (latticeGraph 1).Walk u v, B < (tangentCost g θ (v - u) - (walkCost w π : ℝ)) /
      (U.height * ((n : ℕ) : ℝ) ^ ((1 : ℝ) / 3)) := by
  have hd : 0 < U.height * ((n : ℕ) : ℝ) ^ ((1 : ℝ) / 3) :=
    mul_pos U.height_pos (Real.rpow_pos_of_pos (by positivity) _)
  let : Nonempty ((latticeGraph 1).Walk u v) := CurvatureVariance.Infra.FPP.nonempty_walk u v
  have h' := (lt_div_iff₀ hd).1 h
  have hT : (passageTime w u v : ℝ) <
      tangentCost g θ (v - u) - B * (U.height * ((n : ℕ) : ℝ) ^ ((1 : ℝ) / 3)) := by
    linarith only [h']
  rw [passageTime, NNReal.coe_iInf] at hT
  obtain ⟨π, hπ⟩ := exists_lt_of_ciInf_lt hT
  exact ⟨π, (lt_div_iff₀ hd).2 (by linarith only [hπ])⟩

/-- For every slope `S` and all ends in `[-M, M] × [0, T]`, the rewards from column zero are at
most `A - S |x|` simultaneously, outside an event of probability `ε`, for large `n`. -/
theorem exists_start_tail
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (g : SmoothSlopeCost) (ζ : ProbeExponent) (σ : Slope → ℝ)
    (hσ : is_sigma P g ζ σ) (hg₂ : ∀ θ : Slope, 0 < slopeCurvature g θ)
    (hU : UsefulLaw F) (hP : IsIIDWeights P F) (hg : IsTimeConstant P g.1)
    {M T S ε : ℝ} (hT : 0 < T) (hS : 0 ≤ S) (hε : 0 < ε) :
    let U := fun θ : Slope => latticeUnits g σ θ (hσ.2.1 θ) (hg₂ θ)
    ∃ A : ℝ, ∀ᶠ n : ℕ+ in atTop, ∀ θ : Slope,
      P {w | ¬ ∀ i m j : ℤ, 0 ≤ m → (m : ℝ) / (n : ℕ) ≤ T →
        |(latticeCoordinates n θ (U θ) (vtx m j)).1| ≤ M →
        latticeReward n g θ (U θ) w (vtx 0 i) (vtx m j) ≤
          A - S * |(latticeCoordinates n θ (U θ) (vtx 0 i)).1|} ≤ ENNReal.ofReal ε := by
  intro U
  obtain ⟨c, C, hc, hC, hwalk⟩ := km4_linear_walk F P g ζ σ hσ hg₂ hU hP hg
  let H := T ^ ((1 : ℝ) / 3)
  let W := T ^ ((2 : ℝ) / 3)
  have hH : 0 < H := Real.rpow_pos_of_pos hT _
  have hW : 0 < W := Real.rpow_pos_of_pos hT _
  obtain ⟨J, hJ⟩ := exists_nat_gt (2 * M / W)
  have hJW : 2 * M < J * W := (div_lt_iff₀ hW).mp hJ
  have hroot : Tendsto (fun k : ℕ => (k : ℝ) ^ ((1 : ℝ) / 3)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  have hexp : Tendsto (fun k : ℕ => (J : ℝ) * (C * Real.exp (-(c * k)))) atTop (𝓝 0) := by
    have h := (Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_natCast_atTop_atTop.const_mul_atTop hc)).const_mul ((J : ℝ) * C)
    simpa only [mul_zero, Function.comp_def, mul_assoc] using h
  obtain ⟨k, hk, hkS, hkε⟩ := ((eventually_ge_atTop 1).and
    ((hroot.eventually_ge_atTop (S * W / (c * H))).and (hexp.eventually_le_const hε))).exists
  let K := (k : ℝ) ^ ((1 : ℝ) / 3)
  have hcoef : S ≤ H * (c * K) / W := by
    rw [le_div_iff₀ hW]
    have h := (div_le_iff₀ (mul_pos hc hH)).mp hkS
    calc
      _ ≤ _ := h
      _ = _ := by dsimp only [K]; ring
  refine ⟨H * (C * K ^ 2) + S * M, ?_⟩
  obtain ⟨N, hN⟩ := exists_nat_ge (2 * (k : ℝ) / T)
  filter_upwards [eventually_ge_atTop (Nat.succPNat N)] with n hn θ
  have hnN : (N : ℝ) ≤ (n : ℕ) := by
    have : N + 1 ≤ (n : ℕ) := hn
    exact_mod_cast (Nat.le_succ N).trans this
  have hlarge : 2 * (k : ℝ) ≤ T * (n : ℕ) := by
    rw [mul_comm T]
    exact (div_le_iff₀ hT).mp (hN.trans hnN)
  let xy := latticeCoordinates n θ (U θ)
  let B (i : Fin J) : Set (Config 1) :=
    {w | ∃ (u v : Vertex 1) (π : (latticeGraph 1).Walk u v),
      (xy v).1 ∈ Icc (-M + (i : ℕ) * W) (-M + (i : ℕ) * W + W) ∧ (xy v).2 ∈ Icc 0 (0 + T) ∧
      0 ≤ (xy v).2 - (xy u).2 ∧ (xy v).2 - (xy u).2 ≤ T ∧
      H * (C * K ^ 2 - c * K * |(xy u).1 - (xy v).1| / W) <
        (tangentCost g θ (v - u) - (walkCost w π : ℝ)) /
          ((U θ).height * ((n : ℕ) : ℝ) ^ ((1 : ℝ) / 3))}
  have hB (i : Fin J) : P (B i) ≤ ENNReal.ofReal (C * Real.exp (-(c * k))) := by
    simpa only [B, Bool.false_eq_true, ite_false] using
      hwalk n θ T (-M + (i : ℕ) * W) 0 hT k hk hlarge false
  refine (km4_walk_measure_cover P B ?_ hB).trans (ENNReal.ofReal_le_ofReal hkε)
  intro w hw
  simp only [mem_ofPred_eq, not_forall, not_le] at hw
  obtain ⟨i, m, j, hm, hmT, hy, hbad⟩ := hw
  obtain ⟨hy₁, hy₂⟩ := abs_le.mp hy
  obtain ⟨l, hl₁, hl₂⟩ := km4_walk_interval_cover (x := (xy (vtx m j)).1) hW hJW hy₁
    (by linarith only [hy₂])
  have hline : H * (C * K ^ 2 - c * K * |(xy (vtx 0 i)).1 - (xy (vtx m j)).1| / W) ≤
      H * (C * K ^ 2) + S * M - S * |(xy (vtx 0 i)).1| := by
    have h₁ := mul_le_mul_of_nonneg_right hcoef
      (abs_nonneg ((xy (vtx 0 i)).1 - (xy (vtx m j)).1))
    have h₂ : S * |(xy (vtx 0 i)).1| ≤
        S * (|(xy (vtx 0 i)).1 - (xy (vtx m j)).1| + M) := by
      refine mul_le_mul_of_nonneg_left ?_ hS
      have h := abs_sub_abs_le_abs_sub (xy (vtx 0 i)).1 (xy (vtx m j)).1
      linarith only [h, hy]
    have h₃ : H * (C * K ^ 2 - c * K * |(xy (vtx 0 i)).1 - (xy (vtx m j)).1| / W) =
        H * (C * K ^ 2) - H * (c * K) / W * |(xy (vtx 0 i)).1 - (xy (vtx m j)).1| := by ring
    linarith only [h₁, h₂, h₃]
  obtain ⟨π, hπ⟩ := exists_walk_of_lt_reward n g θ (U θ) w _ _ (hline.trans_lt hbad)
  have hu : (xy (vtx 0 i)).2 = 0 := by
    change ((0 : ℤ) : ℝ) / _ = 0
    simp
  have hv : (xy (vtx m j)).2 = (m : ℝ) / (n : ℕ) := rfl
  have hm' : (0 : ℝ) ≤ (m : ℝ) / (n : ℕ) := by positivity
  refine mem_iUnion.mpr ⟨l, vtx 0 i, vtx m j, π, ⟨hl₁, hl₂⟩, ?_, ?_, ?_, hπ⟩
  · rw [hv, zero_add]
    exact ⟨hm', hmT⟩
  · rw [hu, hv, sub_zero]
    exact hm'
  · rw [hu, hv, sub_zero]
    exact hmT

end FPPFluctuations.Landscape.InitialProfiles

end
