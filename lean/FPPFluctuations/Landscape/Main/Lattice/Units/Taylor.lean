module

public import FPPFluctuations.Landscape.Main.Lattice.Units.Box
public import FPPFluctuations.Frozen.Landscape.Defs.IsSigma
public import FPPFluctuations.Frozen.Landscape.Defs.LatticeUnitsFormula
import FPPFluctuations.Landscape.Main.Lattice.Units.Equations
import FPPFluctuations.Landscape.Main.Lattice.Units.Bounds
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Topology.MetricSpace.Pseudo.Real

/-! Uniform convergence of the centered shape to the parabola on positive-gap boxes
(landscape.tex, ls:1082). -/

public section

namespace FPPFluctuations.Landscape.Lattice

open KPZDirectedLandscape MeasureTheory Filter Set CurvatureVariance FPPLattice

private theorem units_taylor_intermediate (g : SmoothSlopeCost) (θ : Slope) (η : ℝ) :
    ∃ ξ ∈ uIcc (θ : ℝ) ((θ : ℝ) + η),
      slopeCost g.1 ((θ : ℝ) + η) - slopeCost g.1 θ - slopeTilt g θ * η =
        iteratedDeriv 2 (slopeCost g.1) ξ * η ^ 2 / 2 := by
  by_cases hη : η = 0
  · subst η
    refine ⟨θ, left_mem_uIcc, ?_⟩
    simp only [add_zero, sub_self, mul_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_div]
  have hne : (θ : ℝ) ≠ (θ : ℝ) + η := by
    intro heq
    apply hη
    linarith only [heq]
  have hsub : (θ : ℝ) + η - θ = η := by ring
  have hderiv :
      derivWithin (slopeCost g.1) (uIcc (θ : ℝ) ((θ : ℝ) + η)) θ = slopeTilt g θ :=
    ((g.2.differentiable (by decide)) θ).derivWithin
      (uniqueDiffOn_uIcc hne _ left_mem_uIcc)
  obtain ⟨ξ, hξ, hTaylor⟩ :=
    taylor_mean_remainder_lagrange_iteratedDeriv (n := 1) hne g.2.contDiffOn
  have hpoly :
      taylorWithinEval (slopeCost g.1) 1 (uIcc (θ : ℝ) ((θ : ℝ) + η))
        θ ((θ : ℝ) + η) = slopeCost g.1 θ + slopeTilt g θ * η := by
    rw [taylorWithinEval_succ _ 0 _ _ _, taylor_within_zero_eval]
    norm_num [iteratedDerivWithin_one, hderiv, hsub, smul_eq_mul, mul_comm]
  rw [hpoly, hsub] at hTaylor
  norm_num [Nat.factorial] at hTaylor
  exact ⟨ξ, uIoo_subset_uIcc_self hξ, by linarith only [hTaylor]⟩

private theorem units_curvature_modulus (g : SmoothSlopeCost) {e : ℝ} (he : 0 < e) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ (θ : Slope) (η ξ : ℝ),
      |η| < ρ → ξ ∈ uIcc (θ : ℝ) ((θ : ℝ) + η) →
      |iteratedDeriv 2 (slopeCost g.1) ξ - slopeCurvature g θ| < e := by
  let f₂ := iteratedDeriv 2 (slopeCost g.1)
  have hc : Continuous f₂ := g.2.continuous_iteratedDeriv' 2
  obtain ⟨r, hr, hmod⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous (s := Icc (-2 : ℝ) 2) hc.continuousOn)
    e he
  refine ⟨min r 1, lt_min hr zero_lt_one, ?_⟩
  intro θ η ξ hη hξ
  have hηr := hη.trans_le (min_le_left r 1)
  have hη1 := abs_lt.mp (hη.trans_le (min_le_right r 1))
  have hθ : -1 ≤ (θ : ℝ) ∧ (θ : ℝ) ≤ 1 := θ.property
  have hθmem : (θ : ℝ) ∈ Icc (-2 : ℝ) 2 :=
    ⟨by linarith only [hθ.1], by linarith only [hθ.2]⟩
  have hηmem : (θ : ℝ) + η ∈ Icc (-2 : ℝ) 2 :=
    ⟨by linarith only [hθ.1, hη1.1], by linarith only [hθ.2, hη1.2]⟩
  have hd : dist ξ (θ : ℝ) < r := calc
    dist ξ (θ : ℝ) = dist (θ : ℝ) ξ := dist_comm _ _
    _ ≤ dist (θ : ℝ) ((θ : ℝ) + η) := Real.dist_left_le_of_mem_uIcc hξ
    _ = |η| := by rw [dist_comm, Real.dist_eq, add_sub_cancel_left]
    _ < r := hηr
  simpa only [Real.dist_eq, f₂, slopeCurvature] using
    hmod ξ (uIcc_subset_Icc hθmem hηmem hξ) θ hθmem hd

private theorem units_primal_error_eq
    (a b q dt dx k k' : ℝ) (hb : b ≠ 0) (hq : q ≠ 0) (ht : dt ≠ 0)
    (hk : k * a ^ 2 / (2 * b) = 1) :
    q ^ 3 * dt * (k' * (a * dx / (q * dt)) ^ 2 / 2) / (b * q) - dx ^ 2 / dt =
      (k' - k) * (a ^ 2 * dx ^ 2 / (2 * b * dt)) := by
  have hn := (div_eq_iff (mul_ne_zero (by norm_num) hb)).1 hk
  calc
    _ = (k' * a ^ 2) * dx ^ 2 / (2 * b * dt) - dx ^ 2 / dt := by
      field_simp
    _ = _ := by
      field_simp
      linear_combination (dx ^ 2) * hn

/-- After centering by the supporting line, the shape converges uniformly to the
parabolic correction for all slopes and endpoints in the box. -/
theorem km4_primal_taylor
    (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (g : SmoothSlopeCost) (ζ : ProbeExponent) (σ : Slope → ℝ)
    (hσ : is_sigma P g ζ σ) (hg₂ : ∀ θ : Slope, 0 < slopeCurvature g θ) :
    ∀ R T δ ε : ℝ, 0 < δ → 0 < ε → ∀ᶠ n : ℕ+ in atTop, ∀ θ : Slope,
      ∀ z : R4up, z ∈ latticeBox R T δ →
        let U := latticeUnits g σ θ (hσ.2.1 θ) (hg₂ θ)
        let dt := z.1.2.2.2 - z.1.2.1
        let dx := z.1.2.2.1 - z.1.1
        let η := U.transverse * ((n : ℕ) : ℝ) ^ ((2 : ℝ) / 3) * dx / ((n : ℕ) * dt)
        |(n : ℕ) * dt * (slopeCost g.1 ((θ : ℝ) + η) - slopeCost g.1 θ - slopeTilt g θ * η) /
          (U.height * ((n : ℕ) : ℝ) ^ ((1 : ℝ) / 3)) - dx ^ 2 / dt| ≤ ε := by
  intro R T δ ε hδ hε
  obtain ⟨c, C, hc, hC, hbounds⟩ := km4_unit_bounds P g ζ σ hσ hg₂
  let D := 2 * |R| + 1
  have hD : 0 < D := by dsimp [D]; positivity
  let W := C ^ 2 * D ^ 2 / (2 * c * δ)
  have hW : 0 < W := by dsimp [W]; positivity
  obtain ⟨ρ, hρ, hmod⟩ := units_curvature_modulus g (show 0 < ε / W by positivity)
  have hscale : Tendsto (fun n : ℕ+ => ((n : ℕ) : ℝ) ^ ((1 : ℝ) / 3)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : 0 < (1 : ℝ) / 3)).comp
      (tendsto_natCast_atTop_atTop.comp tendsto_PNat_val_atTop_atTop)
  filter_upwards [hscale.eventually (eventually_gt_atTop (C * D / (δ * ρ)))] with n hn
  intro θ z hz U dt dx η
  let N := ((n : ℕ) : ℝ)
  let q := N ^ ((1 : ℝ) / 3)
  have hN : 0 < N := by
    dsimp only [N]
    exact_mod_cast n.pos
  have hq : 0 < q := Real.rpow_pos_of_pos hN _
  have hcube : q ^ 3 = N := by
    dsimp only [q]
    rw [← Real.rpow_mul_natCast hN.le]
    norm_num
  have hsquare : q ^ 2 = N ^ ((2 : ℝ) / 3) := by
    dsimp only [q]
    rw [← Real.rpow_mul_natCast hN.le]
    congr 1
    norm_num
  obtain ⟨hx, hy, _, _, hgap⟩ := hz
  have hdt : 0 < dt := hδ.trans_le hgap
  have hdx : |dx| ≤ D := calc
    |dx| ≤ |z.1.2.2.1| + |z.1.1| := abs_sub _ _
    _ ≤ D := by dsimp [D]; linarith only [hx, hy, le_abs_self R]
  obtain ⟨_, haC, hcb, _⟩ := hbounds θ
  have ha := U.transverse_pos
  have hb := U.height_pos
  have hηeq : η = U.transverse * dx / (q * dt) := by
    change U.transverse * N ^ ((2 : ℝ) / 3) * dx / (N * dt) = _
    rw [← hsquare, ← hcube]
    field_simp
  have hηsmall : |η| < ρ := by
    rw [hηeq, abs_div, abs_mul, abs_of_pos ha, abs_of_pos (mul_pos hq hdt),
      div_lt_iff₀ (mul_pos hq hdt)]
    have hnum := mul_le_mul haC hdx (abs_nonneg dx) hC.le
    have hlarge := (div_lt_iff₀ (mul_pos hδ hρ)).1 hn
    have hgap' := mul_le_mul_of_nonneg_left hgap (mul_nonneg hq.le hρ.le)
    exact hnum.trans_lt (hlarge.trans_le (by linarith only [hgap']))
  obtain ⟨ξ, hξ, hremainder⟩ := units_taylor_intermediate g θ η
  have hclose := hmod θ η ξ hηsmall hξ
  have hnormalize := ((km4_units P g ζ σ hσ hg₂).2.2 θ).1
  let w := U.transverse ^ 2 * dx ^ 2 / (2 * U.height * dt)
  have hw : 0 ≤ w := by dsimp [w]; positivity
  have hwW : w ≤ W := by
    have hsq : dx ^ 2 ≤ D ^ 2 := by
      rw [← sq_abs dx]
      exact pow_le_pow_left₀ (abs_nonneg dx) hdx 2
    exact div_le_div₀ (by positivity)
      (mul_le_mul (pow_le_pow_left₀ ha.le haC 2) hsq (sq_nonneg _) (sq_nonneg _))
      (by positivity) (mul_le_mul (by linarith only [hcb]) hgap hδ.le (by positivity))
  change |N * dt * (slopeCost g.1 ((θ : ℝ) + η) - slopeCost g.1 θ - slopeTilt g θ * η) /
    (U.height * q) - dx ^ 2 / dt| ≤ ε
  rw [hremainder, hηeq, ← hcube,
    units_primal_error_eq _ _ _ _ _ _ _ hb.ne' hq.ne' hdt.ne' hnormalize,
    abs_mul, abs_of_nonneg hw]
  calc
    _ ≤ (ε / W) * W := mul_le_mul hclose.le hwW hw (by positivity)
    _ = ε := div_mul_cancel₀ _ hW.ne'

end FPPFluctuations.Landscape.Lattice
