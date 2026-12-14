module

public import FPPFluctuations.Curvature.Found.Useful.Defs
public import FPPFluctuations.Frozen.Landscape.Defs.IsSigma
public import FPPFluctuations.Frozen.Landscape.Defs.LatticeLaw
public import FPPFluctuations.Frozen.Landscape.Defs.LatticeUnitsFormula
public import FPPFluctuations.Frozen.Landscape.Defs.HolderNorm
public import FPPFluctuations.Landscape.Main.Lattice.Units.Box
public import KPZDirectedLandscape.Frozen.Defs.FieldAt
public import CurvatureVariance.Statements.Weights.IsIIDWeights
public import CurvatureVariance.Statements.TimeConstant.IsTimeConstant
import FPPFluctuations.Landscape.Main.Lattice.Regular.Weights
import FPPFluctuations.Landscape.Main.Lattice.Compose.Grid
import KPZDirectedLandscape.FieldProbability.Holder.Moment
import KPZDirectedLandscape.FieldProbability.Holder.WeakLimit
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.MeasureTheory.Measure.Portmanteau

/-! Polynomially weighted spatial Hölder regularity of lattice weak limits (ls:928). -/

public section

namespace FPPFluctuations.Landscape.Lattice

open KPZDirectedLandscape KPZDirectedLandscape.FieldProbability
open MeasureTheory ProbabilityTheory Filter Set CurvatureVariance FPPLattice FPPCurvature
open scoped ENNReal NNReal Topology

private theorem regular_lintegral_map {K : Type*} [TopologicalSpace K]
    (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (n : ℕ+) (g : SmoothSlopeCost) (v : Slope) (U : LatticeUnits)
    (r : C(K, R4up)) (h : C(K, ℝ) → ℝ≥0∞) (hh : Measurable h) :
    ∫⁻ f, h f ∂((latticeLaw P n g v U).map (fun f => f.comp r) : Measure C(K, ℝ)) =
      ∫⁻ w, h ((latticeField n g v U w).comp r) ∂P := by
  have hr : Measurable (fun f : Field => f.comp r) :=
    (ContinuousMap.continuous_precomp r).measurable
  rw [ProbabilityMeasure.toMeasure_map, lintegral_map hh hr]
  change (∫⁻ f, h (f.comp r) ∂(P.map (latticeField n g v U))) = _
  exact lintegral_map (hh.comp hr) (km4_compose_measurable_field n g v U)

private theorem regular_rpow_twelve (r : ℝ) : r ^ (12 : ℝ) = r ^ (12 : ℕ) := by
  rw [show (12 : ℝ) = ((12 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]

private theorem regular_point_moment_limit {νn : ℕ → ProbabilityMeasure C(RegularSquare, ℝ)}
    {ν : ProbabilityMeasure C(RegularSquare, ℝ)} (hν : Tendsto νn atTop (𝓝 ν)) (M : ℝ≥0)
    (hM : ∀ᶠ n in atTop, ∫⁻ f, ENNReal.ofReal (|f km4RegularOrigin| ^ (12 : ℕ))
      ∂(νn n : Measure C(RegularSquare, ℝ)) ≤ M) :
    ∫⁻ f, ENNReal.ofReal (|f km4RegularOrigin| ^ (12 : ℕ)) ∂(ν : Measure C(RegularSquare, ℝ)) ≤ M := by
  have hc : Continuous (fun f : C(RegularSquare, ℝ) => |f km4RegularOrigin| ^ (12 : ℕ)) :=
    ((continuous_eval_const km4RegularOrigin).abs).pow _
  have hlim := lintegral_le_liminf_lintegral_of_forall_isOpen_measure_le_liminf_measure hc
    (fun _ => pow_nonneg (abs_nonneg _) _) (fun _ hG =>
      ProbabilityMeasure.le_liminf_measure_open_of_tendsto hν hG)
  exact hlim.trans (liminf_le_of_frequently_le' hM.frequently)

/-- Every subsequential weak limit satisfies the weighted local Hölder bound, given the
point and increment moment estimate for the exact interpolant. -/
theorem km4_limit_regular_of_inputs
    (h_km4_field_moment_bound : ∀
      (F : Measure ℝ≥0) [IsProbabilityMeasure F]
      (P : Measure (Config 1)) [IsProbabilityMeasure P]
      (g : SmoothSlopeCost) (ζ : ProbeExponent) (σ : Slope → ℝ)
      (hσ : is_sigma P g ζ σ) (hg₂ : ∀ θ : Slope, 0 < slopeCurvature g θ)
      (_hU : UsefulLaw F) (_hP : IsIIDWeights P F)
      (_hg : IsTimeConstant P g.1),
      let U := fun θ : Slope => latticeUnits g σ θ (hσ.2.1 θ) (hg₂ θ)
      ∃ A : ℝ, 0 < A ∧ ∀ (T δ : ℝ), 0 < δ → δ < T →
        ∀ p : ℝ, 1 ≤ p → ∃ C : ℝ, 0 < C ∧ ∀ R : ℝ, 1 ≤ R →
          ∀ᶠ n : ℕ+ in atTop, ∀ θ : Slope, ∀ z z' : latticeBox R T δ,
            let f := fun w => latticeField n g θ (U θ) w
            let d : ℝ :=
              |z.1.1.1 - z'.1.1.1| ^ ((1 : ℝ) / 2) +
                |z.1.1.2.2.1 - z'.1.1.2.2.1| ^ ((1 : ℝ) / 2) +
                |z.1.1.2.1 - z'.1.1.2.1| ^ ((1 : ℝ) / 3) +
                |z.1.1.2.2.2 - z'.1.1.2.2.2| ^ ((1 : ℝ) / 3)
            (∫⁻ w, ENNReal.ofReal (|f w z| ^ p) ∂P) ≤
              ENNReal.ofReal ((C * (1 + R) ^ 2) ^ p) ∧
            (∫⁻ w, ENNReal.ofReal (|f w z - f w z'| ^ p) ∂P) ≤
              ENNReal.ofReal ((C * (1 + R) ^ A * d) ^ p))
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (g : SmoothSlopeCost) (ζ : ProbeExponent) (σ : Slope → ℝ)
    (hσ : is_sigma P g ζ σ) (hg₂ : ∀ θ : Slope, 0 < slopeCurvature g θ)
    (θ : ℕ+ → Slope) (μ : FieldLaw) (subseq : ℕ+ → ℕ+)
    (_hU : UsefulLaw F) (_hP : IsIIDWeights P F)
    (_hg : IsTimeConstant P g.1) (_hs : StrictMono subseq)
    (_hl : Tendsto (fun j => let v := θ (subseq j)
      latticeLaw P (subseq j) g v (latticeUnits g σ v (hσ.2.1 v) (hg₂ v))) atTop (𝓝 μ)) :
    ∃ γ m : ℝ, 0 < γ ∧ γ < 1 ∧ ∀ (x δ T : ℝ), 0 < δ → δ < T →
    ∀ᵐ K ∂(μ : Measure Field), ∃ A : ℝ, 0 ≤ A ∧
      ∀ (t : ℝ) (ht : 0 < t), δ ≤ t → t ≤ T → ∀ k : ℤ,
        holderNorm γ k (fieldAt K 0 t ht x) ≤ ENNReal.ofReal (A * (1 + |(k : ℝ)|) ^ m) := by
  obtain ⟨A, _, hmoment⟩ := h_km4_field_moment_bound F P g ζ σ hσ hg₂ _hU _hP _hg
  let a := max A 2
  have ha : 0 ≤ a := (by norm_num : (0 : ℝ) ≤ 2).trans (le_max_right _ _)
  let b := a * 12
  refine ⟨1 / 12, b + 2, by norm_num, by norm_num, ?_⟩
  intro x δ T hδ hδT
  obtain ⟨C, hC, hmom⟩ := hmoment T δ hδ hδT 12 (by norm_num)
  let o := OrderIso.pnatIsoNat
  let n : ℕ → ℕ+ := subseq ∘ o.symm
  let v : ℕ → Slope := θ ∘ n
  let U (j : ℕ) := latticeUnits g σ (v j) (hσ.2.1 (v j)) (hg₂ (v j))
  let μn (j : ℕ) := latticeLaw P (n j) g (v j) (U j)
  have hμn : Tendsto μn atTop (𝓝 μ) := _hl.comp o.symm.tendsto_atTop
  have hn : Tendsto n atTop atTop := by
    have hs : StrictMono (o ∘ n) := o.strictMono.comp (_hs.comp o.symm.strictMono)
    have ht := o.symm.tendsto_atTop.comp hs.tendsto_atTop
    change Tendsto (fun j => o.symm (o (n j))) atTop atTop at ht
    simpa only [OrderIso.symm_apply_apply] using ht
  obtain ⟨B, hB⟩ := exists_holderSeminormPow_moment_le 16 2 12 4 (1 / 12)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [mem_Ioo])
  let D := C * (2 + |x|) ^ a * (1 + (T - δ) ^ ((1 : ℝ) / 3))
  have hD : 0 ≤ D := by dsimp [D]; positivity
  let B₀ := B (Metric.diam (univ : Set RegularSquare))
  let S : ℤ → Field → C(RegularSquare, ℝ) := fun k f =>
    f.comp (km4RegularPoint x δ T hδ hδT.le k)
  have hS (k : ℤ) : Continuous (S k) := ContinuousMap.continuous_precomp _
  let point (f : C(RegularSquare, ℝ)) := ENNReal.ofReal (|f km4RegularOrigin| ^ (12 : ℕ))
  have hp : Measurable point :=
    (ENNReal.continuous_ofReal.comp (((continuous_eval_const km4RegularOrigin).abs).pow _)).measurable
  let H (k : ℤ) (f : Field) := point (S k f) + holderSeminormPow 12 (1 / 12) (S k f)
  have hH (k : ℤ) : Measurable (H k) :=
    (hp.comp (hS k).measurable).add ((measurable_holderSeminormPow _ _).comp (hS k).measurable)
  have hbound (k : ℤ) : ∫⁻ f, H k f ∂(μ : Measure Field) ≤
      ENNReal.ofReal ((1 + (B₀ : ℝ)) * D ^ (12 : ℕ) * km4RegularWeight k ^ b) := by
    let R := km4RegularRadius x k
    let w := km4RegularWeight k
    have hR : 1 ≤ R := by dsimp [R, km4RegularRadius]; linarith [abs_nonneg x, abs_nonneg (k : ℝ)]
    have hw : 1 ≤ w := km4_regular_weight_one_le k
    have hw₀ : 0 ≤ w := zero_le_one.trans hw
    have hRw : 1 + R ≤ (2 + |x|) * w := by
      dsimp [R, w, km4RegularRadius, km4RegularWeight]
      nlinarith only [abs_nonneg (k : ℝ), mul_nonneg (abs_nonneg x) (abs_nonneg (k : ℝ))]
    let J : ℝ≥0 := (D ^ (12 : ℕ) * w ^ b).toNNReal
    have hJ : (J : ℝ) = (D * w ^ a) ^ (12 : ℕ) := by
      dsimp only [J]
      rw [Real.coe_toNNReal _ (mul_nonneg (pow_nonneg hD _) (Real.rpow_nonneg hw₀ _)),
        mul_pow D, ← Real.rpow_natCast (w ^ a), ← Real.rpow_mul hw₀]
      rfl
    have hJ' : (J : ℝ) = D ^ (12 : ℕ) * w ^ b :=
      Real.coe_toNNReal _ (mul_nonneg (pow_nonneg hD _) (Real.rpow_nonneg hw₀ _))
    let r := km4RegularPoint x δ T hδ hδT.le k
    let νn (j : ℕ) := (μn j).map (S k)
    let ν := μ.map (S k)
    have hν : Tendsto νn atTop (𝓝 ν) :=
      ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous μn μ hμn (hS k)
    have hRpow (c : ℝ) (hc : c ≤ a) : (1 + R) ^ c ≤ (2 + |x|) ^ a * w ^ a := by
      calc
        (1 + R) ^ c ≤ (1 + R) ^ a :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) hc
        _ ≤ ((2 + |x|) * w) ^ a := Real.rpow_le_rpow (by linarith) hRw ha
        _ = _ := Real.mul_rpow (by positivity) hw₀
    have hpoint : ∀ᶠ j in atTop,
        ∫⁻ f, point f ∂(νn j : Measure C(RegularSquare, ℝ)) ≤ J := by
      filter_upwards [hn.eventually (hmom R hR)] with j hj
      change ∫⁻ f, point f ∂((latticeLaw P (n j) g (v j) (U j)).map
        (fun f => f.comp r) : Measure C(RegularSquare, ℝ)) ≤ J
      rw [regular_lintegral_map P _ _ _ _ r point hp]
      let z : latticeBox R T δ :=
        ⟨r km4RegularOrigin, km4_regular_point_mem x δ T hδ hδT.le k km4RegularOrigin⟩
      have h := (hj (v j) z z).1
      change (∫⁻ ω, ENNReal.ofReal (|latticeField (n j) g (v j) (U j) ω (r km4RegularOrigin)| ^
        (12 : ℕ)) ∂P) ≤ _
      simp only [regular_rpow_twelve] at h
      refine h.trans ?_
      rw [← ENNReal.ofReal_coe_nnreal, hJ]
      apply ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (by positivity) ?_ _)
      calc
        C * (1 + R) ^ (2 : ℕ) ≤ C * ((2 + |x|) ^ a * w ^ a) := by
          rw [← Real.rpow_natCast, Nat.cast_ofNat]
          exact mul_le_mul_of_nonneg_left (hRpow 2 (le_max_right _ _)) hC.le
        _ ≤ D * w ^ a := by
          dsimp only [D]
          rw [← mul_assoc C ((2 + |x|) ^ a) (w ^ a)]
          exact mul_le_mul_of_nonneg_right
            (le_mul_of_one_le_right (by positivity)
              (le_add_of_nonneg_right (Real.rpow_nonneg (sub_nonneg.mpr hδT.le) _)))
            (Real.rpow_nonneg hw₀ _)
    have hinc : ∀ᶠ j in atTop, ∀ u v' : RegularSquare,
        ∫⁻ f, ENNReal.ofReal (dist (f u) (f v') ^ (12 : ℝ)) ∂(νn j : Measure C(RegularSquare, ℝ)) ≤
          ENNReal.ofReal ((J : ℝ) * dist u v' ^ (4 : ℝ)) := by
      filter_upwards [hn.eventually (hmom R hR)] with j hj u v'
      let h (f : C(RegularSquare, ℝ)) := ENNReal.ofReal (dist (f u) (f v') ^ (12 : ℝ))
      have hh : Measurable h :=
        (ENNReal.continuous_ofReal.comp
          (((continuous_eval_const u).dist (continuous_eval_const v')).rpow_const
            (fun _ => Or.inr (by norm_num)))).measurable
      change ∫⁻ f, h f ∂((latticeLaw P (n j) g (v j) (U j)).map
        (fun f => f.comp r) : Measure C(RegularSquare, ℝ)) ≤ _
      rw [regular_lintegral_map P _ _ _ _ r h hh]
      let z (u : RegularSquare) : latticeBox R T δ :=
        ⟨r u, km4_regular_point_mem x δ T hδ hδT.le k u⟩
      let d := |u.1.2 - v'.1.2| ^ ((1 : ℝ) / 2) +
        |km4RegularTime δ T u - km4RegularTime δ T v'| ^ ((1 : ℝ) / 3)
      have hm' := (hj (v j) (z u) (z v')).2
      have hd : (|((k : ℝ) + u.1.2) - ((k : ℝ) + v'.1.2)| ^ ((1 : ℝ) / 2) +
          |km4RegularTime δ T u - km4RegularTime δ T v'| ^ ((1 : ℝ) / 3)) = d := by
        rw [add_sub_add_left_eq_sub]
      change (∫⁻ ω, h ((latticeField (n j) g (v j) (U j) ω).comp r) ∂P) ≤ _
      simp only [h, Real.dist_eq, ContinuousMap.comp_apply]
      refine hm'.trans (ENNReal.ofReal_le_ofReal ?_)
      change (C * (1 + R) ^ A * (|x - x| ^ ((1 : ℝ) / 2) +
        |((k : ℝ) + u.1.2) - ((k : ℝ) + v'.1.2)| ^ ((1 : ℝ) / 2) +
        |(0 : ℝ) - 0| ^ ((1 : ℝ) / 3) +
        |km4RegularTime δ T u - km4RegularTime δ T v'| ^ ((1 : ℝ) / 3))) ^ (12 : ℝ) ≤ _
      simp only [sub_self, abs_zero, Real.zero_rpow (by norm_num : (1 : ℝ) / 2 ≠ 0),
        Real.zero_rpow (by norm_num : (1 : ℝ) / 3 ≠ 0), zero_add, add_zero, hd]
      have hbase : C * (1 + R) ^ A * d ≤ (D * w ^ a) * dist u v' ^ ((1 : ℝ) / 3) := by
        calc
          C * (1 + R) ^ A * d ≤ (C * ((2 + |x|) ^ a * w ^ a)) *
              ((1 + (T - δ) ^ ((1 : ℝ) / 3)) * dist u v' ^ ((1 : ℝ) / 3)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left (hRpow A (le_max_left _ _)) hC.le)
              (km4_regular_square_increment δ T hδT.le u v') (by dsimp [d]; positivity) (by positivity)
          _ = _ := by dsimp only [D]; ring
      refine (Real.rpow_le_rpow (by dsimp [d]; positivity) hbase (by norm_num)).trans_eq ?_
      rw [Real.mul_rpow (mul_nonneg hD (Real.rpow_nonneg hw₀ _)) (Real.rpow_nonneg dist_nonneg _),
        ← Real.rpow_mul dist_nonneg, show ((1 : ℝ) / 3) * 12 = 4 by norm_num, hJ,
        regular_rpow_twelve]
    have hsem : ∀ᶠ j in atTop,
        ∫⁻ f, holderSeminormPow 12 (1 / 12) f ∂(νn j : Measure C(RegularSquare, ℝ)) ≤
          (J * B₀ : ℝ≥0) := by
      filter_upwards [hinc] with j hj
      simpa only [ENNReal.coe_mul] using hB RegularSquare km4_regular_square_cover J (νn j) hj
    have hpν := regular_point_moment_limit hν J hpoint
    have hsν := lintegral_holderSeminormPow_le_of_tendsto hν 12 (1 / 12) hsem
    have hmapped : (∫⁻ f, point (S k f) + holderSeminormPow 12 (1 / 12) (S k f) ∂(μ : Measure Field)) =
        ∫⁻ f, point f + holderSeminormPow 12 (1 / 12) f ∂(ν : Measure C(RegularSquare, ℝ)) :=
      (lintegral_map (hp.add (measurable_holderSeminormPow 12 (1 / 12))) (hS k).measurable).symm
    change (∫⁻ f, point (S k f) + holderSeminormPow 12 (1 / 12) (S k f) ∂(μ : Measure Field)) ≤ _
    rw [hmapped]
    rw [lintegral_add_left hp]
    refine (add_le_add hpν hsν).trans_eq ?_
    rw [← ENNReal.coe_add, ← ENNReal.ofReal_coe_nnreal, NNReal.coe_add, NNReal.coe_mul, hJ']
    congr 1
    ring
  filter_upwards [km4_regular_weighted_ae (μ : Measure Field) H hH
    ((1 + (B₀ : ℝ)) * D ^ (12 : ℕ)) b (by positivity) hbound] with K hK
  obtain ⟨M, hM, hMk⟩ := hK
  refine ⟨3 * (1 + M), by positivity, ?_⟩
  intro t ht hlo hhi k
  let w := km4RegularWeight k ^ (b + 2)
  have hw : 1 ≤ w := Real.one_le_rpow (km4_regular_weight_one_le k) (by dsimp [b]; positivity)
  have hMw : 1 ≤ (1 + M) * w := one_le_mul_of_one_le_of_one_le (by linarith) hw
  have hloc : H k K ≤ ENNReal.ofReal ((1 + M) * w) :=
    (hMk k).trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (by linarith) (zero_le_one.trans hw)))
  convert km4_regular_holderNorm_le K x δ T hδ hδT k ((1 + M) * w) hMw hloc t ht hlo hhi using 2
  exact (mul_assoc 3 (1 + M) w)

end FPPFluctuations.Landscape.Lattice
