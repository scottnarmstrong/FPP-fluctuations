module

public import FPPFluctuations.Landscape.Main.Lattice.Currentline.Lines
public import FPPFluctuations.Frozen.Landscape.Defs.IsSigma
public import FPPFluctuations.Frozen.Landscape.Defs.LatticeUnitsFormula
public import FPPFluctuations.Curvature.Found.Useful.Defs
public import CurvatureVariance.Infra.FPP.Translation
public import CurvatureVariance.Statements.Weights.IsIIDWeights
public import CurvatureVariance.Statements.TimeConstant.IsTimeConstant
public import FPPFluctuations.Lattice.Strip.Defs
import FPPFluctuations.Landscape.Main.Lattice.Growth.ProfileEnvelope
import FPPFluctuations.Landscape.Main.Lattice.Profile.Domain
import FPPFluctuations.Landscape.Main.Lattice.Point.Tails
import FPPFluctuations.Landscape.Main.Lattice.Bpath.Rounding
import FPPFluctuations.Lattice.Strip.PassageTime
import CurvatureVariance.Infra.FPP.Model

/-! Moment inputs for removing the truncation in landscape.tex, lines 1052–1058: the sublinear
envelope of the flat factor of the continuation, the moments of the excess of a strip cost over
the free passage time, and the elementary square bound. -/

public section

namespace FPPFluctuations.Landscape.Lattice

open MeasureTheory ProbabilityTheory Filter Set CurvatureVariance FPPLattice FPPCurvature
open CurvatureVariance.Infra.FPP (translate)
open scoped ENNReal NNReal Topology

/-- The sublinear envelope of the flat factor of the continuation after `r` columns, with a
uniform eighth moment (ls:1057). -/
theorem km4_flat_envelope_translate (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (hU : UsefulLaw F) (hP : IsIIDWeights P F)
    (g : SmoothSlopeCost) (hg : IsTimeConstant P g.1) (ζ : ProbeExponent)
    (σ : Slope → ℝ) (hσ : is_sigma P g ζ σ) (hg₂ : ∀ θ : Slope, 0 < slopeCurvature g θ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n N : ℕ+) (θ : Slope) (v : ℝ), |v| ≤ 5 / 4 →
      ∀ (q : ℝ), q = deriv (slopeCost g.1) v → ∀ (j₀ : ℤ) (r : ℕ),
      let U := latticeUnits g σ θ (hσ.2.1 θ) (hg₂ θ)
      ∃ Z : Config 1 → ℝ, Measurable Z ∧ (∀ w, 0 ≤ Z w) ∧
        (∫⁻ w, ENNReal.ofReal (Z w ^ (8 : ℝ)) ∂P) ≤ ENNReal.ofReal C ∧
        ∀ᵐ w ∂P, translate (vtx r 0) w ∈ flatProfileLocus N q ∧ ∀ y : ℝ,
          |km4FlatFactor N q j₀
            ⟨U.transverse * ((n : ℕ) : ℝ) ^ ((2 : ℝ) / 3), mul_pos U.transverse_pos (by positivity)⟩
            ⟨U.height * ((n : ℕ) : ℝ) ^ ((1 : ℝ) / 3), mul_pos U.height_pos (by positivity)⟩
            (fun i j => stripCost 0 (N : ℕ) (translate (vtx r 0) w) i j) y| ≤
            Z w * (1 + |y|) ^ ((3 : ℝ) / 4) := by
  obtain ⟨C, hC, hgrow⟩ := km4_weighted_flat_growth F P hU hP g hg ζ σ hσ hg₂ 8 (by norm_num)
  refine ⟨C, hC, fun n N θ v hv q hq j₀ r => ?_⟩
  subst hq
  intro U
  obtain ⟨Zf, hZm, hZ0, hZp, hZb⟩ := hgrow n N θ v hv j₀
  obtain ⟨hL, hfull, -, -⟩ := km4_flat_profile_domain F P hU hP g hg v hv N
  classical
  let L := flatProfileLocus N (deriv (slopeCost g.1) v)
  let Zt : Config 1 → ℝ := fun w => if h : w ∈ L then Zf ⟨w, h⟩ else 0
  have hZt : Measurable Zt := Measurable.dite hZm measurable_const hL
  have hZt0 (w : Config 1) : 0 ≤ Zt w := by
    by_cases h : w ∈ L
    · simp only [Zt, h, ↓reduceDIte]
      exact hZ0 _
    · simp only [Zt, h, ↓reduceDIte, le_refl]
  let T := translate (vtx (r : ℤ) 0)
  have hT : MeasurePreserving T P P :=
    CurvatureVariance.Infra.FPP.IsIIDWeights.measurePreserving_translate hP _
  have hval : (P.comap (Subtype.val : L → Config 1)).map Subtype.val = P := by
    rw [map_comap_subtype_coe hL, Measure.restrict_eq_self_of_ae_mem hfull]
  refine ⟨Zt ∘ T, hZt.comp hT.measurable, fun w => hZt0 _, ?_, ?_⟩
  · have hf : Measurable (fun w => ENNReal.ofReal (Zt w ^ (8 : ℝ))) :=
      ENNReal.measurable_ofReal.comp (hZt.pow_const _)
    rw [show (∫⁻ w, ENNReal.ofReal ((Zt ∘ T) w ^ (8 : ℝ)) ∂P) =
        ∫⁻ w, ENNReal.ofReal (Zt w ^ (8 : ℝ)) ∂P from hT.lintegral_comp hf]
    conv_lhs => rw [← hval]
    rw [lintegral_map hf measurable_subtype_coe]
    refine le_of_eq_of_le ?_ hZp
    refine lintegral_congr fun w => ?_
    simp only [Zt, w.2, ↓reduceDIte]
    rfl
  · have h1 : ∀ᵐ w ∂P, ∀ h : w ∈ L, ∀ x : ℝ,
        |anchoredFlatPath N (deriv (slopeCost g.1) v) j₀
          ⟨U.transverse * ((n : ℕ) : ℝ) ^ ((2 : ℝ) / 3), mul_pos U.transverse_pos (by positivity)⟩
          ⟨U.height * ((n : ℕ) : ℝ) ^ ((1 : ℝ) / 3), mul_pos U.height_pos (by positivity)⟩
          ⟨w, h⟩ x| ≤ Zf ⟨w, h⟩ * (1 + |x|) ^ ((3 : ℝ) / 4) := by
      rw [← hval]
      refine (MeasurableEmbedding.subtype_coe hL).ae_map_iff.mpr ?_
      filter_upwards [hZb] with w hw h x
      exact hw x
    filter_upwards [hT.quasiMeasurePreserving.ae h1, hT.quasiMeasurePreserving.ae hfull]
      with w hw hwL
    refine ⟨hwL, fun y => ?_⟩
    have h := hw hwL y
    change _ ≤ (if h : T w ∈ L then Zf ⟨T w, h⟩ else 0) * _
    rw [dite_eq_left_of_eq_true (eq_true hwL)]
    exact h

/-- The excess of a strip cost over the free passage time has a uniform second moment over
chords of bounded slope. -/
theorem km4_strip_excess_moment (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (hU : UsefulLaw F) (hP : IsIIDWeights P F)
    (g : SmoothSlopeCost) (hg : IsTimeConstant P g.1) (A : ℝ) (hA : 0 ≤ A) :
    ∃ M : ℝ, 0 < M ∧ ∀ u v : Vertex 1, u.1 + 2 ≤ v.1 →
      |((v.2 0 - u.2 0 : ℤ) : ℝ)| ≤ A * (v.1 - u.1 : ℤ) →
      Measurable (fun w => (stripTime u.1 v.1 w u v).toReal - (passageTime w u v : ℝ)) ∧
      (∀ w, (passageTime w u v : ℝ) ≤ (stripTime u.1 v.1 w u v).toReal) ∧
      (∫⁻ w, ENNReal.ofReal
        (((stripTime u.1 v.1 w u v).toReal - (passageTime w u v : ℝ)) ^ 2) ∂P) ≤
        ENNReal.ofReal M := by
  obtain ⟨c, C, β, hc, hC, hβ, htail⟩ :=
    (km4_point_and_strip_tails F P hU hP g.1 hg).2 A hA
  obtain ⟨M, hM⟩ := km4_bpath_moment_of_tail hc hC hβ (p := 2) two_pos
  refine ⟨M + 1, by positivity, fun u v huv hslope => ?_⟩
  obtain ⟨hfin, ht⟩ := htail u v huv hslope
  let Y := fun w => (stripTime u.1 v.1 w u v).toReal - (passageTime w u v : ℝ)
  have hY : Measurable Y :=
    (measurable_stripTime _ _ _ _).ennreal_toReal.sub
      (CurvatureVariance.Infra.FPP.measurable_passageTime_real u v)
  have hle (w : Config 1) : (passageTime w u v : ℝ) ≤ (stripTime u.1 v.1 w u v).toReal := by
    have h := ENNReal.toReal_mono (hfin w).ne (passageTime_le_stripTime u.1 v.1 w u v)
    simpa only [ENNReal.coe_toReal] using h
  refine ⟨hY, hle, ?_⟩
  have hb := hM P Y 1 one_pos hY fun z hz => by
    refine (measure_mono fun w hw => ?_).trans (ht z hz)
    change z * 1 < |Y w| at hw
    rw [mul_one, abs_of_nonneg (sub_nonneg.mpr (hle w))] at hw
    exact hw
  simp only [Real.one_rpow, ENNReal.ofReal_one, mul_one] at hb
  calc
    _ = ∫⁻ w, ENNReal.ofReal (|Y w| ^ (2 : ℝ)) ∂P := by
      refine lintegral_congr fun w => ?_
      rw [Real.rpow_two, sq_abs]
    _ ≤ (M : ℝ≥0∞) := hb
    _ ≤ _ := by
      rw [← ENNReal.ofReal_coe_nnreal]
      exact ENNReal.ofReal_le_ofReal (by linarith)

/-- The square of a sum is at most twice the sum of the squares, under the integral. -/
theorem km4_lintegral_sq_add_le {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {f g : Ω → ℝ} (hf : Measurable f) :
    (∫⁻ w, ENNReal.ofReal ((f w + g w) ^ 2) ∂P) ≤
      2 * (∫⁻ w, ENNReal.ofReal (f w ^ 2) ∂P) + 2 * ∫⁻ w, ENNReal.ofReal (g w ^ 2) ∂P := by
  calc
    _ ≤ ∫⁻ w, (2 * ENNReal.ofReal (f w ^ 2) + 2 * ENNReal.ofReal (g w ^ 2)) ∂P := by
      refine lintegral_mono fun w => ?_
      rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num),
        ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by positivity) (by positivity)]
      exact ENNReal.ofReal_le_ofReal (by nlinarith [sq_nonneg (f w - g w)])
    _ = _ := by
      have hm : Measurable fun w => (2 : ℝ≥0∞) * ENNReal.ofReal (f w ^ 2) :=
        (ENNReal.measurable_ofReal.comp (hf.pow_const 2)).const_mul _
      rw [lintegral_add_left hm,
        lintegral_const_mul' _ _ (by simp), lintegral_const_mul' _ _ (by simp)]

end FPPFluctuations.Landscape.Lattice
