module

public import FPPFluctuations.Landscape.Main.Lattice.Currentlimit.Functional
public import FPPFluctuations.Landscape.Main.Lattice.Join.Locus
public import FPPFluctuations.Frozen.Landscape.Defs.IsSigma
public import FPPFluctuations.Frozen.Landscape.Defs.LatticeUnitsFormula
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import FPPFluctuations.Landscape.Main.Lattice.Currentlimit.Envelope
import FPPFluctuations.Landscape.Main.Lattice.Currentlimit.Identity
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Comap

/-! Uniform second moments for the joint one-cut vector and the cost of truncating its minimum
(landscape.tex, lines 1052–1058). -/

public section

namespace FPPFluctuations.Landscape.Lattice

open MeasureTheory ProbabilityTheory Filter Set CurvatureVariance FPPLattice FPPCurvature
open CurvatureVariance.Infra.FPP (translate)
open scoped ENNReal NNReal Topology BoundedContinuousFunction

/-- A linearly growing objective with a bounded test value has its infimum between the two
envelopes. -/
theorem km4_glb_bounds {O : ℝ → ℝ} {V W Vu o : ℝ} (hV : IsGLB (range O) V)
    (hlow : ∀ y, |y| - W ≤ O y) (hup : O o ≤ Vu) : -W ≤ V ∧ V ≤ Vu :=
  ⟨hV.2 (by rintro _ ⟨y, rfl⟩; linarith [hlow y, abs_nonneg y]), (hV.1 ⟨o, rfl⟩).trans hup⟩

/-- A random vector on a full-measure locus agreeing with `Φ` off `B` has test integrals within
`2 ‖f‖ P(B)` of those of `Φ`. -/
theorem km4_integral_map_comap_close {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {L : Set Ω} (hL : MeasurableSet L) (hfull : ∀ᵐ w ∂P, w ∈ L)
    {l : ℕ} {Vec : L → Fin l → ℝ} (hVec : Measurable Vec) {Φ : Ω → Fin l → ℝ}
    (hΦ : Measurable Φ) {B : Set Ω} (hB : MeasurableSet B)
    (hgood : ∀ᵐ w ∂P, ∀ hw : w ∈ L, w ∉ B → Vec ⟨w, hw⟩ = Φ w) (f : (Fin l → ℝ) →ᵇ ℝ) :
    |∫ y, f y ∂((P.comap Subtype.val).map Vec) - ∫ w, f (Φ w) ∂P| ≤ 2 * ‖f‖ * P.real B := by
  let Q := P.comap (Subtype.val : L → Ω)
  have hval : Q.map Subtype.val = P := by
    rw [map_comap_subtype_coe hL, Measure.restrict_eq_self_of_ae_mem hfull]
  have : IsProbabilityMeasure Q :=
    (Measure.isProbabilityMeasure_map_iff measurable_subtype_coe.aemeasurable).1
      (hval ▸ ‹IsProbabilityMeasure P›)
  have hf := f.continuous.measurable
  have hΦP : ∫ w, f (Φ w) ∂P = ∫ v, f (Φ v.1) ∂Q := by
    conv_lhs => rw [← hval]
    exact integral_map measurable_subtype_coe.aemeasurable (hf.comp hΦ).aestronglyMeasurable
  have hBP : P.real B = Q.real (Subtype.val ⁻¹' B) := by
    rw [measureReal_def, measureReal_def, ← Measure.map_apply measurable_subtype_coe hB, hval]
  have hi1 : Integrable (fun v : L => f (Vec v)) Q :=
    Integrable.of_bound (hf.comp hVec).aestronglyMeasurable ‖f‖
      (Eventually.of_forall fun v => f.norm_coe_le_norm _)
  have hi2 : Integrable (fun v : L => f (Φ v.1)) Q :=
    Integrable.of_bound (hf.comp (hΦ.comp measurable_subtype_coe)).aestronglyMeasurable ‖f‖
      (Eventually.of_forall fun v => f.norm_coe_le_norm _)
  rw [integral_map hVec.aemeasurable f.continuous.aestronglyMeasurable, hΦP, hBP]
  change |∫ v, f (Vec v) ∂Q - ∫ v, f (Φ v.1) ∂Q| ≤ _
  rw [← integral_sub hi1 hi2]
  have hgood' : ∀ᵐ v ∂Q, ‖f (Vec v) - f (Φ v.1)‖ ≤
      (Subtype.val ⁻¹' B).indicator (fun _ => 2 * ‖f‖) v := by
    rw [← hval] at hgood
    filter_upwards [(MeasurableEmbedding.subtype_coe hL).ae_map_iff.mp hgood] with v hv
    by_cases hb : v.1 ∈ B
    · rw [indicator_of_mem (show v ∈ Subtype.val ⁻¹' B from hb), ← dist_eq_norm]
      exact f.dist_le_two_norm _ _
    · rw [indicator_of_notMem (show v ∉ Subtype.val ⁻¹' B from hb), hv v.2 hb, sub_self,
        norm_zero]
  have hint : Integrable ((Subtype.val ⁻¹' B).indicator (fun _ => 2 * ‖f‖)) Q :=
    (integrable_const _).indicator (measurable_subtype_coe hB)
  refine (Real.norm_eq_abs _ ▸ norm_integral_le_of_norm_le hint hgood').trans_eq ?_
  rw [integral_indicator_const _ (measurable_subtype_coe hB), smul_eq_mul]
  ring

/-- Chebyshev's inequality for a square moment. -/
theorem km4_measure_le_of_sq_moment {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {X : Ω → ℝ} (hX : Measurable X) {C Y : ℝ} (hY : 0 < Y)
    (hC : (∫⁻ w, ENNReal.ofReal (X w ^ 2) ∂P) ≤ ENNReal.ofReal C) :
    P {w | Y ≤ X w} ≤ ENNReal.ofReal (C / Y ^ 2) := by
  have hY2 : 0 < Y ^ 2 := by positivity
  calc P {w | Y ≤ X w} ≤ P {w | ENNReal.ofReal (Y ^ 2) ≤ ENNReal.ofReal (X w ^ 2)} := by
        refine measure_mono fun w hw => ?_
        exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hY.le hw 2)
    _ ≤ (∫⁻ w, ENNReal.ofReal (X w ^ 2) ∂P) / ENNReal.ofReal (Y ^ 2) :=
        meas_ge_le_lintegral_div (ENNReal.measurable_ofReal.comp (hX.pow_const 2)).aemeasurable
          (ENNReal.ofReal_pos.mpr hY2).ne' ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal C / ENNReal.ofReal (Y ^ 2) := by gcongr
    _ = ENNReal.ofReal (C / Y ^ 2) := (ENNReal.ofReal_div_of_pos hY2).symm

/-- Uniform second moments of the joint one-cut vector (ls:1052–1058). -/
theorem km4_current_vector_moment (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (g : SmoothSlopeCost) (ζ : ProbeExponent)
    (σ : Slope → ℝ) (hσ : is_sigma P g ζ σ) (hg₂ : ∀ θ : Slope, 0 < slopeCurvature g θ)
    (hU : UsefulLaw F) (hP : IsIIDWeights P F) (hg : IsTimeConstant P g.1)
    (t d R : ℝ) (ht : 0 < t) (hR : 1 ≤ R) :
    let U := fun θ : Slope => latticeUnits g σ θ (hσ.2.1 θ) (hg₂ θ)
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ+ in atTop, ∀ (θ : Slope) (r N : ℕ+), 2 ≤ (r : ℕ) →
      ∀ (j₀ : ℤ) {l : ℕ} (i : Fin l → ℤ),
      let a := (U θ).transverse * ((n : ℕ) : ℝ) ^ ((2 : ℝ) / 3)
      let b := (U θ).height * ((n : ℕ) : ℝ) ^ ((1 : ℝ) / 3)
      let q := slopeTilt g θ - d * b / a
      (∃ v : ℝ, |v| ≤ 5 / 4 ∧ q = deriv (slopeCost g.1) v) →
      t / 2 ≤ ((r : ℕ) : ℝ) / (n : ℕ) → ((r : ℕ) : ℝ) / (n : ℕ) ≤ 2 * t →
      |(j₀ : ℝ) - (θ : ℝ) * ((r : ℕ) : ℝ)| ≤ 1 / 2 → (∀ e, |(i e : ℝ) / a| ≤ R) →
      ∀ e, (∫⁻ y, ENNReal.ofReal (y e ^ 2) ∂((P.comap Subtype.val).map
        (km4CurrentVector n g θ (U θ) r N q i j₀))) ≤ ENNReal.ofReal C := by
  intro U
  obtain ⟨C, hC, hev⟩ := km4_current_envelope F P g ζ σ hσ hg₂ hU hP hg t d R ht hR
  refine ⟨C, hC, ?_⟩
  filter_upwards [hev] with n hn
  intro θ r N hr j₀ l i a b q hq hr1 hr2 hj₀ hi e
  obtain ⟨W, Vu, hWm, hVm, hW0, hV0, hmom, hae⟩ := hn θ r N hr j₀ (i e) hq hr1 hr2 hj₀ (hi e)
  have hglb := km4_current_vector_isGLB F P hU hP g hg n θ (U θ) r N hr j₀ d i hq
  obtain ⟨v, hv, hqv⟩ := hq
  have hloc := km4_current_locus F P hU hP g hg v hv r N i
  rw [← hqv] at hloc
  obtain ⟨hL, hfull⟩ := hloc
  let Q := P.comap (Subtype.val : km4CurrentLocus r N q i → Config 1)
  have hval : Q.map Subtype.val = P := by
    rw [map_comap_subtype_coe hL, Measure.restrict_eq_self_of_ae_mem hfull]
  have hmeas := km4_current_vector_measurable n g θ (U θ) r N q i j₀
  have hpt : ∀ᵐ w ∂P, ∀ hw : w ∈ km4CurrentLocus r N q i,
      km4CurrentVector n g θ (U θ) r N q i j₀ ⟨w, hw⟩ e ^ 2 ≤ (Vu w + W w) ^ 2 := by
    filter_upwards [hglb, hae] with w hgw haw hw
    obtain ⟨_, hgw⟩ := hgw
    obtain ⟨hlow, hup⟩ := haw
    obtain ⟨h1, h2⟩ := km4_glb_bounds (hgw e) hlow hup
    have h3 := hW0 w
    have h4 := hV0 w
    exact sq_le_sq' (by linarith) (by linarith)
  rw [← hval] at hpt
  have hptQ := (MeasurableEmbedding.subtype_coe hL).ae_map_iff.mp hpt
  have hm : Measurable fun y : Fin l → ℝ => ENNReal.ofReal (y e ^ 2) :=
    ENNReal.measurable_ofReal.comp ((measurable_pi_apply e).pow_const 2)
  rw [lintegral_map hm hmeas]
  calc (∫⁻ v, ENNReal.ofReal (km4CurrentVector n g θ (U θ) r N q i j₀ v e ^ 2) ∂Q) ≤
        ∫⁻ v, ENNReal.ofReal ((Vu v.1 + W v.1) ^ 2) ∂Q := by
        refine lintegral_mono_ae ?_
        filter_upwards [hptQ] with v hv
        exact ENNReal.ofReal_le_ofReal (hv v.2)
    _ ≤ ENNReal.ofReal C := by
        refine le_of_eq_of_le ?_ hmom
        conv_rhs => rw [← hval]
        have hm' : Measurable fun w => ENNReal.ofReal ((Vu w + W w) ^ 2) :=
          ENNReal.measurable_ofReal.comp ((hVm.add hWm).pow_const 2)
        exact (lintegral_map hm' measurable_subtype_coe).symm

end FPPFluctuations.Landscape.Lattice
