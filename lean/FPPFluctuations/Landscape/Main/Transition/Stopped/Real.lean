module

public import FPPFluctuations.Frozen.Landscape.Defs.ContinuumCriterion
public import FPPFluctuations.Landscape.Main.Transition.Stopped.Barrier
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import FPPFluctuations.Landscape.Main.Rank.Determinant.Finish
import FPPFluctuations.Landscape.Main.Rank.Step.StepKernel
import FPPFluctuations.Landscape.Main.Single.Markov.Adapted
import FPPFluctuations.Landscape.Main.Transition.Sample.OptionalSampling

/-!
# The stopped determinant identity at real parameters

Bounded optional sampling of the determinant martingale at the capped parabola
crossing gives `eq:stop` for positive real parameters (landscape.tex lines 719–724).
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace FPPFluctuations.Landscape.Transition

open KPZDirectedLandscape

/-- The real rank-test matrix at time `t`, with the grid test of the wedge at nonpositive time. -/
private noncomputable def stoppedRealMatrix {k : ℕ} (f : FiniteWedge)
    (lam mu : Fin k → Ioi (0 : ℝ)) (t : ℝ) (K : Field) : Matrix (Fin k) (Fin k) ℝ :=
  Matrix.of fun i j =>
    if ht : 0 < t then
      (Rank.rankProfileTest (lam i) (mu j) (evolveWedgeProfile f 0 t ht K)).toReal
    else (Rank.rankGridTest (lam i) (mu j) f.sites f.height).toReal

/-- Integrals of Borel-a.e.-measurable functions agree on the completion. -/
private theorem stopped_completion_transfer (μ : FieldLaw) {g : Field → ℂ}
    (hg : AEStronglyMeasurable g (μ : Measure Field)) :
    (Integrable (fun K : NullMeasurableSpace Field (μ : Measure Field) => g K)
        (μ : Measure Field).completion → Integrable g (μ : Measure Field)) ∧
      ∫ K : NullMeasurableSpace Field (μ : Measure Field), g K ∂(μ : Measure Field).completion =
        ∫ K, g K ∂(μ : Measure Field) := by
  let forget : NullMeasurableSpace Field (μ : Measure Field) → Field := fun K => K
  have hm : Measurable forget := fun A hA => hA.nullMeasurableSet
  have hmap : (μ : Measure Field).completion.map forget = (μ : Measure Field) := by
    exact (Rank.rank_step_map_completion μ measurable_id).trans Measure.map_id
  rw [← hmap] at hg
  refine ⟨fun hi => ?_, ?_⟩
  · rw [← hmap]
    exact (integrable_map_measure hg hm.aemeasurable).mpr hi
  · conv_rhs => rw [← hmap]
    exact (integral_map hm.aemeasurable hg).symm

private theorem stopped_isProbability_completion (μ : FieldLaw) :
    IsProbabilityMeasure (μ : Measure Field).completion :=
  ⟨(Measure.completion_apply _ _).trans measure_univ⟩

/-- Bounded optional sampling of the determinant martingale at the capped crossing. -/
private theorem stopped_optional_sampling {k : ℕ} (μ : FieldLaw) (hμ : continuum_criterion μ)
    (f : FiniteWedge) (c : Set.Ioi (0 : ℝ)) (D T : ℝ) (hT : 0 < T)
    (lam mu : Fin k → Set.Ioi (0 : ℝ)) :
    ∃ Y : NullMeasurableSpace Field (μ : Measure Field) → ℝ,
      Integrable Y (μ : Measure Field).completion ∧
      ∫ K, Y K ∂(μ : Measure Field).completion = (stoppedRealMatrix f lam mu 0 0).det ∧
      ∀ᵐ K ∂(μ : Measure Field), Y K =
        Real.exp (-parabolaStop K f c D T / 3 * ∑ i, ((lam i : ℝ) ^ 3 + (mu i : ℝ) ^ 3)) *
          (stoppedRealMatrix f lam mu (parabolaStop K f c D T) K).det := by
  obtain ⟨Mt, -, hmart, hcont, hmax, hident⟩ := Rank.rank_wedgeTest_det_martingale μ hμ f lam mu
  have := stopped_isProbability_completion μ
  have : (Rank.rankFieldFiltration μ).IsRightContinuous := by
    unfold Rank.rankFieldFiltration
    infer_instance
  have hadapt : ∀ (t : ℝ≥0) (ht : 0 < (t : ℝ)) (x : ℝ),
      Measurable[Rank.rankFieldFiltration μ t] (fun K => evolveWedge K f 0 t ht x) := by
    intro t ht x
    rw [Rank.rank_fieldFiltration_eq_singleUsualFiltration]
    exact (continuous_eval_const x).measurable.comp
      (Single.measurable_single_markovProfile_usual μ f t ht)
  have hstop := (parabolaStop_spec μ f c D T hT (Rank.rankFieldFiltration μ) hadapt).1
  let τ : Field → ℝ≥0 := fun K => (parabolaStop K f c D T).toNNReal
  have hτT : ∀ K, τ K ∈ Icc 0 T.toNNReal := fun K =>
    ⟨zero_le, Real.toNNReal_le_toNNReal (parabolaStop_mem_Icc K f c D T hT).2⟩
  have hτ : ∀ K, ((τ K : ℝ≥0) : ℝ) = parabolaStop K f c D T := fun K =>
    Real.coe_toNNReal _ (parabolaStop_mem_Icc K f c D T hT).1
  have hbound : ∀ᵐ K ∂(μ : Measure Field).completion, ∀ t ∈ Icc 0 T.toNNReal,
      |(Mt t K).det| ≤ (⨆ s : Icc (0 : ℝ≥0) T.toNNReal, |(Mt s K).det|) ^ (1 : ℝ) := by
    refine ae_of_all _ fun K t ht => ?_
    rw [Real.rpow_one]
    have hbdd : BddAbove (range fun s : Icc (0 : ℝ≥0) T.toNNReal => |(Mt s K).det|) := by
      have h := (isCompact_Icc (a := (0 : ℝ≥0)) (b := T.toNNReal)).bddAbove_image
        (hcont K).abs.continuousOn
      rwa [image_eq_range] at h
    exact le_ciSup hbdd (⟨t, ht⟩ : Icc (0 : ℝ≥0) T.toNNReal)
  obtain ⟨hint, hintegral⟩ := integral_at_bounded_stop (Ω := NullMeasurableSpace Field (μ : Measure Field)) hmart (Real.toNNReal_pos.mpr hT) hstop hτT
    (ae_of_all _ fun K => (hcont K).continuousOn) (hmax T.toNNReal 1 one_pos) hbound
  refine ⟨fun K : NullMeasurableSpace Field (μ : Measure Field) => (Mt (τ K) K).det, hint, ?_, ?_⟩
  · rw [hintegral]
    have h0 : ∀ᵐ K : NullMeasurableSpace Field (μ : Measure Field) ∂(μ : Measure Field).completion,
        (Mt 0 K).det = (stoppedRealMatrix f lam mu 0 0).det := by
      show ∀ᵐ K ∂(μ : Measure Field), (Mt 0 K).det = (stoppedRealMatrix f lam mu 0 0).det
      filter_upwards [hident] with K hK
      rw [hK 0]
      simp [stoppedRealMatrix]
    rw [integral_congr_ae h0, integral_const, probReal_univ, one_smul]
  · filter_upwards [hident] with K hK
    have h := hK (τ K)
    change _ = _ * (stoppedRealMatrix f lam mu ((τ K : ℝ≥0) : ℝ) K).det at h
    rw [hτ K] at h
    exact h

private theorem stopped_det_ofReal {k : ℕ} (A : Matrix (Fin k) (Fin k) ℝ)
    (B : Matrix (Fin k) (Fin k) ℂ) (h : ∀ i j, B i j = (A i j : ℂ)) :
    B.det = (A.det : ℂ) := by
  change B.det = Complex.ofRealHom A.det
  rw [RingHom.map_det]
  congr 1
  ext i j
  exact h i j

private theorem stopped_measurable_det {k : ℕ} {F : Field → Fin k → Fin k → ℂ}
    (hF : ∀ i j, Measurable fun K => F K i j) :
    Measurable fun K => (Matrix.of fun i j => F K i j).det := by
  simp only [Matrix.det_apply']
  exact Finset.measurable_sum _ fun s _ =>
    measurable_const.mul (Finset.measurable_prod _ fun i _ => hF (s i) i)

/-- The stopped martingale identity `eq:stop` for positive real parameters. -/
theorem integral_stopped_det_real {k : ℕ} (μ : FieldLaw) (hμ : continuum_criterion μ)
    (f : FiniteWedge) (c : Set.Ioi (0 : ℝ)) (D T R : ℝ) (hT : 0 < T) (_hTR : T ≤ R)
    (lam mu : Fin k → Set.Ioi (0 : ℝ)) :
    let L : Fin k → RightHalfPlane := fun i => ⟨((lam i : ℝ) : ℂ), (lam i).property⟩
    let M : Fin k → RightHalfPlane := fun i => ⟨((mu i : ℝ) : ℂ), (mu i).property⟩
    let Λ : ℂ := ∑ i, ((L i : ℂ) ^ 3 + (M i : ℂ) ^ 3) / 3
    let X := fun K : Field => Complex.exp (((R - parabolaStop K f c D T : ℝ) : ℂ) * Λ) *
      (Matrix.of fun i j => barrierTransform (stoppedBarrier f c D T K) (L i) (M j)).det
    Integrable X (μ : Measure Field) ∧
      ∫ K, X K ∂(μ : Measure Field) =
        Complex.exp ((R : ℂ) * Λ) * (Matrix.of fun i j => wedgeTransform f (L i) (M j)).det := by
  intro L M Λ X
  obtain ⟨Y, hYint, hYintegral, hY⟩ := stopped_optional_sampling μ hμ f c D T hT lam mu
  let S : ℝ := ∑ i, ((lam i : ℝ) ^ 3 + (mu i : ℝ) ^ 3)
  have hΛ : Λ = (S : ℂ) / 3 := by
    simp only [Λ, L, M, S]
    push_cast
    rw [Finset.sum_div]
  have hentry (K : Field) :
      (Matrix.of fun i j => barrierTransform (stoppedBarrier f c D T K) (L i) (M j)).det =
        ((stoppedRealMatrix f lam mu (parabolaStop K f c D T) K).det : ℂ) :=
    stopped_det_ofReal _ _ fun i j =>
      barrierTransform_stoppedBarrier_at_real f c D T K (lam i) (mu j)
  have hzero : (Matrix.of fun i j => wedgeTransform f (L i) (M j)).det =
      ((stoppedRealMatrix f lam mu 0 0).det : ℂ) := by
    refine stopped_det_ofReal _ _ fun i j => ?_
    simp only [stoppedRealMatrix, Matrix.of_apply, lt_irrefl, dite_false]
    exact Rank.rank_wedgeTransform_eq_gridTest f (lam i) (mu j)
  have hXae : ∀ᵐ K ∂(μ : Measure Field),
      X K = Complex.exp ((R : ℂ) * Λ) * (Y K : ℂ) := by
    filter_upwards [hY] with K hK
    simp only [X]
    rw [hentry K, hK, Complex.ofReal_mul, Complex.ofReal_exp, ← mul_assoc, ← Complex.exp_add,
      hΛ]
    congr 2
    simp only [S]
    push_cast
    ring
  have hXm : Measurable X := by
    have hσ := measurable_parabolaStop f c D T
    refine (Complex.continuous_exp.measurable.comp
      ((Complex.measurable_ofReal.comp (measurable_const.sub hσ)).mul_const Λ)).mul ?_
    exact stopped_measurable_det fun i j =>
      (measurable_stoppedBarrierTransform f c D T hT).comp
        (measurable_id.prodMk (measurable_const (a := (L i, M j))))
  have htransfer := stopped_completion_transfer μ hXm.aestronglyMeasurable
  have hXc : Integrable (fun K : NullMeasurableSpace Field (μ : Measure Field) => X K)
      (μ : Measure Field).completion :=
    (hYint.ofReal.const_mul (Complex.exp ((R : ℂ) * Λ))).congr (by
      filter_upwards [show ∀ᵐ K : NullMeasurableSpace Field (μ : Measure Field)
          ∂(μ : Measure Field).completion, X K = Complex.exp ((R : ℂ) * Λ) * (Y K : ℂ)
        from hXae] with K hK
      exact hK.symm)
  refine ⟨htransfer.1 hXc, ?_⟩
  rw [← htransfer.2, integral_congr_ae (show ∀ᵐ K : NullMeasurableSpace Field (μ : Measure Field)
      ∂(μ : Measure Field).completion, X K = Complex.exp ((R : ℂ) * Λ) * (Y K : ℂ) from hXae),
    integral_const_mul, integral_complex_ofReal, hYintegral, hzero]

end FPPFluctuations.Landscape.Transition
