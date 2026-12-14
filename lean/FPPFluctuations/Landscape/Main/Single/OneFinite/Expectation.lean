module

public import FPPFluctuations.Frozen.Landscape.Defs.ContinuumCriterion
public import KPZDirectedLandscape.Frozen.Defs.EvolveWedge
public import FPPFluctuations.Landscape.Main.Single.Reference.Integrands
public import FPPFluctuations.Landscape.Main.Single.Test.Defs
public import Mathlib.Topology.UniformSpace.LocallyUniformConvergence
import FPPFluctuations.Landscape.Main.Single.OneFinite.Continuation
import FPPFluctuations.Landscape.Main.Single.Output.Output
import FPPFluctuations.Landscape.Main.Single.TestTail.Tail
import FPPFluctuations.Landscape.Main.Single.TiltLimit.Limits
import FPPFluctuations.Landscape.Main.Single.TiltLimit.TiltedLaw
import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-! The finite-wedge single-test expectation in Proposition prop:one
(landscape.tex, lines 380–382). -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology BigOperators

namespace FPPFluctuations.Landscape.Single

open KPZDirectedLandscape

private theorem finite_singleTest_initial_and_evolved (μ : FieldLaw) (hμ : criterion_geometry μ)
    (W : ProbabilityMeasure C(ℝ, ℝ)) (hW : isTwoSidedWienerVar2 W)
    (t : ℝ) (ht : 0 < t) (f : FiniteWedge) (lam mu : Set.Ioi (0 : ℝ)) :
    singleTest W lam mu (wedgeBarrier f) < ⊤ ∧
      (∫⁻ K, singleTest W lam mu (fun y => (evolveWedge K f 0 t ht y : EReal))
        ∂(μ : Measure Field)) < ⊤ := by
  obtain ⟨_, _, M, b, hb, hupper⟩ := wedgeBarrier_parabolic f
  obtain ⟨_, _, _, _, htail⟩ := singleTest_tail W hW lam mu b hb
  refine ⟨(htail M _ hupper).1.trans_lt ENNReal.ofReal_lt_top, ?_⟩
  simp_rw [← forwardAction_wedgeBarrier]
  obtain ⟨b', C, hb', hC, V, hV, _, hmoment, hevent⟩ :=
    exists_single_output_envelope μ hμ b t hb ht
  obtain ⟨_, D, _, hD, htail'⟩ := singleTest_tail W hW lam mu b' hb'
  let a := (lam : ℝ) + mu
  have ha : 0 < a := add_pos lam.property mu.property
  let c := ENNReal.ofReal (D * Real.exp (a * (M + C)))
  let weight (K : Field) := Real.exp ((a * C) * V K)
  have hmeas : Measurable weight := (measurable_const.mul hV).exp
  have hfinite : (∫⁻ K, ENNReal.ofReal (weight K) ∂(μ : Measure Field)) < ⊤ :=
    (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ => (Real.exp_pos _).le)).mp
      (hmoment (a * C) (mul_pos ha hC)).hasFiniteIntegral
  have hdom : ∀ᵐ K ∂(μ : Measure Field),
      singleTest W lam mu (forwardAction K 0 t ht (wedgeBarrier f)) ≤
        c * ENNReal.ofReal (weight K) := by
    filter_upwards [hevent] with K hK
    refine (htail' (M + C * (1 + V K)) _ (hK t ht le_rfl _ M hupper)).1.trans_eq ?_
    have hexponent : a * (M + C * (1 + V K)) = a * (M + C) + (a * C) * V K := by ring
    change ENNReal.ofReal (D * Real.exp (a * (M + C * (1 + V K)))) =
      ENNReal.ofReal (D * Real.exp (a * (M + C))) * ENNReal.ofReal (Real.exp ((a * C) * V K))
    rw [hexponent, Real.exp_add, ← mul_assoc,
      ENNReal.ofReal_mul (mul_nonneg hD.le (Real.exp_pos _).le)]
  refine (lintegral_mono_ae hdom).trans_lt ?_
  rw [lintegral_const_mul c hmeas.ennreal_ofReal]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfinite

/-- Proposition prop:one on finite-wedge data, conditional on the small-ball cubic limit. -/
theorem lintegral_singleTest_evolveWedge_of_inputs
    (h_exists_single_cubic_diagonal_limit :
      ∀ (μ : FieldLaw) (_hμ : continuum_criterion μ)
        (W : ProbabilityMeasure C(ℝ, ℝ)) (_hW : isTwoSidedWienerVar2 W)
        (t : ℝ) (ht : 0 < t) (f : FiniteWedge),
        ∃ ε > (0 : ℝ),
          TendstoLocallyUniformlyOn
            (fun (R : ℕ) p => ∫ w, singleDiagonalIntegrand R (w.2 (-(R : ℝ))) (w.2 R)
              (singleForwardMaximum t ht f univ w).toReal p ∂singleProductLaw μ W)
            (fun p => Complex.exp (t * (p.1 ^ 3 + p.2 ^ 3) / 3) *
              ∫ B, singleDiagonalIntegrand (wedgeRadius f) (B (-wedgeRadius f)) (B (wedgeRadius f))
                (centeredWedgeMaximum f B) p ∂(W : Measure C(ℝ, ℝ)))
            atTop (Metric.ball 0 ε))
    (μ : FieldLaw) (hμ : continuum_criterion μ)
    (W : ProbabilityMeasure C(ℝ, ℝ)) (hW : isTwoSidedWienerVar2 W)
    (t : ℝ) (ht : 0 < t) (f : FiniteWedge) (lam mu : Set.Ioi (0 : ℝ)) :
    let E := ∫⁻ K, singleTest W lam mu (fun y => (evolveWedge K f 0 t ht y : EReal)) ∂(μ : Measure Field)
    E < ⊤ ∧ E = ENNReal.ofReal (Real.exp (t * ((lam : ℝ) ^ 3 + (mu : ℝ) ^ 3) / 3)) *
      singleTest W lam mu (wedgeBarrier f) := by
  intro E
  let I := singleTest W lam mu (wedgeBarrier f)
  let a : ℝ := (lam : ℝ) + mu
  let c : ℝ := Real.exp (t * ((lam : ℝ) ^ 3 + (mu : ℝ) ^ 3) / 3)
  have ha : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (add_pos lam.property mu.property).ne'
  obtain ⟨hI, hE⟩ := finite_singleTest_initial_and_evolved μ hμ.2.2.2.1 W hW t ht f lam mu
  have hlim := tendsto_single_cubic_diagonal_of_small_ball μ hμ W hW t ht f
    (h_exists_single_cubic_diagonal_limit μ hμ W hW t ht f)
    ((lam : ℝ), (mu : ℝ)) (by simpa only [Complex.ofReal_re] using Set.mem_Ioi.mp lam.property)
    (by simpa only [Complex.ofReal_re] using Set.mem_Ioi.mp mu.property)
  have heq := tendsto_nhds_unique
    (tendsto_single_real_diagonal μ hμ.2.2.2.1 W hW t ht f lam mu) hlim
  have href : (∫ B, singleDiagonalIntegrand (wedgeRadius f) (B (-wedgeRadius f)) (B (wedgeRadius f))
      (centeredWedgeMaximum f B) ((lam : ℝ), (mu : ℝ)) ∂(W : Measure C(ℝ, ℝ))) =
      (a : ℂ) * (I.toReal : ℂ) := by
    simpa only [a, I, singleReferenceIntegrand, singleDiagonalIntegrand, Complex.ofReal_add]
      using integral_single_real_reference W hW f lam mu
  have hc : Complex.exp ((t : ℂ) * (((lam : ℝ) : ℂ) ^ 3 + ((mu : ℝ) : ℂ) ^ 3) / 3) =
      (c : ℂ) := by
    dsimp only [c]
    push_cast
    rfl
  change (a : ℂ) * (E.toReal : ℂ) =
    Complex.exp ((t : ℂ) * (((lam : ℝ) : ℂ) ^ 3 + ((mu : ℝ) : ℂ) ^ 3) / 3) * _ at heq
  rw [href, hc, mul_left_comm] at heq
  have hreal : E.toReal = c * I.toReal := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_mul]
    exact mul_left_cancel₀ ha heq
  have hc_pos : 0 ≤ c := Real.exp_nonneg _
  refine ⟨hE, ?_⟩
  change E = ENNReal.ofReal c * I
  calc
    E = ENNReal.ofReal E.toReal := (ENNReal.ofReal_toReal hE.ne).symm
    _ = ENNReal.ofReal c * ENNReal.ofReal I.toReal := by rw [hreal, ENNReal.ofReal_mul hc_pos]
    _ = ENNReal.ofReal c * I := congrArg (ENNReal.ofReal c * ·) (ENNReal.ofReal_toReal hI.ne)

end FPPFluctuations.Landscape.Single

end
