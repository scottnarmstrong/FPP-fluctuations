module

public import FPPFluctuations.Frozen.Landscape.Defs.ContinuumCriterion
public import FPPFluctuations.Frozen.Landscape.Defs.IsTwoSidedWienerVar2
public import FPPFluctuations.Landscape.Main.Single.Test.Defs
import FPPFluctuations.Landscape.Main.Single.One.Monotone
import FPPFluctuations.Landscape.Main.Single.Output.Output
import FPPFluctuations.Landscape.Main.Single.TestTail.Tail
import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-! The single-test expectation identity on the parabolic barrier domain
of landscape.tex, lines 266–272 and 384. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology BigOperators

namespace FPPFluctuations.Landscape.Single

open KPZDirectedLandscape

private theorem lintegral_singleTest_forwardAction_finite (μ : FieldLaw)
    (hμ : criterion_geometry μ) (W : ProbabilityMeasure C(ℝ, ℝ)) (hW : isTwoSidedWienerVar2 W)
    (t : ℝ) (ht : 0 < t) (h : Barrier) (hh : parabolic_barrier h)
    (lam mu : Set.Ioi (0 : ℝ)) :
    (∫⁻ K, singleTest W lam mu (forwardAction K 0 t ht h) ∂(μ : Measure Field)) < ⊤ := by
  obtain ⟨_, _, M, b, hb, hupper⟩ := hh
  obtain ⟨b', C, hb', hC, V, hV, _, hmoment, hevent⟩ :=
    exists_single_output_envelope μ hμ b t hb ht
  obtain ⟨_, D, _, hD, htail⟩ := singleTest_tail W hW lam mu b' hb'
  let a := (lam : ℝ) + mu
  have ha : 0 < a := add_pos lam.property mu.property
  let c := ENNReal.ofReal (D * Real.exp (a * (M + C)))
  let weight (K : Field) := Real.exp ((a * C) * V K)
  have hmeas : Measurable weight :=
    (measurable_const.mul hV).exp
  have hfinite : (∫⁻ K, ENNReal.ofReal (weight K) ∂(μ : Measure Field)) < ⊤ :=
    (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ => (Real.exp_pos _).le)).mp
      (hmoment (a * C) (mul_pos ha hC)).hasFiniteIntegral
  have hdom : ∀ᵐ K ∂(μ : Measure Field),
      singleTest W lam mu (forwardAction K 0 t ht h) ≤ c * ENNReal.ofReal (weight K) := by
    filter_upwards [hevent] with K hK
    refine (htail (M + C * (1 + V K)) _ (hK t ht le_rfl h M hupper)).1.trans_eq ?_
    have hexponent : a * (M + C * (1 + V K)) = a * (M + C) + (a * C) * V K := by ring
    change ENNReal.ofReal (D * Real.exp (a * (M + C * (1 + V K)))) =
      ENNReal.ofReal (D * Real.exp (a * (M + C))) * ENNReal.ofReal (Real.exp ((a * C) * V K))
    rw [hexponent, Real.exp_add, ← mul_assoc,
      ENNReal.ofReal_mul (mul_nonneg hD.le (Real.exp_pos _).le)]
  refine (lintegral_mono_ae hdom).trans_lt ?_
  rw [lintegral_const_mul c hmeas.ennreal_ofReal]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfinite

/-- Proposition prop:one on its full barrier domain (ls:266–272, 384),
conditional on the prescribed finite-wedge identity. -/
theorem lintegral_singleTest_forwardAction_of_inputs
    (h_lintegral_singleTest_evolveWedge :
      ∀ (μ : FieldLaw) (_hμ : continuum_criterion μ)
        (W : ProbabilityMeasure C(ℝ, ℝ)) (_hW : isTwoSidedWienerVar2 W)
        (t : ℝ) (ht : 0 < t) (f : FiniteWedge) (lam mu : Set.Ioi (0 : ℝ)),
        let E := ∫⁻ K, singleTest W lam mu (fun y => (evolveWedge K f 0 t ht y : EReal)) ∂(μ : Measure Field)
        E < ⊤ ∧ E = ENNReal.ofReal (Real.exp (t * ((lam : ℝ) ^ 3 + (mu : ℝ) ^ 3) / 3)) *
          singleTest W lam mu (wedgeBarrier f))
    (μ : FieldLaw) (hμ : continuum_criterion μ)
    (W : ProbabilityMeasure C(ℝ, ℝ)) (hW : isTwoSidedWienerVar2 W)
    (t : ℝ) (ht : 0 < t) (h : Barrier) (hh : parabolic_barrier h)
    (lam mu : Set.Ioi (0 : ℝ)) :
    let E := ∫⁻ K, singleTest W lam mu (forwardAction K 0 t ht h) ∂(μ : Measure Field)
    E < ⊤ ∧ E = ENNReal.ofReal (Real.exp (t * ((lam : ℝ) ^ 3 + (mu : ℝ) ^ 3) / 3)) *
      singleTest W lam mu h := by
  dsimp only
  refine ⟨lintegral_singleTest_forwardAction_finite μ hμ.2.2.2.1 W hW t ht h hh lam mu, ?_⟩
  obtain ⟨f, hinitial, hevolved⟩ :=
    exists_singleTest_wedge_lintegral_exhaustion (μ : Measure Field) W lam mu 0 t ht h hh
  rw [hevolved, hinitial, ENNReal.mul_iSup]
  refine iSup_congr fun n => ?_
  simp_rw [show ∀ (K : Field), forwardAction K 0 t ht (wedgeBarrier (f n)) =
    (fun y => (evolveWedge K (f n) 0 t ht y : EReal)) from
    fun K => funext (forwardAction_wedgeBarrier K (f n) 0 t ht)]
  exact (h_lintegral_singleTest_evolveWedge μ hμ W hW t ht (f n) lam mu).2

end FPPFluctuations.Landscape.Single
