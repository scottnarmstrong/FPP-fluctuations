module

public import FPPFluctuations.Landscape.Main.Transition.Unstop.Terminal
import FPPFluctuations.Landscape.Main.Transition.Invert.LawBounds
import FPPFluctuations.Landscape.Main.Transition.Invert.Profile
import FPPFluctuations.Landscape.Main.Transition.Series.ProfileFormula
import KPZDirectedLandscape.KPZFixedPoint.Inversion.Profile
import KPZDirectedLandscape.KPZFixedPoint.Threshold.Continuity
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# The law of the profile at a positive time

Letting the extra time `η ↓ 0` in eq:unstop, small-time inversion of the profile sandwiches
MQR's transition CDF at time `T` between the probabilities of strict and weak threshold
events; continuity in the thresholds then identifies the finite-dimensional laws of the
profile at time `T` (landscape.tex lines 736–740), conditionally on the stopped Fredholm
identity.

Route note: the paper identifies the limit laws directly and needs no continuity of
distribution functions at prescribed thresholds. Here the bounds are taken at fixed thresholds
and closed with `continuous_mqrCdf_thresholds`, an unconditional theorem of the KPZ package.
-/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace FPPFluctuations.Landscape.Transition

open KPZDirectedLandscape

private theorem law_measurable_eval (f : FiniteWedge) (T : ℝ) (hT : 0 < T) (x : ℝ) :
    Measurable (fun K : Field => evolveWedge K f 0 T hT x) :=
  ((continuous_stop_wedge_eval f).comp
    (continuous_id.prodMk (continuous_const (y := ((⟨T, hT⟩ : Ioi (0 : ℝ)), x))))).measurable

private theorem law_tendsto_positiveAtZero :
    Tendsto (fun n : ℕ => (⟨1 / ((n : ℝ) + 1), Nat.one_div_pos_of_nat⟩ : Set.Ioi (0 : ℝ)))
      atTop KPZFixedPoint.positiveAtZero :=
  tendsto_comap_iff.mpr (tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
    Eventually.of_forall fun _ => Nat.one_div_pos_of_nat⟩)

/-- Small-time inversion along `η = 1/(n+1)`: MQR's transition CDF at time `T` lies between
the probabilities of the strict and the weak threshold events of the profile at time `T`,
conditionally on the stopped Fredholm identity at every remaining time and level. -/
theorem measureReal_lt_le_mqrCdf_le_measureReal_of_inputs {m : ℕ} (μ : FieldLaw)
    (hμ : continuum_criterion μ) (f : FiniteWedge) (c : Set.Ioi (0 : ℝ)) (T : ℝ)
    (hT : 0 < T) (hc : ∀ᵐ K ∂(μ : Measure Field), K ∈ boundedEvolution f c T)
    (ξ : Fin m → ℝ) (hξ : StrictMono ξ) (b : Fin m → ℝ)
    (h_stop : ∀ (η : ℝ) (hη : 0 < η) (D : ℝ), barrier_below_parabola (.inl f) D c →
      Integrable (fun K => barrierCdf (stoppedBarrier f c D T K)
          (stopRemaining f c D T η hT hη K) ξ hξ b) (μ : Measure Field) ∧
      ∫ K, barrierCdf (stoppedBarrier f c D T K) (stopRemaining f c D T η hT hη K) ξ hξ b
          ∂(μ : Measure Field) = mqrCdf f ⟨T + η, add_pos hT hη⟩ ξ hξ b) :
    (μ : Measure Field).real {K | ∀ i, evolveWedge K f 0 T hT (ξ i) < b i} ≤
        mqrCdf f ⟨T, hT⟩ ξ hξ b ∧
      mqrCdf f ⟨T, hT⟩ ξ hξ b ≤
        (μ : Measure Field).real {K | ∀ i, evolveWedge K f 0 T hT (ξ i) ≤ b i} := by
  have hη (n : ℕ) : 0 < 1 / ((n : ℝ) + 1) := Nat.one_div_pos_of_nat
  have hψm (n : ℕ) := aestronglyMeasurable_terminalProfileCdf_of_inputs μ f c T _ hT (hη n)
    hc ξ hξ b (h_stop _ (hη n))
  have hψ (n : ℕ) (K : Field) :=
    terminalProfileCdf_mem_Icc f c T hT ⟨_, hη n⟩ ξ hξ b K
  have hL : Tendsto (fun n : ℕ =>
      ∫ K, terminalProfileCdf f c T hT ⟨_, hη n⟩ ξ hξ b K ∂(μ : Measure Field)) atTop
      (𝓝 (mqrCdf f ⟨T, hT⟩ ξ hξ b)) := by
    simp_rw [fun n : ℕ => integral_terminalProfileCdf_of_inputs μ hμ f c T _ hT (hη n) hc
      ξ hξ b (h_stop _ (hη n))]
    refine ((continuous_mqrCdf_time f ξ hξ b).tendsto ⟨T, hT⟩).comp
      (tendsto_subtype_rng.mpr ?_)
    simpa using (tendsto_const_nhds (x := T)).add tendsto_one_div_add_atTop_nhds_zero_nat
  have hmeas (p : ℝ → ℝ → Prop) (hp : ∀ i, MeasurableSet
      {K : Field | p (evolveWedge K f 0 T hT (ξ i)) (b i)}) :
      MeasurableSet {K : Field | ∀ i, p (evolveWedge K f 0 T hT (ξ i)) (b i)} := by
    rw [ofPred_forall]
    exact MeasurableSet.iInter hp
  constructor
  · refine measureReal_le_of_tendsto_one
      (hmeas (· < ·) fun i => measurableSet_lt (law_measurable_eval f T hT _) measurable_const)
      hψm hψ ?_ hL
    filter_upwards [hc] with K hK hA
    obtain ⟨h, hh, heq⟩ := exists_terminalProfileCdf_eq hT hK ξ hξ b
    simp_rw [heq]
    have hA' : ∀ i, h.val (ξ i) < b i := by rw [hh]; exact hA
    have hlim := KPZFixedPoint.tendsto_profileCdf_atZero h ξ hξ b fun i => (hA' i).ne
    rw [ite_eq_left hA'] at hlim
    exact hlim.comp law_tendsto_positiveAtZero
  · refine le_measureReal_of_tendsto_zero
      (hmeas (· ≤ ·) fun i => measurableSet_le (law_measurable_eval f T hT _) measurable_const)
      hψm hψ ?_ hL
    filter_upwards [hc] with K hK hB
    obtain ⟨h, hh, heq⟩ := exists_terminalProfileCdf_eq hT hK ξ hξ b
    simp_rw [heq]
    have hB' : ∃ i, b i < h.val (ξ i) := by
      obtain ⟨i, hi⟩ : ∃ i, b i < evolveWedge K f 0 T hT (ξ i) := by
        simpa only [mem_ofPred_eq, not_forall, not_le] using hB
      refine ⟨i, ?_⟩
      rw [hh]
      exact hi
    exact (tendsto_profileCdf_atZero_of_exists_lt h ξ hξ b hB').comp
      law_tendsto_positiveAtZero

/-- The finite-dimensional laws of the profile at a positive time are MQR's transition CDFs
(landscape.tex lines 736–740), conditionally on the stopped Fredholm identity at every
parabola slope, remaining time, threshold vector and level. -/
theorem measureReal_evolveWedge_le_eq_mqrCdf_of_inputs {m : ℕ} (μ : FieldLaw)
    (hμ : continuum_criterion μ) (f : FiniteWedge) (T : ℝ) (hT : 0 < T)
    (ξ : Fin m → ℝ) (hξ : StrictMono ξ) (b : Fin m → ℝ)
    (h_stop : ∀ (c : Set.Ioi (0 : ℝ)) (η : ℝ) (hη : 0 < η) (b' : Fin m → ℝ) (D : ℝ),
      barrier_below_parabola (.inl f) D c →
      Integrable (fun K => barrierCdf (stoppedBarrier f c D T K)
          (stopRemaining f c D T η hT hη K) ξ hξ b') (μ : Measure Field) ∧
      ∫ K, barrierCdf (stoppedBarrier f c D T K) (stopRemaining f c D T η hT hη K) ξ hξ b'
          ∂(μ : Measure Field) = mqrCdf f ⟨T + η, add_pos hT hη⟩ ξ hξ b') :
    (μ : Measure Field).real {K | ∀ i, evolveWedge K f 0 T hT (ξ i) ≤ b i} =
      mqrCdf f ⟨T, hT⟩ ξ hξ b := by
  obtain ⟨c, hc⟩ := ae_boundedEvolution μ hμ f T hT
  have hbound (b' : Fin m → ℝ) := measureReal_lt_le_mqrCdf_le_measureReal_of_inputs μ hμ f c T
    hT hc ξ hξ b' fun η hη => h_stop c η hη b'
  refine le_antisymm ?_ (hbound b).2
  have hshift : Tendsto (fun ε : ℝ => b + fun _ => ε) (𝓝[>] 0) (𝓝 b) := by
    have h : Tendsto (fun ε : ℝ => b + fun _ : Fin m => ε) (𝓝 0)
        (𝓝 (b + fun _ : Fin m => (0 : ℝ))) :=
      (continuous_const.add (continuous_pi fun _ => continuous_id)).tendsto 0
    have h0 : (b + fun _ : Fin m => (0 : ℝ)) = b := by
      funext i
      simp
    rw [h0] at h
    exact h.mono_left nhdsWithin_le_nhds
  refine ge_of_tendsto
    (((KPZFixedPoint.continuous_mqrCdf_thresholds f ⟨T, hT⟩ ξ hξ).tendsto b).comp hshift) ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hsub : {K : Field | ∀ i, evolveWedge K f 0 T hT (ξ i) ≤ b i} ⊆
      {K : Field | ∀ i, evolveWedge K f 0 T hT (ξ i) < (b + fun _ : Fin m => ε) i} := by
    intro K hK i
    have hKi : evolveWedge K f 0 T hT (ξ i) ≤ b i := hK i
    simp only [Pi.add_apply]
    linarith [mem_Ioi.mp hε]
  exact (measureReal_mono hsub).trans (hbound _).1
