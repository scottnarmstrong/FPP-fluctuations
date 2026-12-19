module

public import FPPFluctuations.Landscape.Main.Transition.Stopped.Barrier
public import FPPFluctuations.Landscape.Main.Transition.Stop.EvolutionLocus
public import FPPFluctuations.Landscape.Main.Transition.Kernel.Barrier
public import KPZDirectedLandscape.KPZFixedPoint.Graph.ProfileInfimum
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
import FPPFluctuations.Landscape.Main.Transition.Series.ProfileFormula
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Removing the stop

On the locus where every profile through time `T` lies under a common parabola, a large
enough level `D` is never crossed, so the stop equals `T` and the stopped barrier is the
profile at time `T`. Letting `D → ∞` with bounded convergence gives eq:unstop
(landscape.tex lines 732–736), conditionally on the stopped Fredholm identity.
-/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace FPPFluctuations.Landscape.Transition

open KPZDirectedLandscape

/-- Under a parabolic bound below the level `D` through time `T` no strict crossing happens,
so the capped stop is the cap. -/
theorem parabolaStop_eq_cap_of_le {K : Field} {f : FiniteWedge} {c M D T : ℝ}
    (hM : ∀ (t : ℝ) (ht : 0 < t), t ≤ T → ∀ x, evolveWedge K f 0 t ht x ≤ M - c * x ^ 2)
    (hMD : M ≤ D) : parabolaStop K f c D T = T := by
  have hempty : {t | ∃ ht : 0 < t, t ≤ T ∧
      ∃ x, D < evolveWedge K f 0 t ht x + c * x ^ 2} = ∅ := by
    refine eq_empty_iff_forall_notMem.mpr ?_
    rintro t ⟨ht, htT, x, hx⟩
    linarith [hM t ht htT x]
  rw [parabolaStop, hempty, insert_empty_eq, csInf_singleton]

open scoped Classical in
/-- The profile distribution function at time `T` on the parabolically bounded locus, and
zero off it. -/
noncomputable def terminalProfileCdf {m : ℕ} (f : FiniteWedge) (c : Set.Ioi (0 : ℝ)) (T : ℝ)
    (hT : 0 < T) (r : Set.Ioi (0 : ℝ)) (ξ : Fin m → ℝ) (hξ : StrictMono ξ)
    (b : Fin m → ℝ) (K : Field) : ℝ :=
  if hK : K ∈ boundedEvolution f c T then
    KPZFixedPoint.profileCdf ⟨evolveWedgeProfile f 0 T hT K, by
      obtain ⟨M, hM⟩ := hK; exact ⟨M, c, c.2, hM T hT le_rfl⟩⟩ r ξ hξ b
  else 0

theorem terminalProfileCdf_mem_Icc {m : ℕ} (f : FiniteWedge) (c : Set.Ioi (0 : ℝ)) (T : ℝ)
    (hT : 0 < T) (r : Set.Ioi (0 : ℝ)) (ξ : Fin m → ℝ) (hξ : StrictMono ξ)
    (b : Fin m → ℝ) (K : Field) : terminalProfileCdf f c T hT r ξ hξ b K ∈ Icc 0 1 := by
  unfold terminalProfileCdf
  split_ifs
  · exact KPZFixedPoint.profileCdf_mem_Icc _ r ξ hξ b
  · exact ⟨le_rfl, zero_le_one⟩

/-- Above the parabolic bound of the field, the stopped barrier transition is the terminal
profile distribution function with the remaining time `η`. -/
theorem barrierCdf_stopped_eq_terminalProfileCdf {m : ℕ} {f : FiniteWedge}
    {c : Set.Ioi (0 : ℝ)} {D T η : ℝ} (hT : 0 < T) (hη : 0 < η) {K : Field} {M : ℝ}
    (hM : ∀ (t : ℝ) (ht : 0 < t), t ≤ T → ∀ x, evolveWedge K f 0 t ht x ≤ M - c * x ^ 2)
    (hMD : M ≤ D) (ξ : Fin m → ℝ) (hξ : StrictMono ξ) (b : Fin m → ℝ) :
    barrierCdf (stoppedBarrier f c D T K) (stopRemaining f c D T η hT hη K) ξ hξ b =
      terminalProfileCdf f c T hT ⟨η, hη⟩ ξ hξ b K := by
  have hstop := parabolaStop_eq_cap_of_le hM hMD
  have hpos : 0 < parabolaStop K f c D T := by rw [hstop]; exact hT
  have hK : K ∈ boundedEvolution f c T := ⟨M, hM⟩
  have hrem : stopRemaining f c D T η hT hη K = ⟨η, hη⟩ :=
    Subtype.ext (by rw [stopRemaining_coe, hstop]; ring)
  have hprof : ∀ (s : ℝ) (hs : 0 < s), s = T →
      evolveWedgeProfile f 0 s hs K = evolveWedgeProfile f 0 T hT K := by
    rintro s hs rfl
    rfl
  rw [stoppedBarrier_of_pos hpos, hrem, ← profileCdf_eq_barrierCdf, terminalProfileCdf,
    dite_eq_left hK]
  exact congrArg (fun h : ParabolicBarrier => KPZFixedPoint.profileCdf h ⟨η, hη⟩ ξ hξ b)
    (Subtype.ext (hprof _ hpos hstop))

/-- On the bounded locus the terminal function is the distribution function of a parabolic
barrier with the time-`T` profile as its values. -/
theorem exists_terminalProfileCdf_eq {m : ℕ} {f : FiniteWedge} {c : Set.Ioi (0 : ℝ)} {T : ℝ}
    (hT : 0 < T) {K : Field} (hK : K ∈ boundedEvolution f c T) (ξ : Fin m → ℝ)
    (hξ : StrictMono ξ) (b : Fin m → ℝ) :
    ∃ h : ParabolicBarrier, h.val = evolveWedgeProfile f 0 T hT K ∧
      ∀ r, terminalProfileCdf f c T hT r ξ hξ b K = KPZFixedPoint.profileCdf h r ξ hξ b := by
  have hb : ∃ M c : ℝ, 0 < c ∧ ∀ x, evolveWedgeProfile f 0 T hT K x ≤ M - c * x ^ 2 := by
    obtain ⟨M, hM⟩ := hK
    exact ⟨M, c, c.2, hM T hT le_rfl⟩
  exact ⟨⟨_, hb⟩, rfl, fun r => by rw [terminalProfileCdf, dite_eq_left hK]⟩

private theorem unstop_exists_level (f : FiniteWedge) (c : ℝ) :
    ∃ D₀ : ℝ, ∀ D, D₀ ≤ D → barrier_below_parabola (.inl f) D c := by
  obtain ⟨D₀, hD₀⟩ :=
    (Set.finite_range fun x : f.sites => f.height x + c * (x : ℝ) ^ 2).bddAbove
  refine ⟨D₀, fun D hD x => ?_⟩
  have hx := hD₀ ⟨x, rfl⟩
  linarith

private theorem unstop_tendsto_ae {m : ℕ} (μ : FieldLaw) (f : FiniteWedge)
    (c : Set.Ioi (0 : ℝ)) (T η : ℝ) (hT : 0 < T) (hη : 0 < η)
    (hc : ∀ᵐ K ∂(μ : Measure Field), K ∈ boundedEvolution f c T)
    (ξ : Fin m → ℝ) (hξ : StrictMono ξ) (b : Fin m → ℝ) (D₀ : ℝ) :
    ∀ᵐ K ∂(μ : Measure Field), Tendsto (fun n : ℕ =>
      barrierCdf (stoppedBarrier f c (D₀ + n) T K) (stopRemaining f c (D₀ + n) T η hT hη K)
        ξ hξ b) atTop (𝓝 (terminalProfileCdf f c T hT ⟨η, hη⟩ ξ hξ b K)) := by
  filter_upwards [hc] with K hK
  obtain ⟨M, hM⟩ := hK
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (M - D₀)] with n hn
  exact (barrierCdf_stopped_eq_terminalProfileCdf hT hη hM (by linarith) ξ hξ b).symm

/-- The terminal profile distribution function is almost everywhere strongly measurable,
as the almost sure limit of the stopped transitions. -/
theorem aestronglyMeasurable_terminalProfileCdf_of_inputs {m : ℕ} (μ : FieldLaw)
    (f : FiniteWedge) (c : Set.Ioi (0 : ℝ)) (T η : ℝ) (hT : 0 < T) (hη : 0 < η)
    (hc : ∀ᵐ K ∂(μ : Measure Field), K ∈ boundedEvolution f c T)
    (ξ : Fin m → ℝ) (hξ : StrictMono ξ) (b : Fin m → ℝ)
    (h_stop : ∀ (D : ℝ), barrier_below_parabola (.inl f) D c →
      Integrable (fun K => barrierCdf (stoppedBarrier f c D T K)
          (stopRemaining f c D T η hT hη K) ξ hξ b) (μ : Measure Field) ∧
      ∫ K, barrierCdf (stoppedBarrier f c D T K) (stopRemaining f c D T η hT hη K) ξ hξ b
          ∂(μ : Measure Field) = mqrCdf f ⟨T + η, add_pos hT hη⟩ ξ hξ b) :
    AEStronglyMeasurable (terminalProfileCdf f c T hT ⟨η, hη⟩ ξ hξ b) (μ : Measure Field) := by
  obtain ⟨D₀, hD₀⟩ := unstop_exists_level f c
  exact aestronglyMeasurable_of_tendsto_ae atTop
    (fun n => (h_stop _ (hD₀ _ (le_add_of_nonneg_right n.cast_nonneg))).1.aestronglyMeasurable)
    (unstop_tendsto_ae μ f c T η hT hη hc ξ hξ b D₀)

/-- eq:unstop: letting the level `D → ∞`, the terminal profile distribution function
integrates to MQR's transition CDF at time `T + η` (landscape.tex lines 732–736),
conditionally on the stopped Fredholm identity at every admissible level. -/
theorem integral_terminalProfileCdf_of_inputs {m : ℕ} (μ : FieldLaw)
    (_hμ : continuum_criterion μ) (f : FiniteWedge) (c : Set.Ioi (0 : ℝ)) (T η : ℝ)
    (hT : 0 < T) (hη : 0 < η)
    (hc : ∀ᵐ K ∂(μ : Measure Field), K ∈ boundedEvolution f c T)
    (ξ : Fin m → ℝ) (hξ : StrictMono ξ) (b : Fin m → ℝ)
    (h_stop : ∀ (D : ℝ), barrier_below_parabola (.inl f) D c →
      Integrable (fun K => barrierCdf (stoppedBarrier f c D T K)
          (stopRemaining f c D T η hT hη K) ξ hξ b) (μ : Measure Field) ∧
      ∫ K, barrierCdf (stoppedBarrier f c D T K) (stopRemaining f c D T η hT hη K) ξ hξ b
          ∂(μ : Measure Field) = mqrCdf f ⟨T + η, add_pos hT hη⟩ ξ hξ b) :
    ∫ K, terminalProfileCdf f c T hT ⟨η, hη⟩ ξ hξ b K ∂(μ : Measure Field) =
      mqrCdf f ⟨T + η, add_pos hT hη⟩ ξ hξ b := by
  obtain ⟨D₀, hD₀⟩ := unstop_exists_level f c
  have hD (n : ℕ) : barrier_below_parabola (.inl f) (D₀ + n) c :=
    hD₀ _ (le_add_of_nonneg_right n.cast_nonneg)
  have hlim := tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
    (fun n => (h_stop _ (hD n)).1.aestronglyMeasurable) (integrable_const 1)
    (fun n => Eventually.of_forall fun K => by
      have h := barrierCdf_mem_Icc (stoppedBarrier f c (D₀ + n) T K)
        (stopRemaining f c (D₀ + n) T η hT hη K) ξ hξ b
      rw [Real.norm_eq_abs, abs_le]
      exact ⟨by linarith [h.1], h.2⟩)
    (unstop_tendsto_ae μ f c T η hT hη hc ξ hξ b D₀)
  simp only [fun n : ℕ => (h_stop _ (hD n)).2] at hlim
  exact tendsto_nhds_unique tendsto_const_nhds hlim |>.symm
