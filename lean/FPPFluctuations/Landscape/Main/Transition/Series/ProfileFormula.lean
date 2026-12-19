module

public import FPPFluctuations.Landscape.Main.Transition.Kernel.Barrier
public import KPZDirectedLandscape.KPZFixedPoint.Graph.ProfileInfimum
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import FPPFluctuations.Landscape.Main.Transition.Series.Admissible
import FPPFluctuations.Landscape.Main.Transition.Series.KernelLimit
import FPPFluctuations.Landscape.Main.Transition.Extend.GraphLimit
import KPZDirectedLandscape.KPZFixedPoint.Graph.DenseProfileLimit
import KPZDirectedLandscape.KPZFixedPoint.SiteContinuity.CdfLimit
import KPZDirectedLandscape.KPZFixedPoint.Representation.FiniteWedgeCdf
import Mathlib.Data.Finset.Sort

/-!
# The Fredholm formula for parabolic profiles

Increasing finite sets of heights to the rational points of the graph, MQR's distribution
functions of the graph wedges decrease to the profile's distribution function, while the
barrier series converge to the series of the profile by the hitting-transform limit, cubic
decay and the uniform majorant. This proves eq:Fred for parabolically bounded profiles
(landscape.tex lines 685–708). The same majorant gives continuity in the time, and the
rational exhaustion gives measurability of the profile's distribution function.
-/

public section

open Filter MeasureTheory Set
open scoped BigOperators Topology

namespace FPPFluctuations.Landscape.Transition

open KPZDirectedLandscape

/-- The Fredholm formula eq:Fred for a parabolically bounded profile: the infimum of MQR's
transition CDFs over the finite graph wedges of the profile is the barrier Fredholm series
(landscape.tex lines 685–708). -/
theorem profileCdf_eq_barrierCdf {m : ℕ} (h : ParabolicBarrier) (r : Set.Ioi (0 : ℝ))
    (ξ : Fin m → ℝ) (hξ : StrictMono ξ) (b : Fin m → ℝ) :
    KPZFixedPoint.profileCdf h r ξ hξ b = barrierCdf (.inr h) r ξ hξ b := by
  obtain ⟨M, c, hc, hh⟩ := h.property
  let W (n : ℕ) :=
    KPZFixedPoint.graphWedge h.val (profileRationalGrid n) (profileRationalGrid_nonempty n)
  have hW (n : ℕ) : barrier_below_parabola (.inl (W n)) M c := fun x => hh x
  have hr : ∀ᶠ _ in (atTop : Filter ℕ), (r : ℝ) ∈ Set.Icc (r : ℝ) r :=
    Eventually.of_forall fun _ => ⟨le_rfl, le_rfl⟩
  have hlim : Tendsto (fun n => barrierCdf (.inl (W n)) r ξ hξ b) atTop
      (𝓝 (barrierCdf (.inr h) r ξ hξ b)) :=
    tendsto_barrierCdf_of_tendsto_kernel M c r r hc r.2 ξ hξ b (g := fun n => .inl (W n))
      (r := fun _ => r) (.inr h) r (Eventually.of_forall hW) hr fun u v _ _ =>
        tendsto_barrierScatterKernel_of_tendsto M c r r hc r.2 ξ hξ (g := fun n => .inl (W n))
          (r := fun _ => r) (.inr h) r (Eventually.of_forall hW) hr tendsto_const_nhds
          (fun a b => tendsto_graphWedge_profileTransform h _ profileRationalGrid_nonempty
            profileRationalGrid_monotone profileRationalGrid_dense _ _) u v
  have hprof := KPZFixedPoint.tendsto_graphWedge_profileCdf h r ξ hξ b _
    profileRationalGrid_nonempty profileRationalGrid_monotone profileRationalGrid_dense
  simp_rw [← barrierCdf_inl] at hprof
  exact tendsto_nhds_unique hprof hlim

/-- MQR's transition CDF of a finite wedge is continuous in the time. -/
theorem continuous_mqrCdf_time {m : ℕ} (f : FiniteWedge) (ξ : Fin m → ℝ)
    (hξ : StrictMono ξ) (b : Fin m → ℝ) :
    Continuous (fun r : Set.Ioi (0 : ℝ) => mqrCdf f r ξ hξ b) := by
  simp_rw [← barrierCdf_inl]
  refine continuous_iff_continuousAt.mpr fun r' => ?_
  obtain ⟨M, c, hc, hf⟩ := exists_barrier_below_parabola (.inl f)
  have hr' : 0 < (r' : ℝ) := r'.2
  have hrt : Tendsto (fun r : Set.Ioi (0 : ℝ) => (r : ℝ)) (𝓝 r') (𝓝 (r' : ℝ)) :=
    continuous_subtype_val.continuousAt.tendsto
  have hr : ∀ᶠ r in 𝓝 r', ((r : Set.Ioi (0 : ℝ)) : ℝ) ∈ Set.Icc ((r' : ℝ) / 2) (2 * r') :=
    hrt.eventually (Icc_mem_nhds (by linarith) (by linarith))
  exact tendsto_barrierCdf_of_tendsto_kernel M c _ _ hc (half_pos hr') ξ hξ b
    (g := fun _ => .inl f) (r := fun r => r) (.inl f) r' (Eventually.of_forall fun _ => hf) hr
    fun u v _ _ => tendsto_barrierScatterKernel_of_tendsto M c _ _ hc (half_pos hr') ξ hξ
      (g := fun _ => .inl f) (r := fun r => r) (.inl f) r' (Eventually.of_forall fun _ => hf) hr
      hrt (fun _ _ => tendsto_const_nhds) u v

/-- The barrier Fredholm series is a probability. -/
theorem barrierCdf_mem_Icc {m : ℕ} (g : FiniteWedge ⊕ ParabolicBarrier) (r : Set.Ioi (0 : ℝ))
    (ξ : Fin m → ℝ) (hξ : StrictMono ξ) (b : Fin m → ℝ) :
    barrierCdf g r ξ hξ b ∈ Set.Icc 0 1 := by
  rcases g with f | h
  · rw [barrierCdf_inl]
    exact KPZFixedPoint.mqrCdf_mem_Icc f r ξ hξ b
  · rw [← profileCdf_eq_barrierCdf]
    exact KPZFixedPoint.profileCdf_mem_Icc h r ξ hξ b

private theorem series_indexedGraphWedge_eq {k : ℕ} (h : C(ℝ, ℝ))
    (x : Fin (k + 1) → ℝ) (hx : Function.Injective x) (t : Finset ℝ) (ht : t.Nonempty)
    (himage : Finset.univ.image x = t) :
    KPZFixedPoint.indexedWedge x (fun i => h (x i)) = KPZFixedPoint.graphWedge h t ht := by
  classical
  subst t
  unfold KPZFixedPoint.indexedWedge KPZFixedPoint.graphWedge
  congr 1
  funext z
  obtain ⟨i, _, hi⟩ := Finset.mem_image.mp z.property
  change (∑ j, if x j = z.val then h (x j) else 0) = h z.val
  rw [← hi]
  simp only [hx.eq_iff, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

private theorem series_measurable_graphWedge_cdf {m : ℕ} (r : Set.Ioi (0 : ℝ))
    (ξ : Fin m → ℝ) (hξ : StrictMono ξ) (b : Fin m → ℝ) (t : Finset ℝ) (ht : t.Nonempty) :
    Measurable (fun h : ParabolicBarrier =>
      mqrCdf (KPZFixedPoint.graphWedge h.val t ht) r ξ hξ b) := by
  classical
  let k := t.card - 1
  have hk : t.card = k + 1 := (Nat.sub_add_cancel (Finset.card_pos.mpr ht)).symm
  let x := t.orderEmbOfFin hk
  have hx : StrictMono x := x.strictMono
  have hximage : Finset.univ.image x = t := by
    apply Finset.coe_injective
    rw [Finset.coe_image, Finset.coe_univ, Set.image_univ, Finset.range_orderEmbOfFin]
  have hcont : Continuous (fun a : Fin (k + 1) → ℝ =>
      mqrCdf (KPZFixedPoint.indexedWedge x a) r ξ hξ b) :=
    continuous_iff_seqContinuous.mpr fun {a a₀} ha =>
      KPZFixedPoint.tendsto_mqrCdf_indexedWedge (fun _ => x) a x a₀ (fun _ => hx) hx
        tendsto_const_nhds ha r ξ b hξ
  have hev : Measurable (fun h : ParabolicBarrier => fun i => h.val (x i)) :=
    measurable_pi_iff.mpr fun i =>
      (ContinuousMap.measurable_eval (x i)).comp measurable_subtype_coe
  have he : (fun h : ParabolicBarrier =>
      mqrCdf (KPZFixedPoint.graphWedge h.val t ht) r ξ hξ b) =
      (fun a => mqrCdf (KPZFixedPoint.indexedWedge x a) r ξ hξ b) ∘
        (fun h : ParabolicBarrier => fun i => h.val (x i)) := by
    funext h
    simp only [Function.comp_apply]
    rw [series_indexedGraphWedge_eq h.val x hx.injective t ht hximage]
  rw [he]
  exact hcont.measurable.comp hev

/-- The profile CDF is a measurable function of the profile. -/
theorem measurable_profileCdf {m : ℕ} (r : Set.Ioi (0 : ℝ)) (ξ : Fin m → ℝ)
    (hξ : StrictMono ξ) (b : Fin m → ℝ) :
    Measurable (fun h : ParabolicBarrier => KPZFixedPoint.profileCdf h r ξ hξ b) :=
  measurable_of_tendsto_metrizable
    (fun n => series_measurable_graphWedge_cdf r ξ hξ b _ (profileRationalGrid_nonempty n))
    (tendsto_pi_nhds.mpr fun h => KPZFixedPoint.tendsto_graphWedge_profileCdf h r ξ hξ b _
      profileRationalGrid_nonempty profileRationalGrid_monotone profileRationalGrid_dense)

end FPPFluctuations.Landscape.Transition
