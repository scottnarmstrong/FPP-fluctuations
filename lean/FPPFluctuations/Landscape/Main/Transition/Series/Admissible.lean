module

public import FPPFluctuations.Landscape.Main.Transition.Kernel.Barrier
public import KPZDirectedLandscape.Fredholm.Core.Defs
public import KPZDirectedLandscape.Fredholm.Thresholds.Measure
import FPPFluctuations.Landscape.Main.Transition.Series.Measurability
import FPPFluctuations.Landscape.Main.Transition.Envelope.Kernel
import KPZDirectedLandscape.Fredholm.Envelope.Admissible
import KPZDirectedLandscape.Fredholm.Limit.Dominated
import KPZDirectedLandscape.Fredholm.Conjugation.Diagonal

/-!
# Uniform absolute convergence of the barrier Fredholm series

The conjugated envelope of the barrier kernel holds on the threshold domain. Cutting the
kernel to that domain changes no sampled minor almost everywhere, gives the separated bound
everywhere, and so certifies the series eq:Fred by Hadamard's inequality, uniformly over
barriers below a fixed parabola and times in a compact subinterval of `(0, ∞)`. The same
envelope dominates the series under pointwise convergence of the kernels
(landscape.tex lines 685–708).
-/

public section

open Filter MeasureTheory Set
open scoped BigOperators Topology

namespace FPPFluctuations.Landscape.Transition

open KPZDirectedLandscape

/-! The `seriesCut*` block is adapted from KPZDirectedLandscape@9facc8a (Apache-2.0):
`KPZFixedPoint/SiteContinuity/CdfLimit.lean` (`siteCdfCut*`). -/

/-- The kernel cut off outside the product of threshold domains. -/
private noncomputable def seriesCut {m : ℕ} (b : Fin m → ℝ)
    (K : (Fin m × ℝ) → (Fin m × ℝ) → ℝ) (u v : Fin m × ℝ) : ℝ :=
  (Fredholm.thresholdSet b ×ˢ Fredholm.thresholdSet b).indicator (Function.uncurry K) (u, v)

private theorem seriesCut_of_mem {m : ℕ} {b : Fin m → ℝ}
    {K : (Fin m × ℝ) → (Fin m × ℝ) → ℝ} {u v : Fin m × ℝ}
    (hu : b u.1 < u.2) (hv : b v.1 < v.2) : seriesCut b K u v = K u v :=
  indicator_of_mem (show (u, v) ∈ Fredholm.thresholdSet b ×ˢ Fredholm.thresholdSet b
    from ⟨hu, hv⟩) _

private theorem seriesCut_minor {m : ℕ} (b : Fin m → ℝ)
    (K : (Fin m × ℝ) → (Fin m × ℝ) → ℝ) (k : ℕ) :
    Fredholm.minor (k := k) (seriesCut b K) =ᵐ[Fredholm.tupleMeasure (fredholmMeasure b) k]
      Fredholm.minor K := by
  let : SigmaFinite (fredholmMeasure b) := Fredholm.sigmaFinite_fredholmMeasure b
  have hs : ∀ᵐ u ∂fredholmMeasure b, u ∈ Fredholm.thresholdSet b :=
    ae_restrict_mem (Fredholm.measurableSet_thresholdSet b)
  have hc : ∀ᵐ z ∂Fredholm.tupleMeasure (fredholmMeasure b) k,
      ∀ i, z i ∈ Fredholm.thresholdSet b :=
    ae_all_iff.mpr fun i =>
      (Measure.quasiMeasurePreserving_eval (fun _ : Fin k => fredholmMeasure b) i).ae hs
  filter_upwards [hc] with z hz
  refine congrArg Matrix.det ?_
  ext i j
  exact seriesCut_of_mem (hz i) (hz j)

/-- Admissibility transfers along kernels with almost everywhere equal minors. -/
private theorem series_isAdmissible_of_minor_ae {m : ℕ} (b : Fin m → ℝ)
    [SigmaFinite (fredholmMeasure b)] {K K' : (Fin m × ℝ) → (Fin m × ℝ) → ℝ}
    (hK : Fredholm.IsAdmissible (fredholmMeasure b) K)
    (he : ∀ k, Fredholm.minor (k := k) K =ᵐ[Fredholm.tupleMeasure (fredholmMeasure b) k]
      Fredholm.minor K') :
    Fredholm.IsAdmissible (fredholmMeasure b) K' := by
  constructor
  · intro k
    exact (hK.integrable_minor k).congr (he k)
  · refine hK.summable_abs_integrals.congr (fun k => ?_)
    congr 1
    apply integral_congr_ae
    filter_upwards [he k] with z hz
    exact congrArg norm hz

private theorem seriesCut_isAdmissible {m : ℕ} (b : Fin m → ℝ)
    [SigmaFinite (fredholmMeasure b)] {K : (Fin m × ℝ) → (Fin m × ℝ) → ℝ}
    (hK : Fredholm.IsAdmissible (fredholmMeasure b) K) :
    Fredholm.IsAdmissible (fredholmMeasure b) (seriesCut b K) :=
  series_isAdmissible_of_minor_ae b hK fun k => (seriesCut_minor b K k).symm

private theorem seriesCut_detOneSub {m : ℕ} (b : Fin m → ℝ)
    [SigmaFinite (fredholmMeasure b)] (K : Fredholm.Kernel ℝ (fredholmMeasure b)) :
    Fredholm.detOneSub (⟨seriesCut b K.val, seriesCut_isAdmissible b K.property⟩ :
      Fredholm.Kernel ℝ (fredholmMeasure b)) = Fredholm.detOneSub K := by
  apply tsum_congr
  intro k
  apply congrArg (fun z : ℝ => ((-1 : ℝ) ^ k / (k.factorial : ℝ)) * z)
  exact integral_congr_ae (seriesCut_minor b K.val k)

/-- A separated bound on the threshold domain certifies the Fredholm series of a jointly
strongly measurable kernel (landscape.tex lines 705–707). -/
theorem isAdmissible_of_thresholdSet_bound {m : ℕ} (b : Fin m → ℝ)
    {K : (Fin m × ℝ) → (Fin m × ℝ) → ℝ} (hK : StronglyMeasurable (Function.uncurry K))
    {α β : Fin m × ℝ → ℝ} (hα : ∀ u, 0 ≤ α u) (hβ : ∀ v, 0 ≤ β v)
    (hInt : Integrable (fun u => α u * β u) (fredholmMeasure b))
    (hBound : ∀ u v, b u.1 < u.2 → b v.1 < v.2 → ‖K u v‖ ≤ α u * β v) :
    letI : SigmaFinite (fredholmMeasure b) := Fredholm.sigmaFinite_fredholmMeasure b
    Fredholm.IsAdmissible (fredholmMeasure b) K := by
  let : SigmaFinite (fredholmMeasure b) := Fredholm.sigmaFinite_fredholmMeasure b
  have hS := Fredholm.measurableSet_thresholdSet b
  have hcut : StronglyMeasurable (Function.uncurry (seriesCut b K)) :=
    hK.indicator (hS.prod hS)
  have hK' : Fredholm.IsAdmissible (fredholmMeasure b) (seriesCut b K) := by
    refine Fredholm.isAdmissible_of_bound hcut hα hβ hInt (fun u v => ?_)
    by_cases hmem : (u, v) ∈ Fredholm.thresholdSet b ×ˢ Fredholm.thresholdSet b
    · rw [seriesCut_of_mem hmem.1 hmem.2]
      exact hBound u v hmem.1 hmem.2
    · rw [seriesCut, indicator_of_notMem hmem, norm_zero]
      exact mul_nonneg (hα u) (hβ v)
  exact series_isAdmissible_of_minor_ae b hK' (seriesCut_minor b K)

/-- Diagonal conjugation by a measurable weight preserves joint strong measurability. -/
private theorem series_stronglyMeasurable_conjugate {m : ℕ} (d : Fin m × ℝ → ℝˣ)
    (hd : Measurable (fun u => (d u : ℝ))) {K : (Fin m × ℝ) → (Fin m × ℝ) → ℝ}
    (hK : StronglyMeasurable (Function.uncurry K)) :
    StronglyMeasurable (Function.uncurry (Fredholm.conjugate d K)) := by
  have he : Function.uncurry (Fredholm.conjugate d K) =
      fun p : (Fin m × ℝ) × (Fin m × ℝ) => (d p.1 : ℝ) * Function.uncurry K p * (d p.2 : ℝ)⁻¹ := by
    funext p
    simp only [Function.uncurry, Fredholm.conjugate]
  rw [he]
  exact (((hd.comp measurable_fst).mul hK.measurable).mul
    (hd.comp measurable_snd).inv).stronglyMeasurable

/-- Every barrier lies below some strictly downward parabola. -/
theorem exists_barrier_below_parabola (g : FiniteWedge ⊕ ParabolicBarrier) :
    ∃ M c : ℝ, 0 < c ∧ barrier_below_parabola g M c := by
  rcases g with f | h
  · refine ⟨∑ x : f.sites, (|f.height x| + (x : ℝ) ^ 2), 1, one_pos, fun x => ?_⟩
    have hx := Finset.single_le_sum (f := fun y : f.sites => |f.height y| + (y : ℝ) ^ 2)
      (fun y _ => add_nonneg (abs_nonneg _) (sq_nonneg _)) (Finset.mem_univ x)
    have := le_abs_self (f.height x)
    linarith
  · obtain ⟨M, c, hc, hh⟩ := h.property
    exact ⟨M, c, hc, hh⟩

/-- The kernel `Q_r^h` of eq:Q has an absolutely convergent Fredholm series
(landscape.tex lines 685–708). -/
theorem isAdmissible_barrierScatterKernel {m : ℕ} (g : FiniteWedge ⊕ ParabolicBarrier)
    (r : Set.Ioi (0 : ℝ)) (ξ : Fin m → ℝ) (hξ : StrictMono ξ) (b : Fin m → ℝ) :
    letI : SigmaFinite (fredholmMeasure b) := Fredholm.sigmaFinite_fredholmMeasure b
    Fredholm.IsAdmissible (fredholmMeasure b) (barrierScatterKernel g r ξ hξ) := by
  let : SigmaFinite (fredholmMeasure b) := Fredholm.sigmaFinite_fredholmMeasure b
  obtain ⟨M, c, hc, hg⟩ := exists_barrier_below_parabola g
  obtain ⟨d, α, β, hd, hα, hβ, hInt, hBound⟩ :=
    exists_barrierScatterKernel_envelope M c r r hc r.2 ξ hξ b
  apply (Fredholm.isAdmissible_conjugate_iff d _).mp
  exact isAdmissible_of_thresholdSet_bound b
    (series_stronglyMeasurable_conjugate d hd (stronglyMeasurable_barrierScatterKernel g r ξ hξ))
    hα hβ hInt (hBound g hg r ⟨le_rfl, le_rfl⟩)

/-- Every minor of the barrier kernel is integrable on the threshold tuples. -/
theorem integrable_fredholmMinor_barrierScatterKernel {m : ℕ}
    (g : FiniteWedge ⊕ ParabolicBarrier) (r : Set.Ioi (0 : ℝ)) (ξ : Fin m → ℝ)
    (hξ : StrictMono ξ) (b : Fin m → ℝ) (k : ℕ) :
    Integrable (fredholmMinor (barrierScatterKernel g r ξ hξ)) (fredholmMinorMeasure b k) := by
  let : SigmaFinite (fredholmMeasure b) := Fredholm.sigmaFinite_fredholmMeasure b
  exact (isAdmissible_barrierScatterKernel g r ξ hξ b).integrable_minor k

/-- The barrier Fredholm series of eq:Fred is the certified Fredholm determinant. -/
theorem barrierCdf_eq_detOneSub {m : ℕ} (g : FiniteWedge ⊕ ParabolicBarrier)
    (r : Set.Ioi (0 : ℝ)) (ξ : Fin m → ℝ) (hξ : StrictMono ξ) (b : Fin m → ℝ) :
    letI : SigmaFinite (fredholmMeasure b) := Fredholm.sigmaFinite_fredholmMeasure b
    barrierCdf g r ξ hξ b = Fredholm.detOneSub
      (⟨barrierScatterKernel g r ξ hξ, isAdmissible_barrierScatterKernel g r ξ hξ b⟩ :
        Fredholm.Kernel ℝ (fredholmMeasure b)) :=
  rfl

/-- The cut conjugated barrier kernel, certified for every barrier and time. -/
private noncomputable def seriesCutKernel {m : ℕ} (d : Fin m × ℝ → ℝˣ)
    (g : FiniteWedge ⊕ ParabolicBarrier) (r : Set.Ioi (0 : ℝ)) (ξ : Fin m → ℝ)
    (hξ : StrictMono ξ) (b : Fin m → ℝ) :
    letI : SigmaFinite (fredholmMeasure b) := Fredholm.sigmaFinite_fredholmMeasure b
    Fredholm.Kernel ℝ (fredholmMeasure b) :=
  letI : SigmaFinite (fredholmMeasure b) := Fredholm.sigmaFinite_fredholmMeasure b
  ⟨seriesCut b (Fredholm.conjugate d (barrierScatterKernel g r ξ hξ)),
    seriesCut_isAdmissible b
      ((Fredholm.isAdmissible_conjugate_iff d _).mpr (isAdmissible_barrierScatterKernel g r ξ hξ b))⟩

private theorem seriesCutKernel_detOneSub {m : ℕ} (d : Fin m × ℝ → ℝˣ)
    (g : FiniteWedge ⊕ ParabolicBarrier) (r : Set.Ioi (0 : ℝ)) (ξ : Fin m → ℝ)
    (hξ : StrictMono ξ) (b : Fin m → ℝ) :
    letI : SigmaFinite (fredholmMeasure b) := Fredholm.sigmaFinite_fredholmMeasure b
    Fredholm.detOneSub (seriesCutKernel d g r ξ hξ b) = barrierCdf g r ξ hξ b := by
  let : SigmaFinite (fredholmMeasure b) := Fredholm.sigmaFinite_fredholmMeasure b
  let K : Fredholm.Kernel ℝ (fredholmMeasure b) :=
    ⟨barrierScatterKernel g r ξ hξ, isAdmissible_barrierScatterKernel g r ξ hξ b⟩
  exact (seriesCut_detOneSub b _).trans (Fredholm.detOneSub_conjugate d K)

private theorem seriesCutKernel_bound {m : ℕ} {d : Fin m × ℝ → ℝˣ} {α β : Fin m × ℝ → ℝ}
    (hα : ∀ u, 0 ≤ α u) (hβ : ∀ v, 0 ≤ β v) {g : FiniteWedge ⊕ ParabolicBarrier}
    {r : Set.Ioi (0 : ℝ)} {ξ : Fin m → ℝ} {hξ : StrictMono ξ} {b : Fin m → ℝ}
    (hBound : ∀ u v, b u.1 < u.2 → b v.1 < v.2 →
      ‖Fredholm.conjugate d (barrierScatterKernel g r ξ hξ) u v‖ ≤ α u * β v)
    (u v : Fin m × ℝ) : ‖(seriesCutKernel d g r ξ hξ b).val u v‖ ≤ α u * β v := by
  change ‖seriesCut b (Fredholm.conjugate d (barrierScatterKernel g r ξ hξ)) u v‖ ≤ _
  by_cases hmem : (u, v) ∈ Fredholm.thresholdSet b ×ˢ Fredholm.thresholdSet b
  · rw [seriesCut_of_mem hmem.1 hmem.2]
    exact hBound u v hmem.1 hmem.2
  · rw [seriesCut, indicator_of_notMem hmem, norm_zero]
    exact mul_nonneg (hα u) (hβ v)

/-- Uniform absolute convergence of eq:Fred: one summable majorant bounds the
factorial-weighted integrated absolute minors for all barriers below a fixed parabola and
all times in a compact subinterval of `(0, ∞)` (landscape.tex lines 685–708). -/
theorem exists_barrierCdf_series_majorant {m : ℕ} (M c r₀ r₁ : ℝ) (hc : 0 < c)
    (hr₀ : 0 < r₀) (ξ : Fin m → ℝ) (hξ : StrictMono ξ) (b : Fin m → ℝ) :
    ∃ S : ℕ → ℝ, Summable S ∧ (∀ k, 0 ≤ S k) ∧
      ∀ g : FiniteWedge ⊕ ParabolicBarrier, barrier_below_parabola g M c →
      ∀ r : Set.Ioi (0 : ℝ), (r : ℝ) ∈ Set.Icc r₀ r₁ → ∀ k : ℕ,
        (k.factorial : ℝ)⁻¹ *
          ∫ z, |fredholmMinor (barrierScatterKernel g r ξ hξ) z| ∂fredholmMinorMeasure b k ≤
            S k := by
  let : SigmaFinite (fredholmMeasure b) := Fredholm.sigmaFinite_fredholmMeasure b
  obtain ⟨d, α, β, _, hα, hβ, hInt, hBound⟩ :=
    exists_barrierScatterKernel_envelope M c r₀ r₁ hc hr₀ ξ hξ b
  have hmass : 0 ≤ ∫ u, α u * β u ∂fredholmMeasure b :=
    integral_nonneg fun u => mul_nonneg (hα u) (hβ u)
  refine ⟨Fredholm.hadamardMajorant (∫ u, α u * β u ∂fredholmMeasure b),
    Fredholm.summable_hadamardMajorant _ hmass, fun k => ?_, fun g hg r hr k => ?_⟩
  · unfold Fredholm.hadamardMajorant
    positivity
  have hle := Fredholm.abs_minor_integral_div_factorial_le (K := seriesCutKernel d g r ξ hξ b)
    hα hβ hInt (seriesCutKernel_bound hα hβ (hBound g hg r hr)) k
  refine le_of_eq_of_le ?_ hle
  rw [inv_mul_eq_div]
  congr 1
  apply integral_congr_ae
  filter_upwards [seriesCut_minor b (Fredholm.conjugate d (barrierScatterKernel g r ξ hξ)) k]
    with z hz
  change |fredholmMinor (barrierScatterKernel g r ξ hξ) z| =
    ‖Fredholm.minor (seriesCut b (Fredholm.conjugate d (barrierScatterKernel g r ξ hξ))) z‖
  rw [hz, Fredholm.minor_conjugate, Real.norm_eq_abs]
  rfl

/-- Dominated convergence for eq:Fred: kernels of barriers below a fixed parabola at times
in a compact subinterval of `(0, ∞)` converging pointwise on the threshold domain have
converging Fredholm series (landscape.tex lines 706–708). -/
theorem tendsto_barrierCdf_of_tendsto_kernel {m : ℕ} {ι : Type*} {l : Filter ι}
    [l.IsCountablyGenerated] (M c r₀ r₁ : ℝ) (hc : 0 < c) (hr₀ : 0 < r₀)
    (ξ : Fin m → ℝ) (hξ : StrictMono ξ) (b : Fin m → ℝ)
    {g : ι → FiniteWedge ⊕ ParabolicBarrier} {r : ι → Set.Ioi (0 : ℝ)}
    (g₀ : FiniteWedge ⊕ ParabolicBarrier) (r' : Set.Ioi (0 : ℝ))
    (hg : ∀ᶠ i in l, barrier_below_parabola (g i) M c)
    (hr : ∀ᶠ i in l, (r i : ℝ) ∈ Set.Icc r₀ r₁)
    (hK : ∀ u v, b u.1 < u.2 → b v.1 < v.2 →
      Tendsto (fun i => barrierScatterKernel (g i) (r i) ξ hξ u v) l
        (𝓝 (barrierScatterKernel g₀ r' ξ hξ u v))) :
    Tendsto (fun i => barrierCdf (g i) (r i) ξ hξ b) l (𝓝 (barrierCdf g₀ r' ξ hξ b)) := by
  let : SigmaFinite (fredholmMeasure b) := Fredholm.sigmaFinite_fredholmMeasure b
  obtain ⟨d, α, β, _, hα, hβ, hInt, hBound⟩ :=
    exists_barrierScatterKernel_envelope M c r₀ r₁ hc hr₀ ξ hξ b
  simp_rw [← seriesCutKernel_detOneSub d]
  refine Fredholm.tendsto_detOneSub_of_bound (s := Fredholm.thresholdSet b) hα hβ hInt ?_
    (ae_restrict_mem (Fredholm.measurableSet_thresholdSet b)) ?_
  · filter_upwards [hg, hr] with i hgi hri
    exact seriesCutKernel_bound hα hβ (hBound _ hgi _ hri)
  · intro u hu v hv
    change Tendsto (fun i => seriesCut b
      (Fredholm.conjugate d (barrierScatterKernel (g i) (r i) ξ hξ)) u v) l
      (𝓝 (seriesCut b (Fredholm.conjugate d (barrierScatterKernel g₀ r' ξ hξ)) u v))
    simp only [seriesCut_of_mem (b := b) hu hv, Fredholm.conjugate]
    exact ((hK u v hu hv).const_mul (d u : ℝ)).mul_const _

end FPPFluctuations.Landscape.Transition
