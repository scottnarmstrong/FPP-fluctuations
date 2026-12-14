module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-! Prefix averages and resampling a single coordinate of a finite product law. -/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace FPPFluctuations.Landscape.Rank

/-- Average the coordinates following (n), keeping the revealed prefix and the given value
at (n). -/
@[expose] noncomputable def rankRevealAverage {N : ℕ} (P : Measure (Fin N → ℝ))
    (U : (Fin N → ℝ) → ℝ) (n : Fin N) (w : Fin N → ℝ) (z : ℝ) : ℝ :=
  ∫ v, U (fun i => if i < n then w i else if i = n then z else v i) ∂P

/-- Average a test over the tail after the first `k` coordinates. -/
@[expose] noncomputable def rankPrefixAverage {N : ℕ} (P : Measure (Fin N → ℝ))
    (U : (Fin N → ℝ) → ℝ) (k : ℕ) (w : Fin N → ℝ) : ℝ :=
  ∫ v, U (fun i => if i.val < k then w i else v i) ∂P

theorem rank_memLp_of_bounded {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {f : Ω → ℝ} (hf : Measurable f) {c : ℝ}
    (hc : ∀ x, |f x| ≤ c) (p : ℝ≥0∞) : MemLp f p μ :=
  MemLp.of_bound hf.aestronglyMeasurable c (Eventually.of_forall hc)

theorem rank_integrable_of_bounded {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {f : Ω → ℝ} (hf : Measurable f) {c : ℝ}
    (hc : ∀ x, |f x| ≤ c) : Integrable f μ :=
  memLp_one_iff_integrable.mp (rank_memLp_of_bounded hf hc 1)

theorem rank_abs_integral_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {f : Ω → ℝ} {c : ℝ} (hc : ∀ x, |f x| ≤ c) :
    |∫ x, f x ∂μ| ≤ c := by
  simpa using norm_integral_le_of_norm_le_const (μ := μ) (f := f)
    (Eventually.of_forall fun x => by simpa only [Real.norm_eq_abs] using hc x)

theorem rank_abs_mul_le {a b c d : ℝ} (ha : |a| ≤ c) (hb : |b| ≤ d) :
    |a * b| ≤ c * d := by
  rw [abs_mul]
  exact mul_le_mul ha hb (abs_nonneg _) ((abs_nonneg _).trans ha)

theorem rank_measurable_integral {Ω S : Type*}
    [MeasurableSpace Ω] [MeasurableSpace S] (μ : Measure Ω) [SFinite μ]
    {f : S × Ω → ℝ} (hf : Measurable f) :
    Measurable (fun s => ∫ x, f (s, x) ∂μ) :=
  hf.stronglyMeasurable.integral_prod_right'.measurable

private theorem rank_measurable_mix {N k : ℕ} :
    Measurable (fun q : (Fin N → ℝ) × (Fin N → ℝ) =>
      fun i : Fin N => if i.val < k then q.1 i else q.2 i) := by
  refine measurable_pi_iff.mpr fun i => ?_
  by_cases hi : i.val < k
  · simp only [ite_eq_left hi]
    exact (measurable_pi_apply i).comp measurable_fst
  · simp only [ite_eq_right hi]
    exact (measurable_pi_apply i).comp measurable_snd

theorem rank_measurable_prefixAverage {N : ℕ} (P : Measure (Fin N → ℝ)) [SFinite P]
    {U : (Fin N → ℝ) → ℝ} (hU : Measurable U) (k : ℕ) :
    Measurable (rankPrefixAverage P U k) :=
  rank_measurable_integral P (hU.comp rank_measurable_mix)

theorem rank_abs_prefixAverage_le {N : ℕ} (P : Measure (Fin N → ℝ)) [IsProbabilityMeasure P]
    {U : (Fin N → ℝ) → ℝ} {c : ℝ} (hU : ∀ w, |U w| ≤ c)
    (k : ℕ) (w : Fin N → ℝ) :
    |rankPrefixAverage P U k w| ≤ c :=
  rank_abs_integral_le P (fun _ => hU _)

theorem rank_measurable_update {N : ℕ} (n : Fin N) :
    Measurable (fun q : (Fin N → ℝ) × ℝ => Function.update q.1 n q.2) := by
  refine measurable_pi_iff.mpr fun i => ?_
  by_cases hi : i = n
  · subst i
    simpa only [Function.update_self] using
      (measurable_snd : Measurable (Prod.snd : (Fin N → ℝ) × ℝ → ℝ))
  · simp only [Function.update_of_ne hi]
    exact (measurable_pi_apply i).comp measurable_fst

theorem rank_revealAverage_eq_prefixAverage {N : ℕ} (P : Measure (Fin N → ℝ))
    (U : (Fin N → ℝ) → ℝ) (n : Fin N) (w : Fin N → ℝ) (z : ℝ) :
    rankRevealAverage P U n w z = rankPrefixAverage P U (n.val + 1) (Function.update w n z) := by
  unfold rankRevealAverage rankPrefixAverage
  congr 1
  funext v
  congr 1
  funext i
  by_cases hi : i < n
  · have hlt : i.val < n.val + 1 := Nat.lt_succ_of_lt hi
    simp [hi, hlt, Function.update_of_ne (ne_of_lt hi)]
  · by_cases he : i = n
    · subst i
      simp
    · have hlt : ¬ i.val < n.val + 1 := by
        have hne : i.val ≠ n.val := fun h => he (Fin.ext h)
        change ¬ i.val < n.val at hi
        omega
      simp [hi, he, hlt]

theorem rank_measurable_revealAverage {N : ℕ} (P : Measure (Fin N → ℝ)) [SFinite P]
    {U : (Fin N → ℝ) → ℝ} (hU : Measurable U) (n : Fin N) :
    Measurable (fun q : (Fin N → ℝ) × ℝ => rankRevealAverage P U n q.1 q.2) := by
  simp_rw [rank_revealAverage_eq_prefixAverage]
  exact (rank_measurable_prefixAverage P hU _).comp (rank_measurable_update n)

theorem rank_abs_revealAverage_le {N : ℕ} (P : Measure (Fin N → ℝ)) [IsProbabilityMeasure P]
    {U : (Fin N → ℝ) → ℝ} {c : ℝ} (hU : ∀ w, |U w| ≤ c)
    (n : Fin N) (w : Fin N → ℝ) (z : ℝ) :
    |rankRevealAverage P U n w z| ≤ c :=
  rank_abs_integral_le P (fun _ => hU _)

theorem rank_integral_resample {N : ℕ} (ν : Fin N → Measure ℝ)
    [∀ i, IsProbabilityMeasure (ν i)] (n : Fin N) {f : (Fin N → ℝ) → ℝ}
    (hf : Measurable f) {c : ℝ} (hc : ∀ w, |f w| ≤ c) :
    (∫ z, ∫ w, f (Function.update w n z) ∂(Measure.pi ν) ∂(ν n)) =
      ∫ w, f w ∂(Measure.pi ν) := by
  cases N with
  | zero => exact Fin.elim0 n
  | succ N =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (N + 1) => ℝ) n
    let τ := Measure.pi (fun i => ν (n.succAbove i))
    have he : MeasurePreserving e.symm ((ν n).prod τ) (Measure.pi ν) :=
      (measurePreserving_piFinSuccAbove ν n).symm e
    have hu (z t : ℝ) (u : Fin N → ℝ) :
        Function.update (e.symm (t, u)) n z = e.symm (z, u) := by
      funext i
      refine (Fin.forall_iff_succAbove (P := fun j =>
        Function.update (e.symm (t, u)) n z j = e.symm (z, u) j) n).mpr ⟨?_, ?_⟩ i
      · simp [e, Fin.insertNth_apply_same]
      · intro j
        simp [e, Fin.insertNth_apply_succAbove]
    have hi (z : ℝ) :
        (∫ w, f (Function.update w n z) ∂(Measure.pi ν)) = ∫ u, f (e.symm (z, u)) ∂τ := by
      rw [← he.integral_comp']
      let g : ℝ × (Fin N → ℝ) → ℝ := fun q => f (e.symm (z, q.2))
      have hg : Measurable g :=
        hf.comp (e.symm.measurable.comp (measurable_const.prodMk measurable_snd))
      change (∫ q, f (Function.update (e.symm q) n z) ∂((ν n).prod τ)) = _
      calc
        _ = ∫ q, g q ∂((ν n).prod τ) := integral_congr_ae (Eventually.of_forall fun q => by
          rw [← Prod.mk.eta (p := q), hu])
        _ = _ := by
          rw [integral_prod g (rank_integrable_of_bounded hg (fun q => hc (e.symm (z, q.2))))]
          simp [g]
    simp_rw [hi]
    rw [← he.integral_comp']
    exact (integral_prod (fun q => f (e.symm q)) (rank_integrable_of_bounded
      (hf.comp e.symm.measurable) (fun q => hc (e.symm q)))).symm

theorem rank_integral_resample_right {N : ℕ} (ν : Fin N → Measure ℝ)
    [∀ i, IsProbabilityMeasure (ν i)] (n : Fin N) {f : (Fin N → ℝ) → ℝ}
    (hf : Measurable f) {c : ℝ} (hc : ∀ w, |f w| ≤ c) :
    (∫ w, ∫ z, f (Function.update w n z) ∂(ν n) ∂(Measure.pi ν)) =
      ∫ w, f w ∂(Measure.pi ν) := by
  have hint : Integrable (fun q : (Fin N → ℝ) × ℝ => f (Function.update q.1 n q.2))
      ((Measure.pi ν).prod (ν n)) :=
    rank_integrable_of_bounded (hf.comp (rank_measurable_update n))
      (fun q => hc (Function.update q.1 n q.2))
  rw [integral_integral_swap (f := fun w z => f (Function.update w n z)) hint]
  exact rank_integral_resample ν n hf hc

theorem rank_integral_revealAverage {N : ℕ} (ν : Fin N → Measure ℝ)
    [∀ i, IsProbabilityMeasure (ν i)] (n : Fin N) {U : (Fin N → ℝ) → ℝ}
    (hU : Measurable U) {c : ℝ} (hc : ∀ w, |U w| ≤ c) (w : Fin N → ℝ) :
    (∫ z, rankRevealAverage (Measure.pi ν) U n w z ∂(ν n)) =
      rankPrefixAverage (Measure.pi ν) U n.val w := by
  let f : (Fin N → ℝ) → ℝ := fun v => U (fun i => if i < n then w i else v i)
  have hf : Measurable f :=
    hU.comp (rank_measurable_mix.comp (measurable_const.prodMk measurable_id))
  change _ = ∫ v, f v ∂(Measure.pi ν)
  rw [← rank_integral_resample ν n hf (fun v => hc (fun i => if i < n then w i else v i))]
  unfold rankRevealAverage
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  refine integral_congr_ae (Eventually.of_forall fun v => ?_)
  apply congrArg U
  funext i
  by_cases hi : i < n
  · simp [hi]
  · simp [hi, Function.update_apply]

end FPPFluctuations.Landscape.Rank
