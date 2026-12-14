module

public import KPZDirectedLandscape.Brownian.Glue.Law
public import Mathlib.Probability.Moments.Covariance
import FPPFluctuations.Landscape.Main.Rank.Association.PathKernels
import FPPFluctuations.Landscape.Main.Rank.Transition.KernelOrder
import FPPFluctuations.Curvature.Stability.Gauss.Cov.TwoSample
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-! Association and comparison of ordered starts under finite Brownian survival, ls:466–468. -/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace FPPFluctuations.Landscape.Rank
open KPZDirectedLandscape

private theorem bounded_memLp {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {f : Ω → ℝ} (hf : Measurable f) {c : ℝ} (hc : ∀ x, |f x| ≤ c) :
    MemLp f 2 μ :=
  MemLp.of_bound hf.aestronglyMeasurable c (Eventually.of_forall hc)

private theorem bounded_integrable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {f : Ω → ℝ} (hf : Measurable f) {c : ℝ} (hc : ∀ x, |f x| ≤ c) :
    Integrable f μ :=
  Integrable.of_bound hf.aestronglyMeasurable c (Eventually.of_forall hc)

private theorem abs_integral_le_bound {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {f : Ω → ℝ} (hf : Measurable f) {c : ℝ} (hc : ∀ x, |f x| ≤ c) :
    |∫ x, f x ∂μ| ≤ c := by
  calc
    _ ≤ ∫ x, |f x| ∂μ := abs_integral_le_integral_abs
    _ ≤ ∫ _, c ∂μ := integral_mono (bounded_integrable μ hf hc).abs (integrable_const _) hc
    _ = c := by simp

private theorem integral_mul_ge_real (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {f k : ℝ → ℝ} (hf : Monotone f) (hk : Monotone k)
    (hf₂ : MemLp f 2 μ) (hk₂ : MemLp k 2 μ) :
    (∫ x, f x ∂μ) * (∫ x, k x ∂μ) ≤ ∫ x, f x * k x ∂μ := by
  have hc : 0 ≤ cov[f, k; μ] := by
    rw [FPPCurvature.covariance_eq_half_integral_prod μ f k hf₂ hk₂]
    refine mul_nonneg (by norm_num) (integral_nonneg fun p => ?_)
    rcases le_total p.1 p.2 with h | h
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (hf h)) (sub_nonpos.mpr (hk h))
    · exact mul_nonneg (sub_nonneg.mpr (hf h)) (sub_nonneg.mpr (hk h))
  rw [covariance_eq_sub hf₂ hk₂] at hc
  exact sub_nonneg.mp hc

private theorem cons_mono {n : ℕ} {x y : ℝ} {u v : Fin n → ℝ}
    (hxy : x ≤ y) (huv : u ≤ v) :
    Fin.cons (α := fun _ => ℝ) x u ≤ Fin.cons y v :=
  fun i => Fin.cases hxy (fun j => huv j) i

private theorem conditioning_association {n : ℕ} (m : ℝ) (T : Fin n → ℝ≥0)
    {A : Fin n → Set ℝ} (hA : ∀ i, MeasurableSet (A i)) (hT : ∀ i, 0 < T i)
    (hupper : ∀ i, ∃ b : ℝ, Ioi b ⊆ A i) :
    ∀ f : (Fin n → ℝ) → ℝ, Measurable f → Monotone f →
      (∃ c : ℝ, ∀ v, |f v| ≤ c) →
      Monotone (fun z => ∫ v, f v ∂rankConditionedHeights m T A z) ∧
      ∀ k : (Fin n → ℝ) → ℝ, Measurable k → Monotone k →
        (∃ c : ℝ, ∀ v, |k v| ≤ c) → ∀ z,
          (∫ v, f v ∂rankConditionedHeights m T A z) *
            (∫ v, k v ∂rankConditionedHeights m T A z) ≤
              ∫ v, f v * k v ∂rankConditionedHeights m T A z := by
  induction n with
  | zero =>
    let v₀ : Fin 0 → ℝ := Fin.elim0
    have hconst (f : (Fin 0 → ℝ) → ℝ) : f = fun _ => f v₀ :=
      funext fun v => congrArg f (Subsingleton.elim v v₀)
    have hmean (f : (Fin 0 → ℝ) → ℝ) (z : ℝ) :
        (∫ v, f v ∂rankConditionedHeights m T A z) = f v₀ := by
      have := rank_conditionedHeights_probability m T hA hT hupper z
      calc
        _ = ∫ _, f v₀ ∂rankConditionedHeights m T A z := by
          exact congrArg (fun F => ∫ v, F v ∂rankConditionedHeights m T A z) (hconst f)
        _ = _ := by simp
    intro f _ _ _
    refine ⟨fun x y _ => by simp only [hmean, le_refl], ?_⟩
    intro k _ _ _ z
    rw [hmean f z, hmean k z, hmean (fun v => f v * k v) z]
  | succ n ih =>
    let κ := rankConditionedHeightKernel m (fun i => T i.succ) (fun i => hA i.succ)
    have hκ : IsMarkovKernel κ :=
      rank_conditionedHeightKernel_markov m _ _ (fun i => hT i.succ) (fun i => hupper i.succ)
    let w := rankHeightWeight m T A
    obtain ⟨b, hb⟩ := hupper 0
    have hwpos : ∀ x > b, 0 < w x := by
      intro x hx
      change 0 < rankHeightWeight m T A x
      rw [rankHeightWeight, indicator_of_mem (hb hx)]
      exact rank_heightSurvival_pos m _ (fun i => hA i.succ) (fun i => hT i.succ)
        (fun i => hupper i.succ) x
    obtain ⟨hprob, hmono⟩ := rank_survivorKernel_mono (hT 0) w
      (rank_measurable_heightWeight m T hA) (rank_heightWeight_le_one m T A) b hwpos
    let μ (z : ℝ) := rankSurvivorKernel (T 0) w (m * (T 0 : ℝ) + z)
    have hμ (z : ℝ) : IsProbabilityMeasure (μ z) := hprob _
    let avg (F : (Fin (n + 1) → ℝ) → ℝ) (x : ℝ) := ∫ v, F (Fin.cons x v) ∂κ x
    have hc : Measurable (fun p : ℝ × (Fin n → ℝ) => Fin.cons (α := fun _ => ℝ) p.1 p.2) :=
      rank_measurable_cons measurable_fst measurable_snd
    have hslice {F : (Fin (n + 1) → ℝ) → ℝ} (hF : Measurable F) (x : ℝ) :
        Measurable (fun v : Fin n → ℝ => F (Fin.cons x v)) :=
      hF.comp (rank_measurable_cons measurable_const measurable_id)
    have havg_meas {F : (Fin (n + 1) → ℝ) → ℝ} (hF : Measurable F) : Measurable (avg F) :=
      (hF.comp hc).stronglyMeasurable.integral_kernel_prod_right'.measurable
    have havg_bound {F : (Fin (n + 1) → ℝ) → ℝ} (hF : Measurable F) {c : ℝ}
        (hFc : ∀ v, |F v| ≤ c) (x : ℝ) : |avg F x| ≤ c :=
      abs_integral_le_bound (κ x) (hslice hF x) (fun v => hFc (Fin.cons x v))
    have havg_mono {F : (Fin (n + 1) → ℝ) → ℝ} (hF : Measurable F) (hFm : Monotone F)
        {c : ℝ} (hFc : ∀ v, |F v| ≤ c) : Monotone (avg F) := by
      intro x y hxy
      have htail := (ih _ (fun i => hA i.succ) (fun i => hT i.succ) (fun i => hupper i.succ)
        (fun v => F (Fin.cons y v)) (hslice hF y)
        (fun _ _ h => hFm (cons_mono le_rfl h)) ⟨c, fun _ => hFc _⟩).1 hxy
      calc
        avg F x ≤ ∫ v, F (Fin.cons y v) ∂κ x :=
          integral_mono (bounded_integrable (κ x) (hslice hF x) (fun _ => hFc _))
            (bounded_integrable (κ x) (hslice hF y) (fun _ => hFc _))
            (fun v => hFm (cons_mono hxy (le_refl v)))
        _ ≤ avg F y := htail
    have hstep {F : (Fin (n + 1) → ℝ) → ℝ} (hF : Measurable F) {c : ℝ}
        (hFc : ∀ v, |F v| ≤ c) (z : ℝ) :
        (∫ v, F v ∂rankConditionedHeights m T A z) = ∫ x, avg F x ∂μ z := by
      have : IsProbabilityMeasure (μ z ⊗ₘ κ) := inferInstance
      have hFm : Measurable (fun p : ℝ × (Fin n → ℝ) => F (Fin.cons p.1 p.2)) := hF.comp hc
      rw [rank_conditionedHeights_succ m T hA hT hupper z,
        integral_map_of_stronglyMeasurable hc hF.stronglyMeasurable]
      exact Measure.integral_compProd (bounded_integrable (μ z ⊗ₘ κ) hFm (fun _ => hFc _))
    rintro f hf hfm ⟨c, hfc⟩
    refine ⟨?_, ?_⟩
    · intro x y hxy
      change (∫ v, f v ∂rankConditionedHeights m T A x) ≤
        ∫ v, f v ∂rankConditionedHeights m T A y
      rw [hstep hf hfc, hstep hf hfc]
      exact hmono (avg f) (havg_meas hf) (havg_mono hf hfm hfc)
        ⟨c, havg_bound hf hfc⟩ (add_le_add le_rfl hxy)
    · rintro k hk hkm ⟨d, hkd⟩ z
      let F (v : Fin (n + 1) → ℝ) := f v * k v
      have hF : Measurable F := hf.mul hk
      have hc₀ : 0 ≤ c := (abs_nonneg (f 0)).trans (hfc 0)
      have hFb (v : Fin (n + 1) → ℝ) : |F v| ≤ c * d := by
        exact (abs_mul (f v) (k v)).le.trans (mul_le_mul (hfc v) (hkd v) (abs_nonneg _) hc₀)
      have hcov (x : ℝ) : avg f x * avg k x ≤ avg F x :=
        (ih _ (fun i => hA i.succ) (fun i => hT i.succ) (fun i => hupper i.succ)
          (fun v => f (Fin.cons x v)) (hslice hf x)
          (fun _ _ h => hfm (cons_mono le_rfl h)) ⟨c, fun _ => hfc _⟩).2
          (fun v => k (Fin.cons x v)) (hslice hk x)
          (fun _ _ h => hkm (cons_mono le_rfl h)) ⟨d, fun _ => hkd _⟩ x
      rw [hstep hf hfc, hstep hk hkd, hstep hF hFb]
      calc
        _ ≤ ∫ x, avg f x * avg k x ∂μ z :=
          integral_mul_ge_real (μ z) (havg_mono hf hfm hfc) (havg_mono hk hkm hkd)
            (bounded_memLp (μ z) (havg_meas hf) (havg_bound hf hfc))
            (bounded_memLp (μ z) (havg_meas hk) (havg_bound hk hkd))
        _ ≤ _ := by
          refine integral_mono (bounded_integrable (μ z) ((havg_meas hf).mul (havg_meas hk))
            (c := c * d) (fun x => ?_)) (bounded_integrable (μ z) (havg_meas hF)
              (havg_bound hF hFb)) hcov
          rw [abs_mul]
          exact mul_le_mul (havg_bound hf hfc x) (havg_bound hk hkd x) (abs_nonneg _) hc₀

/-- The Brownian height law conditioned on the first `n` lower barriers. -/
@[expose] noncomputable def rankSurvivorChain {n : ℕ} (a : Set.Ioi (0 : ℝ))
    (t : Fin (n + 1) → ℝ) (g : Fin n → ℝ) (z : ℝ) :
    Measure (Fin (n + 1) → ℝ) :=
  let P := (Brownian.brownianLaw 2 (2 * a.1) : Measure C(ℝ, ℝ)).map
    (fun B i => z + B (t i))
  let S := {v : Fin (n + 1) → ℝ | ∀ i : Fin n, g i < v i.castSucc}
  (P S)⁻¹ • P.restrict S

/-- Finite survival preserves positive association and stochastic order in the starting height. -/
theorem rank_survivorChain_assoc {n : ℕ} (a : Set.Ioi (0 : ℝ))
    (t : Fin (n + 1) → ℝ) (ht : StrictMono t) (ht₀ : 0 < t 0) (g : Fin n → ℝ) :
    (∀ z, IsProbabilityMeasure (rankSurvivorChain a t g z)) ∧
      ∀ f : (Fin (n + 1) → ℝ) → ℝ, Measurable f → Monotone f →
        (∃ c : ℝ, ∀ v, |f v| ≤ c) →
        Monotone (fun z => ∫ v, f v ∂(rankSurvivorChain a t g z)) ∧
        ∀ k : (Fin (n + 1) → ℝ) → ℝ, Measurable k → Monotone k →
          (∃ c : ℝ, ∀ v, |k v| ≤ c) → ∀ z,
            0 ≤ cov[f, k; rankSurvivorChain a t g z] := by
  let T (i : Fin (n + 1)) := Real.toNNReal (t i - rankPreviousTime 0 t i)
  let A : Fin (n + 1) → Set ℝ := Fin.lastCases univ (fun i => Ioi (g i))
  have hT (i : Fin (n + 1)) : 0 < T i :=
    Real.toNNReal_pos.mpr (sub_pos.mpr (rank_previousTime_lt ht ht₀ i))
  have hA (i : Fin (n + 1)) : MeasurableSet (A i) := by
    cases i using Fin.lastCases with
    | last => simp [A]
    | cast j => simp [A]
  have hupper (i : Fin (n + 1)) : ∃ b : ℝ, Ioi b ⊆ A i := by
    cases i using Fin.lastCases with
    | last => exact ⟨0, by simp [A]⟩
    | cast j => exact ⟨g j, by simp [A]⟩
  have hS : {v : Fin (n + 1) → ℝ | ∀ i : Fin n, g i < v i.castSucc} = rankHeightEvent A := by
    ext v
    simp [rankHeightEvent, A, Fin.forall_iff_castSucc]
  have hEq (z : ℝ) : rankSurvivorChain a t g z = rankConditionedHeights (2 * a.1) T A z := by
    rw [rankSurvivorChain, rank_map_brownian_eq_heightLaw _ t ht ht₀, hS]
    rfl
  simp_rw [hEq]
  have hprob := rank_conditionedHeights_probability (2 * a.1) T hA hT hupper
  refine ⟨hprob, ?_⟩
  rintro f hf hfm ⟨c, hc⟩
  obtain ⟨hfmono, hcov⟩ := conditioning_association (2 * a.1) T hA hT hupper f hf hfm ⟨c, hc⟩
  refine ⟨hfmono, ?_⟩
  rintro k hk hkm ⟨d, hd⟩ z
  have := hprob z
  rw [covariance_eq_sub (bounded_memLp _ hf hc) (bounded_memLp _ hk hd)]
  exact sub_nonneg.mpr (hcov k hk hkm ⟨d, hd⟩ z)

end FPPFluctuations.Landscape.Rank
