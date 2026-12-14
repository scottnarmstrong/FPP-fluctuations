module

public import FPPFluctuations.Landscape.Main.Rank.Lift.Side
public import FPPFluctuations.Landscape.Main.Rank.Finite.GridTest
import FPPFluctuations.Landscape.Main.Rank.Derivative.SideContinuity
public import FPPFluctuations.Landscape.Main.Rank.Association.Association
import FPPFluctuations.Landscape.Main.Rank.Association.PathKernels
import FPPFluctuations.Landscape.Main.Rank.Association.PathDensity
import KPZDirectedLandscape.Brownian.Fdd.Symmetry
import Mathlib.Data.Finset.Sort

/-! Ordered observations of finite-grid survival, with one unconstrained terminal time. -/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace FPPFluctuations.Landscape.Rank

open KPZDirectedLandscape.Brownian

/-- The Brownian paths whose heights at the constrained observation times clear the barriers. -/
@[expose] def rankSideSurvivalEvent {n : ℕ} (t : Fin (n + 1) → ℝ)
    (g : Fin n → ℝ) (z : ℝ) : Set C(ℝ, ℝ) :=
  {B | ∀ i : Fin n, g i < z + B (t i.castSucc)}

theorem rank_measurableSet_sideSurvivalEvent {n : ℕ} (t : Fin (n + 1) → ℝ)
    (g : Fin n → ℝ) (z : ℝ) : MeasurableSet (rankSideSurvivalEvent t g z) := by
  rw [show rankSideSurvivalEvent t g z =
    ⋂ i : Fin n, {B : C(ℝ, ℝ) | g i < z + B (t i.castSucc)} by
      ext B
      simp [rankSideSurvivalEvent]]
  exact MeasurableSet.iInter fun _ =>
    measurableSet_lt measurable_const (measurable_const.add (ContinuousMap.measurable_eval _))

private theorem brownianLaw_addDrift (m : ℝ) :
    (brownianLaw 2 m : Measure C(ℝ, ℝ)) =
      (brownianLaw 2 0 : Measure C(ℝ, ℝ)).map (addDrift m) := by
  have h := is_two_sided_brownian_map_addDrift
    (is_two_sided_brownian_brownianLaw 2 0) m
  rw [zero_add] at h
  exact congrArg ProbabilityMeasure.toMeasure (eq_brownianLaw_of_is_two_sided_brownian h).symm

private theorem ordered_side_times {n : ℕ} (u : Fin n → ℝ) (hu : StrictMono u)
    (hp : ∀ i, 0 < u i) (T : ℝ) (hT : 0 < T) (hmax : ∀ i, u i < T) :
    StrictMono (Fin.lastCases T u) ∧ (0 : ℝ) < Fin.lastCases T u 0 := by
  constructor
  · intro i j hij
    cases i using Fin.lastCases with
    | last => exact (not_lt_of_ge (Fin.le_last j) hij).elim
    | cast i =>
      cases j using Fin.lastCases with
      | last => simpa only [Fin.lastCases_last, Fin.lastCases_castSucc] using hmax i
      | cast j =>
        simpa only [Fin.lastCases_castSucc] using hu (Fin.castSucc_lt_castSucc_iff.mp hij)
  · generalize (0 : Fin (n + 1)) = i
    cases i using Fin.lastCases with
    | last => simpa only [Fin.lastCases_last] using hT
    | cast i => simpa only [Fin.lastCases_castSucc] using hp i

theorem rank_gridSide_exists_ordered (side : ContactSide) (x : ℝ)
    (J : Finset ℝ) (g : J → ℝ) :
    ∃ (n : ℕ) (t : Fin (n + 1) → ℝ) (h : Fin n → ℝ),
      StrictMono t ∧ 0 < t 0 ∧ ∀ (a : PositiveParameter) (z : ℝ),
        rankGridSide side a x J g z = Real.exp (a.1 * z) *
          (brownianLaw 2 (2 * a.1) : Measure C(ℝ, ℝ)).real (rankSideSurvivalEvent t h z) := by
  classical
  let S := (J.image (rankSideTime side x)).filter (fun s => 0 < s)
  let e := S.orderIsoOfFin rfl
  let u (i : Fin S.card) : ℝ := e i
  have hS (s : ℝ) : s ∈ S ↔ 0 < s ∧ ∃ j : J, rankSideTime side x j = s := by
    simp only [S, Finset.mem_filter, Finset.mem_image]
    exact ⟨fun ⟨⟨j, hj, hj'⟩, hs⟩ => ⟨hs, ⟨⟨j, hj⟩, hj'⟩⟩,
      fun ⟨hs, ⟨j, hj⟩⟩ => ⟨⟨j, j.property, hj⟩, hs⟩⟩
  have hu (i : Fin S.card) := (hS (u i)).1 (e i).property
  choose j hj using fun i => (hu i).2
  have ht_inj : Function.Injective (rankSideTime side x) := by
    intro p q hpq
    cases side <;> simp only [rankSideTime] at hpq <;> linarith
  -- Use the maximum of the observation times together with zero, plus one.
  let L := (insert 0 S).max' (Finset.insert_nonempty _ _ ) + 1
  have hL : 0 < L := by
    have := Finset.le_max' (insert 0 S) 0 (Finset.mem_insert_self _ _)
    dsimp [L]
    linarith
  have hmax (i : Fin S.card) : u i < L :=
    lt_of_le_of_lt (Finset.le_max' _ _ (Finset.mem_insert_of_mem (e i).property))
      (lt_add_of_pos_right _ zero_lt_one)
  let t : Fin (S.card + 1) → ℝ := Fin.lastCases L u
  obtain ⟨hmono, hpos⟩ := ordered_side_times u (show StrictMono u from e.strictMono)
    (fun i => (hu i).1) L hL hmax
  refine ⟨S.card, t, fun i => g (j i), hmono, hpos, ?_⟩
  intro a z
  rw [rank_gridSide_eq_measure_ray, brownianLaw_addDrift (2 * a.1), measureReal_def, measureReal_def,
    Measure.map_apply (measurable_addDrift _) (rank_measurableSet_sideSurvivalEvent _ _ _)]
  congr 3
  ext B
  change (∀ k : J, 0 < rankSideTime side x k →
    g k < z + B (Real.toNNReal (rankSideTime side x k)) + 2 * a.1 * rankSideTime side x k) ↔
    (∀ i : Fin S.card, g (j i) < z + (addDrift (2 * a.1) B) (t i.castSucc))
  have heval (i : Fin S.card) : t i.castSucc = rankSideTime side x (j i) :=
    by simpa only [t, Fin.lastCases_castSucc] using (hj i).symm
  have hposj (i : Fin S.card) : 0 < rankSideTime side x (j i) := (hj i).symm ▸ (hu i).1
  have hequiv (i : Fin S.card) :
      z + (addDrift (2 * a.1) B) (t i.castSucc) =
        z + B (Real.toNNReal (rankSideTime side x (j i))) + 2 * a.1 * rankSideTime side x (j i) := by
    rw [heval, Real.coe_toNNReal _ (hposj i).le]
    change z + (B _ + _) = _
    ring
  simp only [hequiv]
  constructor
  · exact fun h i => h (j i) (hposj i)
  · intro h k hk
    let s : S := ⟨rankSideTime side x k, (hS _).2 ⟨hk, k, rfl⟩⟩
    let i := e.symm s
    have hi : j i = k := Subtype.ext (ht_inj ((hj i).trans
      (congrArg Subtype.val (e.apply_symm_apply s))))
    simpa only [hi] using h i

theorem rank_sideSurvival_pos {n : ℕ} (a : PositiveParameter) (t : Fin (n + 1) → ℝ)
    (ht : StrictMono t) (ht₀ : 0 < t 0) (g : Fin n → ℝ) (z : ℝ) :
    0 < (brownianLaw 2 (2 * a.1) : Measure C(ℝ, ℝ)) (rankSideSurvivalEvent t g z) := by
  let A : Fin (n + 1) → Set ℝ := Fin.lastCases univ (fun i => Ioi (g i))
  have hA (i : Fin (n + 1)) : MeasurableSet (A i) := by
    cases i using Fin.lastCases with
    | last => simp [A]
    | cast i => simp [A]
  have hupper (i : Fin (n + 1)) : ∃ b : ℝ, Ioi b ⊆ A i := by
    cases i using Fin.lastCases with
    | last => exact ⟨0, by simp [A]⟩
    | cast i => exact ⟨g i, by simp [A]⟩
  have hE : rankSideSurvivalEvent t g z =
      (fun (B : C(ℝ, ℝ)) i => z + B (t i)) ⁻¹' rankHeightEvent A := by
    ext B
    simp [rankSideSurvivalEvent, rankHeightEvent, A, Fin.forall_iff_castSucc]
  have hm : Measurable (fun (B : C(ℝ, ℝ)) i => z + B (t i)) :=
    measurable_pi_iff.mpr fun _ => measurable_const.add (ContinuousMap.measurable_eval _)
  rw [hE, ← Measure.map_apply hm (rank_measurableSet_heightEvent hA),
    rank_map_brownian_eq_heightLaw _ t ht ht₀]
  exact rank_heightSurvival_pos _ _ hA
    (fun i => Real.toNNReal_pos.mpr (sub_pos.mpr (rank_previousTime_lt ht ht₀ i))) hupper z

theorem rank_gridSide_pos (side : ContactSide) (nu : PositiveParameter) (x : ℝ)
    (J : Finset ℝ) (g : J → ℝ) (z : ℝ) :
    0 < rankGridSide side nu x J g z := by
  obtain ⟨n, t, h, ht, ht₀, he⟩ := rank_gridSide_exists_ordered side x J g
  rw [he, measureReal_def]
  exact mul_pos (Real.exp_pos _) (ENNReal.toReal_pos
    (rank_sideSurvival_pos nu t ht ht₀ h z).ne' (measure_ne_top _ _))

/-- The Brownian path law conditioned on the finite survival event. -/
@[expose] noncomputable def rankSideConditionedLaw {n : ℕ} (a : PositiveParameter)
    (t : Fin (n + 1) → ℝ) (g : Fin n → ℝ) (z : ℝ) : Measure C(ℝ, ℝ) :=
  let W : Measure C(ℝ, ℝ) := brownianLaw 2 (2 * a.1)
  let E := rankSideSurvivalEvent t g z
  (W E)⁻¹ • W.restrict E

private theorem measurable_side_heights {n : ℕ} (t : Fin (n + 1) → ℝ) (z : ℝ) :
    Measurable (fun (B : C(ℝ, ℝ)) i => z + B (t i)) :=
  measurable_pi_iff.mpr fun _ => measurable_const.add (ContinuousMap.measurable_eval _)

private theorem measurableSet_side_constraints {n : ℕ} (g : Fin n → ℝ) :
    MeasurableSet {v : Fin (n + 1) → ℝ | ∀ i : Fin n, g i < v i.castSucc} := by
  rw [show {v : Fin (n + 1) → ℝ | ∀ i : Fin n, g i < v i.castSucc} =
      ⋂ i : Fin n, {v | g i < v i.castSucc} by ext v; simp]
  exact MeasurableSet.iInter fun _ => measurableSet_lt measurable_const (measurable_pi_apply _)

theorem rank_map_sideConditionedLaw {n : ℕ} (a : PositiveParameter) (t : Fin (n + 1) → ℝ)
    (g : Fin n → ℝ) (z : ℝ) :
    (rankSideConditionedLaw a t g z).map (fun B i => z + B (t i)) =
      rankSurvivorChain a t g z := by
  let W : Measure C(ℝ, ℝ) := brownianLaw 2 (2 * a.1)
  let F (B : C(ℝ, ℝ)) (i : Fin (n + 1)) := z + B (t i)
  let S := {v : Fin (n + 1) → ℝ | ∀ i : Fin n, g i < v i.castSucc}
  have hm : Measurable F := measurable_side_heights t z
  have hS : MeasurableSet S := measurableSet_side_constraints g
  change (((W (F ⁻¹' S))⁻¹ • W.restrict (F ⁻¹' S))).map F =
    ((W.map F) S)⁻¹ • (W.map F).restrict S
  rw [Measure.map_smul _ hm.aemeasurable, Measure.map_apply hm hS]
  congr 1
  ext U hU
  rw [Measure.map_apply hm hU, Measure.restrict_apply (hm hU), Measure.restrict_apply hU,
    Measure.map_apply hm (hU.inter hS), preimage_inter]

theorem rank_survivorChain_integral_le_of_threshold_le {n : ℕ} (a : PositiveParameter)
    (t : Fin (n + 1) → ℝ) (ht : StrictMono t) (ht₀ : 0 < t 0)
    {g h : Fin n → ℝ} (hgh : g ≤ h) (z : ℝ)
    {f : (Fin (n + 1) → ℝ) → ℝ} (hf : Measurable f) (hfm : Monotone f)
    {c : ℝ} (hfc : ∀ v, |f v| ≤ c) :
    (∫ v, f v ∂rankSurvivorChain a t g z) ≤ ∫ v, f v ∂rankSurvivorChain a t h z := by
  let W : Measure C(ℝ, ℝ) := brownianLaw 2 (2 * a.1)
  let F (B : C(ℝ, ℝ)) (i : Fin (n + 1)) := z + B (t i)
  let P := W.map F
  let S := {v : Fin (n + 1) → ℝ | ∀ i : Fin n, g i < v i.castSucc}
  let U := {v : Fin (n + 1) → ℝ | ∀ i : Fin n, h i < v i.castSucc}
  let μ := rankSurvivorChain a t g z
  let ν := rankSurvivorChain a t h z
  have hm : Measurable F := measurable_side_heights t z
  have hS : MeasurableSet S := measurableSet_side_constraints g
  have hU : MeasurableSet U := measurableSet_side_constraints h
  have hUS : U ⊆ S := fun _ hv i => (hgh i).trans_lt (hv i)
  have hP (k : Fin n → ℝ) : 0 < P {v | ∀ i : Fin n, k i < v i.castSucc} := by
    dsimp only [P]
    rw [Measure.map_apply hm (measurableSet_side_constraints k)]
    exact rank_sideSurvival_pos a t ht ht₀ k z
  have : IsProbabilityMeasure P :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance
  have he : μ.restrict U = μ U • ν := by
    change ((P S)⁻¹ • P.restrict S).restrict U =
      (((P S)⁻¹ • P.restrict S) U) • ((P U)⁻¹ • P.restrict U)
    rw [Measure.restrict_smul, Measure.restrict_restrict_of_subset hUS, Measure.smul_apply,
      Measure.restrict_apply hU, inter_eq_left.mpr hUS, smul_eq_mul, smul_smul, mul_assoc,
      ENNReal.mul_inv_cancel (hP h).ne' (measure_ne_top P U), mul_one]
  have hp : 0 < μ.real U := by
    have hne : (P S)⁻¹ ≠ 0 := ENNReal.inv_ne_zero.mpr (measure_ne_top P S)
    have hpos : 0 < μ U := by
      change 0 < ((P S)⁻¹ • P.restrict S) U
      rw [Measure.smul_apply, Measure.restrict_apply hU, inter_eq_left.mpr hUS, smul_eq_mul]
      exact bot_lt_iff_ne_bot.mpr (mul_ne_zero hne (hP h).ne')
    have : IsProbabilityMeasure μ := (rank_survivorChain_assoc a t ht ht₀ g).1 z
    exact ENNReal.toReal_pos hpos.ne' (measure_ne_top μ U)
  let k := U.indicator (fun _ => (1 : ℝ))
  have hk : Measurable k := measurable_const.indicator hU
  have hkm : Monotone k := by
    intro v w hvw
    by_cases hv : v ∈ U
    · have hw : w ∈ U := fun i => (hv i).trans_le (hvw _)
      simp [k, hv, hw]
    · rw [show k v = 0 from indicator_of_notMem hv _]
      exact indicator_nonneg (fun _ _ => zero_le_one) _
  have hkc (v : Fin (n + 1) → ℝ) : |k v| ≤ 1 := by
    by_cases hv : v ∈ U <;> simp [k, hv]
  obtain ⟨hprob, hassoc⟩ := rank_survivorChain_assoc a t ht ht₀ g
  have : IsProbabilityMeasure μ := hprob z
  have hcov : 0 ≤ cov[f, k; μ] := (hassoc f hf hfm ⟨c, hfc⟩).2 k hk hkm ⟨1, hkc⟩ z
  rw [covariance_eq_sub
    (MemLp.of_bound hf.aestronglyMeasurable c (Eventually.of_forall hfc))
    (MemLp.of_bound hk.aestronglyMeasurable 1 (Eventually.of_forall hkc))] at hcov
  have hprod : f * k = U.indicator f := by
    ext v
    by_cases hv : v ∈ U <;> simp [k, hv]
  rw [hprod, integral_indicator hU, he, integral_smul_measure, smul_eq_mul,
    show (∫ v, k v ∂μ) = μ.real U by rw [integral_indicator hU]; simp] at hcov
  apply (mul_le_mul_iff_left₀ hp).mp
  rw [mul_comm (∫ v, f v ∂ν)]
  exact sub_nonneg.mp hcov

end FPPFluctuations.Landscape.Rank
