module

public import FPPFluctuations.Landscape.Main.Rank.Lift.Side
import FPPFluctuations.Landscape.Main.Rank.Lift.Tube
import FPPFluctuations.Landscape.Prereq.Brownian.Fdd.Symmetry
import FPPFluctuations.Landscape.Prereq.Brownian.Hit.Eventual
import FPPFluctuations.Landscape.Prereq.Brownian.Window.Independence
import Mathlib.MeasureTheory.Measure.Continuity
import Mathlib.Probability.Independence.Basic
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-! Strict side survival at a positive lift (ls:473). Independence on successive
finite windows passes to the limit along the decreasing no-hit events. -/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace FPPFluctuations.Landscape.Rank

open Brownian

private def liftFutureWindow (D : ℝ≥0) : Set C(Icc (0 : ℝ) (D : ℝ), ℝ) :=
  {f | MapsTo f univ (Ioi (-1 : ℝ))}

private theorem lift_measurable_futureWindow (D : ℝ≥0) :
    MeasurableSet (liftFutureWindow D) :=
  (ContinuousMap.isOpen_setOfPred_mapsTo isCompact_univ isOpen_Ioi).measurableSet

private def liftFuture (n : ℕ) : Set C(ℝ, ℝ) :=
  window 1 (n : ℝ≥0) ⁻¹' liftFutureWindow n

private def liftNoHit : Set C(ℝ, ℝ) :=
  {f | ∀ t ≥ 0, -1 < f (1 + t) - f 1}

private theorem lift_mem_future_iff (n : ℕ) (f : C(ℝ, ℝ)) :
    f ∈ liftFuture n ↔ ∀ t ∈ Icc (0 : ℝ) (n : ℝ), -1 < f (1 + t) - f 1 := by
  change (∀ t : Icc (0 : ℝ) ((n : ℝ≥0) : ℝ), t ∈ univ → -1 < f (1 + (t : ℝ)) - f 1) ↔ _
  simp only [mem_univ, true_implies]
  exact ⟨fun h t ht => h ⟨t, ht⟩, fun h t => h t t.property⟩

private theorem lift_future_antitone : Antitone liftFuture := by
  intro n k hnk f hf
  refine (lift_mem_future_iff n f).2 fun t ht => (lift_mem_future_iff k f).1 hf t ?_
  exact ⟨ht.1, ht.2.trans (Nat.cast_le.mpr hnk)⟩

private theorem lift_iInter_future : (⋂ n, liftFuture n) = liftNoHit := by
  ext f
  simp only [mem_iInter]
  change (∀ n, f ∈ liftFuture n) ↔ ∀ t ≥ 0, -1 < f (1 + t) - f 1
  constructor
  · intro h t ht
    obtain ⟨n, hn⟩ := exists_nat_ge t
    exact (lift_mem_future_iff n f).1 (h n) t ⟨ht, hn⟩
  · intro h n
    exact (lift_mem_future_iff n f).2 fun t ht => h t ht.1

private theorem lift_indep_windows {W : PathLaw} {d : ℝ≥0} {m : ℝ}
    (hW : is_two_sided_brownian d m W) (D : ℝ≥0) :
    IndepFun (window 0 1) (window 1 D) (W : Measure C(ℝ, ℝ)) := by
  let s : Fin 2 → ℝ := ![0, 1]
  let T : Fin 2 → ℝ≥0 := ![1, D]
  have hdisj : Pairwise fun i j => Disjoint (Ioo (s i) (s i + T i)) (Ioo (s j) (s j + T j)) := by
    have h : Disjoint (Ioo (0 : ℝ) 1) (Ioo 1 (1 + D)) :=
      Set.disjoint_left.mpr fun _ hl hr => hl.2.not_ge hr.1.le
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · change Disjoint (Ioo 0 (0 + (↑(1 : ℝ≥0) : ℝ))) (Ioo 1 (1 + D))
      simpa only [zero_add, NNReal.coe_one] using h
    · change Disjoint (Ioo (1 : ℝ) (1 + D)) (Ioo 0 (0 + (↑(1 : ℝ≥0) : ℝ)))
      simpa only [zero_add, NNReal.coe_one] using h.symm
    · exact (hij rfl).elim
  exact (iIndepFun_windows hW 2 s T hdisj).indepFun (i := 0) (j := 1) (by decide)

private theorem lift_measurable_future (n : ℕ) : MeasurableSet (liftFuture n) :=
  (measurable_window 1 n) (lift_measurable_futureWindow n)

private theorem lift_measurable_noHit : MeasurableSet liftNoHit := by
  rw [← lift_iInter_future]
  exact MeasurableSet.iInter lift_measurable_future

private theorem lift_measure_noHit_pos {W : PathLaw} {m : ℝ}
    (hW : is_two_sided_brownian 2 m W) (hm : 0 < m) :
    0 < (W : Measure C(ℝ, ℝ)) liftNoHit := by
  let μ := (W : Measure C(ℝ, ℝ))
  have heq : liftNoHitᶜ = {f | ∃ t : ℝ, 0 ≤ t ∧ f (1 + t) - f 1 ≤ -1} := by
    ext f
    change (¬ ∀ t ≥ 0, -1 < f (1 + t) - f 1) ↔ _
    push Not
    rfl
  have hh : μ liftNoHitᶜ = ENNReal.ofReal (Real.exp (-(m * 1))) := by
    rw [heq]
    exact measure_hits_lower_eq hW hm 1 zero_lt_one
  have hlt : μ liftNoHitᶜ < 1 := by
    rw [hh, ENNReal.ofReal_lt_one, Real.exp_lt_one_iff, mul_one]
    exact neg_neg_of_pos hm
  have hc := measure_compl (μ := μ) lift_measurable_noHit.compl (measure_ne_top μ _)
  rw [compl_compl, measure_univ] at hc
  change 0 < μ liftNoHit
  rw [hc]
  exact tsub_pos_of_lt hlt

private theorem lift_measure_inter_noHit {W : PathLaw} {m : ℝ}
    (hW : is_two_sided_brownian 2 m W)
    {A : Set C(Icc (0 : ℝ) ((1 : ℝ≥0) : ℝ), ℝ)} (hA : MeasurableSet A) :
    let μ := (W : Measure C(ℝ, ℝ))
    let E := window 0 1 ⁻¹' A
    μ (E ∩ liftNoHit) = μ E * μ liftNoHit := by
  dsimp only
  let μ := (W : Measure C(ℝ, ℝ))
  let E := window 0 1 ⁻¹' A
  have hE : MeasurableSet E := (measurable_window 0 1) hA
  have hleft : Tendsto (fun n => μ (E ∩ liftFuture n)) atTop (𝓝 (μ (E ∩ liftNoHit))) := by
    rw [← lift_iInter_future, inter_iInter]
    exact tendsto_measure_iInter_atTop
      (fun n => (hE.inter (lift_measurable_future n)).nullMeasurableSet)
      (fun _ _ hnk => inter_subset_inter_right _ (lift_future_antitone hnk))
      ⟨0, measure_ne_top μ _⟩
  have hright : Tendsto (fun n => μ (liftFuture n)) atTop (𝓝 (μ liftNoHit)) := by
    rw [← lift_iInter_future]
    exact tendsto_measure_iInter_atTop
      (fun n => (lift_measurable_future n).nullMeasurableSet)
      lift_future_antitone ⟨0, measure_ne_top μ _⟩
  refine tendsto_nhds_unique hleft
    ((ENNReal.Tendsto.const_mul hright (Or.inr (measure_ne_top μ E))).congr fun n => ?_)
  exact ((lift_indep_windows hW (n : ℝ≥0)).measure_inter_preimage_eq_mul
    _ _ hA (lift_measurable_futureWindow n)).symm

/-- Both side factors are positive when the starting height strictly clears the
continuous profile at the contact point (ls:473). -/
theorem rank_profileSide_pos_of_lift (side : ContactSide) (nu : Set.Ioi (0 : ℝ))
    (M c : ℝ) (hc : 0 < c) (h : C(ℝ, ℝ)) (hupper : ∀ y, h y ≤ M - c * y ^ 2)
    (x z : ℝ) (hz : h x < z) :
    0 < rankProfileSide side nu x h z := by
  let W := brownianLaw 2 0
  let m := 2 * nu.1
  let V := W.map (addDrift m)
  have hW : is_two_sided_brownian 2 0 W := is_two_sided_brownian_brownianLaw 2 0
  have hV : is_two_sided_brownian 2 m V := by
    simpa only [zero_add] using is_two_sided_brownian_map_addDrift hW m
  have hm : 0 < m := mul_pos (by norm_num) nu.property
  obtain ⟨A, hA, hpos, hclear⟩ := rank_lift_exists_tube hV side M h x z hz
  let E := window 0 1 ⁻¹' A ∩ liftNoHit
  have hE : MeasurableSet E := ((measurable_window 0 1) hA).inter lift_measurable_noHit
  have hp : 0 < (V : Measure C(ℝ, ℝ)) E := by
    change 0 < (V : Measure C(ℝ, ℝ)) (window 0 1 ⁻¹' A ∩ liftNoHit)
    rw [lift_measure_inter_noHit hV hA]
    exact ENNReal.mul_pos_iff.mpr ⟨hpos, lift_measure_noHit_pos hV hm⟩
  rw [show (V : Measure C(ℝ, ℝ)) = (W : Measure C(ℝ, ℝ)).map (addDrift m)
    from ProbabilityMeasure.toMeasure_map W, Measure.map_apply (measurable_addDrift m) hE] at hp
  unfold rankProfileSide
  refine mul_pos (Real.exp_pos _) ?_
  rw [measureReal_def]
  apply ENNReal.toReal_pos _ (measure_ne_top _ _)
  apply ne_of_gt (hp.trans_le (measure_mono_ae ?_))
  filter_upwards [hW.1] with B hB
  intro hpre
  let f := addDrift m B
  have hmem : f ∈ E := hpre
  have hclear' := hclear f hmem.1
  have hf0 : f 0 = 0 := by
    change B 0 + m * 0 = 0
    rw [hB, mul_zero, add_zero]
  have hclearAll (s : ℝ) (hs : 0 < s) : h (contactPoint side x s) < z + (f s - f 0) := by
    by_cases hs1 : s ≤ 1
    · exact hclear'.1 s ⟨hs.le, hs1⟩
    · have hfuture : -1 < f (1 + (s - 1)) - f 1 :=
        hmem.2 (s - 1) (sub_nonneg.mpr (le_of_not_ge hs1))
      rw [show 1 + (s - 1) = s by ring] at hfuture
      have hbound : h (contactPoint side x s) ≤ M :=
        (hupper _).trans (sub_le_self _ (mul_nonneg hc.le (sq_nonneg _)))
      linarith only [hfuture, hbound, hclear'.2]
  intro s hs
  have hsurv := hclearAll s hs
  rw [hf0, sub_zero] at hsurv
  change h (contactPoint side x s) < z + (B s + m * s) at hsurv
  simpa only [add_assoc, m] using hsurv

end FPPFluctuations.Landscape.Rank
