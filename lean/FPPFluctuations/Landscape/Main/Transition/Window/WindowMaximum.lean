module

public import KPZDirectedLandscape.Brownian.Glue.Law
public import KPZDirectedLandscape.Brownian.Tail.WindowMax
import KPZDirectedLandscape.Brownian.Fdd.Increment
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Topology.DenseEmbedding
import Mathlib.Topology.Order.Compact
import KPZDirectedLandscape.Brownian.Tail.Exponential
import Mathlib.Topology.Order.MonotoneConvergence

/-! Compact and finite-grid maxima and their Brownian exponential majorants. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace
open scoped ENNReal NNReal Topology

namespace FPPFluctuations.Landscape.Transition

open KPZDirectedLandscape

/-- The Brownian maximum of the barrier minus the path on the symmetric window. -/
noncomputable def windowBarrierMaximum (h : C(ℝ, ℝ)) (R : ℝ≥0) (B : C(ℝ, ℝ)) : ℝ :=
  sSup (range fun x : Icc (-(R : ℝ)) (R : ℝ) => h x - B x)

/-- The corresponding maximum on a nonempty finite set. -/
noncomputable def windowGridMaximum (h : C(ℝ, ℝ)) (S : Finset ℝ) (hS : S.Nonempty)
    (B : C(ℝ, ℝ)) : ℝ := by
  classical
  exact (S.image fun x => h x - B x).max' (hS.image _)

theorem isGreatest_windowBarrierMaximum (h : C(ℝ, ℝ)) (R : ℝ≥0) (B : C(ℝ, ℝ)) :
    IsGreatest (range fun x : Icc (-(R : ℝ)) (R : ℝ) => h x - B x)
      (windowBarrierMaximum h R B) := by
  have hR : -(R : ℝ) ≤ R := by linarith [R.coe_nonneg]
  let : Nonempty (Icc (-(R : ℝ)) (R : ℝ)) := ⟨⟨-(R : ℝ), left_mem_Icc.mpr hR⟩⟩
  let : CompactSpace (Icc (-(R : ℝ)) (R : ℝ)) := isCompact_iff_compactSpace.mp isCompact_Icc
  exact (isCompact_range ((h.continuous.sub B.continuous).comp continuous_subtype_val))
    |>.isGreatest_sSup (range_nonempty _)

theorem isGreatest_windowGridMaximum (h : C(ℝ, ℝ)) (S : Finset ℝ) (hS : S.Nonempty)
    (B : C(ℝ, ℝ)) :
    IsGreatest ((fun x => h x - B x) '' (S : Set ℝ)) (windowGridMaximum h S hS B) := by
  classical
  rw [← Finset.coe_image]
  exact ⟨Finset.max'_mem _ _, fun _ hx => Finset.le_max' _ _ hx⟩

theorem measurable_windowGridMaximum (h : C(ℝ, ℝ)) (S : Finset ℝ) (hS : S.Nonempty) :
    Measurable (windowGridMaximum h S hS) := by
  classical
  let : Nonempty S := hS.to_subtype
  have heq (B : C(ℝ, ℝ)) : windowGridMaximum h S hS B = ⨆ x : S, h x - B x := by
    have hh := isGreatest_windowGridMaximum h S hS B
    have hr : (fun x => h x - B x) '' (S : Set ℝ) = range (fun x : S => h x - B x) := by
      ext y
      simp only [mem_image, mem_range, Finset.mem_coe, Subtype.exists]
      exact exists_congr fun _ => ⟨fun ⟨hx, hy⟩ => ⟨hx, hy⟩, fun ⟨hx, hy⟩ => ⟨hx, hy⟩⟩
    rw [hr] at hh
    exact hh.isLUB.ciSup_eq.symm
  simp_rw [show windowGridMaximum h S hS = _ from funext heq]
  exact Measurable.iSup fun x => measurable_const.sub (ContinuousMap.measurable_eval (x : ℝ))

theorem measurable_windowBarrierMaximum (h : C(ℝ, ℝ)) (R : ℝ≥0) :
    Measurable (windowBarrierMaximum h R) := by
  let I := Icc (-(R : ℝ)) (R : ℝ)
  let : Nonempty I := ⟨⟨0, neg_nonpos.mpr R.coe_nonneg, R.coe_nonneg⟩⟩
  let e := denseSeq I
  have he : DenseRange e := denseRange_denseSeq I
  have heq (B : C(ℝ, ℝ)) :
      windowBarrierMaximum h R B = ⨆ n, h (e n) - B (e n) := by
    have hm := isGreatest_windowBarrierMaximum h R B
    have hb : BddAbove (range fun n => h (e n) - B (e n)) := ⟨_, by
      rintro _ ⟨n, rfl⟩
      exact hm.2 (mem_range_self (e n))⟩
    refine le_antisymm ?_ (ciSup_le fun n => hm.2 (mem_range_self (e n)))
    obtain ⟨x, hx⟩ := hm.1
    rw [← hx]
    exact he.induction_on (p := fun y => h y - B y ≤ ⨆ n, h (e n) - B (e n)) x
      (isClosed_le ((h.continuous.sub B.continuous).comp continuous_subtype_val) continuous_const)
      (le_ciSup hb)
  rw [show windowBarrierMaximum h R = _ from funext heq]
  exact Measurable.iSup fun n => measurable_const.sub (ContinuousMap.measurable_eval (e n : ℝ))

theorem window_grid_subset_of_closure {R : ℝ≥0} {S : ℕ → Finset ℝ}
    (hd : closure (⋃ n, (S n : Set ℝ)) = Icc (-(R : ℝ)) (R : ℝ)) (n : ℕ) :
    (S n : Set ℝ) ⊆ Icc (-(R : ℝ)) (R : ℝ) := by
  rw [← hd]
  exact (subset_iUnion (fun n => (S n : Set ℝ)) n).trans subset_closure

theorem tendsto_windowGridMaximum (h : C(ℝ, ℝ)) (R : ℝ≥0) (S : ℕ → Finset ℝ)
    (hS : ∀ n, (S n).Nonempty) (hm : Monotone S)
    (hd : closure (⋃ n, (S n : Set ℝ)) = Icc (-(R : ℝ)) (R : ℝ)) (B : C(ℝ, ℝ)) :
    Tendsto (fun n => windowGridMaximum h (S n) (hS n) B) atTop
      (𝓝 (windowBarrierMaximum h R B)) := by
  let q n := windowGridMaximum h (S n) (hS n) B
  have hq n := isGreatest_windowGridMaximum h (S n) (hS n) B
  have hmon : Monotone q := by
    intro i j hij
    obtain ⟨x, hx, hval⟩ := (hq i).1
    exact (hq j).2 ⟨x, hm hij hx, hval⟩
  have hg := isGreatest_windowBarrierMaximum h R B
  have hle n : q n ≤ windowBarrierMaximum h R B := by
    obtain ⟨x, hx, hval⟩ := (hq n).1
    exact hg.2 ⟨⟨x, window_grid_subset_of_closure hd n hx⟩, hval⟩
  have hb : BddAbove (range q) := ⟨_, by rintro _ ⟨n, rfl⟩; exact hle n⟩
  have hlim : (⨆ n, q n) = windowBarrierMaximum h R B := by
    refine le_antisymm (ciSup_le hle) ?_
    obtain ⟨x, hx⟩ := hg.1
    rw [← hx]
    have hc : IsClosed {y : ℝ | h y - B y ≤ ⨆ n, q n} :=
      isClosed_le (h.continuous.sub B.continuous) continuous_const
    have hsub : (⋃ n, (S n : Set ℝ)) ⊆ {y : ℝ | h y - B y ≤ ⨆ n, q n} := by
      intro y hy
      obtain ⟨n, hn⟩ := mem_iUnion.mp hy
      exact ((hq n).2 ⟨y, hn, rfl⟩).trans (le_ciSup hb n)
    exact (closure_minimal hsub hc) (hd.symm ▸ x.property)
  rw [← hlim]
  exact tendsto_atTop_ciSup hmon hb

/-- An exponential majorant using the oscillation from the left endpoint. -/
noncomputable def windowPathBound (R : ℝ≥0) (B : C(ℝ, ℝ)) : ℝ :=
  |B (-(R : ℝ))| + Brownian.windowAbsMax (-(R : ℝ)) 0 (2 * R) B

theorem measurable_windowPathBound (R : ℝ≥0) : Measurable (windowPathBound R) :=
  (continuous_abs.measurable.comp (ContinuousMap.measurable_eval _)).add (Brownian.measurable_windowAbsMax _ _ _)

theorem abs_eval_le_windowPathBound (R : ℝ≥0) (B : C(ℝ, ℝ)) {x : ℝ}
    (hx : x ∈ Icc (-(R : ℝ)) (R : ℝ)) : |B x| ≤ windowPathBound R B := by
  have ht : x + (R : ℝ) ∈ Icc (0 : ℝ) ((2 * R : ℝ≥0) : ℝ) := by
    constructor
    · linarith [hx.1]
    · push_cast
      linarith [hx.2]
  have h := (Brownian.isGreatest_windowAbsMax (-(R : ℝ)) 0 (2 * R) B).2
    (mem_image_of_mem _ ht)
  rw [show -(R : ℝ) + (x + (R : ℝ)) = x by ring, zero_mul, sub_zero] at h
  calc
    |B x| = |B (- (R : ℝ)) + (B x - B (- (R : ℝ)))| := by ring_nf
    _ ≤ |B (- (R : ℝ))| + |B x - B (- (R : ℝ))| := abs_add_le _ _
    _ ≤ windowPathBound R B := add_le_add_right h _

theorem windowPathBound_nonneg (R : ℝ≥0) (B : C(ℝ, ℝ)) : 0 ≤ windowPathBound R B :=
  (abs_nonneg _).trans (abs_eval_le_windowPathBound R B ⟨neg_nonpos.mpr R.coe_nonneg, R.coe_nonneg⟩)

theorem integrable_exp_windowPathBound (R : ℝ≥0) (a : ℝ) :
    Integrable (fun B => Real.exp (a * windowPathBound R B))
      (Brownian.brownianLaw 2 0 : Measure C(ℝ, ℝ)) := by
  let W := Brownian.brownianLaw 2 0
  let s := -(R : ℝ)
  let Q := Brownian.windowAbsMax s 0 (2 * R)
  have hW := Brownian.is_two_sided_brownian_brownianLaw 2 0
  have h_inc := Brownian.hasLaw_increment hW 0 s
  have h_eval : HasLaw (fun B : C(ℝ, ℝ) => B s)
      (gaussianReal (0 * (s - 0)) (2 * Real.toNNReal |s - 0|)) (W : Measure C(ℝ, ℝ)) :=
    h_inc.congr (by filter_upwards [hW.1] with B hB; rw [hB, sub_zero])
  have hP (c : ℝ) : Integrable (fun B : C(ℝ, ℝ) => Real.exp (c * B s))
      (W : Measure C(ℝ, ℝ)) :=
    h_eval.integrable_fun_comp (integrable_exp_mul_gaussianReal c)
  have hAbs : Integrable (fun B : C(ℝ, ℝ) => Real.exp ((2 * a) * |B s|))
      (W : Measure C(ℝ, ℝ)) := by
    apply ((hP (2 * a)).add (hP (-(2 * a)))).mono'
    · exact (Real.continuous_exp.measurable.comp
        (measurable_const.mul (continuous_abs.measurable.comp (ContinuousMap.measurable_eval s)))).aestronglyMeasurable
    · filter_upwards with B
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      rcases le_total 0 (B s) with hp | hn
      · rw [abs_of_nonneg hp]
        exact le_add_of_nonneg_right (Real.exp_pos _).le
      · rw [abs_of_nonpos hn, mul_neg, ← neg_mul]
        exact le_add_of_nonneg_left (Real.exp_pos _).le
  have hQ : Integrable (fun B => Real.exp ((2 * a) * Q B)) (W : Measure C(ℝ, ℝ)) :=
    Brownian.integrable_exp_mul_windowAbsMax hW s (2 * a) (2 * R)
  have hmeas : Measurable (fun B => Real.exp (a * windowPathBound R B)) :=
    Real.continuous_exp.measurable.comp (measurable_const.mul (measurable_windowPathBound R))
  refine (hAbs.add hQ).mono' hmeas.aestronglyMeasurable ?_
  filter_upwards with B
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  unfold windowPathBound
  change Real.exp (a * (|B s| + Q B)) ≤ Real.exp ((2 * a) * |B s|) + Real.exp ((2 * a) * Q B)
  rw [mul_add, Real.exp_add]
  have hsq (u : ℝ) : Real.exp ((2 * a) * u) = (Real.exp (a * u)) ^ 2 := by
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  rw [hsq, hsq]
  nlinarith [sq_nonneg (Real.exp (a * |B s|) - Real.exp (a * Q B)),
    sq_nonneg (Real.exp (a * |B s|)), sq_nonneg (Real.exp (a * Q B))]

end FPPFluctuations.Landscape.Transition
