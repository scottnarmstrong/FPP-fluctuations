module

public import FPPFluctuations.Landscape.Main.Transition.Extend.ProfileSeries
public import KPZDirectedLandscape.KPZFixedPoint.Graph.ProfileInfimum
public import KPZDirectedLandscape.Frozen.Defs.ScatterContour
import FPPFluctuations.Landscape.Main.Transition.Tail.CellEstimate
import FPPFluctuations.Landscape.Main.Transition.Tail.WindowAndWedge
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Instances.Rat

/-! Graph exhaustion, uniform bounds, and joint measurability for the extension
in landscape.tex lines 632–663. -/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace FPPFluctuations.Landscape.Transition

open KPZDirectedLandscape

private theorem gridBarrierTransform_graphWedge (h : C(ℝ, ℝ)) (S : Finset ℝ) (hne : S.Nonempty)
    (lam mu : RightHalfPlane) :
    gridBarrierTransform h S lam mu = wedgeTransform (KPZFixedPoint.graphWedge h S hne) lam mu := by
  rw [gridBarrierTransform, dite_eq_left hne]
  rfl

private theorem eventually_tailGridAt_eq_self (S : Finset ℝ) :
    ∀ᶠ n in atTop, tailGridAt S n = S := by
  obtain ⟨N, hN⟩ := exists_nat_ge (∑ x ∈ S, |x|)
  filter_upwards [eventually_ge_atTop N] with n hn
  apply Finset.filter_eq_self.mpr
  intro x hx
  exact abs_le.mp ((Finset.single_le_sum (f := fun x => |x|) (fun _ _ => abs_nonneg _) hx).trans
    (hN.trans (Nat.cast_le.mpr hn)))

private theorem profile_grid_tail_bound {M c : ℝ} (hc : 0 < c) (h : C(ℝ, ℝ))
    (hh : ∀ x, h x ≤ M - c * x ^ 2) (lam mu : RightHalfPlane) :
    ∃ E : ℕ → ℝ, Summable E ∧
      ∀ (S : Finset ℝ) (R : ℕ),
        ‖gridBarrierTransform h S lam mu - gridBarrierTransform h (tailGridAt S R) lam mu‖ ≤
          ∑' j, E (j + R) := by
  obtain ⟨A, d, B, hA, hd, _, hcell⟩ := norm_gridBarrierTransform_add_cell_le_compact (M := M)
    hc {lam} {mu} isCompact_singleton isCompact_singleton
  let E (n : ℕ) := 2 * A * Real.exp (-d * (n : ℝ) ^ 2 + B * ((n : ℝ) + 1))
  have hE : Summable E := summable_tail_cellMajorant _ d B (by positivity) hd
  refine ⟨E, hE, fun S R => ?_⟩
  let G (n : ℕ) := gridBarrierTransform h (tailGridAt S n) lam mu
  have hinc (n : ℕ) : ‖G (n + 1) - G n‖ ≤ E n := by
    refine (norm_tailGridAt_succ_sub_le h S lam mu n _ (fun I J left hi hj =>
      hcell h hh n (Nat.cast_nonneg _) I J left hi hj lam (mem_singleton _) mu (mem_singleton _))).trans_eq ?_
    unfold E
    ring
  have hshift : Summable (fun j => E (j + R)) := (summable_nat_add_iff R).mpr hE
  let D (j : ℕ) := G (j + 1 + R) - G (j + R)
  have hD (j : ℕ) : ‖D j‖ ≤ E (j + R) := by
    simpa only [D, Nat.add_right_comm j 1 R] using hinc (j + R)
  have hs : Summable D := hshift.of_norm_bounded hD
  have heq : ∑' j, D j = gridBarrierTransform h S lam mu - G R := by
    refine tendsto_nhds_unique hs.hasSum.tendsto_sum_nat ?_
    have ht : Tendsto (fun n => G (n + R)) atTop (𝓝 (gridBarrierTransform h S lam mu)) := by
      have hG : Tendsto G atTop (𝓝 (gridBarrierTransform h S lam mu)) :=
        tendsto_const_nhds.congr' ((eventually_tailGridAt_eq_self S).mono fun n hn => by
          change gridBarrierTransform h S lam mu = gridBarrierTransform h (tailGridAt S n) lam mu
          rw [hn])
      exact (tendsto_add_atTop_iff_nat R).mpr hG
    refine (ht.sub_const (G R)).congr fun n => ?_
    change G (n + R) - G R = ∑ j ∈ Finset.range n, (G (j + 1 + R) - G (j + R))
    rw [Finset.sum_range_sub (fun j => G (j + R)), zero_add]
  rw [← heq]
  exact tsum_of_norm_bounded hshift.hasSum hD

private theorem tendsto_profile_grid_tail (E : ℕ → ℝ) (hE : Summable E) :
    Tendsto (fun R : ℕ => ∑' j, E (j + R)) atTop (𝓝 0) := by
  have ht := tendsto_const_nhds (x := ∑' j, E j) |>.sub hE.hasSum.tendsto_sum_nat
  rw [sub_self] at ht
  refine ht.congr fun R => ?_
  exact sub_eq_of_eq_add (by rw [add_comm]; exact (hE.sum_add_tsum_nat_add R).symm)

private theorem closure_profile_tailGridAt (S : ℕ → Finset ℝ)
    (hd : Dense (⋃ n, (S n : Set ℝ))) {R : ℕ} (hR : 0 < R) :
    closure (⋃ n, (tailGridAt (S n) R : Set ℝ)) = Icc (-(R : ℝ)) R := by
  apply le_antisymm
  · exact closure_minimal (iUnion_subset fun _ _ hx => (Finset.mem_filter.mp hx).2) isClosed_Icc
  have hr : -(R : ℝ) < R := by
    have : (0 : ℝ) < R := by exact_mod_cast hR
    linarith
  rw [← closure_Ioo hr.ne]
  apply closure_minimal _ isClosed_closure
  intro x hx
  refine mem_closure_iff.mpr fun U hU hxu => ?_
  have hne : (U ∩ Ioo (-(R : ℝ)) R).Nonempty := ⟨x, hxu, hx⟩
  obtain ⟨y, hy, hyS⟩ := hd.inter_open_nonempty (U ∩ Ioo (-(R : ℝ)) R)
    (hU.inter isOpen_Ioo) hne
  obtain ⟨n, hn⟩ := mem_iUnion.mp hyS
  exact ⟨y, hy.1, mem_iUnion.mpr ⟨n, Finset.mem_filter.mpr ⟨hn, Ioo_subset_Icc_self hy.2⟩⟩⟩

private theorem tendsto_profile_grid_window (h : C(ℝ, ℝ)) (S : ℕ → Finset ℝ)
    (hm : Monotone S) (hd : Dense (⋃ n, (S n : Set ℝ))) {R : ℕ} (hR : 0 < R)
    (lam mu : RightHalfPlane) :
    Tendsto (fun n => gridBarrierTransform h (tailGridAt (S n) R) lam mu) atTop
      (𝓝 (windowTransform h R lam mu)) := by
  let T (n : ℕ) := tailGridAt (S n) R
  have hT : Monotone T := fun _ _ hij => Finset.filter_subset_filter _ (hm hij)
  have hcl : closure (⋃ n, (T n : Set ℝ)) = Icc (-(R : ℝ)) R := closure_profile_tailGridAt S hd hR
  obtain ⟨x, hx⟩ : (⋃ n, (T n : Set ℝ)).Nonempty := by
    apply Set.Nonempty.of_closure
    rw [hcl]
    exact ⟨0, neg_nonpos.mpr (Nat.cast_nonneg _), Nat.cast_nonneg _⟩
  obtain ⟨N, hN⟩ := mem_iUnion.mp hx
  have hne (n : ℕ) : (T (n + N)).Nonempty := ⟨x, hT (Nat.le_add_left N n) hN⟩
  have hcl' : closure (⋃ n, (T (n + N) : Set ℝ)) = Icc (-(R : ℝ)) R := by
    rw [← hcl]
    congr 1
    apply le_antisymm
    · exact iUnion_subset fun n => subset_iUnion (fun k => (T k : Set ℝ)) (n + N)
    · exact iUnion_subset fun n => (show (T n : Set ℝ) ⊆ T (n + N) from
        hT (Nat.le_add_right n N)).trans (subset_iUnion (fun k => (T (k + N) : Set ℝ)) n)
  apply (tendsto_add_atTop_iff_nat N).mp
  have hw := tendsto_windowWedge_windowTransform h (R : ℝ≥0) (fun n => T (n + N)) hne
    (fun _ _ hij => hT (Nat.add_le_add_right hij N)) (by simpa only [NNReal.coe_natCast] using hcl')
    lam mu
  exact hw.congr fun n => (gridBarrierTransform_graphWedge h _ (hne n) lam mu).symm

/-- Dense finite graph restrictions converge at all complex tilts (ls:663). -/
theorem tendsto_graphWedge_profileTransform (h : ParabolicBarrier)
    (S : ℕ → Finset ℝ) (hS : ∀ n, (S n).Nonempty) (hm : Monotone S)
    (hd : Dense (⋃ n, (S n : Set ℝ))) (lam mu : RightHalfPlane) :
    Tendsto (fun n => wedgeTransform (KPZFixedPoint.graphWedge h.val (S n) (hS n)) lam mu)
      atTop (𝓝 (profileTransform h lam mu)) := by
  obtain ⟨M, c, hc, hh⟩ := h.property
  obtain ⟨E, hE, htail⟩ := profile_grid_tail_bound hc h.val hh lam mu
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have hε' : 0 < ε / 3 := by positivity
  have ht := (tendsto_profile_grid_tail E hE).eventually (gt_mem_nhds hε')
  have hp := Metric.tendsto_nhds.mp (tendsto_windowTransform_profileTransform h lam mu) _ hε'
  obtain ⟨R, hR, htr, hpr⟩ := ((eventually_gt_atTop 0).and (ht.and hp)).exists
  have hw := Metric.tendsto_nhds.mp (tendsto_profile_grid_window h.val S hm hd hR lam mu) _ hε'
  filter_upwards [hw] with n hn
  rw [← gridBarrierTransform_graphWedge]
  have h₁ := (htail (S n) R).trans_lt htr
  have h₂ := dist_triangle (gridBarrierTransform h.val (S n) lam mu)
    (gridBarrierTransform h.val (tailGridAt (S n) R) lam mu) (profileTransform h lam mu)
  have h₃ := dist_triangle (gridBarrierTransform h.val (tailGridAt (S n) R) lam mu)
    (windowTransform h.val R lam mu) (profileTransform h lam mu)
  simp only [dist_eq_norm] at h₂ h₃ hn hpr ⊢
  linarith only [h₁, h₂, h₃, hn, hpr]

/-- A fixed enumeration of the rational sites, with the origin present at every level. -/
@[expose] noncomputable def profileRationalGrid (n : ℕ) : Finset ℝ := by
  classical
  exact insert 0 ((Finset.range n).image fun j => (((Encodable.decode j).getD (0 : ℚ) : ℚ) : ℝ))

theorem profileRationalGrid_nonempty (n : ℕ) : (profileRationalGrid n).Nonempty :=
  Finset.insert_nonempty _ _

theorem profileRationalGrid_monotone : Monotone profileRationalGrid := by
  intro i j hij
  exact Finset.insert_subset_insert _ (Finset.image_subset_image (Finset.range_mono hij))

theorem profileRationalGrid_dense : Dense (⋃ n, (profileRationalGrid n : Set ℝ)) := by
  apply Rat.denseRange_cast.mono
  rintro _ ⟨q, rfl⟩
  obtain ⟨j, hj⟩ := Encodable.surjective_decode_getD ℚ 0 q
  exact mem_iUnion.mpr ⟨j + 1, Finset.mem_insert_of_mem
    (Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr (Nat.lt_succ_self j), congrArg Rat.cast hj⟩)⟩

theorem profileTransform_analytic_and_bound (c : ℝ) (hc : 0 < c) :
    (∀ (h : ParabolicBarrier) (lam mu : RightHalfPlane),
      halfPlaneHolomorphic (fun z => profileTransform h z mu) ∧
      halfPlaneHolomorphic (profileTransform h lam)) ∧
    (∀ (M : ℝ) (L U : Set RightHalfPlane), IsCompact L → IsCompact U →
      ∃ K : ℝ, ∀ (h : ParabolicBarrier), (∀ x, h.val x ≤ M - c * x ^ 2) →
        ∀ lam ∈ L, ∀ mu ∈ U, ‖profileTransform h lam mu‖ ≤ K) ∧
    ∃ Cb C : ℝ, 0 < Cb ∧ 0 < C ∧
      ∀ (M : ℝ) (h : ParabolicBarrier), (∀ x, h.val x ≤ M - c * x ^ 2) →
      ∀ u v : ℝ,
        let a := (scatterContour u).val.re + (scatterContour v).val.re
        ‖profileTransform h (scatterContour u) (scatterContour v)‖ ≤
          Cb * Real.exp (a * M + C * a ^ 2) := by
  obtain ⟨_, hcompact, Cb, C, hCb, hC, hcontour⟩ := wedgeTransform_analytic_and_bound c hc
  let W (h : ParabolicBarrier) (n : ℕ) :=
    KPZFixedPoint.graphWedge h.val (profileRationalGrid n) (profileRationalGrid_nonempty n)
  have hW (h : ParabolicBarrier) (lam mu : RightHalfPlane) :
      Tendsto (fun n => wedgeTransform (W h n) lam mu) atTop (𝓝 (profileTransform h lam mu)) :=
    tendsto_graphWedge_profileTransform h _ profileRationalGrid_nonempty profileRationalGrid_monotone
      profileRationalGrid_dense lam mu
  have hb (h : ParabolicBarrier) {M : ℝ} (hh : ∀ x, h.val x ≤ M - c * x ^ 2) (n : ℕ) :
      barrier_below_parabola (.inl (W h n)) M c := fun x => hh x
  refine ⟨profileTransform_halfPlaneHolomorphic, ?_, Cb, C, hCb, hC, ?_⟩
  · intro M L U hL hU
    obtain ⟨K, hK⟩ := hcompact M L U hL hU
    exact ⟨K, fun h hh lam hlam mu hmu =>
      le_of_tendsto (hW h lam mu).norm (Eventually.of_forall fun n => hK _ (hb h hh n) lam hlam mu hmu)⟩
  · intro M h hh u v
    exact le_of_tendsto (hW h (scatterContour u) (scatterContour v)).norm
      (Eventually.of_forall fun n => hcontour M _ (hb h hh n) u v)

private theorem measurable_profile_grid_maximum (S : Finset ℝ) (hne : S.Nonempty) :
    Measurable (fun p : C(ℝ, ℝ) × C(ℝ, ℝ) => windowGridMaximum p.1 S hne p.2) := by
  let : Nonempty S := hne.to_subtype
  have heq (p : C(ℝ, ℝ) × C(ℝ, ℝ)) :
      windowGridMaximum p.1 S hne p.2 = ⨆ x : S, p.1 x - p.2 x := by
    have hh := isGreatest_windowGridMaximum p.1 S hne p.2
    have hr : (fun x => p.1 x - p.2 x) '' (S : Set ℝ) =
        range (fun x : S => p.1 x - p.2 x) := by
      ext y
      simp only [mem_image, mem_range, Finset.mem_coe, Subtype.exists]
      exact exists_congr fun _ =>
        ⟨fun ⟨hx, hy⟩ => ⟨hx, hy⟩, fun ⟨hx, hy⟩ => ⟨hx, hy⟩⟩
    rw [hr] at hh
    exact hh.isLUB.ciSup_eq.symm
  simp_rw [heq]
  exact Measurable.iSup fun x => ((ContinuousMap.measurable_eval (x : ℝ)).comp measurable_fst).sub
    ((ContinuousMap.measurable_eval (x : ℝ)).comp measurable_snd)

private abbrev ProfileTransformInput := ParabolicBarrier × RightHalfPlane × RightHalfPlane

private theorem measurable_profile_first_tilt :
    Measurable (fun p : ProfileTransformInput => (p.2.1 : ℂ)) :=
  measurable_subtype_coe.comp (measurable_fst.comp measurable_snd)

private theorem measurable_profile_second_tilt :
    Measurable (fun p : ProfileTransformInput => (p.2.2 : ℂ)) :=
  measurable_subtype_coe.comp (measurable_snd.comp measurable_snd)

private theorem continuous_profile_window_exp (r : ℝ) :
    Continuous (fun p : ℂ × ℂ × ℝ × ℝ × ℝ =>
      windowExp r p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2) := by
  unfold windowExp
  fun_prop

private theorem measurable_profile_grid_weight (S : Finset ℝ) (hne : S.Nonempty) (r : ℝ) :
    Measurable (fun p : ProfileTransformInput × C(ℝ, ℝ) =>
      windowExp r p.1.2.1 p.1.2.2 (p.2 (-r)) (p.2 r) (windowGridMaximum p.1.1.val S hne p.2)) := by
  let P := ProfileTransformInput × C(ℝ, ℝ)
  have hH : Measurable (fun p : P => p.1.1.val) :=
    measurable_subtype_coe.comp (measurable_fst.comp measurable_fst)
  have hpair : Measurable (fun p : P => (p.1.1.val, p.2)) :=
    hH.prodMk (measurable_snd : Measurable (Prod.snd : P → C(ℝ, ℝ)))
  have hq := (measurable_profile_grid_maximum S hne).comp hpair
  change Measurable (fun p : P => windowGridMaximum p.1.1.val S hne p.2) at hq
  have hl : Measurable (fun p : P => (p.1.2.1 : ℂ)) :=
    measurable_profile_first_tilt.comp measurable_fst
  have hm : Measurable (fun p : P => (p.1.2.2 : ℂ)) :=
    measurable_profile_second_tilt.comp measurable_fst
  have hB (x : ℝ) : Measurable (fun p : P => p.2 x) :=
    (ContinuousMap.measurable_eval x).comp measurable_snd
  have htuple := hl.prodMk (hm.prodMk ((hB (-r)).prodMk ((hB r).prodMk hq)))
  exact (continuous_profile_window_exp r).measurable.comp htuple

private theorem measurable_profile_graph_wedge (S : Finset ℝ) (hne : S.Nonempty) :
    Measurable (fun p : ProfileTransformInput =>
      wedgeTransform (KPZFixedPoint.graphWedge p.1.val S hne) p.2.1 p.2.2) := by
  let r := wedgeRadius (KPZFixedPoint.graphWedge (ContinuousMap.const ℝ (0 : ℝ)) S hne)
  let W := (Brownian.brownianLaw 2 0 : Measure C(ℝ, ℝ))
  have hInt : Measurable (fun p : ProfileTransformInput => ∫ B : C(ℝ, ℝ),
      windowExp r p.2.1 p.2.2 (B (-r)) (B r) (windowGridMaximum p.1.val S hne B) ∂W) :=
    ((measurable_profile_grid_weight S hne r).stronglyMeasurable.integral_prod_right' (ν := W)).measurable
  have hprod := (measurable_profile_first_tilt.add measurable_profile_second_tilt).inv.mul hInt
  convert hprod using 1
  funext p
  exact wedgeTransform_eq_windowGridWeight
    (KPZFixedPoint.graphWedge p.1.val S hne) p.1.val (fun _ => rfl) p.2.1 p.2.2

/-- Joint measurability follows from the same fixed rational exhaustion for every profile. -/
theorem measurable_profileTransform :
    Measurable (fun p : ParabolicBarrier × RightHalfPlane × RightHalfPlane =>
      profileTransform p.1 p.2.1 p.2.2) := by
  refine measurable_of_tendsto_metrizable
    (fun n => measurable_profile_graph_wedge (profileRationalGrid n) (profileRationalGrid_nonempty n))
    (tendsto_pi_nhds.mpr fun p => ?_)
  exact tendsto_graphWedge_profileTransform p.1 _ profileRationalGrid_nonempty
    profileRationalGrid_monotone profileRationalGrid_dense p.2.1 p.2.2

end FPPFluctuations.Landscape.Transition
