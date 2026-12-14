module

public import FPPFluctuations.Frozen.Landscape.Defs.ContinuumCriterion
public import FPPFluctuations.Landscape.Main.Single.Markov.Adapted
public import FPPFluctuations.Frozen.Landscape.Defs.IsTwoSidedWienerVar2
import FPPFluctuations.Landscape.Main.Single.Output.Output
import FPPFluctuations.Landscape.Main.Single.TestTail.ProfileContinuity
import FPPFluctuations.Landscape.Main.Single.TestTail.Tail

/-! Common positive-time continuity and bounds for the finite-wedge test (ls:391). -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology BigOperators

namespace FPPFluctuations.Landscape.Single

open KPZDirectedLandscape

private theorem continuous_martingale_profile (K : Field) (f : FiniteWedge) :
    Continuous (fun t : Ioi (0 : ℝ≥0) =>
      evolveWedgeProfile f 0 t.1 (show 0 < (t.1 : ℝ) from t.2) K) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun p : Ioi (0 : ℝ≥0) × ℝ =>
    evolveWedge K f 0 p.1.1 (show 0 < (p.1.1 : ℝ) from p.1.2) p.2)
  unfold evolveWedge
  refine Continuous.finset_sup'_apply _ fun x _ => continuous_const.add ?_
  exact K.continuous.comp (show Continuous (fun p : Ioi (0 : ℝ≥0) × ℝ =>
    (⟨((x : ℝ), 0, p.2, (p.1.1 : ℝ)), p.1.2⟩ : R4up)) by fun_prop)

/-- A single integrable envelope on each deterministic time window, with all positive
moments and simultaneous continuity on the positive part of the window. -/
theorem exists_single_martingale_window (μ : FieldLaw) (hμ : criterion_geometry μ)
    (W : ProbabilityMeasure C(ℝ, ℝ)) (hW : isTwoSidedWienerVar2 W)
    (f : FiniteWedge) (lam mu : Ioi (0 : ℝ)) (T : ℝ≥0) (hT : 0 < T) :
    ∃ B : Field → ℝ, Measurable B ∧ (∀ K, 0 ≤ B K) ∧
      (∀ p : ℝ, 0 < p → Integrable (fun K => B K ^ p) (μ : Measure Field)) ∧
      ∀ᵐ K ∂(μ : Measure Field),
        (∀ t ≤ T, singleTestProcess W f lam mu t K ≤ ENNReal.ofReal (B K)) ∧
        ContinuousOn (fun t => (singleTestProcess W f lam mu t K).toReal) (Ioc 0 T) := by
  obtain ⟨_, _, M, b, hb, hwedge⟩ := wedgeBarrier_parabolic f
  obtain ⟨d, C, hd, hC, V, hV, hVnonneg, hmom, henv⟩ :=
    exists_single_output_envelope μ hμ b T hb hT
  let c := min b d
  have hc : 0 < c := lt_min hb hd
  let A (K : Field) := M + C * (1 + V K)
  let a := (lam : ℝ) + mu
  have ha : 0 < a := add_pos lam.property mu.property
  obtain ⟨_, D, _, hD, htail⟩ := singleTest_tail W hW lam mu c hc
  let B (K : Field) := D * Real.exp (a * A K)
  have hB (K : Field) : 0 ≤ B K := mul_nonneg hD.le (Real.exp_nonneg _)
  refine ⟨B, by unfold B A; fun_prop, hB, ?_, ?_⟩
  · intro p hp
    have h := (hmom (p * a * C) (by positivity)).const_mul
      (D ^ p * Real.exp (p * a * (M + C)))
    convert h using 1
    ext K
    rw [show B K = D * Real.exp (a * A K) from rfl, Real.mul_rpow hD.le (Real.exp_nonneg _),
      ← Real.exp_mul, mul_comm (a * A K) p]
    have heq : p * (a * A K) = p * a * (M + C) + (p * a * C) * V K := by
      unfold A
      ring
    rw [heq, Real.exp_add, ← mul_assoc]
  filter_upwards [henv] with K hK
  have hprofile (t : ℝ≥0) (ht : 0 < t) (htT : t ≤ T) (y : ℝ) :
      evolveWedge K f 0 t (show 0 < (t : ℝ) from ht) y ≤ A K - c * y ^ 2 := by
    have h := hK t ht htT (wedgeBarrier f) M hwedge y
    rw [forwardAction_wedgeBarrier K f 0 t (show 0 < (t : ℝ) from ht) y,
      EReal.coe_le_coe_iff] at h
    exact h.trans (sub_le_sub_left (mul_le_mul_of_nonneg_right (min_le_right b d) (sq_nonneg y)) _)
  have hbarrier (t : ℝ≥0) (htT : t ≤ T) (y : ℝ) :
      singleWedgeEvolution f t K y ≤ ((A K - c * y ^ 2 : ℝ) : EReal) := by
    by_cases ht : 0 < (t : ℝ)
    · rw [singleWedgeEvolution, dite_eq_left ht]
      exact EReal.coe_le_coe (hprofile t ht htT y)
    · rw [singleWedgeEvolution, dite_eq_right ht]
      refine (hwedge y).trans (EReal.coe_le_coe ?_)
      have hA : M ≤ A K := le_add_of_nonneg_right (mul_nonneg hC.le (by linarith [hVnonneg K]))
      exact sub_le_sub hA (mul_le_mul_of_nonneg_right (min_le_left b d) (sq_nonneg y))
  have hbound (t : ℝ≥0) (htT : t ≤ T) :
      singleTestProcess W f lam mu t K ≤ ENNReal.ofReal (B K) := by
    have hdiscount : ENNReal.ofReal
        (Real.exp (-(t : ℝ) * ((lam : ℝ) ^ 3 + (mu : ℝ) ^ 3) / 3)) ≤ 1 := by
      rw [← ENNReal.ofReal_one]
      apply ENNReal.ofReal_le_ofReal
      apply Real.exp_le_one_iff.mpr
      have hl : 0 < (lam : ℝ) := lam.property
      have hm : 0 < (mu : ℝ) := mu.property
      exact div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr t.2) (by positivity)) (by norm_num)
    unfold singleTestProcess
    calc
      _ ≤ 1 * singleTest W lam mu (singleWedgeEvolution f t K) :=
        mul_le_mul_left hdiscount _
      _ ≤ _ := by
        rw [one_mul]
        exact (htail (A K) _ (hbarrier t htT)).1
  refine ⟨hbound, ?_⟩
  rw [continuousOn_iff_continuous_domRestrict]
  let prof (t : Ioc (0 : ℝ≥0) T) := evolveWedgeProfile f 0 t.1
    (show 0 < (t.1 : ℝ) from t.2.1) K
  have hprof : Continuous prof :=
    (continuous_martingale_profile K f).comp
      (continuous_subtype_val.subtype_mk fun t => t.2.1)
  have htest := ContinuousOn.comp_continuous
    (continuousOn_singleTest_of_upper_parabola W hW lam mu c (A K) hc)
    hprof (fun t y => hprofile t.1 t.2.1 t.2.2 y)
  have hdisc : Continuous (fun t : Ioc (0 : ℝ≥0) T =>
      ENNReal.ofReal (Real.exp (-(t.1 : ℝ) * ((lam : ℝ) ^ 3 + (mu : ℝ) ^ 3) / 3))) := by
    exact ENNReal.continuous_ofReal.comp (by fun_prop)
  have hprocess : Continuous (fun t : Ioc (0 : ℝ≥0) T => singleTestProcess W f lam mu t K) := by
    convert hdisc.ennreal_mul htest
      (fun _ => Or.inl (ne_of_gt (ENNReal.ofReal_pos.mpr (Real.exp_pos _))))
      (fun _ => Or.inr ENNReal.ofReal_ne_top) using 1
    ext t
    rw [singleTestProcess, singleWedgeEvolution, dite_eq_left (show 0 < (t.1 : ℝ) from t.2.1)]
    rfl
  exact ContinuousOn.comp_continuous ENNReal.continuousOn_toReal hprocess
    (fun t => ne_of_lt ((hbound t.1 t.2.2).trans_lt ENNReal.ofReal_lt_top))

/-- The window envelopes give finiteness at all times and continuity on the full
positive half-line, on one event. -/
theorem ae_single_martingale_positiveTime (μ : FieldLaw) (hμ : criterion_geometry μ)
    (W : ProbabilityMeasure C(ℝ, ℝ)) (hW : isTwoSidedWienerVar2 W)
    (f : FiniteWedge) (lam mu : Ioi (0 : ℝ)) :
    ∀ᵐ K ∂(μ : Measure Field),
      (∀ t, singleTestProcess W f lam mu t K ≠ ⊤) ∧
      ContinuousOn (fun t => (singleTestProcess W f lam mu t K).toReal) (Ioi 0) := by
  have hw (n : ℕ) := exists_single_martingale_window μ hμ W hW f lam mu
    (n + 1) (by positivity)
  choose B _ _ _ hwindow using hw
  filter_upwards [ae_all_iff.mpr hwindow] with K hK
  refine ⟨fun t => ?_, fun t ht => ?_⟩
  · obtain ⟨n, hn⟩ := exists_nat_gt t
    exact ne_of_lt (((hK n).1 t (hn.le.trans (le_add_of_nonneg_right zero_le_one))).trans_lt
      ENNReal.ofReal_lt_top)
  · obtain ⟨n, hn⟩ := exists_nat_gt t
    have hlt : t < (n : ℝ≥0) + 1 := hn.trans_le (le_add_of_nonneg_right zero_le_one)
    exact (((hK n).2 t ⟨ht, hlt.le⟩).continuousAt
      (mem_of_superset (isOpen_Ioo.mem_nhds ⟨ht, hlt⟩)
        (fun _ hx => ⟨hx.1, hx.2.le⟩))).continuousWithinAt

end FPPFluctuations.Landscape.Single
