module

public import FPPFluctuations.Landscape.Main.Single.Grid.Defs
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Order.MonotoneConvergence

/-! Initial segments of a deterministic dense sequence approximate the clipped compact
height change in every finite positive exponent (ls:295). -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology BigOperators

namespace FPPFluctuations.Landscape.Single

open KPZDirectedLandscape

/-- The window readout to which the clipped finite-grid readouts converge. -/
noncomputable def singleClippedWindow (R x r t : ℝ) (ht : 0 < t)
    (w : BrownianField) : ℝ :=
  max (-R ^ 2) (min (R ^ 2) (heightChange t ht (Icc (x - r) (x + r)) 0 x w).toReal)

theorem measurable_singleClippedWindow (R x r t : ℝ) (ht : 0 < t) :
    Measurable (singleClippedWindow R x r t ht) :=
  measurable_const.max (measurable_const.min
    (measurable_heightChange t ht (Icc (x - r) (x + r)) 0 x).ereal_toReal)

private theorem tendsto_single_grid (R x r t : ℝ) (ht : 0 < t)
    (zs : ℕ → Icc (x - r) (x + r)) (hdense : DenseRange zs) (w : BrownianField) :
    Tendsto (fun n : ℕ => singleClippedGridMaximum R x
        (fun j : Fin (n + 1) => (zs j : ℝ)) t ht w)
      atTop (𝓝 (singleClippedWindow R x r t ht w)) := by
  let S := Icc (x - r) (x + r)
  let obj (z : ℝ) := fieldAt w.1 0 t ht x z - w.2 z + w.2 x
  let grid (n : ℕ) := Finset.univ.sup' Finset.univ_nonempty
    (fun j : Fin (n + 1) => obj (zs j))
  have hobj : Continuous obj := by
    have htuple : Continuous (fun z : ℝ => (x, (0 : ℝ), z, t)) := by fun_prop
    exact ((w.1.continuous.comp (htuple.subtype_mk fun _ => ht)).sub
      w.2.continuous).add continuous_const
  have hS : S.Nonempty := ⟨zs 0, (zs 0).property⟩
  obtain ⟨m, hm, hmax⟩ := isCompact_Icc.exists_isMaxOn hS hobj.continuousOn
  have hheight : heightChange t ht S 0 x w = (obj m : EReal) := by
    simp only [heightChange, zero_mul, sub_zero]
    exact le_antisymm (iSup_le fun z : S => EReal.coe_le_coe (hmax z.property))
      (le_iSup (fun z : S => (obj z : EReal)) ⟨m, hm⟩)
  have hmono : Monotone grid := by
    intro n k hnk
    refine (Finset.sup'_le_iff _ _).mpr fun j _ => ?_
    exact Finset.le_sup' (fun j : Fin (k + 1) => obj (zs j))
      (Finset.mem_univ (Fin.castLE (Nat.succ_le_succ hnk) j))
  have hbdd : BddAbove (range grid) :=
    ⟨obj m, fun _ ⟨n, hn⟩ => hn ▸ (Finset.sup'_le_iff _ _).mpr (fun j _ => hmax (zs j).property)⟩
  have hsup : (⨆ n, grid n) = obj m := by
    apply le_antisymm
    · exact ciSup_le fun n => (Finset.sup'_le_iff _ _).mpr fun j _ => hmax (zs j).property
    · have hclosed : IsClosed {z : S | obj z ≤ ⨆ n, grid n} :=
        isClosed_le (hobj.comp continuous_subtype_val) continuous_const
      have hle (z : S) : obj z ≤ ⨆ n, grid n := hdense.induction_on z hclosed fun n => by
        exact (Finset.le_sup' (fun j : Fin (n + 1) => obj (zs j))
          (Finset.mem_univ (Fin.last n))).trans (le_ciSup hbdd n)
      exact hle ⟨m, hm⟩
  have hlim := tendsto_atTop_ciSup hmono hbdd
  rw [hsup] at hlim
  have hclip : Continuous (fun u : ℝ => max (-R ^ 2) (min (R ^ 2) u)) :=
    continuous_const.max (continuous_const.min continuous_id)
  simpa only [Function.comp_def, singleClippedGridMaximum, singleClippedWindow,
    ← show S = Icc (x - r) (x + r) from rfl, hheight, EReal.toReal_coe, grid, obj] using
    (hclip.tendsto (obj m)).comp hlim

theorem single_grid_eLpNorm_eq_integral {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {f : α → ℝ} (hf : Measurable f) {q : ℝ} (hq : 0 < q)
    (hint : Integrable (fun w => |f w| ^ q) ν) :
    eLpNorm f (ENNReal.ofReal q) ν =
      (ENNReal.ofReal (∫ w, |f w| ^ q ∂ν)) ^ (1 / q) := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_ne_zero_iff.mpr hq)
    ENNReal.ofReal_ne_top hf.aestronglyMeasurable, ENNReal.toReal_ofReal hq.le]
  simp_rw [Real.enorm_eq_ofReal_abs,
    ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hq.le]
  rw [ofReal_integral_eq_lintegral_ofReal hint
    (ae_of_all _ fun w => Real.rpow_nonneg (abs_nonneg (f w)) q)]

theorem exists_single_grid_window_approx (ν : Measure BrownianField) [IsFiniteMeasure ν]
    (R x r t : ℝ) (hr : 0 ≤ r) (ht : 0 < t) {q ε : ℝ} (hq : 0 < q) (hε : 0 < ε) :
    ∃ (n : ℕ) (z : Fin (n + 1) → ℝ),
      (∀ j, z j ∈ Icc (x - r) (x + r)) ∧
      eLpNorm (fun w => singleClippedGridMaximum R x z t ht w -
        singleClippedWindow R x r t ht w) (ENNReal.ofReal q) ν ≤ ENNReal.ofReal ε := by
  let S := Icc (x - r) (x + r)
  let : Nonempty S := ⟨⟨x, ⟨sub_le_self x hr, le_add_of_nonneg_right hr⟩⟩⟩
  obtain ⟨zs, hzs⟩ := TopologicalSpace.exists_dense_seq S
  let F (n : ℕ) (w : BrownianField) :=
    singleClippedGridMaximum R x (fun j : Fin (n + 1) => (zs j : ℝ)) t ht w -
      singleClippedWindow R x r t ht w
  have hmeas (n : ℕ) : Measurable (F n) :=
    (measurable_singleClippedGridMaximum R x _ t ht).sub
      (measurable_singleClippedWindow R x r t ht)
  let G (n : ℕ) (w : BrownianField) := |F n w| ^ q
  have hG (n : ℕ) : Measurable (G n) := ((continuous_abs.rpow_const (fun _ => Or.inr hq.le)).measurable).comp (hmeas n)
  have hdom (n : ℕ) (w : BrownianField) : ‖G n w‖ ≤ (R ^ 2 + R ^ 2) ^ q := by
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
    apply Real.rpow_le_rpow (abs_nonneg _) _ hq.le
    exact (abs_sub _ _).trans (add_le_add (abs_single_grid_clip_le R _)
      (abs_single_grid_clip_le R _))
  have hconst : Integrable (fun _ : BrownianField => (R ^ 2 + R ^ 2) ^ q) ν :=
    integrable_const _
  have hlim : Tendsto (fun n => ∫ w, G n w ∂ν) atTop (𝓝 0) := by
    have hpoint (w : BrownianField) : Tendsto (fun n => G n w) atTop (𝓝 (0 : ℝ)) := by
      have hF := (tendsto_single_grid R x r t ht zs hzs w).sub_const
        (singleClippedWindow R x r t ht w)
      simpa only [G, F, sub_self, abs_zero, Real.zero_rpow hq.ne'] using
        hF.abs.rpow_const (Or.inr hq.le)
    simpa only [integral_zero] using
      (tendsto_integral_filter_of_dominated_convergence
        (μ := ν) (f := fun _ => 0) (fun _ => (R ^ 2 + R ^ 2) ^ q)
        (Eventually.of_forall fun n => (hG n).aestronglyMeasurable)
        (Eventually.of_forall fun n => ae_of_all _ (hdom n)) hconst (ae_of_all _ hpoint))
  obtain ⟨n, hn⟩ := (hlim.eventually (gt_mem_nhds (Real.rpow_pos_of_pos hε q))).exists
  refine ⟨n, fun j => zs j, fun j => (zs j).property, ?_⟩
  change eLpNorm (F n) _ _ ≤ _
  rw [single_grid_eLpNorm_eq_integral (hmeas n) hq
    (hconst.mono' (hG n).aestronglyMeasurable (ae_of_all _ (hdom n)))]
  calc
    _ ≤ (ENNReal.ofReal (ε ^ q)) ^ (1 / q) :=
      ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hn.le) (by positivity)
    _ = ENNReal.ofReal ε := by
      rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hε.le _) (by positivity),
        ← Real.rpow_mul hε.le, mul_one_div_cancel hq.ne', Real.rpow_one]

end FPPFluctuations.Landscape.Single

end
