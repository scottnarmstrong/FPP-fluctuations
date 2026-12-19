module

public import FPPFluctuations.Landscape.AiryRow.RowIdentity
public import FPPFluctuations.Frozen.Landscape.Defs.LatticeLaw
public import KPZDirectedLandscape.Frozen.Defs.FieldAt
public import KPZDirectedLandscape.Frozen.Defs.IsDLLaw
public import Mathlib.Algebra.Order.Round
import FPPFluctuations.Landscape.AiryRow.WeakLimit
import FPPFluctuations.Landscape.Main.Lattice.Compose.Grid
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Topology.UniformSpace.CompactConvergence

/-! Transfer of the field-row limit to the centred lattice row and to its value at the site
nearest the characteristic line, and the narrow-wedge distribution function of the limit
(landscape.tex lines 134–146 and 225–229). -/

public section

namespace FPPFluctuations.Landscape.AiryRow

open MeasureTheory Filter Set CurvatureVariance FPPLattice KPZDirectedLandscape
open FPPFluctuations.Landscape.Lattice
open scoped Topology

private theorem continuous_row : Continuous (fieldRow 0 1 zero_lt_one 0) :=
  ContinuousMap.continuous_precomp _

/-- If the field rows converge and the centering converges to `-y²`, the centred rows converge. -/
theorem airyRow_tendsto_of_fieldRow (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (g : SmoothSlopeCost) (θ : ℕ+ → Slope) (U : ℕ+ → LatticeUnits) (μ : FieldLaw)
    (hrow : Tendsto (fun n => (latticeLaw P n g (θ n) (U n)).map (fieldRow 0 1 zero_lt_one 0))
      atTop (𝓝 (μ.map (fieldRow 0 1 zero_lt_one 0))))
    (hcenter : Tendsto (fun n => airyRowCentering n g (θ n) (U n)) atTop
      (𝓝 (⟨fun y => -y ^ 2, by fun_prop⟩ : C(ℝ, ℝ)))) :
    Tendsto (fun n => ProbabilityMeasure.map (⟨P, inferInstance⟩ : ProbabilityMeasure (Config 1))
        (latticeAiryRow n g.1 (θ n) (U n))) atTop
      (𝓝 (μ.map (fun K => -(fieldRow 0 1 zero_lt_one 0 K +
        (⟨fun y => y ^ 2, by fun_prop⟩ : C(ℝ, ℝ)))))) := by
  let G : C(ℝ, ℝ) × C(ℝ, ℝ) → C(ℝ, ℝ) := fun p => -p.1 + p.2
  have hG : Continuous G := by dsimp only [G]; fun_prop
  have hGd (d : C(ℝ, ℝ)) : Measurable (fun f : C(ℝ, ℝ) => G (f, d)) :=
    (hG.comp (continuous_id.prodMk continuous_const)).measurable
  have hR := continuous_row.measurable
  have h := airyRow_tendsto_map_param hrow hcenter hG
  have hlaw (n : ℕ+) :
      ((latticeLaw P n g (θ n) (U n)).map (fieldRow 0 1 zero_lt_one 0)).map
          (fun f => G (f, airyRowCentering n g (θ n) (U n))) =
        ProbabilityMeasure.map (⟨P, inferInstance⟩ : ProbabilityMeasure (Config 1))
          (latticeAiryRow n g.1 (θ n) (U n)) := by
    apply ProbabilityMeasure.toMeasure_injective
    change ((P.map (latticeField n g (θ n) (U n))).map _).map _ = P.map _
    rw [Measure.map_map hR (km4_compose_measurable_field n g (θ n) (U n)),
      Measure.map_map (hGd _) (hR.comp (km4_compose_measurable_field n g (θ n) (U n)))]
    congr 1
    funext w
    exact (airyRow_eq_neg_fieldRow_add n g (θ n) (U n) w).symm
  have hlim : (μ.map (fieldRow 0 1 zero_lt_one 0)).map
        (fun f => G (f, ⟨fun y => -y ^ 2, by fun_prop⟩)) =
      μ.map (fun K => -(fieldRow 0 1 zero_lt_one 0 K +
        (⟨fun y => y ^ 2, by fun_prop⟩ : C(ℝ, ℝ)))) := by
    apply ProbabilityMeasure.toMeasure_injective
    change ((μ : Measure Field).map _).map _ = (μ : Measure Field).map _
    rw [Measure.map_map (hGd _) hR]
    congr 1
    funext K
    ext y
    change -(fieldRow 0 1 zero_lt_one 0 K y) + -y ^ 2 =
      -(fieldRow 0 1 zero_lt_one 0 K y + y ^ 2)
    ring
  simp_rw [hlaw] at h
  rwa [hlim] at h

/-- The centred row at the rounded characteristic site is the normalized centred passage time. -/
private theorem row_at_round (n : ℕ+) (g : PtNorm 1) (θ : Slope) (U : LatticeUnits)
    (w : Config 1) :
    latticeAiryRow n g θ U w (((round ((θ : ℝ) * (n : ℕ)) : ℝ) - θ * (n : ℕ)) /
        (U.transverse * ((n : ℕ) : ℝ) ^ ((2 : ℝ) / 3))) =
      ((passageTime w 0 (vtx (n : ℕ) (round ((θ : ℝ) * (n : ℕ)))) : ℝ) -
        g.1 (point (vtx (n : ℕ) (round ((θ : ℝ) * (n : ℕ)))))) /
          (U.height * ((n : ℕ) : ℝ) ^ ((1 : ℝ) / 3)) := by
  have hn : 0 < ((n : ℕ) : ℝ) := by exact_mod_cast n.pos
  have ha : U.transverse * ((n : ℕ) : ℝ) ^ ((2 : ℝ) / 3) ≠ 0 :=
    (mul_pos U.transverse_pos (Real.rpow_pos_of_pos hn _)).ne'
  exact airyRow_gridInterp_node _ (by rw [mul_div_cancel₀ _ ha, add_sub_cancel])

/-- Convergence of the centred rows gives the one-point limit at the nearest lattice site. -/
theorem airyRow_point_tendsto_of_row (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (g : SmoothSlopeCost) (θ : ℕ+ → Slope) (U : ℕ+ → LatticeUnits) {c : ℝ} (hc : 0 < c)
    (hU : ∀ n, c ≤ (U n).transverse) (μ : FieldLaw)
    (hrow : Tendsto (fun n => ProbabilityMeasure.map
        (⟨P, inferInstance⟩ : ProbabilityMeasure (Config 1))
        (latticeAiryRow n g.1 (θ n) (U n))) atTop
      (𝓝 (μ.map (fun K => -(fieldRow 0 1 zero_lt_one 0 K +
        (⟨fun y => y ^ 2, by fun_prop⟩ : C(ℝ, ℝ))))))) :
    Tendsto (fun n : ℕ+ => ProbabilityMeasure.map
        (⟨P, inferInstance⟩ : ProbabilityMeasure (Config 1))
        (fun w => ((passageTime w 0 (vtx (n : ℕ) (round ((θ n : ℝ) * (n : ℕ)))) : ℝ) -
          g.1.1 (point (vtx (n : ℕ) (round ((θ n : ℝ) * (n : ℕ)))))) /
            ((U n).height * ((n : ℕ) : ℝ) ^ ((1 : ℝ) / 3)))) atTop
      (𝓝 ((μ.map (fieldAt · 0 1 zero_lt_one 0 0)).map (fun x => -x))) := by
  let d : ℕ+ → ℝ := fun n => ((round ((θ n : ℝ) * (n : ℕ)) : ℝ) - θ n * (n : ℕ)) /
    ((U n).transverse * ((n : ℕ) : ℝ) ^ ((2 : ℝ) / 3))
  have hscale : Tendsto (fun n : ℕ+ => c * ((n : ℕ) : ℝ) ^ ((2 : ℝ) / 3)) atTop atTop :=
    ((tendsto_rpow_atTop (by norm_num : 0 < (2 : ℝ) / 3)).comp
      (tendsto_natCast_atTop_atTop.comp tendsto_PNat_val_atTop_atTop)).const_mul_atTop hc
  have hd : Tendsto d atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun n => ?_) (hscale.const_div_atTop (1 / 2))
    have hn : 0 < ((n : ℕ) : ℝ) ^ ((2 : ℝ) / 3) :=
      Real.rpow_pos_of_pos (by exact_mod_cast n.pos) _
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (mul_pos (U n).transverse_pos hn), abs_sub_comm]
    exact div_le_div₀ (by norm_num) (abs_sub_round _) (mul_pos hc hn)
      (mul_le_mul_of_nonneg_right (hU n) hn.le)
  have hev : Continuous (fun p : C(ℝ, ℝ) × ℝ => p.1 p.2) := by fun_prop
  have hevd (y : ℝ) : Measurable (fun f : C(ℝ, ℝ) => f y) := ContinuousMap.measurable_eval y
  have h := airyRow_tendsto_map_param hrow hd hev
  have hmeas (n : ℕ+) : Measurable (latticeAiryRow n g.1 (θ n) (U n)) := by
    have he : latticeAiryRow n g.1 (θ n) (U n) = fun w =>
        -fieldRow 0 1 zero_lt_one 0 (latticeField n g (θ n) (U n) w) +
          airyRowCentering n g (θ n) (U n) :=
      funext (airyRow_eq_neg_fieldRow_add n g (θ n) (U n))
    rw [he]
    have hc : Continuous (fun K : Field => -fieldRow 0 1 zero_lt_one 0 K +
        airyRowCentering n g (θ n) (U n)) := continuous_row.neg.add continuous_const
    exact hc.measurable.comp (km4_compose_measurable_field n g (θ n) (U n))
  have hlaw (n : ℕ+) : (ProbabilityMeasure.map (⟨P, inferInstance⟩ : ProbabilityMeasure (Config 1))
        (latticeAiryRow n g.1 (θ n) (U n))).map (fun f : C(ℝ, ℝ) => f (d n)) =
      ProbabilityMeasure.map (⟨P, inferInstance⟩ : ProbabilityMeasure (Config 1))
        (fun w => ((passageTime w 0 (vtx (n : ℕ) (round ((θ n : ℝ) * (n : ℕ)))) : ℝ) -
          g.1.1 (point (vtx (n : ℕ) (round ((θ n : ℝ) * (n : ℕ)))))) /
            ((U n).height * ((n : ℕ) : ℝ) ^ ((1 : ℝ) / 3))) := by
    apply ProbabilityMeasure.toMeasure_injective
    change (P.map _).map _ = P.map _
    rw [Measure.map_map (hevd _) (hmeas n)]
    congr 1
    funext w
    exact row_at_round n g.1 (θ n) (U n) w
  have hcont : Continuous (fun K : Field => -(fieldRow 0 1 zero_lt_one 0 K +
      (⟨fun y => y ^ 2, by fun_prop⟩ : C(ℝ, ℝ)))) := (continuous_row.add continuous_const).neg
  have hat : Continuous (fun K : Field => fieldAt K 0 1 zero_lt_one 0 0) :=
    continuous_eval_const (⟨(0, 0, 0, 1), zero_lt_one⟩ : R4up)
  have hlim : (μ.map (fun K => -(fieldRow 0 1 zero_lt_one 0 K +
        (⟨fun y => y ^ 2, by fun_prop⟩ : C(ℝ, ℝ))))).map (fun f : C(ℝ, ℝ) => f 0) =
      (μ.map (fieldAt · 0 1 zero_lt_one 0 0)).map (fun x => -x) := by
    apply ProbabilityMeasure.toMeasure_injective
    change ((μ : Measure Field).map _).map _ = ((μ : Measure Field).map _).map _
    rw [Measure.map_map (hevd _) hcont.measurable, Measure.map_map measurable_neg hat.measurable]
    congr 1
    funext K
    change -(fieldAt K 0 1 zero_lt_one 0 0 + (0 : ℝ) ^ 2) = -fieldAt K 0 1 zero_lt_one 0 0
    ring
  simp_rw [hlaw] at h
  rwa [hlim] at h

/-- Under a directed-landscape law, `K(0,0;0,1)` has the narrow-wedge distribution function. -/
theorem airyRow_point_cdf (μ : FieldLaw) (hμ : IsDLLaw μ) (c : ℝ) :
    ((μ.map (fieldAt · 0 1 zero_lt_one 0 0) : ProbabilityMeasure ℝ) : Measure ℝ).real (Iic c) =
      mqrCdf ⟨{0}, Finset.singleton_nonempty 0, fun _ => 0⟩ ⟨1, Set.mem_Ioi.mpr zero_lt_one⟩
        (fun _ : Fin 1 => (0 : ℝ)) (Subsingleton.strictMono _) (fun _ => c) := by
  let h : FiniteWedge := ⟨{0}, Finset.singleton_nonempty 0, fun _ => 0⟩
  have hat : Continuous (fun K : Field => fieldAt K 0 1 zero_lt_one 0 0) :=
    continuous_eval_const (⟨(0, 0, 0, 1), zero_lt_one⟩ : R4up)
  have hwedge (K : Field) : evolveWedge K h 0 1 zero_lt_one 0 = fieldAt K 0 1 zero_lt_one 0 0 := by
    unfold evolveWedge
    refine (Finset.sup'_congr _ rfl fun x _ => ?_).trans (Finset.sup'_const _ _)
    have hx : (x : ℝ) = 0 := Finset.mem_singleton.mp x.property
    change 0 + fieldAt K 0 1 zero_lt_one x 0 = _
    rw [zero_add, hx]
  have hr : (⟨1 - 0, sub_pos.mpr zero_lt_one⟩ : Set.Ioi (0 : ℝ)) =
      ⟨1, Set.mem_Ioi.mpr zero_lt_one⟩ := Subtype.ext (sub_zero 1)
  have hcdf := hμ.2.2 0 1 zero_lt_one h 1 (fun _ => 0)
    (Subsingleton.strictMono (α := Fin 1) _) (fun _ => c)
  rw [hr] at hcdf
  refine Eq.trans ?_ hcdf
  change ((μ : Measure Field).map _).real (Iic c) = _
  rw [map_measureReal_apply hat.measurable measurableSet_Iic]
  congr 1
  ext K
  change fieldAt K 0 1 zero_lt_one 0 0 ≤ c ↔ ∀ _ : Fin 1, evolveWedge K h 0 1 zero_lt_one 0 ≤ c
  rw [hwedge, forall_const]

end FPPFluctuations.Landscape.AiryRow

end
