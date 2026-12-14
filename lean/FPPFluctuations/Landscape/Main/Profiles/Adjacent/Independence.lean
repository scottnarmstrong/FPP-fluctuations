module

public import FPPFluctuations.Landscape.Main.Profiles.Adjacent.Slice
public import KPZDirectedLandscape.Frozen.Defs.IncrementIndependent
import KPZDirectedLandscape.FieldProbability.Indep.Weak
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Topology.Metrizable.ContinuousMap

/-!
# Independence on time intervals with disjoint interiors

Shrink the intervals to disjoint closed intervals and pass to the weak limit of
the joint slice laws. This implements the touching-interval step for
landscape.tex lines 181–185 and 741 using the closed-interval convention of
Dauvergne–Zhang Definition 2.1(I).
-/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology

namespace FPPFluctuations.Landscape.Profiles

open KPZDirectedLandscape

private theorem indep_coord_map_iff {k : ℕ} (μ : FieldLaw)
    {F : Field → Fin k → C(ℝ × ℝ, ℝ)} (hF : Measurable F) :
    iIndepFun (fun i x => x i) (μ.map F : Measure (Fin k → C(ℝ × ℝ, ℝ))) ↔
      iIndepFun (fun i K => F K i) (μ : Measure Field) := by
  have hCoord (i : Fin k) : AEMeasurable (fun K => F K i) (μ : Measure Field) :=
    ((measurable_pi_apply i).comp hF).aemeasurable
  rw [iIndepFun_iff_map_fun_eq_pi_map (fun i => (measurable_pi_apply i).aemeasurable),
    iIndepFun_iff_map_fun_eq_pi_map hCoord]
  change (μ.map F : Measure (Fin k → C(ℝ × ℝ, ℝ))).map id = _ ↔ _
  rw [Measure.map_id]
  have hMarginal (i : Fin k) :
      (μ.map F : Measure (Fin k → C(ℝ × ℝ, ℝ))).map (fun x => x i) =
        (μ : Measure Field).map (fun K => F K i) :=
    Measure.map_map (measurable_pi_apply i) hF
  simp only [hMarginal]
  rw [ProbabilityMeasure.toMeasure_map]

private theorem tendsto_trim_distance (d : ℝ) :
    Tendsto (fun n : ℕ => d / ((n : ℝ) + 3)) atTop (𝓝 0) := by
  have hShift := (tendsto_add_atTop_iff_nat 2).2
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hReciprocal : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 3)) atTop (𝓝 0) := by
    simpa only [Nat.cast_add, Nat.cast_ofNat, add_assoc, show (2 : ℝ) + 1 = 3 by norm_num]
      using hShift
  simpa only [mul_zero, mul_one_div] using hReciprocal.const_mul d

/-- Two-time spatial slices are independent when the time intervals have disjoint interiors. -/
theorem iIndepFun_profileSlice_of_disjoint_interiors (μ : FieldLaw)
    (hμ : increment_independent μ)
    (k : ℕ) (s t : Fin k → ℝ) (hst : ∀ i, s i < t i)
    (hdisj : Pairwise (fun i j => Disjoint (Ioo (s i) (t i)) (Ioo (s j) (t j)))) :
    iIndepFun (fun i K => profileSlice (s i) (t i) (hst i) K) (μ : Measure Field) := by
  let δ (i : Fin k) (n : ℕ) : ℝ := (t i - s i) / ((n : ℝ) + 3)
  let a (n : ℕ) (i : Fin k) := s i + δ i n
  let b (n : ℕ) (i : Fin k) := t i - δ i n
  have hδ_pos (i : Fin k) (n : ℕ) : 0 < δ i n :=
    div_pos (sub_pos.mpr (hst i)) (by positivity)
  have hab (n : ℕ) (i : Fin k) : a n i < b n i := by
    have hδ_le : δ i n ≤ (t i - s i) / 3 :=
      div_le_div_of_nonneg_left (sub_nonneg.mpr (hst i).le) (by norm_num)
        (le_add_of_nonneg_left (Nat.cast_nonneg n))
    dsimp only [a, b]
    linarith only [hδ_le, hst i]
  have hsub (n : ℕ) (i : Fin k) : Icc (a n i) (b n i) ⊆ Ioo (s i) (t i) := by
    intro x hx
    exact ⟨(lt_add_of_pos_right _ (hδ_pos i n)).trans_le hx.1,
      hx.2.trans_lt (sub_lt_self _ (hδ_pos i n))⟩
  have hclosed (n : ℕ) : Pairwise (fun i j =>
      Disjoint (Icc (a n i) (b n i)) (Icc (a n j) (b n j))) :=
    fun i j hij => (hdisj hij).mono (hsub n i) (hsub n j)
  let F (n : ℕ) (K : Field) (i : Fin k) := profileSlice (a n i) (b n i) (hab n i) K
  let G (K : Field) (i : Fin k) := profileSlice (s i) (t i) (hst i) K
  have hF (n : ℕ) : Measurable (F n) :=
    measurable_pi_iff.mpr fun i => (continuous_profileSlice (a n i) (b n i) (hab n i)).measurable
  have hG : Measurable G :=
    measurable_pi_iff.mpr fun i => (continuous_profileSlice (s i) (t i) (hst i)).measurable
  have hpoint (K : Field) : Tendsto (fun n => F n K) atTop (𝓝 (G K)) := by
    apply tendsto_pi_nhds.mpr
    intro i
    let p (n : ℕ) : {p : ℝ × ℝ // p.1 < p.2} := ⟨(a n i, b n i), hab n i⟩
    let p₀ : {p : ℝ × ℝ // p.1 < p.2} := ⟨(s i, t i), hst i⟩
    have hδ : Tendsto (δ i) atTop (𝓝 0) := tendsto_trim_distance (t i - s i)
    have ha : Tendsto (fun n => a n i) atTop (𝓝 (s i)) := by
      simpa only [a, add_zero] using tendsto_const_nhds.add hδ (a := s i)
    have hb : Tendsto (fun n => b n i) atTop (𝓝 (t i)) := by
      simpa only [b, sub_zero] using tendsto_const_nhds.sub hδ (a := t i)
    have hp : Tendsto p atTop (𝓝 p₀) :=
      tendsto_subtype_rng.mpr (ha.prodMk_nhds hb)
    exact ((continuous_profileSlice_endpoints K).tendsto p₀).comp hp
  have hlaw : Tendsto (fun n => μ.map (F n)) atTop (𝓝 (μ.map G)) :=
    (tendstoInDistribution_of_ae_tendsto
      (fun n => (hF n).aemeasurable) hG.aemeasurable (ae_of_all _ hpoint)).tendsto
  apply (indep_coord_map_iff μ hG).mp
  apply FieldProbability.iIndepFun_eval_of_probabilityMeasure_tendsto hlaw
  exact Eventually.of_forall fun n =>
    (indep_coord_map_iff μ (hF n)).mpr (hμ k (a n) (b n) (hab n) (hclosed n))

end FPPFluctuations.Landscape.Profiles
