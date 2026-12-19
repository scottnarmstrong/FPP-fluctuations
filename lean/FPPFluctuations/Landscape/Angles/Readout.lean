module

public import FPPFluctuations.Landscape.Angles.Small
public import Mathlib.MeasureTheory.Measure.Tight
public import FPPFluctuations.Landscape.Main.Lattice.Strip.Reward
public import FPPFluctuations.Frozen.Landscape.Defs.LatticeCoordinates
public import FPPFluctuations.Frozen.Landscape.Defs.LatticeLaw
public import FPPFluctuations.Frozen.Landscape.Defs.IsSigma
public import FPPFluctuations.Frozen.Landscape.Defs.LatticeUnitsFormula
public import FPPFluctuations.Curvature.Found.Useful.Defs
public import CurvatureVariance.Statements.TimeConstant.IsTimeConstant
public import CurvatureVariance.Statements.Weights.IsIIDWeights
public import FPPFluctuations.Landscape.Main.Lattice.Nodal.Coordinates
import FPPFluctuations.Landscape.Main.Lattice.Nodal.Values
import FPPFluctuations.Landscape.Main.Lattice.Strip.Tail
import FPPFluctuations.Landscape.Main.Lattice.Tight.CompactOpen
import FPPFluctuations.Frozen.Landscape.Defs.InstLocallyCompactSpaceR4up
import FPPFluctuations.Frozen.Landscape.Defs.ShearField
import FPPFluctuations.Landscape.Main.Lattice.Compose.Grid
import Mathlib.Data.PNat.Order
import Mathlib.Topology.CompactOpen

/-! The interpolated field at a fixed point is approximated in probability by the reward, and
by the strip reward, of lattice pairs converging to it. Tightness handles the interpolation
(landscape.tex, proof of Corollary 10.3). -/

public section

namespace FPPFluctuations.Landscape.Angles

open KPZDirectedLandscape FPPFluctuations.Landscape.Lattice
open MeasureTheory ProbabilityTheory Filter Set CurvatureVariance FPPLattice FPPCurvature
open scoped ENNReal NNReal Topology

/-- A tight sequence of random fields is bounded in probability at a point. -/
theorem angles_eval_bounded {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ+ → Ω → Field} (hX : ∀ n, Measurable (X n))
    (ht : IsTightMeasureSet (range fun n => P.map (X n))) (z : R4up) :
    AnglesBounded P (fun n w => X n w z) := fun ε hε => by
  obtain ⟨K, hK, hKP⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp ht
    (ENNReal.ofReal ε) (ENNReal.ofReal_pos.mpr hε)
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn
    (f := fun f : Field => f z) (continuous_eval_const z).continuousOn
  refine ⟨max M 1, lt_max_of_lt_right one_pos, Eventually.of_forall fun n => ?_⟩
  refine (measure_mono (t := X n ⁻¹' Kᶜ) fun w hw hwK => ?_).trans
    ((Measure.le_map_apply (hX n).aemeasurable _).trans (hKP _ (mem_range_self n)))
  exact (hM _ hwK).not_gt ((le_max_left M 1).trans_lt hw)

/-- A tight sequence of random fields has small increments in probability along converging
arguments. -/
theorem angles_moving_eval {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ+ → Ω → Field} (hX : ∀ n, Measurable (X n))
    (ht : IsTightMeasureSet (range fun n => P.map (X n))) {p : ℕ+ → R4up} {z : R4up}
    (hp : Tendsto p atTop (𝓝 z)) :
    AnglesSmall P (fun n w => X n w (p n) - X n w z) := fun ε hε => by
  obtain ⟨K, hK, hKP⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp ht
    (ENNReal.ofReal ε) (ENNReal.ofReal_pos.mpr hε)
  have hcont : Continuous fun a : R4up × Field => dist (a.2 a.1) (a.2 z) :=
    (continuous_eval.comp (continuous_snd.prodMk continuous_fst)).dist
      ((continuous_eval_const z).comp continuous_snd)
  have hnear : ∀ᶠ q in 𝓝 z, ∀ f ∈ K, dist (f q) (f z) < ε := by
    apply hK.eventually_forall_of_forall_eventually
    intro f _
    exact hcont.continuousAt.eventually_lt continuousAt_const (by simpa only [dist_self] using hε)
  filter_upwards [hp.eventually hnear] with n hn
  refine (measure_mono (t := X n ⁻¹' Kᶜ) fun w hw hwK => ?_).trans
    ((Measure.le_map_apply (hX n).aemeasurable _).trans (hKP _ (mem_range_self n)))
  have := hn _ hwK
  rw [Real.dist_eq] at this
  exact lt_asymm this hw

variable (F : Measure ℝ≥0) [IsProbabilityMeasure F]
  (P : Measure (Config 1)) [IsProbabilityMeasure P]
  (g : SmoothSlopeCost) (ζ : ProbeExponent) (σ : Slope → ℝ)
  (hσ : is_sigma P g ζ σ) (hg₂ : ∀ θ : Slope, 0 < slopeCurvature g θ)
  (hU : UsefulLaw F) (hP : IsIIDWeights P F) (hg : IsTimeConstant P g.1)
  (θ : ℕ+ → Slope)

private theorem angles_eventually_gap {u v : ℕ+ → Vertex 1} {s t : ℝ} (hst : s < t)
    (hu : Tendsto (fun n : ℕ+ => ((u n).1 : ℝ) / (n : ℕ)) atTop (𝓝 s))
    (hv : Tendsto (fun n : ℕ+ => ((v n).1 : ℝ) / (n : ℕ)) atTop (𝓝 t)) :
    ∀ᶠ n in atTop, (u n).1 + 2 ≤ (v n).1 := by
  have hN : Tendsto (fun n : ℕ+ => ((n : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp tendsto_PNat_val_atTop_atTop
  filter_upwards [(hv.sub hu).eventually_const_lt (half_lt_self (sub_pos.mpr hst)),
    hN.eventually_ge_atTop (2 / ((t - s) / 2))] with n h₁ h₂
  have hn : 0 < ((n : ℕ) : ℝ) := by positivity
  rw [← sub_div, lt_div_iff₀ hn] at h₁
  rw [div_le_iff₀ (half_pos (sub_pos.mpr hst))] at h₂
  have : ((u n).1 : ℝ) + 2 ≤ (v n).1 := by linarith only [h₁, h₂]
  exact_mod_cast this

include hU hP hg

/-- The interpolated field at a point and the reward of lattice pairs converging to that point
are close in probability. -/
theorem angles_reward_readout {u v : ℕ+ → Vertex 1} {z : R4up} :
    let U := fun θ : Slope => latticeUnits g σ θ (hσ.2.1 θ) (hg₂ θ)
    Tendsto (fun n => latticeCoordinates n (θ n) (U (θ n)) (u n)) atTop (𝓝 (z.1.1, z.1.2.1)) →
    Tendsto (fun n => latticeCoordinates n (θ n) (U (θ n)) (v n)) atTop
      (𝓝 (z.1.2.2.1, z.1.2.2.2)) →
    AnglesSmall P (fun n w => latticeReward n g (θ n) (U (θ n)) w (u n) (v n) -
      latticeField n g (θ n) (U (θ n)) w z) := by
  classical
  intro U hu hv
  let p (n : ℕ+) : R4up := if h : (u n).1 < (v n).1 then
    latticePairPoint n (θ n) (U (θ n)) (u n) (v n) h else z
  have hgap := angles_eventually_gap z.2 hu.snd_nhds hv.snd_nhds
  have hp : Tendsto p atTop (𝓝 z) := by
    apply tendsto_subtype_rng.mpr
    refine Tendsto.congr' ?_
      (hu.fst_nhds.prodMk_nhds (hu.snd_nhds.prodMk_nhds (hv.fst_nhds.prodMk_nhds hv.snd_nhds)))
    filter_upwards [hgap] with n hn
    have h : (u n).1 < (v n).1 := by omega
    simp only [p, dite_eq_left h]
    rfl
  refine (angles_moving_eval (fun n => km4_compose_measurable_field n g (θ n) (U (θ n)))
    (km4_lattice_tight F P g ζ σ hσ hg₂ hU hP hg θ) hp).congr' ?_
  filter_upwards [hgap] with n hn
  funext w
  have h : (u n).1 < (v n).1 := by omega
  simp only [p, dite_eq_left h]
  rw [km4_field_at_lattice_pair]

/-- The strip reward of lattice pairs converging to a point is close in probability to the
interpolated field at that point. -/
theorem angles_strip_readout {u v : ℕ+ → Vertex 1} {z : R4up} :
    let U := fun θ : Slope => latticeUnits g σ θ (hσ.2.1 θ) (hg₂ θ)
    Tendsto (fun n => latticeCoordinates n (θ n) (U (θ n)) (u n)) atTop (𝓝 (z.1.1, z.1.2.1)) →
    Tendsto (fun n => latticeCoordinates n (θ n) (U (θ n)) (v n)) atTop
      (𝓝 (z.1.2.2.1, z.1.2.2.2)) →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∃ h : (u n).1 + 2 ≤ (v n).1,
      P {w | ε < |stripReward n g (θ n) (U (θ n)) w (u n) (v n) h -
        latticeField n g (θ n) (U (θ n)) w z|} ≤ ENNReal.ofReal ε := by
  intro U hu hv ε hε
  have hgap := angles_eventually_gap z.2 hu.snd_nhds hv.snd_nhds
  let R := |z.1.1| + |z.1.2.2.1| + 1
  let T := |z.1.2.1| + |z.1.2.2.2| + 1
  let δ := (z.1.2.2.2 - z.1.2.1) / 2
  have hz : z.1.2.1 < z.1.2.2.2 := z.2
  have hδ : 0 < δ := half_pos (sub_pos.mpr hz)
  have hrep := km4_strip_replacement F P g ζ σ hσ hg₂ θ hU hP hg R T δ (ε / 2) hδ (half_pos hε)
  filter_upwards [hgap,
    angles_reward_readout F P g ζ σ hσ hg₂ hU hP hg θ hu hv (ε / 2) (half_pos hε),
    hrep.eventually_le_const (ENNReal.ofReal_pos.mpr (half_pos hε)),
    hu.fst_nhds.abs.eventually_lt_const (show |z.1.1| < R by
      dsimp [R]; linarith only [abs_nonneg z.1.2.2.1]),
    hv.fst_nhds.abs.eventually_lt_const (show |z.1.2.2.1| < R by
      dsimp [R]; linarith only [abs_nonneg z.1.1]),
    hu.snd_nhds.abs.eventually_lt_const (show |z.1.2.1| < T by
      dsimp [T]; linarith only [abs_nonneg z.1.2.2.2]),
    hv.snd_nhds.abs.eventually_lt_const (show |z.1.2.2.2| < T by
      dsimp [T]; linarith only [abs_nonneg z.1.2.1]),
    (hv.snd_nhds.sub hu.snd_nhds).eventually_const_lt (half_lt_self (sub_pos.mpr hz))]
    with n hn h₁ h₂ hx hy hs ht hd
  refine ⟨hn, ?_⟩
  refine (measure_mono (t := {w | ε / 2 < |latticeReward n g (θ n) (U (θ n)) w (u n) (v n) -
      latticeField n g (θ n) (U (θ n)) w z|} ∪ {w | ∃ (u v : Vertex 1) (h : u.1 + 2 ≤ v.1)
      (h' : u.1 < v.1), latticePairPoint n (θ n) (U (θ n)) u v h' ∈ latticeBox R T δ ∧
      ε / 2 < |stripReward n g (θ n) (U (θ n)) w u v h -
        latticeReward n g (θ n) (U (θ n)) w u v|}) fun w hw => ?_).trans ?_
  · by_contra hcon
    simp only [mem_union, not_or] at hcon
    have hfar : ¬ ε / 2 < |stripReward n g (θ n) (U (θ n)) w (u n) (v n) hn -
        latticeReward n g (θ n) (U (θ n)) w (u n) (v n)| := fun hlt =>
      hcon.2 ⟨u n, v n, hn, by omega, ⟨hx.le, hy.le, hs.le, ht.le, hd.le⟩, hlt⟩
    have hnear : |latticeReward n g (θ n) (U (θ n)) w (u n) (v n) -
        latticeField n g (θ n) (U (θ n)) w z| ≤ ε / 2 := le_of_not_gt hcon.1
    have := abs_sub_le (stripReward n g (θ n) (U (θ n)) w (u n) (v n) hn)
      (latticeReward n g (θ n) (U (θ n)) w (u n) (v n)) (latticeField n g (θ n) (U (θ n)) w z)
    have hw' : ε < |stripReward n g (θ n) (U (θ n)) w (u n) (v n) hn -
      latticeField n g (θ n) (U (θ n)) w z| := hw
    linarith only [this, hw', not_lt.mp hfar, hnear]
  · refine (measure_union_le _ _).trans ((add_le_add h₁ h₂).trans_eq ?_)
    rw [← ENNReal.ofReal_add (half_pos hε).le (half_pos hε).le, add_halves]

end FPPFluctuations.Landscape.Angles

end
