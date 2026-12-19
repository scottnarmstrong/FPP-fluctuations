module

public import FPPFluctuations.Frozen.Landscape.Defs.IsSigma
public import FPPFluctuations.Frozen.Landscape.Defs.LatticeField
public import FPPFluctuations.Frozen.Landscape.Defs.LatticeUnitsFormula
public import FPPFluctuations.Curvature.Found.Useful.Defs
public import CurvatureVariance.Statements.Weights.IsIIDWeights
public import CurvatureVariance.Statements.TimeConstant.IsTimeConstant
public import FPPFluctuations.Landscape.InitialProfiles.Truncated
import FPPFluctuations.Landscape.InitialProfiles.Mesh
import FPPFluctuations.Landscape.InitialProfiles.StartTail
import FPPFluctuations.Landscape.Main.Lattice.Compose.Grid
import FPPFluctuations.Landscape.Main.Lattice.Tight.CompactOpen
import FPPFluctuations.Landscape.Main.Lattice.Units.Bounds

/-! The maximizing column-zero starts are tight, so the lattice profile is close in probability
to a truncated supremum of the interpolated field (landscape.tex line 1102). -/

public section

open MeasureTheory ProbabilityTheory Filter Set CurvatureVariance FPPLattice FPPCurvature
open scoped ENNReal NNReal Topology

namespace FPPFluctuations.Landscape.InitialProfiles

open KPZDirectedLandscape FPPFluctuations.Landscape.Lattice

private theorem tendsto_pnat_cast : Tendsto (fun n : ℕ+ => ((n : ℕ) : ℝ)) atTop atTop :=
  tendsto_natCast_atTop_atTop.comp tendsto_PNat_val_atTop_atTop

private theorem eventually_mesh_lt {c ρ : ℝ} (hc : 0 < c) (hρ : 0 < ρ) :
    ∀ᶠ n : ℕ+ in atTop, 1 / ((n : ℕ) : ℝ) < ρ ∧ ∀ U : LatticeUnits, c ≤ U.transverse →
      1 / (U.transverse * ((n : ℕ) : ℝ) ^ ((2 : ℝ) / 3)) < ρ := by
  have h₁ : Tendsto (fun n : ℕ+ => c * ((n : ℕ) : ℝ) ^ ((2 : ℝ) / 3)) atTop atTop :=
    ((tendsto_rpow_atTop (by norm_num)).comp tendsto_pnat_cast).const_mul_atTop hc
  filter_upwards [h₁.eventually_gt_atTop (1 / ρ),
    tendsto_pnat_cast.eventually_gt_atTop (1 / ρ)] with n hn hn'
  have hinv {b : ℝ} (hb : 1 / ρ < b) : 1 / b < ρ := by
    have hb₀ : 0 < b := (one_div_pos.mpr hρ).trans hb
    rw [div_lt_iff₀ hρ] at hb
    rw [div_lt_iff₀ hb₀]
    linarith only [hb, mul_comm b ρ]
  refine ⟨hinv hn', fun U hU => hinv (hn.trans_le ?_)⟩
  gcongr

theorem latticeProfile_localization
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (g : SmoothSlopeCost) (ζ : ProbeExponent) (σ : Slope → ℝ)
    (hσ : is_sigma P g ζ σ) (hg₂ : ∀ θ : Slope, 0 < slopeCurvature g θ)
    (hU : UsefulLaw F) (hP : IsIIDWeights P F) (hg : IsTimeConstant P g.1)
    (θ : ℕ+ → Slope) {f : C(ℝ, ℝ)} (hf : ∃ C : ℝ, ∀ x, f x ≤ C * (1 + |x|))
    {Q : Set (ℝ × Ioi (0 : ℝ))} (hQ : IsCompact Q) {η ε : ℝ} (hη : 0 < η) (hε : 0 < ε) :
    let U := fun θ : Slope => latticeUnits g σ θ (hσ.2.1 θ) (hg₂ θ)
    ∃ R₀ : ℝ, ∀ R, R₀ ≤ R → ∀ᶠ n : ℕ+ in atTop,
      P {w | ¬ ∀ p ∈ Q, |latticeProfile n g (θ n) (U (θ n)) f w p -
        truncProfile f R (latticeField n g (θ n) (U (θ n)) w) p| < η} ≤ ENNReal.ofReal ε := by
  intro U
  obtain ⟨C, hC⟩ := hf
  obtain ⟨M, δ, T, hM, hδ, hδT, hQbox⟩ := exists_subset_profileBox hQ
  have hε₂ : 0 < ε / 2 := by positivity
  have hbox := isCompact_profileBox (half_pos hδ) (M + 1) (T + 1)
  obtain ⟨𝒦, h𝒦, htight⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp
    (km4_lattice_tight F P g ζ σ hσ hg₂ hU hP hg θ) (ENNReal.ofReal (ε / 2))
    (ENNReal.ofReal_pos.mpr hε₂)
  obtain ⟨L, hL⟩ := exists_objective_lower f h𝒦 hbox
  obtain ⟨A, hA⟩ := exists_start_tail F P g ζ σ hσ hg₂ hU hP hg
    (M := M + 1) (by linarith only [hδ, hδT] : 0 < T + 1)
    (by positivity : 0 ≤ |C| + 1) hε₂
  obtain ⟨ca, Ca, hca, _, hunits⟩ := km4_unit_bounds P g ζ σ hσ hg₂
  refine ⟨max 0 (|C| + A - L), fun R hR => ?_⟩
  have hR₀ : 0 ≤ R := (le_max_left _ _).trans hR
  obtain ⟨ρ₀, hρ₀, hmod⟩ := exists_profile_modulus f h𝒦 hbox R (by positivity : 0 < η / 3)
  let ρ := min ρ₀ (min 1 (δ / 2))
  have hρ : 0 < ρ := lt_min hρ₀ (lt_min one_pos (half_pos hδ))
  filter_upwards [hA, eventually_mesh_lt hca hρ] with n hAn hn
  let v := U (θ n)
  let bad : Set (Config 1) := {w | ¬ ∀ i m j : ℤ, 0 ≤ m → (m : ℝ) / (n : ℕ) ≤ T + 1 →
    |(latticeCoordinates n (θ n) v (vtx m j)).1| ≤ M + 1 →
    latticeReward n g (θ n) v w (vtx 0 i) (vtx m j) ≤
      A - (|C| + 1) * |(latticeCoordinates n (θ n) v (vtx 0 i)).1|}
  have hcover : {w | ¬ ∀ p ∈ Q, |latticeProfile n g (θ n) v f w p -
      truncProfile f R (latticeField n g (θ n) v w) p| < η} ⊆
      bad ∪ latticeField n g (θ n) v ⁻¹' 𝒦ᶜ := by
    intro w hw
    by_contra hgood
    rw [mem_union, not_or] at hgood
    have hwalk := not_not.mp hgood.1
    have hK : latticeField n g (θ n) v w ∈ 𝒦 := not_not.mp hgood.2
    obtain ⟨hdest, hobj⟩ := hmod _ hK
    refine hw fun p hp => ?_
    refine (latticeProfile_close n g (θ n) v f w (ρ := ρ) (η := η / 3) hδ hR₀
      ((min_le_right _ _).trans (min_le_left _ _))
      ((min_le_right _ _).trans (min_le_right _ _)) (hn.2 v (hunits (θ n)).1) hn.1 ?_
      (fun p hp q hq hy ht => hdest p hp q hq (hy.trans_le (min_le_left _ _))
        (ht.trans_le (min_le_left _ _)))
      (fun p hp x x' hx hx' hd => hobj p hp x x' hx hx' (hd.trans_le (min_le_left _ _)))
      p (hQbox hp)).trans_lt (by linarith only [hη])
    intro i m j hm hq hi
    refine le_trans ?_ (hL _ hK _ hq)
    rw [objective_at_sites]
    have hend : |(latticeCoordinates n (θ n) v (vtx m j)).1| ≤ M + 1 := by
      have h := hq.1
      rw [latticeDestination_fst] at h
      exact h
    have htime : (m : ℝ) / (n : ℕ) ≤ T + 1 := by
      have h := hq.2.2
      rwa [latticeDestination_snd] at h
    have hr := hwalk i m j hm.le htime hend
    rw [start_coordinate] at hr
    have hfi := (hC (i / (v.transverse * ((n : ℕ) : ℝ) ^ ((2 : ℝ) / 3)))).trans
      (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity))
    have hfar := ((le_max_right _ _).trans hR).trans hi.le
    linarith only [hr, hfi, hfar]
  refine (measure_mono hcover).trans ((measure_union_le _ _).trans ?_)
  have h₂ : P (latticeField n g (θ n) v ⁻¹' 𝒦ᶜ) ≤ ENNReal.ofReal (ε / 2) := by
    rw [← km4_compose_measure_latticeLaw P n g (θ n) v h𝒦.isClosed.measurableSet.compl]
    exact htight _ (mem_range_self n)
  calc
    _ ≤ ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) := add_le_add (hAn (θ n)) h₂
    _ = ENNReal.ofReal ε := by rw [← ENNReal.ofReal_add hε₂.le hε₂.le, add_halves]

end FPPFluctuations.Landscape.InitialProfiles

end
