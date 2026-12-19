module

public import FPPFluctuations.Landscape.NearGeodesics.Walks
public import FPPFluctuations.Frozen.Landscape.Defs.IsSigma
public import FPPFluctuations.Frozen.Landscape.Defs.LatticeLaw
public import FPPFluctuations.Frozen.Landscape.Defs.LatticeUnitsFormula
public import FPPFluctuations.Curvature.Found.Useful.Defs
public import CurvatureVariance.Statements.Weights.IsIIDWeights
public import CurvatureVariance.Statements.TimeConstant.IsTimeConstant
import FPPFluctuations.Landscape.Main.Lattice.Units.Bounds
import FPPFluctuations.Landscape.NearGeodesics.PairPoint
import FPPFluctuations.Landscape.NearGeodesics.Visits

/-! Probability bounds for the visits of all near-geodesic walks: a bounded transverse window,
and concentration near the two endpoints, excursions outside the strip included
(landscape.tex lines 1116–1126). -/

public section

open MeasureTheory ProbabilityTheory Filter Set CurvatureVariance FPPLattice FPPCurvature
open CurvatureVariance.Infra.FPP
open scoped ENNReal NNReal Topology

namespace FPPFluctuations.Landscape.NearGeodesics

open KPZDirectedLandscape FPPFluctuations.Landscape.Lattice

private theorem measure_union_five {α : Type*} [MeasurableSpace α] (P : Measure α)
    {A B C D E : Set α} {ε : ℝ} (hε : 0 < ε) (hA : P A ≤ ENNReal.ofReal (ε / 5))
    (hB : P B ≤ ENNReal.ofReal (ε / 5)) (hC : P C ≤ ENNReal.ofReal (ε / 5))
    (hD : P D ≤ ENNReal.ofReal (ε / 5)) (hE : P E ≤ ENNReal.ofReal (ε / 5)) :
    P (A ∪ B ∪ C ∪ D ∪ E) ≤ ENNReal.ofReal ε := by
  have h₀ : 0 ≤ ε / 5 := by positivity
  calc
    _ ≤ P A + P B + P C + P D + P E :=
      (measure_union_le _ _).trans (add_le_add_left ((measure_union_le _ _).trans
        (add_le_add_left ((measure_union_le _ _).trans
          (add_le_add_left (measure_union_le _ _) _)) _)) _)
    _ ≤ _ := add_le_add (add_le_add (add_le_add (add_le_add hA hB) hC) hD) hE
    _ = ENNReal.ofReal ε := by
      rw [← ENNReal.ofReal_add h₀ h₀, ← ENNReal.ofReal_add (by positivity) h₀,
        ← ENNReal.ofReal_add (by positivity) h₀, ← ENNReal.ofReal_add (by positivity) h₀]
      congr 1
      ring

private theorem exists_tilt_bound (g : SmoothSlopeCost) : ∃ G : ℝ, 0 ≤ G ∧
    ∀ θ : Slope, |slopeTilt g θ| ≤ G := by
  have hc : Continuous (slopeTilt g) :=
    (g.2.continuous_deriv (by norm_num)).comp continuous_subtype_val
  let : CompactSpace Slope := isCompact_iff_compactSpace.mp isCompact_Icc
  obtain ⟨G, hG⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
  exact ⟨max G 0, le_max_right _ _, fun θ => (hG θ (mem_univ θ)).trans (le_max_left _ _)⟩

variable (F : Measure ℝ≥0) [IsProbabilityMeasure F]
  (P : Measure (Config 1)) [IsProbabilityMeasure P]
  (g : SmoothSlopeCost) (ζ : ProbeExponent) (σ : Slope → ℝ)
  (hσ : is_sigma P g ζ σ) (hg₂ : ∀ θ : Slope, 0 < slopeCurvature g θ)
  (hU : UsefulLaw F) (hP : IsIIDWeights P F) (hg : IsTimeConstant P g.1)
  (θ : ℕ+ → Slope) {μ : FieldLaw}
  (hlim : Tendsto (fun n => latticeLaw P n g (θ n)
    (latticeUnits g σ (θ n) (hσ.2.1 (θ n)) (hg₂ (θ n)))) atTop (𝓝 μ))
  {u v : ℕ+ → Vertex 1} {x s y t : ℝ} (hst : s < t)
  (hu : Tendsto (fun n => latticeCoordinates n (θ n)
    (latticeUnits g σ (θ n) (hσ.2.1 (θ n)) (hg₂ (θ n))) (u n)) atTop (𝓝 (x, s)))
  (hv : Tendsto (fun n => latticeCoordinates n (θ n)
    (latticeUnits g σ (θ n) (hσ.2.1 (θ n)) (hg₂ (θ n))) (v n)) atTop (𝓝 (y, t)))
  {e : ℕ+ → ℝ} (he : Tendsto e atTop (𝓝 0))

include hU hP hg hlim hst hu hv he

/-- The transverse coordinates of all visits in the strip are bounded in probability. -/
theorem exists_strip_bound {ε : ℝ} (hε : 0 < ε) :
    let U := fun θ : Slope => latticeUnits g σ θ (hσ.2.1 θ) (hg₂ θ)
    ∃ R : ℝ, ∀ᶠ n in atTop, P {w | ∃ z ∈ nearVisits n (U (θ n)) w (u n) (v n) (e n),
      (u n).1 ≤ z.1 ∧ z.1 ≤ (v n).1 ∧ R < |(latticeCoordinates n (θ n) (U (θ n)) z).1|} ≤
        ENNReal.ofReal ε := by
  intro U
  have hε' : 0 < ε / 5 := by positivity
  obtain ⟨M, hM, hlow⟩ := exists_reward_lower P g hlim hst hu hv hε'
  obtain ⟨D, K, hD, hK, henv⟩ := exists_envelope F P g ζ σ hσ hg₂ hU hP hg θ hε'
  let T := t - s + 1
  have hT : 0 < T := by dsimp [T]; linarith only [hst]
  let B := T ^ ((1 : ℝ) / 3) * D
  let b := T ^ ((1 : ℝ) / 3) * K / T ^ ((2 : ℝ) / 3)
  have hb : 0 < b := by dsimp [b]; positivity
  refine ⟨(M + 1 + B + B) / b + (|x| + 1), ?_⟩
  filter_upwards [hlow, henv true u _ hu T hT, henv false v _ hv T hT,
    he.eventually_le_const one_pos,
    (hv.snd_nhds.sub hu.snd_nhds).eventually_le_const (show t - s < T by
      dsimp [T]; linarith only),
    hu.fst_nhds.abs.eventually_le_const (lt_add_one |x|)] with n h₁ h₂ h₃ h₄ h₅ h₆
  refine (measure_mono fun w hw => ?_).trans (measure_union_five P hε h₁ h₂ h₃
    (D := ∅) (E := ∅) (by simp) (by simp))
  obtain ⟨z, hz, huz, hzv, hR⟩ := hw
  by_contra hcon
  simp only [mem_union, mem_ofPred_eq, not_or, not_lt, mem_empty_iff_false, not_false_eq_true,
    and_true] at hcon
  have hzv' := (coordinates_snd_le n (θ n) (U (θ n))).2 hzv
  have h := visit_strip_bound (side := true) hz h₄ hcon.1.1 huz hzv h₅ hb.le hcon.2 hcon.1.2
    (by simp only [ite_true]; linarith only [hzv', h₅])
  have h' := (le_div_iff₀' hb).2 h
  have htri := abs_sub_abs_le_abs_sub (latticeCoordinates n (θ n) (U (θ n)) z).1
    (latticeCoordinates n (θ n) (U (θ n)) (u n)).1
  simp only [ite_true] at h'
  linarith only [h', htri, h₆, hR]

/-- All visits close in time to an endpoint, or beyond it, are close to that endpoint. -/
theorem exists_end_bound (side : Bool) {η ε : ℝ} (hη : 0 < η) (hε : 0 < ε) :
    let U := fun θ : Slope => latticeUnits g σ θ (hσ.2.1 θ) (hg₂ θ)
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop,
      P {w | ∃ z ∈ nearVisits n (U (θ n)) w (u n) (v n) (e n),
        (if side then (latticeCoordinates n (θ n) (U (θ n)) z).2 ≤
            (latticeCoordinates n (θ n) (U (θ n)) (u n)).2 + δ
          else (latticeCoordinates n (θ n) (U (θ n)) (v n)).2 - δ ≤
            (latticeCoordinates n (θ n) (U (θ n)) z).2) ∧
        η < dist (latticeCoordinates n (θ n) (U (θ n)) z)
          (latticeCoordinates n (θ n) (U (θ n)) (if side then u n else v n))} ≤
        ENNReal.ofReal ε := by
  intro U
  have hε' : 0 < ε / 5 := by positivity
  obtain ⟨M, hM, hlow⟩ := exists_reward_lower P g hlim hst hu hv hε'
  obtain ⟨D, K, hD, hK, henv⟩ := exists_envelope F P g ζ σ hσ hg₂ hU hP hg θ hε'
  obtain ⟨B₁, c, hB₁, hc, hloop⟩ := exists_loop_envelope F P hU hP g hg hε'
  obtain ⟨a, C, ha, hC, hball⟩ := exists_ball_bound F P hU hP
  obtain ⟨G, hG₀, hG⟩ := exists_tilt_bound g
  obtain ⟨l, H, hl, hH, hunits⟩ := km4_unit_bounds P g ζ σ hσ hg₂
  let T := t - s + 1
  have hT : 0 < T := by dsimp [T]; linarith only [hst]
  let B := T ^ ((1 : ℝ) / 3) * D
  let b := T ^ ((1 : ℝ) / 3) * K / T ^ ((2 : ℝ) / 3)
  have hB : 0 < B := by dsimp [B]; positivity
  have hb : 0 < b := by dsimp [b]; positivity
  obtain ⟨τ, hτ, hτm, hτ₁, hsteep⟩ := exists_steep_duration (b := (M + 1 + B + D) / η) hK
    (lt_min hη (half_pos (sub_pos.2 hst)))
  have hτη : τ ≤ η := hτm.trans (min_le_left _ _)
  have hτh : τ ≤ (t - s) / 2 := hτm.trans (min_le_right _ _)
  let b' := τ ^ ((1 : ℝ) / 3) * K / τ ^ ((2 : ℝ) / 3)
  have hB' : τ ^ ((1 : ℝ) / 3) * D ≤ D :=
    mul_le_of_le_one_left hD.le (Real.rpow_le_one hτ.le hτ₁ (by norm_num))
  let L₁ := (M + 1 + B) * H
  let R := G * ((B₁ + L₁) / c) + L₁
  have hL₁ : 0 < L₁ := by dsimp [L₁]; positivity
  have hR : 0 < R := by dsimp [R]; positivity
  let Q : ℕ+ → ℝ := fun n => ((n : ℕ) : ℝ) ^ ((1 : ℝ) / 3)
  have hQ : Tendsto Q atTop atTop := (tendsto_rpow_atTop (by norm_num)).comp tendsto_pnat_coe_real
  let N : ℕ+ → ℕ := fun n => ⌊R / a * Q n⌋₊ + 1
  have hN : Tendsto N atTop atTop := (tendsto_add_atTop_nat 1).comp
    (tendsto_nat_floor_atTop.comp (hQ.const_mul_atTop (div_pos hR ha)))
  let o : ℕ+ → Vertex 1 := if side then u else v
  have ho (n) : (if side then u n else v n) = o n := by dsimp [o]; cases side <;> rfl
  have hlong : ∀ᶠ n in atTop, P (envelopeBad n g (θ n) (U (θ n)) (!side)
      (if side then v n else u n) T B b) ≤ ENNReal.ofReal (ε / 5) := by
    cases side
    · exact henv true u _ hu T hT
    · exact henv false v _ hv T hT
  have hshort : ∀ᶠ n in atTop, P (envelopeBad n g (θ n) (U (θ n)) side
      (if side then u n else v n) τ (τ ^ ((1 : ℝ) / 3) * D) b') ≤ ENNReal.ofReal (ε / 5) := by
    cases side
    · exact henv false v _ hv τ hτ
    · exact henv true u _ hu τ hτ
  refine ⟨τ, hτ, ?_⟩
  filter_upwards [hlow, hlong, hshort, he.eventually_le_const one_pos,
    (hv.snd_nhds.sub hu.snd_nhds).eventually_le_const (show t - s < T by
      dsimp [T]; linarith only),
    (hv.snd_nhds.sub hu.snd_nhds).eventually_const_lt (half_lt_self (sub_pos.2 hst)),
    hQ.eventually_ge_atTop 1,
    hQ.eventually_ge_atTop ((2 / l + 1) * (R / a + 1) / η),
    hN.eventually (eventually_exp_le (C := 1) hC hε')] with n h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉
  rw [one_mul] at h₉
  have hball' := (hball (if side then u n else v n) (N n) (Nat.succ_le_succ (Nat.zero_le _))).trans
    (ENNReal.ofReal_le_ofReal h₉)
  refine (measure_mono fun w hw => ?_).trans (measure_union_five P hε h₁ h₂ h₃
    (hloop (θ n) side (if side then u n else v n)) hball')
  obtain ⟨z, hz, hzt, hfar⟩ := hw
  by_contra hcon
  simp only [mem_union, mem_ofPred_eq, not_or, not_lt] at hcon
  obtain ⟨⟨⟨⟨g₁, g₂⟩, g₃⟩, g₄⟩, g₅⟩ := hcon
  have huv : (u n).1 ≤ (v n).1 := (coordinates_snd_le n (θ n) (U (θ n))).1
    (by linarith only [h₆, hτ, hτh])
  by_cases hstrip : (u n).1 ≤ z.1 ∧ z.1 ≤ (v n).1
  · have hzu := (coordinates_snd_le n (θ n) (U (θ n))).2 hstrip.1
    have hzv := (coordinates_snd_le n (θ n) (U (θ n))).2 hstrip.2
    have h := visit_strip_bound side hz h₄ g₁ hstrip.1 hstrip.2 h₅ hb.le g₂ g₃ (by
      cases side
      · simp only [Bool.false_eq_true, ite_false] at hzt ⊢
        linarith only [hzt]
      · simp only [ite_true] at hzt ⊢
        linarith only [hzt])
    refine hfar.not_ge ?_
    rw [Prod.dist_eq]
    refine max_le ?_ ?_
    · rw [Real.dist_eq]
      have h₁₀ : (M + 1 + B + D) / η * |(latticeCoordinates n (θ n) (U (θ n)) z).1 -
          (latticeCoordinates n (θ n) (U (θ n)) (if side then u n else v n)).1| ≤
            M + 1 + B + D :=
        (mul_le_mul_of_nonneg_right hsteep (abs_nonneg _)).trans (h.trans (by linarith only [hB']))
      have hpos : 0 < M + 1 + B + D := by positivity
      rw [div_mul_eq_mul_div, div_le_iff₀ hη] at h₁₀
      exact le_of_mul_le_mul_left h₁₀ hpos
    · rw [Real.dist_eq]
      refine le_trans ?_ hτη
      cases side
      · simp only [Bool.false_eq_true, ite_false] at hzt ⊢
        rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hzv)]
        linarith only [hzt]
      · simp only [ite_true] at hzt ⊢
        rw [abs_of_nonneg (sub_nonneg.2 hzu)]
        linarith only [hzt]
  · have hside : if side then z.1 ≤ (u n).1 else (v n).1 ≤ z.1 := by
      rw [not_and_or, not_le, not_le] at hstrip
      cases side
      · simp only [Bool.false_eq_true, ite_false] at hzt ⊢
        rcases hstrip with h | h
        · have := (coordinates_snd_le n (θ n) (U (θ n))).2 h.le
          linarith only [this, hzt, h₆, hτh]
        · exact h.le
      · simp only [ite_true] at hzt ⊢
        rcases hstrip with h | h
        · exact h.le
        · have := (coordinates_snd_le n (θ n) (U (θ n))).2 h.le
          linarith only [this, hzt, h₆, hτh]
    have hQ₀ : 0 < Q n := zero_lt_one.trans_le h₇
    have hNlo : R * Q n < a * N n := by
      have h := Nat.lt_floor_add_one (R / a * Q n)
      rw [div_mul_eq_mul_div, div_lt_iff₀ ha] at h
      rw [mul_comm a]
      dsimp only [N]
      rw [Nat.cast_add_one, div_mul_eq_mul_div]
      exact h
    have hNhi : (N n : ℝ) ≤ (R / a + 1) * Q n := by
      have h := Nat.floor_le (show 0 ≤ R / a * Q n by positivity)
      dsimp only [N]
      rw [Nat.cast_add_one]
      linarith only [h, h₇]
    have hcost : G * ((B₁ + L₁ * Q n) / c) + L₁ * Q n ≤ R * Q n := by
      have h : (B₁ + L₁ * Q n) / c ≤ (B₁ + L₁) / c * Q n := by
        rw [div_mul_eq_mul_div]
        refine div_le_div_of_nonneg_right ?_ hc.le
        linarith only [le_mul_of_one_le_right hB₁.le h₇]
      have h' := mul_le_mul_of_nonneg_left h hG₀
      dsimp only [R]
      linarith only [h']
    have hheight : (M + 1 + B) * ((U (θ n)).height * Q n) ≤ L₁ * Q n := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hunits (θ n)).2.2.2 (by positivity)) hQ₀.le
    have hdist := visit_excursion_bound side hz h₄ g₁ huv hside h₅ hb.le g₂ hc (hG (θ n)) g₄
      hheight g₅ (hcost.trans_lt hNlo)
    refine hfar.not_ge ((dist_coordinates_le n (θ n) (U (θ n)) hl (hunits (θ n)).1 _ z).trans ?_)
    have hQ₂ : ((n : ℕ) : ℝ) ^ ((2 : ℝ) / 3) = Q n * Q n := by
      dsimp only [Q]
      rw [← Real.rpow_add (by positivity)]
      norm_num
    have hd : (l1Dist (if side then u n else v n) z : ℝ) ≤ (R / a + 1) * Q n :=
      (Nat.cast_le.2 hdist.le).trans hNhi
    rw [hQ₂]
    calc
      _ ≤ (2 / l + 1) * ((R / a + 1) * Q n / (Q n * Q n)) := by gcongr
      _ = (2 / l + 1) * (R / a + 1) / Q n := by field_simp
      _ ≤ η := (div_le_iff₀ hQ₀).2 (by rwa [div_le_iff₀' hη] at h₈)

end FPPFluctuations.Landscape.NearGeodesics

end
