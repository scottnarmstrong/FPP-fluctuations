module

public import FPPFluctuations.Landscape.Main.Lattice.Tubepath.Reward
public import FPPFluctuations.Landscape.Main.Lattice.Nodal.Coordinates
public import FPPFluctuations.Frozen.Landscape.Defs.IsSigma
public import FPPFluctuations.Frozen.Landscape.Defs.LatticeUnitsFormula
public import FPPFluctuations.Curvature.Found.Useful.Defs
public import CurvatureVariance.Statements.TimeConstant.IsTimeConstant
public import CurvatureVariance.Statements.Weights.IsIIDWeights
import FPPFluctuations.Landscape.Angles.Readout
import FPPFluctuations.Landscape.Main.Lattice.Cover.Walk
import FPPFluctuations.Landscape.Main.Lattice.Units.Bounds
import FPPFluctuations.Landscape.Main.Lattice.Tight.CompactOpen
import FPPFluctuations.Landscape.Main.Lattice.Compose.Grid
import FPPFluctuations.Landscape.Main.Lattice.Stationary.RoundedShift
import CurvatureVariance.Infra.FPP.Walks
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.PNat.Order

/-! Exhaustion by tubes at an arbitrary starting time: with probability close to one the strip
reward is attained in a tube of large fixed scaled width. Unlike the finite-list version used for
local dependence, the tube reward is explicit, so the edges it uses are visible (landscape.tex,
proof of Corollary 10.3, divergent case). -/

public section

namespace FPPFluctuations.Landscape.Angles

open KPZDirectedLandscape FPPFluctuations.Landscape.Lattice
open CurvatureVariance.Infra.FPP
open MeasureTheory ProbabilityTheory Filter Set CurvatureVariance FPPLattice FPPCurvature
open scoped ENNReal NNReal Topology

private theorem angles_walkReward_append (n : ℕ+) (g : SmoothSlopeCost) (θ : Slope)
    (U : LatticeUnits) (w : Config 1) {u z v : Vertex 1}
    (p : (latticeGraph 1).Walk u z) (q : (latticeGraph 1).Walk z v) :
    km4TubeWalkReward n g θ U w (p.append q) =
      km4TubeWalkReward n g θ U w p + km4TubeWalkReward n g θ U w q := by
  have htc : tangentCost g θ (v - u) = tangentCost g θ (z - u) + tangentCost g θ (v - z) := by
    simp only [tangentCost, Prod.fst_sub, Prod.snd_sub, Pi.sub_apply, Int.cast_sub]
    ring
  simp only [km4TubeWalkReward, htc, walkCost_append, NNReal.coe_add, ← add_div]
  congr 1
  ring

/-- The rounded vertices of a point converge to it in the chart. -/
theorem angles_rounded_tendsto {θ : ℕ+ → Slope} {U : ℕ+ → LatticeUnits} {c : ℝ} (hc : 0 < c)
    (hU : ∀ n, c ≤ (U n).transverse) (x s : ℝ) :
    Tendsto (fun n => latticeCoordinates n (θ n) (U n) (roundedLatticeVertex n (θ n) (U n) x s))
      atTop (𝓝 (x, s)) := by
  let o := OrderIso.pnatIsoNat
  have hn : Tendsto (fun j : ℕ => (((o.symm j : ℕ+) : ℕ) : ℝ)) atTop atTop :=
    (tendsto_natCast_atTop_atTop.comp tendsto_PNat_val_atTop_atTop).comp o.symm.tendsto_atTop
  have h := (km4_rounded_shift_tendsto (θ := fun j => θ (o.symm j)) (U := fun j => U (o.symm j))
    hn hc (fun j => hU (o.symm j)) x s).comp o.tendsto_atTop
  refine h.congr fun n => ?_
  simp only [Function.comp_apply, OrderIso.symm_apply_apply]
  rfl

variable (F : Measure ℝ≥0) [IsProbabilityMeasure F]
  (P : Measure (Config 1)) [IsProbabilityMeasure P]
  (g : SmoothSlopeCost) (ζ : ProbeExponent) (σ : Slope → ℝ)
  (hσ : is_sigma P g ζ σ) (hg₂ : ∀ θ : Slope, 0 < slopeCurvature g θ)
  (hU : UsefulLaw F) (hP : IsIIDWeights P F) (hg : IsTimeConstant P g.1)
  (θ : ℕ+ → Slope)

include hU hP hg

/-- The strip reward between the rounded endpoints of a crossing is bounded in probability. -/
theorem angles_strip_bounded (z : R4up) :
    let U := fun θ : Slope => latticeUnits g σ θ (hσ.2.1 θ) (hg₂ θ)
    let u := fun n => roundedLatticeVertex n (θ n) (U (θ n)) z.1.1 z.1.2.1
    let v := fun n => roundedLatticeVertex n (θ n) (U (θ n)) z.1.2.2.1 z.1.2.2.2
    ∀ ε : ℝ, 0 < ε → ∃ M : ℝ, 0 < M ∧ ∀ᶠ n in atTop, ∃ h : (u n).1 + 2 ≤ (v n).1,
      P {w | M < |stripReward n g (θ n) (U (θ n)) w (u n) (v n) h|} ≤ ENNReal.ofReal ε := by
  intro U u v ε hε
  obtain ⟨c, _, hc, _, hbounds⟩ := km4_unit_bounds P g ζ σ hσ hg₂
  obtain ⟨M, hM, hfield⟩ := angles_eval_bounded
    (fun n => km4_compose_measurable_field n g (θ n) (U (θ n)))
    (km4_lattice_tight F P g ζ σ hσ hg₂ hU hP hg θ) z (ε / 2) (half_pos hε)
  refine ⟨M + ε / 2, by positivity, ?_⟩
  filter_upwards [hfield, angles_strip_readout F P g ζ σ hσ hg₂ hU hP hg θ
    (angles_rounded_tendsto hc (fun n => (hbounds (θ n)).1) _ _)
    (angles_rounded_tendsto hc (fun n => (hbounds (θ n)).1) _ _) (ε / 2) (half_pos hε)]
    with n h₁ h₂
  obtain ⟨h, h₂⟩ := h₂
  refine ⟨h, ?_⟩
  refine (measure_mono fun w hw => ?_).trans ((measure_union_le _ _).trans
    ((add_le_add h₁ h₂).trans_eq ?_))
  · by_contra hcon
    simp only [mem_union, mem_ofPred_eq, not_or, not_lt] at hcon hw
    have := abs_sub_abs_le_abs_sub (stripReward n g (θ n) (U (θ n)) w (u n) (v n) h)
      (latticeField n g (θ n) (U (θ n)) w z)
    linarith only [this, hcon.1, hcon.2, hw]
  · rw [← ENNReal.ofReal_add (half_pos hε).le (half_pos hε).le, add_halves]

/-- The strip reward of a crossing equals the reward of a wide enough tube, with probability
close to one at all large scales. -/
theorem angles_tube_exhaust (z : R4up) :
    let U := fun θ : Slope => latticeUnits g σ θ (hσ.2.1 θ) (hg₂ θ)
    let u := fun n => roundedLatticeVertex n (θ n) (U (θ n)) z.1.1 z.1.2.1
    let v := fun n => roundedLatticeVertex n (θ n) (U (θ n)) z.1.2.2.1 z.1.2.2.2
    ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, 0 < R ∧ ∀ᶠ n in atTop, ∃ h : (u n).1 + 2 ≤ (v n).1,
      P {w | km4TubeReward n g (θ n) (U (θ n)) w (u n) (v n) z.1.1 R ≠
        stripReward n g (θ n) (U (θ n)) w (u n) (v n) h} ≤ ENNReal.ofReal ε := by
  classical
  intro U u v ε hε
  obtain ⟨⟨x, s, y, t⟩, hst⟩ := z
  obtain ⟨l, _, hl, _, hbounds⟩ := km4_unit_bounds P g ζ σ hσ hg₂
  obtain ⟨c, C, hc, hC, hwalk⟩ := km4_linear_walk F P g ζ σ hσ hg₂ hU hP hg
  obtain ⟨M, hM, hstrip⟩ := angles_strip_bounded F P g ζ σ hσ hg₂ hU hP hg θ
    ⟨(x, s, y, t), hst⟩ (ε / 2) (half_pos hε)
  change s < t at hst
  let τ := t - s
  let T := 2 * τ
  let S := T ^ ((2 : ℝ) / 3)
  let H := T ^ ((1 : ℝ) / 3)
  have hτ : 0 < τ := sub_pos.mpr hst
  have hT : 0 < T := by dsimp only [T]; positivity
  have hS : 0 < S := Real.rpow_pos_of_pos hT _
  have hH : 0 < H := Real.rpow_pos_of_pos hT _
  obtain ⟨k, hk₁, hk⟩ : ∃ k : ℕ, 1 ≤ k ∧ C * Real.exp (-(c * k)) ≤ ε / 4 := by
    have h := ((Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_natCast_atTop_atTop.const_mul_atTop hc)).const_mul C)
    rw [mul_zero] at h
    obtain ⟨k, hk, hk'⟩ := ((eventually_ge_atTop 1).and
      (h.eventually_le_const (by positivity : 0 < ε / 4))).exists
    exact ⟨k, hk, hk'⟩
  let K := (k : ℝ) ^ ((1 : ℝ) / 3)
  have hK : 0 < K := Real.rpow_pos_of_pos (by exact_mod_cast hk₁) _
  let D := S * ((2 * C * K ^ 2 + (M + 1) / H) / (c * K))
  let R := |y - x| + 1 + S / 2 + D
  have hD : 0 < D := by dsimp only [D]; positivity
  refine ⟨R, by dsimp only [R]; positivity, ?_⟩
  have hu := angles_rounded_tendsto (θ := θ) (U := fun n => U (θ n)) hl
    (fun n => (hbounds (θ n)).1) x s
  have hv := angles_rounded_tendsto (θ := θ) (U := fun n => U (θ n)) hl
    (fun n => (hbounds (θ n)).1) y t
  have hN : Tendsto (fun n : ℕ+ => ((n : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp tendsto_PNat_val_atTop_atTop
  have hscale := ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 2 / 3)).comp hN)
  filter_upwards [hstrip, hN.eventually_ge_atTop (2 * k / T),
    hscale.eventually_ge_atTop (2 / l),
    hu.fst_nhds.eventually (Metric.closedBall_mem_nhds x (half_pos hS)),
    hv.fst_nhds.eventually (Metric.closedBall_mem_nhds y (half_pos hS)),
    hu.snd_nhds.eventually (Metric.closedBall_mem_nhds s hτ),
    hv.snd_nhds.eventually (Metric.closedBall_mem_nhds t hτ),
    (hv.snd_nhds.sub hu.snd_nhds).eventually_le_const
      (show t - s < T by dsimp only [T, τ] at hτ ⊢; linarith only [hτ])]
    with n hn hkn hmesh hux hvy hus hvt hdt
  obtain ⟨h, hn⟩ := hn
  refine ⟨h, ?_⟩
  rw [Real.dist_eq, abs_le] at hux hvy hus hvt
  have hk₂ : 2 * (k : ℝ) ≤ T * (n : ℕ) := by
    have := (div_le_iff₀ hT).mp hkn
    linarith only [this]
  have hA : 0 < (U (θ n)).transverse * ((n : ℕ) : ℝ) ^ ((2 : ℝ) / 3) :=
    mul_pos (U (θ n)).transverse_pos (Real.rpow_pos_of_pos (by positivity) _)
  have hne : Nonempty (Km4TubePath (u n) (v n)
      (fun z => (latticeCoordinates n (θ n) (U (θ n)) z).1) x R) := by
    refine km4_tube_staircase n (θ n) (U (θ n)) _ _ x y R h ?_
    have : 2 / ((U (θ n)).transverse * ((n : ℕ) : ℝ) ^ ((2 : ℝ) / 3)) ≤ 1 := by
      rw [div_le_one hA]
      have h₁ := (div_le_iff₀ hl).mp hmesh
      rw [mul_comm] at h₁
      exact h₁.trans (mul_le_mul_of_nonneg_right (hbounds (θ n)).1
        (Real.rpow_nonneg (by positivity) _))
    dsimp only [R]
    linarith only [this, hS, hD]
  have hB₁ := hwalk n (θ n) T (x - S / 2) (s - τ) hT k hk₁ hk₂ true
  have hB₂ := hwalk n (θ n) T (y - S / 2) (t - τ) hT k hk₁ hk₂ false
  refine (measure_mono fun w hw => ?_).trans ((measure_union_le _ _).trans
    ((add_le_add hn ((measure_union_le _ _).trans (add_le_add hB₁ hB₂))).trans ?_))
  swap
  · rw [← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by linarith only [hk])
  by_contra hcon
  simp only [mem_union, not_or] at hcon
  obtain ⟨hMw, hw₁, hw₂⟩ := hcon
  have hlow : -(M + 1) < stripReward n g (θ n) (U (θ n)) w (u n) (v n) h := by
    have hMw' : |stripReward n g (θ n) (U (θ n)) w (u n) (v n) h| ≤ M := le_of_not_gt hMw
    linarith only [(abs_le.mp hMw').1]
  refine hw (km4_tube_reward_eq_of_escape_bound n g (θ n) (U (θ n)) w (u n) (v n) x R _ h hne
    hlow fun p hp he => ?_)
  obtain ⟨q, hq, hqR⟩ := he
  have huv : (u n).1 ≤ (v n).1 := (le_add_of_nonneg_right (by norm_num)).trans h
  obtain ⟨hq₁, hq₂⟩ := km4_tube_support_in_strip huv p hp q hq
  have hn₀ : 0 < ((n : ℕ) : ℝ) := by positivity
  let f := latticeCoordinates n (θ n) (U (θ n))
  have ht₁ : (f (u n)).2 ≤ (f q).2 :=
    div_le_div_of_nonneg_right (by exact_mod_cast hq₁) hn₀.le
  have ht₂ : (f q).2 ≤ (f (v n)).2 :=
    div_le_div_of_nonneg_right (by exact_mod_cast hq₂) hn₀.le
  change (f (v n)).2 - (f (u n)).2 ≤ T at hdt
  have hTτ : T = 2 * τ := rfl
  have hux' : (f (u n)).1 ∈ Icc (x - S / 2) (x - S / 2 + S) := by
    have h₁ : -(S / 2) ≤ (f (u n)).1 - x ∧ (f (u n)).1 - x ≤ S / 2 := hux
    constructor <;> linarith only [h₁.1, h₁.2]
  have hvy' : (f (v n)).1 ∈ Icc (y - S / 2) (y - S / 2 + S) := by
    have h₁ : -(S / 2) ≤ (f (v n)).1 - y ∧ (f (v n)).1 - y ≤ S / 2 := hvy
    constructor <;> linarith only [h₁.1, h₁.2]
  have hus' : (f (u n)).2 ∈ Icc (s - τ) (s - τ + T) := by
    have h₁ : -τ ≤ (f (u n)).2 - s ∧ (f (u n)).2 - s ≤ τ := hus
    constructor <;> linarith only [h₁.1, h₁.2, hTτ]
  have hvt' : (f (v n)).2 ∈ Icc (t - τ) (t - τ + T) := by
    have h₁ : -τ ≤ (f (v n)).2 - t ∧ (f (v n)).2 - t ≤ τ := hvt
    constructor <;> linarith only [h₁.1, h₁.2, hTτ]
  have e₁ : km4TubeWalkReward n g (θ n) (U (θ n)) w (p.takeUntil q hq) ≤
      H * (C * K ^ 2 - c * K * |(f (u n)).1 - (f q).1| / S) := by
    by_contra hlt
    exact hw₁ ⟨u n, q, p.takeUntil q hq, hux', hus', sub_nonneg.mpr ht₁,
      (sub_le_sub_right ht₂ _).trans hdt, not_le.mp hlt⟩
  have e₂ : km4TubeWalkReward n g (θ n) (U (θ n)) w (p.dropUntil q hq) ≤
      H * (C * K ^ 2 - c * K * |(f q).1 - (f (v n)).1| / S) := by
    by_contra hlt
    exact hw₂ ⟨q, v n, p.dropUntil q hq, hvy', hvt', sub_nonneg.mpr ht₂,
      (sub_le_sub_left ht₁ _).trans hdt, not_le.mp hlt⟩
  rw [← p.take_spec hq, angles_walkReward_append]
  have hfar : D ≤ |(f (u n)).1 - (f q).1| := by
    have h₁ := abs_sub_le (f q).1 (f (u n)).1 x
    have h₂ : |(f (u n)).1 - x| ≤ S / 2 := abs_le.mpr hux
    rw [abs_sub_comm (f q).1 (f (u n)).1] at h₁
    have h₃ : |y - x| + 1 + S / 2 + D < |(f q).1 - x| := hqR
    linarith only [h₁, h₂, h₃, abs_nonneg (y - x)]
  have hgain : 2 * C * K ^ 2 + (M + 1) / H ≤ c * K * |(f (u n)).1 - (f q).1| / S := by
    rw [le_div_iff₀ hS]
    calc
      _ = c * K * D := by dsimp only [D]; field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hfar (by positivity)
  have hpos : 0 ≤ c * K * |(f q).1 - (f (v n)).1| / S := by positivity
  have hsum := mul_le_mul_of_nonneg_left hgain hH.le
  have hsum' := mul_nonneg hH.le hpos
  have hcancel : H * ((M + 1) / H) = M + 1 := mul_div_cancel₀ _ hH.ne'
  rw [mul_add, hcancel] at hsum
  rw [mul_sub] at e₁ e₂
  linarith only [e₁, e₂, hsum, hsum']

end FPPFluctuations.Landscape.Angles

end
