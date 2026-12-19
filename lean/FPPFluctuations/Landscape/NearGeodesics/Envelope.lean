module

public import FPPFluctuations.Landscape.NearGeodesics.Walks
public import FPPFluctuations.Frozen.Landscape.Defs.IsSigma
public import FPPFluctuations.Frozen.Landscape.Defs.LatticeUnitsFormula
public import FPPFluctuations.Curvature.Found.Useful.Defs
public import CurvatureVariance.Statements.Weights.IsIIDWeights
public import CurvatureVariance.Statements.TimeConstant.IsTimeConstant
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.PNat.Order
import FPPFluctuations.Landscape.Main.Lattice.Cover.Walk

/-! Simultaneous upper envelopes for the rewards of all walks from, or into, a site converging
in scaled coordinates (`eq:walk`, landscape.tex lines 1116–1122). -/

public section

open MeasureTheory ProbabilityTheory Filter Set CurvatureVariance FPPLattice FPPCurvature
open scoped ENNReal NNReal Topology

namespace FPPFluctuations.Landscape.NearGeodesics

open FPPFluctuations.Landscape.Lattice

/-- Some walk with start (or end) `o`, going forward by a time in `[0, τ]`, beats the envelope
`B - b |Δx|`. -/
@[expose] def envelopeBad (n : ℕ+) (g : SmoothSlopeCost) (θ : Slope) (U : LatticeUnits)
    (side : Bool) (o : Vertex 1) (τ B b : ℝ) : Set (Config 1) :=
  {w | ∃ (u v : Vertex 1) (p : (latticeGraph 1).Walk u v), (if side then u else v) = o ∧
    0 ≤ (latticeCoordinates n θ U v).2 - (latticeCoordinates n θ U u).2 ∧
    (latticeCoordinates n θ U v).2 - (latticeCoordinates n θ U u).2 ≤ τ ∧
    B - b * |(latticeCoordinates n θ U u).1 - (latticeCoordinates n θ U v).1| <
      walkReward n g θ U w p}

theorem eventually_exp_le {C c ε : ℝ} (hc : 0 < c) (hε : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, C * Real.exp (-(c * k)) ≤ ε := by
  have h := (Real.tendsto_exp_neg_atTop_nhds_zero.comp
    (tendsto_natCast_atTop_atTop.const_mul_atTop hc)).const_mul C
  rw [mul_zero] at h
  exact h.eventually_le_const hε

theorem tendsto_pnat_coe_real : Tendsto (fun n : ℕ+ => ((n : ℕ) : ℝ)) atTop atTop :=
  tendsto_natCast_atTop_atTop.comp tendsto_PNat_val_atTop_atTop

/-- With a constant `B` depending only on the probability, the envelope holds with any slope,
once the duration is small. This is the prefix bound `δ^{1/3} Z`. -/
theorem exists_envelope
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (g : SmoothSlopeCost) (ζ : ProbeExponent) (σ : Slope → ℝ)
    (hσ : is_sigma P g ζ σ) (hg₂ : ∀ θ : Slope, 0 < slopeCurvature g θ)
    (hU : UsefulLaw F) (hP : IsIIDWeights P F) (hg : IsTimeConstant P g.1)
    (θ : ℕ+ → Slope) {ε : ℝ} (hε : 0 < ε) :
    let U := fun θ : Slope => latticeUnits g σ θ (hσ.2.1 θ) (hg₂ θ)
    ∃ D K : ℝ, 0 < D ∧ 0 < K ∧ ∀ (side : Bool) (o : ℕ+ → Vertex 1) (q : ℝ × ℝ),
      Tendsto (fun n => latticeCoordinates n (θ n) (U (θ n)) (o n)) atTop (𝓝 q) →
      ∀ τ : ℝ, 0 < τ → ∀ᶠ n in atTop,
        P (envelopeBad n g (θ n) (U (θ n)) side (o n) τ (τ ^ ((1 : ℝ) / 3) * D)
          (τ ^ ((1 : ℝ) / 3) * K / τ ^ ((2 : ℝ) / 3))) ≤ ENNReal.ofReal ε := by
  intro U
  obtain ⟨c, C, hc, hC, hwalk⟩ := km4_linear_walk F P g ζ σ hσ hg₂ hU hP hg
  obtain ⟨k, hk, hkε⟩ :=
    ((eventually_ge_atTop 1).and (eventually_exp_le (C := C) hc hε)).exists
  have hk₀ : (0 : ℝ) < k := by exact_mod_cast hk
  have hK : 0 < (k : ℝ) ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos hk₀ _
  refine ⟨C * ((k : ℝ) ^ ((1 : ℝ) / 3)) ^ 2, c * (k : ℝ) ^ ((1 : ℝ) / 3), by positivity,
    by positivity, ?_⟩
  intro side o q ho τ hτ
  let S := τ ^ ((2 : ℝ) / 3)
  have hS : 0 < S := Real.rpow_pos_of_pos hτ _
  filter_upwards [tendsto_pnat_coe_real.eventually_ge_atTop (2 * (k : ℝ) / τ),
    ho.fst_nhds.eventually (Icc_mem_nhds (a := q.1 - S / 2) (b := q.1 + S / 2)
      (by linarith only [hS]) (by linarith only [hS])),
    ho.snd_nhds.eventually (Icc_mem_nhds (a := q.2 - τ / 2) (b := q.2 + τ / 2)
      (by linarith only [hτ]) (by linarith only [hτ]))] with n hn hx hy
  have hs : 2 * (k : ℝ) ≤ τ * (n : ℕ) := by
    rw [mul_comm τ]
    exact (div_le_iff₀ hτ).mp hn
  refine (measure_mono ?_).trans ((hwalk n (θ n) τ (q.1 - S / 2) (q.2 - τ / 2) hτ k hk hs
    side).trans (ENNReal.ofReal_le_ofReal hkε))
  rintro w ⟨u, v, p, ho', h₀, h₁, hbad⟩
  refine ⟨u, v, p, ?_, ?_, h₀, h₁, ?_⟩
  · rw [ho']
    exact ⟨hx.1, by linarith only [hx.2]⟩
  · rw [ho']
    exact ⟨hy.1, by linarith only [hy.2]⟩
  · refine lt_of_eq_of_lt ?_ hbad
    ring

/-- The slope of the envelope is arbitrarily large for small durations. -/
theorem exists_steep_duration {K b T : ℝ} (hK : 0 < K) (hT : 0 < T) :
    ∃ τ : ℝ, 0 < τ ∧ τ ≤ T ∧ τ ≤ 1 ∧ b ≤ τ ^ ((1 : ℝ) / 3) * K / τ ^ ((2 : ℝ) / 3) := by
  have h : Tendsto (fun τ : ℝ => K * τ ^ (-(1 / 3) : ℝ)) (𝓝[>] 0) atTop :=
    (tendsto_rpow_neg_nhdsGT_zero (by norm_num)).const_mul_atTop hK
  obtain ⟨τ, hb, hτT⟩ := ((h.eventually_ge_atTop b).and
    (Ioc_mem_nhdsGT (lt_min hT one_pos))).exists
  have hτ : 0 < τ := hτT.1
  refine ⟨τ, hτ, hτT.2.trans (min_le_left _ _), hτT.2.trans (min_le_right _ _), hb.trans_eq ?_⟩
  rw [show (-(1 / 3) : ℝ) = 1 / 3 - 2 / 3 by norm_num, Real.rpow_sub hτ]
  ring

end FPPFluctuations.Landscape.NearGeodesics

end
