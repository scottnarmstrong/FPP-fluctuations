module

public import FPPFluctuations.Landscape.Main.Lattice.Strip.Reward
public import FPPFluctuations.Landscape.Main.Lattice.Units.Box
public import FPPFluctuations.Landscape.Main.Lattice.Nodal.Coordinates
public import FPPFluctuations.Frozen.Landscape.Defs.IsSigma
public import FPPFluctuations.Frozen.Landscape.Defs.LatticeUnitsFormula
public import FPPFluctuations.Curvature.Found.Useful.Defs
import FPPFluctuations.Curvature.Profile.Strip.Finw08
import FPPFluctuations.Landscape.Main.Lattice.Units.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Int.Interval
import Mathlib.Data.Fintype.Pi

/-! Uniform replacement of unrestricted rewards on nodal boxes (ls:897). -/

public section

namespace FPPFluctuations.Landscape.Lattice

open MeasureTheory ProbabilityTheory Filter Set CurvatureVariance FPPLattice FPPCurvature
open scoped ENNReal NNReal Topology

private theorem strip_box_coordinates (n : ℕ+) (θ : Slope) (U : LatticeUnits)
    (u : Vertex 1) (R T C : ℝ) (hC : U.transverse ≤ C)
    (hx : |(latticeCoordinates n θ U u).1| ≤ R)
    (ht : |(latticeCoordinates n θ U u).2| ≤ T) :
    let N := ((n : ℕ) : ℝ)
    |(u.1 : ℝ)| ≤ |T| * N ∧
    |(u.2 0 : ℝ) - (θ : ℝ) * u.1| ≤ |R| * C * N ∧
    |(u.2 0 : ℝ)| ≤ (|R| * C + |T|) * N := by
  let N := ((n : ℕ) : ℝ)
  let a := U.transverse * N ^ ((2 : ℝ) / 3)
  have hN : 0 < N := by dsimp [N]; positivity
  have hN₁ : 1 ≤ N := by
    change (1 : ℝ) ≤ ((n : ℕ) : ℝ)
    exact_mod_cast (Nat.one_le_iff_ne_zero.mpr n.pos.ne')
  have ha : 0 < a := mul_pos U.transverse_pos (Real.rpow_pos_of_pos hN _)
  have hpow : N ^ ((2 : ℝ) / 3) ≤ N := by
    calc
      _ ≤ N ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN₁ (by norm_num)
      _ = N := Real.rpow_one N
  have haC : a ≤ C * N :=
    mul_le_mul hC hpow (Real.rpow_nonneg hN.le _) (U.transverse_pos.le.trans hC)
  change |(u.1 : ℝ) / N| ≤ T at ht
  change |((u.2 0 : ℝ) - (θ : ℝ) * u.1) / a| ≤ R at hx
  rw [abs_div, abs_of_pos hN] at ht
  rw [abs_div, abs_of_pos ha] at hx
  have hc := (div_le_iff₀ hN).mp (ht.trans (le_abs_self T))
  have ho := ((div_le_iff₀ ha).mp (hx.trans (le_abs_self R))).trans
    (mul_le_mul_of_nonneg_left haC (abs_nonneg R))
  rw [← mul_assoc] at ho
  have hs : |(θ : ℝ)| ≤ 1 := abs_le.mpr θ.2
  have hh : |(θ : ℝ) * u.1| ≤ |T| * N := by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_right hs (abs_nonneg _)).trans (by simpa only [one_mul] using hc)
  refine ⟨hc, ho, ?_⟩
  calc
    |(u.2 0 : ℝ)| ≤ |(u.2 0 : ℝ) - (θ : ℝ) * u.1| + |(θ : ℝ) * u.1| := by
      simpa only [sub_add_cancel] using abs_add_le ((u.2 0 : ℝ) - (θ : ℝ) * u.1) ((θ : ℝ) * u.1)
    _ ≤ _ := by rw [add_mul]; exact add_le_add ho hh

private theorem strip_box_chord (n : ℕ+) (θ : Slope) (U : LatticeUnits)
    (u v : Vertex 1) (h : u.1 < v.1) (R T δ C : ℝ) (hδ : 0 < δ)
    (hC : U.transverse ≤ C) (hb : latticePairPoint n θ U u v h ∈ latticeBox R T δ) :
    |((v.2 0 - u.2 0 : ℤ) : ℝ)| ≤ (1 + 2 * |R| * C / δ) * (v.1 - u.1 : ℤ) := by
  obtain ⟨hx, hy, hs, ht, hgap⟩ := hb
  obtain ⟨_, hu, _⟩ := strip_box_coordinates n θ U u R T C hC hx hs
  obtain ⟨_, hv, _⟩ := strip_box_coordinates n θ U v R T C hC hy ht
  let N := ((n : ℕ) : ℝ)
  have hN : 0 < N := by dsimp [N]; positivity
  change δ ≤ (v.1 : ℝ) / N - (u.1 : ℝ) / N at hgap
  rw [← sub_div] at hgap
  have hd := (le_div_iff₀ hN).mp hgap
  have hcoef : 0 ≤ 2 * |R| * C / δ :=
    div_nonneg (mul_nonneg (by positivity) (U.transverse_pos.le.trans hC)) hδ.le
  have hres : 2 * |R| * C * N ≤ (2 * |R| * C / δ) * ((v.1 : ℝ) - u.1) := by
    calc
      _ = (2 * |R| * C / δ) * (δ * N) := by field_simp [hδ.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_left hd hcoef
  have hslope : |(θ : ℝ)| ≤ 1 := abs_le.mpr θ.2
  have hpos : 0 ≤ (v.1 : ℝ) - u.1 := sub_nonneg.mpr (by exact_mod_cast h.le)
  push_cast
  let dv := (v.2 0 : ℝ) - (θ : ℝ) * v.1
  let du := (u.2 0 : ℝ) - (θ : ℝ) * u.1
  rw [show (v.2 0 : ℝ) - u.2 0 = (dv - du) + (θ : ℝ) * ((v.1 : ℝ) - u.1) by
    dsimp [dv, du]; ring]
  calc
    _ ≤ (|dv| + |du|) + |(θ : ℝ) * ((v.1 : ℝ) - u.1)| :=
      (abs_add_le _ _).trans (add_le_add (abs_sub _ _) le_rfl)
    _ ≤ 2 * |R| * C * N + ((v.1 : ℝ) - u.1) := by
      rw [abs_mul, abs_of_nonneg hpos]
      apply add_le_add
      · linarith only [add_le_add hv hu]
      · simpa only [one_mul] using mul_le_mul_of_nonneg_right hslope hpos
    _ ≤ _ := by rw [add_mul, one_mul]; exact (add_le_add hres le_rfl).trans_eq (add_comm _ _)

private theorem strip_polynomial_tail (a c C β D : ℝ)
    (ha : 0 < a) (hc : 0 < c) (hβ : 0 < β) :
    Tendsto (fun n : ℕ+ => ENNReal.ofReal
      ((D * ((n : ℕ) : ℝ)) ^ 4 * (C * Real.exp (-(c *
        (a * ((n : ℕ) : ℝ) ^ ((1 : ℝ) / 3)) ^ β))))) atTop (𝓝 0) := by
  let p : ℝ := β / 3
  have hp : 0 < p := by dsimp [p]; positivity
  have hN : Tendsto (fun n : ℕ+ => ((n : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp tendsto_PNat_val_atTop_atTop
  have hX := (tendsto_rpow_atTop hp).comp hN
  have ht := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (4 / p)
    (c * a ^ β) (mul_pos hc (Real.rpow_pos_of_pos ha _))).comp hX).const_mul (D ^ 4 * C)
  rw [mul_zero] at ht
  have heq (n : ℕ+) :
      D ^ 4 * C * ((((n : ℕ) : ℝ) ^ p) ^ (4 / p) *
        Real.exp (-(c * a ^ β) * ((n : ℕ) : ℝ) ^ p)) =
      (D * ((n : ℕ) : ℝ)) ^ 4 * (C * Real.exp (-(c *
        (a * ((n : ℕ) : ℝ) ^ ((1 : ℝ) / 3)) ^ β))) := by
    have hN₀ : 0 ≤ ((n : ℕ) : ℝ) := by positivity
    rw [← Real.rpow_mul hN₀, show p * (4 / p) = ((4 : ℕ) : ℝ) by push_cast; field_simp [hp.ne'],
      Real.rpow_natCast, Real.mul_rpow ha.le (Real.rpow_nonneg hN₀ _), ← Real.rpow_mul hN₀,
      show (1 : ℝ) / 3 * β = p by dsimp [p]; ring, mul_pow]
    ring_nf
  have hout := ENNReal.continuous_ofReal.continuousAt.tendsto.comp ht
  simpa only [Function.comp_def, ENNReal.ofReal_zero, heq] using hout

/-- Uniform replacement in probability over forward lattice pairs in a positive-gap box. -/
theorem km4_strip_replacement
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (g : SmoothSlopeCost) (ζ : ProbeExponent) (σ : Slope → ℝ)
    (hσ : is_sigma P g ζ σ) (hg₂ : ∀ θ : Slope, 0 < slopeCurvature g θ)
    (θ : ℕ+ → Slope)
    (_hU : UsefulLaw F) (_hP : IsIIDWeights P F)
    (_hg : IsTimeConstant P g.1) (R T δ ε : ℝ) (_hδ : 0 < δ) (_hε : 0 < ε) :
    let U := fun θ : Slope => latticeUnits g σ θ (hσ.2.1 θ) (hg₂ θ)
    Tendsto (fun n : ℕ+ => P {w | ∃ (u v : Vertex 1) (h : u.1 + 2 ≤ v.1)
      (h' : u.1 < v.1), latticePairPoint n (θ n) (U (θ n)) u v h' ∈ latticeBox R T δ ∧
      ε < |stripReward n g (θ n) (U (θ n)) w u v h -
        latticeReward n g (θ n) (U (θ n)) w u v|}) atTop (𝓝 0) := by
  classical
  let U := fun θ : Slope => latticeUnits g σ θ (hσ.2.1 θ) (hg₂ θ)
  change Tendsto _ atTop (𝓝 0)
  obtain ⟨b, M, hb, hM, hU⟩ := km4_unit_bounds P g ζ σ hσ hg₂
  let A := 1 + 2 * |R| * M / δ
  obtain ⟨c, C, β, hc, hC, hβ, htail⟩ :=
    measure_stripTime_sub_passageTime_stretched_of_useful F _hU P _hP g.1 _hg A
  let K : ℤ := ⌈1 + |R| * M + |T|⌉
  have hK : 1 + |R| * M + |T| ≤ (K : ℝ) := Int.le_ceil _
  have hK₀ : (0 : ℤ) ≤ K := by
    exact_mod_cast (show (0 : ℝ) ≤ (K : ℝ) from (by positivity : 0 ≤ 1 + |R| * M + |T|).trans hK)
  let D := 2 * (K : ℝ) + 1
  let a := ε * b
  have ha : 0 < a := mul_pos _hε hb
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (strip_polynomial_tail a c C β D ha hc hβ)
  · exact Eventually.of_forall fun _ => bot_le
  · have hNlim : Tendsto (fun n : ℕ+ => ((n : ℕ) : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp tendsto_PNat_val_atTop_atTop
    have hth : Tendsto (fun n : ℕ+ => a * ((n : ℕ) : ℝ) ^ ((1 : ℝ) / 3)) atTop atTop :=
      ((tendsto_rpow_atTop (by norm_num : 0 < (1 : ℝ) / 3)).comp hNlim).const_mul_atTop ha
    filter_upwards [hth.eventually_ge_atTop 1] with n hn
    let N := ((n : ℕ) : ℝ)
    -- An enclosing square per endpoint gives a sufficient polynomial count.
    let B : ℤ := K * (n : ℕ)
    let I := Finset.Icc (-B) B
    let idx := Fin 4 → ↥I
    let tau := a * N ^ ((1 : ℝ) / 3)
    let p := ENNReal.ofReal (C * Real.exp (-(c * tau ^ β)))
    let left (i : idx) := vtx (i 0).1 (i 1).1
    let right (i : idx) := vtx (i 2).1 (i 3).1
    let E (i : idx) := {w : Config 1 | (left i).1 + 2 ≤ (right i).1 ∧
      |(((right i).2 0 - (left i).2 0 : ℤ) : ℝ)| ≤ A * ((right i).1 - (left i).1 : ℤ) ∧
      tau < (stripTime (left i).1 (right i).1 w (left i) (right i)).toReal -
        (passageTime w (left i) (right i) : ℝ)}
    have hE (i : idx) : P (E i) ≤ p := by
      by_cases hg : (left i).1 + 2 ≤ (right i).1
      · by_cases hs : |(((right i).2 0 - (left i).2 0 : ℤ) : ℝ)| ≤
            A * ((right i).1 - (left i).1 : ℤ)
        · exact (measure_mono (fun _ hw => hw.2.2)).trans
            (htail (left i) (right i) hg hs tau hn)
        · have he : E i = ∅ := by
            ext w
            exact ⟨fun hw => hs hw.2.1, False.elim⟩
          rw [he, measure_empty]
          exact bot_le
      · simp [E, hg]
    have hN₁ : 1 ≤ N := by
      change (1 : ℝ) ≤ ((n : ℕ) : ℝ)
      exact_mod_cast (Nat.one_le_iff_ne_zero.mpr n.pos.ne')
    have hB : 0 ≤ B := mul_nonneg hK₀ (Int.natCast_nonneg _)
    have hcard : (Fintype.card idx : ℝ) ≤ (D * N) ^ 4 := by
      have hI : (I.card : ℤ) = B + 1 - (-B) :=
        Int.card_Icc_of_le (-B) B (by omega)
      have hr : (I.card : ℝ) = 2 * (K : ℝ) * N + 1 := by
        have hcast := congrArg (fun x : ℤ => (x : ℝ)) hI
        push_cast at hcast
        dsimp [B, N] at hcast ⊢
        push_cast at hcast
        linarith only [hcast]
      rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe, Nat.cast_pow, hr]
      exact pow_le_pow_left₀ (by positivity) (by dsimp [D]; linarith only [hN₁]) _
    have hmem {j : ℤ} (hj : |(j : ℝ)| ≤ (|R| * M + |T|) * N) : j ∈ I := by
      have hle : |(j : ℝ)| ≤ (B : ℝ) := hj.trans (by
        dsimp [B]
        push_cast
        exact mul_le_mul_of_nonneg_right (by linarith only [hK]) (zero_le_one.trans hN₁))
      obtain ⟨hl, hh⟩ := abs_le.mp hle
      exact Finset.mem_Icc.mpr ⟨by exact_mod_cast hl, by exact_mod_cast hh⟩
    calc
      _ ≤ P (⋃ i : idx, E i) := by
        apply measure_mono
        rintro w ⟨u, v, hg, hg', hbox, herror⟩
        have hchord := strip_box_chord n (θ n) (U (θ n)) u v hg' R T δ M _hδ
          (hU (θ n)).2.1 hbox
        obtain ⟨hx, hy, hs, ht, _⟩ := hbox
        obtain ⟨hu₁, _, hu₂⟩ := strip_box_coordinates n (θ n) (U (θ n)) u R T M
          (hU (θ n)).2.1 hx hs
        obtain ⟨hv₁, _, hv₂⟩ := strip_box_coordinates n (θ n) (U (θ n)) v R T M
          (hU (θ n)).2.1 hy ht
        have hc₁ : |T| * N ≤ (|R| * M + |T|) * N :=
          mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) (zero_le_one.trans hN₁)
        let i : idx := ![⟨u.1, hmem (hu₁.trans hc₁)⟩, ⟨u.2 0, hmem hu₂⟩,
          ⟨v.1, hmem (hv₁.trans hc₁)⟩, ⟨v.2 0, hmem hv₂⟩]
        have hvtx (s : Vertex 1) : vtx s.1 (s.2 0) = s := by
          apply Prod.ext
          · rfl
          · funext j
            fin_cases j
            rfl
        have hl : left i = u := hvtx u
        have hr : right i = v := hvtx v
        refine mem_iUnion.mpr ⟨i, ?_⟩
        dsimp only [E]
        rw [hl, hr]
        refine ⟨hg, hchord, ?_⟩
        rw [km4_abs_stripReward_sub] at herror
        have hpow : 0 < N ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos (zero_lt_one.trans_le hN₁) _
        apply lt_of_le_of_lt _ ((lt_div_iff₀ (mul_pos (U (θ n)).height_pos hpow)).mp herror)
        dsimp [tau, a]
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hU (θ n)).2.2.1 _hε.le) hpow.le
      _ ≤ ∑' i : idx, P (E i) := measure_iUnion_le _
      _ ≤ ∑' _ : idx, p := ENNReal.tsum_le_tsum hE
      _ = (Fintype.card idx : ℝ≥0∞) * p := by rw [tsum_fintype, Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
      _ ≤ _ := by
        rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity : 0 ≤ (Fintype.card idx : ℝ))]
        exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hcard (by dsimp [tau]; positivity))

end FPPFluctuations.Landscape.Lattice
