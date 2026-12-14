module

public import FPPFluctuations.Landscape.Main.Lattice.Length.Domain
import FPPFluctuations.Landscape.Main.Lattice.Flattail.Interpolation
import FPPFluctuations.Landscape.Main.Lattice.Flattail.Nodes
import FPPFluctuations.Landscape.Main.Lattice.Length.Crossings
import FPPFluctuations.Landscape.Main.Lattice.Walk.Tail
import FPPFluctuations.Landscape.Main.Lattice.Hits.Tilted
import FPPFluctuations.Frozen.Landscape.Defs.TangentCost
import Mathlib.Data.Int.Interval
import FPPFluctuations.Lattice.CorContact.Measurable
import FPPFluctuations.Lattice.CorChart.PassageTime
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Probability.Moments.Variance

/-! Moment estimates on the pair locus and control of the contribution of
exceptional configurations in landscape.tex line 856. -/

public section

open MeasureTheory ProbabilityTheory Filter Set CurvatureVariance FPPLattice FPPCurvature
open scoped ENNReal NNReal Topology

namespace FPPFluctuations.Landscape.Lattice

/-- An ambient measurable representative of a centered nodal profile. -/
@[expose] noncomputable def km4LengthCentered (g : SmoothSlopeCost) (q : ℝ)
    (N : ℕ+) (i : ℤ) (w : Config 1) : ℝ :=
  (corLinearExit 0 (N : ℕ) q i w).toReal - (N : ℕ) * dualSlopeCost g.1 q

theorem km4_measurable_lengthCentered (g : SmoothSlopeCost) (q : ℝ) (N : ℕ+) (i : ℤ) :
    Measurable (km4LengthCentered g q N i) :=
  (measurable_corExit 0 (N : ℕ) (fun j => -(q * ((j : ℝ) - i))) (corVtx 0 0 i)).ereal_toReal.sub_const _

/-- Transfer the FLATTAIL bound to the ambient representative. -/
theorem km4_length_centered_tails
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (hU : UsefulLaw F) (hP : IsIIDWeights P F) (g : SmoothSlopeCost) (hg : IsTimeConstant P g.1) :
    ∃ c C β : ℝ, 0 < c ∧ 0 < C ∧ 0 < β ∧
      ∀ (θ : Slope) (N : ℕ+) (i : ℤ) (z : ℝ), 1 ≤ z →
        P {w | z * ((N : ℕ) : ℝ) ^ ((1 : ℝ) / 3) <
          |km4LengthCentered g (slopeTilt g θ) N i w|} ≤
          ENNReal.ofReal (C * Real.exp (-(c * z ^ β))) := by
  obtain ⟨c, C, β, hc, hC, hβ, htail⟩ := km4_flat_profile_tails F P hU hP g hg
  refine ⟨c, C, β, hc, hC, hβ, fun θ N i z hz => ?_⟩
  let q := slopeTilt g θ
  have hθ : |(θ : ℝ)| ≤ 5 / 4 := (abs_le.mpr θ.property).trans (by norm_num)
  obtain ⟨hL, hfull, _, _⟩ := km4_flat_profile_domain F P hU hP g hg θ hθ N
  change MeasurableSet (flatProfileLocus N q) at hL
  change (∀ᵐ w ∂P, w ∈ flatProfileLocus N q) at hfull
  let Q := P.comap (Subtype.val : flatProfileLocus N q → Config 1)
  have hmap : Q.map Subtype.val = P := by
    dsimp only [Q]
    rw [map_comap_subtype_coe hL, Measure.restrict_eq_self_of_ae_mem hfull]
  let E : Set (Config 1) := {w | z * ((N : ℕ) : ℝ) ^ ((1 : ℝ) / 3) <
      |km4LengthCentered g q N i w|}
  have hE : MeasurableSet E :=
    measurableSet_lt measurable_const (continuous_abs.measurable.comp
      (km4_measurable_lengthCentered g q N i))
  change P E ≤ _
  rw [← hmap, Measure.map_apply measurable_subtype_coe hE]
  have heq : Subtype.val ⁻¹' E = {w : flatProfileLocus N q |
      z * ((N : ℕ) : ℝ) ^ ((1 : ℝ) / 3) <
        |flatProfilePath N q w i - (N : ℕ) * dualSlopeCost g.1 q|} := by
    ext w
    simp only [mem_preimage, E, mem_ofPred_eq, km4LengthCentered, km4_length_profile_node]
  rw [heq]
  exact (htail θ hθ N z hz).1 i

/-- Uniform second moments from stretched exponential tails. -/
theorem km4_length_second_moment {Ω : Type*} [MeasurableSpace Ω]
    {c C β : ℝ} (hc : 0 < c) (hC : 0 < C) (hβ : 0 < β) :
    ∃ K : ℝ, 0 < K ∧ ∀ (P : Measure Ω) [IsProbabilityMeasure P]
      (X : Ω → ℝ), Measurable X → ∀ r : ℝ, 0 < r →
      (∀ z : ℝ, 1 ≤ z → P {w | z * r < |X w|} ≤
        ENNReal.ofReal (C * Real.exp (-(c * z ^ β)))) →
      MemLp X 2 P ∧ (∫ w, X w ^ 2 ∂P) ≤ (K * r) ^ 2 := by
  let L := max C (Real.exp c)
  let G (x : ℝ) := L * Real.exp (-(c * x ^ β)) * (2 * x)
  have hG : IntegrableOn G (Ioi 0) := by
    have h := (integrableOn_rpow_mul_exp_neg_mul_rpow
      (s := 1) (by norm_num) hβ hc).const_mul (2 * L)
    refine h.congr ?_
    exact Eventually.of_forall fun x => by
      simp only [G, Real.rpow_one, neg_mul]
      ring
  have hG₀ : 0 ≤ᵐ[volume.restrict (Ioi 0)] G := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx₀ : 0 < x := hx
    dsimp [G, L]
    positivity
  let D := ∫ x in Ioi (0 : ℝ), G x
  have hD : 0 ≤ D := integral_nonneg_of_ae hG₀
  let K := Real.sqrt (D + 1)
  have hK : 0 < K := Real.sqrt_pos.mpr (by linarith)
  refine ⟨K, hK, fun P _ X hX r hr htail => ?_⟩
  let Y (w : Ω) := |X w| / r
  have hY : Measurable Y := (continuous_abs.measurable.comp hX).div_const r
  have hY₀ (w : Ω) : 0 ≤ Y w := div_nonneg (abs_nonneg _) hr.le
  have hbound (x : ℝ) (hx : 0 < x) :
      P {w | x < Y w} ≤ ENNReal.ofReal (L * Real.exp (-(c * x ^ β))) := by
    by_cases h : 1 ≤ x
    · have hset : {w | x < Y w} = {w | x * r < |X w|} := by
        ext w
        exact lt_div_iff₀ hr
      rw [hset]
      exact (htail x h).trans (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_nonneg _)))
    · refine prob_le_one.trans ?_
      rw [← ENNReal.ofReal_one]
      apply ENNReal.ofReal_le_ofReal
      have hxβ : x ^ β ≤ 1 := by
        simpa only [Real.one_rpow] using Real.rpow_le_rpow hx.le (le_of_not_ge h) hβ.le
      calc
        1 ≤ Real.exp (c + -(c * x ^ β)) := Real.one_le_exp_iff.mpr (by
          linarith only [mul_le_mul_of_nonneg_left hxβ hc.le])
        _ = Real.exp c * Real.exp (-(c * x ^ β)) := Real.exp_add _ _
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_nonneg _)
  have hprimitive (y : ℝ) : (∫ x in (0 : ℝ)..y, 2 * x) = y ^ 2 := by
    rw [intervalIntegral.integral_const_mul,
      show (fun x : ℝ => x) = fun x => x ^ (1 : ℕ) by simp only [pow_one], integral_pow]
    norm_num
    ring
  have hYsq : (∫⁻ w, ENNReal.ofReal (Y w ^ 2) ∂P) ≤ ENNReal.ofReal D := by
    simp_rw [← hprimitive]
    rw [lintegral_comp_eq_lintegral_meas_lt_mul P (ae_of_all _ hY₀) hY.aemeasurable
      (fun x _ => (show Continuous (fun x : ℝ => 2 * x) by fun_prop).intervalIntegrable _ _)
      (by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
        have hx₀ : 0 < x := hx
        positivity)]
    have hGfin := (lintegral_ofReal_ne_top_iff_integrable hG.aestronglyMeasurable hG₀).mpr hG
    dsimp only [D]
    rw [integral_eq_lintegral_of_nonneg_ae hG₀ hG.aestronglyMeasurable, ENNReal.ofReal_toReal hGfin]
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx₀ : 0 < x := hx
    change P {w | x < Y w} * ENNReal.ofReal (2 * x) ≤ ENNReal.ofReal (G x)
    dsimp only [G]
    rw [ENNReal.ofReal_mul (show 0 ≤ L * Real.exp (-(c * x ^ β)) by dsimp [L]; positivity)]
    exact mul_le_mul' (hbound x hx₀) le_rfl
  have hYsqM := (hY.pow_const 2).aestronglyMeasurable (μ := P)
  have hYsq₀ : 0 ≤ᵐ[P] fun w => Y w ^ 2 := ae_of_all _ fun _ => sq_nonneg _
  have hYi := (lintegral_ofReal_ne_top_iff_integrable hYsqM hYsq₀).mp
    (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hYsq)
  have hYint : (∫ w, Y w ^ 2 ∂P) ≤ D := by
    rw [integral_eq_lintegral_of_nonneg_ae hYsq₀ hYsqM]
    simpa only [ENNReal.toReal_ofReal hD] using ENNReal.toReal_mono ENNReal.ofReal_ne_top hYsq
  have hsq (w : Ω) : X w ^ 2 = r ^ 2 * Y w ^ 2 := by
    dsimp only [Y]
    rw [div_pow, sq_abs]
    field_simp
  have hXi : Integrable (fun w => X w ^ 2) P := by
    simp_rw [hsq]
    exact hYi.const_mul _
  refine ⟨(memLp_two_iff_integrable_sq hX.aestronglyMeasurable).mpr hXi, ?_⟩
  simp_rw [hsq]
  rw [integral_const_mul, mul_pow, Real.sq_sqrt (show 0 ≤ D + 1 by linarith), mul_comm (D + 1)]
  exact mul_le_mul_of_nonneg_left (hYint.trans (le_add_of_nonneg_right zero_le_one)) (sq_nonneg _)

private theorem length_exp_hit_decay {c β : ℝ} (hc : 0 < c) (hβ : 0 < β) :
    ∃ K : ℝ, 0 < K ∧ ∀ x : ℝ, 1 ≤ x →
      Real.exp (-(c * x ^ β)) ≤ K / x ^ 2 := by
  obtain ⟨n, hn⟩ := exists_nat_gt (2 / β)
  have hnβ : 2 ≤ β * (n : ℝ) := by
    have := (div_lt_iff₀ hβ).mp hn
    linarith only [this]
  let K : ℝ := n.factorial / c ^ n
  refine ⟨K, by dsimp [K]; positivity, fun x hx => ?_⟩
  have hx₀ : 0 < x := zero_lt_one.trans_le hx
  have hexp := Real.pow_div_factorial_le_exp (x := c * x ^ β) (by positivity) n
  have hfac : 0 < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
  rw [mul_pow, ← Real.rpow_mul_natCast hx₀.le] at hexp
  have hpow : x ^ (2 : ℕ) ≤ x ^ (β * (n : ℝ)) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hx (by exact_mod_cast hnβ)
  have h := (mul_le_mul_of_nonneg_left hpow (show 0 ≤ c ^ n by positivity)).trans
    ((div_le_iff₀ hfac).mp hexp)
  apply (le_div_iff₀ (sq_pos_of_pos hx₀)).mpr
  dsimp only [K]
  apply (le_div_iff₀ (pow_pos hc n)).mpr
  calc
    _ = (c ^ n * x ^ 2) * Real.exp (-(c * x ^ β)) := by ring
    _ ≤ (Real.exp (c * x ^ β) * (n.factorial : ℝ)) * Real.exp (-(c * x ^ β)) :=
      mul_le_mul_of_nonneg_right h (Real.exp_nonneg _)
    _ = _ := by
      rw [mul_comm (Real.exp (c * x ^ β)), mul_assoc, ← Real.exp_add, add_neg_cancel,
        Real.exp_zero, mul_one]

private theorem length_cut_site_in_range {s : ℕ+} {θ : Slope} {i : ℤ} {x : Vertex 1}
    (hx : x.1 = (s : ℕ))
    (h : |transverseOffset θ (x - vtx 0 i)| ≤
      (2 + (s : ℕ) : ℝ) * (s : ℕ) ^ ((2 : ℝ) / 3)) :
    x.2 0 ∈ Finset.Icc (i - 2 * (2 + (s : ℕ) : ℤ) ^ 2)
      (i + 2 * (2 + (s : ℕ) : ℤ) ^ 2) := by
  let L : ℝ := 2 + (s : ℕ)
  have hs : (1 : ℝ) ≤ (s : ℕ) := by exact_mod_cast s.pos
  have hL : 1 ≤ L := by dsimp only [L]; linarith only [hs]
  have hθ : |(θ : ℝ)| ≤ 1 := abs_le.mpr θ.property
  have htrans : transverseOffset θ (x - vtx 0 i) =
      ((x.2 0 : ℝ) - i) - (θ : ℝ) * (s : ℕ) := by
    change (↑(x.2 0 - i) : ℝ) - (θ : ℝ) * ↑(x.1 - 0) = _
    rw [Int.cast_sub, sub_zero, hx, Int.cast_natCast]
  rw [htrans] at h
  have hpow : ((s : ℕ) : ℝ) ^ ((2 : ℝ) / 3) ≤ L := by
    calc
      _ ≤ ((s : ℕ) : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hs (by norm_num)
      _ ≤ L := by rw [Real.rpow_one]; dsimp only [L]; linarith
  have hθs : |(θ : ℝ) * (s : ℕ)| ≤ L := by
    rw [abs_mul, abs_of_nonneg (zero_le_one.trans hs)]
    calc
      _ ≤ 1 * ((s : ℕ) : ℝ) := mul_le_mul_of_nonneg_right hθ (zero_le_one.trans hs)
      _ ≤ L := by dsimp only [L]; linarith
  have hB : |(x.2 0 : ℝ) - i| ≤ 2 * L ^ 2 := calc
    _ ≤ |(x.2 0 : ℝ) - i - (θ : ℝ) * (s : ℕ)| + |(θ : ℝ) * (s : ℕ)| := by
      convert abs_add_le ((x.2 0 : ℝ) - i - (θ : ℝ) * (s : ℕ)) ((θ : ℝ) * (s : ℕ)) using 1
      ring_nf
    _ ≤ L * L + L := add_le_add (h.trans (mul_le_mul_of_nonneg_left hpow
      (zero_le_one.trans hL))) hθs
    _ ≤ _ := by nlinarith only [mul_nonneg (sub_nonneg.mpr hL) (zero_le_one.trans hL)]
  have hB' : |x.2 0 - i| ≤ 2 * (2 + (s : ℕ) : ℤ) ^ 2 := by
    dsimp only [L] at hB
    exact_mod_cast hB
  have := abs_le.mp hB'
  exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩

/-- The deficit above the logarithmic cutoff has inverse-square probability. -/
theorem km4_length_negative_tail
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (hU : UsefulLaw F) (hP : IsIIDWeights P F) (g : SmoothSlopeCost) (hg : IsTimeConstant P g.1) :
    ∃ A B : ℝ, 0 < A ∧ 0 < B ∧
      ∀ (θ : Slope) (s d : ℕ+) (i : ℤ),
      let q := slopeTilt g θ
      let L : ℝ := 2 + (s : ℕ)
      P {w | A * ((d : ℕ) : ℝ) ^ ((1 : ℝ) / 3) * Real.log L ^ 2 <
        km4LengthCentered g q s i w - km4LengthCentered g q (s + d) i w} ≤
        ENNReal.ofReal (B / L ^ 2) := by
  obtain ⟨c, C, hc, hC, hwalk⟩ := km4_walk_window F P hU hP g hg
  obtain ⟨c', C', β, hc', hC', hβ, hhit⟩ := km4_tilted_hit F P hU hP g hg
  obtain ⟨K, hK, hdecay⟩ := length_exp_hit_decay hc' hβ
  let l₀ := Real.log 3
  have hl₀ : 0 < l₀ := Real.log_pos (by norm_num)
  let A := C * (2 / l₀ ^ 2 + 4 / c / l₀)
  let B := C' * K + 5 * C
  have hA : 0 < A := by dsimp only [A]; positivity
  have hB : 0 < B := by dsimp only [B]; positivity
  refine ⟨A, B, hA, hB, fun θ s d i => ?_⟩
  let q := slopeTilt g θ
  let L : ℝ := 2 + (s : ℕ)
  let m : ℝ := (d : ℕ)
  let z := 1 + (4 / c) * Real.log L
  let R : ℤ := 2 * (2 + (s : ℕ) : ℤ) ^ 2
  let I := Finset.Icc (i - R) (i + R)
  have hs : (1 : ℝ) ≤ (s : ℕ) := by exact_mod_cast s.pos
  have hL : 3 ≤ L := by dsimp only [L]; linarith only [hs]
  have hL₁ : 1 ≤ L := (by norm_num : (1 : ℝ) ≤ 3).trans hL
  have hl : l₀ ≤ Real.log L := Real.log_le_log (by norm_num) hL
  have hz : 1 ≤ z := le_add_of_nonneg_right
    (mul_nonneg (div_nonneg (by norm_num) hc.le) (hl₀.le.trans hl))
  have hm : 1 ≤ m := by
    have hd : 1 ≤ (d : ℕ) := d.pos
    dsimp only [m]
    exact_mod_cast hd
  have hθ : |(θ : ℝ)| ≤ 5 / 4 := (abs_le.mpr θ.property).trans (by norm_num)
  have hdual := km4_flattail_dual_eq F P hU hP g.1 hg θ hθ
  change dualSlopeCost g.1 q = slopeCost g.1 θ - q * θ at hdual
  let H : Set (Config 1) := {w | ∃ (j : ℤ)
    (p : (latticeGraph 1).Walk (vtx 0 i) (vtx ((s + d : ℕ+) : ℕ) j)),
    corWalkIn (corStripEdges 0 0 ((s + d : ℕ+) : ℕ)) p ∧
    (walkCost w p : EReal) - ((q * ((j : ℝ) - i) : ℝ) : EReal) =
      corLinearExit 0 ((s + d : ℕ+) : ℕ) q i w ∧
    ∃ x ∈ p.support, x.1 = (s : ℕ) ∧
      L * ((s : ℕ) : ℝ) ^ ((2 : ℝ) / 3) < |transverseOffset θ (x - vtx 0 i)|}
  have hsS : s ≤ s + d := by
    change (s : ℕ) ≤ ((s + d : ℕ+) : ℕ)
    rw [PNat.add_coe]
    omega
  have hH : P H ≤ ENNReal.ofReal (C' * K / L ^ 2) := by
    refine (hhit θ hθ (s + d) (s : ℕ) s.pos (by exact_mod_cast hsS) i L hL₁).trans ?_
    apply ENNReal.ofReal_le_ofReal
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (hdecay L hL₁) hC'.le
  let W (y : I) : Set (Config 1) := {w | ∃ (u v : Vertex 1) (p : (latticeGraph 1).Walk u v),
    (((s : ℕ) : ℝ) ≤ (u.1 : ℝ) ∧ (u.1 : ℝ) ≤ (s : ℕ) + m ∧
      transverseOffset θ (vtx (s : ℕ) y) ≤ transverseOffset θ u ∧
      transverseOffset θ u ≤ transverseOffset θ (vtx (s : ℕ) y) + m ^ ((2 : ℝ) / 3)) ∧
    C * (z + max ((v - u).1 : ℝ) 0 / m) * m ^ ((1 : ℝ) / 3) -
      c * |transverseOffset θ (v - u)| / m ^ ((1 : ℝ) / 3) <
      tangentCost g θ (v - u) - (walkCost w p : ℝ)}
  have hW (y : I) : P (W y) ≤ ENNReal.ofReal (C / L ^ 4) := by
    refine (hwalk θ m (s : ℕ) (transverseOffset θ (vtx (s : ℕ) y)) z hm hz true).trans ?_
    apply ENNReal.ofReal_le_ofReal
    rw [div_eq_mul_inv]
    apply mul_le_mul_of_nonneg_left _ hC.le
    have hpow : L ^ 4 = Real.exp (4 * Real.log L) := by
      simpa only [Real.exp_log (zero_lt_one.trans_le hL₁), Nat.cast_ofNat] using
        (Real.exp_nat_mul (Real.log L) 4).symm
    rw [hpow, ← Real.exp_neg]
    apply Real.exp_le_exp.mpr
    dsimp only [z]
    field_simp
    have hlog : 0 ≤ Real.log L := hl₀.le.trans hl
    nlinarith only [hc, hlog]
  have hcard : (Fintype.card I : ℝ) ≤ 5 * L ^ 2 := by
    have hR : 0 ≤ R := by dsimp only [R]; positivity
    rw [Fintype.card_coe]
    have h := Int.card_Icc_of_le (a := i - R) (b := i + R) (by omega)
    change ((Finset.card I : ℕ) : ℤ) = _ at h
    have hcast : ((Finset.card I : ℕ) : ℝ) = 2 * (R : ℝ) + 1 := by exact_mod_cast (show
      (Finset.card I : ℤ) = 2 * R + 1 by omega)
    rw [hcast]
    dsimp only [R, L]
    push_cast
    nlinarith only [sq_nonneg ((s : ℕ) : ℝ), hs]
  have hUnion : P (⋃ y, W y) ≤ ENNReal.ofReal (5 * C / L ^ 2) := by
    refine (measure_iUnion_fintype_le P W).trans ((Finset.sum_le_sum fun y _ => hW y).trans ?_)
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    calc
      _ ≤ (5 * L ^ 2) * (C / L ^ 4) :=
        mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = _ := by field_simp
  have hlogterm : C * (z + 1) ≤ A * Real.log L ^ 2 := by
    have hlpos : 0 < Real.log L := hl₀.trans_le hl
    have h₁ : 2 ≤ (2 / l₀ ^ 2) * Real.log L ^ 2 := by
      have hh := pow_le_pow_left₀ hl₀.le hl 2
      rw [div_mul_eq_mul_div, le_div_iff₀ (sq_pos_of_pos hl₀)]
      linarith only [hh]
    have h₂ : (4 / c) * Real.log L ≤ (4 / c / l₀) * Real.log L ^ 2 := by
      rw [show (4 / c / l₀) * Real.log L ^ 2 = ((4 / c) * Real.log L ^ 2) / l₀ by ring,
        le_div_iff₀ hl₀]
      have h := mul_le_mul_of_nonneg_right hl hlpos.le
      have hh := mul_le_mul_of_nonneg_left h (div_nonneg (by norm_num : (0 : ℝ) ≤ 4) hc.le)
      nlinarith only [hh]
    dsimp only [A, z]
    have h := mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) hC.le
    linarith only [h, show C * (1 + 4 / c * Real.log L + 1) =
      C * (2 + 4 / c * Real.log L) by ring, show
      C * (2 / l₀ ^ 2 + 4 / c / l₀) * Real.log L ^ 2 =
        C * (2 / l₀ ^ 2 * Real.log L ^ 2 + 4 / c / l₀ * Real.log L ^ 2) by ring]
  change P {w | A * m ^ ((1 : ℝ) / 3) * Real.log L ^ 2 <
        km4LengthCentered g q s i w - km4LengthCentered g q (s + d) i w} ≤ _
  refine (measure_mono_ae (t := H ∪ ⋃ y, W y) ?_).trans ?_
  · filter_upwards [km4_ae_flatProfilePairLocus F P hU hP g hg θ s (s + d)] with w hw
    intro hbad
    by_cases hwH : w ∈ H
    · exact Or.inl hwH
    apply Or.inr
    obtain ⟨j, p, x, r, hp, hopt, hxs, hx, hcross⟩ :=
      km4_length_lower_crossing s (s + d) hsS q i ⟨w, hw⟩
    have hlocal : |transverseOffset θ (x - vtx 0 i)| ≤
        L * ((s : ℕ) : ℝ) ^ ((2 : ℝ) / 3) := by
      apply le_of_not_gt
      intro hlbad
      apply hwH
      refine ⟨j, p, ?_, hopt, x, hxs, hx, hlbad⟩
      rwa [corStripEdges_zero]
    let y : I := ⟨x.2 0, length_cut_site_in_range hx hlocal⟩
    have hxy : x = vtx (s : ℕ) y :=
      Prod.ext hx (funext fun l => by rw [Subsingleton.elim l 0]; rfl)
    have hdx : (vtx ((s + d : ℕ+) : ℕ) j - x).1 = (d : ℕ) := by
      change ((s : ℕ) : ℤ) + (d : ℕ) - x.1 = (d : ℕ)
      omega
    have htangent : tangentCost g θ (vtx ((s + d : ℕ+) : ℕ) j - x) =
        m * dualSlopeCost g.1 q + q * ((j : ℝ) - x.2 0) := by
      unfold tangentCost
      rw [hdx, Int.cast_natCast, hdual]
      change slopeCost g.1 θ * m + q * ((↑(j - x.2 0) : ℝ) - (θ : ℝ) * m) = _
      rw [Int.cast_sub]
      ring
    have hbad' : A * m ^ ((1 : ℝ) / 3) * Real.log L ^ 2 <
        tangentCost g θ (vtx ((s + d : ℕ+) : ℕ) j - x) - (walkCost w r : ℝ) := by
      change A * m ^ ((1 : ℝ) / 3) * Real.log L ^ 2 <
          km4LengthCentered g q s i w - km4LengthCentered g q (s + d) i w at hbad
      rw [htangent]
      simp only [km4_length_profile_node, PNat.add_coe, Nat.cast_add] at hcross
      simp only [km4LengthCentered, PNat.add_coe, Nat.cast_add] at hbad
      refine hbad.trans_le ?_
      convert sub_le_sub_left hcross (m * dualSlopeCost g.1 q) using 1 <;> (dsimp only [m]; ring_nf; try rfl)
    refine mem_iUnion.mpr ⟨y, x, vtx ((s + d : ℕ+) : ℕ) j, r, ?_, ?_⟩
    · rw [hx, hxy]
      exact ⟨le_rfl, le_add_of_nonneg_right (zero_le_one.trans hm), le_rfl,
        le_add_of_nonneg_right (Real.rpow_nonneg (zero_le_one.trans hm) _)⟩
    · rw [hdx, Int.cast_natCast, max_eq_left (zero_le_one.trans hm), div_self (by positivity : m ≠ 0)]
      apply lt_of_le_of_lt _ hbad'
      have hmul := mul_le_mul_of_nonneg_right hlogterm (Real.rpow_nonneg (zero_le_one.trans hm) ((1 : ℝ) / 3))
      have hnonneg : 0 ≤ c * |transverseOffset θ (vtx ((s + d : ℕ+) : ℕ) j - x)| /
          m ^ ((1 : ℝ) / 3) := by positivity
      rw [mul_right_comm] at hmul
      linarith only [hmul, hnonneg]
  · refine (measure_union_le _ _).trans ((add_le_add hH hUnion).trans ?_)
    dsimp only [B]
    rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_div]

end FPPFluctuations.Landscape.Lattice
