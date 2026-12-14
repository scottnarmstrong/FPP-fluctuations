module

public import FPPFluctuations.Landscape.Main.Lattice.Move.FirstHit
import FPPFluctuations.Lattice.StrictCmp.Passage
public import FPPFluctuations.Landscape.Main.Lattice.Nodal.Coordinates
public import FPPFluctuations.Landscape.Main.Lattice.Units.Box
import FPPFluctuations.Curvature.Profile.Cost.Angular
import FPPFluctuations.Curvature.Profile.Cost.Reduced
import FPPFluctuations.Landscape.Main.Lattice.Chart.Scales
import FPPFluctuations.Landscape.Main.Lattice.Point.Tails
import FPPFluctuations.Landscape.Main.Lattice.Window.Reference
import FPPFluctuations.Lattice.RegFlat.Geometry
import FPPFluctuations.Lattice.ScCell.Geometry
import FPPFluctuations.Curvature.Profile.Mass.TailIntegral
import Mathlib.Probability.Moments.Basic

/-! A coordinate path controls the departure difference when the transverse bound is large
relative to the prefix length, as in ls:924. The point estimate handles short trips
to the destination, and the final helpers convert tail bounds to moments in the box. -/

public section

namespace FPPFluctuations.Landscape.Lattice

open KPZDirectedLandscape MeasureTheory ProbabilityTheory Set CurvatureVariance FPPLattice FPPCurvature
open CurvatureVariance.Infra.FPP
open scoped ENNReal NNReal

private theorem move_edge_tail (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    {b : ℝ} (hb : 0 < b) (hi : Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (e : Edge 1) (t : ℝ) :
    P {w | t < (w e : ℝ)} ≤
      ENNReal.ofReal ((∫ x, Real.exp (b * (x : ℝ)) ∂F) * Real.exp (-(b * t))) := by
  let E : Set ℝ≥0 := {x | t < (x : ℝ)}
  have hm : MeasurableSet E := measurableSet_lt measurable_const measurable_coe_nnreal_real
  change P ((fun w => w e) ⁻¹' E) ≤ _
  rw [← Measure.map_apply (measurable_pi_apply e) hm, (hP.2 e).map_eq]
  have h := measure_ge_le_exp_mul_mgf (μ := F) (X := fun x : ℝ≥0 => (x : ℝ)) t hb.le hi
  rw [← ENNReal.ofReal_toReal (measure_ne_top F _)]
  apply ENNReal.ofReal_le_ofReal
  rw [mul_comm]
  have hsub : E ⊆ {x | t ≤ (x : ℝ)} := fun _ hx => (show t < _ from hx).le
  exact (ENNReal.toReal_mono (measure_ne_top F _) (measure_mono hsub)).trans
    (by simpa only [mgf, Measure.real, neg_mul] using h)

private theorem move_walk_tail (P : Measure (Config 1)) {M t : ℝ}
    (hEdge : ∀ e : Edge 1, P {w | t < (w e : ℝ)} ≤ ENNReal.ofReal M) :
    ∀ {u v : Vertex 1} (π : (latticeGraph 1).Walk u v),
      P {w | (π.length : ℝ) * t < (walkCost w π : ℝ)} ≤
        (π.length : ℕ) * ENNReal.ofReal M := by
  intro u v π
  induction π with
  | nil => simp [walkCost]
  | @cons a b c e π ih =>
    let edge : Edge 1 := ⟨s(a, b), e⟩
    have hsub : {w | (((π.cons e).length : ℕ) : ℝ) * t < (walkCost w (π.cons e) : ℝ)} ⊆
        {w | t < (w edge : ℝ)} ∪ {w | (π.length : ℝ) * t < (walkCost w π : ℝ)} := by
      intro w hw
      by_contra hn
      simp only [mem_union, mem_ofPred_eq, not_or, not_lt] at hn
      simp only [mem_ofPred_eq, SimpleGraph.Walk.length_cons, Nat.cast_add, Nat.cast_one,
        walkCost_cons, NNReal.coe_add] at hw
      linarith only [hn.1, hn.2, hw]
    refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
    calc
      _ ≤ ENNReal.ofReal M + (π.length : ℕ) * ENNReal.ofReal M :=
        add_le_add (hEdge edge) ih
      _ = _ := by rw [SimpleGraph.Walk.length_cons, Nat.cast_succ, add_mul, one_mul, add_comm]

private theorem move_tangent_bound (g : SmoothSlopeCost) :
    ∃ B : ℝ, 0 < B ∧ ∀ θ : Slope, |slopeCost g.1 θ| ≤ B ∧ |slopeTilt g θ| ≤ B := by
  let f : ℝ → ℝ := fun t => |slopeCost g.1 t| + |deriv (slopeCost g.1) t|
  have hcont : Continuous f :=
    g.2.continuous.abs.add (g.2.continuous_deriv (by norm_num)).abs
  obtain ⟨B, hB⟩ := isCompact_Icc.bddAbove_image (K := Icc (-1 : ℝ) 1) hcont.continuousOn
  refine ⟨max 1 B, zero_lt_one.trans_le (le_max_left _ _), ?_⟩
  intro θ
  have hf := (hB (mem_image_of_mem f θ.property)).trans (le_max_right 1 B)
  change |slopeCost g.1 θ| + |slopeTilt g θ| ≤ max 1 B at hf
  exact ⟨by linarith only [hf, abs_nonneg (slopeTilt g θ)],
    by linarith only [hf, abs_nonneg (slopeCost g.1 θ)]⟩

/-- A fixed coordinate route between the starts bounds the difference to every destination. -/
theorem km4_move_short_tail (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hU : UsefulLaw F)
    (hP : IsIIDWeights P F) (g : SmoothSlopeCost) :
    ∃ B M b : ℝ, 0 < B ∧ 0 < M ∧ 0 < b ∧
      ∀ (θ : Slope) (u u' v : Vertex 1) (l z : ℝ), 1 ≤ l → 1 ≤ z →
        |((u - u').1 : ℝ)| ≤ l → |transverseOffset θ (u - u')| ≤ l →
        P {w | B * l * (z + l) < |km4MoveCost g θ w u v - km4MoveCost g θ w u' v|} ≤
          ENNReal.ofReal (M * Real.exp (-(b * z))) := by
  obtain ⟨b, hb, hi⟩ := hU.exp_moment
  obtain ⟨D, hD, hbound⟩ := move_tangent_bound g
  let M := (∫ x, Real.exp (b * (x : ℝ)) ∂F)
  have hM : 0 < M := by
    have h := integral_mono (integrable_const (1 : ℝ)) hi
      (fun x => Real.one_le_exp (by positivity : 0 ≤ b * (x : ℝ)))
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul] at h
    exact zero_lt_one.trans_le h
  let B := 3 * (1 + 3 / b) + 2 * D
  refine ⟨B, M, b, by dsimp [B]; positivity, hM, hb, ?_⟩
  intro θ u u' v l z hl hz hlong htrans
  obtain ⟨π, hlen, _⟩ := exists_coordinate_walk u u'
  let m := (π.length : ℝ)
  let t := z + m / b
  have ht : 0 ≤ t := by dsimp [t, m]; positivity
  have hlenR : m = |(u.1 : ℝ) - u'.1| + |(u.2 0 : ℝ) - u'.2 0| := by
    dsimp [m]
    simp only [Fin.sum_univ_one] at hlen
    exact_mod_cast hlen
  have habθ : |(θ : ℝ)| ≤ 1 := abs_le.mpr θ.property
  have hy : |(u.2 0 : ℝ) - u'.2 0| ≤ 2 * l := by
    have he : (u.2 0 : ℝ) - u'.2 0 =
        transverseOffset θ (u - u') + θ * ((u - u').1 : ℝ) := by
      simp [transverseOffset]
    rw [he]
    calc
      _ ≤ |transverseOffset θ (u - u')| + |(θ : ℝ) * ((u - u').1 : ℝ)| := abs_add_le _ _
      _ ≤ _ := by
        rw [abs_mul]
        nlinarith only [htrans, mul_le_mul habθ hlong (abs_nonneg _) zero_le_one]
  have hml : m ≤ 3 * l := by
    have hlong' : |(u.1 : ℝ) - u'.1| ≤ l := by exact_mod_cast hlong
    linarith only [hlenR, hy, hlong']
  have hs : |tangentCost g θ (v - u) - tangentCost g θ (v - u')| ≤ 2 * D * l := by
    have he : tangentCost g θ (v - u) - tangentCost g θ (v - u') =
        -(slopeCost g.1 θ * ((u - u').1 : ℝ) + slopeTilt g θ * transverseOffset θ (u - u')) := by
      simp only [tangentCost, transverseOffset, Prod.fst_sub, Prod.snd_sub, Pi.sub_apply, Int.cast_sub]
      ring
    rw [he, abs_neg]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    linarith only [mul_le_mul (hbound θ).1 hlong (abs_nonneg _) hD.le,
      mul_le_mul (hbound θ).2 htrans (abs_nonneg _) hD.le]
  have hthreshold : m * t + 2 * D * l ≤ B * l * (z + l) := by
    have ht' : t ≤ (1 + 3 / b) * (z + l) := by
      have hh := div_le_div_of_nonneg_right hml hb.le
      dsimp [t]
      have he : 3 * l / b = (3 / b) * l := by ring
      rw [he] at hh
      nlinarith only [hh, show 0 ≤ (3 / b) * z by positivity, show 0 ≤ l by positivity]
    have hprod := mul_le_mul hml ht' ht (show 0 ≤ 3 * l by positivity)
    dsimp [B]
    nlinarith only [hprod, mul_nonneg (show 0 ≤ 2 * D * l by positivity)
      (show 0 ≤ z + l - 1 by linarith only [hz, hl])]
  have hsub : {w | B * l * (z + l) < |km4MoveCost g θ w u v - km4MoveCost g θ w u' v|} ⊆
      {w | m * t < (walkCost w π : ℝ)} := by
    intro w hw
    have hdiff : |(passageTime w u v : ℝ) - passageTime w u' v| ≤ (passageTime w u u' : ℝ) := by
      simpa only [passageTime_self, NNReal.coe_zero, add_zero] using abs_passageTime_sub_le w u v u' v
    have hp : (passageTime w u u' : ℝ) ≤ walkCost w π := by
      exact_mod_cast passageTime_le_walkCost w π
    have he : km4MoveCost g θ w u v - km4MoveCost g θ w u' v =
        ((passageTime w u v : ℝ) - passageTime w u' v) -
          (tangentCost g θ (v - u) - tangentCost g θ (v - u')) := by
      unfold km4MoveCost
      ring
    have h := (hw.trans_le ((congrArg abs he).le.trans (abs_sub _ _)))
    change m * t < (walkCost w π : ℝ)
    linarith only [h, hs, hdiff, hp, hthreshold]
  refine (measure_mono hsub).trans ((move_walk_tail P
    (move_edge_tail F P hP hb hi · t) π).trans ?_)
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  change m * (M * Real.exp (-(b * t))) ≤ _
  have he : -(b * t) = -(b * z) - m := by dsimp [t]; field_simp; ring
  rw [he, sub_eq_add_neg, Real.exp_add]
  have hx : m * Real.exp (-m) ≤ 1 := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
    linarith only [Real.add_one_le_exp m]
  calc
    _ = (m * Real.exp (-m)) * (M * Real.exp (-(b * z))) := by ring
    _ ≤ _ := by simpa only [one_mul] using mul_le_mul_of_nonneg_right hx (by positivity :
      0 ≤ M * Real.exp (-(b * z)))

/-- The box-scale one-point estimate with its quadratic shape correction. -/
theorem km4_move_point_tail (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hU : UsefulLaw F)
    (hP : IsIIDWeights P F) (g : SmoothSlopeCost) (hg : IsTimeConstant P g.1)
    (T δ D : ℝ) (hT : 0 < T) (hδ : 0 < δ) (hD : 0 < D) :
    ∃ B c C β : ℝ, 0 < B ∧ 0 < c ∧ 0 < C ∧ 0 < β ∧
      ∀ (R q z : ℝ), 1 ≤ R → 0 < q → 1 ≤ z → 4 * D * R ≤ δ * q →
      ∀ (θ : Slope) (u v : Vertex 1),
        δ * q ^ 3 ≤ ((v - u).1 : ℝ) → ((v - u).1 : ℝ) ≤ 2 * T * q ^ 3 →
        |transverseOffset θ (v - u)| ≤ D * R * q ^ 2 →
        P {w | B * (1 + R) ^ 2 * z * q < |km4MoveCost g θ w u v|} ≤
          ENNReal.ofReal (C * Real.exp (-(c * z ^ β))) := by
  obtain ⟨c, C, β, hc, hC, hβ, htail⟩ := (km4_point_and_strip_tails F P hU hP g.1 hg).1
  obtain ⟨_, K, _, hK, hchart⟩ := (km4_chart_bounds F P hU hP g.1 hg).2 2 (by norm_num)
  let B := (6 * T) ^ ((1 : ℝ) / 3) + K / 2 * D ^ 2 / δ
  refine ⟨B, c, C, β, by dsimp [B]; positivity, hc, hC, hβ, ?_⟩
  intro R q z hR hq hz hlarge θ u v hlo hhi hy
  let d := ((v - u).1 : ℝ)
  let y := transverseOffset θ (v - u)
  have hd : 0 < d := (by positivity : 0 < δ * q ^ 3).trans_le hlo
  have hdZ : 0 < (v - u).1 := by dsimp only [d] at hd; exact_mod_cast hd
  have huv : u ≠ v := by
    intro he
    subst v
    simp at hdZ
  have habθ : |(θ : ℝ)| ≤ 1 := abs_le.mpr θ.property
  have hyd : |y| ≤ d := by
    have hh := mul_le_mul_of_nonneg_right hlarge (sq_nonneg q)
    nlinarith only [hy, hh, hlo, abs_nonneg y]
  have hraw : |((v - u).2 0 : ℝ)| ≤ 2 * d := by
    have he : ((v - u).2 0 : ℝ) = y + θ * d := by dsimp [y, d, transverseOffset]; ring
    rw [he]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_pos hd]
    linarith only [hyd, mul_le_mul_of_nonneg_right habθ hd.le]
  have hnorm : ‖point (v - u)‖ ≤ 6 * T * q ^ 3 := by
    have h := reg_vtx_norm_sub_le u.1 v.1 (u.2 0) (v.2 0)
    rw [scCell_vtx_self, scCell_vtx_self, ← point_sub, ← Int.cast_sub, ← Int.cast_sub] at h
    change ‖point (v - u)‖ ≤ |d| + |((v - u).2 0 : ℝ)| at h
    rw [abs_of_pos hd] at h
    linarith only [h, hraw, hhi]
  have hnorm' : ‖point (v - u)‖ ^ ((1 : ℝ) / 3) ≤ (6 * T) ^ ((1 : ℝ) / 3) * q := by
    refine (Real.rpow_le_rpow (norm_nonneg _) hnorm (by norm_num)).trans_eq ?_
    rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast_mul hq.le]
    norm_num
  have hkEq : profileK g.1 θ d y = g.1.1 (point (v - u)) - tangentCost g θ (v - u) := by
    have he := profileCost_K_eq_norm_sub g.1 θ u v hdZ
    rwa [km4_window_lineOffset_eq, sub_zero, ← point_sub, km4_window_tangentLine_eq] at he
  have hk0 : 0 ≤ profileK g.1 θ d y := profileCost_K_nonneg g.1 (g.2.differentiable (by norm_num) θ) hd.le _
  have hk : profileK g.1 θ d y ≤ (K / 2 * D ^ 2 / δ) * R ^ 2 * q := by
    refine (km4_window_profileK_le g hK.le (fun x hx => (hchart x hx).2.1)
      habθ (by positivity : 0 < δ * q ^ 3) hlo hyd).trans ?_
    have hsq : y ^ 2 ≤ (D * R * q ^ 2) ^ 2 := by
      rw [← sq_abs y]
      exact pow_le_pow_left₀ (abs_nonneg _) hy 2
    calc
      _ ≤ K / 2 * (D * R * q ^ 2) ^ 2 / (δ * q ^ 3) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsq (by positivity)) (by positivity)
      _ = _ := by field_simp
  refine (measure_mono ?_).trans (htail u v huv z hz)
  intro w hw
  change _ < |km4MoveCost g θ w u v| at hw
  change z * ‖point (v - u)‖ ^ ((1 : ℝ) / 3) <
    |(passageTime w u v : ℝ) - g.1.1 (point (v - u))|
  have hdiff : |km4MoveCost g θ w u v| ≤
      |(passageTime w u v : ℝ) - g.1.1 (point (v - u))| + profileK g.1 θ d y := by
    rw [km4MoveCost, show (passageTime w u v : ℝ) - tangentCost g θ (v - u) =
      ((passageTime w u v : ℝ) - g.1.1 (point (v - u))) + profileK g.1 θ d y by rw [hkEq]; ring]
    simpa only [abs_of_nonneg hk0] using abs_add_le
      ((passageTime w u v : ℝ) - g.1.1 (point (v - u))) (profileK g.1 θ d y)
  have hthreshold : z * ‖point (v - u)‖ ^ ((1 : ℝ) / 3) + profileK g.1 θ d y ≤
      B * (1 + R) ^ 2 * z * q := by
    have hR' : 1 ≤ (1 + R) ^ 2 := by nlinarith only [hR, sq_nonneg R]
    have hRR : R ^ 2 ≤ (1 + R) ^ 2 * z := calc
      _ ≤ (1 + R) ^ 2 := by nlinarith only [hR]
      _ ≤ _ := le_mul_of_one_le_right (sq_nonneg _) hz
    dsimp [B]
    nlinarith only [hk, mul_le_mul_of_nonneg_left hnorm' (show 0 ≤ z by positivity),
      mul_le_mul_of_nonneg_left hR' (show 0 ≤ (6 * T) ^ ((1 : ℝ) / 3) * z * q by positivity),
      mul_le_mul_of_nonneg_left hRR (show 0 ≤ (K / 2 * D ^ 2 / δ) * q by positivity)]
  linarith only [hthreshold, hw, hdiff]

/-- A polynomial threshold with stretched exponential probability gives every positive
moment at the specified scale. -/
theorem km4_move_moment_of_tail {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {a c C β p : ℝ}
    (ha : 0 < a) (hc : 0 < c) (hC : 0 < C) (hβ : 0 < β) (hp : 0 < p) :
    ∃ M : ℝ, 0 < M ∧ ∀ {B : ℝ}, 0 < B →
      ∀ {X : Ω → ℝ}, Measurable X → (∀ w, 0 ≤ X w) →
      (∀ z : ℝ, 1 ≤ z → P {w | B * z ^ a < X w} ≤
        ENNReal.ofReal (C * Real.exp (-(c * z ^ β)))) →
      (∫⁻ w, ENNReal.ofReal (X w ^ p) ∂P) ≤ ENNReal.ofReal ((M * B) ^ p) := by
  let k := max 1 ((1 + max 0 (Real.log C)) / c)
  have hk : 1 ≤ k := le_max_left _ _
  have hk0 : 0 < k := zero_lt_one.trans_le hk
  let d := a / β
  have hd : 0 < d := div_pos ha hβ
  obtain ⟨L, hL, hmoment⟩ := coverMass_lintegral_rpow_le_of_exp_tail P (d := d * p)
    (mul_nonneg hd.le hp.le)
  refine ⟨L ^ p⁻¹ * k ^ d, by positivity, ?_⟩
  intro B hB X hX hn ht
  let S := B * k ^ d
  have hS : 0 < S := by dsimp [S]; positivity
  let Y := fun w => ENNReal.ofReal ((X w / S) ^ d⁻¹)
  have hmY : Measurable Y := ((hX.div_const S).pow_const _).ennreal_ofReal
  have hYtail (j : ℕ) : P {w | ENNReal.ofReal ((j : ℝ) + 1) < Y w} ≤
      ENNReal.ofReal (Real.exp (-((j : ℝ) + 1))) := by
    let x := (j : ℝ) + 1
    let z := (k * x) ^ β⁻¹
    have hx : 1 ≤ x := by dsimp [x]; linarith only [Nat.cast_nonneg (α := ℝ) j]
    have hzx : 1 ≤ k * x := by exact hk.trans (le_mul_of_one_le_right hk0.le hx)
    have hz : 1 ≤ z := Real.one_le_rpow hzx (inv_nonneg.mpr hβ.le)
    have hbase : 0 ≤ k * x := by positivity
    have hzβ : z ^ β = k * x := by dsimp [z]; rw [Real.rpow_inv_rpow hbase hβ.ne']
    have hza : B * z ^ a = S * x ^ d := by
      dsimp [z, d, S]
      rw [← Real.rpow_mul hbase, show β⁻¹ * a = a / β by ring,
        Real.mul_rpow hk0.le (zero_le_one.trans hx)]
      ring
    refine (measure_mono ?_).trans ((ht z hz).trans (ENNReal.ofReal_le_ofReal ?_))
    · intro w hw
      change ENNReal.ofReal x < ENNReal.ofReal ((X w / S) ^ d⁻¹) at hw
      have he := Real.rpow_lt_rpow (zero_le_one.trans hx)
        (lt_of_not_ge (fun h => (not_le_of_gt hw) (ENNReal.ofReal_le_ofReal h))) hd
      rw [Real.rpow_inv_rpow (div_nonneg (hn w) hS.le) hd.ne'] at he
      rw [mem_ofPred_eq, hza, mul_comm, ← lt_div_iff₀ hS]
      exact he
    · rw [hzβ, ← Real.exp_log hC, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hl := le_max_right (0 : ℝ) (Real.log C)
      have hk' : 1 + max 0 (Real.log C) ≤ c * k := by
        have h := (div_le_iff₀ hc).mp (le_max_right 1 ((1 + max 0 (Real.log C)) / c))
        simpa [mul_comm] using h
      nlinarith only [hl, mul_le_mul_of_nonneg_right hk' (show 0 ≤ x by positivity),
        mul_le_mul_of_nonneg_left hx (le_max_left 0 (Real.log C))]
  have hY := hmoment hmY (fun _ => ENNReal.ofReal_ne_top) zero_lt_one (by simpa using hYtail)
  simp only [Real.one_rpow, mul_one] at hY
  have hre (w : Ω) : Y w ^ (d * p) = ENNReal.ofReal ((X w / S) ^ p) := by
    dsimp only [Y]
    rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (div_nonneg (hn w) hS.le) _)
      (by positivity), ← Real.rpow_mul (div_nonneg (hn w) hS.le)]
    congr 2
    field_simp
  have he (w : Ω) : ENNReal.ofReal (X w ^ p) = ENNReal.ofReal (S ^ p) * Y w ^ (d * p) := by
    rw [hre, ← ENNReal.ofReal_mul (by positivity), ← Real.mul_rpow hS.le
      (div_nonneg (hn w) hS.le), mul_div_cancel₀ _ hS.ne']
  simp_rw [he]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine (mul_le_mul_right hY _).trans_eq ?_
  rw [← ENNReal.ofReal_mul (by positivity)]
  rw [show L ^ p⁻¹ * k ^ d * B = S * L ^ p⁻¹ by dsimp [S]; ring,
    Real.mul_rpow hS.le (by positivity), Real.rpow_inv_rpow hL.le hp.ne']

theorem km4_move_box_data {n : ℕ+} {θ : Slope} {U : LatticeUnits} {u v : Vertex 1}
    {h : u.1 < v.1} {R T δ : ℝ} (hb : latticePairPoint n θ U u v h ∈ latticeBox R T δ) :
    let N := ((n : ℕ) : ℝ)
    δ * N ≤ ((v - u).1 : ℝ) ∧ ((v - u).1 : ℝ) ≤ 2 * T * N ∧
      |transverseOffset θ (v - u)| ≤ 2 * U.transverse * R * N ^ ((2 : ℝ) / 3) := by
  intro N
  let W := U.transverse * N ^ ((2 : ℝ) / 3)
  have hn : 0 < N := by dsimp [N]; positivity
  have hw : 0 < W := mul_pos U.transverse_pos (Real.rpow_pos_of_pos hn _)
  obtain ⟨hu, hv, htu, htv, hgap⟩ := hb
  change δ ≤ (v.1 : ℝ) / N - (u.1 : ℝ) / N at hgap
  rw [← sub_div, ← Int.cast_sub, le_div_iff₀ hn] at hgap
  change |(u.1 : ℝ) / N| ≤ T at htu
  change |(v.1 : ℝ) / N| ≤ T at htv
  have hd : ((v - u).1 : ℝ) ≤ 2 * T * N := by
    have hu' := (le_div_iff₀ hn).mp (abs_le.mp htu).1
    have hv' := (div_le_iff₀ hn).mp (abs_le.mp htv).2
    change ((v.1 - u.1 : ℤ) : ℝ) ≤ _
    push_cast
    linarith only [hu', hv']
  change |transverseOffset θ u / W| ≤ R at hu
  change |transverseOffset θ v / W| ≤ R at hv
  rw [abs_div, abs_of_pos hw, div_le_iff₀ hw] at hu hv
  refine ⟨hgap, hd, ?_⟩
  rw [km4_move_offset_sub]
  exact (abs_sub _ _).trans (by dsimp [W] at hu hv; linarith only [hu, hv])

theorem km4_move_weaken_tail {c C β b γ z : ℝ}
    (hC : 0 ≤ C) (hb : 0 ≤ b) (hbc : b ≤ c) (hγβ : γ ≤ β) (hz : 1 ≤ z) :
    C * Real.exp (-(c * z ^ β)) ≤ C * Real.exp (-(b * z ^ γ)) := by
  apply mul_le_mul_of_nonneg_left _ hC
  apply Real.exp_le_exp.mpr
  exact neg_le_neg (mul_le_mul hbc (Real.rpow_le_rpow_of_exponent_le hz hγβ)
    (Real.rpow_nonneg (zero_le_one.trans hz) _) (hb.trans hbc))

/-- A union bound with a common tail factor. -/
theorem km4_move_measure_union_three (P : Measure (Config 1)) {E G H : Set (Config 1)}
    {a b d x : ℝ} (hx : 0 ≤ x) (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : 0 ≤ d)
    (hE : P E ≤ ENNReal.ofReal (a * x)) (hG : P G ≤ ENNReal.ofReal (b * x))
    (hH : P H ≤ ENNReal.ofReal (d * x)) :
    P (E ∪ G ∪ H) ≤ ENNReal.ofReal ((a + b + d) * x) := by
  apply (measure_union_le _ _).trans
  apply (add_le_add ((measure_union_le _ _).trans (add_le_add hE hG)) hH).trans
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity), add_mul, add_mul]

end FPPFluctuations.Landscape.Lattice
