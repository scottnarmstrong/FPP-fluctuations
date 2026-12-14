module

public import FPPFluctuations.Frozen.Landscape.Defs.IsSigma
public import FPPFluctuations.Frozen.Landscape.Defs.LatticeCoordinates
public import FPPFluctuations.Frozen.Landscape.Defs.LatticeUnitsFormula
public import FPPFluctuations.Landscape.Main.Lattice.Strip.Reward
public import FPPFluctuations.Landscape.Main.Lattice.Cover.Walk
import FPPFluctuations.Landscape.Main.Lattice.Bpath.Rounding
import FPPFluctuations.Landscape.Main.Lattice.Cover.Mesh
import FPPFluctuations.Landscape.Main.Lattice.Units.Bounds
import FPPFluctuations.Landscape.Main.Lattice.Walk.Tail
import FPPFluctuations.Landscape.Main.Lattice.Point.Finiteness
import FPPFluctuations.Lattice.Strip.PassageTime
import FPPFluctuations.Lattice.RegLow.Geometry
import Mathlib.Analysis.SpecialFunctions.Exp

/-! A fixed rectangle size and a variable tail level give the linear strip loss
of landscape.tex, lines 1052–1057. -/

public section

namespace FPPFluctuations.Landscape.Lattice

open MeasureTheory ProbabilityTheory Filter Set CurvatureVariance FPPLattice FPPCurvature
open scoped ENNReal NNReal Topology

private theorem growth_strip_walk (n : ℕ+) (g : SmoothSlopeCost) (θ : Slope)
    (U : LatticeUnits) (w : Config 1) (u v : Vertex 1) (h : u.1 + 2 ≤ v.1)
    {A : ℝ} (hA : A < stripReward n g θ U w u v h) :
    ∃ π : (latticeGraph 1).Walk u v, A <
      (tangentCost g θ (v - u) - (walkCost w π : ℝ)) /
        (U.height * ((n : ℕ) : ℝ) ^ ((1 : ℝ) / 3)) := by
  let D := U.height * ((n : ℕ) : ℝ) ^ ((1 : ℝ) / 3)
  have hD : 0 < D := mul_pos U.height_pos (by positivity)
  have hb : A * D < tangentCost g θ (v - u) - (stripTime u.1 v.1 w u v).toReal :=
    (lt_div_iff₀ hD).1 hA
  have hp : (passageTime w u v : ℝ) ≤ (stripTime u.1 v.1 w u v).toReal :=
    ENNReal.toReal_mono (km4_strip_time_finite w u v h).ne
      (passageTime_le_stripTime _ _ _ _ _)
  obtain ⟨π, hπ⟩ := (regLow_exists_walkCost_lt_iff w u v
    (tangentCost g θ (v - u) - A * D)).mpr (by linarith only [hb, hp])
  exact ⟨π, (lt_div_iff₀ hD).2 (by linarith only [hπ])⟩

private theorem growth_offset (n : ℕ+) (θ : Slope) (U : LatticeUnits) (u v : Vertex 1) :
    |transverseOffset θ (v - u)| =
      |(latticeCoordinates n θ U u).1 - (latticeCoordinates n θ U v).1| *
        (U.transverse * ((n : ℕ) : ℝ) ^ ((2 : ℝ) / 3)) := by
  let W := U.transverse * ((n : ℕ) : ℝ) ^ ((2 : ℝ) / 3)
  have hW : 0 < W := mul_pos U.transverse_pos (by positivity)
  have he : transverseOffset θ (v - u) = transverseOffset θ v - transverseOffset θ u := by
    change ((v.2 0 - u.2 0 : ℤ) : ℝ) - (θ : ℝ) * ((v.1 - u.1 : ℤ) : ℝ) = _
    simp only [Int.cast_sub, transverseOffset]
    ring
  change _ = |transverseOffset θ u / W - transverseOffset θ v / W| * W
  rw [abs_sub_comm, ← sub_div, ← he, abs_div, abs_of_pos hW, div_mul_cancel₀ _ hW.ne']

private theorem growth_strip_sup {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℤ → Ω → ℝ)
    (hX : ∀ i, Measurable (X i)) {c B S : ℝ}
    (hc : 0 < c) (hB : 0 < B) (hS : 0 < S)
    (hXtail : ∀ z : ℝ, 1 ≤ z → P {w | ∃ i, z * S < X i w} ≤
      ENNReal.ofReal (B * Real.exp (-(c * z))))
    {p : ℝ} (hp : 0 < p) :
    ∃ Z : Ω → ℝ, Measurable Z ∧ (∀ w, 0 ≤ Z w) ∧
      (∫⁻ w, ENNReal.ofReal (Z w ^ p) ∂P) ≤
        ((Classical.choose (km4_bpath_moment_of_tail hc hB zero_lt_one hp) : ℝ≥0) : ℝ≥0∞) *
          ENNReal.ofReal (S ^ p) ∧
      ∀ᵐ w ∂P, ∀ i, X i w ≤ Z w := by
  let Y (w : Ω) : ℝ≥0∞ := ⨆ i : ℤ, ENNReal.ofReal (X i w)
  have hY : Measurable Y := Measurable.iSup fun i => (hX i).ennreal_ofReal
  have ht (z : ℝ) (hz : 1 ≤ z) : P {w | ENNReal.ofReal (z * S) < Y w} ≤
      ENNReal.ofReal (B * Real.exp (-(c * z))) := by
    refine (measure_mono ?_).trans (hXtail z hz)
    intro w hw
    change ENNReal.ofReal (z * S) < ⨆ i : ℤ, ENNReal.ofReal (X i w) at hw
    obtain ⟨i, hi⟩ := lt_iSup_iff.mp hw
    exact ⟨i, lt_of_not_ge fun h => (not_le_of_gt hi) (ENNReal.ofReal_le_ofReal h)⟩
  have htop : P {w | Y w = ∞} = 0 := by
    have hlim : Tendsto (fun z : ℝ => ENNReal.ofReal (B * Real.exp (-(c * z))))
        atTop (𝓝 0) := by
      have h := (Real.tendsto_exp_neg_atTop_nhds_zero.comp
        (tendsto_id.const_mul_atTop hc)).const_mul B
      simpa only [mul_zero, ENNReal.ofReal_zero, Function.comp_def, id_eq] using ENNReal.continuous_ofReal.continuousAt.tendsto.comp h
    apply le_antisymm _ bot_le
    apply ge_of_tendsto hlim
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with z hz
    refine (measure_mono ?_).trans (ht z hz)
    intro w hw
    change Y w = ∞ at hw
    rw [mem_ofPred_eq, hw]
    exact ENNReal.ofReal_lt_top
  have hae : ∀ᵐ w ∂P, Y w ≠ ∞ := by
    rw [ae_iff]
    simpa only [not_not] using htop
  let Z (w : Ω) := (Y w).toReal
  have hZ : Measurable Z := hY.ennreal_toReal
  have hZ₀ (w : Ω) : 0 ≤ Z w := ENNReal.toReal_nonneg
  have hupper : ∀ᵐ w ∂P, ∀ i, X i w ≤ Z w := by
    filter_upwards [hae] with w hw i
    have hi : ENNReal.ofReal (X i w) ≤ Y w := le_iSup (fun i => ENNReal.ofReal (X i w)) i
    exact (ENNReal.ofReal_le_iff_le_toReal hw).mp hi
  refine ⟨Z, hZ, hZ₀, ?_, hupper⟩
  suffices hh : ∀ z : ℝ, 1 ≤ z → P {w | z * S < |Z w|} ≤
      ENNReal.ofReal (B * Real.exp (-(c * z ^ (1 : ℝ)))) by
    simpa only [abs_of_nonneg (hZ₀ _)] using
      Classical.choose_spec (km4_bpath_moment_of_tail hc hB zero_lt_one hp) P Z S hS hZ hh
  intro z hz
  rw [Real.rpow_one]
  refine (measure_mono ?_).trans (ht z hz)
  intro w hw
  change z * S < |Z w| at hw
  rw [abs_of_nonneg (hZ₀ w)] at hw
  have hwtop : Y w ≠ ∞ := by
    intro he
    have : Z w = 0 := by simp [Z, he]
    rw [this] at hw
    exact (not_lt_of_ge (mul_nonneg (zero_le_one.trans hz) hS.le)) hw
  change ENNReal.ofReal (z * S) < Y w
  rw [← ENNReal.ofReal_toReal hwtop]
  exact (ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt (mul_nonneg (zero_le_one.trans hz) hS.le) hw)).mpr hw

/-- Uniform moments for the additive term in the linear strip loss of ls:1052–1057. -/
theorem km4_linear_strip_loss
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (g : SmoothSlopeCost) (ζ : ProbeExponent) (σ : Slope → ℝ)
    (hσ : is_sigma P g ζ σ) (hg₂ : ∀ θ : Slope, 0 < slopeCurvature g θ)
    (_hU : UsefulLaw F) (_hP : IsIIDWeights P F)
    (_hg : IsTimeConstant P g.1) (t d : ℝ) (_ht : 0 < t) :
    let U := fun θ : Slope => latticeUnits g σ θ (hσ.2.1 θ) (hg₂ θ)
    ∀ p : ℝ, 1 ≤ p → ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ+ in atTop, ∀ (θ : Slope)
      (u : Vertex 1) (b : ℤ), u.1 + 2 ≤ b →
      ((b - u.1 : ℤ) : ℝ) ≤ 2 * t * (n : ℕ) →
      ∃ Z : Config 1 → ℝ, Measurable Z ∧ (∀ w, 0 ≤ Z w) ∧
        (∫⁻ w, ENNReal.ofReal (Z w ^ p) ∂P) ≤ ENNReal.ofReal C ∧
        ∀ᵐ w ∂P, ∀ (k : ℤ) (h : u.1 + 2 ≤ (vtx b k).1),
          stripReward n g θ (U θ) w u (vtx b k) h ≤
            Z w - (|d| + 2) *
              |(latticeCoordinates n θ (U θ) u).1 - (latticeCoordinates n θ (U θ) (vtx b k)).1| := by
  dsimp only
  intro p hp
  have hp₀ : 0 < p := zero_lt_one.trans_le hp
  obtain ⟨c, B, hc, hB, hwalk⟩ := km4_walk_window F P _hU _hP g _hg
  obtain ⟨l, L, hl, hL, hbounds⟩ := km4_unit_bounds P g ζ σ hσ hg₂
  let D := |d| + 2
  let K := 1 + D * L / (c * l)
  have hD : 0 < D := by dsimp [D]; positivity
  have hK : 0 < K := by dsimp [K]; positivity
  have hcoef : D * L ≤ c * K * l := by
    have he : c * K * l = c * l + D * L := by
      dsimp [K]
      field_simp
    rw [he]
    exact le_add_of_nonneg_left (mul_nonneg hc.le hl.le)
  let S := B / (K * l) * (1 + 2 * t * K ^ 3)
  have hS : 0 < S := by dsimp [S]; positivity
  let M := Classical.choose (km4_bpath_moment_of_tail hc hB zero_lt_one hp₀)
  refine ⟨(M : ℝ) * S ^ p + 1, by positivity, ?_⟩
  obtain ⟨N, hN⟩ := exists_nat_ge (K ^ 3)
  filter_upwards [eventually_ge_atTop (Nat.succPNat N)] with n hn
  intro θ u b hb hlen
  let U := latticeUnits g σ θ (hσ.2.1 θ) (hg₂ θ)
  let R := ((n : ℕ) : ℝ)
  let q := R ^ ((1 : ℝ) / 3)
  have hR : 0 < R := by dsimp [R]; positivity
  have hq : 0 < q := Real.rpow_pos_of_pos hR _
  let m := R / K ^ 3
  have hm : 1 ≤ m := (le_div_iff₀ (pow_pos hK 3)).2 (by
    rw [one_mul]
    change K ^ 3 ≤ ((n : ℕ) : ℝ)
    exact hN.trans (by exact_mod_cast (show N ≤ (n : ℕ) from
      (Nat.le_succ N).trans ((PNat.coe_le_coe _ _).mpr hn))))
  have hroot : m ^ ((1 : ℝ) / 3) = q / K := by
    dsimp only [m, q]
    rw [Real.div_rpow hR.le (pow_nonneg hK.le _), ← Real.rpow_natCast,
      ← Real.rpow_mul hK.le]
    norm_num
  have hden : 0 < U.height * q := mul_pos U.height_pos hq
  let δ (v : Vertex 1) := |(latticeCoordinates n θ U u).1 - (latticeCoordinates n θ U v).1|
  let X (i : ℤ) (w : Config 1) := stripReward n g θ U w u (vtx b i) hb + D * δ (vtx b i)
  have hX (i : ℤ) : Measurable (X i) :=
    (km4_measurable_stripReward n g θ U u (vtx b i) hb).add measurable_const
  have htail (z : ℝ) (hz : 1 ≤ z) : P {w | ∃ i, z * S < X i w} ≤
      ENNReal.ofReal (B * Real.exp (-(c * z))) := by
    refine (measure_mono ?_).trans (hwalk θ m u.1 (transverseOffset θ u) z hm hz true)
    rintro w ⟨i, hi⟩
    let v := vtx b i
    have hbad : z * S - D * δ v < stripReward n g θ U w u v hb :=
      sub_lt_iff_lt_add.mpr hi
    obtain ⟨π, hπ⟩ := growth_strip_walk n g θ U w u v hb hbad
    refine ⟨u, v, π, ⟨le_rfl, le_add_of_nonneg_right (zero_le_one.trans hm),
      le_rfl, le_add_of_nonneg_right (Real.rpow_nonneg (zero_le_one.trans hm) _)⟩, ?_⟩
    have hgap : 0 ≤ ((v - u).1 : ℝ) := by
      change 0 ≤ ((b - u.1 : ℤ) : ℝ)
      exact_mod_cast (show 0 ≤ b - u.1 by omega)
    rw [max_eq_left hgap, hroot, growth_offset n θ U u v, ← km4_cover_third_sq hR.le]
    have htime : ((v - u).1 : ℝ) / m ≤ 2 * t * K ^ 3 := by
      apply (div_le_iff₀ (zero_lt_one.trans_le hm)).2
      have he : 2 * t * K ^ 3 * m = 2 * t * R := by dsimp [m]; field_simp
      rw [he]
      exact hlen
    have hA : l ≤ U.transverse := (hbounds θ).1
    have hH : l ≤ U.height := (hbounds θ).2.2.1
    have hH' : U.height ≤ L := (hbounds θ).2.2.2
    have hpos : B * (z + ((v - u).1 : ℝ) / m) * (q / K) ≤ z * S * (U.height * q) := by
      have hz₀ : 0 ≤ z := zero_le_one.trans hz
      have htime' : z + ((v - u).1 : ℝ) / m ≤ z * (1 + 2 * t * K ^ 3) := by
        calc
          _ ≤ z + 2 * t * K ^ 3 := add_le_add_right htime _
          _ = z * 1 + 1 * (2 * t * K ^ 3) := by ring
          _ ≤ z * 1 + z * (2 * t * K ^ 3) :=
            add_le_add_right (mul_le_mul_of_nonneg_right hz
              (show 0 ≤ 2 * t * K ^ 3 by positivity)) _
          _ = _ := by ring
      calc
        _ ≤ B * (z * (1 + 2 * t * K ^ 3)) * (q / K) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left htime' hB.le) (by positivity)
        _ = z * S * (l * q) := by dsimp [S]; field_simp
        _ ≤ _ := by gcongr
    have hneg : D * δ v * (U.height * q) ≤ c * (δ v * (U.transverse * q ^ 2)) / (q / K) := by
      have hδ : 0 ≤ δ v := abs_nonneg _
      have hDH : D * U.height ≤ c * K * U.transverse :=
        (mul_le_mul_of_nonneg_left hH' hD.le).trans
          (hcoef.trans (mul_le_mul_of_nonneg_left hA (by positivity)))
      calc
        _ = (D * U.height) * (δ v * q) := by ring
        _ ≤ (c * K * U.transverse) * (δ v * q) :=
          mul_le_mul_of_nonneg_right hDH (mul_nonneg hδ hq.le)
        _ = _ := by field_simp
    exact (show _ ≤ (z * S - D * δ v) * (U.height * q) by
      rw [sub_mul]
      exact sub_le_sub hpos hneg).trans_lt ((lt_div_iff₀ hden).1 hπ)
  obtain ⟨Z, hZ, hZ₀, hmom, hupper⟩ := growth_strip_sup P X hX hc hB hS htail hp₀
  refine ⟨Z, hZ, hZ₀, hmom.trans ?_, ?_⟩
  · change (M : ℝ≥0∞) * _ ≤ _
    rw [← ENNReal.ofReal_coe_nnreal (p := M), ← ENNReal.ofReal_mul M.coe_nonneg]
    exact ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right zero_le_one)
  · filter_upwards [hupper] with w hw i h
    exact le_sub_iff_add_le.mpr (hw i)

end FPPFluctuations.Landscape.Lattice
