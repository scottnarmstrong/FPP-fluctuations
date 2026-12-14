module

public import FPPFluctuations.Landscape.Main.Lattice.Regular.Boxes
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-! Polynomial weighting of compact-box Hölder moments and recovery of the unpowered norm. -/

public section

namespace FPPFluctuations.Landscape.Lattice

open KPZDirectedLandscape KPZDirectedLandscape.FieldProbability MeasureTheory Set
open scoped ENNReal NNReal

/-- The spatial weight base for the interval at index `k`. -/
@[expose] noncomputable def km4RegularWeight (k : ℤ) : ℝ := 1 + |(k : ℝ)|

theorem km4_regular_weight_one_le (k : ℤ) : 1 ≤ km4RegularWeight k :=
  le_add_of_nonneg_right (abs_nonneg _)

private theorem regular_weight_pos (k : ℤ) : 0 < km4RegularWeight k :=
  zero_lt_one.trans_le (km4_regular_weight_one_le k)

private theorem regular_weight_summable :
    Summable (fun k : ℤ => (km4RegularWeight k) ^ (-2 : ℝ)) := by
  have hn : Summable (fun n : ℕ => (1 + (n : ℝ)) ^ (-2 : ℝ)) := by
    apply ((Real.summable_one_div_nat_add_rpow 1 2).mpr (by norm_num)).congr
    intro n
    rw [abs_of_nonneg (by positivity : 0 ≤ (n : ℝ) + 1), add_comm (n : ℝ),
      Real.rpow_neg (by positivity : 0 ≤ 1 + (n : ℝ)), one_div]
  rw [summable_int_iff_summable_nat_and_neg]
  constructor
  · apply hn.congr
    intro n
    rw [km4RegularWeight, Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)]
  · apply hn.congr
    intro n
    rw [km4RegularWeight, Int.cast_neg, abs_neg, Int.cast_natCast,
      abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)]

/-- Polynomial local moments give a common random bound after increasing their exponent by two. -/
theorem km4_regular_weighted_ae {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] (H : ℤ → Ω → ℝ≥0∞) (hH : ∀ k, Measurable (H k))
    (C b : ℝ) (hC : 0 ≤ C)
    (hm : ∀ k, ∫⁻ f, H k f ∂μ ≤ ENNReal.ofReal (C * km4RegularWeight k ^ b)) :
    ∀ᵐ f ∂μ, ∃ A : ℝ, 0 ≤ A ∧ ∀ k,
      H k f ≤ ENNReal.ofReal (A * km4RegularWeight k ^ (b + 2)) := by
  let w (k : ℤ) := km4RegularWeight k
  let G (k : ℤ) (f : Ω) := ENNReal.ofReal (w k ^ (-(b + 2))) * H k f
  let B (a : ℝ) := ⋃ k : ℤ, {f | ENNReal.ofReal a ≤ G k f}
  let bad := {f | ¬ ∃ A : ℝ, 0 ≤ A ∧ ∀ k,
    H k f ≤ ENNReal.ofReal (A * w k ^ (b + 2))}
  let L := ∑' k : ℤ, ENNReal.ofReal (C * w k ^ (-2 : ℝ))
  have hL : L ≠ ∞ := by
    dsimp only [L]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => mul_nonneg hC (Real.rpow_nonneg (regular_weight_pos k).le _))
      (regular_weight_summable.mul_left C)]
    exact ENNReal.ofReal_ne_top
  have hg (k : ℤ) : Measurable (G k) := measurable_const.mul (hH k)
  have hmoment (k : ℤ) :
      ∫⁻ f, G k f ∂μ ≤ ENNReal.ofReal (C * w k ^ (-2 : ℝ)) := by
    change (∫⁻ f, ENNReal.ofReal (w k ^ (-(b + 2))) * H k f ∂μ) ≤ _
    rw [lintegral_const_mul _ (hH k)]
    refine (mul_le_mul_right (hm k) _).trans_eq ?_
    have hw := regular_weight_pos k
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hw.le _)]
    congr 1
    rw [mul_left_comm, ← Real.rpow_add hw, show -(b + 2) + b = -2 by ring]
  have hbad (a : ℝ) (ha : 0 < a) : bad ⊆ B a := by
    intro f hf
    by_contra hb
    apply hf
    refine ⟨a, ha.le, fun k => ?_⟩
    have hglt : G k f ≤ ENNReal.ofReal a := by
      exact le_of_not_ge (fun h => hb (mem_iUnion.mpr ⟨k, h⟩))
    let W := (w k) ^ (b + 2)
    have hW : 0 < W := Real.rpow_pos_of_pos (regular_weight_pos k) _
    have he : G k f * ENNReal.ofReal W = H k f := by
      dsimp only [G, W]
      rw [mul_right_comm, ← ENNReal.ofReal_mul (Real.rpow_nonneg (regular_weight_pos k).le _),
        ← Real.rpow_add (regular_weight_pos k), neg_add_cancel, Real.rpow_zero,
        ENNReal.ofReal_one, one_mul]
    rw [← he, ENNReal.ofReal_mul ha.le]
    exact mul_le_mul_left hglt _
  have hbound (a : ℝ) (ha : 0 < a) : ENNReal.ofReal a * μ bad ≤ L := by
    calc
      ENNReal.ofReal a * μ bad ≤ ENNReal.ofReal a * μ (B a) :=
        mul_le_mul_right (measure_mono (hbad a ha)) _
      _ ≤ ENNReal.ofReal a * ∑' k, μ {f | ENNReal.ofReal a ≤ G k f} :=
        mul_le_mul_right (measure_iUnion_le _) _
      _ = ∑' k, ENNReal.ofReal a * μ {f | ENNReal.ofReal a ≤ G k f} :=
        ENNReal.tsum_mul_left.symm
      _ ≤ L := ENNReal.tsum_le_tsum fun k =>
        (mul_meas_ge_le_lintegral (hg k) _).trans (hmoment k)
  change μ bad = 0
  by_contra hm₀
  have hmass : 0 < (μ bad).toReal := ENNReal.toReal_pos hm₀ (measure_ne_top μ bad)
  let a := (L.toReal + 1) / (μ bad).toReal
  have ha : 0 < a := div_pos (by positivity) hmass
  have hle := ENNReal.toReal_mono hL (hbound a ha)
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal ha.le] at hle
  dsimp only [a] at hle
  rw [div_mul_cancel₀ _ hmass.ne'] at hle
  linarith

/-- The origin in the common parameter square. -/
@[expose] def km4RegularOrigin : RegularSquare :=
  ⟨0, ⟨le_rfl, ⟨zero_le_one, zero_le_one⟩⟩⟩

private theorem regular_le_of_pow_le {a M : ℝ} (hM : 1 ≤ M)
    (h : ENNReal.ofReal (a ^ (12 : ℕ)) ≤ ENNReal.ofReal M) : a ≤ M := by
  by_cases ha : 1 ≤ a
  · exact (le_self_pow₀ ha (by decide : (12 : ℕ) ≠ 0)).trans
      ((ENNReal.ofReal_le_ofReal_iff (zero_le_one.trans hM)).mp h)
  · exact (le_of_not_ge ha).trans hM

private theorem regular_quotient_le (f : C(RegularSquare, ℝ)) {M : ℝ} (hM : 1 ≤ M)
    (h : holderSeminormPow 12 (1 / 12) f ≤ ENNReal.ofReal M)
    (u v : RegularSquare) (hne : u ≠ v) :
    |f u - f v| / dist u v ^ ((1 : ℝ) / 12) ≤ M := by
  have hp : ENNReal.ofReal (dist (f u) (f v) ^ ((12 : ℝ≥0) : ℝ) / dist u v ^
      (((1 / 12 : ℝ≥0) : ℝ) * ((12 : ℝ≥0) : ℝ))) ≤ ENNReal.ofReal M := by
    unfold holderSeminormPow at h
    exact (le_iSup_of_le u (le_iSup_of_le v (le_iSup (fun _ : u ≠ v => _) hne))).trans h
  apply regular_le_of_pow_le hM
  have he : (((1 / 12 : ℝ≥0) : ℝ) * ((12 : ℝ≥0) : ℝ)) = 1 := by norm_num
  have hd : (dist u v ^ ((1 : ℝ) / 12)) ^ (12 : ℕ) = dist u v := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul dist_nonneg]
    norm_num
  rw [div_pow, hd]
  rw [he, Real.rpow_one, Real.dist_eq, show ((12 : ℝ≥0) : ℝ) = ((12 : ℕ) : ℝ) by norm_num,
    Real.rpow_natCast] at hp
  exact hp

/-- Box moments control the full norm on every fixed-time spatial slice. -/
theorem km4_regular_holderNorm_le (K : Field) (x δ T : ℝ) (hδ : 0 < δ) (hδT : δ < T)
    (k : ℤ) (M : ℝ) (hM : 1 ≤ M)
    (h : let f := K.comp (km4RegularPoint x δ T hδ hδT.le k)
      ENNReal.ofReal (|f km4RegularOrigin| ^ (12 : ℕ)) + holderSeminormPow 12 (1 / 12) f ≤
        ENNReal.ofReal M)
    (t : ℝ) (ht : 0 < t) (hlo : δ ≤ t) (hhi : t ≤ T) :
    holderNorm (1 / 12) k (fieldAt K 0 t ht x) ≤ ENNReal.ofReal (3 * M) := by
  let f := K.comp (km4RegularPoint x δ T hδ hδT.le k)
  have ha : |f km4RegularOrigin| ≤ M := regular_le_of_pow_le hM (le_self_add.trans h)
  have hs : holderSeminormPow 12 (1 / 12) f ≤ ENNReal.ofReal M := le_add_self.trans h
  have hv (u : RegularSquare) : |f u| ≤ 2 * M := by
    have H : |f u - f km4RegularOrigin| ≤ M := by
      by_cases he : u = km4RegularOrigin
      · rw [he, sub_self, abs_zero]
        exact zero_le_one.trans hM
      have hd : 0 < dist u km4RegularOrigin ^ ((1 : ℝ) / 12) :=
        Real.rpow_pos_of_pos (dist_pos.mpr he) _
      refine ((div_le_iff₀ hd).mp (regular_quotient_le f hM hs u km4RegularOrigin he)).trans ?_
      apply mul_le_of_le_one_right (zero_le_one.trans hM)
      exact Real.rpow_le_one dist_nonneg (km4_regular_square_dist_le _ _) (by norm_num)
    have hdiff := (abs_sub_abs_le_abs_sub (f u) (f km4RegularOrigin)).trans H
    linarith
  have heval (y : Icc (k : ℝ) (k + 1)) :
      ∃ u : RegularSquare, u.1.1 = (t - δ) / (T - δ) ∧ u.1.2 = (y : ℝ) - k ∧
        f u = fieldAt K 0 t ht x y := by
    obtain ⟨u, hy, hu⟩ := km4_regular_square_point x δ T hδ hδT k t ht hlo hhi y
    refine ⟨u, ?_, hy, congrArg (fun z : R4up => K z) hu⟩
    have htime := congrArg (fun z : R4up => z.1.2.2.2) hu
    change δ + (T - δ) * u.1.1 = t at htime
    apply (eq_div_iff (sub_ne_zero.mpr hδT.ne')).mpr
    rw [mul_comm]
    linarith only [htime]
  unfold holderNorm
  have hsup : (⨆ y : Icc (k : ℝ) (k + 1), ENNReal.ofReal |fieldAt K 0 t ht x y|) ≤
      ENNReal.ofReal (2 * M) := by
    refine iSup_le fun y => ?_
    obtain ⟨u, _, _, hu⟩ := heval y
    rw [← hu]
    exact ENNReal.ofReal_le_ofReal (hv u)
  have hsemi : (⨆ y : Icc (k : ℝ) (k + 1), ⨆ z : Icc (k : ℝ) (k + 1),
      ⨆ _ : y ≠ z, ENNReal.ofReal (|fieldAt K 0 t ht x y - fieldAt K 0 t ht x z| /
        |(y : ℝ) - z| ^ ((1 : ℝ) / 12))) ≤ ENNReal.ofReal M := by
    refine iSup_le fun y => iSup_le fun z => iSup_le fun hyz => ?_
    obtain ⟨u, hu₁, hu₂, hu⟩ := heval y
    obtain ⟨v, hv₁, hv₂, hv⟩ := heval z
    have hd : dist u v = |(y : ℝ) - z| := by
      rw [km4_regular_square_dist, hu₁, hv₁, dist_self, hu₂, hv₂,
        max_eq_right dist_nonneg, Real.dist_eq, sub_sub_sub_cancel_right]
    have hne : u ≠ v := by
      intro he
      rw [he, dist_self] at hd
      exact hyz (Subtype.ext (sub_eq_zero.mp (abs_eq_zero.mp hd.symm)))
    rw [← hu, ← hv, ← hd]
    exact ENNReal.ofReal_le_ofReal (regular_quotient_le f hM hs u v hne)
  exact (add_le_add hsup hsemi).trans_eq (by
    rw [← ENNReal.ofReal_add (by positivity) (zero_le_one.trans hM)]
    congr 1
    ring)

end FPPFluctuations.Landscape.Lattice
