module

public import FPPFluctuations.Landscape.Main.Lattice.Positivity.Grid
public import FPPFluctuations.Frozen.Landscape.Defs.SigmaProbeSpacing
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! Common rounded lengths and separation for neighboring twentieth powers,
as used in landscape.tex lines 851–858. -/

public section

open FPPCurvature

namespace FPPFluctuations.Landscape.Lattice

private theorem sigma_floor_layer (ζ : ProbeExponent) (k : ℕ+) (x : ℝ)
    (lo : (((k : ℕ) : ℝ) ^ 20) ^ (1 + (ζ : ℝ)) + ((k : ℕ) : ℝ) ^ 19 ≤ x)
    (hi : x < 2 * (((k : ℕ) : ℝ) ^ 20) ^ (1 + (ζ : ℝ))) :
    ∃ m : ℕ+, admissibleLayers ζ k m ∧
      x - ((k : ℕ) : ℝ) ^ 19 ≤ ((layerLength k m : ℕ) : ℝ) ∧
      ((layerLength k m : ℕ) : ℝ) ≤ x := by
  let L : ℝ := ((k : ℕ) : ℝ) ^ 19
  let A : ℝ := (((k : ℕ) : ℝ) ^ 20) ^ (1 + (ζ : ℝ))
  have hk : (0 : ℝ) < (k : ℕ) := by exact_mod_cast k.pos
  have hL : 0 < L := pow_pos hk _
  have hA : 0 < A := Real.rpow_pos_of_pos (pow_pos hk _) _
  change A + L ≤ x at lo
  change x < 2 * A at hi
  have hx : 0 ≤ x / L := div_nonneg (by linarith) hL.le
  let m := ⌊x / L⌋₊
  have hmlo : A / L ≤ (m : ℝ) := by
    have hh := Nat.lt_floor_add_one (x / L)
    have hxl : A / L + 1 ≤ x / L := by
      rw [le_div_iff₀ hL]
      rw [add_mul, div_mul_cancel₀ _ hL.ne', one_mul]
      exact lo
    linarith only [hh, hxl]
  have hmpos : 0 < m := by exact_mod_cast (div_pos hA hL).trans_le hmlo
  refine ⟨⟨m, hmpos⟩, ?_, ?_, ?_⟩
  · change ⌈A / L⌉₊ ≤ m ∧ m < 2 * ⌈A / L⌉₊
    refine ⟨Nat.ceil_le.mpr hmlo, ?_⟩
    have hh := (Nat.floor_le hx).trans_lt ((div_lt_iff₀ hL).mpr
      (show x < (2 * (A / L)) * L by rw [mul_assoc, div_mul_cancel₀ _ hL.ne']; exact hi))
    have ht := hh.trans_le (mul_le_mul_of_nonneg_left (Nat.le_ceil (A / L)) (by norm_num : (0 : ℝ) ≤ 2))
    exact_mod_cast ht
  · change x - L ≤ ((m * (k : ℕ) ^ 19 : ℕ) : ℝ)
    push_cast
    change x - L ≤ (m : ℝ) * L
    have hh := (div_lt_iff₀ hL).mp (Nat.lt_floor_add_one (x / L))
    linarith only [hh, show ((m : ℝ) + 1) * L = (m : ℝ) * L + L by ring]
  · change ((m * (k : ℕ) ^ 19 : ℕ) : ℝ) ≤ x
    push_cast
    exact (le_div_iff₀ hL).mp (Nat.floor_le hx)

theorem km4_sigma_common_lengths (ζ : ProbeExponent) (k k' : ℕ+)
    (hk : 20 ≤ (k : ℕ)) (hkk : k ≤ k')
    (hr : ((k' : ℕ) : ℝ) ^ 20 ≤ (6 / 5 : ℝ) * ((k : ℕ) : ℝ) ^ 20) :
    let n : ℝ := ((k : ℕ) : ℝ) ^ 20
    ∃ m m' : ℕ+, admissibleLayers ζ k m ∧ admissibleLayers ζ k' m' ∧
      let S : ℝ := ((layerLength k m : ℕ) : ℝ)
      let T : ℝ := ((layerLength k' m' : ℕ) : ℝ)
      (n ≤ S ∧ n ≤ T) ∧ (S ≤ 2 * n ^ (1 + (ζ : ℝ)) ∧ T ≤ 2 * n ^ (1 + (ζ : ℝ))) ∧
      |S - T| ≤ 2 * ((k : ℕ) : ℝ) ^ 19 := by
  let a : ℝ := (k : ℕ)
  let b : ℝ := (k' : ℕ)
  let n : ℝ := a ^ 20
  let n' : ℝ := b ^ 20
  let p : ℝ := 1 + (ζ : ℝ)
  let A := n ^ p
  let A' := n' ^ p
  let x := 3 * A / 2
  have ha : 20 ≤ a := by change (20 : ℝ) ≤ ((k : ℕ) : ℝ); exact_mod_cast hk
  have hab : a ≤ b := by
    change ((k : ℕ) : ℝ) ≤ ((k' : ℕ) : ℝ)
    exact_mod_cast hkk
  have hb : 20 ≤ b := ha.trans hab
  have hn : 1 ≤ n := one_le_pow₀ (by linarith)
  have hnn : n ≤ n' := pow_le_pow_left₀ (by linarith) hab _
  have hp : 1 ≤ p := by
    have := ζ.2.1
    dsimp [p]
    linarith
  have hp' : p ≤ 3 / 2 := by
    have := ζ.2.2
    dsimp [p]
    linarith
  have hA : n ≤ A := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hn hp
  have hAA' : A ≤ A' := Real.rpow_le_rpow (by positivity) hnn (by linarith)
  have hrp : (6 / 5 : ℝ) ^ p ≤ 4 / 3 := by
    apply (Real.rpow_le_rpow_of_exponent_le (by norm_num) hp').trans
    have he : ((6 / 5 : ℝ) ^ (3 / 2 : ℝ)) ^ 2 = (6 / 5 : ℝ) ^ (3 : ℕ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 6 / 5)]
      norm_num [Real.rpow_natCast]
    have hn0 := Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 6 / 5) (3 / 2)
    apply (sq_le_sq₀ hn0 (by norm_num)).mp
    rw [he]
    norm_num
  have hA' : A' ≤ 4 / 3 * A := calc
    _ ≤ ((6 / 5 : ℝ) * n) ^ p := Real.rpow_le_rpow (by positivity) hr (by linarith)
    _ = _ := Real.mul_rpow (by norm_num) (by positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_right hrp (by positivity)
  have hL : 20 * a ^ 19 ≤ n := by
    dsimp [n]
    rw [show (20 : ℕ) = 19 + 1 by decide, pow_succ]
    exact mul_comm (20 : ℝ) _ ▸ mul_le_mul_of_nonneg_left ha (by positivity)
  have hL' : 20 * b ^ 19 ≤ (6 / 5 : ℝ) * n := by
    refine le_trans ?_ hr
    change _ ≤ b ^ 20
    rw [show (20 : ℕ) = 19 + 1 by decide, pow_succ, mul_comm 20]
    exact mul_le_mul_of_nonneg_left hb (by positivity)
  have hwidth : b ^ 19 ≤ 2 * a ^ 19 := by
    have hh : b ^ 19 * a ≤ a ^ 19 * ((6 / 5 : ℝ) * a) := calc
      _ ≤ b ^ 19 * b := mul_le_mul_of_nonneg_left hab (by positivity)
      _ ≤ _ := by
        change b ^ 20 ≤ _
        convert hr using 1
        rw [show (20 : ℕ) = 19 + 1 by decide, pow_succ]
        ring
    have ht : b ^ 19 ≤ (6 / 5 : ℝ) * a ^ 19 := by
      apply le_of_mul_le_mul_right _ (show 0 < a by linarith)
      convert hh using 1
      ring
    exact ht.trans (by gcongr; norm_num)
  obtain ⟨m, hm, hlo, hhi⟩ := sigma_floor_layer ζ k x
    (by change A + a ^ 19 ≤ x; dsimp only [x]; linarith only [hL, hA, hn])
    (by change x < 2 * A; dsimp only [x]; linarith only [hA, hn])
  obtain ⟨m', hm', hlo', hhi'⟩ := sigma_floor_layer ζ k' x
    (by change A' + b ^ 19 ≤ x; dsimp only [x]; linarith only [hA', hL', hA, hn])
    (by change x < 2 * A'; dsimp only [x]; linarith only [hAA', hA, hn])
  refine ⟨m, m', hm, hm', ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · change n ≤ _
    exact le_trans (by change n ≤ x - a ^ 19; dsimp only [x]; linarith only [hL, hA, hn]) hlo
  · change n ≤ _
    exact le_trans (by change n ≤ x - b ^ 19; dsimp only [x]; linarith only [hL', hA, hn]) hlo'
  · exact hhi.trans (by change x ≤ 2 * A; dsimp only [x]; linarith only [hA, hn])
  · exact hhi'.trans (by change x ≤ 2 * A; dsimp only [x]; linarith only [hA, hn])
  · apply abs_le.mpr
    change x - a ^ 19 ≤ _ at hlo
    change x - b ^ 19 ≤ _ at hlo'
    change _ ≤ x at hhi hhi'
    have hnon : 0 ≤ a ^ 19 := by positivity
    constructor <;> linarith only [hlo, hlo', hhi, hhi', hwidth, hnon]

theorem km4_sigma_spacing_window (k k' : ℕ+) (hkk : k ≤ k')
    (hr : ((k' : ℕ) : ℝ) ^ 20 ≤ (6 / 5 : ℝ) * ((k : ℕ) : ℝ) ^ 20) :
    let n : ℝ := ((k : ℕ) : ℝ) ^ 20
    let n' : ℝ := ((k' : ℕ) : ℝ) ^ 20
    let w : ℝ := (sigmaProbeSpacing k' : ℝ)
    (n ^ ((2 : ℝ) / 3) ≤ w ∧ w ≤ 3 * n ^ ((2 : ℝ) / 3)) ∧
      (n' ^ ((2 : ℝ) / 3) ≤ w ∧ w ≤ 3 * n' ^ ((2 : ℝ) / 3)) := by
  let n : ℝ := ((k : ℕ) : ℝ) ^ 20
  let n' : ℝ := ((k' : ℕ) : ℝ) ^ 20
  let p : ℝ := 2 / 3
  have hn : 1 ≤ n := one_le_pow₀ (by exact_mod_cast k.pos)
  have hnn : n ≤ n' := pow_le_pow_left₀ (by positivity) (by exact_mod_cast hkk) _
  have hp : 0 ≤ p := by norm_num [p]
  have hpow : n ^ p ≤ n' ^ p := Real.rpow_le_rpow (by positivity) hnn hp
  have hconst : (6 / 5 : ℝ) ^ p ≤ 6 / 5 := by
    have hh := Real.rpow_le_rpow_of_exponent_le (show (1 : ℝ) ≤ 6 / 5 by norm_num)
      (show p ≤ 1 by norm_num [p])
    simpa only [Real.rpow_one] using hh
  have hscale : n' ^ p ≤ (6 / 5 : ℝ) * n ^ p := calc
    _ ≤ ((6 / 5 : ℝ) * n) ^ p := Real.rpow_le_rpow (by positivity) hr hp
    _ = (6 / 5 : ℝ) ^ p * n ^ p := Real.mul_rpow (by norm_num) (by positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_right hconst (by positivity)
  have hcast : sigmaProbeSpacing k' = ⌈n' ^ p⌉ := by
    simp only [sigmaProbeSpacing, n', p, Nat.cast_pow]
  have hhi : (sigmaProbeSpacing k' : ℝ) ≤ 3 * n ^ p := by
    rw [hcast]
    have hone := Real.one_le_rpow hn hp
    exact (Int.ceil_lt_add_one _).le.trans (by linarith only [hscale, hone])
  have hlo : n' ^ p ≤ (sigmaProbeSpacing k' : ℝ) := by rw [hcast]; exact Int.le_ceil _
  exact ⟨⟨hpow.trans hlo, hhi⟩, ⟨hlo, hhi.trans (by gcongr)⟩⟩

private theorem sigma_grid_log_sq {a s : ℝ} (ha : 1 ≤ a)
    (hs : 0 ≤ s) (hsize : s ≤ 2 * a ^ (40 : ℕ)) :
    Real.log (2 + s) ^ 2 ≤ 1920 ^ 2 * a ^ (1 / 6 : ℝ) := by
  let e : ℝ := 1 / 480
  have haz : 0 < a := zero_lt_one.trans_le ha
  have hp := one_le_pow₀ (n := 40) ha
  have hlog := Real.log_le_rpow_div (x := 2 + s) (by positivity) (show 0 < e by norm_num [e])
  have hpow : (2 + s) ^ e ≤ 4 * a ^ (1 / 12 : ℝ) := calc
    _ ≤ (4 * a ^ (40 : ℕ)) ^ e :=
      Real.rpow_le_rpow (by positivity) (by linarith only [hsize, hp]) (by norm_num [e])
    _ = (4 : ℝ) ^ e * a ^ (1 / 12 : ℝ) := by
      rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_natCast_mul haz.le]
      norm_num [e]
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (by
        have h := Real.rpow_le_rpow_of_exponent_le (show (1 : ℝ) ≤ 4 by norm_num)
          (show e ≤ 1 by norm_num [e])
        simpa only [Real.rpow_one] using h) (by positivity)
  have hlog' : Real.log (2 + s) ≤ 1920 * a ^ (1 / 12 : ℝ) := by
    refine hlog.trans ?_
    apply (div_le_iff₀ (show 0 < e by norm_num [e])).mpr
    convert hpow using 1
    dsimp [e]
    ring
  calc
    _ ≤ (1920 * a ^ (1 / 12 : ℝ)) ^ 2 := pow_le_pow_left₀
      (Real.log_nonneg (by linarith)) hlog' _
    _ = _ := by
      rw [mul_pow, ← Real.rpow_natCast (a ^ (1 / 12 : ℝ)) 2, ← Real.rpow_mul haz.le]
      norm_num

theorem km4_sigma_length_rate {a s d w : ℝ} (ha : 1 ≤ a) (hs : 0 ≤ s) (hd : 0 ≤ d)
    (hsize : s ≤ 2 * a ^ (40 : ℕ)) (hgap : d ≤ 2 * a ^ (19 : ℕ))
    (hw : (a ^ (20 : ℕ)) ^ (2 / 3 : ℝ) ≤ w) :
    Real.sqrt (Real.pi / (2 * w)) * ((1 + d) ^ (1 / 3 : ℝ) * Real.log (2 + s) ^ 2) ≤
      (3 * 1920 ^ 2 * Real.sqrt (Real.pi / 2)) * a ^ (-(1 / 6) : ℝ) := by
  have ha₀ : 0 < a := zero_lt_one.trans_le ha
  have hw₀ : 0 < w := (Real.rpow_pos_of_pos (pow_pos ha₀ _) _).trans_le hw
  have hd' : (1 + d) ^ (1 / 3 : ℝ) ≤ 3 * a ^ (19 / 3 : ℝ) := calc
    _ ≤ (3 * a ^ (19 : ℕ)) ^ (1 / 3 : ℝ) := Real.rpow_le_rpow (by positivity)
      (by linarith only [hgap, one_le_pow₀ (n := 19) ha]) (by norm_num)
    _ = (3 : ℝ) ^ (1 / 3 : ℝ) * a ^ (19 / 3 : ℝ) := by
      rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_natCast_mul ha₀.le]
      norm_num
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (by
        have h := Real.rpow_le_rpow_of_exponent_le (show (1 : ℝ) ≤ 3 by norm_num)
          (show (1 / 3 : ℝ) ≤ 1 by norm_num)
        simpa only [Real.rpow_one] using h) (by positivity)
  have hroot : a ^ (20 / 3 : ℝ) ≤ Real.sqrt w := by
    have hh := Real.sqrt_le_sqrt hw
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity), ← Real.rpow_natCast_mul ha₀.le] at hh
    convert hh using 2
    norm_num
  let r := Real.sqrt (Real.pi / (2 * w))
  have hr : r * a ^ (20 / 3 : ℝ) ≤ Real.sqrt (Real.pi / 2) := calc
    _ ≤ r * Real.sqrt w := mul_le_mul_of_nonneg_left hroot (Real.sqrt_nonneg _)
    _ = _ := by
      dsimp [r]
      rw [← Real.sqrt_mul (by positivity : 0 ≤ Real.pi / (2 * w))]
      congr 1
      field_simp [hw₀.ne']
  have hr' : r ≤ Real.sqrt (Real.pi / 2) * a ^ (-(20 / 3) : ℝ) := by
    rw [Real.rpow_neg ha₀.le, ← div_eq_mul_inv]
    exact (le_div_iff₀ (by positivity)).mpr hr
  have hl := sigma_grid_log_sq ha hs hsize
  calc
    _ ≤ (Real.sqrt (Real.pi / 2) * a ^ (-(20 / 3) : ℝ)) *
        ((3 * a ^ (19 / 3 : ℝ)) * (1920 ^ 2 * a ^ (1 / 6 : ℝ))) := by gcongr
    _ = (3 * 1920 ^ 2 * Real.sqrt (Real.pi / 2)) *
        (a ^ (-(20 / 3) : ℝ) * a ^ (19 / 3 : ℝ) * a ^ (1 / 6 : ℝ)) := by ring
    _ = _ := by rw [← Real.rpow_add ha₀, ← Real.rpow_add ha₀]; norm_num

end FPPFluctuations.Landscape.Lattice
