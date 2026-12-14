module

public import FPPFluctuations.Landscape.Main.Lattice.Compose.CompactMaximum
public import KPZDirectedLandscape.Frozen.Defs.MetricComposition
import FPPFluctuations.Landscape.Main.Lattice.Upper.Exhaustion
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Topology.Order.Compact

/-! Window bounds imply uniform coercivity near each ordered time triple, as
required for extending composition from a countable dense family (ls:954). -/

public section

namespace FPPFluctuations.Landscape.Lattice

open KPZDirectedLandscape MeasureTheory Filter Set
open scoped ENNReal Topology

/-- The probability-zero criterion used for removing a cutoff. -/
theorem km4_compose_null_of_tendsto {a : ℝ≥0∞} {B : ℕ → ℝ≥0∞}
    (hB : Tendsto B atTop (𝓝 0)) (h : ∀ᶠ j in atTop, a ≤ B j) : a = 0 :=
  nonpos_iff_eq_zero.mp (ge_of_tendsto hB h)

private theorem compose_ae_tiles (μ : FieldLaw) {c C t : ℝ}
    (hc : 0 < c) (hC : 0 < C) (a : ℕ → ℝ) (b : ℝ)
    (hwin : ∀ A v : ℝ, 1 ≤ v →
      (μ : Measure Field) {K | ∃ (s r : ℝ) (hsr : s < r),
        s ∈ Icc b (b + t) ∧ r - s ≤ t ∧
        ∃ x ∈ Icc A (A + t ^ ((2 : ℝ) / 3)), ∃ y : ℝ,
          v * t ^ ((1 : ℝ) / 3) < fieldAt K s r hsr x y + c * |x - y| ^ 2 / t}
        ≤ ENNReal.ofReal (C * Real.exp (-c * v ^ ((3 : ℝ) / 2)))) :
    ∀ᵐ K ∂(μ : Measure Field), ∃ M : ℕ, ∀ j (s r : ℝ) (hsr : s < r),
      s ∈ Icc b (b + t) → r - s ≤ t →
      ∀ x ∈ Icc (a j) (a j + t ^ ((2 : ℝ) / 3)), ∀ y : ℝ,
        fieldAt K s r hsr x y + c * |x - y| ^ 2 / t ≤
          ((M : ℝ) + j) * t ^ ((1 : ℝ) / 3) := by
  let E (M j : ℕ) : Set Field := {K | ∃ (s r : ℝ) (hsr : s < r),
    s ∈ Icc b (b + t) ∧ r - s ≤ t ∧
    ∃ x ∈ Icc (a j) (a j + t ^ ((2 : ℝ) / 3)), ∃ y : ℝ,
      ((M : ℝ) + j) * t ^ ((1 : ℝ) / 3) < fieldAt K s r hsr x y + c * |x - y| ^ 2 / t}
  rw [ae_iff]
  apply km4_compose_null_of_tendsto
    (B := fun M => ENNReal.ofReal ((C / (1 - Real.exp (-c))) * Real.exp (-(c * M))))
  · have harg : Tendsto (fun M : ℕ => -(c * (M : ℝ))) atTop atBot :=
      tendsto_neg_atTop_atBot.comp (tendsto_natCast_atTop_atTop.const_mul_atTop hc)
    rw [← ENNReal.ofReal_zero]
    apply ENNReal.tendsto_ofReal
    simpa only [mul_zero, Function.comp_apply] using
      (Real.tendsto_exp_atBot.comp harg).const_mul (C / (1 - Real.exp (-c)))
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with M hM
  let B (k : ℕ) := E M (k - M)
  have heq : (⋃ j, E M j) = ⋃ j, B (M + j) := by
    simp only [B, Nat.add_sub_cancel_left]
  refine (measure_mono (t := ⋃ j, E M j) ?_).trans ?_
  · intro K hK
    change ¬ (∃ (M : ℕ), _) at hK
    push Not at hK
    have := hK M
    exact mem_iUnion.mpr (by simpa only [E, mem_ofPred_eq] using this)
  rw [heq]
  apply km4_upper_scale_sum μ B hc hC
  intro j
  simp only [B, Nat.add_sub_cancel_left]
  have hval : 1 ≤ (M : ℝ) + j := by
    exact_mod_cast hM.trans (Nat.le_add_right M j)
  refine (hwin (a j) _ hval).trans (ENNReal.ofReal_le_ofReal ?_)
  rw [Nat.cast_add]
  apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) hC.le
  have hp := Real.rpow_le_rpow_of_exponent_le hval (show (1 : ℝ) ≤ 3 / 2 by norm_num)
  rw [Real.rpow_one] at hp
  nlinarith only [mul_le_mul_of_nonneg_left hp hc.le]

private theorem compose_ae_log_tiles (μ : FieldLaw) {c C t : ℝ}
    (hc : 0 < c) (hC : 0 < C) (ht : 0 < t) (a : ℕ → ℝ) (b : ℝ)
    (hwin : ∀ A v : ℝ, 1 ≤ v →
      (μ : Measure Field) {K | ∃ (s r : ℝ) (hsr : s < r),
        s ∈ Icc b (b + t) ∧ r - s ≤ t ∧
        ∃ x ∈ Icc A (A + t ^ ((2 : ℝ) / 3)), ∃ y : ℝ,
          v * t ^ ((1 : ℝ) / 3) < fieldAt K s r hsr x y + c * |x - y| ^ 2 / t}
        ≤ ENNReal.ofReal (C * Real.exp (-c * v ^ ((3 : ℝ) / 2)))) :
    ∀ᵐ K ∂(μ : Measure Field), ∃ M : ℕ, ∀ j (s r : ℝ) (hsr : s < r),
      s ∈ Icc b (b + t) → r - s ≤ t →
      ∀ x ∈ Icc (a j) (a j + t ^ ((2 : ℝ) / 3)), ∀ y : ℝ,
        fieldAt K s r hsr x y + c * |x - y| ^ 2 / t ≤
          ((M : ℝ) + (2 / c) * Real.log (j + 1)) * t ^ ((1 : ℝ) / 3) := by
  let v (j : ℕ) := 1 + (2 / c) * Real.log ((j : ℝ) + 1)
  let E (j : ℕ) : Set Field := {K | ∃ (s r : ℝ) (hsr : s < r),
    s ∈ Icc b (b + t) ∧ r - s ≤ t ∧
    ∃ x ∈ Icc (a j) (a j + t ^ ((2 : ℝ) / 3)), ∃ y : ℝ,
      v j * t ^ ((1 : ℝ) / 3) < fieldAt K s r hsr x y + c * |x - y| ^ 2 / t}
  have hH := Real.rpow_nonneg ht.le ((1 : ℝ) / 3)
  have hlog (j : ℕ) : 0 ≤ Real.log ((j : ℝ) + 1) :=
    Real.log_nonneg (le_add_of_nonneg_left (Nat.cast_nonneg j))
  have hv (j : ℕ) : 1 ≤ v j := le_add_of_nonneg_right (mul_nonneg (by positivity) (hlog j))
  have hs : Summable (fun j : ℕ => C * (((j : ℝ) + 1) ^ (2 : ℕ))⁻¹) := by
    have h := (summable_nat_add_iff 1).2 (Real.summable_nat_pow_inv.mpr (by decide : 1 < 2))
    simpa only [Nat.cast_add, Nat.cast_one] using h.mul_left C
  have hsum : (∑' j, (μ : Measure Field) (E j)) ≠ ∞ := by
    refine ne_top_of_le_ne_top
      (b := ∑' j : ℕ, ENNReal.ofReal (C * (((j : ℝ) + 1) ^ (2 : ℕ))⁻¹)) ?_
      (ENNReal.tsum_le_tsum (fun j => (hwin (a j) _ (hv j)).trans ?_))
    · rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hs]
      exact ENNReal.ofReal_ne_top
    · apply ENNReal.ofReal_le_ofReal
      apply mul_le_mul_of_nonneg_left _ hC.le
      have hp := Real.rpow_le_rpow_of_exponent_le (hv j) (show (1 : ℝ) ≤ 3 / 2 by norm_num)
      rw [Real.rpow_one] at hp
      have hcoef : c * (2 / c) = 2 := mul_div_cancel₀ _ hc.ne'
      have harg : -c * v j ^ ((3 : ℝ) / 2) ≤ -(2 * Real.log ((j : ℝ) + 1)) := by
        have hprod := mul_le_mul_of_nonneg_left hp hc.le
        dsimp only [v] at hprod
        rw [mul_add, ← mul_assoc, hcoef, mul_one] at hprod
        linarith only [hprod, hc]
      refine (Real.exp_le_exp.mpr harg).trans_eq ?_
      rw [Real.exp_neg, mul_comm 2, Real.exp_mul, Real.exp_log (by positivity), Real.rpow_two]
  filter_upwards [compose_ae_tiles μ hc hC a b hwin, ae_eventually_notMem hsum] with K hK he
  obtain ⟨M, hM⟩ := hK
  obtain ⟨J, hJ⟩ := eventually_atTop.mp he
  refine ⟨M + J + 1, ?_⟩
  intro j s r hsr hs hlen x hx y
  by_cases hj : J ≤ j
  · have hgood : fieldAt K s r hsr x y + c * |x - y| ^ 2 / t ≤
        v j * t ^ ((1 : ℝ) / 3) :=
      le_of_not_gt (fun h => hJ j hj ⟨s, r, hsr, hs, hlen, x, hx, y, h⟩)
    refine hgood.trans (mul_le_mul_of_nonneg_right ?_ hH)
    dsimp only [v]
    push_cast
    linarith only [Nat.cast_nonneg (α := ℝ) M, Nat.cast_nonneg (α := ℝ) J]
  · refine (hM j s r hsr hs hlen x hx y).trans (mul_le_mul_of_nonneg_right ?_ hH)
    have hj' : (j : ℝ) ≤ J := by exact_mod_cast (lt_of_not_ge hj).le
    push_cast
    linarith only [hj', mul_nonneg (by positivity : 0 ≤ 2 / c) (hlog j)]

/-- On an entire bounded time window the upper bound has a linear spatial
allowance and a quadratic loss. A linear allowance suffices for coercivity. -/
theorem km4_compose_ae_envelope (μ : FieldLaw) {c C t : ℝ}
    (hc : 0 < c) (hC : 0 < C) (ht : 0 < t) (b : ℝ)
    (hwin : ∀ A v : ℝ, 1 ≤ v →
      (μ : Measure Field) {K | ∃ (s r : ℝ) (hsr : s < r),
        s ∈ Icc b (b + t) ∧ r - s ≤ t ∧
        ∃ x ∈ Icc A (A + t ^ ((2 : ℝ) / 3)), ∃ y : ℝ,
          v * t ^ ((1 : ℝ) / 3) < fieldAt K s r hsr x y + c * |x - y| ^ 2 / t}
        ≤ ENNReal.ofReal (C * Real.exp (-c * v ^ ((3 : ℝ) / 2)))) :
    ∀ᵐ K ∂(μ : Measure Field), ∃ A B : ℝ, 0 ≤ B ∧
      ∀ (s r : ℝ) (hsr : s < r), s ∈ Icc b (b + t) → r - s ≤ t →
        ∀ x y : ℝ, fieldAt K s r hsr x y ≤ A + B * |x| - (c / t) * (x - y) ^ 2 := by
  let W := t ^ ((2 : ℝ) / 3)
  let H := t ^ ((1 : ℝ) / 3)
  have hW : 0 < W := Real.rpow_pos_of_pos ht _
  have hH : 0 < H := Real.rpow_pos_of_pos ht _
  let L := 2 / c
  have hL : 0 ≤ L := by dsimp [L]; positivity
  filter_upwards [compose_ae_log_tiles μ hc hC ht (fun j => (j : ℝ) * W) b hwin,
    compose_ae_log_tiles μ hc hC ht (fun j => -((j : ℝ) + 1) * W) b hwin] with K hpos hneg
  obtain ⟨M, hM⟩ := hpos
  obtain ⟨N, hN⟩ := hneg
  refine ⟨((M : ℝ) + N + 1) * H, (L * H) / W, by positivity, ?_⟩
  intro s r hsr hs hlen x y
  let k := ⌊x / W⌋
  have hk : (k : ℝ) ≤ x / W := Int.floor_le _
  have hk' : x / W < (k : ℝ) + 1 := Int.lt_floor_add_one _
  have hx : x ∈ Icc ((k : ℝ) * W) ((k : ℝ) * W + W) := by
    refine ⟨(le_div_iff₀ hW).mp hk, ?_⟩
    rw [← add_one_mul]
    exact ((div_lt_iff₀ hW).mp hk').le
  have hlog (j : ℕ) (hj : (j : ℝ) ≤ |x| / W) : L * Real.log ((j : ℝ) + 1) ≤ L * (|x| / W) := by
    apply mul_le_mul_of_nonneg_left _ hL
    exact (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith only [hj])
  have hlocal : ∃ J : ℝ, J ≤ (M : ℝ) + N + 1 + L * (|x| / W) ∧
      fieldAt K s r hsr x y + c * |x - y| ^ 2 / t ≤ J * H := by
    cases hkr : k with
    | ofNat j =>
      rw [hkr, Int.ofNat_eq_natCast, Int.cast_natCast] at hk hx
      have hj : (j : ℝ) ≤ |x| / W :=
        hk.trans (div_le_div_of_nonneg_right (le_abs_self x) hW.le)
      exact ⟨(M : ℝ) + L * Real.log ((j : ℝ) + 1),
        by linarith only [hlog j hj, Nat.cast_nonneg (α := ℝ) N],
        hM j s r hsr hs hlen x hx y⟩
    | negSucc j =>
      have hk'' : (Int.negSucc j : ℝ) = -((j : ℝ) + 1) := by simp
      rw [hkr, hk''] at hx hk'
      have hj : (j : ℝ) ≤ |x| / W := by
        have h := div_le_div_of_nonneg_right (neg_le_abs x) hW.le
        rw [neg_div] at h
        linarith only [hk', h]
      exact ⟨(N : ℝ) + L * Real.log ((j : ℝ) + 1),
        by linarith only [hlog j hj, Nat.cast_nonneg (α := ℝ) M],
        hN j s r hsr hs hlen x hx y⟩
  obtain ⟨J, hJ, hK⟩ := hlocal
  have hm := mul_le_mul_of_nonneg_right hJ hH.le
  rw [sq_abs] at hK
  linarith only [hK, hm, show
    ((M : ℝ) + N + 1 + L * (|x| / W)) * H =
      ((M : ℝ) + N + 1) * H + (L * H) / W * |x| by ring,
    show c * (x - y) ^ 2 / t = c / t * (x - y) ^ 2 by ring]

private theorem compose_coercive (K : Field) {c t L : ℝ} (hc : 0 < c) (ht : 0 < t)
    (henv : ∃ A B : ℝ, 0 ≤ B ∧
      ∀ (s r : ℝ) (hsr : s < r), s ∈ Icc (-(t / 2)) (t / 2) → r - s ≤ t →
        ∀ x y : ℝ, fieldAt K s r hsr x y ≤ A + B * |x| - (c / t) * (x - y) ^ 2) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ (p : ComposePoint), |p.1.1| ≤ t / 2 →
      |p.1.2.1| ≤ t / 2 → |p.1.2.2.1| ≤ t / 2 → |p.1.2.2.2.2| ≤ t / 2 →
      ∀ z, R < |z| → composeThrough K p z < L := by
  obtain ⟨A, B, hB, h⟩ := henv
  let d := c / t
  have hd : 0 < d := div_pos hc ht
  let H := 2 * A + B * (t / 2) + d * (t / 2) ^ 2 + B ^ 2 / d
  let R := 1 + |H - L| / (d / 4)
  have hR : 0 ≤ R := by dsimp [R]; positivity
  refine ⟨R, hR, ?_⟩
  intro p hx hs hu ht' z hz
  have hleft := h _ _ p.2.1 (abs_le.mp hs)
    (by linarith only [(abs_le.mp hs).1, (abs_le.mp hu).2]) p.1.1 z
  have hright := h _ _ p.2.2 (abs_le.mp hu)
    (by linarith only [(abs_le.mp hu).1, (abs_le.mp ht').2]) z p.1.2.2.2.1
  have hsq : p.1.1 ^ 2 ≤ (t / 2) ^ 2 := by
    rw [← sq_abs p.1.1]
    exact pow_le_pow_left₀ (abs_nonneg _) hx _
  have hpar : z ^ 2 / 2 ≤ (p.1.1 - z) ^ 2 + p.1.1 ^ 2 := by
    nlinarith only [sq_nonneg (2 * p.1.1 - z)]
  have hyoung : B * |z| ≤ d / 4 * z ^ 2 + B ^ 2 / d := by
    have hsq := mul_nonneg (show 0 ≤ d / 4 by positivity)
      (sq_nonneg (|z| - 2 * B / d))
    have hmul : d * (2 * B / d) = 2 * B := mul_div_cancel₀ _ hd.ne'
    have hprod : d / 4 * (2 * B / d) ^ 2 = B ^ 2 / d := by field_simp; ring
    rw [sub_sq, mul_add, mul_sub, sq_abs, hprod] at hsq
    have hcross : d / 4 * (2 * |z| * (2 * B / d)) = B * |z| := by
      linear_combination (|z| / 2) * hmul
    rw [hcross] at hsq
    linarith only [hsq]
  have hbound : composeThrough K p z ≤ H - d / 4 * z ^ 2 := by
    unfold composeThrough
    change _ ≤ A + B * |p.1.1| - d * (p.1.1 - z) ^ 2 at hleft
    change _ ≤ A + B * |z| - d * (z - p.1.2.2.2.1) ^ 2 at hright
    dsimp only [H]
    linarith only [hleft, hright, hyoung, mul_le_mul_of_nonneg_left hx hB,
      mul_le_mul_of_nonneg_left hsq hd.le, mul_le_mul_of_nonneg_left hpar hd.le,
      mul_nonneg hd.le (sq_nonneg (z - p.1.2.2.2.1))]
  have hlarge : |H - L| < d / 4 * |z| := by
    have hfrac : |H - L| / (d / 4) < |z| := by dsimp [R] at hz; linarith only [hz]
    simpa only [mul_comm |z|] using (div_lt_iff₀ (by positivity : 0 < d / 4)).mp hfrac
  have hone : 1 ≤ |z| := by
    have : 0 ≤ |H - L| / (d / 4) := by positivity
    dsimp [R] at hz
    linarith only [this, hz]
  have hzsq : |z| ≤ z ^ 2 := by
    nlinarith only [mul_le_mul_of_nonneg_right hone (abs_nonneg z), sq_abs z]
  exact hbound.trans_lt (by linarith only [hlarge, le_abs_self (H - L),
    mul_le_mul_of_nonneg_left hzsq (by positivity : 0 ≤ d / 4)])

private theorem compose_dense_eventually {ι : Type*} {p : ι → ComposePoint}
    (hp : DenseRange p) {q : ComposePoint} {P : ComposePoint → Prop}
    (hP : ∀ᶠ r in 𝓝 q, P r) : ∃ i, P (p i) := by
  obtain ⟨r, hr, hrange⟩ := mem_closure_iff_nhds.mp (hp q) {r | P r} hP
  obtain ⟨i, rfl⟩ := hrange
  exact ⟨i, hr⟩

/-- Local compact truncation extends the dense family of composition equalities. -/
theorem km4_compose_extend {ι : Type*} {p : ι → ComposePoint} (hp : DenseRange p)
    (K : Field) {c : ℝ} (hc : 0 < c)
    (henv : ∀ m : ℕ, 0 < m → ∃ A B : ℝ, 0 ≤ B ∧
      ∀ (s r : ℝ) (hsr : s < r), s ∈ Icc (-(m : ℝ)) m → r - s ≤ 2 * m →
        ∀ x y : ℝ, fieldAt K s r hsr x y ≤ A + B * |x| - (c / (2 * m)) * (x - y) ^ 2)
    (hcomp : ∀ i, (∀ z, composeThrough K (p i) z ≤ composeWhole K (p i)) ∧
      ∃ z, composeWhole K (p i) ≤ composeThrough K (p i) z) (q : ComposePoint) :
    IsLUB (range (composeThrough K q)) (composeWhole K q) := by
  have hwhole : Continuous (composeWhole K) :=
    km4_continuous_compose_whole.comp (.prodMk_left K)
  have hthrough (z : ℝ) : Continuous (fun j => composeThrough K j z) :=
    km4_continuous_compose_through.comp ((continuous_id.prodMk continuous_const).prodMk continuous_const)
  have hlower (z : ℝ) : composeThrough K q z ≤ composeWhole K q := by
    by_contra! h
    obtain ⟨i, hi⟩ := compose_dense_eventually hp
      (hwhole.continuousAt.eventually_lt (hthrough z).continuousAt h)
    exact hi.not_ge ((hcomp i).1 z)
  obtain ⟨m, hm⟩ := exists_nat_gt
    (1 + |q.1.1| + |q.1.2.1| + |q.1.2.2.1| + |q.1.2.2.2.2|)
  have hmreal : (0 : ℝ) < m := by
    linarith only [hm, abs_nonneg q.1.1, abs_nonneg q.1.2.1,
      abs_nonneg q.1.2.2.1, abs_nonneg q.1.2.2.2.2]
  have hm₀ : 0 < m := by exact_mod_cast hmreal
  have ht : 0 < 2 * (m : ℝ) := by positivity
  obtain ⟨R, hR, hcut⟩ := compose_coercive K hc ht
    (L := composeWhole K q - 1) (by
      simpa only [show (2 * (m : ℝ)) / 2 = m by ring] using henv m hm₀)
  have hmax : Continuous (composeMaximum R K) :=
    (km4_continuous_compose_maximum R).comp (.prodMk_left K)
  have hupper : composeWhole K q ≤ composeMaximum R K q := by
    by_contra! h
    have hnear (f : ComposePoint → ℝ) (hf : Continuous f) (hy : |f q| < m) :
        ∀ᶠ r in 𝓝 q, |f r| < (m : ℝ) :=
      hf.abs.continuousAt.eventually_lt continuousAt_const hy
    have hq₁ : |q.1.1| < (m : ℝ) := by
      linarith only [hm, abs_nonneg q.1.2.1, abs_nonneg q.1.2.2.1, abs_nonneg q.1.2.2.2.2]
    have hq₂ : |q.1.2.1| < (m : ℝ) := by
      linarith only [hm, abs_nonneg q.1.1, abs_nonneg q.1.2.2.1, abs_nonneg q.1.2.2.2.2]
    have hq₃ : |q.1.2.2.1| < (m : ℝ) := by
      linarith only [hm, abs_nonneg q.1.1, abs_nonneg q.1.2.1, abs_nonneg q.1.2.2.2.2]
    have hq₄ : |q.1.2.2.2.2| < (m : ℝ) := by
      linarith only [hm, abs_nonneg q.1.1, abs_nonneg q.1.2.1, abs_nonneg q.1.2.2.1]
    have hev : ∀ᶠ r in 𝓝 q, composeMaximum R K r < composeWhole K r ∧
        composeWhole K q - 1 < composeWhole K r ∧
        |r.1.1| < (m : ℝ) ∧ |r.1.2.1| < (m : ℝ) ∧ |r.1.2.2.1| < (m : ℝ) ∧
        |r.1.2.2.2.2| < (m : ℝ) := by
      filter_upwards [hmax.continuousAt.eventually_lt hwhole.continuousAt h,
        continuousAt_const.eventually_lt hwhole.continuousAt (sub_lt_self _ zero_lt_one),
        hnear (fun r => r.1.1) (by fun_prop) hq₁,
        hnear (fun r => r.1.2.1) (by fun_prop) hq₂,
        hnear (fun r => r.1.2.2.1) (by fun_prop) hq₃,
        hnear (fun r => r.1.2.2.2.2) (by fun_prop) hq₄]
      exact fun _ h₁ h₂ h₃ h₄ h₅ h₆ => ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩
    obtain ⟨i, hi, hL, hx, hs, hu, ht'⟩ := compose_dense_eventually hp hev
    obtain ⟨z, hz⟩ := (hcomp i).2
    have hzR : |z| ≤ R := by
      by_contra! htoo
      have hh := hcut (p i) (by linarith only [hx]) (by linarith only [hs])
        (by linarith only [hu]) (by linarith only [ht']) z htoo
      exact (hz.trans_lt (hh.trans hL)).false
    obtain ⟨_, _, he, hmax'⟩ := km4_compose_maximum_attained K (p i) hR
    have hle := hmax' z (abs_le.mp hzR)
    rw [← he] at hle
    exact (hi.trans_le (hz.trans hle)).false
  obtain ⟨z, _, he, _⟩ := km4_compose_maximum_attained K q hR
  refine ⟨?_, ?_⟩
  · rintro _ ⟨a, rfl⟩
    exact hlower a
  · intro b hb
    exact (hupper.trans_eq he).trans (hb (mem_range_self z))

end FPPFluctuations.Landscape.Lattice
