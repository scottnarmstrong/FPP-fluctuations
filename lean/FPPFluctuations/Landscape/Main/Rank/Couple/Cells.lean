module

public import FPPFluctuations.Frozen.Landscape.Defs.CriterionLocal
import FPPFluctuations.Landscape.Main.Rank.Confine.SmallTime
import Mathlib.Algebra.Order.Floor.Ring

/-! A single finite-list coupling with an error bound obtained by covering
the starting interval by time-scaled cells (ls:202–212, 586). -/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace FPPFluctuations.Landscape.Rank

open KPZDirectedLandscape

private theorem couple_cell_cover (B s : ℝ) (hB : 0 ≤ B) (hs : 0 < s) :
    ∃ (M : ℕ) (a : Fin M → ℝ), (M : ℝ) ≤ 2 * B / s + 1 ∧
      ∀ x, |x| ≤ B → ∃ j, x ∈ Icc (a j) (a j + s) := by
  let M := ⌊2 * B / s⌋₊ + 1
  let a (j : Fin M) := -B + (j.val : ℝ) * s
  refine ⟨M, a, ?_, ?_⟩
  · dsimp only [M]
    rw [Nat.cast_add, Nat.cast_one]
    exact add_le_add (Nat.floor_le (by positivity)) le_rfl
  intro x hx
  let v := (x + B) / s
  have hv : 0 ≤ v := div_nonneg (by linarith only [(abs_le.mp hx).1]) hs.le
  have hvB : v ≤ 2 * B / s := div_le_div_of_nonneg_right
    (by linarith only [(abs_le.mp hx).2]) hs.le
  let k := ⌊v⌋₊
  have hk : k < M := Nat.lt_succ_of_le (Nat.floor_mono hvB)
  have hlo := (le_div_iff₀ hs).mp (Nat.floor_le hv)
  have hhi := (div_lt_iff₀ hs).mp (Nat.lt_floor_add_one v)
  refine ⟨⟨k, hk⟩, ?_⟩
  change -B + (k : ℝ) * s ≤ x ∧ x ≤ -B + (k : ℝ) * s + s
  exact ⟨by linarith only [hlo], by linarith only [hhi]⟩

private theorem couple_measure_error {α : Type*} [MeasurableSpace α] (P : Measure α)
    {k : ℕ} (x : Fin k → ℝ) (U V : α → Fin k → ℝ)
    {B s q ε : ℝ} (hB : 0 ≤ B) (hs : 0 < s) (hq : 0 ≤ q) (hε : 0 ≤ ε)
    (hx : ∀ j, |x j| ≤ B)
    (hup : P {w | ∃ j, U w j + ε < V w j} ≤ ENNReal.ofReal ε)
    (hlow : ∀ a : ℝ, P {w | ∃ j, x j ∈ Icc a (a + s) ∧ V w j + ε < U w j} ≤
      ENNReal.ofReal q) :
    P {w | ∃ j, ε < |V w j - U w j|} ≤ ENNReal.ofReal (ε + (2 * B / s + 1) * q) := by
  obtain ⟨M, a, hM, hcover⟩ := couple_cell_cover B s hB hs
  let up : Set α := {w | ∃ j, U w j + ε < V w j}
  let low (i : Fin M) : Set α := {w | ∃ j, x j ∈ Icc (a i) (a i + s) ∧ V w j + ε < U w j}
  have hsum : P (⋃ i, low i) ≤ ENNReal.ofReal ((2 * B / s + 1) * q) := by
    calc
      _ ≤ ∑' i, P (low i) := measure_iUnion_le low
      _ ≤ ∑' _ : Fin M, ENNReal.ofReal q := ENNReal.tsum_le_tsum fun i => hlow (a i)
      _ = ENNReal.ofReal ((M : ℝ) * q) := by
        rw [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg M)]
        simp
      _ ≤ _ := ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hM hq)
  calc
    _ ≤ P (up ∪ ⋃ i, low i) := by
      apply measure_mono
      rintro w ⟨j, hj⟩
      rcases lt_abs.mp hj with h | h
      · exact Or.inl ⟨j, by linarith only [h]⟩
      · obtain ⟨i, hi⟩ := hcover _ (hx j)
        exact Or.inr (mem_iUnion.mpr ⟨i, j, hi, by linarith only [h]⟩)
    _ ≤ P up + P (⋃ i, low i) := measure_union_le _ _
    _ ≤ ENNReal.ofReal ε + ENNReal.ofReal ((2 * B / s + 1) * q) := add_le_add hup hsum
    _ = _ := (ENNReal.ofReal_add hε (by positivity)).symm

/-- All crossings use a single coupling. The error charge depends on the
size of the starting window and is uniform in the number of listed pairs. -/
theorem rank_exists_cell_coupling (μ : FieldLaw) (hloc : criterion_local μ) :
    ∃ c > (0 : ℝ), ∀ p > (0 : ℝ), ∃ D t₀ : ℝ, 0 < D ∧ 0 < t₀ ∧
      ∀ (t : ℝ) (ht : 0 < t), t < t₀ →
        let L := Real.log (1 / t) ^ 2
        let r := t ^ ((1 : ℝ) / 4)
        ∀ {k : ℕ} (x y : Fin k → ℝ),
          (∀ j, |x j| ≤ L + 1 + r) → (∀ j, |x j - y j| ≤ r) →
          ∀ η > (0 : ℝ), ∃ (N : ℕ) (z : Fin N → ℝ)
            (Q : ProbabilityMeasure (Field × (Fin N → ℝ)))
            (F : ∀ j : Fin k, (LocalIndices z (x j) (c * r) → ℝ) → ℝ),
            let P := (Q : Measure (Field × (Fin N → ℝ)))
            P.map Prod.fst = (μ : Measure Field) ∧
            iIndepFun (fun i w => w.2 i) P ∧
            (∀ j, Measurable (F j) ∧ Monotone (F j)) ∧
            P {w | ∃ j, η < |F j (fun i => w.2 i) - fieldAt w.1 0 t ht (x j) (y j)|} ≤
              ENNReal.ofReal (D * t ^ p) := by
  obtain ⟨c, hc, Cp, hCp, hloc⟩ := hloc
  refine ⟨c, hc, fun p hp => ?_⟩
  let a := (p + 2) * 12 / 5
  have ha : 0 < a := by dsimp [a]; positivity
  have hCa := hCp a ha
  have htail := rank_confine_log_growth (3 * Cp a) 1 (p + 2 - 2 / 3) p (Cp a)
    (by positivity) zero_le_one (by linarith) (hCp a ha)
  have hone : Ioo (0 : ℝ) 1 ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT zero_lt_one
  have hsmall : ∀ᶠ t : ℝ in 𝓝[>] 0,
      t ∈ Ioo (0 : ℝ) 1 ∧
      (3 * Cp a) * (5 + Real.log (1 / t) ^ 2) ^ (1 : ℝ) *
        t ^ (p + 2 - 2 / 3) ≤ Cp a * t ^ p :=
    by filter_upwards [hone, htail] with t ht hbound using And.intro ht hbound
  obtain ⟨t₀, ht₀, ht₀small⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hsmall
  refine ⟨Cp a + 1, t₀, add_pos hCa one_pos, ht₀, ?_⟩
  intro t ht htt L r k x y hx hxy η hη
  obtain ⟨ht1, htail⟩ := ht₀small ⟨ht, htt⟩
  let ρ := t ^ (-(5 : ℝ) / 12)
  let s := t ^ ((2 : ℝ) / 3)
  let B := L + 1 + r
  let M := 2 * B / s + 1
  have hB : 0 ≤ B := by dsimp [B, L, r]; positivity
  have hs : 0 < s := Real.rpow_pos_of_pos ht _
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hρ : 1 ≤ ρ := Real.one_le_rpow_of_pos_of_le_one_of_nonpos ht ht1.2.le (by norm_num)
  have hr : ρ * t ^ ((2 : ℝ) / 3) = r := by
    dsimp [ρ, s, r]
    rw [← Real.rpow_add ht]
    norm_num
  have hpower : ρ ^ (-a) = t ^ (p + 2) := by
    dsimp [ρ, a]
    rw [← Real.rpow_mul ht.le]
    congr 1
    ring
  have hr1 : r ≤ 1 := Real.rpow_le_one ht.le ht1.2.le (by norm_num)
  have hs1 : s ≤ 1 := Real.rpow_le_one ht.le ht1.2.le (by norm_num)
  have hcover : M ≤ 3 * (5 + L) / s := by
    apply (le_div_iff₀ hs).2
    dsimp [M, B]
    rw [add_mul, div_mul_cancel₀ _ hs.ne', one_mul]
    linarith only [hr1, hs1, sq_nonneg (Real.log (1 / t))]
  have hcost : M * (Cp a * ρ ^ (-a)) ≤ Cp a * t ^ p := by
    calc
      _ ≤ (3 * (5 + L) / s) * (Cp a * ρ ^ (-a)) :=
        mul_le_mul_of_nonneg_right hcover (by positivity)
      _ = (3 * Cp a) * (5 + L) ^ (1 : ℝ) * t ^ (p + 2 - 2 / 3) := by
        rw [hpower, Real.rpow_one]
        dsimp only [s]
        calc
          _ = (3 * Cp a) * (5 + L) * (t ^ (p + 2) / t ^ ((2 : ℝ) / 3)) := by ring
          _ = _ := by rw [Real.rpow_sub ht]
      _ ≤ _ := htail
  let ε := min η (t ^ p / (1 + M))
  have hε : 0 < ε := lt_min hη (div_pos (Real.rpow_pos_of_pos ht _) (by positivity))
  have hlocal := hloc t ht ρ hρ
  dsimp only at hlocal
  simp only [hr] at hlocal
  obtain ⟨N, z, Q, F, hmap, hind, hF, hup, hlow⟩ :=
    hlocal k x y hxy ε hε
  let restr (j : Fin k) (v : LocalIndices z (x j) (c * r) → ℝ)
      (i : LocalIndices z (x j) (c * (ρ * t ^ ((2 : ℝ) / 3)))) : ℝ :=
    v ⟨i.val, by simpa only [hr] using i.property⟩
  let F' (j : Fin k) (v : LocalIndices z (x j) (c * r) → ℝ) := F j (restr j v)
  have hF' (j : Fin k) : Measurable (F' j) ∧ Monotone (F' j) :=
    ⟨(hF j).1.comp (Measurable.of_eval fun _ => measurable_pi_apply _),
      fun _ _ hab => (hF j).2 fun i => hab ⟨i.val, by simpa only [hr] using i.property⟩⟩
  refine ⟨N, z, Q, F', hmap, hind, hF', ?_⟩
  let U (w : Field × (Fin N → ℝ)) (j : Fin k) := fieldAt w.1 0 t ht (x j) (y j)
  let V (w : Field × (Fin N → ℝ)) (j : Fin k) := F j (fun i => w.2 i)
  have hbudget : ε * (1 + M) ≤ t ^ p :=
    (le_div_iff₀ (by positivity : 0 < 1 + M)).mp (min_le_right _ _)
  have htotal : ε + M * (Cp a * ρ ^ (-a) + ε) ≤ (Cp a + 1) * t ^ p := by
    rw [mul_add, add_mul, one_mul]
    linarith only [hcost, hbudget, show ε * (1 + M) = ε + M * ε by ring]
  calc
    _ ≤ (Q : Measure _) {w | ∃ j, ε < |V w j - U w j|} :=
      by
        apply measure_mono
        rintro w ⟨j, hj⟩
        exact ⟨j, (min_le_left _ _).trans_lt hj⟩
    _ ≤ ENNReal.ofReal (ε + M * (Cp a * ρ ^ (-a) + ε)) :=
      couple_measure_error _ x U V hB hs (by positivity) hε.le hx hup
        (fun b => hlow b a ha)
    _ ≤ _ := ENNReal.ofReal_le_ofReal htotal

end FPPFluctuations.Landscape.Rank
