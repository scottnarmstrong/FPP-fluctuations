module

public import Mathlib.Probability.Process.Stopping
public import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Finite dyadic ceilings

The mesh at level `n` has step `T / 2^n`. Rounding up preserves stopping times:
the sublevel event at a test time is the original sublevel event at the grid point
obtained by rounding the test time down.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal Topology

public section

namespace FPPFluctuations.Landscape.Transition

private noncomputable def dyadicStep (T : ℝ≥0) (n : ℕ) : ℝ≥0 :=
  T / 2 ^ n

private theorem dyadicStep_pos {T : ℝ≥0} (hT : 0 < T) (n : ℕ) :
    0 < dyadicStep T n :=
  div_pos hT (pow_pos zero_lt_two _)

private theorem div_dyadicStep_self {T : ℝ≥0} (hT : 0 < T) (n : ℕ) :
    T / dyadicStep T n = (2 : ℝ≥0) ^ n := by
  rw [dyadicStep, div_div_eq_mul_div, mul_comm, mul_div_cancel_right₀ _ hT.ne']

/-- Round up to the nearest multiple of the dyadic step. On `[0,T]` this uses the grid
with both endpoints. -/
@[expose] noncomputable def dyadicCeiling (T : ℝ≥0) (n : ℕ) (t : ℝ≥0) : ℝ≥0 :=
  let step : ℝ≥0 := T / 2 ^ n
  (⌈t / step⌉₊ : ℝ≥0) * step

theorem dyadicCeiling_zero (T : ℝ≥0) (n : ℕ) : dyadicCeiling T n 0 = 0 := by
  simp [dyadicCeiling]

theorem le_dyadicCeiling {T : ℝ≥0} (hT : 0 < T) (n : ℕ) (t : ℝ≥0) :
    t ≤ dyadicCeiling T n t :=
  (div_le_iff₀ (dyadicStep_pos hT n)).mp (Nat.le_ceil _)

private theorem dyadicCeiling_index_le {T t : ℝ≥0} (hT : 0 < T) (ht : t ≤ T) (n : ℕ) :
    ⌈t / dyadicStep T n⌉₊ ≤ 2 ^ n := by
  apply Nat.ceil_le.mpr
  rw [Nat.cast_pow, Nat.cast_ofNat, ← div_dyadicStep_self hT n]
  exact div_le_div_of_nonneg_right ht (zero_le)

theorem dyadicCeiling_le_horizon {T t : ℝ≥0} (hT : 0 < T) (ht : t ≤ T) (n : ℕ) :
    dyadicCeiling T n t ≤ T := by
  change (⌈t / dyadicStep T n⌉₊ : ℝ≥0) * dyadicStep T n ≤ T
  apply (le_div_iff₀ (dyadicStep_pos hT n)).mp
  rw [div_dyadicStep_self hT n, ← Nat.cast_ofNat (R := ℝ≥0) (n := 2), ← Nat.cast_pow]
  exact Nat.cast_le.mpr (dyadicCeiling_index_le hT ht n)

/-- A sublevel event for the ceiling at `s` is the sublevel event for the original time
at the preceding grid point. -/
private theorem dyadicCeiling_le_iff {T : ℝ≥0} (hT : 0 < T) (n : ℕ) (t s : ℝ≥0) :
    dyadicCeiling T n t ≤ s ↔ t ≤ (⌊s / dyadicStep T n⌋₊ : ℝ≥0) * dyadicStep T n := by
  change (⌈t / dyadicStep T n⌉₊ : ℝ≥0) * dyadicStep T n ≤ s ↔ _
  rw [← le_div_iff₀ (dyadicStep_pos hT n), ← Nat.le_floor_iff zero_le,
    Nat.ceil_le, div_le_iff₀ (dyadicStep_pos hT n)]

theorem isStoppingTime_dyadicCeiling {Ω : Type*} [MeasurableSpace Ω]
    {ℱ : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω)} {τ : Ω → ℝ≥0}
    (hτ : IsStoppingTime ℱ fun ω => (τ ω : WithTop ℝ≥0)) {T : ℝ≥0} (hT : 0 < T) (n : ℕ) :
    IsStoppingTime ℱ fun ω => (dyadicCeiling T n (τ ω) : WithTop ℝ≥0) := by
  intro s
  let r : ℝ≥0 := (⌊s / dyadicStep T n⌋₊ : ℝ≥0) * dyadicStep T n
  have hrs : r ≤ s :=
    (le_div_iff₀ (dyadicStep_pos hT n)).mp (Nat.floor_le (zero_le))
  have hevents :
      {ω | (dyadicCeiling T n (τ ω) : WithTop ℝ≥0) ≤ s} =
        {ω | (τ ω : WithTop ℝ≥0) ≤ r} := by
    ext ω
    simp only [mem_ofPred_eq, WithTop.coe_le_coe]
    exact dyadicCeiling_le_iff hT n (τ ω) s
  rw [hevents]
  exact ℱ.mono hrs _ (hτ r)

theorem finite_range_dyadicCeiling {Ω : Type*} {τ : Ω → ℝ≥0} {T : ℝ≥0}
    (hT : 0 < T) (hτT : ∀ ω, τ ω ≤ T) (n : ℕ) :
    (range fun ω => (dyadicCeiling T n (τ ω) : WithTop ℝ≥0)).Finite := by
  refine ((finite_Iic (2 ^ n : ℕ)).image
    (fun k : ℕ => (((k : ℝ≥0) * dyadicStep T n : ℝ≥0) : WithTop ℝ≥0))).subset ?_
  rintro _ ⟨ω, rfl⟩
  exact ⟨⌈τ ω / dyadicStep T n⌉₊, dyadicCeiling_index_le hT (hτT ω) n, rfl⟩

private theorem dyadicCeiling_lt_add_step {T : ℝ≥0} (hT : 0 < T) (n : ℕ) (t : ℝ≥0) :
    dyadicCeiling T n t < t + dyadicStep T n := by
  calc
    dyadicCeiling T n t < (t / dyadicStep T n + 1) * dyadicStep T n :=
      mul_lt_mul_of_pos_right (Nat.ceil_lt_add_one (zero_le)) (dyadicStep_pos hT n)
    _ = t + dyadicStep T n := by
      rw [add_mul, div_mul_cancel₀ _ (dyadicStep_pos hT n).ne', one_mul]

theorem tendsto_dyadicCeiling {T : ℝ≥0} (hT : 0 < T) (t : ℝ≥0) :
    Tendsto (fun n => dyadicCeiling T n t) atTop (𝓝 t) := by
  have hpow : Tendsto (fun n : ℕ => ((2 : ℝ≥0)⁻¹) ^ n) atTop (𝓝 0) :=
    NNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (inv_lt_one_of_one_lt₀ one_lt_two)
  have hstep : Tendsto (dyadicStep T) atTop (𝓝 0) := by
    change Tendsto (fun n : ℕ => T / 2 ^ n) atTop (𝓝 0)
    simpa only [div_eq_mul_inv, inv_pow, mul_zero] using hpow.const_mul T
  have hupper : Tendsto (fun n => t + dyadicStep T n) atTop (𝓝 t) := by
    simpa only [add_zero] using hstep.const_add t
  exact tendsto_const_nhds.squeeze hupper (fun n => le_dyadicCeiling hT n t)
    (fun n => (dyadicCeiling_lt_add_step hT n t).le)

end FPPFluctuations.Landscape.Transition
