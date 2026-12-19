module

public import CurvatureVariance.Statements.Inputs.L1Norm
public import CurvatureVariance.Statements.Weights.IsIIDWeights
public import FPPFluctuations.Lattice.RegStop
import FPPFluctuations.Lattice.RegLow.Finishing
import FPPFluctuations.Lattice.RegLow.Geometry
import FPPFluctuations.Lattice.ScPair.Symmetry
import FPPFluctuations.Lattice.Symm

/-! # The lower-tail event for a single passage time

The lower tail of `T(0,(n,y))` below `n g(y/n)` at the scale `k R_k`, from Proposition `low`
of regularity.tex (lines 254–265, proof 291–318). For `|y| ≤ n` the event is contained in
`regLowFailure` at the slope `y/n`; for `|y| > n` a signed coordinate swap reduces to the slope
`n/|y|` at length `|y|`.
-/

public section

namespace FPPLattice

open CurvatureVariance Filter MeasureTheory ProbabilityTheory Set

open scoped NNReal ENNReal Topology BigOperators

/-- The on-chart lower event sits inside the full-plane lower failure set. -/
theorem regLT_lower_subset_regLowFailure (μ : PtNorm 1) (b c : ℝ) (n : ℕ) (hn : 1 ≤ n)
    (y : ℤ) (d : ℝ) :
    {ω : Config 1 | d < n * slopeCost μ ((y : ℝ) / n) - (passageTime ω 0 (vtx n y) : ℝ)} ⊆
      regLowFailure μ ((y : ℝ) / n) b n 0 c d := by
  intro ω hω
  have hn' : (n : ℝ) ≠ 0 := by positivity
  have hlt : (passageTime ω (vtx 0 0) (vtx n y) : ℝ) < n * slopeCost μ ((y : ℝ) / n) - d := by
    have h0 : (0 : Vertex 1) = vtx 0 0 := rfl
    rw [← h0]
    exact lt_sub_comm.mp hω
  obtain ⟨p, hp⟩ := (regLow_exists_walkCost_lt_iff ω _ _ _).2 hlt
  refine ⟨0, y, p, ⟨by simp, by simpa using sq_nonneg (scaleR μ n ((y : ℝ) / n))⟩, ?_⟩
  have htr : (y : ℝ) - ((0 : ℤ) : ℝ) - (y : ℝ) / n * n = 0 := by
    field_simp
    simp
  rw [regLow_transverse_eq, regLow_linear_eq, htr, abs_zero, mul_zero, mul_zero, add_zero]
  linarith

/-- The lower event has the same probability after the signed coordinate swap. -/
theorem regLT_measure_lower_swap {F : Measure ℝ≥0} [IsProbabilityMeasure F]
    {P : Measure (Config 1)} (hP : IsIIDWeights P F) (n : ℕ) (y : ℤ) (M d : ℝ) :
    P {ω | d < M - (passageTime ω 0 (vtx n y) : ℝ)} =
      P {ω | d < M - (passageTime ω 0 (vtx y.natAbs n) : ℝ)} := by
  have hm : MeasurableSet {x : ℝ≥0 | d < M - (x : ℝ)} :=
    measurableSet_lt measurable_const (measurable_const.sub measurable_coe_nnreal_real)
  exact ((scPair_identDistrib_swap hP n y).measure_mem_eq hm).symm

/-- **Lower tail for a single passage time** (regularity.tex, Proposition `low`). The constants
depend only on `F`, `P` and `μ`. Steep displacements `|y| > n` use the swapped scale. -/
theorem regLT_measure_lower_tail_le (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (hatom : F {minWeight F} < 1 / 2)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ n : ℕ, 1 ≤ n → ∀ k : ℕ, 1 ≤ k → k ≤ n → ∀ y : ℤ,
        (|y| ≤ n →
          P {ω | C * k * scaleR μ ((n : ℝ) / k) ((y : ℝ) / n) <
              n * slopeCost μ ((y : ℝ) / n) - (passageTime ω 0 (vtx n y) : ℝ)} ≤
            ENNReal.ofReal (C * Real.exp (-(c * k)))) ∧
        ((n : ℤ) < |y| →
          P {ω | C * k * scaleR μ (|(y : ℝ)| / k) ((n : ℝ) / |(y : ℝ)|) <
              n * slopeCost μ ((y : ℝ) / n) - (passageTime ω 0 (vtx n y) : ℝ)} ≤
            ENNReal.ofReal (C * Real.exp (-(c * k)))) := by
  obtain ⟨c₁, c₂, C, hc₁, -, hC, hlow⟩ :=
    reg_measure_low_le_of_atom_lt_half F hexp hatom P hP μ hμ
  refine ⟨c₁, C, hc₁, hC, fun n hn k hk hkn y => ⟨fun hy => ?_, fun hy => ?_⟩⟩
  · have hnR : (0 : ℝ) < n := by exact_mod_cast hn
    have ht : |(y : ℝ) / n| ≤ 1 := by
      rw [abs_div, Nat.abs_cast, div_le_one hnR]
      exact_mod_cast hy
    exact (measure_mono (regLT_lower_subset_regLowFailure μ _ _ n hn y _)).trans
      ((hlow _ ht n hn 0).1 k hk hkn).1
  · set m := y.natAbs with hm
    have hmR : (m : ℝ) = |(y : ℝ)| := scPair_cast_natAbs y
    have hnm : n < m := by
      have : (n : ℤ) < (m : ℤ) := by rw [hm, Int.natCast_natAbs]; exact hy
      exact_mod_cast this
    have hm1 : 1 ≤ m := by omega
    have hcenter := scPair_center_swap μ (timeConstant_swap F P hP μ hμ)
      (timeConstant_refl F P hP μ hμ) n y hn hm1
    rw [regLT_measure_lower_swap hP n y, hcenter, ← hmR]
    have hmpos : (0 : ℝ) < m := by exact_mod_cast hm1
    have ht : |((n : ℤ) : ℝ) / m| ≤ 1 := by
      rw [Int.cast_natCast, abs_div, Nat.abs_cast, Nat.abs_cast, div_le_one hmpos]
      exact_mod_cast hnm.le
    have hsub := regLT_lower_subset_regLowFailure μ (deriv (slopeCost μ) (((n : ℤ) : ℝ) / m))
      (c₂ / scaleR μ m (((n : ℤ) : ℝ) / m)) m hm1 (n : ℤ)
      (C * k * scaleR μ ((m : ℝ) / k) (((n : ℤ) : ℝ) / m))
    simp only [Int.cast_natCast] at hsub ht
    exact (measure_mono hsub).trans ((hlow _ ht m hm1 0).1 k hk (hkn.trans hnm.le)).1

end FPPLattice
