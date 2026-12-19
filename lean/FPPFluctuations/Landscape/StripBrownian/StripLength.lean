module

public import FPPFluctuations.Frozen.Landscape.Defs.IsNearestTwentiethBase
public import FPPFluctuations.Frozen.Landscape.Defs.IsAdmissibleStripLength
public import FPPFluctuations.Landscape.Main.Lattice.Grid.Nearest
public import FPPFluctuations.Landscape.Main.Lattice.Positivity.Grid

/-! The nearest twentieth power and the admissible strip lengths of Corollary BM
(landscape.tex lines 822–826 and 876) in terms of `nearestPowerBase` and `layerLength`. -/

public section

namespace FPPFluctuations.Landscape.StripBrownian

open FPPFluctuations.Landscape FPPFluctuations.Landscape.Lattice FPPCurvature

private theorem base_bracket (n : ℕ+) :
    let K := max 1 ⌊((n : ℕ) : ℝ) ^ ((1 : ℝ) / 20)⌋₊
    K ^ 20 ≤ (n : ℕ) ∧ (n : ℕ) < (K + 1) ^ 20 := by
  intro K
  have hn : 0 < ((n : ℕ) : ℝ) := by exact_mod_cast n.pos
  let x := ((n : ℕ) : ℝ) ^ ((1 : ℝ) / 20)
  have h1 : 1 ≤ x := Real.one_le_rpow (by exact_mod_cast n.pos) (by norm_num)
  have hK : K = ⌊x⌋₊ := max_eq_right ((Nat.one_le_floor_iff x).2 h1)
  have hx : x ^ (20 : ℕ) = (n : ℕ) := by
    dsimp [x]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn.le]
    norm_num
  have h0 : 0 ≤ x := zero_le_one.trans h1
  constructor
  · have : ((K : ℕ) : ℝ) ^ 20 ≤ (n : ℕ) := by
      rw [← hx, hK]; exact pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le h0) _
    exact_mod_cast this
  · have : ((n : ℕ) : ℝ) < ((K : ℝ) + 1) ^ 20 := by
      rw [← hx, hK]; exact pow_lt_pow_left₀ (Nat.lt_floor_add_one x) h0 (by decide)
    exact_mod_cast this

/-- There is exactly one nearest twentieth power: consecutive ones have different parity. -/
theorem isNearestTwentiethBase_iff (n k : ℕ+) :
    IsNearestTwentiethBase n k ↔ k = nearestPowerBase n := by
  obtain ⟨hlo, hhi⟩ := base_bracket n
  set K := max 1 ⌊((n : ℕ) : ℝ) ^ ((1 : ℝ) / 20)⌋₊ with hK
  have hKpos : 0 < K := lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
  have hval : (nearestPowerBase n : ℕ) =
      if (n : ℕ) - K ^ 20 ≤ (K + 1) ^ 20 - (n : ℕ) then K else K + 1 := rfl
  have hpar : (n : ℕ) - K ^ 20 ≠ (K + 1) ^ 20 - (n : ℕ) := by
    intro h
    have he : K ^ 20 + (K + 1) ^ 20 = 2 * (n : ℕ) := by omega
    have h2 : (K ^ 20 + (K + 1) ^ 20) % 2 = 1 := by
      rcases Nat.mod_two_eq_zero_or_one K with h | h <;> simp [Nat.add_mod, Nat.pow_mod, h]
    omega
  have hmono {a b : ℕ} (h : a ≤ b) : a ^ 20 ≤ b ^ 20 := Nat.pow_le_pow_left h 20
  have dlo {a : ℕ} (h : a ^ 20 ≤ (n : ℕ)) :
      |((a : ℕ) : ℤ) ^ 20 - ((n : ℕ) : ℤ)| = (((n : ℕ) - a ^ 20 : ℕ) : ℤ) := by
    rw [abs_sub_comm, abs_of_nonneg (by have : ((a ^ 20 : ℕ) : ℤ) ≤ (n : ℕ) := by exact_mod_cast h
                                        push_cast at this; omega)]
    push_cast [Nat.cast_sub h]; ring
  have dhi {a : ℕ} (h : (n : ℕ) ≤ a ^ 20) :
      |((a : ℕ) : ℤ) ^ 20 - ((n : ℕ) : ℤ)| = ((a ^ 20 - (n : ℕ) : ℕ) : ℤ) := by
    rw [abs_of_nonneg (by have : ((n : ℕ) : ℤ) ≤ ((a ^ 20 : ℕ) : ℤ) := by exact_mod_cast h
                          push_cast at this; omega)]
    push_cast [Nat.cast_sub h]; ring
  have best (l : ℕ) : |((nearestPowerBase n : ℕ) : ℤ) ^ 20 - ((n : ℕ) : ℤ)| ≤
        |(l : ℤ) ^ 20 - ((n : ℕ) : ℤ)| ∧
      (|(l : ℤ) ^ 20 - ((n : ℕ) : ℤ)| ≤
        |((nearestPowerBase n : ℕ) : ℤ) ^ 20 - ((n : ℕ) : ℤ)| →
        l = (nearestPowerBase n : ℕ)) := by
    have hstrict {a : ℕ} (h : a < K) : a ^ 20 < K ^ 20 := Nat.pow_lt_pow_left h (by decide)
    have hstrict' {a : ℕ} (h : K + 1 < a) : (K + 1) ^ 20 < a ^ 20 :=
      Nat.pow_lt_pow_left h (by decide)
    rw [hval]
    rcases le_or_gt l K with hl | hl
    · have h1 := (hmono hl).trans hlo
      rw [dlo h1]
      have h3 := hmono hl
      split_ifs with hs
      · rw [dlo hlo]
        refine ⟨by exact_mod_cast (by omega), fun h => ?_⟩
        have h' : (n : ℕ) - l ^ 20 ≤ (n : ℕ) - K ^ 20 := by exact_mod_cast h
        by_contra hne
        have := hstrict (lt_of_le_of_ne hl hne)
        omega
      · rw [dhi hhi.le]
        refine ⟨by exact_mod_cast (by omega), fun h => ?_⟩
        have h' : (n : ℕ) - l ^ 20 ≤ (K + 1) ^ 20 - (n : ℕ) := by exact_mod_cast h
        omega
    · have h3 : (K + 1) ^ 20 ≤ l ^ 20 := hmono hl
      have h1 := hhi.le.trans h3
      rw [dhi h1]
      split_ifs with hs
      · rw [dlo hlo]
        refine ⟨by exact_mod_cast (by omega), fun h => ?_⟩
        have h' : l ^ 20 - (n : ℕ) ≤ (n : ℕ) - K ^ 20 := by exact_mod_cast h
        omega
      · rw [dhi hhi.le]
        refine ⟨by exact_mod_cast (by omega), fun h => ?_⟩
        have h' : l ^ 20 - (n : ℕ) ≤ (K + 1) ^ 20 - (n : ℕ) := by exact_mod_cast h
        by_contra hne
        have := hstrict' (lt_of_le_of_ne hl (Ne.symm hne))
        omega
  constructor
  · intro h
    exact PNat.eq ((best k).2 (h _))
  · rintro rfl l
    exact (best l).1

theorem isAdmissibleStripLength_iff (ζ : ProbeExponent) (k N : ℕ+) :
    IsAdmissibleStripLength ζ k N ↔
      ∃ m : ℕ+, admissibleLayers ζ k m ∧ N = layerLength k m := by
  simp only [IsAdmissibleStripLength, admissibleLayers, respLayers, Nat.cast_pow]
  constructor
  · rintro ⟨m, h1, h2, h3⟩
    have hm : 0 < m := by
      rcases Nat.eq_zero_or_pos m with rfl | h
      · rw [zero_mul] at h3; exact absurd h3 N.ne_zero
      · exact h
    exact ⟨⟨m, hm⟩, ⟨h1, h2⟩, PNat.eq h3⟩
  · rintro ⟨m, ⟨h1, h2⟩, rfl⟩
    exact ⟨m, h1, h2, rfl⟩

/-- The admissible range is never empty. -/
theorem exists_isAdmissibleStripLength (ζ : ProbeExponent) (k : ℕ+) :
    ∃ N, IsAdmissibleStripLength ζ k N := by
  have hk : 0 < ((k : ℕ) : ℝ) := by exact_mod_cast k.pos
  have hM : 0 < respLayers ζ k := by unfold respLayers; exact Nat.ceil_pos.mpr (by positivity)
  exact ⟨_, (isAdmissibleStripLength_iff ζ k _).2
    ⟨⟨_, hM⟩, ⟨le_rfl, by change respLayers ζ k < _; omega⟩, rfl⟩⟩

end FPPFluctuations.Landscape.StripBrownian

end
