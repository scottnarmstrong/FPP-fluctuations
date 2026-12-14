module

public import FPPFluctuations.Landscape.Main.Lattice.Units.Box
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Order.Compact
import Mathlib.Topology.MetricSpace.Pseudo.Constructions

/-! Compact subsets fit in positive-gap boxes, where the endpoint increment
bound has a uniform cube-root modulus in the product metric. -/

public section

namespace FPPFluctuations.Landscape.Lattice

open KPZDirectedLandscape Set

/-- Each nonempty compact subset lies in a box admissible for the lattice moment bound. -/
theorem km4_tight_subset_box {K : Set R4up} (hK : IsCompact K) (hne : K.Nonempty) :
    ∃ R T δ : ℝ, 1 ≤ R ∧ 0 < δ ∧ δ < T ∧ K ⊆ latticeBox R T δ := by
  let space (z : R4up) := max |z.1.1| |z.1.2.2.1|
  let time (z : R4up) := max |z.1.2.1| |z.1.2.2.2|
  let gap (z : R4up) := z.1.2.2.2 - z.1.2.1
  have hs : Continuous space := by dsimp [space]; fun_prop
  have ht : Continuous time := by dsimp [time]; fun_prop
  have hg : Continuous gap := by dsimp [gap]; fun_prop
  obtain ⟨a, _, ha⟩ := hK.exists_isMaxOn hne hs.continuousOn
  obtain ⟨b, _, hb⟩ := hK.exists_isMaxOn hne ht.continuousOn
  obtain ⟨c, _, hc⟩ := hK.exists_isMinOn hne hg.continuousOn
  let R := max 1 (space a)
  let T := max (gap c) (time b) + 1
  refine ⟨R, T, gap c, le_max_left _ _, sub_pos.mpr c.property, ?_, ?_⟩
  · exact (le_max_left _ _).trans_lt (lt_add_one _)
  · intro z hz
    have hspace : space z ≤ R := (ha hz).trans (le_max_right _ _)
    have htime : time z ≤ T :=
      (hb hz).trans ((le_max_right _ _).trans (le_add_of_nonneg_right zero_le_one))
    exact ⟨(le_max_left _ _).trans hspace, (le_max_right _ _).trans hspace,
      (le_max_left _ _).trans htime, (le_max_right _ _).trans htime, hc hz⟩

private theorem spatial_rpow_le {a b d R : ℝ} (ha : |a| ≤ R) (hb : |b| ≤ R)
    (hd : |a - b| ≤ d) :
    |a - b| ^ ((1 : ℝ) / 2) ≤ (2 * R) ^ ((1 : ℝ) / 6) * d ^ ((1 : ℝ) / 3) := by
  have hab : |a - b| ≤ 2 * R :=
    (abs_sub _ _).trans ((add_le_add ha hb).trans_eq (two_mul R).symm)
  rw [show (1 : ℝ) / 2 = 1 / 6 + 1 / 3 by norm_num,
    Real.rpow_add_of_nonneg (abs_nonneg _) (by norm_num) (by norm_num)]
  exact mul_le_mul (Real.rpow_le_rpow (abs_nonneg _) hab (by norm_num))
    (Real.rpow_le_rpow (abs_nonneg _) hd (by norm_num)) (by positivity)
    (Real.rpow_nonneg (mul_nonneg (by norm_num) ((abs_nonneg a).trans ha)) _)

/-- Each spatial square root contributes at most a box-dependent multiple of
the cube root of the product distance. The time terms already have that exponent. -/
theorem km4_tight_box_increment_le {R T δ : ℝ} (z z' : latticeBox R T δ) :
    |z.1.1.1 - z'.1.1.1| ^ ((1 : ℝ) / 2) +
      |z.1.1.2.2.1 - z'.1.1.2.2.1| ^ ((1 : ℝ) / 2) +
      |z.1.1.2.1 - z'.1.1.2.1| ^ ((1 : ℝ) / 3) +
      |z.1.1.2.2.2 - z'.1.1.2.2.2| ^ ((1 : ℝ) / 3) ≤
      (2 * (2 * R) ^ ((1 : ℝ) / 6) + 2) * dist (z : R4up) (z' : R4up) ^ ((1 : ℝ) / 3) := by
  have h : dist (z : R4up) (z' : R4up) ≤ dist (z : R4up) (z' : R4up) := le_rfl
  simp only [Subtype.dist_eq, Prod.dist_eq, Real.dist_eq, max_le_iff] at h
  change
    |z.1.1.1 - z'.1.1.1| ≤ dist (z : R4up) (z' : R4up) ∧
    |z.1.1.2.1 - z'.1.1.2.1| ≤ dist (z : R4up) (z' : R4up) ∧
    |z.1.1.2.2.1 - z'.1.1.2.2.1| ≤ dist (z : R4up) (z' : R4up) ∧
    |z.1.1.2.2.2 - z'.1.1.2.2.2| ≤ dist (z : R4up) (z' : R4up) at h
  have hx := spatial_rpow_le z.property.1 z'.property.1 h.1
  have hy := spatial_rpow_le z.property.2.1 z'.property.2.1 h.2.2.1
  have hs := Real.rpow_le_rpow (abs_nonneg _) h.2.1 (by norm_num : 0 ≤ (1 : ℝ) / 3)
  have ht := Real.rpow_le_rpow (abs_nonneg _) h.2.2.2 (by norm_num : 0 ≤ (1 : ℝ) / 3)
  calc
    _ ≤ _ := add_le_add (add_le_add (add_le_add hx hy) hs) ht
    _ = _ := by ring

end FPPFluctuations.Landscape.Lattice
