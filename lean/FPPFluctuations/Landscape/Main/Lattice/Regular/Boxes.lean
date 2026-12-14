module

public import FPPFluctuations.Frozen.Landscape.Defs.HolderNorm
public import FPPFluctuations.Landscape.Main.Lattice.Units.Box
public import KPZDirectedLandscape.Frozen.Defs.FieldAt
public import KPZDirectedLandscape.FieldProbability.Holder.Seminorm
public import Mathlib.Topology.Order.Compact
import KPZDirectedLandscape.FieldProbability.Boxes.Cover
import Mathlib.Topology.ContinuousMap.Compact

/-! Compact time-space restrictions for the local Hölder norm in ls:195–200 and ls:928. -/

public section

namespace FPPFluctuations.Landscape.Lattice

open KPZDirectedLandscape KPZDirectedLandscape.FieldProbability Set
open scoped ENNReal NNReal

/-- The parameter square for a compact time interval and a unit spatial interval. -/
@[expose] def RegularSquare := Icc (0 : ℝ × ℝ) (1, 1)

instance : MetricSpace RegularSquare := inferInstanceAs (MetricSpace (Icc _ _))
instance : CompactSpace RegularSquare := inferInstanceAs (CompactSpace (Icc _ _))

theorem km4_regular_square_dist (u v : RegularSquare) :
    dist u v = max (dist u.1.1 v.1.1) (dist u.1.2 v.1.2) := rfl

theorem km4_regular_square_dist_le (u v : RegularSquare) : dist u v ≤ 1 := by
  rw [km4_regular_square_dist, max_le_iff, Real.dist_eq, Real.dist_eq]
  have h (a b : ℝ) (ha₀ : 0 ≤ a) (ha₁ : a ≤ 1) (hb₀ : 0 ≤ b) (hb₁ : b ≤ 1) :
      |a - b| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  exact ⟨h _ _ u.2.1.1 u.2.2.1 v.2.1.1 v.2.2.1, h _ _ u.2.1.2 u.2.2.2 v.2.1.2 v.2.2.2⟩

theorem km4_regular_square_cover (r : ℝ≥0) (hr : 0 < r)
    (hrD : (r : ℝ) ≤ Metric.diam (univ : Set RegularSquare)) :
    ∃ s : Finset RegularSquare, (s.card : ℝ) ≤ 16 * (r : ℝ) ^ (-2 : ℝ) ∧
      ∀ u : RegularSquare, ∃ v ∈ s, dist u v ≤ r := by
  let e (u : RegularSquare) : Fin 2 → ℝ := ![u.1.1, u.1.2]
  have he : Isometry e := by
    refine Isometry.of_dist_eq fun u v => le_antisymm ?_ ?_
    · apply (dist_pi_le_iff dist_nonneg).mpr
      exact Fin.forall_fin_two.mpr ⟨le_max_left _ _, le_max_right _ _⟩
    · rw [km4_regular_square_dist, max_le_iff]
      have h := (dist_pi_le_iff dist_nonneg).mp (le_refl (dist (e u) (e v)))
      exact ⟨h 0, h 1⟩
  have hb (u : RegularSquare) (i : Fin 2) : |e u i| ≤ 1 := by
    fin_cases i
    · exact (abs_of_nonneg u.2.1.1).trans_le u.2.2.1
    · exact (abs_of_nonneg u.2.1.2).trans_le u.2.2.2
  simpa only [Nat.cast_ofNat, show (4 * 1 : ℝ) ^ (2 : ℕ) = 16 by norm_num] using
    exists_finset_cover_of_isometry_pi e he 1 zero_lt_one hb r hr hrD

/-- The target time of the affine parametrization of the box. -/
@[expose] def km4RegularTime (δ T : ℝ) (u : RegularSquare) : ℝ :=
  δ + (T - δ) * u.1.1

theorem km4_regular_time_mem {δ T : ℝ} (hδT : δ ≤ T) (u : RegularSquare) :
    km4RegularTime δ T u ∈ Icc δ T := by
  have hlo := mul_nonneg (sub_nonneg.mpr hδT) u.2.1.1
  have hhi := mul_le_mul_of_nonneg_left u.2.2.1 (sub_nonneg.mpr hδT)
  dsimp [km4RegularTime]
  constructor <;> linarith

/-- The embedding whose pullback is the fixed-start field on a compact box. -/
@[expose] def km4RegularPoint (x δ T : ℝ) (hδ : 0 < δ) (hδT : δ ≤ T) (k : ℤ) :
    C(RegularSquare, R4up) :=
  ⟨fun u => ⟨(x, 0, (k : ℝ) + u.1.2, km4RegularTime δ T u),
      hδ.trans_le (km4_regular_time_mem hδT u).1⟩, by
    apply Continuous.subtype_mk
    unfold km4RegularTime
    fun_prop⟩

/-- A radius large enough to contain one translated square in the lattice moment box. -/
@[expose] noncomputable def km4RegularRadius (x : ℝ) (k : ℤ) :=
  1 + |x| + |(k : ℝ)|

theorem km4_regular_point_mem (x δ T : ℝ) (hδ : 0 < δ) (hδT : δ ≤ T) (k : ℤ)
    (u : RegularSquare) :
    km4RegularPoint x δ T hδ hδT k u ∈ latticeBox (km4RegularRadius x k) T δ := by
  obtain ⟨ht₀, ht₁⟩ := km4_regular_time_mem hδT u
  have hy : |(k : ℝ) + u.1.2| ≤ |(k : ℝ)| + 1 :=
    (abs_add_le _ _).trans (add_le_add_right ((abs_of_nonneg u.2.1.2).trans_le u.2.2.2) _)
  change |x| ≤ km4RegularRadius x k ∧ |(k : ℝ) + u.1.2| ≤ km4RegularRadius x k ∧
    |(0 : ℝ)| ≤ T ∧ |km4RegularTime δ T u| ≤ T ∧ δ ≤ km4RegularTime δ T u - 0
  rw [sub_zero]
  exact ⟨by dsimp [km4RegularRadius]; linarith [abs_nonneg (k : ℝ)],
    hy.trans (by dsimp [km4RegularRadius]; linarith [abs_nonneg x]),
    by simpa only [abs_zero] using hδ.le.trans hδT,
    (abs_of_nonneg (hδ.le.trans ht₀)).trans_le ht₁, ht₀⟩

theorem km4_regular_square_increment (δ T : ℝ) (hδT : δ ≤ T) (u v : RegularSquare) :
    |((u.1 : ℝ × ℝ).2 - v.1.2)| ^ ((1 : ℝ) / 2) +
      |km4RegularTime δ T u - km4RegularTime δ T v| ^ ((1 : ℝ) / 3) ≤
      (1 + (T - δ) ^ ((1 : ℝ) / 3)) * dist u v ^ ((1 : ℝ) / 3) := by
  have hu : dist u.1.2 v.1.2 ≤ dist u v := le_max_right _ _
  have hv : dist u.1.1 v.1.1 ≤ dist u v := le_max_left _ _
  have hdiff : km4RegularTime δ T u - km4RegularTime δ T v =
      (T - δ) * (u.1.1 - v.1.1) := by unfold km4RegularTime; ring
  rw [hdiff, abs_mul, abs_of_nonneg (sub_nonneg.mpr hδT),
    Real.mul_rpow (sub_nonneg.mpr hδT) (abs_nonneg _), add_mul, one_mul, ← Real.dist_eq,
    ← Real.dist_eq]
  apply add_le_add
  · exact (Real.rpow_le_rpow dist_nonneg hu (by norm_num)).trans
      (Real.rpow_le_rpow_of_exponent_ge' dist_nonneg (km4_regular_square_dist_le u v)
        (by norm_num) (by norm_num))
  · exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow dist_nonneg hv (by norm_num))
      (Real.rpow_nonneg (sub_nonneg.mpr hδT) _)

/-- Every point of the original time-space box has a parameter in the unit square. -/
theorem km4_regular_square_point (x δ T : ℝ) (hδ : 0 < δ) (hδT : δ < T) (k : ℤ)
    (t : ℝ) (ht : 0 < t) (hlo : δ ≤ t) (hhi : t ≤ T) (y : Icc (k : ℝ) (k + 1)) :
    ∃ u : RegularSquare, u.1.2 = (y : ℝ) - k ∧
      km4RegularPoint x δ T hδ hδT.le k u = ⟨(x, 0, y, t), ht⟩ := by
  have hd : 0 < T - δ := sub_pos.mpr hδT
  let u : RegularSquare := ⟨((t - δ) / (T - δ), (y : ℝ) - k),
    ⟨⟨div_nonneg (sub_nonneg.mpr hlo) hd.le, sub_nonneg.mpr y.2.1⟩,
     ⟨(div_le_one hd).mpr (sub_le_sub_right hhi _), by linarith [y.2.2]⟩⟩⟩
  refine ⟨u, rfl, Subtype.ext ?_⟩
  change (x, 0, (k : ℝ) + ((y : ℝ) - k), δ + (T - δ) * ((t - δ) / (T - δ))) = _
  rw [mul_div_cancel₀ _ hd.ne']
  simp only [add_sub_cancel]

end FPPFluctuations.Landscape.Lattice
