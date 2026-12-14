module

public import FPPFluctuations.Curvature.Found.Defs.ReducedCost
public import FPPFluctuations.Curvature.Found.Useful.Defs
public import FPPFluctuations.Frozen.Landscape.Defs.TangentCost
public import FPPFluctuations.Landscape.Main.Lattice.Chart.Coordinates
import FPPFluctuations.Curvature.Brownian.Third.Finw12
import FPPFluctuations.Curvature.Profile.AllWalk.Finw08
import FPPFluctuations.Landscape.Main.Lattice.Walk.Rectangles

/-! All-walk tails in characteristic rectangles of width `m ^ (2/3)` (ls:797–804). -/

public section

namespace FPPFluctuations.Landscape.Lattice

open MeasureTheory ProbabilityTheory Filter Set CurvatureVariance FPPLattice FPPCurvature
open scoped ENNReal NNReal Topology

private theorem km4_walk_offset_eq (θ : ℝ) (u : Vertex 1) :
    lineOffset θ 0 u = transverseOffset θ u := by
  simp only [lineOffset, transverseOffset, sub_zero]

private theorem km4_walk_threshold_le {q R k C₀ C c₀ c X Y : ℝ}
    (hq : 0 < q) (hR : 0 < R) (hRu : R ≤ k * q)
    (hC₀ : 0 ≤ C₀) (hC : C₀ * k ≤ C) (hc : 0 ≤ c) (hcK : c * k ≤ c₀)
    (hX : 0 ≤ X) (hY : 0 ≤ Y) :
    C₀ * X * R - c₀ * Y / R ≤ C * X * q - c * Y / q := by
  apply sub_le_sub
  · calc
      C₀ * X * R ≤ C₀ * X * (k * q) :=
        mul_le_mul_of_nonneg_left hRu (mul_nonneg hC₀ hX)
      _ = (C₀ * k) * X * q := by ring
      _ ≤ C * X * q :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC hX) hq.le
  · calc
      c * Y / q = c / q * Y := by ring
      _ ≤ c₀ / R * Y := by
        apply mul_le_mul_of_nonneg_right _ hY
        apply (div_le_div_iff₀ hq hR).2
        calc
          c * R ≤ c * (k * q) := mul_le_mul_of_nonneg_left hRu hc
          _ = (c * k) * q := by ring
          _ ≤ c₀ * q := mul_le_mul_of_nonneg_right hcK hq.le
      _ = c₀ * Y / R := by ring

/-- All-walk tail bound with either endpoint constrained to the prescribed rectangle. -/
theorem km4_walk_window
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (_hU : UsefulLaw F) (_hP : IsIIDWeights P F)
    (g : SmoothSlopeCost) (_hg : IsTimeConstant P g.1) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ (θ : Slope) (m a b z : ℝ), 1 ≤ m → 1 ≤ z →
      ∀ side : Bool,
        let box := fun u : Vertex 1 =>
          a ≤ (u.1 : ℝ) ∧ (u.1 : ℝ) ≤ a + m ∧ b ≤ transverseOffset θ u ∧
            transverseOffset θ u ≤ b + m ^ ((2 : ℝ) / 3)
        P {w | ∃ (u v : Vertex 1) (π : (latticeGraph 1).Walk u v),
          box (if side then u else v) ∧
          C * (z + max ((v - u).1 : ℝ) 0 / m) * m ^ ((1 : ℝ) / 3) -
            c * |transverseOffset θ (v - u)| / m ^ ((1 : ℝ) / 3) <
              tangentCost g θ (v - u) - (walkCost w π : ℝ)}
          ≤ ENNReal.ofReal (C * Real.exp (-(c * z))) := by
  obtain ⟨c₀, C₀, hc₀, hC₀, hwalk⟩ :=
    allwalk_reducedCost_lower_of_useful F _hU P _hP g.1 _hg
  obtain ⟨k, K, hk, hK, hscales⟩ :=
    scaleR_oneThird_of_useful F _hU P _hP g.1 _hg
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / k ^ 2)
  have hkN : 1 < N * k ^ 2 := (div_lt_iff₀ (sq_pos_of_pos hk)).mp hN
  let c := min c₀ (c₀ / K)
  let C := max (C₀ * K) (N * C₀)
  have hc : 0 < c := lt_min hc₀ (div_pos hc₀ hK)
  have hC : 0 < C := (mul_pos hC₀ hK).trans_le (le_max_left _ _)
  have hcK : c * K ≤ c₀ := (le_div_iff₀ hK).mp (min_le_right _ _)
  refine ⟨c, C, hc, hC, ?_⟩
  intro θ m a b z hm hz side
  have hm₀ : 0 < m := zero_lt_one.trans_le hm
  have hθ : |(θ : ℝ)| ≤ 1 := abs_le.mpr θ.property
  have hθ' : |(θ : ℝ)| ≤ 5 / 4 := hθ.trans (by norm_num)
  let q := m ^ ((1 : ℝ) / 3)
  let R := scaleR g.1 m θ
  let W := scaleW g.1 m θ
  have hq : 0 < q := Real.rpow_pos_of_pos hm₀ _
  obtain ⟨hRl, hRu⟩ := hscales θ hθ m hm
  have hR : 0 < R := (mul_pos hk hq).trans_le hRl
  have hW : 0 < W := sq_pos_of_pos hR
  have hq₂ : q ^ 2 = m ^ ((2 : ℝ) / 3) := by
    dsimp [q]
    rw [← Real.rpow_mul_natCast hm₀.le]
    norm_num
  have hcover : m ^ ((2 : ℝ) / 3) < N * W := by
    have hWl : k ^ 2 * q ^ 2 ≤ W := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (mul_nonneg hk.le hq.le) hRl 2
    rw [← hq₂]
    calc
      q ^ 2 < (N * k ^ 2) * q ^ 2 := by
        simpa only [one_mul] using mul_lt_mul_of_pos_right hkN (sq_pos_of_pos hq)
      _ = N * (k ^ 2 * q ^ 2) := mul_assoc _ _ _
      _ ≤ N * W := mul_le_mul_of_nonneg_left hWl (Nat.cast_nonneg N)
  let leftEdge (i : Fin N) : ℝ := b + (i : ℕ) * W
  let B (i : Fin N) : Set (Config 1) :=
    {w | ∃ (u v : Vertex 1) (π : (latticeGraph 1).Walk u v),
      (let x := if side then u else v
       a ≤ (x.1 : ℝ) ∧ (x.1 : ℝ) ≤ a + m ∧
         leftEdge i ≤ lineOffset θ 0 x ∧ lineOffset θ 0 x ≤ leftEdge i + W) ∧
      reducedCost g.1 θ (deriv (slopeCost g.1) θ) w π <
        c₀ * |lineOffset θ 0 (v - u)| / R +
          c₀ * (max (-((v - u).1 : ℝ)) 0 / m) * R -
          C₀ * (z + max ((v - u).1 : ℝ) 0 / m) * R}
  have hB (i : Fin N) : P (B i) ≤ ENNReal.ofReal (C₀ * Real.exp (-(c₀ * z))) := by
    obtain ⟨hstart, hend⟩ := hwalk θ hθ' m hm a (leftEdge i) z hz
    cases side
    · simpa only [B, Bool.false_eq_true, ite_false, and_assoc] using hend
    · simpa only [B, ite_true, and_assoc] using hstart
  refine (km4_walk_measure_cover P B ?_ hB).trans ?_
  · rintro w ⟨u, v, π, hbox, hbad⟩
    obtain ⟨i, hil, hir⟩ := km4_walk_interval_cover hW hcover hbox.2.2.1 hbox.2.2.2
    refine mem_iUnion.mpr ⟨i, u, v, π, ⟨hbox.1, hbox.2.1, ?_, ?_⟩, ?_⟩
    · rwa [km4_walk_offset_eq]
    · rwa [km4_walk_offset_eq]
    have htime : 0 ≤ z + max ((v - u).1 : ℝ) 0 / m :=
      add_nonneg (zero_le_one.trans hz) (div_nonneg (le_max_right _ _) hm₀.le)
    have hthreshold := km4_walk_threshold_le (C := C) hq hR hRu hC₀.le (le_max_left _ _)
      hc.le hcK htime (abs_nonneg (transverseOffset θ (v - u)))
    have hreverse : 0 ≤ c₀ * (max (-((v - u).1 : ℝ)) 0 / m) * R :=
      mul_nonneg (mul_nonneg hc₀.le (div_nonneg (le_max_right _ _) hm₀.le)) hR.le
    rw [km4_walk_offset_eq]
    have hstrict : C₀ * (z + max ((v - u).1 : ℝ) 0 / m) * R -
        c₀ * |transverseOffset θ (v - u)| / R <
        tangentCost g θ (v - u) - (walkCost w π : ℝ) :=
      hthreshold.trans_lt hbad
    change (walkCost w π : ℝ) - tangentCost g θ (v - u) < _
    linarith only [hstrict, hreverse]
  · apply ENNReal.ofReal_le_ofReal
    rw [← mul_assoc]
    apply mul_le_mul (le_max_right _ _) (Real.exp_le_exp.mpr _) (Real.exp_nonneg _) hC.le
    exact neg_le_neg (mul_le_mul_of_nonneg_right (min_le_left _ _) (zero_le_one.trans hz))

end FPPFluctuations.Landscape.Lattice
