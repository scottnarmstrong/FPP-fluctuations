module

public import FPPFluctuations.Curvature.Found.Useful.Defs
public import FPPFluctuations.Frozen.Landscape.Defs.IsSigma
public import FPPFluctuations.Frozen.Landscape.Defs.LatticeCoordinates
public import FPPFluctuations.Frozen.Landscape.Defs.LatticeUnitsFormula
public import FPPFluctuations.Frozen.Landscape.Defs.TangentCost
public import CurvatureVariance.Statements.Lattice.PassageTime
public import CurvatureVariance.Statements.TimeConstant.IsTimeConstant
public import CurvatureVariance.Statements.Weights.IsIIDWeights
import FPPFluctuations.Landscape.Main.Lattice.Cover.Cover
import FPPFluctuations.Landscape.Main.Lattice.Cover.Mesh
import FPPFluctuations.Landscape.Main.Lattice.Units.Bounds
import FPPFluctuations.Landscape.Main.Lattice.Walk.Rectangles
import FPPFluctuations.Landscape.Main.Lattice.Walk.Tail
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The two-sided linear walk envelope from ls:940–945. -/

public section

namespace FPPFluctuations.Landscape.Lattice

open MeasureTheory ProbabilityTheory Filter Set CurvatureVariance FPPLattice FPPCurvature
open scoped ENNReal NNReal Topology

private theorem km4_cover_unscale_mem {x l L W : ℝ} (hW : 0 < W)
    (hx : x / W ∈ Icc l (l + L)) :
    l * W ≤ x ∧ x ≤ l * W + L * W := by
  refine ⟨(le_div_iff₀ hW).1 hx.1, ?_⟩
  rw [← add_mul]
  exact (div_le_iff₀ hW).1 hx.2

private theorem km4_cover_offset_sub_abs (n : ℕ+) (θ : Slope) (U : LatticeUnits)
    (u v : Vertex 1) :
    let xy := latticeCoordinates n θ U
    let W := U.transverse * ((n : ℕ) : ℝ) ^ ((2 : ℝ) / 3)
    |(xy u).1 - (xy v).1| * W = |transverseOffset θ (v - u)| := by
  dsimp only
  let W := U.transverse * ((n : ℕ) : ℝ) ^ ((2 : ℝ) / 3)
  have hn : (0 : ℝ) < (n : ℕ) := by exact_mod_cast n.pos
  have hW : 0 < W := mul_pos U.transverse_pos (Real.rpow_pos_of_pos hn _)
  have hoffset : transverseOffset θ (v - u) = transverseOffset θ v - transverseOffset θ u := by
    change ((v.2 0 - u.2 0 : ℤ) : ℝ) - (θ : ℝ) * ((v.1 - u.1 : ℤ) : ℝ) = _
    simp only [Int.cast_sub, transverseOffset]
    ring
  change |transverseOffset θ u / W - transverseOffset θ v / W| * W = _
  rw [abs_sub_comm, ← sub_div, ← hoffset, abs_div, abs_of_pos hW]
  exact div_mul_cancel₀ _ hW.ne'

/-- The probability of a violation of the linear bound in a prescribed endpoint window. -/
theorem km4_linear_walk
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (g : SmoothSlopeCost) (ζ : ProbeExponent) (σ : Slope → ℝ)
    (hσ : is_sigma P g ζ σ) (hg₂ : ∀ θ : Slope, 0 < slopeCurvature g θ)
    (_hU : UsefulLaw F) (_hP : IsIIDWeights P F)
    (_hg : IsTimeConstant P g.1) :
    let U := fun θ : Slope => latticeUnits g σ θ (hσ.2.1 θ) (hg₂ θ)
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ (n : ℕ+) (θ : Slope) (t a b : ℝ) (_ht : 0 < t) (k : ℕ),
        1 ≤ k → 2 * (k : ℝ) ≤ t * (n : ℕ) → ∀ side : Bool,
        let xy := latticeCoordinates n θ (U θ)
        let S := t ^ ((2 : ℝ) / 3)
        let K := (k : ℝ) ^ ((1 : ℝ) / 3)
        P {w | ∃ (u v : Vertex 1) (π : (latticeGraph 1).Walk u v),
          let p := xy (if side then u else v)
          p.1 ∈ Icc a (a + S) ∧ p.2 ∈ Icc b (b + t) ∧
          0 ≤ (xy v).2 - (xy u).2 ∧ (xy v).2 - (xy u).2 ≤ t ∧
          t ^ ((1 : ℝ) / 3) * (C * K ^ 2 - c * K * |(xy u).1 - (xy v).1| / S) <
            (tangentCost g θ (v - u) - (walkCost w π : ℝ)) /
              ((U θ).height * ((n : ℕ) : ℝ) ^ ((1 : ℝ) / 3))}
          ≤ ENNReal.ofReal (C * Real.exp (-(c * k))) := by
  let U := fun θ : Slope => latticeUnits g σ θ (hσ.2.1 θ) (hg₂ θ)
  obtain ⟨ρ, C₀, hρ, hC₀, hwalk⟩ := km4_walk_window F P _hU _hP g _hg
  obtain ⟨l, B, hl, hB, hU⟩ := km4_unit_bounds P g ζ σ hσ hg₂
  let D := 3 * (4 * B + 1) * C₀
  let c := min (ρ / 2) (ρ * l / B)
  let C := max (3 * C₀ / l) (2 * D / (ρ / 2) ^ 2)
  have hD : 0 < D := by dsimp [D]; positivity
  have hc : 0 < c := lt_min (by positivity) (by positivity)
  have hC : 0 < C := (show 0 < 3 * C₀ / l by positivity).trans_le (le_max_left _ _)
  refine ⟨c, C, hc, hC, ?_⟩
  intro n θ t a b ht k hk hs side
  let xy := latticeCoordinates n θ (U θ)
  let N := ((n : ℕ) : ℝ)
  let s := t * N
  let m := (⌊s / (k : ℝ)⌋₊ : ℝ)
  let r := m ^ ((1 : ℝ) / 3)
  let T := t ^ ((1 : ℝ) / 3)
  let Q := N ^ ((1 : ℝ) / 3)
  let q := T * Q
  let K := (k : ℝ) ^ ((1 : ℝ) / 3)
  let S := t ^ ((2 : ℝ) / 3)
  let A := (U θ).transverse
  let H := (U θ).height
  let W := A * N ^ ((2 : ℝ) / 3)
  have hN : 0 < N := by
    change (0 : ℝ) < ((n : ℕ) : ℝ)
    exact_mod_cast n.pos
  have hk₁ : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hk₀ := zero_lt_one.trans_le hk₁
  obtain ⟨hm, hmk, hsm⟩ := km4_cover_floor_bounds hk₀ hs
  have hm₀ : 0 < m := zero_lt_one.trans_le hm
  have hr : 0 < r := Real.rpow_pos_of_pos hm₀ _
  have hT : 0 < T := Real.rpow_pos_of_pos ht _
  have hQ : 0 < Q := Real.rpow_pos_of_pos hN _
  have hq : 0 < q := mul_pos hT hQ
  have hK : 0 < K := Real.rpow_pos_of_pos hk₀ _
  have hK₁ : 1 ≤ K := Real.one_le_rpow hk₁ (by norm_num)
  have hS : 0 < S := Real.rpow_pos_of_pos ht _
  have hr₂ : r ^ 2 = m ^ ((2 : ℝ) / 3) := km4_cover_third_sq hm₀.le
  have hK₃ : K ^ 3 = k := km4_cover_third_pow hk₀.le
  have hq₃ : q ^ 3 = s := by
    dsimp only [q, s]
    rw [mul_pow, km4_cover_third_pow ht.le, km4_cover_third_pow hN.le]
  obtain ⟨hrK, hqr⟩ :=
    km4_cover_root_bounds hr hK hq (km4_cover_third_pow hm₀.le) hK₃ hq₃ hmk hsm
  obtain ⟨hlA, hAB, hlH, hHB⟩ := hU θ
  have hA : 0 < A := hl.trans_le hlA
  have hH : 0 < H := hl.trans_le hlH
  have hW : 0 < W := mul_pos hA (Real.rpow_pos_of_pos hN _)
  have hwidth : S * W = A * q ^ 2 := by
    dsimp only [W, q]
    rw [mul_pow, km4_cover_third_sq ht.le, km4_cover_third_sq hN.le]
    ring
  have hC' : 3 * C₀ ≤ H * C := by
    have hcL : 3 * C₀ ≤ C * l := (div_le_iff₀ hl).1 (le_max_left _ _)
    exact hcL.trans (by rw [mul_comm H C]; gcongr)
  have hc' : H * c ≤ ρ * A := by
    have hcB : c * B ≤ ρ * l := (le_div_iff₀ hB).1 (min_le_right _ _)
    calc
      H * c ≤ B * c := mul_le_mul_of_nonneg_right hHB hc.le
      _ = c * B := mul_comm _ _
      _ ≤ ρ * l := hcB
      _ ≤ ρ * A := mul_le_mul_of_nonneg_left hlA hρ.le
  obtain ⟨J, L, hJ, hL, hcount⟩ := km4_cover_mesh_counts hk hm₀ hr hq hK₁ hA hAB hsm hqr
  let left (i : Fin J) := b * N + (i : ℕ) * m
  let lower (j : Fin L) := a * W + (j : ℕ) * r ^ 2
  let E (i : Fin J × Fin L) : Set (Config 1) :=
    {w | ∃ (u v : Vertex 1) (π : (latticeGraph 1).Walk u v),
      (let x := if side then u else v
       left i.1 ≤ (x.1 : ℝ) ∧ (x.1 : ℝ) ≤ left i.1 + m ∧
       lower i.2 ≤ transverseOffset θ x ∧ transverseOffset θ x ≤ lower i.2 + r ^ 2) ∧
      C₀ * ((k : ℝ) + max ((v - u).1 : ℝ) 0 / m) * r -
        ρ * |transverseOffset θ (v - u)| / r <
          tangentCost g θ (v - u) - (walkCost w π : ℝ)}
  have hE (i : Fin J × Fin L) : P (E i) ≤ ENNReal.ofReal (C₀ * Real.exp (-(ρ * k))) := by
    simpa only [E, hr₂] using hwalk θ m (left i.1) (lower i.2) k hm hk₁ side
  refine (km4_cover_product_measure P E ?_ hE).trans ?_
  · rintro w ⟨u, v, π, hx, hy, htime₀, htime, hbad⟩
    let x := if side then u else v
    have hx' := km4_cover_unscale_mem hW
      (show transverseOffset θ x / W ∈ Icc a (a + S) from hx)
    have hy' := km4_cover_unscale_mem hN
      (show (x.1 : ℝ) / N ∈ Icc b (b + t) from hy)
    obtain ⟨i, hil, hir⟩ := km4_walk_interval_cover hm₀ hJ hy'.1 hy'.2
    obtain ⟨j, hjl, hjr⟩ := km4_walk_interval_cover (sq_pos_of_pos hr)
      (by rw [hwidth]; exact hL) hx'.1 hx'.2
    refine mem_iUnion.mpr ⟨(i, j), u, v, π, ⟨hil, hir, hjl, hjr⟩, ?_⟩
    have htime_eq : (xy v).2 - (xy u).2 = ((v - u).1 : ℝ) / N := by
      change (v.1 : ℝ) / N - (u.1 : ℝ) / N = ((v.1 - u.1 : ℤ) : ℝ) / N
      rw [← sub_div, Int.cast_sub]
    rw [htime_eq] at htime₀ htime
    have hvu₀ : 0 ≤ ((v - u).1 : ℝ) := by
      simpa only [zero_mul] using (le_div_iff₀ hN).1 htime₀
    have hvu : ((v - u).1 : ℝ) ≤ s := (div_le_iff₀ hN).1 htime
    have hz : max ((v - u).1 : ℝ) 0 / m ≤ 2 * K ^ 3 := by
      rw [max_eq_left hvu₀, hK₃]
      exact (div_le_iff₀ hm₀).2 (hvu.trans hsm)
    let d := |(xy u).1 - (xy v).1| / S
    have hd : 0 ≤ d := div_nonneg (abs_nonneg _) hS.le
    have hdisp : A * q ^ 2 * d = |transverseOffset θ (v - u)| := by
      rw [← hwidth]
      calc
        S * W * d = |(xy u).1 - (xy v).1| * W := by
          dsimp only [d]
          field_simp
        _ = |transverseOffset θ (v - u)| := km4_cover_offset_sub_abs n θ (U θ) u v
    have hthreshold := km4_cover_threshold_le hr hK hq hd hA hρ hC₀ hrK hz hC' hc'
    rw [hK₃, hdisp] at hthreshold
    refine hthreshold.trans_lt ?_
    have hbad' := (lt_div_iff₀ (mul_pos hH hQ)).1 hbad
    change T * (C * K ^ 2 - c * K * |(xy u).1 - (xy v).1| / S) * (H * Q) < _ at hbad'
    convert hbad' using 1
    dsimp only [d, q]
    ring
  · apply ENNReal.ofReal_le_ofReal
    calc
      (J : ℝ) * L * (C₀ * Real.exp (-(ρ * k))) ≤
          D * (k : ℝ) * K ^ 2 * Real.exp (-(ρ * k)) := by
        dsimp only [D]
        calc
          _ ≤ (3 * (4 * B + 1) * (k : ℝ) * K ^ 2) * (C₀ * Real.exp (-(ρ * k))) :=
            mul_le_mul_of_nonneg_right hcount (mul_pos hC₀ (Real.exp_pos _)).le
          _ = _ := by ring
      _ ≤ (2 * D / (ρ / 2) ^ 2) * Real.exp (-(ρ / 2 * k)) :=
        km4_cover_absorb hk₁ hK₁ hK₃ hD hρ
      _ ≤ C * Real.exp (-(c * k)) := by
        apply mul_le_mul (le_max_right _ _) (Real.exp_le_exp.mpr _) (Real.exp_nonneg _) hC.le
        exact neg_le_neg (mul_le_mul_of_nonneg_right (min_le_left _ _) hk₀.le)

end FPPFluctuations.Landscape.Lattice
