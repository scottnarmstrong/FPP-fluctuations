module

public import FPPFluctuations.Landscape.Main.Lattice.Currentline.Lines
public import FPPFluctuations.Frozen.Landscape.Defs.IsSigma
public import FPPFluctuations.Frozen.Landscape.Defs.LatticeUnitsFormula
public import FPPFluctuations.Frozen.Landscape.Defs.LatticeField
public import FPPFluctuations.Curvature.Found.Useful.Defs
public import KPZDirectedLandscape.Frozen.Defs.FieldAt
import FPPFluctuations.Landscape.Main.Lattice.Currentline.Column
import FPPFluctuations.Landscape.Main.Lattice.Strip.Tail
import FPPFluctuations.Landscape.Main.Lattice.Units.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! The strip line replaces the row of the lattice field at time `r / n`, uniformly on compact
windows in probability (the strip replacement of ls:897, used at ls:1048). -/

public section

open MeasureTheory ProbabilityTheory Filter Set CurvatureVariance FPPLattice FPPCurvature
open KPZDirectedLandscape
open scoped ENNReal NNReal Topology

namespace FPPFluctuations.Landscape.Lattice

/-- A large interpolated difference has a large difference at a node of its cell. -/
private theorem currentline_node_of_lt {f h : ℤ → ℝ} {x ε : ℝ}
    (hlt : ε < |linInterp f x - linInterp h x|) :
    ∃ k ∈ km4GridCell x, ε < |f k - h k| := by
  by_contra hne
  push Not at hne
  have hlo := Int.floor_le x
  have hhi := Int.lt_floor_add_one x
  obtain ⟨h0l, h0u⟩ := abs_le.mp (hne ⌊x⌋ (by simp [km4GridCell]))
  obtain ⟨h1l, h1u⟩ := abs_le.mp (hne (⌊x⌋ + 1) (by simp [km4GridCell]))
  set t := x - ⌊x⌋
  have ht0 : 0 ≤ t := sub_nonneg.mpr hlo
  have ht1 : 0 ≤ 1 - t := by simp only [t]; linarith
  have he : linInterp f x - linInterp h x =
      (1 - t) * (f ⌊x⌋ - h ⌊x⌋) + t * (f (⌊x⌋ + 1) - h (⌊x⌋ + 1)) := by
    simp only [linInterp, t]
    ring
  rw [he] at hlt
  have := abs_le.mpr (⟨by nlinarith, by nlinarith⟩ :
    -ε ≤ (1 - t) * (f ⌊x⌋ - h ⌊x⌋) + t * (f (⌊x⌋ + 1) - h (⌊x⌋ + 1)) ∧
      (1 - t) * (f ⌊x⌋ - h ⌊x⌋) + t * (f (⌊x⌋ + 1) - h (⌊x⌋ + 1)) ≤ ε)
  linarith

/-- The strip line is uniformly close in probability on `[-R, R]` to the lattice field from the
start `x_i = i / a` at time `0` to time `r / n`, for starts with bounded scaled coordinate and
times `r / n` in `[δ, T]`. -/
theorem km4_stripLine_replacement
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (g : SmoothSlopeCost) (ζ : ProbeExponent) (σ : Slope → ℝ)
    (hσ : is_sigma P g ζ σ) (hg₂ : ∀ θ : Slope, 0 < slopeCurvature g θ)
    (θ : ℕ+ → Slope)
    (hU : UsefulLaw F) (hP : IsIIDWeights P F) (hg : IsTimeConstant P g.1)
    (rr : ℕ+ → ℕ+) (hr : ∀ n, 2 ≤ (rr n : ℕ)) (i : ℕ+ → ℤ) (R ε : ℝ) (hε : 0 < ε)
    (δ T : ℝ) (hδ : 0 < δ)
    (hrT : ∀ᶠ n in atTop, δ ≤ ((rr n : ℕ) : ℝ) / (n : ℕ) ∧ ((rr n : ℕ) : ℝ) / (n : ℕ) ≤ T)
    (X : ℝ) :
    let U := fun θ : Slope => latticeUnits g σ θ (hσ.2.1 θ) (hg₂ θ)
    (∀ᶠ n in atTop,
      |(i n : ℝ) / ((U (θ n)).transverse * ((n : ℕ) : ℝ) ^ ((2 : ℝ) / 3))| ≤ X) →
    Tendsto (fun n : ℕ+ => P {w | ∃ y ∈ Icc (-R) R,
      ε < |km4StripLine n g (θ n) (U (θ n)) (rr n) (hr n) (i n) w y -
        fieldAt (latticeField n g (θ n) (U (θ n)) w) 0 (((rr n : ℕ) : ℝ) / (n : ℕ))
          (by positivity)
          ((i n : ℝ) / ((U (θ n)).transverse * ((n : ℕ) : ℝ) ^ ((2 : ℝ) / 3))) y|})
      atTop (𝓝 0) := by
  intro U hX
  obtain ⟨c, C, hc, _, hUb⟩ := km4_unit_bounds P g ζ σ hσ hg₂
  have hrep := km4_strip_replacement F P g ζ σ hσ hg₂ θ hU hP hg (max X (R + 1)) T δ ε hδ hε
  have hNlim : Tendsto (fun n : ℕ+ => ((n : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp tendsto_PNat_val_atTop_atTop
  have ha1 : ∀ᶠ n : ℕ+ in atTop, 1 ≤ c * ((n : ℕ) : ℝ) ^ ((2 : ℝ) / 3) :=
    (((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 2 / 3)).comp hNlim).const_mul_atTop
      hc).eventually_ge_atTop 1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hrep
    (Eventually.of_forall fun _ => bot_le) ?_
  filter_upwards [hrT, hX, ha1] with n hn hXn han
  apply measure_mono
  rintro w ⟨y, hy, hlt⟩
  let N := ((n : ℕ) : ℝ)
  let r := rr n
  let a := (U (θ n)).transverse * N ^ ((2 : ℝ) / 3)
  have hN : 0 < N := by dsimp [N]; positivity
  have ha : 1 ≤ a :=
    han.trans (mul_le_mul_of_nonneg_right (hUb (θ n)).1 (Real.rpow_nonneg hN.le _))
  rw [km4_fieldAt_strip_column] at hlt
  simp only [km4StripLine, ContinuousMap.coe_mk] at hlt
  obtain ⟨k, hk, hek⟩ := currentline_node_of_lt hlt
  have hgap := km4_stripLine_gap r (hr n) (i n) k
  have h' : (vtx 0 (i n)).1 < (vtx (r : ℕ) k).1 := (lt_add_of_pos_right _ two_pos).trans_le hgap
  refine ⟨vtx 0 (i n), vtx (r : ℕ) k, hgap, h', ?_, hek⟩
  have hT : 0 ≤ T := hδ.le.trans (hn.1.trans hn.2)
  have hkx := km4_grid_cell_dist hk
  change |((i n : ℝ) - (θ n : ℝ) * ((0 : ℤ) : ℝ)) / a| ≤ max X (R + 1) ∧
    |((k : ℝ) - (θ n : ℝ) * (((r : ℕ) : ℤ) : ℝ)) / a| ≤ max X (R + 1) ∧
    |((0 : ℤ) : ℝ) / N| ≤ T ∧ |(((r : ℕ) : ℤ) : ℝ) / N| ≤ T ∧
    δ ≤ (((r : ℕ) : ℤ) : ℝ) / N - ((0 : ℤ) : ℝ) / N
  simp only [Int.cast_zero, mul_zero, sub_zero, zero_div, abs_zero, Int.cast_natCast]
  have hrN : 0 ≤ ((r : ℕ) : ℝ) / N := by positivity
  refine ⟨hXn.trans (le_max_left _ _), ?_, hT, (abs_of_nonneg hrN).trans_le hn.2, hn.1⟩
  refine le_trans ?_ (le_max_right _ _)
  have hpos : 0 < a := one_pos.trans_le ha
  have hsplit : ((k : ℝ) - (θ n : ℝ) * ((r : ℕ) : ℝ)) / a =
      y + ((k : ℝ) - (a * y + (θ n : ℝ) * ((r : ℕ) : ℝ))) / a := by
    field_simp
    ring
  rw [hsplit]
  have h1 : |((k : ℝ) - (a * y + (θ n : ℝ) * ((r : ℕ) : ℝ))) / a| ≤ 1 := by
    rw [abs_div, abs_of_pos hpos, div_le_one hpos]
    exact hkx.trans ha
  exact (abs_add_le _ _).trans (add_le_add (abs_le.mpr ⟨by linarith [hy.1], hy.2⟩) h1)

end FPPFluctuations.Landscape.Lattice
