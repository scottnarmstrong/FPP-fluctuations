module

public import Mathlib.Topology.Algebra.Monoid
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.Data.PNat.Basic
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fin.VecNotation
public import CurvatureVariance.Statements.Lattice.Config
public import KPZDirectedLandscape.Frozen.Defs.R4up
public import KPZDirectedLandscape.Frozen.Defs.Field
public import FPPFluctuations.Frozen.Landscape.Defs.LatticeReward
public import FPPFluctuations.Frozen.Landscape.Defs.LinearGridWeight
public import FPPFluctuations.Frozen.Landscape.Defs.LatticeStencil
public import FPPFluctuations.Frozen.Landscape.Defs.Slope
public import FPPFluctuations.Frozen.Landscape.Defs.SmoothSlopeCost
public import FPPFluctuations.Frozen.Landscape.Defs.LatticeUnits
public import FPPFluctuations.Frozen.Lattice.Defs.Vtx

/-! Landscape campaign frozen definition (D-K2). -/

@[expose] public section

open MeasureTheory Set Filter CurvatureVariance FPPLattice
open scoped BigOperators ENNReal NNReal Topology

namespace FPPFluctuations.Landscape

open KPZDirectedLandscape

/-- The interpolated four-variable field (landscape.tex lines 118–126).
First interpolate linearly in each transverse coordinate on the chosen pair of columns.
Then interpolate bilinearly in the two times at the fixed transverse coordinates.
At the diagonal stencil use the original unrestricted reward for equal or reversed
columns and restrict the resulting field to `s < t`. -/
noncomputable def latticeField (n : ℕ+) (g : SmoothSlopeCost) (θ : Slope) (U : LatticeUnits)
    (w : Config 1) : Field := by
  classical
  let value := fun i : Fin 4 → ℤ => latticeReward n g θ U w (vtx (i 0) (i 1)) (vtx (i 2) (i 3))
  refine ⟨fun z => ∑ᶠ i, latticeStencil n θ U i z * value i, ?_⟩
  have hloc : LocallyFinite (fun i => Function.support (latticeStencil n θ U i)) := by
    have smallBox (z₀ : R4up) : ∃ V ∈ 𝓝 z₀, ∃ B : ℤ, ∀ z ∈ V, ∀ i : Fin 4 → ℤ,
        latticeStencil n θ U i z ≠ 0 → ∀ j, i j ∈ Icc (-B) B := by
      let V := {z : R4up | |z.1.1 - z₀.1.1| < 1 ∧ |z.1.2.1 - z₀.1.2.1| < 1 ∧
        |z.1.2.2.1 - z₀.1.2.2.1| < 1 ∧ |z.1.2.2.2 - z₀.1.2.2.2| < 1}
      have hV : V ∈ 𝓝 z₀ := by
        apply IsOpen.mem_nhds
        · change IsOpen ({z : R4up | |z.1.1 - z₀.1.1| < 1} ∩
            ({z : R4up | |z.1.2.1 - z₀.1.2.1| < 1} ∩
            ({z : R4up | |z.1.2.2.1 - z₀.1.2.2.1| < 1} ∩
            {z : R4up | |z.1.2.2.2 - z₀.1.2.2.2| < 1})))
          exact (isOpen_lt (f := fun z : R4up => |z.1.1 - z₀.1.1|) (by fun_prop) continuous_const).inter
            ((isOpen_lt (f := fun z : R4up => |z.1.2.1 - z₀.1.2.1|) (by fun_prop) continuous_const).inter
              ((isOpen_lt (f := fun z : R4up => |z.1.2.2.1 - z₀.1.2.2.1|) (by fun_prop) continuous_const).inter
                (isOpen_lt (f := fun z : R4up => |z.1.2.2.2 - z₀.1.2.2.2|) (by fun_prop) continuous_const)))
        · simp [V]
      let a := U.transverse * ((n : ℕ) : ℝ) ^ ((2 : ℝ) / 3)
      let T := ((n : ℕ) : ℝ) * (|z₀.1.2.1| + |z₀.1.2.2.2| + 1) + 1
      let B : ℤ := ⌈T + |a| * (|z₀.1.1| + |z₀.1.2.2.1| + 1) + |(θ : ℝ)| * T + 1⌉
      refine ⟨V, hV, B, ?_⟩
      intro z hz i hi j
      have hb (j : Fin 4) :
          |(![((n : ℕ) : ℝ) * z.1.2.1, a * z.1.1 + (θ : ℝ) * i 0,
            ((n : ℕ) : ℝ) * z.1.2.2.2, a * z.1.2.2.1 + (θ : ℝ) * i 2] : Fin 4 → ℝ) j -
              i j| < 1 := by
        by_contra! h
        apply hi
        unfold latticeStencil
        apply Finset.prod_eq_zero (Finset.mem_univ j)
        exact max_eq_left (sub_nonpos.mpr h)
      have bound {x y : ℝ} (h : |x - y| < 1) : |x| ≤ |y| + 1 := by
        have := abs_sub_abs_le_abs_sub x y
        linarith
      obtain ⟨hx, hs, hy, ht⟩ := hz
      have abs_i (q : Fin 4) (x : ℝ) (h : |x - (i q : ℝ)| < 1) : |(i q : ℝ)| ≤ |x| + 1 :=
        bound (by rwa [abs_sub_comm])
      have H0 : |(i 0 : ℝ)| ≤ T := by
        have h := abs_i 0 (((n : ℕ) : ℝ) * z.1.2.1) (hb 0)
        rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ ((n : ℕ) : ℝ))] at h
        dsimp [T]
        nlinarith [bound hs, mul_le_mul_of_nonneg_left (bound hs) (by positivity : 0 ≤ ((n : ℕ) : ℝ)),
          mul_nonneg (by positivity : 0 ≤ ((n : ℕ) : ℝ)) (abs_nonneg z₀.1.2.2.2)]
      have H2 : |(i 2 : ℝ)| ≤ T := by
        have h := abs_i 2 (((n : ℕ) : ℝ) * z.1.2.2.2) (hb 2)
        rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ ((n : ℕ) : ℝ))] at h
        dsimp [T]
        nlinarith [bound ht, mul_le_mul_of_nonneg_left (bound ht) (by positivity : 0 ≤ ((n : ℕ) : ℝ)),
          mul_nonneg (by positivity : 0 ≤ ((n : ℕ) : ℝ)) (abs_nonneg z₀.1.2.1)]
      have Tnonneg : 0 ≤ T := by dsimp [T]; positivity
      have cap (u v : ℝ) (q r : Fin 4) (hu : |u| ≤ |v| + 1)
          (hv : |v| ≤ |z₀.1.1| + |z₀.1.2.2.1|) (hr : |(i r : ℝ)| ≤ T)
          (hq : |a * u + (θ : ℝ) * i r - i q| < 1) :
          |(i q : ℝ)| ≤ |a| * (|z₀.1.1| + |z₀.1.2.2.1| + 1) + |(θ : ℝ)| * T + 1 := by
        refine (abs_i q _ hq).trans (add_le_add_left ((abs_add_le (a * u) ((θ : ℝ) * i r)).trans ?_) 1)
        rw [abs_mul a u, abs_mul (θ : ℝ) (i r)]
        exact add_le_add (mul_le_mul_of_nonneg_left (hu.trans (add_le_add_left hv 1)) (abs_nonneg a))
          (mul_le_mul_of_nonneg_left hr (abs_nonneg (θ : ℝ)))
      have H1 := cap z.1.1 z₀.1.1 1 0 (bound hx) (le_add_of_nonneg_right (abs_nonneg _)) H0 (hb 1)
      have H3 := cap z.1.2.2.1 z₀.1.2.2.1 3 2 (bound hy) (le_add_of_nonneg_left (abs_nonneg _)) H2 (hb 3)
      have hB := Int.le_ceil (T + |a| * (|z₀.1.1| + |z₀.1.2.2.1| + 1) + |(θ : ℝ)| * T + 1)
      change _ ≤ (B : ℝ) at hB
      have hbnd : |(i j : ℝ)| ≤ (B : ℝ) := by
        have hp : 0 ≤ |a| * (|z₀.1.1| + |z₀.1.2.2.1| + 1) + |(θ : ℝ)| * T := by positivity
        fin_cases j
        · change |(i 0 : ℝ)| ≤ _
          linarith only [H0, hB, hp]
        · change |(i 1 : ℝ)| ≤ _
          linarith only [H1, hB, Tnonneg]
        · change |(i 2 : ℝ)| ≤ _
          linarith only [H2, hB, hp]
        · change |(i 3 : ℝ)| ≤ _
          linarith only [H3, hB, Tnonneg]
      exact ⟨by exact_mod_cast (abs_le.mp hbnd).1, by exact_mod_cast (abs_le.mp hbnd).2⟩
    intro z
    obtain ⟨V, hV, B, hB⟩ := smallBox z
    exact ⟨V, hV, (Set.Finite.pi' fun _ : Fin 4 => finite_Icc (-B) B).subset
      (fun i ⟨w, hw, hwV⟩ => hB w hwV i hw)⟩
  refine continuous_finsum (fun i => ?_) (hloc.subset ?_)
  · unfold latticeStencil
    refine (continuous_finsetProd _ fun j _ => ?_).mul continuous_const
    have hc (q : ℤ) : Continuous (linearGridWeight q) := by
      unfold linearGridWeight
      fun_prop
    fin_cases j
    · exact (hc (i 0)).comp (by fun_prop : Continuous fun z : R4up => ((n : ℕ) : ℝ) * z.1.2.1)
    · exact (hc (i 1)).comp (by fun_prop : Continuous fun z : R4up =>
        U.transverse * ((n : ℕ) : ℝ) ^ ((2 : ℝ) / 3) * z.1.1 + (θ : ℝ) * i 0)
    · exact (hc (i 2)).comp (by fun_prop : Continuous fun z : R4up => ((n : ℕ) : ℝ) * z.1.2.2.2)
    · exact (hc (i 3)).comp (by fun_prop : Continuous fun z : R4up =>
        U.transverse * ((n : ℕ) : ℝ) ^ ((2 : ℝ) / 3) * z.1.2.2.1 + (θ : ℝ) * i 2)
  · intro i z
    exact fun h hzero => h (by simp [hzero])

end FPPFluctuations.Landscape

end
