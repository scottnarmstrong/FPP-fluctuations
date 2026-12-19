module

public import FPPFluctuations.Landscape.Main.Lattice.Strip.Reward
public import FPPFluctuations.Landscape.Main.Lattice.Profile.Paths
import FPPFluctuations.Lattice.CorChart.PassageTime

/-! The strip line and the flat factor of the one-cut identity (landscape.tex, lines 1022–1044).

For a start `i` on column `0` and a strip of length `r`, the strip line is the linear interpolation
in `y` of the strip rewards `k ↦ K̂ⁿ(x_i, 0; y_k, r/n)` at the paper's nodes
`y_k = (k - θ r) / a`, `a = U.transverse · n^{2/3}` (ls:1029). The flat factor is the anchored
interpolation of the tilted flat profile `F_{N,q}` of a continuation, written as a function of its
strip-cost matrix. Its nodes are `(k - j₀) / a`, as in `anchoredFlatPath`; the paper's nodes `y_k`
differ from these by the constant offset `(j₀ - θ r) / a`, which is at most `1 / (2a)` when
`j₀ = ⌊θ r⌉`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set CurvatureVariance FPPLattice FPPCurvature
open scoped ENNReal NNReal Topology

namespace FPPFluctuations.Landscape.Lattice

/-- The column-`0` to column-`r` pair is at least two columns apart. -/
theorem km4_stripLine_gap (r : ℕ+) (hr : 2 ≤ (r : ℕ)) (i k : ℤ) :
    (vtx 0 i).1 + 2 ≤ (vtx (r : ℕ) k).1 := by
  change (0 : ℤ) + 2 ≤ ((r : ℕ) : ℤ)
  exact_mod_cast hr

/-- The strip line from start `i` (ls:1029–1033): the interpolation in `y` of the strip rewards
`k ↦ stripReward n g θ U w (vtx 0 i) (vtx r k)`, with node `k` placed at the paper's coordinate
`y_k = (k - θ r) / a`, `a = U.transverse · n^{2/3}`. Thus the line at `y` is the linear
interpolation of the rewards at the real height `a y + θ r`. -/
noncomputable def km4StripLine (n : ℕ+) (g : SmoothSlopeCost) (θ : Slope) (U : LatticeUnits)
    (r : ℕ+) (hr : 2 ≤ (r : ℕ)) (i : ℤ) (w : Config 1) : C(ℝ, ℝ) :=
  let f : ℤ → ℝ := fun k =>
    stripReward n g θ U w (vtx 0 i) (vtx (r : ℕ) k) (km4_stripLine_gap r hr i k)
  let a := U.transverse * ((n : ℕ) : ℝ) ^ ((2 : ℝ) / 3)
  ⟨fun y => linInterp f (a * y + (θ : ℝ) * (r : ℕ)),
    (continuous_linInterp f).comp (by fun_prop)⟩

/-- The anchored flat factor of a cost matrix `c` (ls:1025–1031): the interpolation of
`i ↦ min_j {c i j - q (j - i)}` read at `j₀ + a x`, centred at `j₀` and divided by `b`. Its node
`k` sits at `(k - j₀) / a`, as in `anchoredFlatPath`; the paper's node `y_k = (k - θ r) / a` is
shifted from it by `(j₀ - θ r) / a`. The length `N` only records which continuation `c` is read
from. -/
noncomputable def km4FlatFactor (_N : ℕ+) (q : ℝ) (j₀ : ℤ) (a b : Set.Ioi (0 : ℝ))
    (c : ℤ → ℤ → ℝ≥0∞) : C(ℝ, ℝ) :=
  let f : ℤ → ℝ := fun i => (⨅ j : ℤ, (c i j).toEReal - ((q * ((j : ℝ) - i) : ℝ) : EReal)).toReal
  let F : C(ℝ, ℝ) := ⟨linInterp f, continuous_linInterp f⟩
  ⟨fun x => (F ((j₀ : ℝ) + (a : ℝ) * x) - F j₀) / (b : ℝ), by fun_prop⟩

/-- On the attained locus the flat factor of the strip costs is the anchored flat path. -/
theorem km4_flatFactor_eq (N : ℕ+) (q : ℝ) (j₀ : ℤ) (a b : Set.Ioi (0 : ℝ))
    (w : flatProfileLocus N q) :
    km4FlatFactor N q j₀ a b (fun i j => stripCost 0 (N : ℕ) w.1 i j) =
      anchoredFlatPath N q j₀ a b w :=
  rfl

/-- The strip line as a function of the length-`r` strip-cost matrix. -/
noncomputable def km4StripLineOfCost (n : ℕ+) (g : SmoothSlopeCost) (θ : Slope)
    (U : LatticeUnits) (r : ℕ+) (i : ℤ) (c : ℤ → ℤ → ℝ≥0∞) : C(ℝ, ℝ) :=
  let f : ℤ → ℝ := fun k =>
    (tangentCost g θ (vtx (r : ℕ) k - vtx 0 i) - (c i k).toReal) /
      (U.height * ((n : ℕ) : ℝ) ^ ((1 : ℝ) / 3))
  let a := U.transverse * ((n : ℕ) : ℝ) ^ ((2 : ℝ) / 3)
  ⟨fun y => linInterp f (a * y + (θ : ℝ) * (r : ℕ)),
    (continuous_linInterp f).comp (by fun_prop)⟩

/-- The strip line reads the face-deleted strip costs of the first strip. -/
theorem km4_stripLine_eq_ofCost (n : ℕ+) (g : SmoothSlopeCost) (θ : Slope) (U : LatticeUnits)
    (r : ℕ+) (hr : 2 ≤ (r : ℕ)) (i : ℤ) (w : Config 1) :
    km4StripLine n g θ U r hr i w =
      km4StripLineOfCost n g θ U r i (fun i k => stripCost 0 (r : ℕ) w i k) := by
  have hc (k : ℤ) : stripCost 0 (r : ℕ) w i k =
      stripTime (vtx 0 i).1 (vtx (r : ℕ) k).1 w (vtx 0 i) (vtx (r : ℕ) k) := by
    simp only [stripCost, corVtx, zero_mul, sub_zero, corTime_zero_chart]
    rfl
  ext y
  simp only [km4StripLine, km4StripLineOfCost, stripReward, hc, ContinuousMap.coe_mk]

private theorem measurable_linInterp_of {Ω : Type*} [MeasurableSpace Ω] {f : Ω → ℤ → ℝ}
    (hf : ∀ k, Measurable (fun c => f c k)) (x : ℝ) :
    Measurable (fun c => linInterp (f c) x) := by
  unfold linInterp
  exact (hf _).add (measurable_const.mul ((hf _).sub (hf _)))

theorem km4_measurable_stripLineOfCost (n : ℕ+) (g : SmoothSlopeCost) (θ : Slope)
    (U : LatticeUnits) (r : ℕ+) (i : ℤ) :
    Measurable (km4StripLineOfCost n g θ U r i) := by
  refine ContinuousMap.measurable_iff_eval.mpr fun y => ?_
  simp only [km4StripLineOfCost, ContinuousMap.coe_mk]
  refine measurable_linInterp_of (Ω := ℤ → ℤ → ℝ≥0∞) (fun k => ?_) _
  exact (measurable_const.sub (ENNReal.measurable_toReal.comp
    ((measurable_pi_apply k).comp (measurable_pi_apply i)))).div_const _

theorem km4_measurable_flatFactor (N : ℕ+) (q : ℝ) (j₀ : ℤ) (a b : Set.Ioi (0 : ℝ)) :
    Measurable (km4FlatFactor N q j₀ a b) := by
  have hnode (i : ℤ) : Measurable (fun c : ℤ → ℤ → ℝ≥0∞ =>
      (⨅ j : ℤ, (c i j).toEReal - ((q * ((j : ℝ) - i) : ℝ) : EReal)).toReal) := by
    refine (Measurable.iInf fun j => ?_).ereal_toReal
    simp_rw [sub_eq_add_neg, ← EReal.coe_neg]
    exact (((measurable_pi_apply j).comp (measurable_pi_apply i)).coe_ereal_ennreal).add_const _
  refine ContinuousMap.measurable_iff_eval.mpr fun x => ?_
  simp only [km4FlatFactor, ContinuousMap.coe_mk]
  exact ((measurable_linInterp_of hnode _).sub (measurable_linInterp_of hnode _)).div_const _

theorem km4_measurable_stripLine (n : ℕ+) (g : SmoothSlopeCost) (θ : Slope) (U : LatticeUnits)
    (r : ℕ+) (hr : 2 ≤ (r : ℕ)) (i : ℤ) :
    Measurable (km4StripLine n g θ U r hr i) := by
  refine ContinuousMap.measurable_iff_eval.mpr fun y => ?_
  simp only [km4StripLine, ContinuousMap.coe_mk]
  exact measurable_linInterp_of
    (fun k => km4_measurable_stripReward n g θ U _ _ (km4_stripLine_gap r hr i k)) _

end FPPFluctuations.Landscape.Lattice
