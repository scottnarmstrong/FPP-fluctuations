module

public import FPPFluctuations.Landscape.Main.Lattice.Nodal.Coordinates
public import FPPFluctuations.Landscape.Main.Lattice.Strip.Reward
public import CurvatureVariance.Statements.Weights.IsIIDWeights
import FPPFluctuations.Landscape.Main.Lattice.Stationary.RoundedShift
import FPPFluctuations.Lattice.Strip.Fields
import Mathlib.Order.Interval.Set.Disjoint

/-! Common time columns and the edge dependence of finite strip readouts (ls:783, 933). -/

public section

namespace FPPFluctuations.Landscape.Lattice

open KPZDirectedLandscape
open MeasureTheory ProbabilityTheory Filter Set CurvatureVariance FPPLattice
open scoped ENNReal NNReal Topology

/-- Rounding uses only the time to select the column. -/
theorem km4_slab_rounded_column (n : ℕ+) (θ : Slope) (U : LatticeUnits) (x t : ℝ) :
    (roundedLatticeVertex n θ U x t).1 = round (((n : ℕ) : ℝ) * t) := rfl

/-- The common column function preserves order, including equality at a shared face. -/
theorem km4_slab_column_mono (n : ℕ+) :
    Monotone (fun t : ℝ => round (((n : ℕ) : ℝ) * t)) := by
  intro s t hst
  change round (((n : ℕ) : ℝ) * s) ≤ round (((n : ℕ) : ℝ) * t)
  rw [round_eq, round_eq]
  exact Int.floor_mono (add_le_add (mul_le_mul_of_nonneg_left hst (Nat.cast_nonneg (n : ℕ))) le_rfl)

theorem km4_slab_order {s t a b : ℝ} (hst : s < t) (hab : a < b)
    (h : Disjoint (Ioo s t) (Ioo a b)) : t ≤ a ∨ b ≤ s := by
  rw [Ioo_disjoint_Ioo, min_le_iff, le_max_iff, le_max_iff] at h
  rcases h with (h | h) | (h | h)
  · exact (hst.not_ge h).elim
  · exact Or.inl h
  · exact Or.inr h
  · exact (hab.not_ge h).elim

theorem km4_slab_eventually_gap {n : ℕ+ → ℕ+}
    (hn : Tendsto (fun j => (((n j : ℕ+) : ℕ) : ℝ)) atTop atTop)
    {s t : ℝ} (hst : s < t) :
    ∀ᶠ j in atTop, round (((n j : ℕ) : ℝ) * s) + 2 ≤ round (((n j : ℕ) : ℝ) * t) := by
  have hgap := (hn.atTop_mul_const (sub_pos.mpr hst)).eventually_ge_atTop (2 : ℝ)
  filter_upwards [hgap] with j hj
  rw [mul_sub] at hj
  have hround : round (((n j : ℕ) : ℝ) * s + (2 : ℝ)) = round (((n j : ℕ) : ℝ) * s) + 2 := by
    exact round_add_natCast _ 2
  rw [← hround, round_eq, round_eq]
  exact Int.floor_mono (by linarith only [hj])

theorem km4_slab_rounded_pair_tendsto {n : ℕ+ → ℕ+} {θ : ℕ+ → Slope}
    {U : ℕ+ → LatticeUnits}
    (hn : Tendsto (fun j => (((n j : ℕ+) : ℕ) : ℝ)) atTop atTop)
    {c : ℝ} (hc : 0 < c) (hU : ∀ j, c ≤ (U j).transverse) (z : R4up)
    {u v : ℕ+ → Vertex 1} (h : ∀ j, (u j).1 < (v j).1)
    (hu : ∀ᶠ j in atTop, u j = roundedLatticeVertex (n j) (θ j) (U j) z.1.1 z.1.2.1)
    (hv : ∀ᶠ j in atTop, v j = roundedLatticeVertex (n j) (θ j) (U j) z.1.2.2.1 z.1.2.2.2) :
    Tendsto (fun j => latticePairPoint (n j) (θ j) (U j) (u j) (v j) (h j)) atTop (𝓝 z) := by
  let o := OrderIso.pnatIsoNat
  have aux (x t : ℝ) : Tendsto (fun j => km4RoundedShift (n j) (θ j) (U j) x t) atTop (𝓝 (x, t)) := by
    have H := km4_rounded_shift_tendsto (θ := θ ∘ o.symm) (U := U ∘ o.symm)
      (hn.comp o.symm.tendsto_atTop) hc (fun j => hU (o.symm j)) x t
    simpa only [Function.comp_def, OrderIso.symm_apply_apply] using H.comp o.tendsto_atTop
  have hu' : Tendsto (fun j => latticeCoordinates (n j) (θ j) (U j) (u j))
      atTop (𝓝 (z.1.1, z.1.2.1)) := (aux _ _).congr' (hu.mono fun j hj => by
        dsimp [km4RoundedShift]
        rw [hj])
  have hv' : Tendsto (fun j => latticeCoordinates (n j) (θ j) (U j) (v j))
      atTop (𝓝 (z.1.2.2.1, z.1.2.2.2)) := (aux _ _).congr' (hv.mono fun j hj => by
        dsimp [km4RoundedShift]
        rw [hj])
  exact tendsto_subtype_rng.mpr (hu'.fst_nhds.prodMk_nhds
    (hu'.snd_nhds.prodMk_nhds hv'))

private theorem slab_stripEdgeSet_subset {a b a' b' : ℤ} (ha : a ≤ a') (hb : b' ≤ b) :
    stripEdgeSet a' b' ⊆ stripEdgeSet a b := by
  intro e he
  refine ⟨fun x hx => ⟨ha.trans (he.1 x hx).1, (he.1 x hx).2.trans hb⟩, ?_⟩
  rintro ⟨c, hc, hface⟩
  simp only [mem_insert_iff, mem_singleton_iff] at hc
  apply he.2
  rcases hc with rfl | rfl
  · refine ⟨a', mem_insert _ _, fun x hx => ?_⟩
    have h := (he.1 x hx).1
    have heq := hface x hx
    omega
  · refine ⟨b', by simp, fun x hx => ?_⟩
    have h := (he.1 x hx).2
    have heq := hface x hx
    omega

/-- Within each slab, all readout strips are measurable in the weights of that slab's edges. -/
theorem km4_slab_iIndepFun_stripReward
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (n : ℕ+) (g : SmoothSlopeCost) (θ : Slope) (U : LatticeUnits)
    {ι : Type*} {J : ι → Type*} (a b : ι → ℤ)
    (hdisj : Pairwise fun i j => b i ≤ a j ∨ b j ≤ a i)
    (u v : (i : ι) → J i → Vertex 1)
    (ha : ∀ i j, a i ≤ (u i j).1) (hb : ∀ i j, (v i j).1 ≤ b i)
    (h : ∀ i j, (u i j).1 + 2 ≤ (v i j).1) :
    iIndepFun (fun i w j => stripReward n g θ U w (u i j) (v i j) (h i j)) P := by
  classical
  choose f hf heq using fun i j =>
    exists_measurable_stripTime_eq_comp (u i j).1 (v i j).1 (u i j) (v i j)
  let incl (i : ι) (j : J i) (e : stripEdgeSet (u i j).1 (v i j).1) : stripEdgeSet (a i) (b i) :=
    ⟨e, slab_stripEdgeSet_subset (ha i j) (hb i j) e.property⟩
  let read (i : ι) (weights : stripEdgeSet (a i) (b i) → ℝ≥0) (j : J i) :=
    (tangentCost g θ (v i j - u i j) - (f i j (fun e => weights (incl i j e))).toReal) /
      (U.height * ((n : ℕ) : ℝ) ^ ((1 : ℝ) / 3))
  have hm (i : ι) : Measurable (read i) := by
    apply measurable_pi_iff.mpr
    intro j
    have hrestrict : Measurable (fun (w : stripEdgeSet (a i) (b i) → ℝ≥0) e => w (incl i j e)) :=
      measurable_pi_iff.mpr fun e => measurable_pi_apply (incl i j e)
    exact (measurable_const.sub ((hf i j).comp hrestrict).ennreal_toReal).div_const _
  have hread :
      (fun i w j => stripReward n g θ U w (u i j) (v i j) (h i j)) =
        fun i => read i ∘ stripRestrict (a i) (b i) := by
    funext i w j
    exact congrArg (fun t : ℝ≥0∞ =>
      (tangentCost g θ (v i j - u i j) - t.toReal) /
        (U.height * ((n : ℕ) : ℝ) ^ ((1 : ℝ) / 3))) (heq i j w)
  rw [hread]
  exact (iIndepFun_stripRestrict F P hP a b hdisj).comp read hm

end FPPFluctuations.Landscape.Lattice
