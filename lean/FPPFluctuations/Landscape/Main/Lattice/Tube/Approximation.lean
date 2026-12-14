module

public import FPPFluctuations.Landscape.Main.Lattice.Nodal.Coordinates
import FPPFluctuations.Landscape.Main.Lattice.Stationary.RoundedShift
import Mathlib.Order.Filter.AtTopBot.Archimedean

/-! Limit of the rounded strip endpoints in ls:964 and ls:974. -/

public section

namespace FPPFluctuations.Landscape.Lattice

open KPZDirectedLandscape CurvatureVariance FPPLattice Filter
open scoped Topology

/-- A strictly increasing positive-integer subsequence is cofinal. -/
theorem km4_tube_subseq_atTop {n : ℕ+ → ℕ+} (hn : StrictMono n) :
    Tendsto n atTop atTop := by
  let o := OrderIso.pnatIsoNat
  have ho := ((o.strictMono.comp hn).comp o.symm.strictMono).tendsto_atTop
  simpa only [Function.comp_def, OrderIso.symm_apply_apply] using
    o.symm.tendsto_atTop.comp (ho.comp o.tendsto_atTop)

/-- Eventually rounded endpoints give convergence in the ordered field domain. -/
theorem km4_tube_tendsto_rounded_pair
    {n : ℕ+ → ℕ+} {θ : ℕ+ → Slope} {U : ℕ+ → LatticeUnits}
    (hn : StrictMono n) {c : ℝ} (hc : 0 < c) (hU : ∀ j, c ≤ (U j).transverse)
    (x y t : ℝ) (ht : 0 < t) (u v : ℕ+ → Vertex 1) (h : ∀ j, (u j).1 < (v j).1)
    (huv : ∀ᶠ j in atTop,
      u j = roundedLatticeVertex (n j) (θ j) (U j) x 0 ∧
      v j = roundedLatticeVertex (n j) (θ j) (U j) y t) :
    Tendsto (fun j => latticePairPoint (n j) (θ j) (U j) (u j) (v j) (h j)) atTop
      (𝓝 (⟨(x, 0, y, t), ht⟩ : R4up)) := by
  let o := OrderIso.pnatIsoNat
  have hn' : Tendsto (fun j : ℕ => (((n (o.symm j)) : ℕ) : ℝ)) atTop atTop := by
    apply tendsto_natCast_atTop_atTop.comp
    exact (show StrictMono (fun j : ℕ => (n (o.symm j) : ℕ)) from
      fun _ _ hij => (PNat.coe_lt_coe _ _).mpr (hn (o.symm.strictMono hij))).tendsto_atTop
  have hround (a b : ℝ) :
      Tendsto (fun j => km4RoundedShift (n j) (θ j) (U j) a b) atTop (𝓝 (a, b)) := by
    have hh := km4_rounded_shift_tendsto (θ := fun j => θ (o.symm j)) hn' hc (fun j => hU (o.symm j)) a b
    simpa only [Function.comp_def, OrderIso.symm_apply_apply] using hh.comp o.tendsto_atTop
  have hleft : Tendsto (fun j => latticeCoordinates (n j) (θ j) (U j) (u j)) atTop (𝓝 (x, 0)) := by
    apply (hround x 0).congr'
    filter_upwards [huv] with j hj
    rw [hj.1]
    rfl
  have hright : Tendsto (fun j => latticeCoordinates (n j) (θ j) (U j) (v j)) atTop (𝓝 (y, t)) := by
    apply (hround y t).congr'
    filter_upwards [huv] with j hj
    rw [hj.2]
    rfl
  apply tendsto_subtype_rng.mpr
  rw [nhds_prod_eq] at hleft
  exact hleft.fst.prodMk_nhds (hleft.snd.prodMk_nhds hright)

end FPPFluctuations.Landscape.Lattice
