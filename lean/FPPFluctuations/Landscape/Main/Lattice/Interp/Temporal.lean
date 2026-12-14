module

public import FPPFluctuations.Landscape.Main.Lattice.Interp.Spatial
public import FPPFluctuations.Frozen.Landscape.Defs.LatticeField
import FPPFluctuations.Landscape.Main.Lattice.Nodal.Weights
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
public import FPPFluctuations.Landscape.Main.Lattice.Nodal.Coordinates
public import FPPFluctuations.Landscape.Main.Lattice.Units.Box
public import FPPFluctuations.Landscape.Main.Lattice.Chart.Coordinates
import FPPFluctuations.Landscape.Main.Lattice.Move.ShortPaths
import CurvatureVariance.Infra.FPP.Symmetry

/-! Column-dependent interpolation at fixed scaled transverse coordinates (ls:926). -/

@[expose] public section

namespace FPPFluctuations.Landscape.Lattice

open KPZDirectedLandscape CurvatureVariance FPPLattice MeasureTheory
open scoped ENNReal NNReal BigOperators
open CurvatureVariance.Infra.FPP

/-- The participating columns and heights of one endpoint. -/
noncomputable def km4EndpointCell (θ a s x : ℝ) : Finset (Σ _ : ℤ, ℤ) :=
  (km4GridCell s).sigma fun k => km4GridCell (a * x + θ * k)

/-- Interpolate the heights on each column and then interpolate in time. -/
noncomputable def km4EndpointMix {Ω : Type*} (θ a s x : ℝ)
    (f : (Σ _ : ℤ, ℤ) → Ω → ℝ) : Ω → ℝ :=
  km4GridMix (fun k => km4GridMix (fun j => f ⟨k, j⟩) (a * x + θ * k)) s

private noncomputable def endpointCoeff (θ a s x : ℝ) (i : Σ _ : ℤ, ℤ) : ℝ :=
  linearGridWeight i.1 s * linearGridWeight i.2 (a * x + θ * i.1)

private theorem endpoint_coeff_support {θ a s x : ℝ} {i : Σ _ : ℤ, ℤ}
    (hi : endpointCoeff θ a s x i ≠ 0) : i ∈ km4EndpointCell θ a s x := by
  rw [km4EndpointCell, Finset.mem_sigma]
  exact ⟨km4_grid_weight_support (fun h => hi (mul_eq_zero.mpr (Or.inl h))),
    km4_grid_weight_support (fun h => hi (mul_eq_zero.mpr (Or.inr h)))⟩

private theorem endpoint_mix_eq_sum {Ω : Type*} (θ a s x : ℝ)
    (f : (Σ _ : ℤ, ℤ) → Ω → ℝ) :
    km4EndpointMix θ a s x f = ∑ i ∈ km4EndpointCell θ a s x, endpointCoeff θ a s x i • f i := by
  rw [km4EndpointMix, km4EndpointCell, Finset.sum_sigma]
  simp only [km4GridMix, Finset.smul_sum, smul_smul, endpointCoeff]

private def stencilPair : (Fin 4 → ℤ) ≃ (Σ _ : ℤ, ℤ) × (Σ _ : ℤ, ℤ) where
  toFun i := (⟨i 0, i 1⟩, ⟨i 2, i 3⟩)
  invFun v := ![v.1.1, v.1.2, v.2.1, v.2.2]
  left_inv i := by
    funext j
    fin_cases j <;> rfl
  right_inv := by
    rintro ⟨⟨k, i⟩, ⟨l, j⟩⟩
    rfl

private theorem stencil_pair_coeff (n : ℕ+) (θ : Slope) (U : LatticeUnits) (z : R4up)
    (i : Fin 4 → ℤ) :
    let a := U.transverse * ((n : ℕ) : ℝ) ^ ((2 : ℝ) / 3)
    let s := ((n : ℕ) : ℝ) * z.1.2.1
    let t := ((n : ℕ) : ℝ) * z.1.2.2.2
    latticeStencil n θ U i z =
      endpointCoeff θ a s z.1.1 (stencilPair i).1 * endpointCoeff θ a t z.1.2.2.1 (stencilPair i).2 := by
  intro a s t
  rw [latticeStencil, Fin.prod_univ_four]
  change linearGridWeight (i 0) s * linearGridWeight (i 1) (a * z.1.1 + θ * i 0) *
    linearGridWeight (i 2) t * linearGridWeight (i 3) (a * z.1.2.2.1 + θ * i 2) = _
  simp only [endpointCoeff, stencilPair, Equiv.coe_fn_mk, mul_assoc]

theorem km4_interp_field_eq (n : ℕ+) (g : SmoothSlopeCost) (θ : Slope) (U : LatticeUnits)
    (z : R4up) :
    let a := U.transverse * ((n : ℕ) : ℝ) ^ ((2 : ℝ) / 3)
    let s := ((n : ℕ) : ℝ) * z.1.2.1
    let t := ((n : ℕ) : ℝ) * z.1.2.2.2
    (fun w => latticeField n g θ U w z) =
      km4EndpointMix θ a s z.1.1 (fun i =>
        km4EndpointMix θ a t z.1.2.2.1 (fun j w =>
          latticeReward n g θ U w (vtx i.1 i.2) (vtx j.1 j.2))) := by
  intro a s t
  funext w
  let f (i : (Σ _ : ℤ, ℤ) × (Σ _ : ℤ, ℤ)) : ℝ :=
    (endpointCoeff θ a s z.1.1 i.1 * endpointCoeff θ a t z.1.2.2.1 i.2) *
      latticeReward n g θ U w (vtx i.1.1 i.1.2) (vtx i.2.1 i.2.2)
  let S := km4EndpointCell θ a s z.1.1 ×ˢ km4EndpointCell θ a t z.1.2.2.1
  have hs : Function.support f ⊆ S := by
    intro i hi
    apply Finset.mem_product.mpr
    exact ⟨endpoint_coeff_support (fun h => hi (by simp [f, h])),
      endpoint_coeff_support (fun h => hi (by simp [f, h]))⟩
  change (∑ᶠ i, latticeStencil n θ U i z *
    latticeReward n g θ U w (vtx (i 0) (i 1)) (vtx (i 2) (i 3))) = _
  calc
    _ = ∑ᶠ i, f (stencilPair i) := by
      apply finsum_congr
      intro i
      rw [stencil_pair_coeff]
      rfl
    _ = ∑ᶠ i, f i := finsum_comp_equiv stencilPair
    _ = ∑ i ∈ S, f i := finsum_eq_sum_of_support_subset f hs
    _ = _ := by
      rw [Finset.sum_product]
      simp_rw [endpoint_mix_eq_sum]
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, f, Finset.mul_sum, mul_assoc]

/-- A common seminorm bound at the nodes bounds the stencil average. -/
theorem km4_interp_field_norm (n : ℕ+) (g : SmoothSlopeCost) (θ : Slope) (U : LatticeUnits)
    (z : R4up) {P : Measure (Config 1)} {p B : ℝ≥0∞} (hp : 1 ≤ p) :
    let N := ((n : ℕ) : ℝ)
    let a := U.transverse * N ^ ((2 : ℝ) / 3)
    let I := km4EndpointCell θ a (N * z.1.2.1) z.1.1
    let J := km4EndpointCell θ a (N * z.1.2.2.2) z.1.2.2.1
    (∀ i ∈ I, ∀ j ∈ J,
      eLpNorm (fun w => latticeReward n g θ U w (vtx i.1 i.2) (vtx j.1 j.2)) p P ≤ B) →
    eLpNorm (fun w => latticeField n g θ U w z) p P ≤ B := by
  classical
  intro N a I J h
  let S := (I ×ˢ J).map stencilPair.symm.toEmbedding
  let c i := latticeStencil n θ U i z
  let r (i : Fin 4 → ℤ) w := latticeReward n g θ U w (vtx (i 0) (i 1)) (vtx (i 2) (i 3))
  have hs : Function.support c ⊆ S := by
    intro i hi
    have hc : latticeStencil n θ U i z ≠ 0 := hi
    rw [stencil_pair_coeff] at hc
    exact Finset.mem_map.mpr ⟨stencilPair i, Finset.mem_product.mpr
      ⟨endpoint_coeff_support (fun e => hc (mul_eq_zero.mpr (Or.inl e))),
       endpoint_coeff_support (fun e => hc (mul_eq_zero.mpr (Or.inr e)))⟩, stencilPair.symm_apply_apply i⟩
  have hc (i) : 0 ≤ c i := Finset.prod_nonneg fun _ _ => le_max_left 0 _
  have hw : (∑ i ∈ S, c i) = 1 :=
    (finsum_eq_sum_of_support_subset c hs).symm.trans (km4_stencil_sum n θ U z)
  have he : (fun w => latticeField n g θ U w z) = ∑ i ∈ S, c i • r i := by
    funext w
    rw [Finset.sum_apply]
    exact finsum_eq_sum_of_support_subset _ fun i hi => hs (fun hz => hi (mul_eq_zero.mpr (Or.inl hz)))
  rw [he]
  refine (eLpNorm_sum_le hp).trans ?_
  simp_rw [eLpNorm_const_smul, Real.enorm_eq_ofReal_abs, abs_of_nonneg (hc _)]
  calc
    _ ≤ ∑ i ∈ S, ENNReal.ofReal (c i) * B := Finset.sum_le_sum fun i hi => by
      obtain ⟨⟨j, k⟩, hjk, rfl⟩ := Finset.mem_map.mp hi
      obtain ⟨hj, hk⟩ := Finset.mem_product.mp hjk
      exact mul_le_mul_right (h j hj k hk) _
    _ = B := by
      rw [← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg (fun i _ => hc i), hw,
        ENNReal.ofReal_one, one_mul]

theorem km4_endpoint_mix_comm {Ω : Type*} (θ a s x t y : ℝ)
    (f : (Σ _ : ℤ, ℤ) → (Σ _ : ℤ, ℤ) → Ω → ℝ) :
    (km4EndpointMix θ a s x fun i => km4EndpointMix θ a t y (f i)) =
      (km4EndpointMix θ a t y fun j => km4EndpointMix θ a s x (fun i => f i j)) := by
  simp_rw [endpoint_mix_eq_sum, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  simp only [mul_comm (endpointCoeff θ a s x _) (endpointCoeff θ a t y _)]

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {p : ℝ≥0∞}
variable {θ a s x : ℝ} {f g : (Σ _ : ℤ, ℤ) → Ω → ℝ}

theorem km4_endpoint_mix_measurable (hf : ∀ i, Measurable (f i)) :
    Measurable (km4EndpointMix θ a s x f) :=
  km4_grid_mix_measurable (fun k => km4_grid_mix_measurable (fun j => hf ⟨k, j⟩) _) _

theorem km4_endpoint_mix_norm {B : ℝ≥0∞} (hp : 1 ≤ p)
    (h : ∀ i ∈ km4EndpointCell θ a s x, eLpNorm (f i) p μ ≤ B) :
    eLpNorm (km4EndpointMix θ a s x f) p μ ≤ B := by
  apply km4_grid_mix_norm hp
  intro k hk
  exact km4_grid_mix_norm hp (fun j hj => h ⟨k, j⟩ (Finset.mem_sigma.mpr ⟨hk, hj⟩))

omit [MeasurableSpace Ω] in
theorem km4_endpoint_mix_sub :
    km4EndpointMix θ a s x f - km4EndpointMix θ a s x g =
      km4EndpointMix θ a s x (fun i => f i - g i) := by
  simp only [km4EndpointMix, km4_grid_mix_sub]

/-- At fixed time, compare the height interpolants on each participating column. -/
theorem km4_endpoint_mix_space {y K : ℝ} (hp : 1 ≤ p) (hK : 0 ≤ K) (ha : 0 ≤ a)
    (h : ∀ k ∈ km4GridCell s, ∀ i ∈ km4GridCell (a * x + θ * k) ∪ km4GridCell (a * y + θ * k),
      ∀ j ∈ km4GridCell (a * x + θ * k) ∪ km4GridCell (a * y + θ * k),
      eLpNorm (f ⟨k, i⟩ - f ⟨k, j⟩) p μ ≤ ENNReal.ofReal (K * |(i : ℝ) - j| ^ ((1 : ℝ) / 2))) :
    eLpNorm (km4EndpointMix θ a s x f - km4EndpointMix θ a s y f) p μ ≤
      ENNReal.ofReal (12 * K * a ^ ((1 : ℝ) / 2) * |x - y| ^ ((1 : ℝ) / 2)) := by
  unfold km4EndpointMix
  rw [km4_grid_mix_sub]
  apply km4_grid_mix_norm hp
  intro k hk
  have he : |a * x + θ * (k : ℝ) - (a * y + θ * k)| = a * |x - y| := by
    rw [show a * x + θ * (k : ℝ) - (a * y + θ * k) = a * (x - y) by ring, abs_mul,
      abs_of_nonneg ha]
  simpa only [he, Real.mul_rpow ha (abs_nonneg (x - y)), mul_assoc] using
    km4_grid_mix_holder hp (by norm_num : 0 ≤ (1 : ℝ) / 2) (by norm_num) hK (h k hk)

/-- At fixed scaled transverse coordinate, compare separate height interpolants
on distinct columns and interpolate the resulting column values in time. -/
theorem km4_endpoint_mix_time {t K : ℝ} (hp : 1 ≤ p) (hK : 0 ≤ K)
    (h : ∀ k ∈ km4GridCell s ∪ km4GridCell t, ∀ l ∈ km4GridCell s ∪ km4GridCell t,
      k ≠ l → ∀ i ∈ km4GridCell (a * x + θ * k), ∀ j ∈ km4GridCell (a * x + θ * l),
      eLpNorm (f ⟨k, i⟩ - f ⟨l, j⟩) p μ ≤ ENNReal.ofReal (K * |(k : ℝ) - l| ^ ((1 : ℝ) / 3))) :
    eLpNorm (km4EndpointMix θ a s x f - km4EndpointMix θ a t x f) p μ ≤
      ENNReal.ofReal (12 * K * |s - t| ^ ((1 : ℝ) / 3)) := by
  apply km4_grid_mix_holder hp (by norm_num : 0 ≤ (1 : ℝ) / 3) (by norm_num) hK
  intro k hk l hl
  by_cases he : k = l
  · subst l
    rw [sub_self, eLpNorm_zero]
    exact zero_le
  · exact km4_grid_mix_pair hp (h k hk l hl he)

/-- Stencil vertices are within one unscaled mesh step in their own column chart. -/
theorem km4_interp_vertex_dist {n : ℕ+} {θ : Slope} {U : LatticeUnits} {s x : ℝ}
    {i : Σ _ : ℤ, ℤ}
    (hi : i ∈ km4EndpointCell θ (U.transverse * ((n : ℕ) : ℝ) ^ ((2 : ℝ) / 3))
      (((n : ℕ) : ℝ) * s) x) :
    let a := U.transverse * ((n : ℕ) : ℝ) ^ ((2 : ℝ) / 3)
    let xy := latticeCoordinates n θ U (vtx i.1 i.2)
    |xy.1 - x| ≤ 1 / a ∧ |xy.2 - s| ≤ 1 / (n : ℕ) := by
  intro a xy
  have hn : 0 < ((n : ℕ) : ℝ) := by positivity
  have ha : 0 < a := mul_pos U.transverse_pos (Real.rpow_pos_of_pos hn _)
  obtain ⟨hk, hj⟩ := Finset.mem_sigma.mp hi
  change |((i.2 : ℝ) - θ * i.1) / a - x| ≤ 1 / a ∧
    |(i.1 : ℝ) / (n : ℕ) - s| ≤ 1 / (n : ℕ)
  rw [div_sub' ha.ne', div_sub' hn.ne', abs_div, abs_div, abs_of_pos ha, abs_of_pos hn]
  rw [show (i.2 : ℝ) - θ * i.1 - a * x = i.2 - (a * x + θ * i.1) by ring]
  exact ⟨div_le_div_of_nonneg_right (km4_grid_cell_dist hj) ha.le,
    div_le_div_of_nonneg_right (km4_grid_cell_dist hk) hn.le⟩

theorem km4_interp_vertex_box {n : ℕ+} {θ : Slope} {U : LatticeUnits} {R T δ x s y t : ℝ}
    {i j : Σ _ : ℤ, ℤ}
    (hi : i ∈ km4EndpointCell θ (U.transverse * ((n : ℕ) : ℝ) ^ ((2 : ℝ) / 3))
      (((n : ℕ) : ℝ) * s) x)
    (hj : j ∈ km4EndpointCell θ (U.transverse * ((n : ℕ) : ℝ) ^ ((2 : ℝ) / 3))
      (((n : ℕ) : ℝ) * t) y)
    (hx : |x| ≤ R) (hy : |y| ≤ R) (hs : |s| ≤ T) (ht : |t| ≤ T)
    (hδ : 0 < δ) (hgap : δ ≤ t - s)
    (ha : 1 ≤ U.transverse * ((n : ℕ) : ℝ) ^ ((2 : ℝ) / 3))
    (hn : 2 / ((n : ℕ) : ℝ) ≤ δ / 2) :
    ∃ h : (vtx i.1 i.2).1 < (vtx j.1 j.2).1,
      latticePairPoint n θ U (vtx i.1 i.2) (vtx j.1 j.2) h ∈
        latticeBox (R + 1) (T + 1) (δ / 2) := by
  let a := U.transverse * ((n : ℕ) : ℝ) ^ ((2 : ℝ) / 3)
  let N := ((n : ℕ) : ℝ)
  let u := vtx i.1 i.2
  let v := vtx j.1 j.2
  let X := latticeCoordinates n θ U u
  let Y := latticeCoordinates n θ U v
  obtain ⟨hxi, hsi⟩ := km4_interp_vertex_dist hi
  obtain ⟨hyj, htj⟩ := km4_interp_vertex_dist hj
  have hN : 0 < N := by dsimp [N]; positivity
  have hN₁ : 1 ≤ N := by dsimp [N]; exact_mod_cast n.pos
  have ha' : 1 / a ≤ 1 := div_le_one (by linarith) |>.mpr ha
  have hn' : 1 / N ≤ 1 := (div_le_one hN).mpr hN₁
  have hgap' : δ / 2 ≤ Y.2 - X.2 := by
    change |X.2 - s| ≤ 1 / N at hsi
    change |Y.2 - t| ≤ 1 / N at htj
    change 2 / N ≤ δ / 2 at hn
    have he : 2 / N = 1 / N + 1 / N := by ring
    linarith only [hn, he, hgap, (abs_le.mp hsi).2, (abs_le.mp htj).1]
  have h : u.1 < v.1 := by
    have hh : X.2 < Y.2 := by linarith only [hδ, hgap']
    change (u.1 : ℝ) / N < (v.1 : ℝ) / N at hh
    exact_mod_cast (div_lt_div_iff_of_pos_right hN).mp hh
  refine ⟨h, ?_⟩
  change |X.1| ≤ R + 1 ∧ |Y.1| ≤ R + 1 ∧ |X.2| ≤ T + 1 ∧ |Y.2| ≤ T + 1 ∧ _
  have bound {b c r d : ℝ} (hb : |b - c| ≤ d) (hc : |c| ≤ r) (hd : d ≤ 1) :
      |b| ≤ r + 1 := by linarith only [abs_sub_abs_le_abs_sub b c, hb, hc, hd]
  exact ⟨bound hxi hx ha', bound hyj hy ha', bound hsi hs hn', bound htj ht hn', hgap'⟩

theorem km4_interp_reward_measurable (n : ℕ+) (g : SmoothSlopeCost) (θ : Slope)
    (U : LatticeUnits) (u v : Vertex 1) :
    Measurable (fun w => latticeReward n g θ U w u v) :=
  (measurable_const.sub (measurable_passageTime_real u v)).div_const _

private def interpReflection : latticeGraph 1 ≃g latticeGraph 1 :=
  signedPermIso (σ := Equiv.refl _) (s := fun _ => -1) (fun _ => Or.inr rfl)

private theorem interp_reflection_vertex (u : Vertex 1) : interpReflection u = -u := by
  change signedPerm (Equiv.refl _) (fun _ => -1) u = -u
  ext j <;> simp [signedPerm, vertexOfCoord, vertexCoord]

private theorem interp_reflected_box {n : ℕ+} {θ : Slope} {U : LatticeUnits} {u v : Vertex 1}
    {R T δ : ℝ} {h : u.1 < v.1} (h' : (-v).1 < (-u).1)
    (hb : latticePairPoint n θ U u v h ∈ latticeBox R T δ) :
    latticePairPoint n θ U (-v) (-u) h' ∈ latticeBox R T δ := by
  have hc (i : Vertex 1) :
      latticeCoordinates n θ U (-i) = (-(latticeCoordinates n θ U i).1,
        -(latticeCoordinates n θ U i).2) := by
    unfold latticeCoordinates
    simp only [Prod.fst_neg, Prod.snd_neg, Pi.neg_apply, Int.cast_neg, mul_neg, neg_sub_neg, neg_div]
    congr 1
    rw [← neg_div, neg_sub]
  rcases hb with ⟨hx, hy, hs, ht, hg⟩
  change |(latticeCoordinates n θ U (-v)).1| ≤ R ∧
    |(latticeCoordinates n θ U (-u)).1| ≤ R ∧ |(latticeCoordinates n θ U (-v)).2| ≤ T ∧
    |(latticeCoordinates n θ U (-u)).2| ≤ T ∧ δ ≤
      (latticeCoordinates n θ U (-u)).2 - (latticeCoordinates n θ U (-v)).2
  simp only [hc, abs_neg, neg_sub_neg]
  exact ⟨hy, hx, ht, hs, hg⟩

/-- Reflection of both vertices and reversal preserve the moment seminorm. -/
theorem km4_interp_reverse_norm {F : Measure ℝ≥0} [IsProbabilityMeasure F]
    {P : Measure (Config 1)} (hP : IsIIDWeights P F)
    (n : ℕ+) (g : SmoothSlopeCost) (θ : Slope) (U : LatticeUnits) (u u' v v' : Vertex 1)
    (p : ℝ≥0∞) :
    eLpNorm (fun w => latticeReward n g θ U w u v - latticeReward n g θ U w u' v') p P =
      eLpNorm (fun w => latticeReward n g θ U w (-v) (-u) -
        latticeReward n g θ U w (-v') (-u')) p P := by
  have he (w : Config 1) (i j : Vertex 1) :
      latticeReward n g θ U (transport interpReflection w) (-j) (-i) =
        latticeReward n g θ U w i j := by
    rw [latticeReward, latticeReward, passageTime_transport, interp_reflection_vertex,
      interp_reflection_vertex, neg_neg, neg_neg, passageTime_symm w j i, neg_sub_neg]
  have hf : Measurable (fun w => latticeReward n g θ U w (-v) (-u) -
      latticeReward n g θ U w (-v') (-u')) := (km4_interp_reward_measurable n g θ U (-v) (-u)).sub
        (km4_interp_reward_measurable n g θ U (-v') (-u'))
  simpa only [Function.comp_def, he] using eLpNorm_comp_measurePreserving (p := p)
    hf.aestronglyMeasurable (IsIIDWeights.measurePreserving_transport hP interpReflection)

theorem km4_interp_reflect_box {n : ℕ+} {θ : Slope} {U : LatticeUnits} {u v : Vertex 1}
    {R T δ : ℝ} {h : u.1 < v.1}
    (hb : latticePairPoint n θ U u v h ∈ latticeBox R T δ) :
    ∃ h' : (-v).1 < (-u).1, latticePairPoint n θ U (-v) (-u) h' ∈ latticeBox R T δ :=
  ⟨neg_lt_neg h, interp_reflected_box (neg_lt_neg h) hb⟩

/-- The unscaled length in the nodal movement estimate. -/
noncomputable def km4InterpStep (θ : Slope) (u v : Vertex 1) : ℝ :=
  max 2 (max |((u - v).1 : ℝ)| ⌈|transverseOffset θ (u - v)| ^ ((3 : ℝ) / 2)⌉₊)

theorem km4_interp_step_reflect (θ : Slope) (u v : Vertex 1) :
    km4InterpStep θ (-u) (-v) = km4InterpStep θ u v := by
  simp only [km4InterpStep, neg_sub_neg, Prod.fst_sub, Int.cast_sub, km4_move_offset_sub]
  rw [abs_sub_comm (v.1 : ℝ), abs_sub_comm (transverseOffset θ v)]

private theorem interp_int_dist {i j : ℤ} (h : i ≠ j) : 1 ≤ |(i : ℝ) - j| := by
  rw [← Int.cast_sub, ← Int.cast_abs]
  have hh : 0 < |i - j| := abs_pos.mpr (sub_ne_zero.mpr h)
  exact_mod_cast (show (1 : ℤ) ≤ |i - j| by omega)

theorem km4_interp_step_space (θ : Slope) {k i j : ℤ} (h : i ≠ j) :
    km4InterpStep θ (vtx k i) (vtx k j) ≤ 4 * |(i : ℝ) - j| ^ ((3 : ℝ) / 2) := by
  have hd := interp_int_dist h
  have hp := Real.one_le_rpow hd (by norm_num : 0 ≤ (3 : ℝ) / 2)
  have he : transverseOffset θ (vtx k i - vtx k j) = (i : ℝ) - j := by
    simp [transverseOffset, vtx]
  rw [km4InterpStep, he]
  simp only [vtx, Prod.fst_sub, sub_self, Int.cast_zero, abs_zero, max_le_iff]
  have hc := Nat.ceil_lt_add_one (Real.rpow_nonneg (abs_nonneg ((i : ℝ) - j)) ((3 : ℝ) / 2))
  exact ⟨by linarith, by linarith, by linarith⟩

theorem km4_interp_step_time (θ : Slope) {a x : ℝ} {k l i j : ℤ} (h : k ≠ l)
    (hi : i ∈ km4GridCell (a * x + θ * k)) (hj : j ∈ km4GridCell (a * x + θ * l)) :
    km4InterpStep θ (vtx k i) (vtx l j) ≤ 4 * |(k : ℝ) - l| := by
  have he : transverseOffset θ (vtx k i - vtx l j) =
      ((i : ℝ) - (a * x + θ * k)) - ((j : ℝ) - (a * x + θ * l)) := by
    simp only [transverseOffset, vtx, Prod.fst_sub, Prod.snd_sub, Pi.sub_apply,
      Int.cast_sub]
    ring
  have hy : |transverseOffset θ (vtx k i - vtx l j)| ≤ 2 := by
    rw [he]
    exact (abs_sub _ _).trans (by linarith only [km4_grid_cell_dist hi, km4_grid_cell_dist hj])
  have hc : |transverseOffset θ (vtx k i - vtx l j)| ^ ((3 : ℝ) / 2) ≤ 4 :=
    (Real.rpow_le_rpow (abs_nonneg _) hy (by norm_num)).trans (by
      calc
        (2 : ℝ) ^ ((3 : ℝ) / 2) ≤ (2 : ℝ) ^ (2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = _ := by norm_num)
  have hd := interp_int_dist h
  rw [km4InterpStep, max_le_iff, max_le_iff]
  refine ⟨by linarith, ?_, ?_⟩
  · simp only [vtx, Prod.fst_sub, Int.cast_sub]
    linarith
  · have hh := Nat.ceil_le.mpr (show _ ≤ ((4 : ℕ) : ℝ) by exact hc)
    exact (show (⌈|transverseOffset θ (vtx k i - vtx l j)| ^ ((3 : ℝ) / 2)⌉₊ : ℝ) ≤ 4
      by exact_mod_cast hh).trans (by linarith)

theorem km4_interp_step_root_le {n : ℕ+} {θ : Slope} {u v : Vertex 1} {L : ℝ}
    (hL : 0 ≤ L) (h : km4InterpStep θ u v ≤ 4 * L) :
    (km4InterpStep θ u v / (n : ℕ)) ^ ((1 : ℝ) / 3) ≤
      (4 / (((n : ℕ) : ℝ) ^ ((1 : ℝ) / 3))) * L ^ ((1 : ℝ) / 3) := by
  have hN : 0 < ((n : ℕ) : ℝ) := by positivity
  have hs : 0 ≤ km4InterpStep θ u v := le_trans (by norm_num : 0 ≤ (2 : ℝ)) (le_max_left _ _)
  rw [Real.div_rpow hs hN.le]
  have h₄ : (4 : ℝ) ^ ((1 : ℝ) / 3) ≤ 4 := by
    simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 4)
      (by norm_num : (1 : ℝ) / 3 ≤ 1)
  have hpow := Real.rpow_le_rpow hs h (by norm_num : 0 ≤ (1 : ℝ) / 3)
  rw [Real.mul_rpow (by norm_num : 0 ≤ (4 : ℝ)) hL] at hpow
  rw [div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right
    (hpow.trans (mul_le_mul_of_nonneg_right h₄ (Real.rpow_nonneg hL _))) (by positivity)

end FPPFluctuations.Landscape.Lattice
