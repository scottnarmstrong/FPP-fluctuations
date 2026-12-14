module

public import FPPFluctuations.Frozen.Landscape.Defs.IsSigma
public import FPPFluctuations.Frozen.Landscape.Defs.LatticeField
public import FPPFluctuations.Frozen.Landscape.Defs.LatticeUnitsFormula
public import FPPFluctuations.Landscape.Main.Lattice.Units.Box
public import FPPFluctuations.Curvature.Found.Useful.Defs
public import CurvatureVariance.Statements.Weights.IsIIDWeights
public import CurvatureVariance.Statements.TimeConstant.IsTimeConstant
import FPPFluctuations.Landscape.Main.Lattice.Interp.Temporal
import FPPFluctuations.Landscape.Main.Lattice.Move.Estimate
import FPPFluctuations.Landscape.Main.Lattice.Move.ShortPaths
import FPPFluctuations.Landscape.Main.Lattice.Units.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality

/-! Uniform point and increment moments for the exact lattice interpolant (ls:906, 926–927). -/

public section

namespace FPPFluctuations.Landscape.Lattice

open KPZDirectedLandscape MeasureTheory ProbabilityTheory Filter Set CurvatureVariance FPPLattice FPPCurvature
open scoped ENNReal NNReal Topology

private theorem interp_norm_triangle {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {p : ℝ≥0∞} (hp : 1 ≤ p) {f g h : Ω → ℝ} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hfg : eLpNorm (f - g) p P ≤ ENNReal.ofReal a)
    (hgh : eLpNorm (g - h) p P ≤ ENNReal.ofReal b) :
    eLpNorm (f - h) p P ≤ ENNReal.ofReal (a + b) := by
  rw [ENNReal.ofReal_add ha hb, ← sub_add_sub_cancel f g h]
  exact (eLpNorm_add_le hp).trans (add_le_add hfg hgh)

private theorem interp_endpoint_norm {n : ℕ+} {θ : Slope} {U : LatticeUnits}
    {P : Measure (Config 1)} {p : ℝ≥0∞} {D B x s x' s' : ℝ}
    (hp : 1 ≤ p) (hU : U.transverse ≤ D) (hB : 0 ≤ B)
    (f : (Σ _ : ℤ, ℤ) → Config 1 → ℝ) :
    let N := ((n : ℕ) : ℝ)
    let a := U.transverse * N ^ ((2 : ℝ) / 3)
    let cell := fun x s => km4EndpointCell θ a (N * s) x
    let V := cell x s ∪ (cell x s' ∪ cell x' s')
    (∀ i ∈ V, ∀ j ∈ V, eLpNorm (f i - f j) p P ≤ ENNReal.ofReal
      (B * (km4InterpStep θ (vtx i.1 i.2) (vtx j.1 j.2) / N) ^ ((1 : ℝ) / 3))) →
    eLpNorm (km4EndpointMix θ a (N * s) x f - km4EndpointMix θ a (N * s') x' f) p P ≤
      ENNReal.ofReal (48 * B * max 1 (D ^ ((1 : ℝ) / 2)) *
        (|x - x'| ^ ((1 : ℝ) / 2) + |s - s'| ^ ((1 : ℝ) / 3))) := by
  intro N a cell V hn
  let q := N ^ ((1 : ℝ) / 3)
  let K := B * (4 / q)
  have hN : 0 < N := by dsimp [N]; positivity
  have hq : 0 < q := Real.rpow_pos_of_pos hN _
  have ha : 0 < a := mul_pos U.transverse_pos (Real.rpow_pos_of_pos hN _)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have htime := km4_endpoint_mix_time (μ := P) (θ := (θ : ℝ)) (a := a) (s := N * s) (t := N * s')
    (x := x) (f := f) hp hK
  have ht := htime (by
    intro k hk l hl hkl i hi j hj
    have mem (k i : ℤ) (hk : k ∈ km4GridCell (N * s) ∪ km4GridCell (N * s'))
        (hi : i ∈ km4GridCell (a * x + θ * k)) : (⟨k, i⟩ : Σ _ : ℤ, ℤ) ∈ V := by
      rcases Finset.mem_union.mp hk with hk | hk
      · exact Finset.mem_union_left _ (Finset.mem_sigma.mpr ⟨hk, hi⟩)
      · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_sigma.mpr ⟨hk, hi⟩))
    exact (hn ⟨k, i⟩ (mem k i hk hi) ⟨l, j⟩ (mem l j hl hj)).trans
      (ENNReal.ofReal_le_ofReal (by
        dsimp only [K]
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (km4_interp_step_root_le (abs_nonneg _)
          (km4_interp_step_time θ hkl hi hj)) hB)))
  have hx := km4_endpoint_mix_space (μ := P) (θ := (θ : ℝ)) (s := N * s') (x := x) (y := x') (f := f)
    hp hK ha.le (by
      intro k hk i hi j hj
      by_cases he : i = j
      · subst j
        rw [sub_self, eLpNorm_zero]
        exact zero_le
      have mem (i : ℤ) (hi : i ∈ km4GridCell (a * x + θ * k) ∪
          km4GridCell (a * x' + θ * k)) : (⟨k, i⟩ : Σ _ : ℤ, ℤ) ∈ V := by
        apply Finset.mem_union_right
        rcases Finset.mem_union.mp hi with hi | hi
        · exact Finset.mem_union_left _ (Finset.mem_sigma.mpr ⟨hk, hi⟩)
        · exact Finset.mem_union_right _ (Finset.mem_sigma.mpr ⟨hk, hi⟩)
      refine (hn ⟨k, i⟩ (mem i hi) ⟨k, j⟩ (mem j hj)).trans (ENNReal.ofReal_le_ofReal ?_)
      dsimp only [K]
      rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ hB
      refine (km4_interp_step_root_le (Real.rpow_nonneg (abs_nonneg _) _)
        (km4_interp_step_space θ he)).trans_eq ?_
      congr 1
      rw [← Real.rpow_mul (abs_nonneg _)]
      norm_num)
  have ht' : 12 * K * |N * s - N * s'| ^ ((1 : ℝ) / 3) =
      48 * B * |s - s'| ^ ((1 : ℝ) / 3) := by
    rw [← mul_sub, abs_mul, abs_of_pos hN, Real.mul_rpow hN.le (abs_nonneg _)]
    change 12 * (B * (4 / q)) * (q * |s - s'| ^ ((1 : ℝ) / 3)) = _
    field_simp
    ring
  have hx' : 12 * K * a ^ ((1 : ℝ) / 2) ≤ 48 * B * max 1 (D ^ ((1 : ℝ) / 2)) := by
    dsimp only [K, a]
    rw [Real.mul_rpow U.transverse_pos.le (Real.rpow_nonneg hN.le _), ← Real.rpow_mul hN.le,
      show (2 : ℝ) / 3 * (1 / 2) = 1 / 3 by norm_num]
    change 12 * (B * (4 / q)) * (U.transverse ^ ((1 : ℝ) / 2) * q) ≤ _
    have he : 12 * (B * (4 / q)) * (U.transverse ^ ((1 : ℝ) / 2) * q) =
      48 * B * U.transverse ^ ((1 : ℝ) / 2) := by field_simp; ring
    rw [he]
    gcongr
    exact (Real.rpow_le_rpow U.transverse_pos.le hU (by norm_num)).trans (le_max_right _ _)
  rw [ht'] at ht
  have ht₀ : 0 ≤ 48 * B * |s - s'| ^ ((1 : ℝ) / 3) := by positivity
  have hx₀ : 0 ≤ 12 * K * a ^ ((1 : ℝ) / 2) * |x - x'| ^ ((1 : ℝ) / 2) := by positivity
  refine (interp_norm_triangle hp ht₀ hx₀ ht hx).trans (ENNReal.ofReal_le_ofReal ?_)
  have hc : 48 * B ≤ 48 * B * max 1 (D ^ ((1 : ℝ) / 2)) :=
    le_mul_of_one_le_right (by positivity) (le_max_left _ _)
  rw [mul_add]
  exact (add_le_add (mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ |s - s'| ^ ((1 : ℝ) / 3)))
    (mul_le_mul_of_nonneg_right hx' (by positivity : 0 ≤ |x - x'| ^ ((1 : ℝ) / 2)))).trans_eq
    (add_comm _ _)

theorem km4_field_moment_bound
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (g : SmoothSlopeCost) (ζ : ProbeExponent) (σ : Slope → ℝ)
    (hσ : is_sigma P g ζ σ) (hg₂ : ∀ θ : Slope, 0 < slopeCurvature g θ)
    (_hU : UsefulLaw F) (_hP : IsIIDWeights P F)
    (_hg : IsTimeConstant P g.1) :
    let U := fun θ : Slope => latticeUnits g σ θ (hσ.2.1 θ) (hg₂ θ)
    ∃ A : ℝ, 0 < A ∧ ∀ (T δ : ℝ), 0 < δ → δ < T →
      ∀ p : ℝ, 1 ≤ p → ∃ C : ℝ, 0 < C ∧ ∀ R : ℝ, 1 ≤ R →
        ∀ᶠ n : ℕ+ in atTop, ∀ θ : Slope, ∀ z z' : latticeBox R T δ,
          let f := fun w => latticeField n g θ (U θ) w
          let d : ℝ :=
            |z.1.1.1 - z'.1.1.1| ^ ((1 : ℝ) / 2) +
              |z.1.1.2.2.1 - z'.1.1.2.2.1| ^ ((1 : ℝ) / 2) +
              |z.1.1.2.1 - z'.1.1.2.1| ^ ((1 : ℝ) / 3) +
              |z.1.1.2.2.2 - z'.1.1.2.2.2| ^ ((1 : ℝ) / 3)
          (∫⁻ w, ENNReal.ofReal (|f w z| ^ p) ∂P) ≤
            ENNReal.ofReal ((C * (1 + R) ^ 2) ^ p) ∧
          (∫⁻ w, ENNReal.ofReal (|f w z - f w z'| ^ p) ∂P) ≤
            ENNReal.ofReal ((C * (1 + R) ^ A * d) ^ p) := by
  intro U
  obtain ⟨b, D, hb, hD, hunit⟩ := km4_unit_bounds P g ζ σ hσ hg₂
  obtain ⟨A, hA, hmove⟩ := km4_nodal_move F P g ζ σ hσ hg₂ _hU _hP _hg
  refine ⟨A, hA, ?_⟩
  intro T δ hδ hδT p hp
  let T' := T + 1
  let δ' := δ / 2
  have hδ' : 0 < δ' := by dsimp [δ']; positivity
  have hT' : δ' < T' := by dsimp [δ', T']; linarith
  obtain ⟨M, hM, hmove⟩ := hmove T' δ' hδ' hT' p hp
  obtain ⟨B, c, E, β, hB, hc, hE, hβ, hpt⟩ :=
    km4_move_point_tail F P _hU _hP g _hg T' δ' (2 * D) (hδ'.trans hT') hδ' (by positivity)
  obtain ⟨L, hL, hmom⟩ := km4_move_moment_of_tail P (a := 1) (by norm_num) hc hE hβ
    (zero_lt_one.trans_le hp)
  let C := max (4 * L * (B / b)) (48 * M * max 1 (D ^ ((1 : ℝ) / 2)) * (2 : ℝ) ^ A)
  have hC : 0 < C := (by positivity : 0 < 4 * L * (B / b)).trans_le (le_max_left _ _)
  refine ⟨C, hC, ?_⟩
  intro R hR
  let R' := R + 1
  let pNN : ℝ≥0 := ⟨p, zero_le_one.trans hp⟩
  have hpNN : 0 < pNN := NNReal.coe_pos.mp (zero_lt_one.trans_le hp)
  have hp₁ : 1 ≤ (pNN : ℝ≥0∞) := by exact_mod_cast hp
  have hscale : Tendsto (fun n : ℕ+ => ((n : ℕ) : ℝ) ^ ((1 : ℝ) / 3)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : 0 < (1 : ℝ) / 3)).comp
      (tendsto_natCast_atTop_atTop.comp tendsto_PNat_val_atTop_atTop)
  have hNscale : Tendsto (fun n : ℕ+ => ((n : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp tendsto_PNat_val_atTop_atTop
  filter_upwards [hmove R' (by dsimp [R']; linarith), hNscale.eventually (eventually_ge_atTop (4 / δ)),
    hscale.eventually (eventually_ge_atTop (max 1 (max b⁻¹ (4 * (2 * D) * R' / δ'))))]
    with n hnmove hnδ hnq
  intro θ z z'
  let N := ((n : ℕ) : ℝ)
  let q := N ^ ((1 : ℝ) / 3)
  let a := (U θ).transverse * N ^ ((2 : ℝ) / 3)
  let W := M * (1 + R') ^ A
  let cell := fun x s => km4EndpointCell θ a (N * s) x
  let v (i : Σ _ : ℤ, ℤ) := vtx i.1 i.2
  let r (i j : Σ _ : ℤ, ℤ) := fun w => latticeReward n g θ (U θ) w (v i) (v j)
  let mix x s y t := km4EndpointMix θ a (N * s) x (fun i => km4EndpointMix θ a (N * t) y (r i))
  have hN : 0 < N := by dsimp [N]; positivity
  have hq : 0 < q := Real.rpow_pos_of_pos hN _
  have hW : 0 ≤ W := by dsimp [W]; positivity
  obtain ⟨hq₃, hq₂⟩ := km4_move_thirds hN.le
  have hqa : 1 ≤ a := by
    have h₁ : 1 ≤ q := (le_max_left _ _).trans hnq
    have h₂ : b⁻¹ ≤ q := ((le_max_left _ _).trans (le_max_right _ _)).trans hnq
    have h₃ : 1 ≤ b * q := by
      simpa only [one_div, mul_comm b] using (div_le_iff₀ hb).mp (by simpa only [one_div] using h₂)
    change 1 ≤ (U θ).transverse * N ^ ((2 : ℝ) / 3)
    rw [← hq₂]
    exact h₃.trans (mul_le_mul (hunit θ).1
      (by nlinarith only [h₁, sq_nonneg (q - 1)]) hq.le (U θ).transverse_pos.le)
  have hgaps : 2 / N ≤ δ / 2 := by
    have hh := (div_le_iff₀ hδ).mp hnδ
    exact (div_le_iff₀ hN).mpr (by nlinarith only [hh])
  have hbox {x s y t : ℝ} (hx : |x| ≤ R) (hs : |s| ≤ T) (hy : |y| ≤ R) (ht : |t| ≤ T)
      (hg : δ ≤ t - s) {i j} (hi : i ∈ cell x s) (hj : j ∈ cell y t) :
      ∃ h : (v i).1 < (v j).1, latticePairPoint n θ (U θ) (v i) (v j) h ∈ latticeBox R' T' δ' :=
    km4_interp_vertex_box hi hj hx hy hs ht hδ hg hqa hgaps
  have hfield (w : R4up) : (fun ω => latticeField n g θ (U θ) ω w) =
      mix w.1.1 w.1.2.1 w.1.2.2.1 w.1.2.2.2 := km4_interp_field_eq n g θ (U θ) w
  have hm (x s y t : ℝ) : Measurable (mix x s y t) :=
    km4_endpoint_mix_measurable fun i => km4_endpoint_mix_measurable fun j =>
      km4_interp_reward_measurable n g θ (U θ) (v i) (v j)
  have hpoint {i j} {h : (v i).1 < (v j).1}
      (hij : latticePairPoint n θ (U θ) (v i) (v j) h ∈ latticeBox R' T' δ') :
      eLpNorm (r i j) pNN P ≤ ENNReal.ofReal (C * (1 + R) ^ 2) := by
    obtain ⟨hlo, hhi, hy⟩ := km4_move_box_data hij
    change δ' * N ≤ _ at hlo
    change _ ≤ 2 * T' * N at hhi
    rw [← hq₃] at hlo hhi
    have hy' : |transverseOffset θ (v j - v i)| ≤ 2 * D * R' * q ^ 2 := by
      rw [hq₂]
      exact hy.trans (by gcongr; exact (hunit θ).2.1)
    have hlarge : 4 * (2 * D) * R' ≤ δ' * q := by
      have hh := (div_le_iff₀ hδ').mp ((le_max_right _ _).trans ((le_max_right _ _).trans hnq))
      simpa only [mul_comm δ' q] using hh
    have hden : 0 < (U θ).height * q := mul_pos (U θ).height_pos hq
    let J := B / b * (1 + R') ^ 2
    have hJ : 0 < J := by dsimp [J, R']; positivity
    have hr := km4_interp_reward_measurable n g θ (U θ) (v i) (v j)
    have hi := hmom (B := J) hJ (continuous_abs.measurable.comp hr) (fun _ => abs_nonneg _) (by
      intro z hz
      refine (measure_mono ?_).trans (hpt R' q z (by dsimp [R']; linarith) hq hz hlarge θ
        (v i) (v j) hlo hhi hy')
      intro w hw
      change J * z ^ (1 : ℝ) < |r i j w| at hw
      change _ < |km4MoveCost g θ w (v i) (v j)|
      have he : |r i j w| = |km4MoveCost g θ w (v i) (v j)| / ((U θ).height * q) := by
        simp only [r, latticeReward, km4MoveCost, q, N, abs_div, abs_of_pos hden, abs_sub_comm]
      rw [he, Real.rpow_one, lt_div_iff₀ hden] at hw
      have hB' : B ≤ (B / b) * (U θ).height := by
        calc
          B = (B / b) * b := (div_mul_cancel₀ _ hb.ne').symm
          _ ≤ _ := mul_le_mul_of_nonneg_left (hunit θ).2.2.1 (by positivity)
      exact lt_of_le_of_lt (by
        dsimp [J]
        nlinarith only [mul_le_mul_of_nonneg_right hB' (show 0 ≤ (1 + R') ^ 2 * z * q by positivity)]) hw)
    refine ((km4_interp_moment_iff hpNN hr (B := L * J) (by positivity)).mp hi).trans
      (ENNReal.ofReal_le_ofReal ?_)
    have hR' : (1 + R') ^ 2 ≤ 4 * (1 + R) ^ 2 := by dsimp [R']; nlinarith
    have hcc : 4 * L * (B / b) ≤ C := le_max_left _ _
    dsimp only [J]
    nlinarith only [mul_le_mul_of_nonneg_left hR' (show 0 ≤ L * (B / b) by positivity),
      mul_le_mul_of_nonneg_right hcc (sq_nonneg (1 + R))]
  have hstep (u v : Vertex 1) : 0 ≤ W * (km4InterpStep θ u v / N) ^ ((1 : ℝ) / 3) := by
    have hh : 0 ≤ km4InterpStep θ u v := le_trans (by norm_num : 0 ≤ (2 : ℝ)) (le_max_left _ _)
    positivity
  have hstart {i i' j} {h : (v i).1 < (v j).1} {h' : (v i').1 < (v j).1}
      (hi : latticePairPoint n θ (U θ) (v i) (v j) h ∈ latticeBox R' T' δ')
      (hi' : latticePairPoint n θ (U θ) (v i') (v j) h' ∈ latticeBox R' T' δ') :
      eLpNorm (r i j - r i' j) pNN P ≤ ENNReal.ofReal
        (W * (km4InterpStep θ (v i) (v i') / N) ^ ((1 : ℝ) / 3)) := by
    apply (km4_interp_moment_iff hpNN ((km4_interp_reward_measurable _ _ _ _ _ _).sub
      (km4_interp_reward_measurable _ _ _ _ _ _)) (hstep (v i) (v i'))).mp
    exact hnmove θ (v i) (v i') (v j) h h' hi hi'
  have hend {i j j'} {h : (v i).1 < (v j).1} {h' : (v i).1 < (v j').1}
      (hi : latticePairPoint n θ (U θ) (v i) (v j) h ∈ latticeBox R' T' δ')
      (hi' : latticePairPoint n θ (U θ) (v i) (v j') h' ∈ latticeBox R' T' δ') :
      eLpNorm (r i j - r i j') pNN P ≤ ENNReal.ofReal
        (W * (km4InterpStep θ (v j) (v j') / N) ^ ((1 : ℝ) / 3)) := by
    obtain ⟨h₁, h₁b⟩ := km4_interp_reflect_box hi
    obtain ⟨h₂, h₂b⟩ := km4_interp_reflect_box hi'
    change eLpNorm (fun w => r i j w - r i j' w) _ _ ≤ _
    rw [km4_interp_reverse_norm _hP, ← km4_interp_step_reflect θ (v j) (v j')]
    apply (km4_interp_moment_iff hpNN ((km4_interp_reward_measurable _ _ _ _ _ _).sub
      (km4_interp_reward_measurable _ _ _ _ _ _)) (hstep (-v j) (-v j'))).mp
    exact hnmove θ (-v j) (-v j') (-v i) h₁ h₂ h₁b h₂b
  let S := 48 * W * max 1 (D ^ ((1 : ℝ) / 2))
  have hS : 0 ≤ S := by dsimp [S]; positivity
  have hS' : S ≤ C * (1 + R) ^ A := by
    have he : (1 + R') ^ A ≤ (2 * (1 + R)) ^ A :=
      Real.rpow_le_rpow (by dsimp [R']; positivity) (by dsimp [R']; linarith) hA.le
    rw [Real.mul_rpow (by norm_num : 0 ≤ (2 : ℝ)) (by positivity)] at he
    have hcc : 48 * M * max 1 (D ^ ((1 : ℝ) / 2)) * (2 : ℝ) ^ A ≤ C := le_max_right _ _
    dsimp only [S, W]
    nlinarith only [mul_le_mul_of_nonneg_left he (show 0 ≤ 48 * M * max 1 (D ^ ((1 : ℝ) / 2))
      by positivity), mul_le_mul_of_nonneg_right hcc (Real.rpow_nonneg (by positivity : 0 ≤ 1 + R) A)]
  have move {x s x' s' y t : ℝ} (hx : |x| ≤ R) (hs : |s| ≤ T) (hx' : |x'| ≤ R) (hs' : |s'| ≤ T)
      (hy : |y| ≤ R) (ht : |t| ≤ T) (hg : δ ≤ t - s) (hg' : δ ≤ t - s') :
      eLpNorm (mix x s y t - mix x' s' y t) pNN P ≤
        ENNReal.ofReal (S * (|x - x'| ^ ((1 : ℝ) / 2) + |s - s'| ^ ((1 : ℝ) / 3))) := by
    change eLpNorm (km4EndpointMix θ a (N * s) x _ - km4EndpointMix θ a (N * s') x' _) _ _ ≤ _
    rw [km4_endpoint_mix_comm, km4_endpoint_mix_comm (s := N * s'), km4_endpoint_mix_sub]
    apply km4_endpoint_mix_norm hp₁
    intro j hj
    apply interp_endpoint_norm (n := n) hp₁ (hunit θ).2.1 hW
    have box (i) (hi : i ∈ cell x s ∪ (cell x s' ∪ cell x' s')) :=
      (Finset.mem_union.mp hi).elim (hbox hx hs hy ht hg · hj) fun hi =>
        (Finset.mem_union.mp hi).elim (hbox hx hs' hy ht hg' · hj) (hbox hx' hs' hy ht hg' · hj)
    intro i hi i' hi'
    obtain ⟨_, hb₁⟩ := box i hi
    obtain ⟨_, hb₂⟩ := box i' hi'
    exact hstart hb₁ hb₂
  have move' {x s y t y' t' : ℝ} (hx : |x| ≤ R) (hs : |s| ≤ T) (hy : |y| ≤ R) (ht : |t| ≤ T)
      (hy' : |y'| ≤ R) (ht' : |t'| ≤ T) (hg : δ ≤ t - s) (hg' : δ ≤ t' - s) :
      eLpNorm (mix x s y t - mix x s y' t') pNN P ≤
        ENNReal.ofReal (S * (|y - y'| ^ ((1 : ℝ) / 2) + |t - t'| ^ ((1 : ℝ) / 3))) := by
    change eLpNorm (km4EndpointMix θ a (N * s) x _ - km4EndpointMix θ a (N * s) x _) _ _ ≤ _
    rw [km4_endpoint_mix_sub]
    apply km4_endpoint_mix_norm hp₁
    intro i hi
    apply interp_endpoint_norm (n := n) hp₁ (hunit θ).2.1 hW
    have box (j) (hj : j ∈ cell y t ∪ (cell y t' ∪ cell y' t')) :=
      (Finset.mem_union.mp hj).elim (hbox hx hs hy ht hg hi) fun hj =>
        (Finset.mem_union.mp hj).elim (hbox hx hs hy ht' hg' hi) (hbox hx hs hy' ht' hg' hi)
    intro j hj j' hj'
    obtain ⟨_, hb₁⟩ := box j hj
    obtain ⟨_, hb₂⟩ := box j' hj'
    exact hend hb₁ hb₂
  intro f d
  obtain ⟨hx, hy, hs, ht, hg⟩ := z.property
  obtain ⟨hx', hy', hs', ht', hg'⟩ := z'.property
  have ez := hfield z.val
  have ez' := hfield z'.val
  have ee : (fun w => f w z - f w z') =
      mix z.1.1.1 z.1.1.2.1 z.1.1.2.2.1 z.1.1.2.2.2 - mix z'.1.1.1 z'.1.1.2.1 z'.1.1.2.2.1 z'.1.1.2.2.2 := by
    exact congrArg₂ (· - ·) ez ez'
  constructor
  · have hmz : Measurable (fun w => f w z) := ez.symm ▸ hm _ _ _ _
    apply (km4_interp_moment_iff hpNN hmz (by positivity)).mpr
    apply km4_interp_field_norm n g θ (U θ) z.val hp₁
    intro i hi j hj
    obtain ⟨_, hb₁⟩ := hbox hx hs hy ht hg hi hj
    exact hpoint hb₁
  · simp_rw [congrFun ee]
    apply (km4_interp_moment_iff hpNN ((hm _ _ _ _).sub (hm _ _ _ _)) (by dsimp [d]; positivity)).mpr
    have incr (x s y t x' s' y' t' : ℝ)
        (hx : |x| ≤ R) (hy : |y| ≤ R) (hs : |s| ≤ T) (ht : |t| ≤ T) (hg : δ ≤ t - s)
        (hx' : |x'| ≤ R) (hy' : |y'| ≤ R) (hs' : |s'| ≤ T) (ht' : |t'| ≤ T) (hg' : δ ≤ t' - s')
        (hle : s ≤ s') :
        eLpNorm (mix x s y t - mix x' s' y' t') pNN P ≤ ENNReal.ofReal
          (S * (|x - x'| ^ ((1 : ℝ) / 2) + |y - y'| ^ ((1 : ℝ) / 2) +
            |s - s'| ^ ((1 : ℝ) / 3) + |t - t'| ^ ((1 : ℝ) / 3))) := by
      have hgap : δ ≤ t' - s := by linarith
      have h₁ := move' hx hs hy ht hy' ht' hg hgap
      have h₂ := move hx hs hx' hs' hy' ht' hgap hg'
      exact (interp_norm_triangle hp₁ (by positivity) (by positivity) h₁ h₂).trans_eq
        (congrArg ENNReal.ofReal (by ring))
    have hmain : eLpNorm (mix z.1.1.1 z.1.1.2.1 z.1.1.2.2.1 z.1.1.2.2.2 -
        mix z'.1.1.1 z'.1.1.2.1 z'.1.1.2.2.1 z'.1.1.2.2.2) pNN P ≤ ENNReal.ofReal (S * d) := by
      rcases le_total z.1.1.2.1 z'.1.1.2.1 with hle | hle
      · exact incr _ _ _ _ _ _ _ _ hx hy hs ht hg hx' hy' hs' ht' hg' hle
      · rw [eLpNorm_sub_comm]
        simpa only [d, abs_sub_comm z'.1.1.1, abs_sub_comm z'.1.1.2.2.1, abs_sub_comm z'.1.1.2.1,
          abs_sub_comm z'.1.1.2.2.2] using incr _ _ _ _ _ _ _ _ hx' hy' hs' ht' hg' hx hy hs ht hg hle
    exact hmain.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hS' (by dsimp [d]; positivity)))

end FPPFluctuations.Landscape.Lattice
