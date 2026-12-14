module

public import FPPFluctuations.Curvature.Found.Useful.Defs
public import FPPFluctuations.Frozen.Landscape.Defs.TangentCost
public import FPPFluctuations.Landscape.Main.Lattice.Chart.Coordinates
public import FPPFluctuations.Lattice.Strip.Defs
public import CurvatureVariance.Statements.Lattice.PassageTime
public import CurvatureVariance.Statements.TimeConstant.IsTimeConstant
public import CurvatureVariance.Statements.Weights.IsIIDWeights
import FPPFluctuations.Curvature.Profile.Cost.Finw08
import FPPFluctuations.Curvature.Profile.Scale.Finw08
import FPPFluctuations.Landscape.Main.Lattice.Chart.Scales
import FPPFluctuations.Landscape.Main.Lattice.Point.Finiteness
import FPPFluctuations.Landscape.Main.Lattice.Window.Reference
import FPPFluctuations.Lattice.Strip.PassageTime

/-! The simultaneous free and strip cost window in landscape.tex, ls:806–812. -/

public section

namespace FPPFluctuations.Landscape.Lattice

open MeasureTheory ProbabilityTheory Filter Set CurvatureVariance FPPLattice FPPCurvature
open scoped ENNReal NNReal Topology

/-- A single stretched-exponential random variable controls both costs throughout the window. -/
theorem km4_cost_window
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (_hU : UsefulLaw F) (_hP : IsIIDWeights P F)
    (g : SmoothSlopeCost) (_hg : IsTimeConstant P g.1) :
    ∃ u₀ c C β : ℝ, 0 < u₀ ∧ 0 < c ∧ 0 < C ∧ 0 < β ∧
      ∀ (θ : Slope) (s a h : ℝ), 2 ≤ s →
        ∃ Z : Config 1 → ℝ, Measurable Z ∧ (∀ w, 1 ≤ Z w) ∧
          (∀ z : ℝ, 1 ≤ z → P {w | z < Z w} ≤ ENNReal.ofReal (C * Real.exp (-(c * z ^ β)))) ∧
          ∀ᵐ w ∂P, ∀ u v : Vertex 1, a ≤ (u.1 : ℝ) → (v.1 : ℝ) ≤ a + 8 * s →
            s ≤ ((v - u).1 : ℝ) → ((v - u).1 : ℝ) ≤ 4 * s →
            |transverseOffset θ (v - u)| ≤ u₀ * ((v - u).1 : ℝ) →
            stripTime u.1 v.1 w u v < ⊤ ∧
            let E := tangentCost g θ (v - u)
            let Y := fun x => |transverseOffset θ x - h|
            |(passageTime w u v : ℝ) - E| + |(stripTime u.1 v.1 w u v).toReal - E| ≤
              C * (transverseOffset θ (v - u)) ^ 2 / s +
              C * s ^ ((1 : ℝ) / 3) *
                (Z w + Real.log (2 + (Y u + Y v) / s ^ ((2 : ℝ) / 3))) ^ C := by
  obtain ⟨uₛ, huₛ, hwindow⟩ := profile_cost_window_of_useful F _hU P _hP g.1 _hg
  obtain ⟨c, k, β, hc, hk, hβ, hwindow⟩ := hwindow (1 / 2) (by norm_num)
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hprofile⟩ :=
    profileE_profileK_bounds_of_useful F _hU P _hP g.1 _hg
  obtain ⟨_, hchart⟩ := km4_chart_bounds F P _hU _hP g.1 _hg
  obtain ⟨b, B, hb, hB, hchart⟩ := hchart 2 (by norm_num)
  let m := max 1 b⁻¹
  have hm : 1 ≤ m := le_max_left _ _
  let M := k * (1 + Real.log m) ^ k * B
  let C := max k (max (3 * (B / 2)) (2 * M))
  have hkC : k ≤ C := le_max_left _ _
  have hKC : 3 * (B / 2) ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hMC : 2 * M ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨min uₛ 1, c, C, β, lt_min huₛ one_pos, hc, hk.trans_le hkC, hβ, ?_⟩
  intro θ s a h hs
  have hs₁ : 1 ≤ s := by linarith only [hs]
  have hs₀ : 0 < s := by linarith only [hs]
  have hθ : |(θ : ℝ)| ≤ 1 := abs_le.mpr θ.property
  have ht : |(θ : ℝ)| ≤ 5 / 4 := by linarith only [hθ]
  obtain ⟨Z, hmeas, hZ, htail, hcost⟩ := hwindow θ ht s hs a h
  refine ⟨Z, hmeas, hZ, ?_, ?_⟩
  · intro z hz
    exact (htail z hz).trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right hkC (Real.exp_pos _).le))
  filter_upwards [hcost] with w hw
  intro u v hau hva hsl hlu hy
  let l := ((v - u).1 : ℝ)
  let y := transverseOffset θ (v - u)
  let q := |transverseOffset θ u - h| + |transverseOffset θ v - h|
  let d := s ^ ((2 : ℝ) / 3)
  let S := s ^ ((1 : ℝ) / 3)
  let A := k * (Z w + Real.log (profileH g.1 θ h s u v)) ^ k * scaleR g.1 s θ
  let E := tangentCost g θ (v - u)
  have hl : 0 < l := hs₀.trans_le hsl
  have hgap : u.1 + 2 ≤ v.1 := by
    have hgap' : (2 : ℝ) ≤ ((v.1 - u.1 : ℤ) : ℝ) := hs.trans hsl
    have hgapInt : (2 : ℤ) ≤ v.1 - u.1 := by exact_mod_cast hgap'
    omega
  have hfin := km4_strip_time_finite w u v hgap
  have hTD : (passageTime w u v : ℝ) ≤ (stripTime u.1 v.1 w u v).toReal :=
    ENNReal.toReal_mono hfin.ne (passageTime_le_stripTime _ _ _ _ _)
  have hyₛ : |y| ≤ uₛ * l := hy.trans
    (mul_le_mul_of_nonneg_right (min_le_left _ _) hl.le)
  have hy₁ : |y| ≤ l := hy.trans
    (by simpa only [one_mul] using mul_le_mul_of_nonneg_right (min_le_right uₛ 1) hl.le)
  obtain ⟨hbelow, habove⟩ := hw u v hau hva hsl hlu
  rw [km4_window_lineOffset_eq, sub_zero, km4_window_tangentLine_eq] at hbelow habove
  have hl₁ : 1 ≤ l := hs₁.trans hsl
  have hK := ((hprofile θ ht l hl₁).2 y).1
  have hcurv : ∀ x : ℝ, |x| ≤ 2 → iteratedDeriv 2 (slopeCost g.1) x ≤ B :=
    fun x hx => (hchart x hx).2.1
  have hKupper := km4_window_profileK_le g hB.le hcurv hθ hs₀ hsl hy₁
  have habs : |(passageTime w u v : ℝ) - E| + |(stripTime u.1 v.1 w u v).toReal - E| ≤
      3 * profileK g.1 θ l y + 2 * A :=
    km4_window_abs_add_le hTD hK hbelow (habove hyₛ).1
  obtain ⟨hRlo, hRhi, hWlo, _⟩ := (hchart θ (by linarith only [hθ])).2.2 s hs₁
  have hd : 0 < d := Real.rpow_pos_of_pos hs₀ _
  have hS : 0 < S := Real.rpow_pos_of_pos hs₀ _
  have hW : 0 < scaleW g.1 s θ := (mul_pos hb hd).trans_le hWlo
  have hR : 0 ≤ scaleR g.1 s θ := (mul_pos hb hS).le.trans hRlo
  have hwidth : d ≤ m * scaleW g.1 s θ := calc
    d = b⁻¹ * (b * d) := by field_simp
    _ ≤ b⁻¹ * scaleW g.1 s θ := mul_le_mul_of_nonneg_left hWlo (inv_nonneg.mpr hb.le)
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) hW.le
  have hq : 0 ≤ q := add_nonneg (abs_nonneg _) (abs_nonneg _)
  have herr : A ≤ M * S * (Z w + Real.log (2 + q / d)) ^ k := by
    dsimp only [A]
    rw [profileH, km4_window_lineOffset_eq, km4_window_lineOffset_eq]
    exact km4_window_error_le hk hm hq hW hR (hZ w) hd hwidth hRhi
  have hlog : 0 ≤ Real.log (2 + q / d) :=
    Real.log_nonneg (by linarith only [div_nonneg hq hd.le])
  have hbase : 1 ≤ Z w + Real.log (2 + q / d) := le_add_of_le_of_nonneg (hZ w) hlog
  refine ⟨hfin, ?_⟩
  change _ ≤ C * y ^ 2 / s + C * S * (Z w + Real.log (2 + q / d)) ^ C
  have hquad : 3 * profileK g.1 θ l y ≤ C * y ^ 2 / s := calc
    _ ≤ 3 * (B / 2 * y ^ 2 / s) := mul_le_mul_of_nonneg_left hKupper (by norm_num)
    _ = (3 * (B / 2)) * y ^ 2 / s := by ring
    _ ≤ _ := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hKC (sq_nonneg y)) hs₀.le
  have hnoise : 2 * A ≤ C * S * (Z w + Real.log (2 + q / d)) ^ C := calc
    _ ≤ 2 * (M * S * (Z w + Real.log (2 + q / d)) ^ k) :=
      mul_le_mul_of_nonneg_left herr (by norm_num)
    _ = (2 * M) * S * (Z w + Real.log (2 + q / d)) ^ k := by ring
    _ ≤ C * S * (Z w + Real.log (2 + q / d)) ^ k :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hMC hS.le)
        (Real.rpow_nonneg (by linarith only [hbase]) _)
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hbase hkC)
      (mul_nonneg (hk.trans_le hkC).le hS.le)
  exact habs.trans (add_le_add hquad hnoise)

end FPPFluctuations.Landscape.Lattice
