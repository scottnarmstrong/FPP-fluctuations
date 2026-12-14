module

public import FPPFluctuations.Landscape.Main.Lattice.Cut.Profile
public import FPPFluctuations.Landscape.Main.Lattice.Strip.Reward
public import FPPFluctuations.Frozen.Landscape.Defs.SlopeTilt
public import FPPFluctuations.Curvature.Found.Useful.Defs
public import CurvatureVariance.Statements.Weights.IsIIDWeights
import FPPFluctuations.Landscape.Main.Lattice.Cut.Finiteness
import FPPFluctuations.Landscape.Main.Lattice.Point.Finiteness
import FPPFluctuations.Lattice.CorChart.PassageTime
import CurvatureVariance.Infra.FPP.Model

/-! The exact normalized one-cut identity of landscape.tex, lines 1025–1044. -/

public section

namespace FPPFluctuations.Landscape.Lattice

open MeasureTheory ProbabilityTheory Filter Set CurvatureVariance FPPLattice FPPCurvature
open scoped ENNReal NNReal Topology

private theorem join_raw_glb (w : Config 1) (r N : ℕ+) (q : ℝ) (i : ℤ)
    (hr : 2 ≤ (r : ℕ)) (hV : w ∈ km4OneCutLocus r N q i)
    (w' : flatProfileLocus N q)
    (hw' : w'.1 = CurvatureVariance.Infra.FPP.translate (vtx (r : ℕ) 0) w) :
    IsGLB (range fun k : ℤ => (stripTime 0 (r : ℕ) w (vtx 0 i) (vtx (r : ℕ) k)).toReal
      - q * ((k : ℝ) - i) + flatProfilePath N q w' k) (oneCutProfile r N q i w).toReal := by
  let D (k : ℤ) := stripTime 0 (r : ℕ) w (vtx 0 i) (vtx (r : ℕ) k)
  let f (k : ℤ) := (D k).toReal - q * ((k : ℝ) - i) + flatProfilePath N q w' k
  have hD (k : ℤ) : D k ≠ ⊤ := by
    apply (km4_strip_time_finite w (vtx 0 i) (vtx (r : ℕ) k) ?_).ne
    change (0 : ℤ) + 2 ≤ ((r : ℕ) : ℤ)
    exact_mod_cast hr
  have hk (k : ℤ) : ∃ t : ℤ,
      (f k : EReal) = tiltedStripCost r q i k w + tiltedStripCost N q k t w'.1 ∧
      ∀ j : ℤ, (f k : EReal) ≤ tiltedStripCost r q i k w + tiltedStripCost N q k j w'.1 := by
    obtain ⟨t, _, c, _, _, ht, hmin⟩ := w'.2 k
    have hc : (flatProfilePath N q w' k : EReal) = (c : EReal) := by
      change (linInterp (fun j => tiltedStripProfile N q j ⟨w'.1, w'.2 j⟩) k : EReal) = _
      rw [linInterp_intCast, km4_tiltedStripProfile_eq_corLinearExit,
        ← km4_iInf_tiltedStripCost_eq_corLinearExit]
      exact le_antisymm ((iInf_le _ t).trans_eq ht) (le_iInf hmin)
    have hfirst : ((↑(D k).toReal - q * ((k : ℝ) - i) : ℝ) : EReal) =
        tiltedStripCost r q i k w := by
      rw [EReal.coe_sub, EReal.coe_ennreal_toReal (hD k)]
      simp only [D, tiltedStripCost, stripCost, corVtx, zero_mul, sub_zero, corTime_zero_chart]
    have heq : (f k : EReal) = tiltedStripCost r q i k w + tiltedStripCost N q k t w'.1 := by
      dsimp only [f]
      rw [EReal.coe_add, hfirst, hc, ht]
    exact ⟨t, heq, fun j => heq.trans_le (add_le_add_right (ht.trans_le (hmin j)) _)⟩
  have hraw : ∀ z : ℝ, z ≤ (oneCutProfile r N q i w).toReal ↔ ∀ k, z ≤ f k := by
    intro z
    obtain ⟨v, hv⟩ := hV.1
    rw [hv, EReal.toReal_coe, ← EReal.coe_le_coe_iff, ← hv, oneCutProfile, ← hw']
    constructor
    · intro hz k
      obtain ⟨t, ht, _⟩ := hk k
      exact EReal.coe_le_coe_iff.mp
        (((hz.trans (iInf_le _ k)).trans (iInf_le _ t)).trans_eq ht.symm)
    · intro hz
      refine le_iInf fun k => le_iInf fun j => ?_
      obtain ⟨_, _, hmin⟩ := hk k
      exact (EReal.coe_le_coe_iff.mpr (hz k)).trans (hmin j)
  refine ⟨?_, ?_⟩
  · rintro _ ⟨k, rfl⟩
    exact (hraw _).mp le_rfl k
  · intro z hz
    exact (hraw z).mpr fun k => hz (mem_range_self k)

/-- The real one-cut minimum scales to the reward variational formula. -/
theorem km4_scaled_join
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (_hU : UsefulLaw F) (_hP : IsIIDWeights P F)
    (g : SmoothSlopeCost) (_hg : IsTimeConstant P g.1) (n : ℕ+) (θ : Slope)
    (U : LatticeUnits) (r N : ℕ+) (hr : 2 ≤ (r : ℕ)) (i j₀ : ℤ) (d : ℝ) :
    let a := U.transverse * ((n : ℕ) : ℝ) ^ ((2 : ℝ) / 3)
    let b := U.height * ((n : ℕ) : ℝ) ^ ((1 : ℝ) / 3)
    let q := slopeTilt g θ - d * b / a
    (∃ v : ℝ, |v| ≤ 5 / 4 ∧ q = deriv (slopeCost g.1) v) →
    ∀ᵐ w ∂P,
      let w' := CurvatureVariance.Infra.FPP.translate (vtx (r : ℕ) 0) w
      ∃ (h₀ : w' ∈ flatProfileLocus N q) (_hV : w ∈ km4OneCutLocus r N q i),
      let F₀ := flatProfilePath N q ⟨w', h₀⟩
      let V := ((oneCutProfile r N q i w).toReal - F₀ j₀ - (r : ℕ) *
        (slopeCost g.1 θ - q * θ)) / b
      let x := (i : ℝ) / a
      let y := fun k : ℤ => ((k : ℝ) - (θ : ℝ) * (r : ℕ)) / a
      IsGLB (range fun k : ℤ => (F₀ k - F₀ j₀) / b + d * (y k - x) -
        stripReward n g θ U w (vtx 0 i) (vtx (r : ℕ) k)
          (by
            change (0 : ℤ) + 2 ≤ ((r : ℕ) : ℤ)
            exact_mod_cast hr)) V := by
  let a := U.transverse * ((n : ℕ) : ℝ) ^ ((2 : ℝ) / 3)
  let b := U.height * ((n : ℕ) : ℝ) ^ ((1 : ℝ) / 3)
  let q := slopeTilt g θ - d * b / a
  change (∃ v : ℝ, |v| ≤ 5 / 4 ∧ q = deriv (slopeCost g.1) v) → _
  rintro ⟨v, hv, hq⟩
  let T := CurvatureVariance.Infra.FPP.translate (vtx (r : ℕ) 0)
  have hT : MeasurePreserving T P P :=
    CurvatureVariance.Infra.FPP.IsIIDWeights.measurePreserving_translate _hP _
  have hflat : ∀ᵐ w ∂P, T w ∈ flatProfileLocus N q := by
    rw [hq]
    exact hT.quasiMeasurePreserving.ae (km4_flat_profile_domain F P _hU _hP g _hg v hv N).2.1
  have hcut : ∀ᵐ w ∂P, w ∈ km4OneCutLocus r N q i := by
    rw [hq]
    exact (km4_one_cut_profile_real F P _hU _hP g _hg v hv r N i).2
  filter_upwards [hflat, hcut] with w h₀ hV
  refine ⟨h₀, hV, ?_⟩
  let F₀ := flatProfilePath N q ⟨T w, h₀⟩
  let c := F₀ j₀ + (r : ℕ) * (slopeCost g.1 θ - q * θ)
  let f (k : ℤ) := (stripTime 0 (r : ℕ) w (vtx 0 i) (vtx (r : ℕ) k)).toReal -
    q * ((k : ℝ) - i) + F₀ k
  have ha : 0 < a := mul_pos U.transverse_pos (Real.rpow_pos_of_pos (by positivity) _)
  have hb : 0 < b := mul_pos U.height_pos (Real.rpow_pos_of_pos (by positivity) _)
  have hrew (k : ℤ) (hk : (vtx 0 i).1 + 2 ≤ (vtx (r : ℕ) k).1) :
      (F₀ k - F₀ j₀) / b + d * (((k : ℝ) - (θ : ℝ) * (r : ℕ)) / a - (i : ℝ) / a) -
        stripReward n g θ U w (vtx 0 i) (vtx (r : ℕ) k) hk = (f k - c) / b := by
    have ht : tangentCost g θ (vtx (r : ℕ) k - vtx 0 i) =
        slopeCost g.1 θ * (r : ℕ) + slopeTilt g θ *
          ((k : ℝ) - i - (θ : ℝ) * (r : ℕ)) := by
      unfold tangentCost
      change _ * (((r : ℕ) : ℤ) - 0 : ℤ) + _ *
        ((((k - i : ℤ) : ℝ)) - _ * (((r : ℕ) : ℤ) - 0 : ℤ)) = _
      simp only [sub_zero, Int.cast_natCast, Int.cast_sub]
    unfold stripReward
    rw [ht]
    change (F₀ k - F₀ j₀) / b + d * (((k : ℝ) - (θ : ℝ) * (r : ℕ)) / a - (i : ℝ) / a) -
      (_ - (stripTime 0 (r : ℕ) w (vtx 0 i) (vtx (r : ℕ) k)).toReal) / b = _
    dsimp only [f, c, q]
    field_simp [ha.ne', hb.ne']
    ring
  change IsGLB (range fun k : ℤ => (F₀ k - F₀ j₀) / b +
    d * (((k : ℝ) - (θ : ℝ) * (r : ℕ)) / a - (i : ℝ) / a) -
      stripReward n g θ U w (vtx 0 i) (vtx (r : ℕ) k) _) _
  simp_rw [hrew]
  have hraw : IsGLB (range f) (oneCutProfile r N q i w).toReal :=
    join_raw_glb w r N q i hr hV ⟨T w, h₀⟩ rfl
  change IsGLB (range fun k => (f k - c) / b)
    (((oneCutProfile r N q i w).toReal - F₀ j₀ -
      (r : ℕ) * (slopeCost g.1 θ - q * θ)) / b)
  rw [sub_sub]
  refine ⟨?_, ?_⟩
  · rintro _ ⟨k, rfl⟩
    exact div_le_div_of_nonneg_right (sub_le_sub_right (hraw.1 (mem_range_self k)) _) hb.le
  · intro z hz
    apply (le_div_iff₀ hb).mpr
    apply le_sub_iff_add_le.mpr
    apply hraw.2
    rintro _ ⟨k, rfl⟩
    exact le_sub_iff_add_le.mp ((le_div_iff₀ hb).mp (hz (mem_range_self k)))

end FPPFluctuations.Landscape.Lattice
