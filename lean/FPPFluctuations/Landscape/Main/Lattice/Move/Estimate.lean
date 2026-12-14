module

public import FPPFluctuations.Frozen.Landscape.Defs.IsSigma
public import FPPFluctuations.Frozen.Landscape.Defs.LatticeReward
public import FPPFluctuations.Frozen.Landscape.Defs.LatticeUnitsFormula
public import FPPFluctuations.Landscape.Main.Lattice.Nodal.Coordinates
public import FPPFluctuations.Landscape.Main.Lattice.Units.Box
public import FPPFluctuations.Landscape.Main.Lattice.Hits.Free
import FPPFluctuations.Landscape.Main.Lattice.Move.ShortPaths
import FPPFluctuations.Landscape.Main.Lattice.Units.Bounds
import FPPFluctuations.Landscape.Main.Lattice.Window.Estimate
import Mathlib.MeasureTheory.OuterMeasure.Basic

/-! The moment estimate for moving a departure site, ls:908–924. -/

public section

namespace FPPFluctuations.Landscape.Lattice

open MeasureTheory ProbabilityTheory Filter Set CurvatureVariance FPPLattice FPPCurvature
open scoped ENNReal NNReal Topology

private theorem move_increment_tail (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hU : UsefulLaw F)
    (hP : IsIIDWeights P F) (g : SmoothSlopeCost) (hg : IsTimeConstant P g.1) :
    ∃ A : ℝ, 0 < A ∧ ∀ T δ D : ℝ, 0 < T → 0 < δ → 0 < D →
    ∃ B c C β : ℝ, 0 < B ∧ 0 < c ∧ 0 < C ∧ 0 < β ∧
    ∀ (R q z : ℝ), 1 ≤ R → 0 < q → 1 ≤ z → 4 * D * R ≤ δ * q →
    ∀ (θ : Slope) (u u' v : Vertex 1) (l : ℕ), 2 ≤ l →
      |((u - u').1 : ℝ)| ≤ l → |transverseOffset θ (u - u')| ≤ (l : ℝ) ^ ((2 : ℝ) / 3) →
      (∀ a : Vertex 1, a = u ∨ a = u' → δ * q ^ 3 ≤ ((v - a).1 : ℝ) ∧
        ((v - a).1 : ℝ) ≤ 2 * T * q ^ 3 ∧ |transverseOffset θ (v - a)| ≤ D * R * q ^ 2) →
      P {w | B * ((1 + R) * z) ^ A * (l : ℝ) ^ ((1 : ℝ) / 3) <
        |km4MoveCost g θ w u v - km4MoveCost g θ w u' v|} ≤
        ENNReal.ofReal (C * Real.exp (-(c * z ^ β))) := by
  obtain ⟨ε, cw, Cw, βw, hε, hcw, hCw, hβw, hwindow⟩ := km4_cost_window F P hU hP g hg
  obtain ⟨ch, Ch, βh, hch, hCh, hβh, hhit⟩ := km4_geodesic_hit F P hU hP g.1 hg
  obtain ⟨Bs, Cs, cs, hBs, hCs, hcs, hshort⟩ := km4_move_short_tail F P hU hP g
  let A := max 6 Cw
  have hA : 6 ≤ A := le_max_left _ _
  refine ⟨A, by linarith only [hA], ?_⟩
  intro T δ D hT hδ hD
  obtain ⟨Bp, cp, Cp, βp, hBp, hcp, hCp, hβp, hpoint⟩ :=
    km4_move_point_tail F P hU hP g hg T δ D hT hδ hD
  let c := min cp (min ch (min cs cw))
  let β := min βp (min βh (min 1 βw))
  let C := max (Cp + Cp + 0) (max (Ch + Ch + Cw) Cs)
  let S := (2 * T) ^ ((1 : ℝ) / 3)
  let K := 4 + 3 * (D / δ) * S
  let J := (K / ε) ^ 3
  let B := max (2 * Bp * (4 / δ) ^ ((1 : ℝ) / 3))
    (max (Bs * J * (1 + J)) (2 * Cw * (K ^ 2 + (2 + 2 * K) ^ Cw)))
  have hc : 0 < c := lt_min hcp (lt_min hch (lt_min hcs hcw))
  have hβ : 0 < β := lt_min hβp (lt_min hβh (lt_min one_pos hβw))
  have hS : 0 < S := by dsimp [S]; positivity
  have hK : 1 ≤ K := by dsimp [K]; nlinarith only [show 0 ≤ 3 * (D / δ) * S by positivity]
  have hK0 : 0 < K := zero_lt_one.trans_le hK
  have hJ : 0 < J := by dsimp [J]; positivity
  refine ⟨B, c, C, β, (by positivity : 0 < 2 * Bp * (4 / δ) ^ ((1 : ℝ) / 3)).trans_le
    (le_max_left _ _), hc, (by positivity : 0 < Cp + Cp + 0).trans_le (le_max_left _ _), hβ, ?_⟩
  intro R q z hR hq hz hlarge θ u u' v l hl hlong htrans hdata
  let r := (1 + R) * z
  let L := (l : ℝ) ^ ((1 : ℝ) / 3)
  let W := (l : ℝ) ^ ((2 : ℝ) / 3)
  have hl₂ : (2 : ℝ) ≤ l := by exact_mod_cast hl
  have hL : 1 ≤ L := Real.one_le_rpow (by linarith only [hl₂]) (by norm_num)
  have hr : 1 ≤ r := by dsimp [r]; nlinarith only [hz, hR, mul_nonneg (by linarith : 0 ≤ R) (by linarith : 0 ≤ z - 1)]
  have hzr : z ≤ r := le_mul_of_one_le_left (by positivity) (by linarith)
  have ⟨hL3, hL2⟩ : L ^ 3 = l ∧ L ^ 2 = W := km4_move_thirds (Nat.cast_nonneg l)
  change L ^ 3 = l at hL3
  change L ^ 2 = W at hL2
  let a := min u.1 u'.1
  by_cases hnear : (v.1 : ℝ) - a ≤ 4 * l
  · have hqL : q ≤ (4 / δ) ^ ((1 : ℝ) / 3) * L := by
      have hh := (hdata u (Or.inl rfl)).1
      change δ * q ^ 3 ≤ ((v.1 - u.1 : ℤ) : ℝ) at hh
      push_cast at hh
      have hau : (a : ℝ) ≤ u.1 := by exact_mod_cast min_le_left u.1 u'.1
      have h := Real.rpow_le_rpow (by positivity : 0 ≤ q ^ 3)
        ((le_div_iff₀ hδ).mpr (show q ^ 3 * δ ≤ 4 * l by linarith only [hh, hau, hnear]))
        (by norm_num : 0 ≤ (1 : ℝ) / 3)
      rw [← Real.rpow_natCast_mul hq.le] at h
      norm_num at h
      simpa only [Real.rpow_one,
        show 4 * (l : ℝ) / δ = (4 / δ) * l by ring,
        Real.mul_rpow (by positivity : 0 ≤ 4 / δ) (Nat.cast_nonneg l)] using h
    let E (a : Vertex 1) := {w | Bp * (1 + R) ^ 2 * z * q < |km4MoveCost g θ w a v|}
    have hE (a : Vertex 1) (ha : a = u ∨ a = u') :
        P (E a) ≤ ENNReal.ofReal (Cp * Real.exp (-(c * z ^ β))) := by
      obtain ⟨hlo, hhi, hy⟩ := hdata a ha
      exact (hpoint R q z hR hq hz hlarge θ a v hlo hhi hy).trans (ENNReal.ofReal_le_ofReal
        (km4_move_weaken_tail hCp.le hc.le (min_le_left _ _) (min_le_left _ _) hz))
    have ht : 2 * Bp * (1 + R) ^ 2 * z * q ≤ B * r ^ A * L := by
      have hr2 : (1 + R) ^ 2 * z ≤ r ^ A := calc
        _ ≤ r ^ (2 : ℕ) := by
          have hh := mul_nonneg (sq_nonneg (1 + R))
            (mul_nonneg (show 0 ≤ z by positivity) (show 0 ≤ z - 1 by linarith))
          dsimp [r]
          nlinarith only [hh]
        _ ≤ _ := by rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le hr (show (2 : ℝ) ≤ A by linarith only [hA])
      have hB' : 2 * Bp * (4 / δ) ^ ((1 : ℝ) / 3) ≤ B := le_max_left _ _
      have hh := mul_le_mul hr2 hqL hq.le (Real.rpow_nonneg (by positivity : 0 ≤ r) _)
      nlinarith only [mul_le_mul_of_nonneg_left hh (show 0 ≤ 2 * Bp by positivity),
        mul_le_mul_of_nonneg_right hB' (show 0 ≤ r ^ A * L by positivity)]
    refine (measure_mono (t := E u ∪ E u' ∪ ∅) ?_).trans
      ((km4_move_measure_union_three P (Real.exp_nonneg _) hCp.le hCp.le (by norm_num : (0 : ℝ) ≤ 0) (hE u (Or.inl rfl)) (hE u' (Or.inr rfl))
        (by simp : P ∅ ≤ ENNReal.ofReal (0 * Real.exp (-(c * z ^ β))))).trans ?_)
    · intro w hw
      by_contra hn
      simp only [union_empty, mem_union, E, mem_ofPred_eq, not_or, not_lt] at hn
      have hh := abs_sub (km4MoveCost g θ w u v) (km4MoveCost g θ w u' v)
      change B * r ^ A * L < _ at hw
      linarith only [hn.1, hn.2, ht, hw, hh]
    · exact ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_nonneg _))
  by_cases hsmall : K * r * W ≤ ε * l
  swap
  · have hJr : (l : ℝ) ≤ J * r ^ 3 := by
      have hW : 0 < W := by dsimp [W]; positivity
      have hh : L ≤ K * r / ε := by
        apply (le_div_iff₀ hε).mpr
        apply le_of_lt
        apply lt_of_mul_lt_mul_right _ hW.le
        calc
          L * ε * W = ε * (L * W) := by ring
          _ = ε * l := by congr 1; rw [← hL2, ← hL3]; ring
          _ < _ := lt_of_not_ge hsmall
      have hp := pow_le_pow_left₀ (show 0 ≤ L by positivity) hh 3
      rw [hL3, show K * r / ε = (K / ε) * r by ring, mul_pow] at hp
      exact hp
    have hz3 : z ≤ r ^ 3 := hzr.trans (by
      have hh := Real.rpow_le_rpow_of_exponent_le hr (show (1 : ℝ) ≤ (3 : ℕ) by norm_num)
      simpa only [Real.rpow_natCast, Real.rpow_one] using hh)
    have hth : Bs * (l : ℝ) * (z + l) ≤ B * r ^ A * L := by
      have hh := mul_le_mul hJr (add_le_add hz3 hJr) (by positivity : 0 ≤ z + (l : ℝ))
        (by positivity : 0 ≤ J * r ^ 3)
      have hr6 : r ^ (6 : ℕ) ≤ r ^ A := by
        rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le hr (by exact_mod_cast hA)
      have hB' : Bs * J * (1 + J) ≤ B := (le_max_left _ _).trans (le_max_right _ _)
      have h1 := mul_le_mul_of_nonneg_left hr6 (show 0 ≤ Bs * J * (1 + J) by positivity)
      have h2 := le_mul_of_one_le_right (show 0 ≤ B * r ^ A by positivity) hL
      nlinarith only [mul_le_mul_of_nonneg_left hh hBs.le, h1, h2,
        mul_le_mul_of_nonneg_right hB' (show 0 ≤ r ^ A by positivity)]
    have hWl : W ≤ l := by
      dsimp [W]
      nth_rw 2 [← Real.rpow_one (l : ℝ)]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith only [hl₂]) (by norm_num)
    refine (measure_mono (fun w hw => hth.trans_lt hw)).trans
      ((hshort θ u u' v l z (by linarith only [hl₂]) hz hlong (htrans.trans hWl)).trans ?_)
    apply ENNReal.ofReal_le_ofReal
    have hdecay : Cs * Real.exp (-(cs * z ^ (1 : ℝ))) ≤ C * Real.exp (-(c * z ^ β)) :=
      (km4_move_weaken_tail hCs.le hc.le
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))) hz).trans
      (mul_le_mul_of_nonneg_right (show Cs ≤ C from (le_max_right _ _).trans (le_max_right _ _))
        (Real.exp_nonneg _))
    simpa only [Real.rpow_one] using hdecay
  let k := a + 3 * (l : ℤ)
  let o := if u.1 ≤ u'.1 then u else u'
  let offset := transverseOffset θ o
  have ha (i : Vertex 1) (hi : i = u ∨ i = u') :
      (a : ℝ) ≤ i.1 ∧ (i.1 : ℝ) ≤ a + l := by
    have hab := abs_le.mp hlong
    simp only [Prod.fst_sub, Int.cast_sub] at hab
    rcases hi with rfl | rfl <;> dsimp only [a] <;> rw [Int.cast_min, ← min_add_add_right]
    · exact ⟨min_le_left _ _, le_min (by linarith only [hl₂]) (by linarith only [hab.2])⟩
    · exact ⟨min_le_right _ _, le_min (by linarith only [hab.1]) (by linarith only [hl₂])⟩
  have hk : (k : ℝ) = a + 3 * (l : ℝ) := by dsimp [k]; push_cast; ring
  have hkv : k ≤ v.1 := by
    have h : (k : ℝ) ≤ v.1 := by rw [hk]; linarith only [lt_of_not_ge hnear, hl₂]
    exact_mod_cast h
  have hscale : L ≤ S * q := by
    have hhi := (hdata u (Or.inl rfl)).2.1
    simp only [Prod.fst_sub, Int.cast_sub] at hhi
    have hle : (l : ℝ) ≤ (2 * T) * q ^ 3 := by
      linarith only [lt_of_not_ge hnear, (ha u (Or.inl rfl)).2, hhi, hl₂]
    exact (Real.rpow_le_rpow (Nat.cast_nonneg _) hle (by norm_num)).trans_eq (by
      rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast_mul hq.le]
      norm_num [S])
  have hsep : ∀ i j : Vertex 1, (i = u ∨ i = u') → (j = u ∨ j = u') →
      |transverseOffset θ i - transverseOffset θ j| ≤ W := by
    intro i j hi hj
    have h := htrans
    rw [km4_move_offset_sub] at h
    rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
    · simp [W]; positivity
    · exact h
    · rwa [abs_sub_comm]
    · simp [W]; positivity
  have ho : o = u ∨ o = u' := by dsimp only [o]; split <;> simp
  let s (i : Vertex 1) := (k - i.1).toNat
  let τ (i : Vertex 1) := ((v - i).2 0 : ℝ) / (v - i).1
  let E (i : Vertex 1) : Set (Config 1) := {w |
    ∃ π : (latticeGraph 1).Walk i v, walkCost w π = passageTime w i v ∧
      ∃ x ∈ π.support, x.1 = i.1 + s i ∧
        z * (s i : ℝ) ^ ((2 : ℝ) / 3) < |transverseOffset (τ i) (x - i)|}
  have hs (i : Vertex 1) (hi : i = u ∨ i = u') : ((s i : ℕ) : ℤ) = k - i.1 := by
    apply Int.toNat_of_nonneg
    have h : 0 ≤ (k : ℝ) - i.1 := by rw [hk]; linarith only [(ha i hi).2, hl₂]
    exact_mod_cast h
  have hsR (i : Vertex 1) (hi : i = u ∨ i = u') : (s i : ℝ) = (k : ℝ) - i.1 := by
    exact_mod_cast hs i hi
  have hE (i : Vertex 1) (hi : i = u ∨ i = u') :
      P (E i) ≤ ENNReal.ofReal (Ch * Real.exp (-(c * z ^ β))) := by
    have hs1 : 1 ≤ s i := by
      have hh : (1 : ℝ) ≤ s i := by rw [hsR i hi, hk]; linarith only [(ha i hi).2, hl₂]
      exact_mod_cast hh
    have hsk : (s i : ℤ) ≤ (v - i).1 := by rw [hs i hi]; change k - i.1 ≤ v.1 - i.1; omega
    obtain ⟨hlo, _, hy⟩ := hdata i hi
    have ht := (km4_move_chord hD hδ hR hq hlarge hlo hy).2
    exact (hhit i v (s i) hs1 hsk ht z hz).trans (ENNReal.ofReal_le_ofReal (km4_move_weaken_tail
      hCh.le hc.le ((min_le_right _ _).trans (min_le_left _ _))
        ((min_le_right _ _).trans (min_le_left _ _)) hz))
  obtain ⟨Z, _, hZ, hZtail, hwcost⟩ := hwindow θ l a offset hl₂
  let H := {w | z < Z w}
  have hH : P H ≤ ENNReal.ofReal (Cw * Real.exp (-(c * z ^ β))) :=
    (hZtail z hz).trans (ENNReal.ofReal_le_ofReal (km4_move_weaken_tail hCw.le hc.le
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))) hz))
  refine (measure_mono_ae (t := E u ∪ E u' ∪ H) ?_).trans
    ((km4_move_measure_union_three P (Real.exp_nonneg _) hCh.le hCh.le hCw.le (hE u (Or.inl rfl)) (hE u' (Or.inr rfl)) hH).trans ?_)
  · filter_upwards [km4_move_ae_attainment F P hU hP, hwcost] with w hgeo hcost
    intro hw
    by_contra hn
    simp only [mem_union, not_or] at hn
    have hzZ : Z w ≤ z := le_of_not_gt hn.2
    have hcut (i : Vertex 1) (hi : i = u ∨ i = u') (hgood : w ∉ E i) :
        ∃ x : Vertex 1, x.1 = k ∧ |transverseOffset θ (x - i)| ≤ (K - 1) * r * W ∧
          (passageTime w i v : ℝ) = passageTime w i x + passageTime w x v := by
      obtain ⟨π, hπ⟩ := hgeo i v
      have hik : i.1 ≤ k := by have := hs i hi; omega
      obtain ⟨x, hx, hxk, hsplit⟩ := km4_move_cut π hπ hik hkv
      have hxs : x.1 = i.1 + s i := by rw [hs i hi]; omega
      have hτ : |transverseOffset (τ i) (x - i)| ≤ z * (s i : ℝ) ^ ((2 : ℝ) / 3) :=
        le_of_not_gt fun h => hgood ⟨π, hπ, x, hx, hxs, h⟩
      obtain ⟨hlo, _, hy⟩ := hdata i hi
      have hcθ := (km4_move_chord hD hδ hR hq hlarge hlo hy).1
      rw [show D * R / δ = D / δ * R by ring] at hcθ
      refine ⟨x, hxk, ?_, hsplit⟩
      have hh := km4_move_hit_offset (by linarith only [hl₂]) hq hS hR hz hscale
        (show (s i : ℝ) ≤ 3 * l by rw [hsR i hi, hk]; linarith only [(ha i hi).1])
        hxs (show 0 ≤ D / δ by positivity) hcθ hτ
      simpa only [K, show 4 + 3 * (D / δ) * S - 1 = 3 + 3 * (D / δ) * S by ring] using hh
    obtain ⟨x, hx, hxi, hsplit⟩ := hcut u (Or.inl rfl) hn.1.1
    obtain ⟨x', hx', hxi', hsplit'⟩ := hcut u' (Or.inr rfl) hn.1.2
    let V := Cw * (K ^ 2 + (2 + 2 * K) ^ Cw) * r ^ (max 2 Cw) * L
    have hprefix (i j y : Vertex 1) (hi : i = u ∨ i = u') (hj : j = u ∨ j = u')
        (hyk : y.1 = k) (hyj : |transverseOffset θ (y - j)| ≤ (K - 1) * r * W) :
        |km4MoveCost g θ w i y| ≤ V := by
      have hW : 0 ≤ W := by dsimp [W]; positivity
      have hWr : W ≤ r * W := le_mul_of_one_le_left hW hr
      have hyb (b : Vertex 1) (hb : b = u ∨ b = u') :
          |transverseOffset θ (y - b)| ≤ K * r * W := by
        rw [km4_move_offset_sub] at hyj ⊢
        have h := abs_sub_le (transverseOffset θ y) (transverseOffset θ j) (transverseOffset θ b)
        exact h.trans (by linarith only [hyj, (hsep j b hj hb).trans hWr])
      have hgap : ((y - i).1 : ℝ) = (k : ℝ) - i.1 := by simp [hyk]
      have hlow : (l : ℝ) ≤ ((y - i).1 : ℝ) := by rw [hgap, hk]; linarith only [(ha i hi).2, hl₂]
      have hhigh : ((y - i).1 : ℝ) ≤ 4 * (l : ℝ) := by rw [hgap, hk]; linarith only [(ha i hi).1, hl₂]
      have hwin := hcost i y (ha i hi).1 (by rw [hyk, hk]; linarith only [hl₂]) hlow hhigh
        ((hyb i hi).trans (hsmall.trans (mul_le_mul_of_nonneg_left hlow hε.le)))
      have hh : |km4MoveCost g θ w i y| ≤ _ :=
        (le_add_of_nonneg_right (abs_nonneg _)).trans hwin.2
      have hb : |transverseOffset θ i - offset| ≤ K * r * W :=
        (hsep i o hi ho).trans
          (hWr.trans (by simpa only [one_mul, mul_assoc] using
            mul_le_mul_of_nonneg_right hK (show 0 ≤ r * W by positivity)))
      have hy : |transverseOffset θ y - offset| ≤ K * r * W := by
        rw [← km4_move_offset_sub]
        exact hyb o ho
      exact km4_move_window_bound hCw (by linarith only [hl₂]) hr hK0 (hZ w)
        (hzZ.trans hzr) (hyb i hi) hb hy hh
    have hupper := km4_move_cross g θ w u u' x v hsplit
    have hlower := km4_move_cross g θ w u' u x' v hsplit'
    have hdiff : |km4MoveCost g θ w u v - km4MoveCost g θ w u' v| ≤ 2 * V := by
      apply abs_le.mpr
      constructor
      · have hh := (abs_sub _ _).trans (add_le_add (hprefix u' u x (Or.inr rfl) (Or.inl rfl) hx hxi)
          (hprefix u u x (Or.inl rfl) (Or.inl rfl) hx hxi))
        linarith only [hupper, (le_abs_self _).trans hh]
      · have hh := (abs_sub _ _).trans (add_le_add (hprefix u u' x' (Or.inl rfl) (Or.inr rfl) hx' hxi')
          (hprefix u' u' x' (Or.inr rfl) (Or.inr rfl) hx' hxi'))
        linarith only [hlower, (le_abs_self _).trans hh]
    have hA' : max 2 Cw ≤ A := max_le (by linarith only [hA]) (le_max_right _ _)
    have hB' : 2 * Cw * (K ^ 2 + (2 + 2 * K) ^ Cw) ≤ B :=
      (le_max_right _ _).trans (le_max_right _ _)
    have hfinal : 2 * V ≤ B * r ^ A * L := by
      dsimp [V]
      nlinarith only [mul_le_mul_of_nonneg_right
        (mul_le_mul hB' (Real.rpow_le_rpow_of_exponent_le hr hA') (by positivity)
          (show 0 ≤ B by positivity)) (show 0 ≤ L by positivity)]
    exact (not_lt_of_ge (hdiff.trans hfinal)) hw
  · exact ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) (Real.exp_nonneg _))

theorem km4_nodal_move
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (g : SmoothSlopeCost) (ζ : ProbeExponent) (σ : Slope → ℝ)
    (hσ : is_sigma P g ζ σ) (hg₂ : ∀ θ : Slope, 0 < slopeCurvature g θ)
    (_hU : UsefulLaw F) (_hP : IsIIDWeights P F)
    (_hg : IsTimeConstant P g.1) :
    let U := fun θ : Slope => latticeUnits g σ θ (hσ.2.1 θ) (hg₂ θ)
    ∃ A : ℝ, 0 < A ∧ ∀ (T δ : ℝ), 0 < δ → δ < T →
      ∀ p : ℝ, 1 ≤ p → ∃ C : ℝ, 0 < C ∧ ∀ R : ℝ, 1 ≤ R →
        ∀ᶠ n : ℕ+ in atTop, ∀ (θ : Slope) (u u' v : Vertex 1)
          (h : u.1 < v.1) (h' : u'.1 < v.1),
          latticePairPoint n θ (U θ) u v h ∈ latticeBox R T δ →
          latticePairPoint n θ (U θ) u' v h' ∈ latticeBox R T δ →
          let l : ℝ := max 2 (max |((u - u').1 : ℝ)| ⌈|transverseOffset θ (u - u')| ^ ((3 : ℝ) / 2)⌉₊)
          (∫⁻ w, ENNReal.ofReal (|latticeReward n g θ (U θ) w u v -
            latticeReward n g θ (U θ) w u' v| ^ p) ∂P) ≤
            ENNReal.ofReal ((C * (1 + R) ^ A * (l / (n : ℕ)) ^ ((1 : ℝ) / 3)) ^ p) := by
  intro U
  obtain ⟨b, D, hb, hD, hunit⟩ := km4_unit_bounds P g ζ σ hσ hg₂
  obtain ⟨A, hA, htail⟩ := move_increment_tail F P _hU _hP g _hg
  refine ⟨A, hA, ?_⟩
  intro T δ hδ hδT p hp
  obtain ⟨B, c, C, β, hB, hc, hC, hβ, htail⟩ := htail T δ (2 * D)
    (hδ.trans hδT) hδ (by positivity)
  obtain ⟨M, hM, hmom⟩ := km4_move_moment_of_tail P hA hc hC hβ (zero_lt_one.trans_le hp)
  refine ⟨M * (B / b), by positivity, ?_⟩
  intro R hR
  have hscale : Tendsto (fun n : ℕ+ => ((n : ℕ) : ℝ) ^ ((1 : ℝ) / 3)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : 0 < (1 : ℝ) / 3)).comp
      (tendsto_natCast_atTop_atTop.comp tendsto_PNat_val_atTop_atTop)
  filter_upwards [hscale.eventually (eventually_ge_atTop (4 * (2 * D) * R / δ))] with n hn
  intro θ u u' v h h' hu hu' l
  let N := ((n : ℕ) : ℝ)
  let q := N ^ ((1 : ℝ) / 3)
  let m := max 2 (max (u - u').1.natAbs ⌈|transverseOffset θ (u - u')| ^ ((3 : ℝ) / 2)⌉₊)
  have hN : 0 < N := by dsimp [N]; positivity
  have hq : 0 < q := by dsimp [q]; positivity
  obtain ⟨hq3, hq2⟩ := km4_move_thirds hN.le
  have hlarge : 4 * (2 * D) * R ≤ δ * q := by
    have hh := (div_le_iff₀ hδ).mp hn
    simpa only [mul_comm δ q] using hh
  have hm : 2 ≤ m := le_max_left _ _
  have hlong : |((u - u').1 : ℝ)| ≤ m := by
    rw [← Int.cast_abs, ← Nat.cast_natAbs]
    exact_mod_cast (le_max_left _ _).trans (le_max_right 2 _)
  have htrans : |transverseOffset θ (u - u')| ≤ (m : ℝ) ^ ((2 : ℝ) / 3) := by
    have hh := (Nat.le_ceil (|transverseOffset θ (u - u')| ^ ((3 : ℝ) / 2))).trans
      (by exact_mod_cast (le_max_right _ _).trans (le_max_right 2 _) :
        (⌈|transverseOffset θ (u - u')| ^ ((3 : ℝ) / 2)⌉₊ : ℝ) ≤ m)
    have hh' := Real.rpow_le_rpow (Real.rpow_nonneg (abs_nonneg _) _) hh (by norm_num : 0 ≤ (2 : ℝ) / 3)
    rwa [← Real.rpow_mul (abs_nonneg _), show (3 : ℝ) / 2 * (2 / 3) = 1 by norm_num, Real.rpow_one] at hh'
  have hl : (m : ℝ) = l := by simp [m, l, Nat.cast_max, Nat.cast_natAbs, Int.cast_abs]
  have hdata (i : Vertex 1) (hi : i = u ∨ i = u') :
      δ * q ^ 3 ≤ ((v - i).1 : ℝ) ∧ ((v - i).1 : ℝ) ≤ 2 * T * q ^ 3 ∧
        |transverseOffset θ (v - i)| ≤ (2 * D) * R * q ^ 2 := by
    change δ * (N ^ ((1 : ℝ) / 3)) ^ 3 ≤ _ ∧ _ ≤ 2 * T * (N ^ ((1 : ℝ) / 3)) ^ 3 ∧
      _ ≤ (2 * D) * R * (N ^ ((1 : ℝ) / 3)) ^ 2
    rw [hq3, hq2]
    have hbound := (hunit θ).2.1
    rcases hi with rfl | rfl
    · obtain ⟨ha, hd, hx⟩ := km4_move_box_data hu
      exact ⟨ha, hd, hx.trans (by gcongr)⟩
    · obtain ⟨ha, hd, hx⟩ := km4_move_box_data hu'
      exact ⟨ha, hd, hx.trans (by gcongr)⟩
  let X := fun w => |latticeReward n g θ (U θ) w u v - latticeReward n g θ (U θ) w u' v|
  let J := (B / b) * (1 + R) ^ A * ((m : ℝ) / N) ^ ((1 : ℝ) / 3)
  have hmR : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hden : 0 < (U θ).height * q := mul_pos (U θ).height_pos hq
  have he (w : Config 1) : X w = |km4MoveCost g θ w u v - km4MoveCost g θ w u' v| / ((U θ).height * q) := by
    dsimp only [X, latticeReward, km4MoveCost, q, N]
    rw [← sub_div, abs_div, abs_of_pos hden]
    congr 1
    rw [← abs_neg]
    congr 1
    ring
  have hmX : Measurable X := by
    rw [show X = _ from funext he]
    exact (continuous_abs.measurable.comp ((km4_move_measurable_cost g θ u v).sub
      (km4_move_measurable_cost g θ u' v))).div_const _
  have hres := hmom (B := J) (by dsimp [J]; positivity) hmX (fun w => abs_nonneg _) ?_
  · simpa only [X, J, ← mul_assoc, hl] using hres
  intro z hz
  refine (measure_mono ?_).trans (htail R q z hR hq hz hlarge θ u u' v m hm hlong htrans hdata)
  intro w hw
  change J * z ^ A < X w at hw
  rw [he, lt_div_iff₀ hden] at hw
  refine lt_of_le_of_lt ?_ hw
  have hhb : b ≤ (U θ).height := (hunit θ).2.2.1
  dsimp only [J]
  rw [Real.mul_rpow (by positivity : 0 ≤ 1 + R) (by positivity : 0 ≤ z),
    Real.div_rpow (Nat.cast_nonneg _) hN.le]
  have hh : B ≤ (B / b) * (U θ).height := by
    calc
      B = (B / b) * b := (div_mul_cancel₀ _ hb.ne').symm
      _ ≤ _ := mul_le_mul_of_nonneg_left hhb (by positivity)
  change _ ≤ (B / b * (1 + R) ^ A * ((m : ℝ) ^ ((1 : ℝ) / 3) / q) * z ^ A) * ((U θ).height * q)
  calc
    _ ≤ ((B / b) * (U θ).height) * ((1 + R) ^ A * z ^ A) * (m : ℝ) ^ ((1 : ℝ) / 3) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hh (by positivity)) (by positivity)
    _ = _ := by field_simp [hq.ne']

end FPPFluctuations.Landscape.Lattice
