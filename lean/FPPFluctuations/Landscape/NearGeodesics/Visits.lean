module

public import FPPFluctuations.Landscape.NearGeodesics.Envelope
public import FPPFluctuations.Landscape.NearGeodesics.Excursion

/-! Deterministic bounds for the visits of near-geodesic walks when the envelopes hold: the
rewards of the two parts of the walk add up to at least the reward of the pair, minus the
tolerance (landscape.tex lines 1116–1126). -/

public section

open Set CurvatureVariance CurvatureVariance.Infra.FPP

namespace FPPFluctuations.Landscape.NearGeodesics

open FPPFluctuations.Landscape.Lattice

variable {n : ℕ+} {g : SmoothSlopeCost} {θ : Slope} {U : LatticeUnits} {w : Config 1}
  {u v z : Vertex 1} {ε M : ℝ}

theorem coordinates_snd_le (n : ℕ+) (θ : Slope) (U : LatticeUnits) {a b : Vertex 1} :
    (latticeCoordinates n θ U a).2 ≤ (latticeCoordinates n θ U b).2 ↔ a.1 ≤ b.1 := by
  change (a.1 : ℝ) / (n : ℕ) ≤ (b.1 : ℝ) / (n : ℕ) ↔ _
  rw [div_le_div_iff_of_pos_right (by positivity), Int.cast_le]

/-- Off the bad events a forward walk from (or into) the site obeys the envelope. -/
theorem reward_le_of_notMem {side : Bool} {o : Vertex 1} {τ B b : ℝ}
    (hw : w ∉ envelopeBad n g θ U side o τ B b) (p : (latticeGraph 1).Walk u v)
    (ho : (if side then u else v) = o) (huv : u.1 ≤ v.1)
    (hτ : (latticeCoordinates n θ U v).2 - (latticeCoordinates n θ U u).2 ≤ τ) :
    walkReward n g θ U w p ≤
      B - b * |(latticeCoordinates n θ U u).1 - (latticeCoordinates n θ U v).1| :=
  not_lt.1 fun h => hw ⟨u, v, p, ho, sub_nonneg.2 ((coordinates_snd_le n θ U).2 huv), hτ, h⟩

/-- A visit in the strip, close in time to the start (or the end), is close to it in space. -/
theorem visit_strip_bound (side : Bool) {τ T B b B' b' : ℝ}
    (hz : z ∈ nearVisits n U w u v ε) (hε : ε ≤ 1)
    (hM : -M ≤ latticeReward n g θ U w u v) (huz : u.1 ≤ z.1) (hzv : z.1 ≤ v.1)
    (hT : (latticeCoordinates n θ U v).2 - (latticeCoordinates n θ U u).2 ≤ T) (hb : 0 ≤ b)
    (hlong : w ∉ envelopeBad n g θ U (!side) (if side then v else u) T B b)
    (hshort : w ∉ envelopeBad n g θ U side (if side then u else v) τ B' b')
    (hτ : if side then (latticeCoordinates n θ U z).2 - (latticeCoordinates n θ U u).2 ≤ τ
      else (latticeCoordinates n θ U v).2 - (latticeCoordinates n θ U z).2 ≤ τ) :
    b' * |(latticeCoordinates n θ U z).1 -
      (latticeCoordinates n θ U (if side then u else v)).1| ≤ M + 1 + B + B' := by
  obtain ⟨p, hp, hzp⟩ := hz
  obtain ⟨a, c, rfl⟩ := exists_split hzp
  have hsum := latticeReward_sub_le_walkReward g θ hp
  rw [walkReward_append] at hsum
  have hzu := (coordinates_snd_le n θ U).2 huz
  have hvz := (coordinates_snd_le n θ U).2 hzv
  cases side
  · have h₁ := reward_le_of_notMem hlong a rfl huz (by linarith only [hT, hvz])
    have h₂ := reward_le_of_notMem hshort c rfl hzv hτ
    have h₃ := mul_nonneg hb (abs_nonneg
      ((latticeCoordinates n θ U u).1 - (latticeCoordinates n θ U z).1))
    change b' * |(latticeCoordinates n θ U z).1 - (latticeCoordinates n θ U v).1| ≤ _
    linarith only [hsum, h₁, h₂, h₃, hM, hε]
  · have h₁ := reward_le_of_notMem hshort a rfl huz hτ
    have h₂ := reward_le_of_notMem hlong c rfl hzv (by linarith only [hT, hzu])
    have h₃ := mul_nonneg hb (abs_nonneg
      ((latticeCoordinates n θ U z).1 - (latticeCoordinates n θ U v).1))
    change b' * |(latticeCoordinates n θ U z).1 - (latticeCoordinates n θ U u).1| ≤ _
    rw [abs_sub_comm]
    linarith only [hsum, h₁, h₂, h₃, hM, hε]

/-- An excursion beyond the first (or last) column stays in a small ball. -/
theorem visit_excursion_bound (side : Bool) {T B b B₁ c G L a : ℝ} {N : ℕ}
    (hz : z ∈ nearVisits n U w u v ε) (hε : ε ≤ 1)
    (hM : -M ≤ latticeReward n g θ U w u v) (huv : u.1 ≤ v.1)
    (hside : if side then z.1 ≤ u.1 else v.1 ≤ z.1)
    (hT : (latticeCoordinates n θ U v).2 - (latticeCoordinates n θ U u).2 ≤ T) (hb : 0 ≤ b)
    (hlong : w ∉ envelopeBad n g θ U (!side) (if side then v else u) T B b)
    (hc : 0 < c) (hG : |slopeTilt g θ| ≤ G)
    (hloop : w ∉ loopBad g θ side (if side then u else v) B₁ c)
    (hL : (M + 1 + B) * (U.height * ((n : ℕ) : ℝ) ^ ((1 : ℝ) / 3)) ≤ L)
    (hball : w ∉ ballBad (if side then u else v) a N) (hN : G * ((B₁ + L) / c) + L < a * N) :
    l1Dist (if side then u else v) z < N := by
  have hs := scale_pos n U
  have hloss {u' v' : Vertex 1} (q : (latticeGraph 1).Walk u' v')
      (h : -(M + 1 + B) ≤ walkReward n g θ U w q) :
      -L ≤ tangentCost g θ (v' - u') - (walkCost w q : ℝ) := by
    have h' := (le_div_iff₀ hs).1 h
    linarith only [h', hL]
  obtain ⟨p, hp, hzp⟩ := hz
  have hsum := latticeReward_sub_le_walkReward g θ hp
  refine not_le.1 fun hfar => hball ⟨z, hfar, lt_of_le_of_lt ?_ hN⟩
  cases side
  · obtain ⟨x, p₁, p₂, rfl, hx, hzq⟩ := exists_return_end hzp hside huv
    rw [walkReward_append] at hsum
    have h₁ := reward_le_of_notMem hlong p₁ rfl (huv.trans hx.ge) (by
      have := (coordinates_snd_le n θ U).2 hx.le
      linarith only [hT, this])
    have h₃ := mul_nonneg hb (abs_nonneg
      ((latticeCoordinates n θ U u).1 - (latticeCoordinates n θ U x).1))
    refine le_trans ?_ (loop_cost_le hc hG hloop p₂ rfl hx
      (hloss p₂ (by linarith only [hsum, h₁, h₃, hM, hε])))
    exact_mod_cast passageTime_le_of_mem hzq false
  · obtain ⟨x, p₁, p₂, rfl, hx, hzq⟩ := exists_return_start hzp hside huv
    rw [walkReward_append] at hsum
    have h₁ := reward_le_of_notMem hlong p₂ rfl (hx.le.trans huv) (by
      have := (coordinates_snd_le n θ U).2 hx.ge
      linarith only [hT, this])
    have h₃ := mul_nonneg hb (abs_nonneg
      ((latticeCoordinates n θ U x).1 - (latticeCoordinates n θ U v).1))
    refine le_trans ?_ (loop_cost_le hc hG hloop p₁ rfl hx.symm
      (hloss p₁ (by linarith only [hsum, h₁, h₃, hM, hε])))
    exact_mod_cast passageTime_le_of_mem hzq true

end FPPFluctuations.Landscape.NearGeodesics

end
