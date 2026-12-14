module

public import FPPFluctuations.Curvature.Brownian.Defs.Response
public import FPPFluctuations.Frozen.Landscape.Defs.ProbeExponent
public import Mathlib.Data.PNat.Basic

/-! Admissible layer counts and native strip lengths from ls:821–826. -/

@[expose] public section

open FPPCurvature

namespace FPPFluctuations.Landscape.Lattice

/-- Admissible layer counts in ls:825. -/
def admissibleLayers (ζ : ProbeExponent) (k : ℕ+) (m : ℕ) : Prop :=
  respLayers ζ k ≤ m ∧ m < 2 * respLayers ζ k

/-- The strip length is the number of layers times the native layer width. -/
def layerLength (k : ℕ+) (m : ℕ+) : ℕ+ :=
  ⟨(m : ℕ) * (k : ℕ) ^ 19, Nat.mul_pos m.2 (pow_pos k.2 _)⟩

end FPPFluctuations.Landscape.Lattice
