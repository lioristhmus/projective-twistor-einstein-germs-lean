module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_ft14_readout_defs_v1

/-!
# Canonical Contact Pullback Multiplier Definition (Section 5, Prop 5.7, v1)

Pure definition card (zero proof terms) defining the canonical contact pullback multiplier
`strictContactMultiplier C ε i j z := k5Alpha (φ ε i j z) (D_w φ_{ij}(ε, z) (e_0))`
attached to the polynomial transitions `φ := ft4PolyTransition C.point` of any finite stage `C`.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude

/-- The canonical contact pullback multiplier `c_{ij}(ε, z) = α_j(φ_{ij}(ε, z))(∂_{w⁰} φ_{ij}(ε, z))`
attached to the polynomial transitions `ft4PolyTransition C.point` of a stage `C`. -/
def strictContactMultiplier {N : ℕ} (C : GenerationStage N) :
    ℂ → K5Chart → K5Chart → P9Pt → ℂ :=
  fun ε i j z =>
    k5Alpha (ft4PolyTransition C.point ε i j z)
      (fderiv ℂ (fun w => ft4PolyTransition C.point ε i j w) z (Pi.single 0 1))

end ProjectiveTwistorEinsteinGerms.Cards

end
