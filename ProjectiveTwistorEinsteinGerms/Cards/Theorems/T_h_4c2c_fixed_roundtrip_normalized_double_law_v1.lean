module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2c_fixed_roundtrip_inner_units_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2c_operator_overlap_units_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Set
open scoped Topology

/-- The normalized overlap identity on one common tested double window.
It compares the two actual descent units and the same normalized cell
units. The coordinates are pulled back through the fixed right
operator leg; they cannot be replaced by symbol agreements alone. -/
def T_h_4c2c_fixed_roundtrip_normalized_double_law_v1 : Prop :=
  ∀ (V W U : Set F1PhasePt) (δ : F1PhasePt → F1PhasePt)
    (φ K₁ K₂ L₁ L₂ τ : F1ZSym → F1ZSym) (T₁ T₂ P₁ P₂ : F1ZSym),
    IsOpen W → f1IsConic W → W ⊆ f1ConicSector → MapsTo δ W V →
    f1IsLocalOpMap V W φ (fun s q => s (δ q)) →
    g5IsNormalizedUnitary W T₁ → g5IsNormalizedUnitary W T₂ →
    g5IsNormalizedUnitary W P₁ → g5IsNormalizedUnitary V P₂ →
    (∀ X, f1ZIsAnalytic 0 U X → f1ZIsAnalytic 0 V (K₂ X)) →
    (∀ X, f1ZIsAnalytic 0 U X → f1ZEqOn W (K₁ (τ X)) (g5Ad T₁ 0 (φ (K₂ X)))) →
    (∀ X, f1ZIsAnalytic 0 U X → f1ZEqOn W (L₁ (τ X)) (g5Ad T₂ 0 (φ (L₂ X)))) →
    (∀ X, f1ZIsAnalytic 0 U X → f1ZEqOn W (L₁ (τ X)) (g5Ad P₁ 0 (K₁ (τ X)))) →
    (∀ X, f1ZIsAnalytic 0 U X → f1ZEqOn V (L₂ X) (g5Ad P₂ 0 (K₂ X))) →
    (∀ i : Fin 3, f1ZIsAnalytic 0 W (f1ZCoordY i)) →
    (∀ i : Fin 3, ∃ X, f1ZIsAnalytic 0 U X ∧ f1ZEqOn W (φ (K₂ X)) (f1ZCoordY i)) →
    f1ZEqOn W (f1ZProd 0 0 T₂ (φ P₂)) (f1ZProd 0 0 P₁ T₁)

end ProjectiveTwistorEinsteinGerms.Cards

end
