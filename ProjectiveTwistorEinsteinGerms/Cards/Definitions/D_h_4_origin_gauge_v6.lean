module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_gauged_edge_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_3_quantization_parents_v5

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ProjectiveTwistorEinsteinGerms.Cards
open Set

/-- Both charts are written in the original contact coordinates.
The source arrow A is related to the new arrow a over the same
phase by the unit U. These are the actual order-zero tests for
normalization on each smaller open cone. -/
structure H4OriginGaugeV6 {D : Type} [NormedAddCommGroup D] [NormedSpace ℂ D]
    (Ω : Set D) (S W : Set F1PhasePt) (f : D → F1PhasePt → F1PhasePt)
    (A a : D → F1ZSym → F1ZSym) (U : D → F1ZSym) : Prop where
  old : h912ForwardEdgeV1 Ω S W f A
  new : h912ForwardEdgeV1 Ω S W f a
  unit : ∀ p ∈ Ω, g5IsNormalizedUnitary W (U p)
  joint : f4FamilyIsAnalytic 0 Ω W U
  adjoint : f4FamilyIsAnalytic 0 Ω W (fun p => f1ZAdjoint 0 (U p))
  gauge : h912GaugeLawV1 Ω S W f A a U
  unique : ∀ p ∈ Ω, ∀ Y, IsOpen Y → f1IsConic Y → Y ⊆ W →
    ∀ Q, g5IsNormalizedUnitary Y Q →
    (∀ X, IsOpen X → f1IsConic X → X ⊆ S → MapsTo (f p) Y X →
      ∀ R, f1ZIsAnalytic 0 X R → f1ZEqOn Y (A p R) (g5Ad Q 0 (a p R))) →
    f1ZEqOn Y Q (U p)

end ProjectiveTwistorEinsteinGerms.Cards
end
