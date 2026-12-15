module
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_3_quantization_parents_v5
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_gauged_edge_v1

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ProjectiveTwistorEinsteinGerms.Cards
open Set

/-- H.4, lines 4721–4749, in the original contact coordinates. Keep
the independently chosen inverse pair k,j fixed. Every supplied conic
pair over the same forward phase admits a common product through each
matched incidence. On every such product a normalized unit compares the
actual old operator with k on all smaller windows and in all orders,
including arbitrary joint families and their finite jets. The unit is
unique locally, as tested on order-zero sections. -/
def T_h_4_original_edge_gauge_v6 : Prop :=
  ∀ {D : Type} [NormedAddCommGroup D] [NormedSpace ℂ D] [FiniteDimensional ℂ D]
    {Ω : Set D} {S U V W : Set F1PhasePt} {f g : D → F1PhasePt → F1PhasePt}
    {k j : D → F1ZSym → F1ZSym},
    S ⊆ f1ConicSector → U ⊆ f1ConicSector → h912InverseEdgeV1 Ω S U V W f g k j →
    ∀ {Δ : Set D} {A B : Set F1PhasePt} {s : D → F1PhasePt → F1PhasePt}
      {φ back : D → F1ZSym → F1ZSym},
    H3ConicPairV5 Δ A B f s φ back →
    (∀ p ∈ Ω ∩ Δ, ∀ z ∈ W ∩ A, f p z ∈ B →
      ∃ (L : Set D) (G : Set F1PhasePt),
        IsOpen L ∧ p ∈ L ∧ L ⊆ Ω ∩ Δ ∧ IsOpen G ∧ f1IsConic G ∧ z ∈ G ∧
        G ⊆ W ∩ A ∧ ∀ t ∈ L, MapsTo (f t) G B) ∧
    ∀ (L : Set D) (G : Set F1PhasePt), IsOpen L → L ⊆ Ω ∩ Δ →
      IsOpen G → f1IsConic G → G ⊆ W ∩ A → (∀ t ∈ L, MapsTo (f t) G B) →
      h912ForwardEdgeV1 L (B ∩ S) G f φ ∧ h912ForwardEdgeV1 L (B ∩ S) G f k ∧
      ∃ P : D → F1ZSym,
        f4FamilyIsAnalytic 0 L G P ∧
        f4FamilyIsAnalytic 0 L G (fun t => f1ZAdjoint 0 (P t)) ∧
        (∀ t ∈ L, g5IsNormalizedUnitary G (P t)) ∧
        h912SymbolEquationV1 0 L G (fun t => f1ZProd 0 0 (f1ZAdjoint 0 (P t)) (P t))
          (fun _ => f1ZOne) ∧
        h912SymbolEquationV1 0 L G (fun t => f1ZProd 0 0 (P t) (f1ZAdjoint 0 (P t)))
          (fun _ => f1ZOne) ∧
        h912GaugeLawV1 L (B ∩ S) G f φ k P ∧
        (∀ t ∈ L, ∀ Y, IsOpen Y → f1IsConic Y → Y ⊆ G →
          ∀ Q, g5IsNormalizedUnitary Y Q →
          (∀ X, IsOpen X → f1IsConic X → X ⊆ B ∩ S → MapsTo (f t) Y X →
            ∀ R, f1ZIsAnalytic 0 X R → f1ZEqOn Y (φ t R) (g5Ad Q 0 (k t R))) →
          f1ZEqOn Y Q (P t)) ∧
        ∀ L' G', IsOpen L' → L' ⊆ L → IsOpen G' → f1IsConic G' → G' ⊆ G →
          ∀ Q : D → F1ZSym, (∀ t ∈ L', f1ZEqOn G' (Q t) (P t)) →
          h912SymbolEquationV1 0 L' G' P Q ∧ h912SymbolEquationV1 0 L' G'
            (fun t => f1ZAdjoint 0 (P t)) (fun t => f1ZAdjoint 0 (Q t))

end ProjectiveTwistorEinsteinGerms.Cards
end
