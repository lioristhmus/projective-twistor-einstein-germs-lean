module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_gauged_edge_v1

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ProjectiveTwistorEinsteinGerms.Cards
open Set

/-- H.4, change of quantization on a double overlap. The two rechartings
have the same old and target transitions. Keep the four supplied units,
using the local comparisons for the old sections and the original
inverse at j. There is a common restriction retaining the given point.
On every such restriction the two products agree as normalized units,
with all mixed jets of the products and their adjoints. -/
def T_9_12_quantization_rechoice_square_v1 : Prop :=
  ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {B B' A Bt Ω Ω' Bi Bj : Set E}
    {X J M Z N X' J' M' Z' N' S U V L St Ut S₁ S₂ D D' Si Sj Gi Hj : Set F1PhasePt}
    {Ψi Ψj Gj Ψi' Ψj' Gj' Φ t : E → F1PhasePt → F1PhasePt}
    {ki kj Aj ki' kj' Aj' φ φt : E → F1ZSym → F1ZSym}
    {T T' Pi Pj : E → F1ZSym},
    h912RechartedEdgeV1 B X J M Z N Ψi Φ Gj Ψj ki φ Aj kj →
    h912RechartedEdgeV1 B' X' J' M' Z' N' Ψi' Φ Gj' Ψj' ki' φ Aj' kj' →
    h912InverseEdgeV1 A S U V L Gj Ψj Aj kj → J ⊆ U → N ⊆ V →
    h912ForwardEdgeV1 Bt St Ut t φt →
    h912GaugedEdgeV1 Ω X J S₁ D N Ψi Φ Gj Ψj t ki φ Aj kj φt T →
    h912GaugedEdgeV1 Ω' X' J' S₂ D' N' Ψi' Φ Gj' Ψj' t ki' φ Aj' kj' φt T' →
    Ω ⊆ B → Ω ⊆ A → Ω ⊆ Bt → Ω' ⊆ B' → D ⊆ Z → D ⊆ Ut → D' ⊆ Z' →
    (∀ p ∈ Ω, EqOn (h912RechartPhaseV1 Ψi Φ Gj p) (t p) D) →
    f4FamilyIsAnalytic 0 Bi Gi Pi → (∀ p ∈ Bi, g5IsNormalizedUnitary Gi (Pi p)) →
    f4FamilyIsAnalytic 0 Bj Hj Pj → (∀ p ∈ Bj, g5IsNormalizedUnitary Hj (Pj p)) →
    h912GaugeLawV1 Bi Si Gi Ψi ki' ki Pi → h912GaugeLawV1 Bj Sj Hj Ψj kj' kj Pj →
    M' ∩ M ⊆ Si → J' ∩ J ⊆ Sj → (∀ p ∈ Bi, EqOn (Ψi' p) (Ψi p) Gi) →
    ∀ p₀ ∈ Ω, p₀ ∈ Ω' → p₀ ∈ Bi → p₀ ∈ Bj →
    ∀ z₀ ∈ D, z₀ ∈ D' → z₀ ∈ Gi → t p₀ z₀ ∈ Hj →
    let window (Δ : Set E) (W I : Set F1PhasePt) :=
      IsOpen Δ ∧ Δ ⊆ ((Ω ∩ Ω') ∩ Bi) ∩ Bj ∧
      IsOpen W ∧ f1IsConic W ∧ W ⊆ (D ∩ D') ∩ Gi ∧
      IsOpen I ∧ f1IsConic I ∧ I ⊆ (N ∩ St) ∩ Hj ∧ ∀ p ∈ Δ, MapsTo (t p) W I
    let R := fun p => f1ZProd 0 0 (T' p) (φt p (Pj p))
    let Q := fun p => f1ZProd 0 0 (Pi p) (T p)
    (∃ Δ W I, p₀ ∈ Δ ∧ z₀ ∈ W ∧ t p₀ z₀ ∈ I ∧ window Δ W I) ∧
    ∀ Δ W I, window Δ W I →
      (∀ p ∈ Δ, g5IsNormalizedUnitary W (R p) ∧ g5IsNormalizedUnitary W (Q p)) ∧
      h912SymbolEquationV1 0 Δ W R Q ∧
      h912SymbolEquationV1 0 Δ W (fun p => f1ZAdjoint 0 (R p)) (fun p => f1ZAdjoint 0 (Q p))

end ProjectiveTwistorEinsteinGerms.Cards
end
