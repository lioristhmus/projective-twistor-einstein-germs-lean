module

public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_gauged_edge_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_operator_domain_v2

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Set

/-- H.4, change of the chart quantization in the counit. The edges are
given in the direction of the stored quantized windows. Thus k and k'
act from old to new, over the inverse phases Ψ and Ψ'. Their agreement
as classical maps near the chosen point yields a unique normalized
unit on a common conic restriction. All local sections and all mixed
jets are compared there. A pre-existing isomorphism for the same maps
agrees on its actual sky-covering domain wherever the readings match. -/
def T_9_12_quantization_rechoice_v1 : Prop :=
  ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {B B' : Set E} {S U V W S' U' V' W' : Set F1PhasePt}
    {Φ Ψ Φ' Ψ' : E → F1PhasePt → F1PhasePt}
    {A k A' k' : E → F1ZSym → F1ZSym},
    h912InverseEdgeV1 B S U V W Φ Ψ A k →
    h912InverseEdgeV1 B' S' U' V' W' Φ' Ψ' A' k' →
    ∀ p₀ ∈ B, p₀ ∈ B' → ∀ z₀ ∈ V, z₀ ∈ V' → z₀ ∈ f1ConicSector → Ψ p₀ z₀ ∈ W →
    ∀ H : Set (E × F1PhasePt), IsOpen H → (p₀,z₀) ∈ H →
    (∀ x ∈ H, Ψ' x.1 x.2 = Ψ x.1 x.2) →
    ∃ (Ω : Set E) (G : Set F1PhasePt) (P : E → F1ZSym),
      IsOpen Ω ∧ p₀ ∈ Ω ∧ Ω ⊆ B ∧ Ω ⊆ B' ∧
      IsOpen G ∧ f1IsConic G ∧ z₀ ∈ G ∧ G ⊆ V ∧ G ⊆ V' ∧ G ⊆ f1ConicSector ∧
      (∀ p ∈ Ω, EqOn (Ψ' p) (Ψ p) G) ∧
      (∀ p ∈ Ω, ∀ z ∈ G, Ψ p z ∈ U' ∩ W ∧ Φ p (Ψ p z) = z ∧ Φ' p (Ψ p z) = z) ∧
      h912InverseEdgeV1 Ω U V W G Ψ Φ k A ∧
      f4FamilyIsAnalytic 0 Ω G P ∧
      f4FamilyIsAnalytic 0 Ω G (fun p => f1ZAdjoint 0 (P p)) ∧
      (∀ p ∈ Ω, g5IsNormalizedUnitary G (P p)) ∧
      h912SymbolEquationV1 0 Ω G (fun p => f1ZProd 0 0 (f1ZAdjoint 0 (P p)) (P p))
        (fun _ => f1ZOne) ∧
      h912SymbolEquationV1 0 Ω G (fun p => f1ZProd 0 0 (P p) (f1ZAdjoint 0 (P p)))
        (fun _ => f1ZOne) ∧
      h912GaugeLawV1 Ω (U' ∩ U) G Ψ k' k P ∧
      (∀ p ∈ Ω, ∀ Y, IsOpen Y → f1IsConic Y → Y ⊆ G →
        ∀ Q, g5IsNormalizedUnitary Y Q →
        ∀ D, IsOpen D → f1IsConic D → MapsTo (Ψ p) Y D →
        (∀ X, IsOpen X → f1IsConic X → X ⊆ D → X ⊆ U' ∩ U → MapsTo (Ψ p) Y X →
          ∀ R, f1ZIsAnalytic 0 X R → f1ZEqOn Y (k' p R) (g5Ad Q 0 (k p R))) →
        f1ZEqOn Y Q (P p)) ∧
      (∀ p ∈ Ω, ∀ {ι κ : Type} (O : IndependentOperatorTuple ι) (I : IndependentOperatorTuple κ)
          (c c' : OpPhysicalComparison ι κ) (Q : ι → κ → F1ZSym),
        OpNormalizedCompIsoV2 O I c c' Q →
        ∃ D : ι → κ → Set F1PhasePt,
          (∀ i j, IsOpen (D i j) ∧ f1IsConic (D i j) ∧
            D i j ⊆ opCompDtgt O I c.affHom i j ∩ opCompDtgt O I c'.affHom i j ∧
            EqOn (opCompPhaseMap O c.affHom i j) (opCompPhaseMap O c'.affHom i j) (D i j)) ∧
          (∀ i j a b y a' b' y' (t : ℂ), t ≠ 0 →
            let x := O.Q 0 a b y
            let x' := I.Q (c.affHom.base 0) a' b' y'
            AtlasInChart O.OY x i → AtlasInChart I.OY x' j →
            atlasCoord O.phiY x i ∈ c.affHom.Vsrc i → atlasCoord O.phiY x i ∈ c'.affHom.Vsrc i →
            atlasCoord I.phiY x' j ∈ c.affHom.Vtgt j → atlasCoord I.phiY x' j ∈ c'.affHom.Vtgt j →
            AtlasMapsTo O.OY O.phiY I.OY I.phiY c.affHom.Vsrc c.affHom.f x x' →
            AtlasMapsTo O.OY O.phiY I.OY I.phiY c'.affHom.Vsrc c'.affHom.f x x' →
            f1ContactToPhase (atlasCoord I.phiY x' j) t ∈ D i j) ∧
          ∀ i j, k p = c.kOp i j → k' p = c'.kOp i j →
            ∀ Y, IsOpen Y → f1IsConic Y → Y ⊆ G → Y ⊆ D i j →
            EqOn (opCompPhaseMap O c.affHom i j) (Ψ p) Y →
            ∀ X, IsOpen X → f1IsConic X → X ⊆ O.UOp i → MapsTo (Ψ p) Y X →
            f1ZEqOn Y (Q i j) (P p)) ∧
      ∀ Δ Y, IsOpen Δ → Δ ⊆ Ω → IsOpen Y → f1IsConic Y → Y ⊆ G →
        ∀ Q : E → F1ZSym, (∀ p ∈ Δ, f1ZEqOn Y (Q p) (P p)) →
        h912SymbolEquationV1 0 Δ Y P Q ∧ h912SymbolEquationV1 0 Δ Y
          (fun p => f1ZAdjoint 0 (P p)) (fun p => f1ZAdjoint 0 (Q p))

end ProjectiveTwistorEinsteinGerms.Cards
end
