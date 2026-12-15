module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_joined_standards_v1

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Set

/-- Change the standard coordinates on an old module diagram. Extract
the two maps from the mixed chart conclusions. Pull back every fixed old
test through its actual angle. The resulting open sets support both the
inverse identities and the composition identities in all mixed jets. -/
def T_9_12_joined_calculus_v1 : Prop :=
  ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E],
  (∀ (Ω : Set E) (T R S : Set H3ModQ) (χ : E → H3ModQ → H3ModQ)
      (B C : E → OpModSec → OpModSec) (K L : E → F1ZSym → F1ZSym)
      (zs hs z t : ℝ),
    IsOpen Ω → Ω.Nonempty → IsOpen T → IsOpen S →
    ContinuousOn (fun p : E × H3ModQ => χ p.1 p.2) (Ω ×ˢ T) →
    (∀ p ∈ Ω, S ⊆ χ p '' T) → (∀ p ∈ Ω, χ p '' T ⊆ R) →
    0 < zs → 0 < hs → 0 < z → 0 < t →
    (∀ (Δ : Set E) (X Y : Set H3ModQ), IsOpen Δ → Δ ⊆ Ω →
      IsOpen X → X ⊆ R → IsOpen Y → Y ⊆ T →
      ((∀ p ∈ Δ, MapsTo (χ p) Y X) → ∀ d v, h4JointModuleFamilyV1 Δ X d v →
        h4JointModuleFamilyV1 Δ Y d (fun p => B p (v p))) ∧
      ((∀ p ∈ Δ, X ⊆ χ p '' Y) → ∀ d w, h4JointModuleFamilyV1 Δ Y d w →
        h4JointModuleFamilyV1 Δ X d (fun p => C p (w p)))) →
    (∀ p ∈ Ω, ∀ (X Y : Set H3ModQ), IsOpen X → X ⊆ R → IsOpen Y → Y ⊆ T →
      (MapsTo (χ p) Y X → ∀ s r : ℝ, 0 < s → s ≤ zs → 0 < r → r ≤ hs →
        h4IsOpModSemiOn (h3Tube X s r) (h1SymbolCone X) (h1SymbolCone Y)
          h4GermStdModAct h4GermStdModAct (K p) (B p)) ∧
      (X ⊆ χ p '' Y → ∀ s r : ℝ, 0 < s → s ≤ z → 0 < r → r ≤ t →
        h4IsOpModSemiOn (h3Tube Y s r) (h1SymbolCone Y) (h1SymbolCone X)
          h4GermStdModAct h4GermStdModAct (L p) (C p)) ∧
      (χ p '' Y = X →
        (∀ d v, opModIsAnalytic d (h1SymbolCone X) v →
          opModEqOn (h1SymbolCone X) (C p (B p v)) v) ∧
        ∀ d w, opModIsAnalytic d (h1SymbolCone Y) w →
          opModEqOn (h1SymbolCone Y) (B p (C p w)) w)) →
    h912JoinedChartV1 Ω T S χ B C) ∧
  ∀ {Ω Ωi Ωj : Set E} {Ti Si Tj Sj X Y : Set H3ModQ}
    {χi χj : E → H3ModQ → H3ModQ} {Bi Ci Bj Cj A : E → OpModSec → OpModSec},
    let Yi := h912JoinedDomainV1 Ti χi X
    let Yj := h912JoinedDomainV1 Tj χj Y
    let F := h912JoinedWordV1 Bi A Cj
    h912JoinedChartV1 Ωi Ti Si χi Bi Ci → h912JoinedChartV1 Ωj Tj Sj χj Bj Cj →
    IsOpen Ω → Ω ⊆ Ωi → Ω ⊆ Ωj → IsOpen X → X ⊆ Si → IsOpen Y → Y ⊆ Sj →
    h912JoinedOldV1 Ω X Y A →
    h912JoinedOpenV1 Ω Ti χi X ∧ h912JoinedOpenV1 Ω Tj χj Y ∧
    h912JoinedEdgeV1 Ω X Y Tj Yi Yj χj Bi Bj Cj A ∧
    (∀ R, h912JoinedOldV1 Ω Y X R → (∀ p ∈ Ω, h912JoinedInverseV1 Y (A p) (R p)) →
      h912JoinedLawV1 Ω Yj Yj (fun p => h912JoinedWordV1 Bj R Ci p ∘ F p) (fun _ => id)) ∧
    ∀ {Ωl : Set E} {Tl Sl Z : Set H3ModQ} {χl : E → H3ModQ → H3ModQ}
      {Bl Cl D : E → OpModSec → OpModSec},
      let Yl := h912JoinedDomainV1 Tl χl Z
      let G := h912JoinedWordV1 Bj D Cl
      h912JoinedChartV1 Ωl Tl Sl χl Bl Cl →
      Ω ⊆ Ωl → IsOpen Z → Z ⊆ Sl → h912JoinedOldV1 Ω Y Z D →
      ∀ H : E → OpModSec → OpModSec,
        (∀ p ∈ Ω, ∀ d v, opModIsAnalytic d (h1SymbolCone Z) v →
          opModEqOn (h1SymbolCone X) (A p (D p v)) (H p v)) →
        h912JoinedLawV1 Ω Yi Yl (fun p => F p ∘ G p) (h912JoinedWordV1 Bi H Cl)

end ProjectiveTwistorEinsteinGerms.Cards
end
