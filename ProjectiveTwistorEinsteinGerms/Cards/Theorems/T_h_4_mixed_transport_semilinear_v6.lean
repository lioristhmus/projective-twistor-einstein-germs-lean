module
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_3_origin_action_v6
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4_origin_gauge_v6

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 8000
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Filter Metric Set
open scoped Topology BigOperators Matrix Classical

/-- Transport the actual source modules into the charts at the other
end of a comparison. The equality compared to the normalized square
uses the original target-side operator, not a replacement by the
composite around the other three sides. -/
def T_h_4_mixed_transport_semilinear_v6 : Prop :=
  ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (p : E) (a b c d : H3JointVertexV5 E)
    (A B C D : Set H3ModQ) (r s t u v w x y : ℝ)
    (f g h : F1PhasePt → F1PhasePt)
    (α β γ δ κ : F1ZSym → F1ZSym)
    (G L F : OpModSec → OpModSec) (U : F1ZSym),
    let W := d.f p '' h3Tube D x y
    let X := b.f p '' h3Tube B t u
    let Y := a.f p '' h3Tube A r s
    let I := h1SymbolCone A
    let J := h1SymbolCone B
    let K := h1SymbolCone C
    let M := h1SymbolCone D
    let ca := h3OriginActionV6 a p
    let cb := h3OriginActionV6 b p
    let cd := h3OriginActionV6 d p
    let Q := fun z => G (cb U (L (F z)))
    H3OriginActionLawsV6 a → H3OriginActionLawsV6 b →
    H3OriginActionLawsV6 c → H3OriginActionLawsV6 d →
    p ∈ a.W → p ∈ b.W → p ∈ c.W → p ∈ d.W →
    IsOpen A → IsOpen B → IsOpen C → IsOpen D →
    0 < r → 0 < s → 0 < t → 0 < u → 0 < v → 0 < w → 0 < x → 0 < y →
    h3Tube A r s ⊆ h3Tube a.V a.z a.θ → h3Tube B t u ⊆ h3Tube b.V b.z b.θ →
    h3Tube C v w ⊆ h3Tube c.V c.z c.θ → h3Tube D x y ⊆ h3Tube d.V d.z d.θ →
    H3OriginSemilinearV6 a p b p A B r s t u f α G →
    H3OriginSemilinearV6 b p c p B C t u v w g β L →
    H3OriginSemilinearV6 c p d p C D v w x y h γ F →
    g5IsNormalizedUnitary X U →
    (∀ m P, f1ZIsAnalytic m W P →
      f1ZIsAnalytic m Y (δ P) ∧ f1ZIsAnalytic m X (κ (δ P)) ∧
      f1ZEqOn X (κ (δ P)) (g5Ad U m (β (γ P))) ∧ f1ZEqOn Y (α (κ (δ P))) (δ P)) →
    h4IsOpModSemiOn W M I cd ca δ Q ∧
    (∀ e z, opModIsAnalytic e M z → opModIsAnalytic e K (F z) ∧
      opModIsAnalytic e J (L (F z)) ∧ opModIsAnalytic e J (cb U (L (F z)))) ∧
    ∀ z, opModIsAnalytic 0 M z → ∀ q ∈ J,
      opModPrincipal 0 (cb U (L (F z))) q.1 q.2 = opModPrincipal 0 (L (F z)) q.1 q.2

end ProjectiveTwistorEinsteinGerms.Cards
end
