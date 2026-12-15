module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_3_point_operator_v4

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ProjectiveTwistorEinsteinGerms.Cards
open Set
open scoped Matrix

/-- H.3, local domains for comparing two presentations. Given the angular
domains and phase coverage of the atlas, a unit-level edge on the target
window admits connected subwindows exchanged by the sky coordinates. Their
full punctured cones are compatible domains for both module transitions.
No action or chosen standardization at the moving point is required. -/
def T_h_3_pair_patch_v5 : Prop :=
  ∀ {ι : Type} (O : IndependentOperatorTuple ι) (x : MPt) (i j : ι)
    (At As : Set H3ModQ) (q₀ : H3ModQ),
    let move := fun a b (q : H3ModQ) =>
      let u := p1p1Coord (O.modPatch a) (O.modPatch b) (q 0,q 1)
      (![u.1,u.2] : H3ModQ)
    IsHoloAtlas 5 O.UY O.OY O.phiY →
    IsSkyChartCompatible O.OY O.phiY (O.Q x) →
    H3AngularDomainsAtV4 O x →
    (∀ a b (d : ι × P9Pt) (t : ℂ), t ≠ 0 → AtlasInChart O.OY d a →
      AtlasInChart O.OY d b → f1ContactToPhase (atlasCoord O.phiY d a) t ∈ O.OOp a b) →
    IsOpen At → IsOpen As → q₀ ∈ At → move i j q₀ ∈ As →
    (∀ q ∈ At, ((q 0,q 1), (1 : ℂ)) ∈ opModDomOv O x i j) →
    ∃ Vt Vs : Set H3ModQ,
      IsOpen Vt ∧ IsPreconnected Vt ∧ q₀ ∈ Vt ∧ Vt ⊆ At ∧
      IsOpen Vs ∧ IsPreconnected Vs ∧ move i j q₀ ∈ Vs ∧ Vs ⊆ As ∧
      Vs = move i j '' Vt ∧
      MapsTo (move i j) Vt Vs ∧ MapsTo (move j i) Vs Vt ∧
      LeftInvOn (move j i) (move i j) Vt ∧ LeftInvOn (move i j) (move j i) Vs ∧
      AnalyticOnNhd ℂ (move i j) Vt ∧ AnalyticOnNhd ℂ (move j i) Vs ∧
      OpModOvPair O x i j (h1SymbolCone Vs) (h1SymbolCone Vt) ∧
      OpModOvPair O x j i (h1SymbolCone Vt) (h1SymbolCone Vs)

end ProjectiveTwistorEinsteinGerms.Cards
end
