module
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_3_origin_action_v6

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 8000
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Filter Metric Set
open scoped Topology BigOperators Matrix Classical

/-- Read the principal value in moving charts directly from the
physical action. In particular the result on a general input of
order zero uses the same height-one normalization as the generator. -/
def T_h_4_action_principal_v6 : Prop :=
  ∀ {D ι κ : Type} [NormedAddCommGroup D] [NormedSpace ℂ D]
    (O : D → IndependentOperatorTuple ι) (Z : D → IndependentOperatorTuple κ)
    (p : D × MPt) (i : ι) (j : κ)
    (a b : H3JointVertexV5 (D × MPt))
    (A B : Set H3ModQ) (r s t v : ℝ)
    (Ξ : F1PhasePt → F1PhasePt) (π : F1ZSym → F1ZSym) (L : OpModSec → OpModSec)
    (χ : H3ModQ → H3ModQ),
    let Φ := fun z => b.r p (Ξ (a.f p z))
    let read := fun (w : OpModSec) (q : H3ModQ) u => opModPrincipal 0 w (q 0,q 1) u
    H3VertexRealizesV5 O i a → H3VertexRealizesV5 Z j b →
    p ∈ a.W → p ∈ b.W →
    IsOpen A → IsOpen B → 0 < r → 0 < s → 0 < t → 0 < v →
    h3Tube A r s ⊆ h3Tube a.V a.z a.θ → h3Tube B t v ⊆ h3Tube b.V b.z b.θ →
    H3OriginSemilinearV6 a p b p A B r s t v Ξ π L →
    MapsTo χ A B →
    (∀ q ∈ A, ∃ c : ℂ, Φ (h1ChosenStraighteningAxisV1 q 1) =
      h1ChosenStraighteningAxisV1 (χ q) c) →
    ∀ w, opModIsAnalytic 0 (h1SymbolCone B) w → ∀ q ∈ A, ∀ u : ℂ, u ≠ 0 →
      read (L w) q u = read w (χ q) 1 * read (L opModGen0) q u

end ProjectiveTwistorEinsteinGerms.Cards
end
