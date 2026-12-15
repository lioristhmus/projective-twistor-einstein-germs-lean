module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2c_moving_full_spin_original_root_lift_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Set

/-- The original canonical factors on the actual relative-root overlaps at
a retained point. The first clause expresses the prescribed square and
relative/base decomposition, and the second the original base-line
transition law. All clauses are read on the nonzero scale-one section. -/
def h4EndpointCanonicalRootFactorsV1 {ι : Type}
    (O : IndependentOperatorTuple ι) (x : MPt) : Prop :=
  (∀ i j (q : H3ModQ), ((q 0,q 1),(1 : ℂ)) ∈ opModDomOv O x i j →
    let r := O.rootTrans i j x (O.modPatch i).1 (O.modPatch i).2 (q 0,q 1)
    let r₂ := O.rootSquareId i j x (O.modPatch i).1 (O.modPatch i).2 (q 0,q 1)
    let b := O.baseCanonFactor i j x
    r ^ 2 = r₂ ∧ b ≠ 0 ∧
      O.totalCanonCocycle i j x (O.modPatch i).1 (O.modPatch i).2 (q 0,q 1) = r₂ * b) ∧
  (∀ i j k (q : H3ModQ), ((q 0,q 1),(1 : ℂ)) ∈ opModDom3 O x i j k →
    O.baseCanonFactor i j x * O.baseCanonFactor j k x = O.baseCanonFactor i k x)

/-- Endpoint restriction of the given atlas. This compares the coordinates
of the same symbol germ and the resulting ratio in every original slit. -/
def h4EndpointKeepsRootAtlasV1 {B ι α : Type}
    [NormedAddCommGroup B] [NormedSpace ℂ B] [Fintype α]
    {O : B → IndependentOperatorTuple ι} {x : B → MPt}
    {retained : B → ι → H3ModQ → Prop}
    (A : H1SlitProjectiveCalibrationAtlasV1 (α := α) O x retained) (s : B)
    (K : H4OriginalRootAtEndpointV1 (α := α) (O s) (x s)) : Prop :=
  ∃ (_hi : ∀ a, K.atlas.index a = A.index a)
    (hX : ∀ a t, t ∈ K.atlas.X a ↔ s ∈ A.X a)
    (hV : ∀ a, K.atlas.V a = A.V a),
    (∀ a t, K.atlas.standard a t = A.standard a s) ∧
    (∀ a t q, (K.atlas.line a).frame.line (t,q) = (A.line a).frame.line (s,q)) ∧
    (∀ a t q, (K.atlas.line a).frame.relativeSquare (t,q) =
      (A.line a).frame.relativeSquare (s,q)) ∧
    (∀ a t, (K.atlas.line a).frame.baseFrame t = (A.line a).frame.baseFrame s) ∧
    (∀ t I z, h1ProjectiveFlatReadV1 (K.atlas.flat t) I z =
      h1ProjectiveFlatReadV1 (A.flat s) I z) ∧
    ∀ a t (ht : t ∈ K.atlas.X a) p (hp : p ∈ h1SymbolCone (K.atlas.V a)),
      let hs := (hX a t).mp ht
      let hp' : p ∈ h1SymbolCone (A.V a) := hV a ▸ hp
      HEq ((K.atlas.line a).model t ht p hp) ((A.line a).model s hs p hp')

end ProjectiveTwistorEinsteinGerms.Cards

end
