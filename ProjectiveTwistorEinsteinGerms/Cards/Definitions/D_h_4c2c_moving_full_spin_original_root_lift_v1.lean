module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_slit_projective_calibration_atlas_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Set
open scoped Matrix

/-- Old relative root data at a retained endpoint of the physical diagram.
The cover is on actual unlabelled sky directions. The square and passive
canonical factors refer to the same original representative and retain
their laws on its actual two- and three-chart incidence at this point. -/
structure H4OriginalRootAtEndpointV1 {ι α : Type} [Fintype α]
    (O : IndependentOperatorTuple ι) (x : MPt) where
  keep : MPt → ι → H3ModQ → Prop
  atlas : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => O) (fun _ => x) keep
  cover : ∀ (l m : Bool) (z : ℂ × ℂ), ∃ (a : α) (q : H3ModQ),
    (0 : MPt) ∈ atlas.X a ∧ q ∈ atlas.V a ∧
      P1P1Same l m z (O.modPatch (atlas.index a)).1 (O.modPatch (atlas.index a)).2 (q 0,q 1)
  standard : ∀ a, (0 : MPt) ∈ atlas.X a → ∀ V, IsOpen V → V ⊆ atlas.V a →
    (∀ v, opModIsAnalytic 0 (h1SymbolCone V) v →
      opModIsAnalytic 0 (h1SymbolCone V) (atlas.standard a 0 v)) ∧
    (∀ c v, opModIsAnalytic 0 (h1SymbolCone V) v →
      opModEqOn (h1SymbolCone V) (atlas.standard a 0 (opModSmul c v))
        (opModSmul c (atlas.standard a 0 v))) ∧
    ∀ v w, opModIsAnalytic 0 (h1SymbolCone V) v → opModIsAnalytic 0 (h1SymbolCone V) w →
      opModEqOn (h1SymbolCone V) v w →
      opModEqOn (h1SymbolCone V) (atlas.standard a 0 v) (atlas.standard a 0 w)
  rootAnalytic : ∀ i j,
    AnalyticOnNhd ℂ (fun q : H3ModQ => O.rootTrans i j x (O.modPatch i).1 (O.modPatch i).2 (q 0,q 1))
      {q | ((q 0,q 1),(1 : ℂ)) ∈ opModDomOv O x i j}
  canonical : ∀ i j (q : H3ModQ), ((q 0,q 1),(1 : ℂ)) ∈ opModDomOv O x i j →
    let r := O.rootTrans i j x (O.modPatch i).1 (O.modPatch i).2 (q 0,q 1)
    let r₂ := O.rootSquareId i j x (O.modPatch i).1 (O.modPatch i).2 (q 0,q 1)
    let b := O.baseCanonFactor i j x
    r ^ 2 = r₂ ∧ b ≠ 0 ∧
      O.totalCanonCocycle i j x (O.modPatch i).1 (O.modPatch i).2 (q 0,q 1) = r₂ * b
  canonicalBase : ∀ i j k (q : H3ModQ), ((q 0,q 1),(1 : ℂ)) ∈ opModDom3 O x i j k →
    O.baseCanonFactor i j x * O.baseCanonFactor j k x = O.baseCanonFactor i k x
  reference : atlas.flat 0 ((false,false),false) f1CalibratedConePt = O.coneFrame x

/-- The same relative root reading in an endpoint atlas with new incidence
labels, each assigned to its original root chart. The angle relation allows
independent nonzero cotangent scales in the two charts. -/
def h4AnchoredEndpointRootV1 {ι ν α : Type} [Fintype ν] [Fintype α]
    {O : IndependentOperatorTuple ι} {x : MPt} {C : H4OriginalRootAtEndpointV1 (α := α) O x}
    (ref : ν → ι)
    (N : H1SlitProjectiveCalibrationAtlasV1 (α := ν × α) (fun _ : MPt => O) (fun _ => x)
      (fun _ i q => (∃ n, ref n = i) ∧ ((q 0,q 1),(1 : ℂ)) ∈ O.modDom x i)) : Prop :=
  (∀ n a, N.index (n,a) = ref n) ∧
  (∀ n a, N.V (n,a) =
    {q : H3ModQ | ((q 0,q 1),(1 : ℂ)) ∈ opModDomOv O x (ref n) (C.atlas.index a) ∧
      h1ProjectiveAngleV1 (p1p1Coord (O.modPatch (ref n)) (O.modPatch (C.atlas.index a))
        (q 0,q 1),1) ∈ C.atlas.V a}) ∧
  (∀ n a s, s ∈ N.X (n,a) ↔ 0 ∈ C.atlas.X a ∧ (N.V (n,a)).Nonempty) ∧
  (∀ s, N.flat s = C.atlas.flat 0) ∧
  (∀ n a s, s ∈ N.X (n,a) → ∀ q ∈ N.V (n,a),
    let i := ref n
    let j := C.atlas.index a
    let χ := h1ProjectiveAngleV1 (p1p1Coord (O.modPatch i) (O.modPatch j) (q 0,q 1),1)
    let r := O.rootTrans i j x (O.modPatch i).1 (O.modPatch i).2 (q 0,q 1)
    let r₂ := O.rootSquareId i j x (O.modPatch i).1 (O.modPatch i).2 (q 0,q 1)
    let b := O.baseCanonFactor i j x
    let J := h1RootRelJacV1 (O.modPatch i) (O.modPatch j) (q 0,q 1)
    (N.line (n,a)).frame.line (s,q) 1 = r * (C.atlas.line a).frame.line (0,χ) 1 ∧
    r₂ * (N.line (n,a)).frame.relativeSquare (s,q) = J * (C.atlas.line a).frame.relativeSquare (0,χ) ∧
    b * (N.line (n,a)).frame.baseFrame s = (C.atlas.line a).frame.baseFrame 0) ∧
  (∀ n a s v d q t, N.standard (n,a) s v d q t =
    C.atlas.standard a 0 (O.tauMod x (C.atlas.index a) (ref n) v) d
      (p1p1Coord (O.modPatch (ref n)) (O.modPatch (C.atlas.index a)) q) t) ∧
  ∀ n a s (hs : s ∈ N.X (n,a)) (p q : (ℂ × ℂ) × ℂ)
    (hp : p ∈ h1SymbolCone (N.V (n,a))) (hq : q ∈ h1SymbolCone (C.atlas.V a))
    (hX : (0 : MPt) ∈ C.atlas.X a),
    p1p1Coord (O.modPatch (ref n)) (O.modPatch (C.atlas.index a)) p.1 = q.1 →
    ∀ (v : H1RootGermRepV1 O x (C.atlas.index a) q)
      (w : H1RootGermRepV1 O x (N.index (n,a)) p),
    w.rep.val = O.tauMod x (ref n) (C.atlas.index a) v.rep.val →
    h1GermAngularReadV1 (N.line (n,a)) s hs p hp (Quot.mk _ w) =
      O.rootTrans (ref n) (C.atlas.index a) x
        (O.modPatch (ref n)).1 (O.modPatch (ref n)).2 p.1 *
        h1GermAngularReadV1 (C.atlas.line a) 0 hX q hq (Quot.mk _ v)

end ProjectiveTwistorEinsteinGerms.Cards

end
