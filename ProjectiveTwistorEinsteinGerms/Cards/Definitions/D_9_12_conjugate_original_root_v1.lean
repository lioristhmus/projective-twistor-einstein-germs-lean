module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2c_moving_full_spin_original_root_lift_v1

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Set
open scoped Matrix

/-- At the fixed mark, the conjugate endpoint uses precisely the retained
directions of the original root with the two rulings interchanged and
conjugated. Every chart meeting the mark keeps its own label. The other
labels duplicate such charts. The cone trivialization, line frames, standard
maps and readings on representatives refer to these same charts. -/
def IsConjugateOriginalRootV1 {ι α : Type} [Fintype α] {O : IndependentOperatorTuple ι}
    (r : H4OriginalRootAtEndpointV1 (α := α) O 0)
    (rc : H4OriginalRootAtEndpointV1 (α := α) (conjOpTuple O) 0) : Prop :=
  (∀ s i q, rc.keep s i q ↔ r.keep 0 i ![star (q 1), star (q 0)]) ∧
  (∀ I z, rc.atlas.flat 0 I z =
    star (r.atlas.flat 0 (conjConeCoverIdx I) (conjQuadricPt z))) ∧
  ∃ t : α → α,
    (∀ a, (0 : MPt) ∈ r.atlas.X (t a)) ∧
    (∀ a, (0 : MPt) ∈ r.atlas.X a → t a = a) ∧
    (∀ a, rc.atlas.index a = r.atlas.index (t a) ∧ rc.atlas.X a = Set.univ ∧
      rc.atlas.V a = {q : H3ModQ | (![star (q 1), star (q 0)] : H3ModQ) ∈ r.atlas.V (t a)}) ∧
    (∀ a q, (rc.atlas.line a).frame.line (0, q) 1 =
      star ((r.atlas.line (t a)).frame.line (0, ![star (q 1), star (q 0)]) 1)) ∧
    (∀ a s v, rc.atlas.standard a s v =
      opModSecConj (r.atlas.standard (t a) 0 (opModSecConj v))) ∧
    (∀ (a : α) (s : MPt) (hs : s ∈ rc.atlas.X a) (p : (ℂ × ℂ) × ℂ)
      (hp : p ∈ h1SymbolCone (rc.atlas.V a))
      (v : H1RootGermRepV1 (conjOpTuple O) 0 (rc.atlas.index a) p),
      v.W ⊆ h1SymbolCone (rc.atlas.V a) →
      h1GermAngularReadV1 (rc.atlas.line a) s hs p hp (Quot.mk _ v) =
        star ((r.atlas.line (t a)).frame.line
          (0, ![star ((h1ProjectiveAngleV1 p) 1), star ((h1ProjectiveAngleV1 p) 0)]) 1 *
          opModPrincipal 0 (r.atlas.standard (t a) 0 (opModSecConj v.rep.val))
            (conjAngular p.1) (star p.2)))

end ProjectiveTwistorEinsteinGerms.Cards

end
