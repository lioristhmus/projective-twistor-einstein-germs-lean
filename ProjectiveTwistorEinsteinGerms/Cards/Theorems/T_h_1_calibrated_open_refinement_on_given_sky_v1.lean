module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4_op_equivalence_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology BigOperators Matrix
/-- Calibrated restriction for a *prescribed* common window of covered
skies, retaining actual visibility, coordinates, lifts and comparisons. -/
def T_h_1_calibrated_open_refinement_on_given_sky_v1 : Prop :=
  ∀ {Lam : ℂ} {ι κ : Type} [Nonempty κ]
    (C : CalibratedAffineTuple ι) (ref : κ → ι) (U' : κ → Set P9Pt) (W_cov : Set MPt),
    IsCalibratedAffineObject Lam C →
    (∀ a, IsOpen (U' a)) → (∀ a, U' a ⊆ C.U (ref a)) →
    W_cov ∈ 𝓝 (0 : MPt) → IsOpen W_cov →
    (∀ a b, IsAtlasHolOn C.O C.phi (W_cov ×ˢ Set.univ)
      (fun y : MPt × (ℂ × ℂ) => C.Q y.1 a b y.2)) →
    (∀ x ∈ W_cov, IsSkyAt C.O C.phi C.alpha C.c C.Q x) →
    (∀ x ∈ W_cov, ∀ (a b : Bool) (z : ℂ × ℂ),
      ∃ j : κ, AtlasInChart C.O (C.Q x a b z) (ref j) ∧
        atlasCoord C.phi (C.Q x a b z) (ref j) ∈ U' j) →
    ∃ (C' : CalibratedAffineTuple κ)
      (h_to : CalibratedAffineHom ι κ) (h_from : CalibratedAffineHom κ ι),
      IsCalibratedAffineObject Lam C' ∧
      (h4IsDarbouxCalibratedAffine C → h4IsDarbouxCalibratedAffine C') ∧
      C'.U = U' ∧
      (∀ a b, C'.O a b = {y ∈ C.O (ref a) (ref b) | y ∈ U' a ∧ C.phi (ref a) (ref b) y ∈ U' b}) ∧
      (∀ a b, C'.phi a b = C.phi (ref a) (ref b)) ∧
      (∀ a, C'.alpha a = C.alpha (ref a)) ∧
      (∀ a b, C'.c a b = C.c (ref a) (ref b)) ∧
      (∀ a b, C'.a a b = C.a (ref a) (ref b)) ∧
      (∀ x ab1 ab2 z a, C'.tau x ab1 ab2 z a = C.tau x ab1 ab2 z (ref a)) ∧
      C'.e0 = C.e0 ∧ C'.beta0 = C.beta0 ∧
      (∀ a b, IsAtlasHolOn C'.O C'.phi (W_cov ×ˢ Set.univ)
        (fun y : MPt × (ℂ × ℂ) => C'.Q y.1 a b y.2)) ∧
      (∀ x ∈ W_cov, IsSkyAt C'.O C'.phi C'.alpha C'.c C'.Q x) ∧
      (∀ x ∈ W_cov, ∀ (a b : Bool) (z : ℂ × ℂ) (i : κ),
        AtlasInChart C'.O (C'.Q x a b z) i →
        AtlasInChart C.O (C.Q x a b z) (ref i) ∧
        atlasCoord C'.phi (C'.Q x a b z) i = atlasCoord C.phi (C.Q x a b z) (ref i)) ∧
      (∀ x ∈ W_cov, ∀ (ab1 ab2 : Bool) (z : ℂ × ℂ),
        (∃ a : κ, AtlasInChart C'.O (C'.Q x ab1 ab2 z) a ∧
          AtlasSame C.O C.phi (ref a, atlasCoord C'.phi (C'.Q x ab1 ab2 z) a) (C.Q x ab1 ab2 z)) ∧
        (∀ a : κ, AtlasInChart C'.O (C'.Q x ab1 ab2 z) a →
          AtlasSame C.O C.phi (ref a, atlasCoord C'.phi (C'.Q x ab1 ab2 z) a) (C.Q x ab1 ab2 z)) ∧
        (∀ a : κ, AtlasInChart C'.O (C'.Q x ab1 ab2 z) a ↔
          AtlasInChart C.O (C.Q x ab1 ab2 z) (ref a) ∧
            atlasCoord C.phi (C.Q x ab1 ab2 z) (ref a) ∈ U' a)) ∧
      h_to.base = id ∧ h_from.base = id ∧
      (∀ i, h_to.Vsrc i = {y ∈ C.U i | ∃ a : κ, y ∈ C.O i (ref a) ∧ C.phi i (ref a) y ∈ U' a}) ∧
      (∀ i a y, h_to.unit i a y = C.c i (ref a) y ∧ h_to.shift i a y = C.a i (ref a) y) ∧
      (∀ (p : ι × P9Pt) (q : κ × P9Pt),
        AtlasMapsTo C.O C.phi C'.O C'.phi h_to.Vsrc h_to.f p q ↔
          ∃ a y, y ∈ U' a ∧ AtlasSame C.O C.phi p (ref a, y) ∧ AtlasSame C'.O C'.phi (a, y) q) ∧
      IsCalibratedAffineComparison C C' h_to ∧
      IsCalibratedAffineComparison C' C h_from ∧
      CalibratedAffineComparisonGermEq C C
        (h4CompAffHom C' h_to h_from) (idCalibratedAffineHom C) ∧
      CalibratedAffineComparisonGermEq C' C'
        (h4CompAffHom C h_from h_to) (idCalibratedAffineHom C')

end ProjectiveTwistorEinsteinGerms.Cards
end
