module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4_op_equivalence_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_flat_incidence_charts

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology

/-- Restrict the prescribed Darboux contact-affine charts without changing
coordinates. The finite refinement carries the original affine transitions,
its marked root and square, and all four root-patch labels on the moving sky. -/
def T_9_7_prescribed_affine_root_refinement_v1 : Prop :=
  ∀ (Lam : ℂ) (C : CalibratedAffineTuple K5Chart) (V : K5Chart → Set P9Pt),
    IsCalibratedAffineObject Lam C → h4IsDarbouxCalibratedAffine C →
    (∀ i, IsOpen (V i) ∧ V i ⊆ C.U i) →
    (∀ (a b : Bool) (q : ℂ × ℂ), ∃ i, AtlasInChart C.O (C.Q 0 a b q) i ∧
      atlasCoord C.phi (C.Q 0 a b q) i ∈ V i) →
    ∃ (n : ℕ) (C' : CalibratedAffineTuple (Fin n)) (ref : Fin n → K5Chart)
      (modPatch : Fin n → P1P1Chart) (skyFrame : MPt → Fin n → ℂ × ℂ → ℂ) (W_sky : Set MPt)
      (h_to : CalibratedAffineHom K5Chart (Fin n)) (h_from : CalibratedAffineHom (Fin n) K5Chart),
      IsCalibratedAffineObject Lam C' ∧ h4IsDarbouxCalibratedAffine C' ∧
      h4IsCalibratedAffineFiniteRefinement C C' ref ∧
      (∀ a, C'.U a = V (ref a)) ∧
      (∀ a b, C'.O a b = {y ∈ C.O (ref a) (ref b) | y ∈ V (ref a) ∧ C.phi (ref a) (ref b) y ∈ V (ref b)}) ∧
      (∀ a b, C'.phi a b = C.phi (ref a) (ref b)) ∧
      (∀ a b, C'.c a b = C.c (ref a) (ref b)) ∧ (∀ a b, C'.a a b = C.a (ref a) (ref b)) ∧
      h_to.base = id ∧ h_from.base = id ∧
      IsCalibratedAffineComparison C C' h_to ∧ IsCalibratedAffineComparison C' C h_from ∧
      CalibratedAffineComparisonGermEq C C (h4CompAffHom C' h_to h_from) (idCalibratedAffineHom C) ∧
      CalibratedAffineComparisonGermEq C' C' (h4CompAffHom C h_from h_to) (idCalibratedAffineHom C') ∧
      W_sky ∈ 𝓝 (0 : MPt) ∧ IsOpen W_sky ∧
      (∀ x ∈ W_sky, ∀ (a b : Bool) (q : ℂ × ℂ), ∃ i, modPatch i = (a, b) ∧ AtlasInChart C'.O (C'.Q x a b q) i) ∧
      (∀ a : Fin n,
        let σ := modPatch a
        let D_a := {p : MPt × (ℂ × ℂ) | p.1 ∈ W_sky ∧ AtlasInChart C'.O (C'.Q p.1 σ.1 σ.2 p.2) a}
        IsOpen D_a ∧ AnalyticOnNhd ℂ (fun p => skyFrame p.1 a p.2) D_a ∧ ∀ p ∈ D_a, skyFrame p.1 a p.2 ≠ 0) ∧
      (∀ x : MPt, ∀ a b : Fin n, ∀ q : ℂ × ℂ, x ∈ W_sky →
        let σ := modPatch a
        let τ := modPatch b
        (σ.1 ≠ τ.1 → q.1 ≠ 0) → (σ.2 ≠ τ.2 → q.2 ≠ 0) →
        AtlasInChart C'.O (C'.Q x σ.1 σ.2 q) a → AtlasInChart C'.O (C'.Q x σ.1 σ.2 q) b →
        C'.c a b (atlasCoord C'.phi (C'.Q x σ.1 σ.2 q) a) * skyFrame x a q =
          h4P1RootTrans σ τ q * skyFrame x b (p1p1Coord σ τ q))

end ProjectiveTwistorEinsteinGerms.Cards

end
