module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4_op_equivalence_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields MeasureTheory Filter Metric Set
open scoped Topology BigOperators Matrix

/-- The relative half-form on the same prescribed Darboux affine atlas,
with the existing sky points and the prescribed chart of their root. -/
def T_9_7_prescribed_sky_frame_v1 : Prop :=
  ∀ (Lam : ℂ) (n : ℕ) (C_Darb : CalibratedAffineTuple (Fin n)),
    IsCalibratedAffineObject Lam C_Darb → h4IsDarbouxCalibratedAffine C_Darb →
    ∀ (W_cov : Set MPt), IsOpen W_cov → (0 : MPt) ∈ W_cov →
    ∀ (modPatch : Fin n → P1P1Chart),
    (∀ x ∈ W_cov, ∀ (ab1 ab2 : Bool) (z : ℂ × ℂ),
      ∃ a : Fin n, modPatch a = (ab1, ab2) ∧ AtlasInChart C_Darb.O (C_Darb.Q x ab1 ab2 z) a) →
    ∃ (skyFrame : MPt → Fin n → ℂ × ℂ → ℂ) (W_sky : Set MPt),
      W_sky ∈ 𝓝 (0 : MPt) ∧ IsOpen W_sky ∧
      (∀ x ∈ W_sky, ∀ (ab1 ab2 : Bool) (z : ℂ × ℂ),
        ∃ a : Fin n, modPatch a = (ab1, ab2) ∧ AtlasInChart C_Darb.O (C_Darb.Q x ab1 ab2 z) a) ∧
      (∀ a : Fin n,
        let σ := modPatch a
        let D_a : Set (MPt × (ℂ × ℂ)) :=
          {p | p.1 ∈ W_sky ∧ AtlasInChart C_Darb.O (C_Darb.Q p.1 σ.1 σ.2 p.2) a}
        IsOpen D_a ∧
        AnalyticOnNhd ℂ (fun p : MPt × (ℂ × ℂ) => skyFrame p.1 a p.2) D_a ∧
        ∀ p ∈ D_a, skyFrame p.1 a p.2 ≠ 0) ∧
      (∀ (x : MPt) (a b : Fin n) (q : ℂ × ℂ),
        x ∈ W_sky →
        let σ := modPatch a
        let τ := modPatch b
        (σ.1 ≠ τ.1 → q.1 ≠ 0) → (σ.2 ≠ τ.2 → q.2 ≠ 0) →
        AtlasInChart C_Darb.O (C_Darb.Q x σ.1 σ.2 q) a →
        AtlasInChart C_Darb.O (C_Darb.Q x σ.1 σ.2 q) b →
        C_Darb.c a b (atlasCoord C_Darb.phi (C_Darb.Q x σ.1 σ.2 q) a) * skyFrame x a q =
          h4P1RootTrans σ τ q * skyFrame x b (p1p1Coord σ τ q))

end ProjectiveTwistorEinsteinGerms.Cards

end
