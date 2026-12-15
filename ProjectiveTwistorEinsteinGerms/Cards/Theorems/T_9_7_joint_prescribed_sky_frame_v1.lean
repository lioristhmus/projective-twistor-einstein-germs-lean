module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4_op_equivalence_v1

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Set

/-- Construct the sky half-form frames jointly in the passive parameter,
point and angle. The prescribed parent has a fixed chart for each of the
four corners and for the normalization at (1,1). The determinant and all
normalizing evaluations are nonzero on that entire parent by completeness
of the Kodaira map. The overlap law uses the original contact multiplier. -/
def T_9_7_joint_prescribed_sky_frame_v1 : Prop :=
  ∀ {B : Type} [NormedAddCommGroup B] [NormedSpace ℂ B]
    {n : ℕ} (C : B → CalibratedAffineTuple (Fin n))
    (P : Set (B × MPt)) (patch : Fin n → P1P1Chart)
    (corner : P1P1Chart → Fin n) (one : Fin n),
    IsOpen P →
    (∀ p ∈ P, let A := C p.1
      (∃ Λ : ℂ, IsCalibratedAffineObject Λ A) ∧ h4IsDarbouxCalibratedAffine A ∧
      IsSkyAt A.O A.phi A.alpha A.c A.Q p.2 ∧
      (∀ b c q, ∃ i, AtlasInChart A.O (A.Q p.2 b c q) i) ∧
      (∀ σ : P1P1Chart, AtlasInChart A.O (A.Q p.2 σ.1 σ.2 (0,0)) (corner σ)) ∧
      AtlasInChart A.O (A.Q p.2 false false (1,1)) one) →
    let D := fun b c i => {u : (B × MPt) × (ℂ × ℂ) |
      u.1 ∈ P ∧ AtlasInChart (C u.1.1).O ((C u.1.1).Q u.1.2 b c u.2) i}
    (∀ b c i, IsOpen (D b c i) ∧ AnalyticOnNhd ℂ
      (fun u => atlasCoord (C u.1.1).phi ((C u.1.1).Q u.1.2 b c u.2) i) (D b c i)) →
    ∃ F : B → MPt → Fin n → ℂ × ℂ → ℂ,
      (∀ i, AnalyticOnNhd ℂ (fun u => F u.1.1 u.1.2 i u.2)
        (D (patch i).1 (patch i).2 i)) ∧
      (∀ s b c, IsAtlasHolOn (C s).O (C s).phi
        ({x | (s,x) ∈ P} ×ˢ Set.univ) (fun y => (C s).Q y.1 b c y.2)) ∧
      (∀ s x, (s,x) ∈ P → ∀ i q,
        AtlasInChart (C s).O ((C s).Q x (patch i).1 (patch i).2 q) i →
        AnalyticAt ℂ (fun p : MPt × (ℂ × ℂ) => F s p.1 i p.2) (x,q) ∧ F s x i q ≠ 0) ∧
      ∀ s x, (s,x) ∈ P → ∀ i j (q : ℂ × ℂ),
        let σ := patch i
        let τ := patch j
        (σ.1 ≠ τ.1 → q.1 ≠ 0) → (σ.2 ≠ τ.2 → q.2 ≠ 0) →
        AtlasInChart (C s).O ((C s).Q x σ.1 σ.2 q) i →
        AtlasInChart (C s).O ((C s).Q x σ.1 σ.2 q) j →
        (C s).c i j (atlasCoord (C s).phi ((C s).Q x σ.1 σ.2 q) i) * F s x i q =
          h4P1RootTrans σ τ q * F s x j (p1p1Coord σ τ q)

end ProjectiveTwistorEinsteinGerms.Cards

end
