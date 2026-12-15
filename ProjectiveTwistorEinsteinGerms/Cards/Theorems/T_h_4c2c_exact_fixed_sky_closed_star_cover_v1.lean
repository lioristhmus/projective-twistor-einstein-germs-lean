module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4_op_equivalence_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology

/-- Finite closed-star balls at the fixed sky, with each incident pair
computed by the exact old contact transition between those two balls.
Both geometric and module-coordinate coverage refer to the original sky
and the same chosen balls. -/
def T_h_4c2c_exact_fixed_sky_closed_star_cover_v1 : Prop :=
  ∀ (Lam : ℂ) (n : ℕ) (C : CalibratedAffineTuple (Fin n))
    (patch : Fin n → P1P1Chart) (W : Set MPt) (ρ : Fin n → P9Pt → ℝ),
    IsCalibratedAffineObject Lam C → W ∈ 𝓝 (0 : MPt) →
    (∀ x ∈ W, ∀ (s t : Bool) (z : ℂ × ℂ), ∃ i : Fin n,
      let τ := patch i
      (s ≠ τ.1 → z.1 ≠ 0) ∧ (t ≠ τ.2 → z.2 ≠ 0) ∧
      AtlasInChart C.O (C.Q x τ.1 τ.2 (p1p1Coord (s, t) τ z)) i) →
    (∀ i s t z, AtlasInChart C.O (C.Q 0 s t z) i → 0 < ρ i (atlasCoord C.phi (C.Q 0 s t z) i)) →
    ∃ (m : ℕ) (ref : Fin m → Fin n) (center : Fin m → P9Pt) (rad : Fin m → ℝ),
      let U := fun a => Metric.ball (center a) (rad a)
      let B := fun a => Metric.closedBall (center a) (rad a)
      let O := fun a b => {y ∈ U a | y ∈ C.O (ref a) (ref b) ∧ C.phi (ref a) (ref b) y ∈ U b}
      (∀ a, 0 < rad a ∧ B a ⊆ C.U (ref a)) ∧
      (∀ s t z, ∃ a, AtlasInChart C.O (C.Q 0 s t z) (ref a) ∧ atlasCoord C.phi (C.Q 0 s t z) (ref a) ∈ U a) ∧
      (∀ (s t : Bool) (z : ℂ × ℂ), ∃ a,
        let τ := patch (ref a)
        let p := C.Q 0 τ.1 τ.2 (p1p1Coord (s, t) τ z)
        (s ≠ τ.1 → z.1 ≠ 0) ∧ (t ≠ τ.2 → z.2 ≠ 0) ∧
        AtlasInChart C.O p (ref a) ∧ atlasCoord C.phi p (ref a) ∈ U a) ∧
      ∀ a, ∃ (s t : Bool) (z : ℂ × ℂ), ∀ b, (O a b).Nonempty →
        let p := C.Q 0 s t z
        AtlasInChart C.O p (ref b) ∧ B b ⊆ Metric.ball (atlasCoord C.phi p (ref b))
          (ρ (ref b) (atlasCoord C.phi p (ref b)))

end ProjectiveTwistorEinsteinGerms.Cards

end
