module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_5_generated_clock_sky_retention_v1

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent Filter Set
open scoped Topology

/-- Theorem 9.12, J.6. Transport a lifted sky clock from a restriction
of an affine atlas to the two given representatives of the second ruling
in the larger atlas. The reading is holomorphic on each disc, agrees with
transport from every available restricted label and obeys the affine law
on the overlap. The given labels need only exist in the larger atlas. -/
def T_9_12_mixed_clock_transport_v1 : Prop :=
  ∀ (C : CalibratedAffineTuple K5Chart) (S : RayTuple K5Chart)
    (aS : K5Chart → K5Chart → P9Pt → ℂ),
    let O := S.2.1
    let φ := S.2.2.1
    let c := S.2.2.2.2.1
    IsSkyIncidence C.U C.O C.phi C.alpha C.c C.Q →
    IsCalibratedAffineSkyLift C.O C.phi C.c C.Q C.a C.tau →
    IsHoloAtlas 5 S.1 O φ →
    IsHoloContact S.1 O φ S.2.2.2.1 c →
    IsCalibratedAffineTorsor S.1 O φ c aS →
    (∀ i j, C.O i j ⊆ O i j) →
    (∀ i j, ∀ y ∈ C.O i j,
      C.phi i j y = φ i j y ∧ C.c i j y = c i j y ∧ C.a i j y = aS i j y) →
    ∀ᶠ x in 𝓝 (0 : MPt), ∀ (a₀ : Bool) (u : ℂ) (R : ℝ)
      (I : Bool → K5Chart) (z : Bool → ℂ → P9Pt),
      let U := {v : ℂ | ‖v‖ < R}
      let A := {v : ℂ | v ≠ 0 ∧ v ∈ U ∧ v⁻¹ ∈ U}
      let q := fun b v => C.Q x (!a₀) (!b) (-u,-v)
      (∀ b, ∀ v ∈ U, AtlasSame O φ (q b v) (I b,z b v)) →
      ∃ t : Bool → ℂ → ℂ,
        (∀ b, AnalyticOnNhd ℂ (t b) U) ∧
        (∀ b, ∀ v ∈ U, ∀ l, AtlasInChart C.O (q b v) l →
          let y := atlasCoord C.phi (q b v) l
          y ∈ O l (I b) ∧ φ l (I b) y = z b v ∧
          t b v = (c l (I b) y)⁻¹ * C.tau x (!a₀) (!b) (-u,-v) l + aS l (I b) y) ∧
        (∀ v ∈ A,
          AtlasSame O φ (I false,z false v) (I true,z true v⁻¹) ∧
          t true v⁻¹ = (c (I false) (I true) (z false v))⁻¹ * t false v +
            aS (I false) (I true) (z false v))

end ProjectiveTwistorEinsteinGerms.Cards
end
