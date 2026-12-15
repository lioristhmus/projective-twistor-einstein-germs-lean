module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_2_an49_ray_optics_defs_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_2_an17_optics_fields_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_2_an_ray_clock_defs_v1

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Set Metric

/-- The actual AN49 functions retained at a slice of the prescribed construction.
The optics fields are those of the same storage, including its velocity-unit and density data. -/
def HasAN49ClockReadout (e : K5Chart ≃ Bool × Bool)
    (F : Point → Matrix Index Index ℂ) (γ : Point → Point → ℂ → Point)
    (Y : StoredRayTuple ℂ) (S : RayTuple K5Chart) (T ρX ρ : ℝ)
    (cu : K5Chart → K5Chart → P9Pt → ℂˣ) : Prop :=
  0 < ρX ∧
  let X := an20Ray e F γ Y ρX
  let τ := an49HypHitTime e F γ ρ Y
  let Fm := fun (i _j : K5Chart) z => an49Fu e F γ ρX Y i z
  Y = an17Optics Y X τ Fm cu ∧
  match S with
  | (_, O, φ, _, c, _, _, _, _, _, _) =>
    ∀ i j, ∀ z ∈ O i j,
      let z' := φ i j z
      let Γ := an20PhysRay e F γ Y i z
      let Γ' := an20PhysRay e F γ Y j z'
      let t₀ := an35HypRoot e F γ ρ Y i j z
      let U := ball (0 : ℂ) ρX
      (cu i j z : ℂ) = c i j z ∧
      t₀ ∈ ball (0 : ℂ) (ρX / 3) ∧ ‖t₀‖ < T ∧
      Γ t₀ = hitBase (e j) (storedMoser Y j false z') ∧
      Γ' 0 = hitBase (e j) (storedMoser Y j false z') ∧
      DifferentiableOn ℂ (an20Rate Y Γ) U ∧
      (∀ t ∈ U, ‖an20Rate Y Γ t - 1‖ ≤ 1 / 2) ∧
      DifferentiableOn ℂ (an20Rate Y Γ') U ∧
      (∀ t ∈ U, ‖an20Rate Y Γ' t - 1‖ ≤ 1 / 2)

end ProjectiveTwistorEinsteinGerms.Cards
end
