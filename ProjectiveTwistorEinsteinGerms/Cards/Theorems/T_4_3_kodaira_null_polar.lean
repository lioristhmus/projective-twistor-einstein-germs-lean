module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_sky_incidence

@[expose] public section
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent Filter
open scoped Topology

/-- A Kodaira contact covector with a double zero on the actual regular
family of null directions is proportional to the polar by the same
symmetric metric. The normalised direction map has its source sky
coordinate as a local left inverse. -/
def T_4_3_kodaira_null_polar : Prop :=
  ∀ (M : MPt →L[ℂ] (MPt →L[ℂ] ℂ)) (K : (ℂ × ℂ) → (MPt →L[ℂ] ℂ))
    (V : (ℂ × ℂ) → MPt) (r : MPt → ℂ × ℂ) (z : ℂ × ℂ) (p : Index),
    (∀ u v, M u v = M v u) →
    DifferentiableAt ℂ K z → DifferentiableAt ℂ V z → DifferentiableAt ℂ r (V z) →
    (∀ᶠ w in 𝓝 z, r (V w) = w ∧ V w p = 1 ∧ K w (V w) = 0 ∧ M (V w) (V w) = 0) →
    (∀ a, fderiv ℂ (fun w => K w (V z)) z a = 0) → K z ≠ 0 → M (V z) ≠ 0 →
    ∃ μ : ℂ, μ ≠ 0 ∧ ∀ v, M (V z) v = μ * K z v

end ProjectiveTwistorEinsteinGerms.Cards
