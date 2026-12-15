module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_sky_incidence

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Filter
open scoped Topology

/-- The comparison formula for the contact Kodaira covector, in the actual dimensions,
holds for any differentiable angular lift. The angular derivative drops out because
the target sky is Legendrian (manuscript 613–615, 644). -/
def T_4_3_compared_kodaira_chain : Prop :=
  ∀ (q : MPt → (Fin 5 → ℂ)) (f : (Fin 5 → ℂ) → (Fin 5 → ℂ))
    (Q : MPt × (ℂ × ℂ) → (Fin 5 → ℂ)) (ψ : MPt → MPt) (a : MPt → ℂ × ℂ)
    (x : MPt) (α α' : (Fin 5 → ℂ) →L[ℂ] ℂ) (μ : ℂ),
    DifferentiableAt ℂ q x → DifferentiableAt ℂ f (q x) →
    DifferentiableAt ℂ Q (ψ x,a x) → DifferentiableAt ℂ ψ x → DifferentiableAt ℂ a x →
    (fun u => Q (ψ u,a u)) =ᶠ[𝓝 x] (fun u => f (q u)) →
    (∀ v, α' (fderiv ℂ f (q x) v) = μ * α v) →
    (∀ w, α' (fderiv ℂ (fun z => Q (ψ x,z)) (a x) w) = 0) →
    ∀ v, α' (fderiv ℂ (fun y => Q (y,a x)) (ψ x) (fderiv ℂ ψ x v)) =
      μ * α (fderiv ℂ q x v)

end ProjectiveTwistorEinsteinGerms.Cards
