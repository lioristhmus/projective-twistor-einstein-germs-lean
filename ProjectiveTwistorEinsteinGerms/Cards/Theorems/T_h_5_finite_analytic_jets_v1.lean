module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_5_finite_analytic_jets_v1

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards
open scoped Topology

/-- Finite analytic jets determine values, partial derivatives, and
compositions of the relevant order. -/
def T_h_5_finite_analytic_jets_v1 : Prop :=
  ∀ (E F G : Type) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup G] [NormedSpace ℂ G] [CompleteSpace G],
    (∀ k (x : E) (f g : E → F), h5JetEq k x f g → f x = g x) ∧
    (∀ k (x : E) (f g : E → F), AnalyticAt ℂ f x → f =ᶠ[𝓝 x] g → h5JetEq k x f g) ∧
    (∀ k (x v : E) (f g : E → F), h5JetEq (k+1) x f g →
      h5JetEq k x (fun u => fderiv ℂ f u v) (fun u => fderiv ℂ g u v)) ∧
    (∀ k (x : E) (f f' : E → F) (g g' : F → G),
      h5JetEq k x f f' → h5JetEq k (f x) g g' →
        h5JetEq k x (g ∘ f) (g' ∘ f')) ∧
    (∀ k (x : E) (f f' : E → F) (g g' : E → G),
      h5JetEq k x f f' → h5JetEq k x g g' →
      h5JetEq k x (fun u => (f u,g u)) (fun u => (f' u,g' u)))

end ProjectiveTwistorEinsteinGerms.Cards
end
