module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_5_pi_adjoint_mixed_chain_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_d_1_analytic_graph_germs

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- The actual six partial derivatives in the normal adjoint's multi-index
sum give the divided powers of the mixed derivative on analytic germs. -/
def T_h_5_adjoint_mixed_powers_v1 : Prop :=
  ∀ (q : F1PhasePt) (f : F1PhasePt → ℂ), AnalyticAt ℂ f q → ∀ k : ℕ,
    f1MultiSum k (fun α => ((f1MultiFact α : ℂ))⁻¹ *
      f1IterP α (f1IterY α f) q) = (k.factorial : ℂ)⁻¹ * h5AdjMix^[k] f q

end ProjectiveTwistorEinsteinGerms.Cards
end
