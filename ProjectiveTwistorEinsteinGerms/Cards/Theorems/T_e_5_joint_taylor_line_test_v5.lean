module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_5_finite_analytic_jets_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_jet_truncation

@[expose] public section
noncomputable section
namespace ProjectiveTwistorEinsteinGerms.Cards

/-- Full holomorphic parameter jets, including all mixed derivatives, detected by
one-variable Taylor reduction on all affine lines through the chosen point. -/
def T_e_5_joint_taylor_line_test_v5 : Prop :=
  ∀ {P : Type} [NormedAddCommGroup P] [NormedSpace ℂ P] [FiniteDimensional ℂ P]
    (N : ℕ) (p : P) (f g : P → ℂ), AnalyticAt ℂ f p → AnalyticAt ℂ g p →
    (h5JetEq N p f g ↔ ∀ v : P,
      jetTrunc N (fun t : ℂ => f (p + t • v)) = jetTrunc N (fun t : ℂ => g (p + t • v)))

end ProjectiveTwistorEinsteinGerms.Cards
end
