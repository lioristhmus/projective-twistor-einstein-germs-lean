module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_jet_holomorphic

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open ProjectiveTwistorEinsteinGerms.Amplitude

/-- The zero-new-coefficient lift `A_N → A_{N+1}`: it is a `ℂ`-linear section of the
restriction with the same coefficients; the restriction fibre over `a` is
`{lift a + c ε^{N+1}}` with unique `c`; the lift is multiplicative modulo `J = (ε^{N+1})`;
and it preserves holomorphy of functions. -/
def T_5_jet_lift : Prop :=
  ∀ N : ℕ,
    (∀ a : JetAlgebra N, restriction N (jetCoeffLift N a) = a) ∧
    (∀ (a : JetAlgebra N) (k : ℕ), jetCoeff (N + 1) (jetCoeffLift N a) k = jetCoeff N a k) ∧
    (∀ a b : JetAlgebra N, jetCoeffLift N (a + b) = jetCoeffLift N a + jetCoeffLift N b) ∧
    (∀ (c : ℂ) (a : JetAlgebra N), jetCoeffLift N (c • a) = c • jetCoeffLift N a) ∧
    (∀ (a : JetAlgebra N) (b : JetAlgebra (N + 1)),
      restriction N b = a ↔ ∃! c : ℂ, b = jetCoeffLift N a + c • highestGenerator N) ∧
    (∀ a b : JetAlgebra N,
      jetCoeffLift N a * jetCoeffLift N b - jetCoeffLift N (a * b) ∈ highestIdeal N) ∧
    (∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] (U : Set E)
      (f : E → JetAlgebra N), JetHolomorphicOn N f U →
        JetHolomorphicOn (N + 1) (fun x => jetCoeffLift N (f x)) U)

end ProjectiveTwistorEinsteinGerms.Cards
