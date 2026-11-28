module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_jet_holomorphic

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open ProjectiveTwistorEinsteinGerms.Amplitude

/-- Coefficients of a product in `A_N`: for `k ≤ N`,
`[ε^k](a b) = Σ_{j≤k} [ε^j]a · [ε^{k-j}]b`. -/
def T_5_jet_coeff_mul : Prop :=
  ∀ (N : ℕ) (a b : JetAlgebra N) (k : ℕ), k ≤ N →
    jetCoeff N (a * b) k =
      ∑ j ∈ Finset.range (k + 1), jetCoeff N a j * jetCoeff N b (k - j)

end ProjectiveTwistorEinsteinGerms.Cards
