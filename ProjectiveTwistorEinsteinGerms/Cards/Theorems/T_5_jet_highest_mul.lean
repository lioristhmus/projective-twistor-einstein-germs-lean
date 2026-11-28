module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_jet_holomorphic

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open ProjectiveTwistorEinsteinGerms.Amplitude

/-- Use of `𝔪J = 0` in the small extension `A_{N+1} → A_N`: a product of an element of `𝔪`
with an element of `J` vanishes; multiplication on `J` only sees the residue; and corrections
`1 + Δ` with `Δ ∈ J` compose additively, with inverse `1 - Δ`. -/
def T_5_jet_highest_mul : Prop :=
  ∀ N : ℕ,
    (∀ a b : JetAlgebra (N + 1), a ∈ parameterIdeal (N + 1) → b ∈ highestIdeal N →
      a * b = 0 ∧ b * a = 0) ∧
    (∀ c b : JetAlgebra (N + 1), b ∈ highestIdeal N → c * b = residue (N + 1) c • b) ∧
    (∀ b₁ b₂ : JetAlgebra (N + 1), b₁ ∈ highestIdeal N → b₂ ∈ highestIdeal N →
      (1 + b₁) * (1 + b₂) = 1 + (b₁ + b₂)) ∧
    (∀ b : JetAlgebra (N + 1), b ∈ highestIdeal N → (1 + b) * (1 - b) = 1)

end ProjectiveTwistorEinsteinGerms.Cards
