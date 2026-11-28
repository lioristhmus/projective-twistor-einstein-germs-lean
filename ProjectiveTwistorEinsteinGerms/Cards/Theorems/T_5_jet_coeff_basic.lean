module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_jet_holomorphic

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open ProjectiveTwistorEinsteinGerms.Amplitude

/-- Basic coefficient calculus of `A_N`: `jetCoeff` is additive and `ℂ`-homogeneous,
vanishes above degree `N`, the constants and the powers `ε^j` (`j ≤ N`) have the expected
coefficients, and an element is determined by its coefficients of degree `≤ N`. -/
def T_5_jet_coeff_basic : Prop :=
  ∀ N : ℕ,
    (∀ (a b : JetAlgebra N) (k : ℕ), jetCoeff N (a + b) k = jetCoeff N a k + jetCoeff N b k) ∧
    (∀ (c : ℂ) (a : JetAlgebra N) (k : ℕ), jetCoeff N (c • a) k = c * jetCoeff N a k) ∧
    (∀ (a : JetAlgebra N) (k : ℕ), N < k → jetCoeff N a k = 0) ∧
    (∀ (c : ℂ) (k : ℕ),
      jetCoeff N (algebraMap ℂ (JetAlgebra N) c) k = if k = 0 then c else 0) ∧
    (∀ j k : ℕ, j ≤ N → jetCoeff N (parameter N ^ j) k = if k = j then 1 else 0) ∧
    (∀ a b : JetAlgebra N, (∀ k, k ≤ N → jetCoeff N a k = jetCoeff N b k) → a = b)

end ProjectiveTwistorEinsteinGerms.Cards
