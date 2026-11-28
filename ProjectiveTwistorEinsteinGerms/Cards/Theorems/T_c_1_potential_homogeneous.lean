module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_c_1_potential

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- Homogeneity of the explicit potential of Lemma C.1 (`ε = ±1`): if `S` is entire, symmetric,
conserved and homogeneous of degree `d` (`S(w x) = w^d S(x)` for all `w ∈ ℂ`), then
`G S = c1Potential ε S` is entire and homogeneous of degree `d + 2`. -/
def T_c_1_potential_homogeneous : Prop :=
  ∀ ε : ℂ, (ε = 1 ∨ ε = -1) →
    ∀ (d : ℕ) (S : C1Field), Differentiable ℂ S → IsC1Symmetric S Set.univ →
      IsC1Conserved ε S Set.univ → (∀ (w : ℂ) (x : C1Pt), S (w • x) = w ^ d • S x) →
        Differentiable ℂ (c1Potential ε S) ∧
          ∀ (w : ℂ) (x : C1Pt), c1Potential ε S (w • x) = w ^ (d + 2) • c1Potential ε S x

end ProjectiveTwistorEinsteinGerms.Cards
