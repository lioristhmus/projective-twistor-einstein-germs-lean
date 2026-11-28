module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_symbol_maps

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- Taylor coefficients of the flat Weyl polynomial: if the jet `J` is symmetric in its `r`
derivative slots, the `r`-th derivative `∂_{v_1} ⋯ ∂_{v_r}` of
`C(x)_abcd = (1/r!) Σ_w J(w)_abcd x^{w_1} ⋯ x^{w_r}` at `x = 0` is `J(v)_abcd`. -/
def T_5_symbol_curv_poly_jet : Prop :=
  ∀ (r : ℕ) (J : HighestCurvature.Jet r), (∀ (σ : Equiv.Perm (Fin r)) v, J (v ∘ σ) = J v) →
    ∀ (v : Fin r → FixedTangent.Index) (a b c d : FixedTangent.Index),
      MvPolynomial.constantCoeff (d5IterPD (List.ofFn v) (d5CurvPoly r J a b c d)) =
        J v a b c d

end ProjectiveTwistorEinsteinGerms.Cards
