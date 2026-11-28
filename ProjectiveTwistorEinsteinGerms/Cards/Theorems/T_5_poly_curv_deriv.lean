module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_symbol_maps

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- Derivative of a flat Weyl polynomial: if the jet `J` of order `s + 1` is symmetric in its
derivative slots, then `∂_e C_J(x)_abcd = C_{J(e,·)}(x)_abcd`, where
`C_J(x) = (1/r!) Σ_v J(v) x^{v_1} ⋯ x^{v_r}` and `J(e,·)(u) = J(e, u_1, …, u_s)`. -/
def T_5_poly_curv_deriv : Prop :=
  ∀ (s : ℕ) (J : HighestCurvature.Jet (s + 1)),
    (∀ (σ : Equiv.Perm (Fin (s + 1))) v, J (v ∘ σ) = J v) →
    ∀ (e a b c d : FixedTangent.Index),
      d5PD e (d5CurvPoly (s + 1) J a b c d) = d5CurvPoly s (fun u => J (Fin.cons e u)) a b c d

end ProjectiveTwistorEinsteinGerms.Cards
