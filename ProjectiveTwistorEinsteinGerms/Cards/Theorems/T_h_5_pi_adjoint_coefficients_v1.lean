module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_5_pi_adjoint_coefficients_v1

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- Coefficient recurrence and finite end summation for intertwining the
complex-linear formal adjoint with the projective half-density substitution.
Integer degrees may have either sign. -/
def T_h_5_pi_adjoint_coefficients_v1 : Prop :=
  (∀ (a : ℂ) (b : ℕ), h5PiAdjPath a b 0 0 = 1) ∧
  (∀ (a : ℂ) (b s : ℕ),
      ((s : ℂ)+1) * h5PiAdjPath a b (s+1) 0 = h5PiAdjPath a b s 0) ∧
  (∀ (a : ℂ) (b t : ℕ),
      ((t : ℂ)+1) * h5PiAdjPath a b 0 (t+1) =
        ((b : ℂ)+(t : ℂ)-2*a) * h5PiAdjPath a b 0 t) ∧
  (∀ (a : ℂ) (b s t : ℕ),
      ((s : ℂ)+(t : ℂ)+2) * h5PiAdjPath a b (s+1) (t+1) =
        h5PiAdjPath a b s (t+1) +
          (2*((s : ℂ)+1)+(b : ℂ)+(t : ℂ)-2*a) * h5PiAdjPath a b (s+1) t) ∧
  ∀ (a : ℤ) (n : ℂ) (j : ℕ),
    h5PiAdjAlternating (a : ℂ) n j = h5PiBinom (n-(a : ℂ)) j

end ProjectiveTwistorEinsteinGerms.Cards
end
