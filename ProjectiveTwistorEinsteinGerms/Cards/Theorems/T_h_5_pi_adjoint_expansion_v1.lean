module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_5_pi_adjoint_coefficients_v1

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- Finite exponential of the two-step mixed-derivative recurrence. Its
input is the normal-symbol π correction after momentum sign reversal,
and its output is the correction after the mixed derivatives are applied. -/
def T_h_5_pi_adjoint_expansion_v1 : Prop :=
  ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (L : Module.End ℂ V)
    (F : ℕ → ℕ → V) (a : ℤ),
    (∀ s j, L (F s j) = F (s+1) j + (2*(s : ℂ)+(j : ℂ)-2*(a : ℂ)) • F s (j+1)) →
    ∀ n : ℕ,
      (∑ b ∈ Finset.range (n+1),
        (h5PiBinom (a : ℂ) b / ((n-b).factorial : ℂ)) • (L^(n-b)) (F 0 b)) =
      ∑ s ∈ Finset.range (n+1),
        ((-1 : ℂ)^(n-s) * h5PiBinom ((a : ℂ)-(s : ℂ)) (n-s) / (s.factorial : ℂ)) • F s (n-s)

end ProjectiveTwistorEinsteinGerms.Cards
end
