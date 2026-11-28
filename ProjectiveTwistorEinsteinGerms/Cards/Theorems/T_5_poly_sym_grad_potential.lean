module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_flat_polynomials

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- For a polynomial one-form `V` (lowered components) whose coefficients are homogeneous of
degree `n` and harmonic (`Δ V_b = 0`), the symmetrized gradient `∂_b V_c + ∂_c V_b` is the
linearized Ricci tensor `𝖱(h)` of a symmetric two-tensor `h` with homogeneous coefficients of
degree `n + 1`. -/
def T_5_poly_sym_grad_potential : Prop :=
  ∀ (n : ℕ) (V : D5Vec), (∀ b, V b ∈ d5Hom n) → (∀ b, d5Lap (V b) = 0) →
    ∃ h : D5Tensor, (∀ a b, h a b ∈ d5Hom (n + 1)) ∧ (∀ a b, h a b = h b a) ∧
      d5LinRicci h = fun b c => d5PD b (V c) + d5PD c (V b)

end ProjectiveTwistorEinsteinGerms.Cards
