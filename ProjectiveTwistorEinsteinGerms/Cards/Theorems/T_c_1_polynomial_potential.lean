module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_flat_polynomials

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- Existence consequence of Lemma C.1 for homogeneous polynomial sources (manuscript
2952–2954, 3014), transported to the spinor coordinates; weaker than Lemma C.1 (no fixed linear
`G`, no bound): a symmetric two-tensor `S` with homogeneous coefficients of degree `k` and
`∂^a S_ab = ½ ∂_b tr S` is `𝖱(h)` for a symmetric `h` with homogeneous coefficients of
degree `k + 2`. -/
def T_c_1_polynomial_potential : Prop :=
  ∀ (k : ℕ) (S : D5Tensor), (∀ a b, S a b ∈ d5Hom k) → (∀ a b, S a b = S b a) →
    (∀ b, d5Div S b = (1 / 2 : ℂ) • d5PD b (d5Trace S)) →
      ∃ h : D5Tensor, (∀ a b, h a b ∈ d5Hom (k + 2)) ∧ (∀ a b, h a b = h b a) ∧
        d5LinRicci h = S

end ProjectiveTwistorEinsteinGerms.Cards
