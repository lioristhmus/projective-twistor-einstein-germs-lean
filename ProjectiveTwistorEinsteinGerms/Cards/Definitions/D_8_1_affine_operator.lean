module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_1_contact_lifts

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- Tangent vector of the contact Hamiltonian field in the coordinates
`(w⁰, w¹, ϱ, s, ζ)` of §5. -/
def p81ContactVector (h : P9Pt → ℂ) (x : P9Pt) : P9Pt :=
  ![h x - x 2 * p9D 2 h x - x 3 * p9D 3 h x, p9D 2 h x,
    x 2 * p9D 0 h x - p9D 1 h x, x 3 * p9D 0 h x - p9D 4 h x, p9D 3 h x]

/-- The Darboux form `dw⁰ + ϱ dw¹ + s dζ` evaluated on a tangent vector. -/
def p81ContactForm (x v : P9Pt) : ℂ :=
  v 0 + x 2 * v 1 + x 3 * v 4

/-- Cartan's formula for the Lie derivative of the contact form. The last four terms are
`dα(X_h,v)` for `dα = dϱ ∧ dw¹ + ds ∧ dζ`. -/
def p81ContactLieDerivative (h : P9Pt → ℂ) (x v : P9Pt) : ℂ :=
  let X := p81ContactVector h x
  fderiv ℂ (fun y => p81ContactForm y (p81ContactVector h y)) x v +
    (X 2 * v 1 - v 2 * X 1) + (X 3 * v 4 - v 3 * X 4)

/-- The actual affine lift `X_h + (χ − h_{w⁰} τ)∂_τ` on the product chart. -/
def p81AffineVector (h χ : P9Pt → ℂ) (p : P9Pt × ℂ) : P9Pt × ℂ :=
  (p81ContactVector h p.1, χ p.1 - p9D 0 h p.1 * p.2)

/-- Directional derivation on a holomorphic function of both the base and affine coordinate. -/
def p81AffineOperator (h χ : P9Pt → ℂ) (f : P9Pt × ℂ → ℂ) (p : P9Pt × ℂ) : ℂ :=
  fderiv ℂ f p (p81AffineVector h χ p)

/-- The translation Hamiltonian of the commutator in §8.1. -/
def p81AffineBracketTranslation (h k χ ψ : P9Pt → ℂ) (x : P9Pt) : ℂ :=
  p9ContactField h ψ x - p9ContactField k χ x +
    p9D 0 h x * ψ x - p9D 0 k x * χ x

end ProjectiveTwistorEinsteinGerms.Cards
