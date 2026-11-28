module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_flat_polynomials

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- The radial-gauge curvature identity (manuscript C.3, 2910–2924), abstract form: let `C` be
a polynomial four-tensor with the algebraic symmetries of a curvature tensor, the differential
Bianchi identity, and Euler's identity `Σ_p x^p ∂_p C_abcd = r C_abcd`. Then for
`W_uv = Σ_p x^p Σ_q x^q C_puqv` the linearized curvature is
`R⁽¹⁾(W)_abcd = ((r+2)(r+3)/2) C_abcd`. -/
def T_5_poly_radial_curvature : Prop :=
  ∀ (r : ℕ) (C : D5Tensor4),
    (∀ a b c d, C b a c d = -C a b c d) → (∀ a b c d, C a b d c = -C a b c d) →
    (∀ a b c d, C c d a b = C a b c d) → (∀ a b c d, C a b c d + C b c a d + C c a b d = 0) →
    (∀ e x y z w, d5PD e (C x y z w) + d5PD x (C y e z w) + d5PD y (C e x z w) = 0) →
    (∀ a b c d, ∑ p, MvPolynomial.X p * d5PD p (C a b c d) = (r : ℂ) • C a b c d) →
    ∀ a b c d,
      d5LinRiemann (fun u v => ∑ p, MvPolynomial.X p * ∑ q, MvPolynomial.X q * C p u q v)
          a b c d =
        ((((r + 2) * (r + 3) : ℕ) : ℂ) / 2) • C a b c d

end ProjectiveTwistorEinsteinGerms.Cards
