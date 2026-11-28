module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_flat_polynomials

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- Three index identities used for the radial vacuum metric (manuscript C.3): for a polynomial
four-tensor `C` with the algebraic symmetries of a curvature tensor (antisymmetry in each pair,
pair symmetry, first Bianchi identity) and the differential Bianchi identity
`∂_e C_xyzw + ∂_x C_yezw + ∂_y C_exzw = 0`, (1) the constant terms of
`2 R⁽¹⁾(x^p x^q C_p·q·)` give `6 C_abcd`, (2) for each `p` the terms linear in `x^p` give
`6 ∂_p C_abcd`, and (3) for each `p, q` the terms quadratic in `x` give `∂_p ∂_q C_abcd`. -/
def T_5_poly_radial_algebra : Prop :=
  ∀ C : D5Tensor4,
    (∀ a b c d, C b a c d = -C a b c d) → (∀ a b c d, C a b d c = -C a b c d) →
    (∀ a b c d, C c d a b = C a b c d) → (∀ a b c d, C a b c d + C b c a d + C c a b d = 0) →
    (∀ e x y z w, d5PD e (C x y z w) + d5PD x (C y e z w) + d5PD y (C e x z w) = 0) →
    (∀ a b c d, C c b a d + C a b c d + (C d a b c + C b a d c) - (C d b a c + C a b d c) -
        (C c a b d + C b a c d) = 6 * C a b c d) ∧
    (∀ a b c d p,
        d5PD a (C c b p d) + d5PD c (C a b p d) + d5PD a (C p b c d) + d5PD c (C p b a d) +
            (d5PD b (C d a p c) + d5PD d (C b a p c) + d5PD b (C p a d c) +
              d5PD d (C p a b c)) -
            (d5PD a (C d b p c) + d5PD d (C a b p c) + d5PD a (C p b d c) +
              d5PD d (C p b a c)) -
            (d5PD b (C c a p d) + d5PD c (C b a p d) + d5PD b (C p a c d) +
              d5PD c (C p a b d)) =
          6 * d5PD p (C a b c d)) ∧
    (∀ a b c d p q,
        d5PD a (d5PD c (C p b q d)) + d5PD b (d5PD d (C p a q c)) -
            d5PD a (d5PD d (C p b q c)) - d5PD b (d5PD c (C p a q d)) =
          d5PD p (d5PD q (C a b c d)))

end ProjectiveTwistorEinsteinGerms.Cards
