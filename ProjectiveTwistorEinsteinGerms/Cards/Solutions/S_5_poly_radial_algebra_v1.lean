module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_poly_radial_algebra

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent

theorem S_5_poly_radial_algebra_v1.bianchiL (C : D5Tensor4)
    (hS1 : ∀ a b c d, C b a c d = -C a b c d) (hS2 : ∀ a b c d, C c d a b = C a b c d)
    (hS3 : ∀ a b c d, C a b c d + C b c a d + C c a b d = 0) (x y z w : Index) :
    C x y z w + C x z w y + C x w y z = 0 := by
  linear_combination -(hS3 y z w x) + hS2 w x y z + hS2 y x z w + hS2 z x w y +
    hS1 x w y z + hS1 x y z w + hS1 x z w y

theorem S_5_poly_radial_algebra_v1.const (C : D5Tensor4)
    (hS1 : ∀ a b c d, C b a c d = -C a b c d) (hS1b : ∀ a b c d, C a b d c = -C a b c d)
    (hS2 : ∀ a b c d, C c d a b = C a b c d)
    (hS3 : ∀ a b c d, C a b c d + C b c a d + C c a b d = 0) (a b c d : Index) :
    C c b a d + C a b c d + (C d a b c + C b a d c) - (C d b a c + C a b d c) -
        (C c a b d + C b a c d) = 6 * C a b c d := by
  have S1 : ∀ x y z w, C x y z w = -C y x z w := fun x y z w => hS1 y x z w
  have S1b : ∀ x y z w, C x y z w = -C x y w z := fun x y z w => hS1b x y w z
  have S2 : ∀ x y z w, C x y z w = C z w x y := fun x y z w => hS2 z w x y
  have S3 := S_5_poly_radial_algebra_v1.bianchiL C hS1 hS2 hS3
  linear_combination 2 * S1b a d b c - 2 * S3 a b c d + 2 * S2 c b a d - 2 * S2 d b a c +
    S1 b a d c - S1b a b d c - S1b a b d c - S1 b a c d + S2 d a b c + S1 b c d a -
    S1b c b d a - S2 c a b d - S1 b d c a + S1b d b c a

theorem S_5_poly_radial_algebra_v1.linear (C : D5Tensor4)
    (hS1 : ∀ a b c d, C b a c d = -C a b c d) (hS1b : ∀ a b c d, C a b d c = -C a b c d)
    (hS2 : ∀ a b c d, C c d a b = C a b c d)
    (hS3 : ∀ a b c d, C a b c d + C b c a d + C c a b d = 0)
    (YB : ∀ e x y z w, d5PD e (C x y z w) + d5PD x (C y e z w) + d5PD y (C e x z w) = 0)
    (a b c d p : Index) :
    d5PD a (C c b p d) + d5PD c (C a b p d) + d5PD a (C p b c d) + d5PD c (C p b a d) +
        (d5PD b (C d a p c) + d5PD d (C b a p c) + d5PD b (C p a d c) +
          d5PD d (C p a b c)) -
        (d5PD a (C d b p c) + d5PD d (C a b p c) + d5PD a (C p b d c) +
          d5PD d (C p b a c)) -
        (d5PD b (C c a p d) + d5PD c (C b a p d) + d5PD b (C p a c d) +
          d5PD c (C p a b d)) =
      6 * d5PD p (C a b c d) := by
  have Y1 : ∀ e x y z w, d5PD e (C x y z w) = -d5PD e (C y x z w) := by
    intro e x y z w
    rw [hS1 y x z w, map_neg]
  have Y1b : ∀ e x y z w, d5PD e (C x y z w) = -d5PD e (C x y w z) := by
    intro e x y z w
    rw [hS1b x y w z, map_neg]
  have Y2 : ∀ e x y z w, d5PD e (C x y z w) = d5PD e (C z w x y) := by
    intro e x y z w
    rw [hS2 z w x y]
  have Y3 : ∀ e x y z w, d5PD e (C x y z w) + d5PD e (C x z w y) + d5PD e (C x w y z) = 0 := by
    intro e x y z w
    rw [← map_add, ← map_add, S_5_poly_radial_algebra_v1.bianchiL C hS1 hS2 hS3, map_zero]
  have stepL : ∀ a b c d : Index,
      d5PD a (C c b p d) + d5PD c (C a b p d) + d5PD a (C p b c d) + d5PD c (C p b a d) =
        2 * d5PD p (C a b c d) + 2 * d5PD p (C a d c b) - d5PD b (C a p c d) -
          d5PD b (C c p a d) - d5PD d (C a p c b) - d5PD d (C c p a b) := by
    intro a b c d
    linear_combination YB a p b c d - Y1 p b a c d + YB c p b a d - Y1 p b c a d +
      Y2 p c b a d + Y2 a c b p d + YB a p d c b - Y1 p d a c b + Y2 c a b p d +
      YB c p d a b - Y1 p d c a b + Y2 p c d a b
  have q1 : d5PD p (C b a d c) = d5PD p (C a b c d) := by
    linear_combination Y1 p b a d c - Y1b p a b d c
  have q4 : d5PD p (C b c d a) = d5PD p (C a d c b) := by
    linear_combination Y2 p b c d a + Y1 p d a b c - Y1b p a d b c
  have q5 : d5PD p (C b d c a) = d5PD p (C a c d b) := by
    linear_combination Y2 p b d c a + Y1 p c a b d - Y1b p a c b d
  have tb : d5PD b (C c p a d) = d5PD b (C d p a c) + d5PD b (C a p c d) := by
    linear_combination Y2 b c p a d + Y1b b a d c p - Y2 b d p a c - Y3 b a p c d
  have ta : d5PD a (C d p b c) = d5PD a (C c p b d) + d5PD a (C b p d c) := by
    linear_combination Y2 a d p b c + Y1b a b c d p - Y2 a c p b d - Y3 a b p d c
  have td : d5PD d (C a p c b) = d5PD d (C b p c a) + d5PD d (C c p a b) := by
    linear_combination Y1b d a p c b - Y2 d b p c a - Y1 d c a b p + Y1b d a c b p -
      Y2 d c p a b - Y3 d a b c p
  have tc : d5PD c (C b p d a) = d5PD c (C a p d b) + d5PD c (C d p b a) := by
    linear_combination Y1b c b p d a - Y2 c a p d b - Y1 c d b a p + Y1b c b d a p -
      Y2 c d p b a - Y3 c b a d p
  have w1 : d5PD b (C a p c d) + d5PD a (C b p d c) = d5PD p (C a b c d) := by
    linear_combination YB b a p c d - Y1 a p b c d + Y1b a b p c d - Y1 p b a c d
  have w2 : d5PD d (C c p a b) + d5PD c (C d p b a) = d5PD p (C a b c d) := by
    linear_combination YB d c p a b - Y1 c p d a b + Y1b c d p a b - Y1 p d c a b +
      Y2 p c d a b
  linear_combination stepL a b c d + stepL b a d c - stepL a b d c - stepL b a c d +
    2 * q1 + 2 * q4 - 2 * Y1b p a b d c - 2 * Y1 p b a c d - 2 * q5 - 4 * Y3 p a b c d +
    4 * Y1b p a d b c - 3 * w1 - 3 * w2 - ta - tb - tc - td + Y1b b a p d c +
    Y1b a b p c d + Y1b d c p b a + Y1b c d p a b

theorem S_5_poly_radial_algebra_v1.quadratic (C : D5Tensor4)
    (hS1 : ∀ a b c d, C b a c d = -C a b c d) (hS1b : ∀ a b c d, C a b d c = -C a b c d)
    (hS2 : ∀ a b c d, C c d a b = C a b c d)
    (hDB : ∀ e x y z w, d5PD e (C x y z w) + d5PD x (C y e z w) + d5PD y (C e x z w) = 0)
    (a b c d p q : Index) :
    d5PD a (d5PD c (C p b q d)) + d5PD b (d5PD d (C p a q c)) -
        d5PD a (d5PD d (C p b q c)) - d5PD b (d5PD c (C p a q d)) =
      d5PD p (d5PD q (C a b c d)) := by
  have Z1 : ∀ e f x y z w, d5PD e (d5PD f (C x y z w)) = -d5PD e (d5PD f (C y x z w)) := by
    intro e f x y z w
    rw [hS1 y x z w, map_neg, map_neg]
  have Z1b : ∀ e f x y z w, d5PD e (d5PD f (C x y z w)) = -d5PD e (d5PD f (C x y w z)) := by
    intro e f x y z w
    rw [hS1b x y w z, map_neg, map_neg]
  have Z2 : ∀ e f x y z w, d5PD e (d5PD f (C x y z w)) = d5PD e (d5PD f (C z w x y)) := by
    intro e f x y z w
    rw [hS2 z w x y]
  have Zc : ∀ e f (X : D5Poly), d5PD e (d5PD f X) = d5PD f (d5PD e X) := fun e f X =>
    MvPolynomial.pderiv_comm e f X
  have ZB : ∀ g e x y z w, d5PD g (d5PD e (C x y z w)) + d5PD g (d5PD x (C y e z w)) +
      d5PD g (d5PD y (C e x z w)) = 0 := by
    intro g e x y z w
    rw [← map_add, ← map_add, hDB, map_zero]
  have stepI : ∀ a b c d : Index, d5PD a (d5PD c (C p b q d)) =
      d5PD p (d5PD q (C a b c d)) - d5PD q (d5PD b (C a p c d)) -
        d5PD a (d5PD d (C c q p b)) := by
    intro a b c d
    linear_combination Z2 a c p b q d + ZB a c q d p b - Z1 a q d c p b + Z2 a q c d p b +
      Zc a q (C p b c d) + ZB q a p b c d - Z1 q p b a c d + Zc q p (C a b c d)
  have hB1 : d5PD p (d5PD q (C b a d c)) = d5PD p (d5PD q (C a b c d)) := by
    linear_combination Z1 p q b a d c - Z1b p q a b d c
  have hB6 : d5PD q (d5PD b (C a p c d)) - d5PD q (d5PD a (C b p c d)) =
      d5PD p (d5PD q (C a b c d)) := by
    linear_combination -ZB q p a b c d + Z1 q b p a c d + Zc q p (C a b c d)
  have hB7 : d5PD a (d5PD d (C c q p b)) = -d5PD a (d5PD d (C p b q c)) := by
    linear_combination Z2 a d c q p b + Z1b a d p b c q
  have hB8 : d5PD b (d5PD c (C d q p a)) = -d5PD b (d5PD c (C p a q d)) := by
    linear_combination Z2 b c d q p a + Z1b b c p a d q
  have hB9 : d5PD a (d5PD c (C d q p b)) = -d5PD a (d5PD c (C p b q d)) := by
    linear_combination Z2 a c d q p b + Z1b a c p b d q
  have hB10 : d5PD b (d5PD d (C c q p a)) = -d5PD b (d5PD d (C p a q c)) := by
    linear_combination Z2 b d c q p a + Z1b b d p a c q
  have h2 : (d5PD a (d5PD c (C p b q d)) + d5PD b (d5PD d (C p a q c)) -
        d5PD a (d5PD d (C p b q c)) - d5PD b (d5PD c (C p a q d))) +
      (d5PD a (d5PD c (C p b q d)) + d5PD b (d5PD d (C p a q c)) -
        d5PD a (d5PD d (C p b q c)) - d5PD b (d5PD c (C p a q d))) =
      d5PD p (d5PD q (C a b c d)) + d5PD p (d5PD q (C a b c d)) := by
    linear_combination stepI a b c d + stepI b a d c - stepI a b d c - stepI b a c d + hB1 -
      Z1b p q a b d c - Z1 p q b a c d - Z1b q a b p d c + Z1b q b a p d c - 2 * hB6 - hB7 -
      hB8 + hB9 + hB10
  linear_combination (norm := module) (1 / 2 : ℂ) • h2

theorem S_5_poly_radial_algebra_v1 : T_5_poly_radial_algebra := by
  intro C hS1 hS1b hS2 hS3 hDB
  exact ⟨S_5_poly_radial_algebra_v1.const C hS1 hS1b hS2 hS3,
    S_5_poly_radial_algebra_v1.linear C hS1 hS1b hS2 hS3 hDB,
    S_5_poly_radial_algebra_v1.quadratic C hS1 hS1b hS2 hDB⟩

end ProjectiveTwistorEinsteinGerms.Cards
