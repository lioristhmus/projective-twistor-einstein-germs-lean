module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_poly_radial_curvature
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_poly_radial_algebra

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent MvPolynomial

theorem S_5_poly_radial_curvature_v1.pd_lin (a : Index) (H : Index → D5Poly) :
    d5PD a (∑ q, (X q : D5Poly) * H q) = H a + ∑ q, (X q : D5Poly) * d5PD a (H q) := by
  show pderiv a (∑ q, (X q : D5Poly) * H q) = H a + ∑ q, (X q : D5Poly) * pderiv a (H q)
  simp only [map_sum, pderiv_mul, pderiv_X, Pi.single_apply, Finset.sum_add_distrib, ite_mul,
    one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

theorem S_5_poly_radial_curvature_v1.hess_W (a c : Index) (F : Index → Index → D5Poly) :
    d5PD a (d5PD c (∑ p, (X p : D5Poly) * ∑ q, (X q : D5Poly) * F p q)) =
      F c a + F a c + ∑ p, (X p : D5Poly) * (d5PD a (F c p) + d5PD a (F p c) +
          d5PD c (F a p) + d5PD c (F p a)) +
        ∑ p, (X p : D5Poly) * ∑ q, (X q : D5Poly) * d5PD a (d5PD c (F p q)) := by
  simp only [S_5_poly_radial_curvature_v1.pd_lin, map_add, mul_add, Finset.sum_add_distrib]
  abel

theorem S_5_poly_radial_curvature_v1.six (x : D5Poly) : (6 : D5Poly) * x = (6 : ℂ) • x := by
  rw [MvPolynomial.smul_eq_C_mul, map_ofNat]

theorem S_5_poly_radial_curvature_v1 (hA : T_5_poly_radial_algebra) :
    T_5_poly_radial_curvature := by
  intro r C hS1 hS1b hS2 hS3 hDB hEU a b c d
  obtain ⟨hK, hL, hQ⟩ := hA C hS1 hS1b hS2 hS3 hDB
  have h1 : d5PD a (d5PD c (∑ p, (X p : D5Poly) * ∑ q, (X q : D5Poly) * C p b q d)) =
      C c b a d + C a b c d + ∑ p, (X p : D5Poly) * (d5PD a (C c b p d) + d5PD a (C p b c d) +
          d5PD c (C a b p d) + d5PD c (C p b a d)) +
        ∑ p, (X p : D5Poly) * ∑ q, (X q : D5Poly) * d5PD a (d5PD c (C p b q d)) :=
    S_5_poly_radial_curvature_v1.hess_W a c (fun p q => C p b q d)
  have h2 : d5PD b (d5PD d (∑ p, (X p : D5Poly) * ∑ q, (X q : D5Poly) * C p a q c)) =
      C d a b c + C b a d c + ∑ p, (X p : D5Poly) * (d5PD b (C d a p c) + d5PD b (C p a d c) +
          d5PD d (C b a p c) + d5PD d (C p a b c)) +
        ∑ p, (X p : D5Poly) * ∑ q, (X q : D5Poly) * d5PD b (d5PD d (C p a q c)) :=
    S_5_poly_radial_curvature_v1.hess_W b d (fun p q => C p a q c)
  have h3 : d5PD a (d5PD d (∑ p, (X p : D5Poly) * ∑ q, (X q : D5Poly) * C p b q c)) =
      C d b a c + C a b d c + ∑ p, (X p : D5Poly) * (d5PD a (C d b p c) + d5PD a (C p b d c) +
          d5PD d (C a b p c) + d5PD d (C p b a c)) +
        ∑ p, (X p : D5Poly) * ∑ q, (X q : D5Poly) * d5PD a (d5PD d (C p b q c)) :=
    S_5_poly_radial_curvature_v1.hess_W a d (fun p q => C p b q c)
  have h4 : d5PD b (d5PD c (∑ p, (X p : D5Poly) * ∑ q, (X q : D5Poly) * C p a q d)) =
      C c a b d + C b a c d + ∑ p, (X p : D5Poly) * (d5PD b (C c a p d) + d5PD b (C p a c d) +
          d5PD c (C b a p d) + d5PD c (C p a b d)) +
        ∑ p, (X p : D5Poly) * ∑ q, (X q : D5Poly) * d5PD b (d5PD c (C p a q d)) :=
    S_5_poly_radial_curvature_v1.hess_W b c (fun p q => C p a q d)
  have hK6 : C c b a d + C a b c d + (C d a b c + C b a d c) - (C d b a c + C a b d c) -
      (C c a b d + C b a c d) = (6 : ℂ) • C a b c d := by
    rw [← S_5_poly_radial_curvature_v1.six]
    exact hK a b c d
  have hLin : ∑ p, (X p : D5Poly) * (d5PD a (C c b p d) + d5PD a (C p b c d) +
          d5PD c (C a b p d) + d5PD c (C p b a d)) +
        ∑ p, (X p : D5Poly) * (d5PD b (C d a p c) + d5PD b (C p a d c) +
          d5PD d (C b a p c) + d5PD d (C p a b c)) -
        ∑ p, (X p : D5Poly) * (d5PD a (C d b p c) + d5PD a (C p b d c) +
          d5PD d (C a b p c) + d5PD d (C p b a c)) -
        ∑ p, (X p : D5Poly) * (d5PD b (C c a p d) + d5PD b (C p a c d) +
          d5PD c (C b a p d) + d5PD c (C p a b d)) =
      (6 : ℂ) • ((r : ℂ) • C a b c d) := by
    have e : ∀ p, (X p : D5Poly) * (d5PD a (C c b p d) + d5PD a (C p b c d) +
          d5PD c (C a b p d) + d5PD c (C p b a d)) +
        (X p : D5Poly) * (d5PD b (C d a p c) + d5PD b (C p a d c) +
          d5PD d (C b a p c) + d5PD d (C p a b c)) -
        (X p : D5Poly) * (d5PD a (C d b p c) + d5PD a (C p b d c) +
          d5PD d (C a b p c) + d5PD d (C p b a c)) -
        (X p : D5Poly) * (d5PD b (C c a p d) + d5PD b (C p a c d) +
          d5PD c (C b a p d) + d5PD c (C p a b d)) =
        (X p : D5Poly) * (6 * d5PD p (C a b c d)) := fun p => by
      linear_combination (X p : D5Poly) * hL a b c d p
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
      Finset.sum_congr rfl fun p _ => e p]
    simp only [S_5_poly_radial_curvature_v1.six, mul_smul_comm, ← Finset.smul_sum, hEU]
  have hE2 : ∀ p, ∑ q, (X q : D5Poly) * d5PD p (d5PD q (C a b c d)) =
      ((r : ℂ) - 1) • d5PD p (C a b c d) := by
    intro p
    have h := congrArg (d5PD p) (hEU a b c d)
    rw [S_5_poly_radial_curvature_v1.pd_lin, map_smul] at h
    linear_combination (norm := module) h
  have hQuad : ∑ p, (X p : D5Poly) * ∑ q, (X q : D5Poly) * d5PD a (d5PD c (C p b q d)) +
        ∑ p, (X p : D5Poly) * ∑ q, (X q : D5Poly) * d5PD b (d5PD d (C p a q c)) -
        ∑ p, (X p : D5Poly) * ∑ q, (X q : D5Poly) * d5PD a (d5PD d (C p b q c)) -
        ∑ p, (X p : D5Poly) * ∑ q, (X q : D5Poly) * d5PD b (d5PD c (C p a q d)) =
      ((r : ℂ) - 1) • ((r : ℂ) • C a b c d) := by
    have hpq : ∀ p q, (X q : D5Poly) * d5PD a (d5PD c (C p b q d)) +
        (X q : D5Poly) * d5PD b (d5PD d (C p a q c)) -
        (X q : D5Poly) * d5PD a (d5PD d (C p b q c)) -
        (X q : D5Poly) * d5PD b (d5PD c (C p a q d)) =
        (X q : D5Poly) * d5PD p (d5PD q (C a b c d)) := fun p q => by
      linear_combination (X q : D5Poly) * hQ a b c d p q
    have e : ∀ p, (X p : D5Poly) * ∑ q, (X q : D5Poly) * d5PD a (d5PD c (C p b q d)) +
        (X p : D5Poly) * ∑ q, (X q : D5Poly) * d5PD b (d5PD d (C p a q c)) -
        (X p : D5Poly) * ∑ q, (X q : D5Poly) * d5PD a (d5PD d (C p b q c)) -
        (X p : D5Poly) * ∑ q, (X q : D5Poly) * d5PD b (d5PD c (C p a q d)) =
        (X p : D5Poly) * (((r : ℂ) - 1) • d5PD p (C a b c d)) := by
      intro p
      rw [← mul_add, ← mul_sub, ← mul_sub, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib,
        ← Finset.sum_sub_distrib, Finset.sum_congr rfl fun q _ => hpq p q, hE2 p]
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
      Finset.sum_congr rfl fun p _ => e p]
    simp only [mul_smul_comm, ← Finset.smul_sum, hEU]
  show (1 / 2 : ℂ) •
      (d5PD a (d5PD c (∑ p, (X p : D5Poly) * ∑ q, (X q : D5Poly) * C p b q d)) +
        d5PD b (d5PD d (∑ p, (X p : D5Poly) * ∑ q, (X q : D5Poly) * C p a q c)) -
        d5PD a (d5PD d (∑ p, (X p : D5Poly) * ∑ q, (X q : D5Poly) * C p b q c)) -
        d5PD b (d5PD c (∑ p, (X p : D5Poly) * ∑ q, (X q : D5Poly) * C p a q d))) = _
  rw [h1, h2, h3, h4]
  push_cast
  linear_combination (norm := module) (1 / 2 : ℂ) • hK6 + (1 / 2 : ℂ) • hLin +
    (1 / 2 : ℂ) • hQuad

end ProjectiveTwistorEinsteinGerms.Cards
