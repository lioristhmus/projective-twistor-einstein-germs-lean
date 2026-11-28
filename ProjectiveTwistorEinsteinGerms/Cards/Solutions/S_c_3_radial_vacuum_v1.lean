module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_c_3_radial_vacuum
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_poly_radial_curvature
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_poly_curv_deriv
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_poly_euler

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent MvPolynomial

/-- `(1/r!) Σ_v G(v) x^{v_1} ⋯ x^{v_r}`. -/
def S_c_3_radial_vacuum_v1.cpoly (r : ℕ) (G : (Fin r → Index) → ℂ) : D5Poly :=
  ((Nat.factorial r : ℂ))⁻¹ • ∑ v : Fin r → Index, G v • ∏ i, (X (v i) : D5Poly)

theorem S_c_3_radial_vacuum_v1.curv_eq (r : ℕ) (J : HighestCurvature.Jet r) (a b c d : Index) :
    d5CurvPoly r J a b c d = S_c_3_radial_vacuum_v1.cpoly r (fun v => J v a b c d) := rfl

theorem S_c_3_radial_vacuum_v1.cpoly_neg (r : ℕ) (G : (Fin r → Index) → ℂ) :
    S_c_3_radial_vacuum_v1.cpoly r (fun v => -G v) = -S_c_3_radial_vacuum_v1.cpoly r G := by
  unfold S_c_3_radial_vacuum_v1.cpoly
  rw [← smul_neg, ← Finset.sum_neg_distrib]
  congr 1
  exact Finset.sum_congr rfl fun v _ => neg_smul _ _

theorem S_c_3_radial_vacuum_v1.cpoly_mul (r : ℕ) (z : ℂ) (G : (Fin r → Index) → ℂ) :
    S_c_3_radial_vacuum_v1.cpoly r (fun v => z * G v) = z • S_c_3_radial_vacuum_v1.cpoly r G := by
  unfold S_c_3_radial_vacuum_v1.cpoly
  simp only [mul_smul, ← Finset.smul_sum]
  exact smul_comm _ _ _

theorem S_c_3_radial_vacuum_v1.cpoly_sum (r : ℕ) (G : Index → (Fin r → Index) → ℂ) :
    ∑ i, S_c_3_radial_vacuum_v1.cpoly r (G i) =
      S_c_3_radial_vacuum_v1.cpoly r (fun v => ∑ i, G i v) := by
  unfold S_c_3_radial_vacuum_v1.cpoly
  rw [← Finset.smul_sum, Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Finset.sum_smul]

theorem S_c_3_radial_vacuum_v1.cpoly_zero (r : ℕ) :
    S_c_3_radial_vacuum_v1.cpoly r (fun _ => 0) = 0 := by
  unfold S_c_3_radial_vacuum_v1.cpoly
  simp only [zero_smul, Finset.sum_const_zero, smul_zero]

theorem S_c_3_radial_vacuum_v1.cpoly_add3 (r : ℕ) (G H K : (Fin r → Index) → ℂ) :
    S_c_3_radial_vacuum_v1.cpoly r G + S_c_3_radial_vacuum_v1.cpoly r H +
        S_c_3_radial_vacuum_v1.cpoly r K =
      S_c_3_radial_vacuum_v1.cpoly r (fun v => G v + H v + K v) := by
  unfold S_c_3_radial_vacuum_v1.cpoly
  rw [← smul_add, ← smul_add, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  simp only [add_smul]

theorem S_c_3_radial_vacuum_v1.curv_hom (r : ℕ) (J : HighestCurvature.Jet r)
    (a b c d : Index) : d5CurvPoly r J a b c d ∈ d5Hom r := by
  show (((Nat.factorial r : ℂ))⁻¹ •
    ∑ v : Fin r → Index, J v a b c d • ∏ i, (X (v i) : D5Poly)) ∈ d5Hom r
  refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun v _ => Submodule.smul_mem _ _ ?_)
  have h := IsHomogeneous.prod (Finset.univ : Finset (Fin r)) (fun i => (X (v i) : D5Poly))
    (fun _ => 1) (fun i _ => isHomogeneous_X ℂ (v i))
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at h
  exact h

theorem S_c_3_radial_vacuum_v1.curv0_pd (J : HighestCurvature.Jet 0) (e a b c d : Index) :
    d5PD e (d5CurvPoly 0 J a b c d) = 0 := by
  show pderiv e (((Nat.factorial 0 : ℂ))⁻¹ •
    ∑ v : Fin 0 → Index, J v a b c d • ∏ i, (X (v i) : D5Poly)) = 0
  rw [Derivation.map_smul, map_sum]
  simp only [Fin.prod_univ_zero, Derivation.map_smul, Derivation.map_one_eq_zero, smul_zero,
    Finset.sum_const_zero]

theorem S_c_3_radial_vacuum_v1.sum4 (g : Index → Index → Index → Index → D5Poly) :
    ∑ a, ∑ b, ∑ p, ∑ q, g a b p q = ∑ p, ∑ q, ∑ a, ∑ b, g a b p q :=
  calc ∑ a, ∑ b, ∑ p, ∑ q, g a b p q = ∑ a, ∑ p, ∑ b, ∑ q, g a b p q :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ p, ∑ a, ∑ b, ∑ q, g a b p q := Finset.sum_comm
    _ = ∑ p, ∑ a, ∑ q, ∑ b, g a b p q :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ p, ∑ q, ∑ a, ∑ b, g a b p q := Finset.sum_congr rfl fun _ _ => Finset.sum_comm

theorem S_c_3_radial_vacuum_v1.rearr (F : Index → Index → Index → Index → D5Poly) :
    ∑ a, ∑ b, metricInverse a b • ∑ p, (X p : D5Poly) * ∑ q, (X q : D5Poly) * F p a q b =
      ∑ p, (X p : D5Poly) * ∑ q, (X q : D5Poly) * ∑ a, ∑ b, metricInverse a b • F p a q b := by
  simp only [Finset.smul_sum, Finset.mul_sum, mul_smul_comm]
  exact S_c_3_radial_vacuum_v1.sum4 _

theorem S_c_3_radial_vacuum_v1.ricci_apply (h : D5Tensor) (b c : Index) :
    d5LinRicci h b c = ∑ a, ∑ d, metricInverse a d • d5LinRiemann h a b c d := by
  simp [d5LinRicci, d5Ev4, d5Ev2, d5Ev1]

theorem S_c_3_radial_vacuum_v1.trace_apply (X : D5Tensor) :
    d5Trace X = ∑ a, ∑ b, metricInverse a b • X a b := by
  simp [d5Trace, d5Ev2, d5Ev1]

theorem S_c_3_radial_vacuum_v1.alg (r : ℕ) (J : HighestCurvature.Jet r)
    (hJ : HighestCurvature.Compatible J) :
    (∀ a b c d, d5CurvPoly r J b a c d = -d5CurvPoly r J a b c d) ∧
    (∀ a b c d, d5CurvPoly r J a b d c = -d5CurvPoly r J a b c d) ∧
    (∀ a b c d, d5CurvPoly r J c d a b = d5CurvPoly r J a b c d) ∧
    (∀ a b c d,
      d5CurvPoly r J a b c d + d5CurvPoly r J b c a d + d5CurvPoly r J c a b d = 0) := by
  refine ⟨fun a b c d => ?_, fun a b c d => ?_, fun a b c d => ?_, fun a b c d => ?_⟩
  · rw [S_c_3_radial_vacuum_v1.curv_eq, S_c_3_radial_vacuum_v1.curv_eq,
      ← S_c_3_radial_vacuum_v1.cpoly_neg]
    congr 1
    funext v
    exact (hJ.algebraic v).first_swap a b c d
  · rw [S_c_3_radial_vacuum_v1.curv_eq, S_c_3_radial_vacuum_v1.curv_eq,
      ← S_c_3_radial_vacuum_v1.cpoly_neg]
    congr 1
    funext v
    exact (hJ.algebraic v).last_swap a b c d
  · rw [S_c_3_radial_vacuum_v1.curv_eq, S_c_3_radial_vacuum_v1.curv_eq]
    congr 1
    funext v
    exact (hJ.algebraic v).pair_swap a b c d
  · rw [S_c_3_radial_vacuum_v1.curv_eq, S_c_3_radial_vacuum_v1.curv_eq,
      S_c_3_radial_vacuum_v1.curv_eq, S_c_3_radial_vacuum_v1.cpoly_add3,
      ← S_c_3_radial_vacuum_v1.cpoly_zero r]
    congr 1
    funext v
    exact (hJ.algebraic v).bianchi a b c d

theorem S_c_3_radial_vacuum_v1.db (hCD : T_5_poly_curv_deriv) (r : ℕ)
    (J : HighestCurvature.Jet r) (hJ : HighestCurvature.Compatible J) (e x y z w : Index) :
    d5PD e (d5CurvPoly r J x y z w) + d5PD x (d5CurvPoly r J y e z w) +
      d5PD y (d5CurvPoly r J e x z w) = 0 := by
  cases r with
  | zero =>
    rw [S_c_3_radial_vacuum_v1.curv0_pd, S_c_3_radial_vacuum_v1.curv0_pd,
      S_c_3_radial_vacuum_v1.curv0_pd, add_zero, add_zero]
  | succ s =>
    rw [hCD s J hJ.derivative_perm e x y z w, hCD s J hJ.derivative_perm x y e z w,
      hCD s J hJ.derivative_perm y e x z w, S_c_3_radial_vacuum_v1.curv_eq,
      S_c_3_radial_vacuum_v1.curv_eq, S_c_3_radial_vacuum_v1.curv_eq,
      S_c_3_radial_vacuum_v1.cpoly_add3, ← S_c_3_radial_vacuum_v1.cpoly_zero s]
    congr 1
    funext u
    have hB := hJ.bianchi 0 (Fin.cons e u) e x y z w
    simp only [Fin.update_cons_zero] at hB
    exact hB

theorem S_c_3_radial_vacuum_v1.radial_eq (r : ℕ) (J : HighestCurvature.Jet r)
    (hS2 : ∀ a b c d, d5CurvPoly r J c d a b = d5CurvPoly r J a b c d) (a b : Index) :
    ((((r + 2) * (r + 3) : ℕ) : ℂ))⁻¹ • ∑ p, ∑ q, (X p * X q : D5Poly) *
        (d5CurvPoly r J q b p a + d5CurvPoly r J q a p b) =
      ((2 : ℂ) * ((((r + 2) * (r + 3) : ℕ) : ℂ))⁻¹) •
        ∑ p, (X p : D5Poly) * ∑ q, (X q : D5Poly) * d5CurvPoly r J p a q b := by
  have e1 : ∑ p, ∑ q, (X p * X q : D5Poly) * d5CurvPoly r J q b p a =
      ∑ p, (X p : D5Poly) * ∑ q, (X q : D5Poly) * d5CurvPoly r J p a q b := by
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [hS2 p a q b, mul_assoc]
  have e2 : ∑ p, ∑ q, (X p * X q : D5Poly) * d5CurvPoly r J q a p b =
      ∑ p, (X p : D5Poly) * ∑ q, (X q : D5Poly) * d5CurvPoly r J p a q b := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    ring
  have e3 : ∑ p, ∑ q, (X p * X q : D5Poly) *
      (d5CurvPoly r J q b p a + d5CurvPoly r J q a p b) =
      ∑ p, ∑ q, (X p * X q : D5Poly) * d5CurvPoly r J q b p a +
        ∑ p, ∑ q, (X p * X q : D5Poly) * d5CurvPoly r J q a p b := by
    simp only [mul_add, Finset.sum_add_distrib]
  rw [e3, e1, e2]
  module

theorem S_c_3_radial_vacuum_v1.scal (N : ℂ) (hN : N ≠ 0) : (2 : ℂ) * N⁻¹ * (N / 2) = 1 := by
  have h2 : (2 : ℂ) ≠ 0 := two_ne_zero
  rw [div_eq_mul_inv]
  calc (2 : ℂ) * N⁻¹ * (N * 2⁻¹) = (N⁻¹ * N) * (2 * 2⁻¹) := by ring
    _ = 1 := by rw [inv_mul_cancel₀ hN, mul_inv_cancel₀ h2, one_mul]

theorem S_c_3_radial_vacuum_v1 (hRC : T_5_poly_radial_curvature) (hCD : T_5_poly_curv_deriv)
    (hEul : T_5_poly_euler) : T_c_3_radial_vacuum := by
  intro r U
  have hJ : HighestCurvature.Compatible (HighestCurvature.ofInputs U.1 U.2) :=
    HighestCurvature.ofInputs_compatible U.1 U.2
  obtain ⟨hS1, hS1b, hS2, hS3⟩ := S_c_3_radial_vacuum_v1.alg r _ hJ
  have hEU : ∀ a b c d, ∑ p, (X p : D5Poly) *
      d5PD p (d5CurvPoly r (HighestCurvature.ofInputs U.1 U.2) a b c d) =
      (r : ℂ) • d5CurvPoly r (HighestCurvature.ofInputs U.1 U.2) a b c d := fun a b c d =>
    hEul r _ (S_c_3_radial_vacuum_v1.curv_hom r _ a b c d)
  have hR : ∀ a b c d, d5LinRiemann (fun u v => ∑ p, (X p : D5Poly) * ∑ q, (X q : D5Poly) *
      d5CurvPoly r (HighestCurvature.ofInputs U.1 U.2) p u q v) a b c d =
      ((((r + 2) * (r + 3) : ℕ) : ℂ) / 2) •
        d5CurvPoly r (HighestCurvature.ofInputs U.1 U.2) a b c d :=
    hRC r (fun a b c d => d5CurvPoly r (HighestCurvature.ofInputs U.1 U.2) a b c d) hS1 hS1b hS2
      hS3 (S_c_3_radial_vacuum_v1.db hCD r _ hJ) hEU
  have hN : ((((r + 2) * (r + 3) : ℕ) : ℂ)) ≠ 0 := Nat.cast_ne_zero.mpr (by positivity)
  have hv : d5RadialMetric r U = ((2 : ℂ) * ((((r + 2) * (r + 3) : ℕ) : ℂ))⁻¹) •
      (fun u v => ∑ p, (X p : D5Poly) * ∑ q, (X q : D5Poly) *
        d5CurvPoly r (HighestCurvature.ofInputs U.1 U.2) p u q v : D5Tensor) := by
    funext a b
    exact S_c_3_radial_vacuum_v1.radial_eq r _ hS2 a b
  have hRv : ∀ a b c d, d5LinRiemann (d5RadialMetric r U) a b c d =
      d5CurvPoly r (HighestCurvature.ofInputs U.1 U.2) a b c d := by
    intro a b c d
    rw [hv, map_smul]
    show ((2 : ℂ) * ((((r + 2) * (r + 3) : ℕ) : ℂ))⁻¹) •
      d5LinRiemann (fun u v => ∑ p, (X p : D5Poly) * ∑ q, (X q : D5Poly) *
        d5CurvPoly r (HighestCurvature.ofInputs U.1 U.2) p u q v) a b c d = _
    rw [hR a b c d, smul_smul]
    rw [S_c_3_radial_vacuum_v1.scal _ hN, one_smul]
  refine ⟨hRv, ?_, ?_⟩
  · funext b c
    rw [S_c_3_radial_vacuum_v1.ricci_apply]
    have hric : ∀ v : Fin r → Index, ∑ a, ∑ d, metricInverse a d *
        HighestCurvature.ofInputs U.1 U.2 v a b c d = 0 := fun v => hJ.ricci_zero v b c
    simp only [hRv, S_c_3_radial_vacuum_v1.curv_eq, ← S_c_3_radial_vacuum_v1.cpoly_mul,
      S_c_3_radial_vacuum_v1.cpoly_sum, hric, S_c_3_radial_vacuum_v1.cpoly_zero, Pi.zero_apply]
  · have inner : ∀ p q, ∑ a, ∑ b, metricInverse a b •
        d5CurvPoly r (HighestCurvature.ofInputs U.1 U.2) p a q b = 0 := by
      intro p q
      have hric : ∀ v : Fin r → Index, ∑ a, ∑ b, metricInverse a b *
          HighestCurvature.ofInputs U.1 U.2 v a p q b = 0 := fun v => hJ.ricci_zero v p q
      have hsw : ∀ a b, d5CurvPoly r (HighestCurvature.ofInputs U.1 U.2) p a q b =
          -d5CurvPoly r (HighestCurvature.ofInputs U.1 U.2) a p q b := fun a b => hS1 a p q b
      simp only [hsw, smul_neg, Finset.sum_neg_distrib, neg_eq_zero]
      simp only [S_c_3_radial_vacuum_v1.curv_eq, ← S_c_3_radial_vacuum_v1.cpoly_mul,
        S_c_3_radial_vacuum_v1.cpoly_sum, hric, S_c_3_radial_vacuum_v1.cpoly_zero]
    have htr : d5Trace (fun u v => ∑ p, (X p : D5Poly) * ∑ q, (X q : D5Poly) *
        d5CurvPoly r (HighestCurvature.ofInputs U.1 U.2) p u q v : D5Tensor) = 0 := by
      rw [S_c_3_radial_vacuum_v1.trace_apply, S_c_3_radial_vacuum_v1.rearr]
      simp only [inner, mul_zero, Finset.sum_const_zero]
    rw [hv, map_smul, htr, smul_zero]

end ProjectiveTwistorEinsteinGerms.Cards
