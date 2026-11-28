module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_double_primitive
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_poly_pderiv_hom
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent MvPolynomial

private theorem ray_apply (k : Index → ℂ) (p : D5Poly) :
    wRayD k p = ∑ i, k i • pderiv i p := by
  change ((∑ i, k i • pderiv i : Derivation ℂ D5Poly D5Poly) : D5Poly →ₗ[ℂ] D5Poly) p = _
  rw [Derivation.coe_sum_linearMap, LinearMap.sum_apply]
  rfl

private theorem ray_X (k : Index → ℂ) (i : Index) :
    wRayD k (X i) = C (k i) := by
  rw [ray_apply, Finset.sum_eq_single i]
  · simp [C_eq_smul_one]
  · intro j _ hji
    rw [pderiv_X_of_ne (Ne.symm hji), smul_zero]
  · simp

private theorem shear_X (a : Index) (k : Index → ℂ) (i : Index) :
    wShear a k (X i) = if i = a then X a else X i + C (k i) * X a := aeval_X _ _

private theorem shear_C (a : Index) (k : Index → ℂ) (z : ℂ) :
    wShear a k (C z) = C z := aeval_C _ _

private theorem shear_cancel (a : Index) (k : Index → ℂ) (p : D5Poly) :
    wShear a (-k) (wShear a k p) = p := by
  induction p using MvPolynomial.induction_on with
  | C z => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp =>
    rw [map_mul, map_mul, hp]
    congr 1
    by_cases hi : i = a
    · simp [shear_X, hi]
    · simp [shear_X, hi]

private theorem derivative_shear (a : Index) (k : Index → ℂ) (ka : k a = 1) (p : D5Poly) :
    pderiv a (wShear a k p) = wShear a k (wRayD k p) := by
  have hx (i : Index) : pderiv a (wShear a k (X i)) = wShear a k (wRayD k (X i)) := by
    rw [ray_X, shear_C, shear_X]
    by_cases hi : i = a
    · simp [hi, ka]
    · simp [hi, pderiv_X_of_ne hi]
  induction p using MvPolynomial.induction_on with
  | C z =>
    rw [shear_C, pderiv_C, MvPolynomial.derivation_C, map_zero]
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, Derivation.leibniz, smul_eq_mul, map_add, hp, hx]

private theorem slice_monomial (a : Index) (e : Index →₀ ℕ) (c : ℂ) :
    wSliceI a (monomial e c) =
    monomial (e + Finsupp.single a 1) ((((e a : ℂ) + 1)⁻¹) * c) := by
  change Finsupp.lsum ℂ _ (Finsupp.single e c) = _
  rw [Finsupp.lsum_single, LinearMap.smul_apply, ← map_smul]
  rfl

private theorem slice_right (a : Index) (p : D5Poly) :
    pderiv a (wSliceI a p) = p := by
  induction p using MvPolynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | monomial e c =>
    rw [slice_monomial, pderiv_monomial]
    simp only [add_tsub_cancel_right, Finsupp.add_apply, Finsupp.single_eq_same,
      Nat.cast_add, Nat.cast_one]
    congr 1
    have h : (e a : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (e a)
    field_simp

private theorem slice_hom (a : Index) {n : ℕ} {p : D5Poly} (hp : p.IsHomogeneous n) :
    (wSliceI a p).IsHomogeneous (n+1) := by
  rw [← p.support_sum_monomial_coeff, map_sum]
  apply IsHomogeneous.sum
  intro e he
  rw [slice_monomial]
  apply isHomogeneous_monomial
  have h : e.degree = n := by
    by_contra hne
    exact (mem_support_iff.mp he) (hp.coeff_eq_zero hne)
  simp [map_add, Finsupp.degree_single, h]

private theorem shear_hom (a : Index) (k : Index → ℂ) {n : ℕ}
    {p : D5Poly} (hp : p.IsHomogeneous n) : (wShear a k p).IsHomogeneous n := by
  unfold wShear
  simpa only [one_mul] using hp.aeval (n := 1)
    (fun i => if i = a then X a else X i + C (k i) * X a)
    (fun i => by split <;> first | exact isHomogeneous_X ℂ _ |
      exact (isHomogeneous_X ℂ i).add ((isHomogeneous_X ℂ a).C_mul _))

private theorem ray_hom (hPD : T_5_poly_pderiv_hom) (k : Index → ℂ) {n : ℕ} {p : D5Poly} (hp : p.IsHomogeneous n) :
    (wRayD k p).IsHomogeneous (n-1) := by
  rw [ray_apply]
  apply IsHomogeneous.sum
  intro i _
  exact (d5Hom (n-1)).smul_mem _ (hPD n i p hp).1

theorem S_5_double_primitive_v1 (hPD : T_5_poly_pderiv_hom) : T_5_double_primitive := by
  intro n a k ka
  have hinj : Function.Injective (wShear a k) := fun _ _ h =>
    (shear_cancel a k _).symm.trans ((congrArg (wShear a (-k)) h).trans (shear_cancel a k _))
  have hinv (p : D5Poly) : wShear a k (wShear a (-k) p) = p := by
    simpa using shear_cancel a (-k) p
  constructor
  · intro q hq
    constructor
    · exact shear_hom a (-k) (slice_hom a (slice_hom a (shear_hom a k hq)))
    · apply hinj
      rw [← derivative_shear a k ka, ← derivative_shear a k ka]
      simp only [wRayI2, hinv, slice_right]
  · intro p hp
    have hB : (wRayD k p).IsHomogeneous (n+1) := by
      simpa using ray_hom hPD k (show p.IsHomogeneous (n+2) from hp)
    have hX : wRayD k (X a) = 1 := by simp [ray_X, ka]
    constructor
    · intro h
      refine ⟨p - X a * wRayD k p, ?_, wRayD k p, hB, ?_, h, ?_⟩
      · apply IsHomogeneous.sub hp
        simpa [Nat.add_comm 1] using (isHomogeneous_X ℂ a).mul hB
      · simp [Derivation.leibniz, smul_eq_mul, h, hX]
      · abel
    · rintro ⟨A, _, B, _, hA, hB', rfl⟩
      simp [Derivation.leibniz, smul_eq_mul, hA, hB', hX]

end ProjectiveTwistorEinsteinGerms.Cards
