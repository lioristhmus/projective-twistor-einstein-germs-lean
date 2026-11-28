module

public import ProjectiveTwistorEinsteinGerms.Formal.JacobiPolynomial
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# Spatial radial Jacobi construction

Ordered derivative slots and all four lowered curvature slots are retained.
Raising the last output slot gives the radial Jacobi operator with its two
additional radial factors. Spatial homogeneity makes coefficientwise `t = 1`
evaluation legitimate. Constructing the paper's completed curvature family and
proving the resulting metric's prescribed curvature remain separate obligations.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.FormalJacobi

open scoped BigOperators

variable {ι R : Type*} [Fintype ι] [CommRing R] [Algebra ℂ R]

/-- Ordered derivative slots, followed by `R_{abcd}=η(R(e_a,e_b)e_c,e_d)`. -/
abbrev CurvatureComponents (ι R : Type*) :=
  (r : ℕ) → (Fin r → ι) → ι → ι → ι → ι → R

/-- The coefficient of `t^r` in `R_x(t)(-,x)x`, with the last slot raised. -/
def radialMatrixCoefficient (ηInv : ι → ι → R) (C : CurvatureComponents ι R)
    (r : ℕ) (i j : ι) : MvPolynomial ι R :=
  MvPolynomial.C (algebraMap ℂ R ((r.factorial : ℂ)⁻¹)) *
    ∑ ds : Fin r → ι, ∑ b, ∑ c, ∑ q,
      MvPolynomial.C (ηInv i q * C r ds j b c q) *
        (∏ a, MvPolynomial.X (ds a)) * MvPolynomial.X b * MvPolynomial.X c

def radialMatrix (ηInv : ι → ι → R) (C : CurvatureComponents ι R)
    (i j : ι) : PowerSeries (MvPolynomial ι R) :=
  PowerSeries.mk (fun r => radialMatrixCoefficient ηInv C r i j)

@[simp]
theorem radialMatrix_coeff (ηInv : ι → ι → R) (C : CurvatureComponents ι R)
    (r : ℕ) (i j : ι) :
    PowerSeries.coeff r (radialMatrix ηInv C i j) = radialMatrixCoefficient ηInv C r i j := by
  simp only [radialMatrix, PowerSeries.coeff_mk]

theorem radialMatrixCoefficient_homogeneous (ηInv : ι → ι → R)
    (C : CurvatureComponents ι R) (r : ℕ) (i j : ι) :
    (radialMatrixCoefficient ηInv C r i j).IsHomogeneous (r + 2) := by
  classical
  unfold radialMatrixCoefficient
  apply MvPolynomial.IsHomogeneous.C_mul
  apply MvPolynomial.IsHomogeneous.sum
  intro ds _
  apply MvPolynomial.IsHomogeneous.sum
  intro b _
  apply MvPolynomial.IsHomogeneous.sum
  intro c _
  apply MvPolynomial.IsHomogeneous.sum
  intro q _
  have hp : (∏ a : Fin r, (MvPolynomial.X (ds a) : MvPolynomial ι R)).IsHomogeneous r := by
    simpa using MvPolynomial.IsHomogeneous.prod Finset.univ
      (fun a : Fin r => (MvPolynomial.X (ds a) : MvPolynomial ι R)) (fun _ => 1)
      (fun a _ => MvPolynomial.isHomogeneous_X R (ds a))
  simpa only [Nat.add_assoc] using
    ((hp.C_mul _).mul (MvPolynomial.isHomogeneous_X R b)).mul
      (MvPolynomial.isHomogeneous_X R c)

theorem coefficients_homogeneous (K : ι → ι → PowerSeries (MvPolynomial ι R))
    (hK : ∀ r i j, (PowerSeries.coeff r (K i j)).IsHomogeneous (r + 2))
    (v : ι → R) (n : ℕ) (i : ι) :
    (coefficients K (fun j => MvPolynomial.C (v j)) n i).IsHomogeneous (n - 1) := by
  revert i
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro i
    cases n with
    | zero =>
      simpa only [coefficients, Pi.zero_apply, Nat.zero_sub] using
        (MvPolynomial.isHomogeneous_zero (σ := ι) R 0)
    | succ n =>
      cases n with
      | zero =>
        change (coefficients K (fun j => MvPolynomial.C (v j)) 1 i).IsHomogeneous 0
        rw [coefficients]
        exact MvPolynomial.isHomogeneous_C _ _
      | succ n =>
        rw [coefficients_step]
        simp only [inverseDenominator, MvPolynomial.algebraMap_apply]
        apply MvPolynomial.IsHomogeneous.neg
        apply MvPolynomial.IsHomogeneous.C_mul
        change MvPolynomial.IsHomogeneous
          (convolution K (coefficients K (fun j => MvPolynomial.C (v j))) n i) (n + 1)
        unfold convolution
        apply MvPolynomial.IsHomogeneous.sum
        intro j _
        apply MvPolynomial.IsHomogeneous.sum
        intro k hk
        have hk' := Finset.mem_range.mp hk
        by_cases hkn : k = n
        · subst k
          simp only [Nat.sub_self, coefficients, Pi.zero_apply, mul_zero]
          change (0 : MvPolynomial ι R).IsHomogeneous (n + 1)
          exact MvPolynomial.isHomogeneous_zero (σ := ι) R (n + 1)
        · have hp := (hK k i j).mul (ih (n - k) (by omega) j)
          convert hp using 1; omega

/-- For a fixed spatial monomial, only its single matching radial coefficient can contribute. -/
theorem radialCoefficient_off_degree (ηInv : ι → ι → R) (C : CurvatureComponents ι R)
    (v : ι → R) (n : ℕ) (i : ι) (d : ι →₀ ℕ) (hn : n ≠ d.degree + 1) :
    (coefficients (radialMatrix ηInv C) (fun j => MvPolynomial.C (v j)) n i).coeff d = 0 := by
  by_cases hzero : n = 0
  · subst n
    simp [coefficients]
  · have hp := coefficients_homogeneous (radialMatrix ηInv C)
      (fun r a b => by
        rw [radialMatrix_coeff]
        exact radialMatrixCoefficient_homogeneous ηInv C r a b) v n i
    exact hp.coeff_eq_zero (by omega)

/-- Coefficientwise evaluation at `t = 1`, justified by `radialCoefficient_off_degree`. -/
def spatialJacobi (ηInv : ι → ι → R) (C : CurvatureComponents ι R)
    (v : ι → R) (i : ι) : MvPowerSeries ι R :=
  fun d => (coefficients (radialMatrix ηInv C) (fun j => MvPolynomial.C (v j))
    (d.degree + 1) i).coeff d

@[simp]
theorem spatialJacobi_coeff (ηInv : ι → ι → R) (C : CurvatureComponents ι R)
    (v : ι → R) (i : ι) (d : ι →₀ ℕ) :
    MvPowerSeries.coeff d (spatialJacobi ηInv C v i) =
      (coefficients (radialMatrix ηInv C)
        (fun j => MvPolynomial.C (v j)) (d.degree + 1) i).coeff d := by
  simp only [MvPowerSeries.coeff_apply, spatialJacobi]

theorem spatialJacobi_coeff_eq_finite_sum (ηInv : ι → ι → R)
    (C : CurvatureComponents ι R) (v : ι → R) (i : ι) (d : ι →₀ ℕ)
    (N : ℕ) (hN : d.degree + 1 < N) :
    MvPowerSeries.coeff d (spatialJacobi ηInv C v i) =
      ∑ n ∈ Finset.range N,
        (coefficients (radialMatrix ηInv C) (fun j => MvPolynomial.C (v j)) n i).coeff d := by
  rw [spatialJacobi_coeff]
  symm
  apply Finset.sum_eq_single (d.degree + 1)
  · intro n _ hn
    exact radialCoefficient_off_degree ηInv C v n i d hn
  · intro hnot
    exact False.elim (hnot (Finset.mem_range.mpr hN))

@[simp]
theorem constantCoeff_spatialJacobi (ηInv : ι → ι → R) (C : CurvatureComponents ι R)
    (v : ι → R) (i : ι) : MvPowerSeries.constantCoeff (spatialJacobi ηInv C v i) = v i := by
  rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, spatialJacobi_coeff]
  simp only [map_zero, zero_add, coefficients, MvPolynomial.coeff_zero_C]

def jacobiMatrix (ηInv : ι → ι → R) (C : CurvatureComponents ι R)
    (i a : ι) : MvPowerSeries ι R := by
  classical
  exact spatialJacobi ηInv C (Pi.single a 1) i

/-- The actual formal matrix obtained by the radial Jacobi metric formula. -/
def formalMetric (η ηInv : ι → ι → R) (C : CurvatureComponents ι R)
    (a b : ι) : MvPowerSeries ι R :=
  ∑ i, ∑ j, MvPowerSeries.C (η i j) * jacobiMatrix ηInv C i a * jacobiMatrix ηInv C j b

theorem constantCoeff_formalMetric (η ηInv : ι → ι → R) (C : CurvatureComponents ι R)
    (a b : ι) : MvPowerSeries.constantCoeff (formalMetric η ηInv C a b) = η a b := by
  classical
  simp [formalMetric, jacobiMatrix, Pi.single_apply]

theorem formalMetric_symmetric (η ηInv : ι → ι → R) (C : CurvatureComponents ι R)
    (hη : ∀ i j, η i j = η j i) (a b : ι) :
    formalMetric η ηInv C a b = formalMetric η ηInv C b a := by
  unfold formalMetric
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [hη i j]
  ring

end ProjectiveTwistorEinsteinGerms.FormalJacobi
