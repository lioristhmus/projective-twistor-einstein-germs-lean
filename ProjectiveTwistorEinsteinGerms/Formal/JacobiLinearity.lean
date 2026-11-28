module

public import ProjectiveTwistorEinsteinGerms.Formal.JacobiSpatial
public import Mathlib.Algebra.BigOperators.Pi

/-!
# Initial-velocity linearity and the full metric formula

The constructed Jacobi solution is linear in its initial velocity. Its spatial
evaluation therefore agrees with its basis matrix, and the matrix-defined
formal metric agrees with the whole-vector radial Jacobi formula.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.FormalJacobi

open scoped BigOperators

variable {ι R : Type*} [Fintype ι] [CommRing R] [Algebra ℂ R]

omit [Algebra ℂ R] in
theorem convolution_add (K : ι → ι → PowerSeries R) (a b : ℕ → ι → R) (n : ℕ) (i : ι) :
    convolution K (fun m j => a m j + b m j) n i =
      convolution K a n i + convolution K b n i := by
  simp only [convolution, mul_add, Finset.sum_add_distrib]

omit [Algebra ℂ R] in
theorem convolution_mul (K : ι → ι → PowerSeries R) (a : ℕ → ι → R)
    (c : R) (n : ℕ) (i : ι) :
    convolution K (fun m j => c * a m j) n i = c * convolution K a n i := by
  unfold convolution
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  ring

theorem coefficients_add (K : ι → ι → PowerSeries R) (u v : ι → R) (n : ℕ) (i : ι) :
    coefficients K (u + v) n i = coefficients K u n i + coefficients K v n i := by
  have h := coefficients_unique K (u + v)
    (fun n i => coefficients K u n i + coefficients K v n i)
    (by funext i; simp only [coefficients, Pi.zero_apply, add_zero])
    (by funext i; simp only [coefficients, Pi.add_apply])
    (fun k j => by
      rw [convolution_add, mul_add]
      calc
        _ = ((denominator k : R) * coefficients K u (k + 2) j +
              convolution K (coefficients K u) k j) +
            ((denominator k : R) * coefficients K v (k + 2) j +
              convolution K (coefficients K v) k j) := by ring
        _ = 0 := by rw [coefficients_equation, coefficients_equation, add_zero])
  exact (congrFun (congrFun h n) i).symm

theorem coefficients_mul (K : ι → ι → PowerSeries R) (v : ι → R)
    (c : R) (n : ℕ) (i : ι) :
    coefficients K (fun j => c * v j) n i = c * coefficients K v n i := by
  have h := coefficients_unique K (fun j => c * v j)
    (fun n i => c * coefficients K v n i)
    (by funext i; simp only [coefficients, Pi.zero_apply, mul_zero])
    (by funext i; simp only [coefficients])
    (fun k j => by
      rw [convolution_mul]
      calc
        _ = c * ((denominator k : R) * coefficients K v (k + 2) j +
              convolution K (coefficients K v) k j) := by ring
        _ = 0 := by rw [coefficients_equation, mul_zero])
  exact (congrFun (congrFun h n) i).symm

theorem spatialJacobi_add (ηInv : ι → ι → R) (C : CurvatureComponents ι R)
    (u v : ι → R) (i : ι) :
    spatialJacobi ηInv C (u + v) i = spatialJacobi ηInv C u i + spatialJacobi ηInv C v i := by
  apply MvPowerSeries.ext
  intro d
  rw [map_add, spatialJacobi_coeff, spatialJacobi_coeff, spatialJacobi_coeff]
  have hv : (fun j => (MvPolynomial.C ((u + v) j) : MvPolynomial ι R)) =
      (fun j => MvPolynomial.C (u j)) + (fun j => MvPolynomial.C (v j)) := by
    funext j
    simp only [Pi.add_apply, map_add]
  rw [hv, coefficients_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply]

theorem spatialJacobi_mul (ηInv : ι → ι → R) (C : CurvatureComponents ι R)
    (v : ι → R) (c : R) (i : ι) :
    spatialJacobi ηInv C (fun j => c * v j) i = c • spatialJacobi ηInv C v i := by
  apply MvPowerSeries.ext
  intro d
  rw [MvPowerSeries.coeff_smul, spatialJacobi_coeff, spatialJacobi_coeff]
  have hv : (fun j => (MvPolynomial.C (c * v j) : MvPolynomial ι R)) =
      (fun j => MvPolynomial.C c * MvPolynomial.C (v j)) := by
    funext j
    exact map_mul _ _ _
  rw [hv, coefficients_mul, MvPolynomial.coeff_C_mul]

def spatialLinearMap (ηInv : ι → ι → R) (C : CurvatureComponents ι R) :
    (ι → R) →ₗ[R] (ι → MvPowerSeries ι R) where
  toFun v := spatialJacobi ηInv C v
  map_add' u v := by funext i; exact spatialJacobi_add ηInv C u v i
  map_smul' c v := by
    funext i
    change spatialJacobi ηInv C (fun j => c * v j) i = c • spatialJacobi ηInv C v i
    exact spatialJacobi_mul ηInv C v c i

theorem spatialJacobi_as_matrix (ηInv : ι → ι → R) (C : CurvatureComponents ι R)
    (v : ι → R) (i : ι) :
    spatialJacobi ηInv C v i = ∑ a, v a • jacobiMatrix ηInv C i a := by
  classical
  have h := congrArg (fun w : ι → R => spatialLinearMap ηInv C w i) (pi_eq_sum_univ' v)
  simpa only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply,
    spatialLinearMap, LinearMap.coe_mk, AddHom.coe_mk, jacobiMatrix] using h

def metricValue (η ηInv : ι → ι → R) (C : CurvatureComponents ι R)
    (v w : ι → R) : MvPowerSeries ι R :=
  ∑ i, ∑ j, MvPowerSeries.C (η i j) * spatialJacobi ηInv C v i * spatialJacobi ηInv C w j

theorem metricValue_eq_matrix (η ηInv : ι → ι → R) (C : CurvatureComponents ι R)
    (v w : ι → R) :
    metricValue η ηInv C v w =
      ∑ a, ∑ b, MvPowerSeries.C (v a) * formalMetric η ηInv C a b * MvPowerSeries.C (w b) := by
  classical
  unfold metricValue formalMetric
  simp_rw [spatialJacobi_as_matrix, MvPowerSeries.smul_eq_C_mul,
    Finset.mul_sum, Finset.sum_mul]
  conv_lhs =>
    arg 2
    intro i
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  conv_lhs =>
    arg 2
    intro a
    arg 2
    intro i
    rw [Finset.sum_comm]
  conv_lhs =>
    arg 2
    intro a
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

end ProjectiveTwistorEinsteinGerms.FormalJacobi
