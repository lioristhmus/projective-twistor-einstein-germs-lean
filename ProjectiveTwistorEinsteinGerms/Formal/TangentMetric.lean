module

public import ProjectiveTwistorEinsteinGerms.Formal.JacobiLinearity
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Tactic.FinCases

/-!
# The source's fixed spin-basis tangent metric

Both alternating forms use the ordered matrix `[[0,1],[-1,0]]`.
The induced four-dimensional symmetric form is their tensor product, with
quadratic value `2 det(v^{AA'})`, as fixed in Section 2 of the public source.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.FixedTangent

open scoped BigOperators

abbrev SpinIndex := Fin 2
abbrev Index := SpinIndex × SpinIndex

def epsilonLower (a b : SpinIndex) : ℂ :=
  if a = 0 then (if b = 1 then 1 else 0) else (if b = 0 then -1 else 0)

def epsilonUpper (a b : SpinIndex) : ℂ := - epsilonLower a b

theorem epsilonLower_swap (a b : SpinIndex) : epsilonLower a b = - epsilonLower b a := by
  fin_cases a <;> fin_cases b <;> norm_num [epsilonLower]

def metric : Matrix Index Index ℂ :=
  fun a b => epsilonLower a.1 b.1 * epsilonLower a.2 b.2

def metricInverse : Matrix Index Index ℂ :=
  fun a b => epsilonUpper a.1 b.1 * epsilonUpper a.2 b.2

theorem metric_symmetric (a b : Index) : metric a b = metric b a := by
  unfold metric
  rw [epsilonLower_swap a.1 b.1, epsilonLower_swap a.2 b.2, neg_mul_neg]

theorem metricInverse_eq_metric : metricInverse = metric := by
  ext a b
  simp only [metricInverse, metric, epsilonUpper, neg_mul_neg]

theorem metric_mul_self : metric * metric = 1 := by
  ext a b
  rcases a with ⟨a, a'⟩
  rcases b with ⟨b, b'⟩
  fin_cases a <;> fin_cases a' <;> fin_cases b <;> fin_cases b' <;>
    norm_num [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, metric, epsilonLower]

def metricOver (R : Type*) [CommRing R] [Algebra ℂ R] : Matrix Index Index R :=
  (algebraMap ℂ R).mapMatrix metric

def metricInverseOver (R : Type*) [CommRing R] [Algebra ℂ R] : Matrix Index Index R :=
  (algebraMap ℂ R).mapMatrix metricInverse

theorem metricInverseOver_eq_metricOver (R : Type*) [CommRing R] [Algebra ℂ R] :
    metricInverseOver R = metricOver R := by
  rw [metricInverseOver, metricInverse_eq_metric, metricOver]

theorem metricOver_mul_self (R : Type*) [CommRing R] [Algebra ℂ R] :
    metricOver R * metricOver R = 1 := by
  unfold metricOver
  rw [← map_mul, metric_mul_self, map_one]

theorem metricOver_mul_inverse (R : Type*) [CommRing R] [Algebra ℂ R] :
    metricOver R * metricInverseOver R = 1 := by
  rw [metricInverseOver_eq_metricOver, metricOver_mul_self]

theorem inverse_mul_metricOver (R : Type*) [CommRing R] [Algebra ℂ R] :
    metricInverseOver R * metricOver R = 1 := by
  rw [metricInverseOver_eq_metricOver, metricOver_mul_self]

theorem metricOver_isUnit_det (R : Type*) [CommRing R] [Algebra ℂ R] :
    IsUnit (metricOver R).det :=
  Matrix.isUnit_det_of_right_inverse (metricOver_mul_inverse R)

theorem metricOver_symmetric (R : Type*) [CommRing R] [Algebra ℂ R] (a b : Index) :
    metricOver R a b = metricOver R b a := by
  change algebraMap ℂ R (metric a b) = algebraMap ℂ R (metric b a)
  rw [metric_symmetric a b]

theorem quadratic_normalization (v : Index → ℂ) :
    (∑ a, ∑ b, metric a b * v a * v b) =
      2 * (v (0, 0) * v (1, 1) - v (0, 1) * v (1, 0)) := by
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two, metric, epsilonLower]
  norm_num
  ring

end ProjectiveTwistorEinsteinGerms.FixedTangent
