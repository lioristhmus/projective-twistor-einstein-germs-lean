module

public import ProjectiveTwistorEinsteinGerms.Formal.NormalMetric

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.FormalMetricCurvature

open FixedTangent FormalNormalMetric
open scoped BigOperators Matrix

variable {R : Type*} [CommRing R] [Algebra ℂ R]

section SpatialCalculus
omit [Algebra ℂ R]

/-- Commutativity of the actual formal spatial partial derivatives. -/
theorem pderiv_commute (a b : Index) (f : Series R) :
    MvPowerSeries.pderiv a (MvPowerSeries.pderiv b f) =
      MvPowerSeries.pderiv b (MvPowerSeries.pderiv a f) := by
  by_cases hab : a = b
  · subst b
    rfl
  apply MvPowerSeries.ext
  intro d
  rw [MvPowerSeries.coeff_pderiv,MvPowerSeries.coeff_pderiv,
    MvPowerSeries.coeff_pderiv,MvPowerSeries.coeff_pderiv]
  simp only [Finsupp.add_apply,Finsupp.single_eq_of_ne hab,
    Finsupp.single_eq_of_ne (Ne.symm hab),add_zero]
  rw [add_right_comm d (Finsupp.single a 1) (Finsupp.single b 1)]
  ring

theorem pderiv_matrix_action (A : Metric R) (v : Index → Series R) (a i : Index) :
    MvPowerSeries.pderiv a (∑ j : Index, A i j * v j) =
      ∑ j : Index, (MvPowerSeries.pderiv a (A i j) * v j +
        A i j * MvPowerSeries.pderiv a (v j)) := by
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [Derivation.leibniz]
  simp only [smul_eq_mul]
  ring

end SpatialCalculus

/-- The actual coordinate covariant derivative of the SAME metric/LC. -/
def nabla (g : Metric R) (a : Index) (v : Index → Series R) : Index → Series R :=
  fun i => MvPowerSeries.pderiv a (v i) + ∑ c : Index, christoffel g i a c * v c

/-- Source order (a,b,c,e): R(a,b)c has raised output e.
The HH vertical-action minus is not part of this actual LC curvature. -/
def curvature (g : Metric R) (a b c e : Index) : Series R :=
  MvPowerSeries.pderiv a (christoffel g e b c) -
    MvPowerSeries.pderiv b (christoffel g e a c) +
    ∑ m : Index, (christoffel g e a m * christoffel g m b c -
      christoffel g e b m * christoffel g m a c)

theorem curvature_apply (g : Metric R) (a b c e : Index) :
    curvature g a b c e =
      MvPowerSeries.pderiv a (christoffel g e b c) -
        MvPowerSeries.pderiv b (christoffel g e a c) +
        ∑ m : Index, (christoffel g e a m * christoffel g m b c -
          christoffel g e b m * christoffel g m a c) := rfl

theorem nabla_twice (g : Metric R) (a b : Index) (v : Index → Series R) (e : Index) :
    nabla g a (nabla g b v) e =
      MvPowerSeries.pderiv a (MvPowerSeries.pderiv b (v e)) +
      (∑ c : Index, MvPowerSeries.pderiv a (christoffel g e b c) * v c) +
      (∑ c : Index, christoffel g e b c * MvPowerSeries.pderiv a (v c)) +
      (∑ c : Index, christoffel g e a c * MvPowerSeries.pderiv b (v c)) +
      ∑ c : Index, ∑ m : Index, christoffel g e a m * christoffel g m b c * v c := by
  change MvPowerSeries.pderiv a
    (MvPowerSeries.pderiv b (v e) + ∑ c : Index, christoffel g e b c * v c) +
    (∑ m : Index, christoffel g e a m *
      (MvPowerSeries.pderiv b (v m) + ∑ c : Index, christoffel g m b c * v c)) = _
  rw [map_add,pderiv_matrix_action (fun i c => christoffel g i b c) v a e]
  simp only [Finset.sum_add_distrib,mul_add,Finset.mul_sum,mul_assoc]
  rw [Finset.sum_comm]
  abel

/-- The literal original-sign curvature action is the ACTUAL LC commutator
on every original formal vector, not an assumed curvature witness. -/
theorem nabla_commutator (g : Metric R) (a b : Index) (v : Index → Series R) (e : Index) :
    nabla g a (nabla g b v) e - nabla g b (nabla g a v) e =
      ∑ c : Index, curvature g a b c e * v c := by
  rw [nabla_twice,nabla_twice,pderiv_commute a b]
  simp only [curvature,sub_mul,add_mul,Finset.sum_sub_distrib,
    Finset.sum_add_distrib,Finset.sum_mul]
  abel

theorem curvature_skew (g : Metric R) (a b c e : Index) :
    curvature g b a c e = -curvature g a b c e := by
  simp only [curvature,Finset.sum_sub_distrib]
  ring

theorem curvature_same (g : Metric R) (a c e : Index) : curvature g a a c e = 0 := by
  simp only [curvature,sub_self,Finset.sum_const_zero,zero_add]

/-- Actual coordinate contraction R(-,x)x, with the original input/output order.
Its transformation to the parallel initial frame and completed-C identity are later. -/
def coordinateJacobiOperator (g : Metric R) : Metric R := fun i j =>
  ∑ b : Index, ∑ c : Index,
    curvature g j b c i * MvPowerSeries.X b * MvPowerSeries.X c

theorem coordinateJacobi_action (g : Metric R) (v : Index → Series R) (i : Index) :
    (coordinateJacobiOperator g *ᵥ v) i =
      ∑ a : Index, ∑ b : Index, ∑ c : Index,
        curvature g a b c i * v a * MvPowerSeries.X b * MvPowerSeries.X c := by
  change (∑ a : Index,
    (∑ b : Index, ∑ c : Index,
      curvature g a b c i * MvPowerSeries.X b * MvPowerSeries.X c) * v a) = _
  simp only [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro c _
  ring

end ProjectiveTwistorEinsteinGerms.FormalMetricCurvature
