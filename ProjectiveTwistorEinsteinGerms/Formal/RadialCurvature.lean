module

public import ProjectiveTwistorEinsteinGerms.Formal.MetricCurvature
public import ProjectiveTwistorEinsteinGerms.Formal.NormalGaussEquivalence

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.FormalRadialCurvature

open FixedTangent FormalNormalMetric FormalEuler FormalNormalGauss FormalMetricCurvature
open scoped BigOperators Matrix

variable {R : Type*} [CommRing R] [Algebra ℂ R]

section FiniteCalculus
omit [Algebra ℂ R]

theorem derivative_quadratic (A : Index → Index → Series R) (j : Index) :
    MvPowerSeries.pderiv j (quadraticContract A) =
      quadraticContract (fun b c => MvPowerSeries.pderiv j (A b c)) +
      (∑ b : Index, A b j * MvPowerSeries.X b) +
      ∑ c : Index, A j c * MvPowerSeries.X c := by
  calc
    _ = (∑ b : Index, MvPowerSeries.pderiv j
        (∑ c : Index, A b c * MvPowerSeries.X c) * MvPowerSeries.X b) +
          ∑ c : Index, A j c * MvPowerSeries.X c := by
      rw [← quadratic_rows A,derivative_linear_contract]
    _ = _ := by
      simp_rw [derivative_linear_contract]
      simp only [add_mul,Finset.sum_add_distrib]
      rw [quadratic_rows]

theorem sum_three_rotate (F : Index → Index → Index → Series R) :
    (∑ b : Index, ∑ c : Index, ∑ m : Index, F b c m) =
      ∑ m : Index, ∑ b : Index, ∑ c : Index, F b c m := by
  calc
    _ = ∑ b : Index, ∑ m : Index, ∑ c : Index, F b c m := by
      apply Finset.sum_congr rfl
      intro b _
      rw [Finset.sum_comm]
    _ = _ := by rw [Finset.sum_comm]

end FiniteCalculus

/-- The actual spatial radial connection, whose radialization is t*A_g. -/
def spatialConnection (g : Metric R) : Metric R := fun i j =>
  ∑ b : Index, christoffel g i b j * MvPowerSeries.X b

theorem geodesic_derivative_contract (g : Metric R) (hg : IsMarkedMetric g)
    (hGeo : GeodesicNormal g) (i j : Index) :
    quadraticContract (fun b c => MvPowerSeries.pderiv j (christoffel g i b c)) +
      spatialConnection g i j + spatialConnection g i j = 0 := by
  have h := congrArg (MvPowerSeries.pderiv (R := R) j) (hGeo i)
  rw [derivative_quadratic,map_zero] at h
  have hs : (∑ c : Index, christoffel g i j c * MvPowerSeries.X c) = spatialConnection g i j := by
    apply Finset.sum_congr rfl
    intro c _
    rw [christoffel_symmetric g hg.1 i j c]
  change quadraticContract (fun b c => MvPowerSeries.pderiv j (christoffel g i b c)) +
    spatialConnection g i j + (∑ c : Index, christoffel g i j c * MvPowerSeries.X c) = 0 at h
  rw [hs] at h
  exact h

theorem euler_spatialConnection (g : Metric R) (hg : IsMarkedMetric g) (i j : Index) :
    euler (spatialConnection g i j) =
      (∑ b : Index, ∑ c : Index,
        MvPowerSeries.pderiv b (christoffel g i j c) * MvPowerSeries.X b * MvPowerSeries.X c) +
      spatialConnection g i j := by
  change euler (∑ c : Index, christoffel g i c j * MvPowerSeries.X c) = _
  rw [euler_linear_contract]
  apply congrArg (fun z : Series R => z + spatialConnection g i j)
  simp_rw [euler_apply,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro c _
  rw [christoffel_symmetric g hg.1 i c j]
  ring

theorem curvature_upper_product_zero (g : Metric R) (hGeo : GeodesicNormal g) (i j : Index) :
    (∑ b : Index, ∑ c : Index, ∑ m : Index,
      christoffel g i j m * christoffel g m b c * MvPowerSeries.X b * MvPowerSeries.X c) = 0 := by
  calc
    _ = ∑ m : Index, ∑ b : Index, ∑ c : Index,
        christoffel g i j m * christoffel g m b c * MvPowerSeries.X b * MvPowerSeries.X c :=
      sum_three_rotate _
    _ = ∑ m : Index, christoffel g i j m * quadraticContract (christoffel g m) := by
      simp only [quadraticContract,Finset.mul_sum,mul_assoc]
    _ = 0 := by
      apply Finset.sum_eq_zero
      intro m _
      rw [hGeo m,mul_zero]

theorem curvature_lower_product (g : Metric R) (hg : IsMarkedMetric g) (i j : Index) :
    (∑ b : Index, ∑ c : Index, ∑ m : Index,
      christoffel g i b m * christoffel g m j c * MvPowerSeries.X b * MvPowerSeries.X c) =
      ∑ m : Index, spatialConnection g i m * spatialConnection g m j := by
  rw [sum_three_rotate]
  simp only [spatialConnection,Finset.sum_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m _
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro c _
  rw [christoffel_symmetric g hg.1 m j c]
  ring

theorem curvature_contraction_expansion (g : Metric R) (i j : Index) :
    coordinateJacobiOperator g i j =
      quadraticContract (fun b c => MvPowerSeries.pderiv j (christoffel g i b c)) -
      (∑ b : Index, ∑ c : Index,
        MvPowerSeries.pderiv b (christoffel g i j c) * MvPowerSeries.X b * MvPowerSeries.X c) +
      (∑ b : Index, ∑ c : Index, ∑ m : Index,
        christoffel g i j m * christoffel g m b c * MvPowerSeries.X b * MvPowerSeries.X c) -
      (∑ b : Index, ∑ c : Index, ∑ m : Index,
        christoffel g i b m * christoffel g m j c * MvPowerSeries.X b * MvPowerSeries.X c) := by
  simp only [coordinateJacobiOperator,curvature,quadraticContract,sub_mul,add_mul,
    Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_mul]
  abel

/-- The actual original-sign radial curvature relation, derived from original
geodesicity and torsion symmetry of the SAME LC connection. -/
theorem geodesic_curvature_identity (g : Metric R) (hg : IsMarkedMetric g)
    (hGeo : GeodesicNormal g) (i j : Index) :
    coordinateJacobiOperator g i j + euler (spatialConnection g i j) +
      spatialConnection g i j + (spatialConnection g * spatialConnection g) i j = 0 := by
  rw [curvature_contraction_expansion,curvature_upper_product_zero g hGeo,
    curvature_lower_product g hg,euler_spatialConnection g hg]
  change
    (quadraticContract (fun b c => MvPowerSeries.pderiv j (christoffel g i b c)) -
      (∑ b : Index, ∑ c : Index,
        MvPowerSeries.pderiv b (christoffel g i j c) * MvPowerSeries.X b * MvPowerSeries.X c) +
      0 - ∑ m : Index, spatialConnection g i m * spatialConnection g m j) +
    ((∑ b : Index, ∑ c : Index,
      MvPowerSeries.pderiv b (christoffel g i j c) * MvPowerSeries.X b * MvPowerSeries.X c) +
      spatialConnection g i j) + spatialConnection g i j +
      (∑ m : Index, spatialConnection g i m * spatialConnection g m j) = 0
  calc
    _ = quadraticContract (fun b c => MvPowerSeries.pderiv j (christoffel g i b c)) +
        spatialConnection g i j + spatialConnection g i j := by ring
    _ = 0 := geodesic_derivative_contract g hg hGeo i j

end ProjectiveTwistorEinsteinGerms.FormalRadialCurvature
