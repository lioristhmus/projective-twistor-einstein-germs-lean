module

public import ProjectiveTwistorEinsteinGerms.Formal.TimeRadialCurvature

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.FormalActualJacobiEquation

open FixedTangent FormalNormalMetric FormalParallelTransport FormalParallelMetric
open FormalParallelVariation FormalTimeRadialCurvature
open scoped BigOperators Matrix

variable {R : Type*} [CommRing R] [Algebra ℂ R]

section TimeCalculus
omit [Algebra ℂ R]

def timeScale (M : TimeMatrix R) : TimeMatrix R := fun i j => PowerSeries.X * M i j

theorem timeScale_add (A B : TimeMatrix R) :
    timeScale (A + B) = timeScale A + timeScale B := by
  funext i j
  exact mul_add _ _ _

theorem timeScale_mul_left (A B : TimeMatrix R) :
    timeScale (A * B) = timeScale A * B := by
  funext i j
  change PowerSeries.X * (∑ k : Index, A i k * B k j) =
    ∑ k : Index, (PowerSeries.X * A i k) * B k j
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  ring

theorem timeScale_mul_right (A B : TimeMatrix R) :
    timeScale (A * B) = A * timeScale B := by
  funext i j
  change PowerSeries.X * (∑ k : Index, A i k * B k j) =
    ∑ k : Index, A i k * (PowerSeries.X * B k j)
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  ring

theorem derivative_add (A B : TimeMatrix R) :
    derivative (A + B) = derivative A + derivative B := by
  funext i j
  exact map_add _ _ _

theorem derivative_timeScale (M : TimeMatrix R) :
    derivative (timeScale M) = M + timeScale (derivative M) := by
  funext i j
  change PowerSeries.derivative (PowerSeries.X * M i j) =
    M i j + PowerSeries.X * PowerSeries.derivative (M i j)
  rw [Derivation.leibniz,PowerSeries.derivative_X]
  simp only [smul_eq_mul,mul_one]
  ring

theorem derivative_apply_constant (M : TimeMatrix R) (v : Index → Series R) :
    (fun i => PowerSeries.derivative ((M *ᵥ (fun j => PowerSeries.C (v j))) i)) =
      derivative M *ᵥ (fun j => PowerSeries.C (v j)) := by
  funext i
  change PowerSeries.derivative (∑ j : Index, M i j * PowerSeries.C (v j)) =
    ∑ j : Index, PowerSeries.derivative (M i j) * PowerSeries.C (v j)
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [Derivation.leibniz,PowerSeries.derivative_C]
  simp only [smul_eq_mul,mul_zero,zero_add]
  ring

end TimeCalculus

theorem time_curvature_matrix (g : Metric R) (hg : IsMarkedMetric g)
    (hGeo : GeodesicNormal g) :
    connection g + connection g +
      timeScale (derivative (connection g) + connection g * connection g + timeJacobiOperator g) = 0 := by
  funext i j
  exact geodesic_time_curvature_identity g hg hGeo i j

theorem reverse_second (g : Metric R) :
    derivative (derivative (reverseTransport g)) =
      reverseTransport g * (connection g * connection g + derivative (connection g)) := by
  rw [reverse_derivative,derivative_mul,reverse_derivative,Matrix.mul_assoc,← Matrix.mul_add]

def jacobiMatrix (g : Metric R) : TimeMatrix R := timeScale (reverseTransport g)

theorem jacobiMatrix_second (g : Metric R) :
    derivative (derivative (jacobiMatrix g)) =
      reverseTransport g * (connection g + connection g +
        timeScale (connection g * connection g + derivative (connection g))) := by
  unfold jacobiMatrix
  rw [derivative_timeScale,derivative_add,derivative_timeScale,
    reverse_second,reverse_derivative,timeScale_mul_right]
  simp only [Matrix.mul_add]
  abel

theorem jacobiMatrix_curvature (g : Metric R) :
    parallelJacobiOperator g * jacobiMatrix g =
      reverseTransport g * timeScale (timeJacobiOperator g) := by
  have h : parallelJacobiOperator g * reverseTransport g =
      reverseTransport g * timeJacobiOperator g := by
    unfold parallelJacobiOperator
    rw [Matrix.mul_assoc,transport_mul_reverse,mul_one]
  change parallelJacobiOperator g * timeScale (reverseTransport g) = _
  rw [← timeScale_mul_right,h,timeScale_mul_right]

/-- The actual coordinate-variation matrix satisfies the Jacobi equation for
the SAME actual curvature/parallel frame; no solution or curvature witness. -/
theorem jacobiMatrix_equation (g : Metric R) (hg : IsMarkedMetric g)
    (hGeo : GeodesicNormal g) :
    derivative (derivative (jacobiMatrix g)) + parallelJacobiOperator g * jacobiMatrix g = 0 := by
  rw [jacobiMatrix_second,jacobiMatrix_curvature,← Matrix.mul_add]
  have h : connection g + connection g +
      timeScale (connection g * connection g + derivative (connection g)) +
      timeScale (timeJacobiOperator g) =
    connection g + connection g +
      timeScale (derivative (connection g) + connection g * connection g + timeJacobiOperator g) := by
    simp only [timeScale_add]
    abel
  rw [h,time_curvature_matrix g hg hGeo,Matrix.mul_zero]

theorem jacobiField_as_matrix (g : Metric R) (v : Index → R) :
    jacobiField g v = jacobiMatrix g *ᵥ (fun j => PowerSeries.C (MvPowerSeries.C (v j))) := by
  funext i
  change PowerSeries.X *
    (∑ j : Index, reverseTransport g i j * PowerSeries.C (MvPowerSeries.C (v j))) =
      ∑ j : Index, (PowerSeries.X * reverseTransport g i j) * PowerSeries.C (MvPowerSeries.C (v j))
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem jacobiField_equation (g : Metric R) (hg : IsMarkedMetric g)
    (hGeo : GeodesicNormal g) (v : Index → R) (i : Index) :
    PowerSeries.derivative (PowerSeries.derivative (jacobiField g v i)) +
      ∑ j : Index, parallelJacobiOperator g i j * jacobiField g v j = 0 := by
  let cv : Index → PowerSeries (Series R) := fun j => PowerSeries.C (MvPowerSeries.C (v j))
  have hj (k : Index) : jacobiField g v k = (jacobiMatrix g *ᵥ cv) k :=
    congrFun (jacobiField_as_matrix g v) k
  have hd (k : Index) : PowerSeries.derivative (jacobiField g v k) =
      (derivative (jacobiMatrix g) *ᵥ cv) k := by
    rw [hj]
    exact congrFun (derivative_apply_constant (jacobiMatrix g) (fun j => MvPowerSeries.C (v j))) k
  have hdd : PowerSeries.derivative (PowerSeries.derivative (jacobiField g v i)) =
      (derivative (derivative (jacobiMatrix g)) *ᵥ cv) i := by
    rw [hd]
    exact congrFun (derivative_apply_constant (derivative (jacobiMatrix g))
      (fun j => MvPowerSeries.C (v j))) i
  have ha : (∑ j : Index, parallelJacobiOperator g i j * jacobiField g v j) =
      ((parallelJacobiOperator g * jacobiMatrix g) *ᵥ cv) i := by
    simp_rw [hj]
    exact congrFun (Matrix.mulVec_mulVec cv (parallelJacobiOperator g) (jacobiMatrix g)) i
  rw [hdd,ha]
  have hz := congrArg (fun M : TimeMatrix R => M *ᵥ cv) (jacobiMatrix_equation g hg hGeo)
  have hi := congrFun hz i
  simpa only [Matrix.add_mulVec,Matrix.zero_mulVec,Pi.add_apply,Pi.zero_apply] using hi

/-- Initialized actual-K solution; the source completed-C/K identity remains open. -/
theorem jacobiField_isSolution (g : Metric R) (hg : IsMarkedMetric g)
    (hGeo : GeodesicNormal g) (v : Index → R) :
    FormalJacobi.IsSolution (parallelJacobiOperator g) (fun i => MvPowerSeries.C (v i))
      (jacobiField g v) := by
  refine ⟨jacobi_initial g v,?_,jacobiField_equation g hg hGeo v⟩
  intro i
  change PowerSeries.coeff (0 + 1) (PowerSeries.X * reverseInitial g v i) = _
  rw [PowerSeries.coeff_succ_X_mul,reverseInitial_initial]

theorem jacobiField_eq_series (g : Metric R) (hg : IsMarkedMetric g)
    (hGeo : GeodesicNormal g) (v : Index → R) :
    jacobiField g v = FormalJacobi.series (parallelJacobiOperator g) (fun i => MvPowerSeries.C (v i)) :=
  FormalJacobi.isSolution_unique _ _ _ (jacobiField_isSolution g hg hGeo v)

end ProjectiveTwistorEinsteinGerms.FormalActualJacobiEquation
