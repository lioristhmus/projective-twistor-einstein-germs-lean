module

public import ProjectiveTwistorEinsteinGerms.Formal.FourSlotContraction
public import ProjectiveTwistorEinsteinGerms.Formal.OrderedCovariantTaylor
public import ProjectiveTwistorEinsteinGerms.Formal.TimeRadialCurvature

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.FormalParallelCurvatureJacobi

open FixedTangent FormalNormalMetric FormalMetricCurvature FormalRadialization
open FormalParallelTransport FormalParallelMetric FormalRadialParallel FormalTimeRadialCurvature
open FormalParallelTensor FormalOrderedCovariantJets FormalOrderedCovariantTaylor
open FormalFourSlotTransform FormalFourSlotContraction
open scoped BigOperators Matrix

variable {R : Type*} [CommRing R] [Algebra ℂ R]

def loweredCurvature (g : Metric R) (a b c d : Index) : Series R :=
  ∑ e : Index, g d e * curvature g a b c e

/-- SAME actual full curvature with all four slots in the original parallel frame. -/
def parallelCurvature (g : Metric R) (a b c d : Index) : PowerSeries (Series R) :=
  pullback g (fullCurvature g) (initialAssignment (four a b c d))

def lowerJacobi (g : Metric R) : TimeMatrix R := fun i j =>
  ∑ u : Index, ∑ v : Index, parallelCurvature g j u v i * velocity u * velocity v

theorem parallelCurvature_expansion (g : Metric R) (j u v i : Index) :
    parallelCurvature g j u v i =
      ∑ a : Index, ∑ b : Index, ∑ c : Index, ∑ d : Index,
        (transport g a j * transport g b u * transport g c v * transport g d i) *
          radial (loweredCurvature g a b c d) := by
  unfold parallelCurvature pullback initialAssignment
  rw [transform_zeroSlots,transform_four]; rfl

theorem lowered_time_contraction (g : Metric R) (a d : Index) :
    (∑ b : Index, ∑ c : Index, radial (loweredCurvature g a b c d) * velocity b * velocity c) =
      ∑ e : Index, radial (g d e) * timeJacobiOperator g e a := by
  calc
    _ = ∑ b : Index, ∑ c : Index, ∑ e : Index,
        (radial (g d e) * radial (curvature g a b c e)) * velocity b * velocity c := by
      simp only [loweredCurvature,map_sum,map_mul,Finset.sum_mul]
    _ = ∑ b : Index, ∑ e : Index, ∑ c : Index,
        (radial (g d e) * radial (curvature g a b c e)) * velocity b * velocity c := by
      apply Finset.sum_congr rfl
      intro b _
      exact Finset.sum_comm
    _ = ∑ e : Index, ∑ b : Index, ∑ c : Index,
        (radial (g d e) * radial (curvature g a b c e)) * velocity b * velocity c :=
      Finset.sum_comm
    _ = _ := by
      simp only [timeJacobiOperator,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro e _
      apply Finset.sum_congr rfl
      intro b _
      apply Finset.sum_congr rfl
      intro c _
      ring

/-- Both velocity slots contract by the actual Pvelocity identity; the last
lowered slot contributes P.transpose, preserving the noncommuting matrix order. -/
theorem lowerJacobi_matrix (g : Metric R) (hGeo : GeodesicNormal g) :
    lowerJacobi g =
      (transport g).transpose * radialMetric g * timeJacobiOperator g * transport g := by
  funext i j
  unfold lowerJacobi
  simp_rw [parallelCurvature_expansion]
  have hv (b : Index) : (∑ u : Index, transport g b u * velocity u) = velocity b :=
    congrFun (transport_fixes_velocity g hGeo) b
  rw [contract_four (transport g) velocity hv
    (fun a b c d => radial (loweredCurvature g a b c d)) i j]
  simp_rw [lowered_time_contraction]
  simp only [Matrix.mul_apply,Matrix.transpose_apply,radialMetric,
    Finset.mul_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e _
  apply Finset.sum_congr rfl
  intro d _
  ring

def etaTime : TimeMatrix R :=
  (PowerSeries.C : Series R →+* PowerSeries (Series R)).mapMatrix eta

theorem etaTime_squared : (etaTime (R := R)) * etaTime = 1 := by
  let E : Matrix Index Index (Series R) :=
    (MvPowerSeries.C : R →+* Series R).mapMatrix (metricOver R)
  have he : E * E = 1 := by
    dsimp only [E]
    rw [← map_mul,metricOver_mul_self,map_one]
  let ETime : Matrix Index Index (PowerSeries (Series R)) :=
    (PowerSeries.C : Series R →+* PowerSeries (Series R)).mapMatrix E
  have ht : ETime * ETime = 1 := by
    dsimp only [ETime]
    rw [← map_mul,he,map_one]
  have heq : etaTime (R := R) = ETime := by
    funext i j
    rfl
  simpa only [heq] using ht

theorem etaTime_mul_parallelJacobi (g : Metric R) (hg : IsMarkedMetric g)
    (hGeo : GeodesicNormal g) :
    etaTime * parallelJacobiOperator g = lowerJacobi g := by
  unfold etaTime
  rw [← transport_preserves_metric g hg,Matrix.mul_assoc,parallelJacobi_transport,
    ← Matrix.mul_assoc]
  exact (lowerJacobi_matrix g hGeo).symm

/-- The actual parallel Jacobi operator recovered from FULL lowered parallel curvature
by the source fixed tangent metric, over every original complex coefficient algebra. -/
theorem parallelJacobi_eq_raise (g : Metric R) (hg : IsMarkedMetric g)
    (hGeo : GeodesicNormal g) :
    parallelJacobiOperator g = etaTime * lowerJacobi g := by
  calc
    _ = (1 : TimeMatrix R) * parallelJacobiOperator g := by rw [one_mul]
    _ = (etaTime * etaTime) * parallelJacobiOperator g := by rw [etaTime_squared]
    _ = etaTime * (etaTime * parallelJacobiOperator g) := Matrix.mul_assoc _ _ _
    _ = _ := by rw [etaTime_mul_parallelJacobi g hg hGeo]

end ProjectiveTwistorEinsteinGerms.FormalParallelCurvatureJacobi
