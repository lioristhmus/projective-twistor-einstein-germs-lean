module

public import ProjectiveTwistorEinsteinGerms.Analysis.ActualGeodesicNormality
public import ProjectiveTwistorEinsteinGerms.Formal.RadialCurvature

/-!
# Actual first metric jet vanishes in the constructed geodesic normal chart

Radial geodesic normality and torsion symmetry first annihilate the constant
Christoffel coefficient. Actual Taylor/LC compatibility then gives the SAME
actual first metric derivative zero, not merely a formal normality label.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.ActualNormalMetricFirstJet

open FixedTangent PlaneWaves CoordinateFields ActualSpinTaylor
open ActualMarkedMetricTaylor (matrixTaylor)
open ActualMetricTaylorCurvature ActualCoordinateCalculus
open FormalNormalMetric FormalRadialCurvature
open scoped Topology BigOperators

theorem constantCoeff_derivative_quadratic
    (A : Index → Index → FormalNormalMetric.Series ℂ) (k : Index) :
    MvPowerSeries.constantCoeff (MvPowerSeries.pderiv k (quadraticContract A)) = 0 := by
  rw [derivative_quadratic]
  simp only [quadraticContract, map_add, map_sum, map_mul, MvPowerSeries.constantCoeff_X,
    mul_zero, Finset.sum_const_zero, zero_add]

theorem constantCoeff_derivative_linear (A : Index → FormalNormalMetric.Series ℂ) (k : Index) :
    MvPowerSeries.constantCoeff (MvPowerSeries.pderiv k (∑ b : Index, A b * MvPowerSeries.X b)) =
      MvPowerSeries.constantCoeff (A k) := by
  rw [derivative_linear_contract]
  simp only [map_add, map_sum, map_mul, MvPowerSeries.constantCoeff_X,
    mul_zero, Finset.sum_const_zero, zero_add]

theorem marked_geodesic_christoffel_constant_zero (G : FormalNormalMetric.Metric ℂ)
    (hM : IsMarkedMetric G) (hN : GeodesicNormal G) (i j k : Index) :
    MvPowerSeries.constantCoeff (christoffel G i j k) = 0 := by
  have he := congrArg (fun f : FormalNormalMetric.Series ℂ =>
    MvPowerSeries.constantCoeff (MvPowerSeries.pderiv j f))
    (geodesic_derivative_contract G hM hN i k)
  simp only [map_add, map_zero] at he
  change MvPowerSeries.constantCoeff (MvPowerSeries.pderiv j
      (quadraticContract (fun b c => MvPowerSeries.pderiv k (christoffel G i b c)))) +
    MvPowerSeries.constantCoeff (MvPowerSeries.pderiv j (spatialConnection G i k)) +
    MvPowerSeries.constantCoeff (MvPowerSeries.pderiv j (spatialConnection G i k)) = 0 at he
  rw [constantCoeff_derivative_quadratic] at he
  change 0 + MvPowerSeries.constantCoeff (MvPowerSeries.pderiv j
      (∑ b : Index, christoffel G i b k * MvPowerSeries.X b)) +
    MvPowerSeries.constantCoeff (MvPowerSeries.pderiv j
      (∑ b : Index, christoffel G i b k * MvPowerSeries.X b)) = 0 at he
  rw [constantCoeff_derivative_linear] at he
  linear_combination (1 / 2 : ℂ) * he

theorem actual_connection_zero (g : MetricField)
    (hg : ∀ b c, AnalyticAt ℂ (fun y => g y b c) 0) (hd : (g 0).det ≠ 0)
    (hs : ∀ᶠ y in 𝓝 (0 : Point), ∀ b c, g y b c = g y c b)
    (hM : IsMarkedMetric (matrixTaylor g hg)) (hN : GeodesicNormal (matrixTaylor g hg))
    (a b m : Index) :
    connection g (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse g) 0 a b m = 0 := by
  have he := congrArg MvPowerSeries.constantCoeff (taylor_connection g hg hd hs a b m)
  rw [taylor_value] at he
  exact he.trans (marked_geodesic_christoffel_constant_zero _ hM hN m a b)

theorem actual_coordPartial_zero (g : MetricField)
    (hg : ∀ b c, AnalyticAt ℂ (fun y => g y b c) 0)
    (hM : IsMarkedMetric (matrixTaylor g hg)) (hN : GeodesicNormal (matrixTaylor g hg))
    (a b c : Index) : coordPartial a (fun y => g y b c) 0 = 0 := by
  have he := congrArg MvPowerSeries.constantCoeff
    (FormalNormalMetric.metric_compatibility (matrixTaylor g hg) hM b a c)
  simp only [map_sum, map_add, map_mul,
    marked_geodesic_christoffel_constant_zero _ hM hN, mul_zero, add_zero,
    Finset.sum_const_zero] at he
  change MvPowerSeries.constantCoeff
    (MvPowerSeries.pderiv a (taylor (fun y => g y b c) (hg b c))) = 0 at he
  rw [← taylor_coordPartial (fun y => g y b c) (hg b c) a, taylor_value] at he
  exact he

theorem actual_fderiv_zero (g : MetricField)
    (hg : ∀ b c, AnalyticAt ℂ (fun y => g y b c) 0)
    (hM : IsMarkedMetric (matrixTaylor g hg)) (hN : GeodesicNormal (matrixTaylor g hg))
    (b c : Index) : fderiv ℂ (fun y => g y b c) 0 = 0 := by
  have hk (a : Index) : fderiv ℂ (fun y => g y b c) 0 (Pi.single a (1 : ℂ)) = 0 :=
    (coordPartial_eq_fderiv _ 0 (hg b c).differentiableAt a).symm.trans
      (actual_coordPartial_zero g hg hM hN a b c)
  apply ContinuousLinearMap.ext
  intro v
  rw [clm_apply_coordinate_sum]
  simp only [hk, zero_mul, Finset.sum_const_zero, zero_apply]

end ProjectiveTwistorEinsteinGerms.ActualNormalMetricFirstJet
