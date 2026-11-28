module

public import ProjectiveTwistorEinsteinGerms.Curvature.GaussianCoordinateRicci

/-!
# The same Gaussian metric's spatial Ricci and evolution normal form

The spatial connection is the actual Gaussian connection restricted to the
same three coordinate directions.  Its curvature below differentiates those
same functions with the existing coordinate partials, at fixed time.
The final identities require the actual metric's analytic regularity and
invertibility.  They do not construct an analytic Cauchy solution.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.GaussianSpatialEvolution

open FixedTangent PlaneWaves CoordinateFields CKConstraintNormal
open GaussianCoordinateResidual GaussianCoordinateConnection GaussianCoordinateRicci
open scoped BigOperators

def spatialConnection (gamma : SpatialField) (x : Point) (i j k : SpatialIndex) : ℂ :=
  chartConnection gamma x i.succ j.succ k.succ

theorem spatialConnection_formula (gamma : SpatialField) (x : Point) (i j k : SpatialIndex) :
    spatialConnection gamma x i j k =
      ∑ l : SpatialIndex, (gamma x)⁻¹ k l * spatialLowerConnection gamma x i j l :=
  chartConnection_spatial_spatial_spatial gamma x i j k

def spatialRaisedCurvature (gamma : SpatialField) (x : Point) (a b c d : SpatialIndex) : ℂ :=
  chartPartial a.succ (fun y => spatialConnection gamma y b c d) x -
    chartPartial b.succ (fun y => spatialConnection gamma y a c d) x +
      ∑ n : SpatialIndex,
        (spatialConnection gamma x a n d * spatialConnection gamma x b c n -
          spatialConnection gamma x b n d * spatialConnection gamma x a c n)

def spatialRic (gamma : SpatialField) (x : Point) (i j : SpatialIndex) : ℂ :=
  ∑ a : SpatialIndex, spatialRaisedCurvature gamma x a i j a

def secondFundamentalSquare (gamma : SpatialField) (x : Point) (i j : SpatialIndex) : ℂ :=
  ∑ k : SpatialIndex, ∑ l : SpatialIndex,
    extrinsic gamma x i k * (gamma x)⁻¹ k l * extrinsic gamma x l j

private def crossLeft (gamma : SpatialField) (x : Point) (i j : SpatialIndex) : ℂ :=
  ∑ n : SpatialIndex, extrinsic gamma x i n * raisedK gamma x n j

private def crossRight (gamma : SpatialField) (x : Point) (i j : SpatialIndex) : ℂ :=
  ∑ n : SpatialIndex, raisedK gamma x n i * extrinsic gamma x n j

theorem inverse_symmetric (gamma : SpatialField)
    (hsym : ∀ y i j, gamma y i j = gamma y j i) (x : Point) (i j : SpatialIndex) :
    (gamma x)⁻¹ i j = (gamma x)⁻¹ j i := by
  have ht : (gamma x).transpose = gamma x := by
    ext a b
    exact hsym x b a
  have hi : ((gamma x)⁻¹).transpose = (gamma x)⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, ht]
  exact congrArg (fun M : SpatialMatrix => M j i) hi

private theorem crossLeft_eq_square (gamma : SpatialField)
    (hsym : ∀ y i j, gamma y i j = gamma y j i) (x : Point) (i j : SpatialIndex) :
    crossLeft gamma x i j = secondFundamentalSquare gamma x i j := by
  unfold crossLeft raisedK secondFundamentalSquare
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro l _
  rw [extrinsic_symmetric gamma hsym x j l]
  ring

private theorem crossRight_eq_square (gamma : SpatialField)
    (hsym : ∀ y i j, gamma y i j = gamma y j i) (x : Point) (i j : SpatialIndex) :
    crossRight gamma x i j = secondFundamentalSquare gamma x i j := by
  unfold crossRight raisedK secondFundamentalSquare
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro l _
  rw [inverse_symmetric gamma hsym x l k]
  ring

private theorem time_trace_term (gamma : SpatialField) (x : Point) (i j : SpatialIndex) :
    chartRaisedCurvature gamma x 0 i.succ j.succ 0 =
      chartPartial 0 (fun y => extrinsic gamma y i j) x - crossLeft gamma x i j := by
  rw [chartRaisedCurvature_eq, Fin.sum_univ_succ]
  simp [chartPartial, coordPartial, chartConnection_time_time,
    chartConnection_time_spatial_time, chartConnection_spatial_time_time,
    chartConnection_spatial_spatial_time, chartConnection_time_spatial_spatial,
    crossLeft, raisedK, Finset.sum_neg_distrib, sub_eq_add_neg]

private theorem spatial_trace_term (gamma : SpatialField) (x : Point)
    (a i j : SpatialIndex) :
    chartRaisedCurvature gamma x a.succ i.succ j.succ a.succ =
      spatialRaisedCurvature gamma x a i j a + raisedK gamma x a a * extrinsic gamma x i j -
        raisedK gamma x a i * extrinsic gamma x a j := by
  rw [chartRaisedCurvature_eq, Fin.sum_univ_succ]
  simp only [chartConnection_spatial_time_spatial, chartConnection_spatial_spatial_time]
  unfold spatialRaisedCurvature spatialConnection raisedK
  ring

private theorem spatial_trace_sum (gamma : SpatialField) (x : Point) (i j : SpatialIndex) :
    (∑ a : SpatialIndex, chartRaisedCurvature gamma x a.succ i.succ j.succ a.succ) =
      spatialRic gamma x i j + tau gamma x * extrinsic gamma x i j - crossRight gamma x i j := by
  simp only [spatial_trace_term, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [← Finset.sum_mul]
  rfl

theorem coordinateRicci_spatial (gamma : SpatialField)
    (hsym : ∀ y i j, gamma y i j = gamma y j i) (x : Point)
    (_hgamma : ∀ i j, AnalyticAt ℂ (fun y => gamma y i j) x) (hdet : (gamma x).det ≠ 0)
    (i j : SpatialIndex) :
    coordinateRicci gamma x i.succ j.succ = spatialRic gamma x i j +
      chartPartial 0 (fun y => extrinsic gamma y i j) x + tau gamma x * extrinsic gamma x i j -
        2 * secondFundamentalSquare gamma x i j := by
  rw [coordinateRicci_eq_trace gamma x hdet, Fin.sum_univ_succ,
    time_trace_term, spatial_trace_sum, crossLeft_eq_square gamma hsym,
    crossRight_eq_square gamma hsym]
  ring

def timeSecond (gamma : SpatialField) (x : Point) (i j : SpatialIndex) : ℂ :=
  chartPartial 0 (fun y => spatialFirst gamma y 0 i j) x

def timeFirstSquare (gamma : SpatialField) (x : Point) (i j : SpatialIndex) : ℂ :=
  ∑ k : SpatialIndex, ∑ l : SpatialIndex,
    spatialFirst gamma x 0 i k * (gamma x)⁻¹ k l * spatialFirst gamma x 0 l j

def evolutionRhs (gamma : SpatialField) (Lambda : ℂ) (x : Point) (i j : SpatialIndex) : ℂ :=
  -2 * spatialRic gamma x i j - tau gamma x * spatialFirst gamma x 0 i j +
    timeFirstSquare gamma x i j + 2 * Lambda * gamma x i j

theorem time_derivative_extrinsic (gamma : SpatialField) (x : Point) (i j : SpatialIndex) :
    chartPartial 0 (fun y => extrinsic gamma y i j) x = (1 / 2 : ℂ) * timeSecond gamma x i j := by
  exact WaveMetricGeometry.coordPartial_const_mul (1 / 2 : ℂ)
    (fun y => spatialFirst gamma y 0 i j) x (chartIndex 0)

theorem timeFirstSquare_eq_fourSquare (gamma : SpatialField) (x : Point) (i j : SpatialIndex) :
    timeFirstSquare gamma x i j = 4 * secondFundamentalSquare gamma x i j := by
  unfold timeFirstSquare secondFundamentalSquare
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro l _
  unfold extrinsic
  ring

theorem spatial_residual_normal_form (gamma : SpatialField)
    (hsym : ∀ y i j, gamma y i j = gamma y j i) (x : Point)
    (hgamma : ∀ i j, AnalyticAt ℂ (fun y => gamma y i j) x) (hdet : (gamma x).det ≠ 0)
    (Lambda : ℂ) (i j : SpatialIndex) :
    2 * (coordinateRicci gamma x i.succ j.succ - Lambda * gamma x i j) =
      timeSecond gamma x i j - evolutionRhs gamma Lambda x i j := by
  have hfirst : spatialFirst gamma x 0 i j = 2 * extrinsic gamma x i j := by
    unfold extrinsic
    ring
  rw [coordinateRicci_spatial gamma hsym x hgamma hdet,
    time_derivative_extrinsic]
  unfold evolutionRhs
  rw [timeFirstSquare_eq_fourSquare, hfirst]
  ring

theorem spatial_einstein_iff_evolution (gamma : SpatialField)
    (hsym : ∀ y i j, gamma y i j = gamma y j i) (x : Point)
    (hgamma : ∀ i j, AnalyticAt ℂ (fun y => gamma y i j) x) (hdet : (gamma x).det ≠ 0)
    (Lambda : ℂ) (i j : SpatialIndex) :
    coordinateRicci gamma x i.succ j.succ = Lambda * gamma x i j ↔
      timeSecond gamma x i j = evolutionRhs gamma Lambda x i j := by
  have h := spatial_residual_normal_form gamma hsym x hgamma hdet Lambda i j
  constructor
  · intro he
    rw [he, sub_self, mul_zero] at h
    exact sub_eq_zero.mp h.symm
  · intro he
    rw [he, sub_self] at h
    exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (by norm_num))

theorem analyticAt_spatialLowerConnection (gamma : SpatialField) {x : Point}
    (hgamma : ∀ i j, AnalyticAt ℂ (fun y => gamma y i j) x) (i j k : SpatialIndex) :
    AnalyticAt ℂ (fun y => spatialLowerConnection gamma y i j k) x :=
  (((analyticAt_chartPartial (hgamma j k) i.succ).fun_add
    (analyticAt_chartPartial (hgamma i k) j.succ)).fun_sub
      (analyticAt_chartPartial (hgamma i j) k.succ)).div_const

theorem analyticAt_spatialConnection (gamma : SpatialField) {x : Point}
    (hgamma : ∀ i j, AnalyticAt ℂ (fun y => gamma y i j) x) (hdet : (gamma x).det ≠ 0)
    (i j k : SpatialIndex) : AnalyticAt ℂ (fun y => spatialConnection gamma y i j k) x := by
  simp_rw [spatialConnection_formula]
  apply Finset.analyticAt_fun_sum
  intro l _
  exact (AnalyticMatrixInverse.analyticAt_inverse_component gamma hgamma hdet k l).fun_mul
    (analyticAt_spatialLowerConnection gamma hgamma i j l)

theorem analyticAt_spatialRaisedCurvature (gamma : SpatialField) {x : Point}
    (hgamma : ∀ i j, AnalyticAt ℂ (fun y => gamma y i j) x) (hdet : (gamma x).det ≠ 0)
    (a b c d : SpatialIndex) :
    AnalyticAt ℂ (fun y => spatialRaisedCurvature gamma y a b c d) x := by
  unfold spatialRaisedCurvature
  apply ((analyticAt_chartPartial (analyticAt_spatialConnection gamma hgamma hdet b c d)
    a.succ).fun_sub (analyticAt_chartPartial
      (analyticAt_spatialConnection gamma hgamma hdet a c d) b.succ)).fun_add
  apply Finset.analyticAt_fun_sum
  intro n _
  exact ((analyticAt_spatialConnection gamma hgamma hdet a n d).fun_mul
    (analyticAt_spatialConnection gamma hgamma hdet b c n)).fun_sub
      ((analyticAt_spatialConnection gamma hgamma hdet b n d).fun_mul
        (analyticAt_spatialConnection gamma hgamma hdet a c n))

theorem analyticAt_spatialRic (gamma : SpatialField) {x : Point}
    (hgamma : ∀ i j, AnalyticAt ℂ (fun y => gamma y i j) x) (hdet : (gamma x).det ≠ 0)
    (i j : SpatialIndex) : AnalyticAt ℂ (fun y => spatialRic gamma y i j) x := by
  unfold spatialRic
  apply Finset.analyticAt_fun_sum
  intro a _
  exact analyticAt_spatialRaisedCurvature gamma hgamma hdet a i j a

theorem analyticAt_timeFirstSquare (gamma : SpatialField) {x : Point}
    (hgamma : ∀ i j, AnalyticAt ℂ (fun y => gamma y i j) x) (hdet : (gamma x).det ≠ 0)
    (i j : SpatialIndex) : AnalyticAt ℂ (fun y => timeFirstSquare gamma y i j) x := by
  unfold timeFirstSquare
  apply Finset.analyticAt_fun_sum
  intro k _
  apply Finset.analyticAt_fun_sum
  intro l _
  exact ((analyticAt_chartPartial (hgamma i k) 0).fun_mul
    (AnalyticMatrixInverse.analyticAt_inverse_component gamma hgamma hdet k l)).fun_mul
      (analyticAt_chartPartial (hgamma l j) 0)

theorem analyticAt_evolutionRhs (gamma : SpatialField) {x : Point}
    (hgamma : ∀ i j, AnalyticAt ℂ (fun y => gamma y i j) x) (hdet : (gamma x).det ≠ 0)
    (Lambda : ℂ) (i j : SpatialIndex) :
    AnalyticAt ℂ (fun y => evolutionRhs gamma Lambda y i j) x := by
  exact ((((analyticAt_const.fun_mul (analyticAt_spatialRic gamma hgamma hdet i j)).fun_sub
    ((analyticAt_tau gamma hgamma hdet).fun_mul (analyticAt_chartPartial (hgamma i j) 0))).fun_add
      (analyticAt_timeFirstSquare gamma hgamma hdet i j)).fun_add
        (analyticAt_const.fun_mul (hgamma i j)))

end ProjectiveTwistorEinsteinGerms.GaussianSpatialEvolution
