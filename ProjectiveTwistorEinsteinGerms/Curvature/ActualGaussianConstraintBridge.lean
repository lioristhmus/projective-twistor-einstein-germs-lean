module

public import ProjectiveTwistorEinsteinGerms.Curvature.GaussianSpatialEvolution
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Tactic.FinCases
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import ProjectiveTwistorEinsteinGerms.Curvature.ActualScalarConstraintAnalytic
public import ProjectiveTwistorEinsteinGerms.Analysis.CKScalarMajorant
public import ProjectiveTwistorEinsteinGerms.Curvature.ActualConformalScalarCurvature
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Tactic.NoncommRing

/-!
# The actual Gaussian constraint is the time residual plus the spatial trace

All quantities use the same Gaussian metric `-dt^2 + gamma`, its ordinary
inverse, and `extrinsic gamma = (1/2) * actual time derivative of gamma`.
The norm square is complex bilinear. The local symmetry assumption includes
the Gaussian time direction. No independent second fundamental form,
evolution solution, Gauss-identity field or Einstein witness is supplied.

Only the final conjunction is public. The symmetric representative is used
inside the proof and the conclusion returns to the original metric germ.
The actual Gaussian identity is derived before imposing spatial Einstein.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.ActualGaussianConstraintBridge

open FixedTangent PlaneWaves CoordinateFields CKConstraintNormal
open GaussianCoordinateResidual GaussianCoordinateConnection GaussianCoordinateRicci
open GaussianSpatialEvolution
open scoped BigOperators Topology
open Filter

private theorem coord_partial_congr {f h : Point → ℂ} {x : Point}
    (he : f =ᶠ[𝓝 x] h) (a : Index) : coordPartial a f x = coordPartial a h x := by
  have ht : Tendsto (shift x a) (𝓝 (0 : ℂ)) (𝓝 x) := by
    have hc : ContinuousAt (shift x a) (0 : ℂ) := (continuous_shift x a).continuousAt
    simpa only [shift_zero] using hc.tendsto
  exact (he.comp_tendsto ht).deriv_eq

private theorem chart_partial_congr {f h : Point → ℂ} {x : Point}
    (he : f =ᶠ[𝓝 x] h) (a : Fin 4) : chartPartial a f x = chartPartial a h x :=
  coord_partial_congr he (chartIndex a)

private theorem chartConnection_germ_congr {gamma sigma : SpatialField} {x : Point}
    (he : gamma =ᶠ[𝓝 x] sigma) (a b c : Fin 4) :
    (fun y => chartConnection gamma y a b c) =ᶠ[𝓝 x]
      (fun y => chartConnection sigma y a b c) := by
  filter_upwards [he.eventuallyEq_nhds] with y hy
  have hm : GaussianCoordinateResidual.metric gamma =ᶠ[𝓝 y]
      GaussianCoordinateResidual.metric sigma := by
    filter_upwards [hy] with z hz
    ext i j
    simp only [GaussianCoordinateResidual.metric, hz]
  have hfirst : metricFirst (GaussianCoordinateResidual.metric gamma) y =
      metricFirst (GaussianCoordinateResidual.metric sigma) y := by
    funext i j k
    exact coord_partial_congr
      (hm.mono (fun z hz => congrArg (fun M => M j k) hz)) i
  have hi : inverse gamma y = inverse sigma y := by
    ext i j
    simp only [inverse, GaussianCoordinateResidual.metric, hy.eq_of_nhds]
  unfold chartConnection connection
  rw [hfirst, hi]

private theorem chartRaisedCurvature_congr {gamma sigma : SpatialField} {x : Point}
    (he : gamma =ᶠ[𝓝 x] sigma) (a b c d : Fin 4) :
    chartRaisedCurvature gamma x a b c d = chartRaisedCurvature sigma x a b c d := by
  have hc := chartConnection_germ_congr he
  have hp (i j k : Fin 4) : chartConnection gamma x i j k =
      chartConnection sigma x i j k := (hc i j k).eq_of_nhds
  rw [chartRaisedCurvature_eq, chartRaisedCurvature_eq,
    chart_partial_congr (hc b c d) a, chart_partial_congr (hc a c d) b]
  simp only [hp]

private theorem coordinateRicci_congr {gamma sigma : SpatialField} {x : Point}
    (he : gamma =ᶠ[𝓝 x] sigma) (hdet : (gamma x).det ≠ 0) :
    coordinateRicci gamma x = coordinateRicci sigma x := by
  have hdet' : (sigma x).det ≠ 0 := by simpa only [he.eq_of_nhds] using hdet
  ext b c
  rw [coordinateRicci_eq_trace gamma x hdet, coordinateRicci_eq_trace sigma x hdet']
  apply Finset.sum_congr rfl
  intro a _
  exact chartRaisedCurvature_congr he a b c a

private theorem spatialRic_congr {gamma sigma : SpatialField} {x : Point}
    (he : gamma =ᶠ[𝓝 x] sigma) : spatialRic gamma x = spatialRic sigma x := by
  have hc := chartConnection_germ_congr he
  have hp (a b c : Fin 4) : chartConnection gamma x a b c =
      chartConnection sigma x a b c := (hc a b c).eq_of_nhds
  ext i j
  unfold spatialRic
  apply Finset.sum_congr rfl
  intro a _
  unfold spatialRaisedCurvature spatialConnection
  rw [chart_partial_congr (hc i.succ j.succ a.succ) a.succ,
    chart_partial_congr (hc a.succ j.succ a.succ) i.succ]
  simp only [hp]

private theorem time_line_hasDerivAt {f : Point → ℂ} {x : Point}
    (hf : AnalyticAt ℂ f x) :
    HasDerivAt (fun t : ℂ => f (shift x (chartIndex 0) t))
      (chartPartial 0 f x) 0 := by
  have hf' : AnalyticAt ℂ f (shift x (chartIndex 0) 0) := by
    simpa only [shift_zero] using hf
  exact (hf'.comp (FiniteWaveGeometry.analyticAt_shift x (chartIndex 0))).differentiableAt.hasDerivAt

private def timeDerivative (F : Point → SpatialMatrix) (x : Point) : SpatialMatrix :=
  fun i j => chartPartial 0 (fun y => F y i j) x

private theorem timeDerivative_mul (A B : Point → SpatialMatrix) (x : Point)
    (hA : ∀ i j, AnalyticAt ℂ (fun y => A y i j) x)
    (hB : ∀ i j, AnalyticAt ℂ (fun y => B y i j) x) :
    timeDerivative (fun y => A y * B y) x =
      timeDerivative A x * B x + A x * timeDerivative B x := by
  ext i j
  have h := HasDerivAt.fun_sum (u := Finset.univ) (fun k _ =>
    (time_line_hasDerivAt (hA i k)).fun_mul (time_line_hasDerivAt (hB k j)))
  simpa only [timeDerivative, chartPartial, coordPartial, Matrix.mul_apply, Matrix.add_apply,
    Finset.sum_add_distrib, shift_zero] using h.deriv

private theorem timeDerivative_inverse (gamma : SpatialField) (x : Point)
    (hgamma : ∀ i j, AnalyticAt ℂ (fun y => gamma y i j) x)
    (hdet : (gamma x).det ≠ 0) :
    timeDerivative (fun y => (gamma y)⁻¹) x =
      -((gamma x)⁻¹ * (timeDerivative gamma x * (gamma x)⁻¹)) := by
  have hinv (i j : SpatialIndex) :=
    AnalyticMatrixInverse.analyticAt_inverse_component gamma hgamma hdet i j
  have hunit : ∀ᶠ y in 𝓝 x, (gamma y)⁻¹ * gamma y = 1 := by
    filter_upwards [(AnalyticMatrixInverse.analyticAt_det gamma hgamma).continuousAt.eventually_ne hdet]
      with y hy
    exact Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hy)
  have hz : timeDerivative (fun y => (gamma y)⁻¹ * gamma y) x = 0 := by
    ext i j
    have he : (fun y => ((gamma y)⁻¹ * gamma y) i j) =ᶠ[𝓝 x]
        (fun _ => (1 : SpatialMatrix) i j) :=
      hunit.mono (fun y hy => congrArg (fun M => M i j) hy)
    change chartPartial 0 (fun y => ((gamma y)⁻¹ * gamma y) i j) x = 0
    rw [chart_partial_congr he 0]
    simp [chartPartial, coordPartial]
  have hm := timeDerivative_mul (fun y => (gamma y)⁻¹) gamma x hinv hgamma
  rw [hz] at hm
  have hright := Matrix.mul_nonsing_inv (gamma x) (isUnit_iff_ne_zero.mpr hdet)
  have hh := congrArg (fun M : SpatialMatrix => M * (gamma x)⁻¹) hm.symm
  simp only [Matrix.add_mul, Matrix.zero_mul, Matrix.mul_assoc, hright,
    Matrix.mul_one] at hh
  ext i j
  have hij := congrArg (fun M : SpatialMatrix => M i j) hh
  change timeDerivative (fun y => (gamma y)⁻¹) x i j +
    ((gamma x)⁻¹ * (timeDerivative gamma x * (gamma x)⁻¹)) i j = 0 at hij
  change timeDerivative (fun y => (gamma y)⁻¹) x i j =
    -((gamma x)⁻¹ * (timeDerivative gamma x * (gamma x)⁻¹)) i j
  linear_combination hij

private theorem inverse_derivative_contraction (gamma : SpatialField)
    (hsym : ∀ y i j, gamma y i j = gamma y j i) (x : Point)
    (hgamma : ∀ i j, AnalyticAt ℂ (fun y => gamma y i j) x)
    (hdet : (gamma x).det ≠ 0) :
    (∑ i : SpatialIndex, ∑ j : SpatialIndex,
      timeDerivative (fun y => (gamma y)⁻¹) x i j * extrinsic gamma x i j) =
        -2 * bilinearNormSq gamma x := by
  have hd := timeDerivative_inverse gamma x hgamma hdet
  have htime : timeDerivative gamma x = (2 : ℂ) • extrinsic gamma x := by
    ext i j
    change spatialFirst gamma x 0 i j = 2 * extrinsic gamma x i j
    unfold extrinsic
    ring
  rw [htime] at hd
  have hentry (i j : SpatialIndex) :
      timeDerivative (fun y => (gamma y)⁻¹) x i j * extrinsic gamma x i j =
        ∑ k : SpatialIndex, ∑ l : SpatialIndex,
          -2 * ((gamma x)⁻¹ i k * (gamma x)⁻¹ j l *
            extrinsic gamma x i j * extrinsic gamma x k l) := by
    rw [hd]
    change -(∑ k : SpatialIndex, (gamma x)⁻¹ i k *
      (∑ l : SpatialIndex, (2 * extrinsic gamma x k l) * (gamma x)⁻¹ l j)) *
        extrinsic gamma x i j = _
    rw [neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro k _
    rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro l _
    rw [inverse_symmetric gamma hsym x l j]
    ring
  simp_rw [hentry]
  simp only [bilinearNormSq, Finset.mul_sum]

private theorem time_derivative_tau_contracted (gamma : SpatialField)
    (hsym : ∀ y i j, gamma y i j = gamma y j i) (x : Point)
    (hgamma : ∀ i j, AnalyticAt ℂ (fun y => gamma y i j) x)
    (hdet : (gamma x).det ≠ 0) :
    chartPartial 0 (tau gamma) x =
      (∑ i : SpatialIndex, ∑ j : SpatialIndex,
        (gamma x)⁻¹ i j * chartPartial 0 (fun y => extrinsic gamma y i j) x) -
          2 * bilinearNormSq gamma x := by
  have hinv (i j : SpatialIndex) :=
    AnalyticMatrixInverse.analyticAt_inverse_component gamma hgamma hdet i j
  have h := HasDerivAt.fun_sum (u := Finset.univ) (fun i _ =>
    HasDerivAt.fun_sum (u := Finset.univ) (fun j _ =>
      (time_line_hasDerivAt (hinv i j)).fun_mul
        (time_line_hasDerivAt (analyticAt_extrinsic gamma hgamma i j))))
  have he : chartPartial 0 (tau gamma) x =
      (∑ i : SpatialIndex, ∑ j : SpatialIndex,
        timeDerivative (fun y => (gamma y)⁻¹) x i j * extrinsic gamma x i j) +
      (∑ i : SpatialIndex, ∑ j : SpatialIndex,
        (gamma x)⁻¹ i j * chartPartial 0 (fun y => extrinsic gamma y i j) x) := by
    simpa only [tau, raisedK, timeDerivative, chartPartial, coordPartial, shift_zero,
      Finset.sum_add_distrib] using h.deriv
  rw [inverse_derivative_contraction gamma hsym x hgamma hdet] at he
  rw [he]
  ring

private theorem square_contraction (gamma : SpatialField)
    (hsym : ∀ y i j, gamma y i j = gamma y j i) (x : Point) :
    (∑ i : SpatialIndex, ∑ j : SpatialIndex,
      (gamma x)⁻¹ i j * secondFundamentalSquare gamma x i j) =
        bilinearNormSq gamma x := by
  unfold secondFundamentalSquare bilinearNormSq
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro l _
  rw [extrinsic_symmetric gamma hsym x l k]
  ring

private theorem spatial_residual_trace (gamma : SpatialField)
    (hsym : ∀ y i j, gamma y i j = gamma y j i) (x : Point)
    (hgamma : ∀ i j, AnalyticAt ℂ (fun y => gamma y i j) x)
    (hdet : (gamma x).det ≠ 0) (Lambda : ℂ) :
    (∑ i : SpatialIndex, ∑ j : SpatialIndex,
      (gamma x)⁻¹ i j *
        (coordinateRicci gamma x i.succ j.succ - Lambda * gamma x i j)) =
      (∑ i : SpatialIndex, ∑ j : SpatialIndex,
        (gamma x)⁻¹ i j * spatialRic gamma x i j) +
          chartPartial 0 (tau gamma) x + (tau gamma x)^2 - 3 * Lambda := by
  have ht : (∑ i : SpatialIndex, ∑ j : SpatialIndex,
      (gamma x)⁻¹ i j * (tau gamma x * extrinsic gamma x i j)) =
        tau gamma x * tau gamma x := by
    calc
      _ = tau gamma x * (∑ i : SpatialIndex, ∑ j : SpatialIndex,
          (gamma x)⁻¹ i j * extrinsic gamma x i j) := by
        simp only [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        ring
      _ = _ := by rw [← tau_eq_covariant_trace gamma x]
  have hq : (∑ i : SpatialIndex, ∑ j : SpatialIndex,
      (gamma x)⁻¹ i j * (2 * secondFundamentalSquare gamma x i j)) =
        2 * bilinearNormSq gamma x := by
    rw [← square_contraction gamma hsym x]
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hl : (∑ i : SpatialIndex, ∑ j : SpatialIndex,
      (gamma x)⁻¹ i j * (Lambda * gamma x i j)) = 3 * Lambda := by
    calc
      _ = Lambda * (∑ i : SpatialIndex, ∑ j : SpatialIndex,
          (gamma x)⁻¹ i j * gamma x i j) := by
        simp only [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        ring
      _ = _ := by rw [inverse_metric_trace (gamma x) (hsym x) hdet]; ring
  have hd := time_derivative_tau_contracted gamma hsym x hgamma hdet
  simp_rw [coordinateRicci_spatial gamma hsym x hgamma hdet]
  simp only [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [ht, hq, hl]
  linear_combination -hd

private theorem constraint_identity_global (gamma : SpatialField)
    (hsym : ∀ y i j, gamma y i j = gamma y j i) (x : Point)
    (hgamma : ∀ i j, AnalyticAt ℂ (fun y => gamma y i j) x)
    (hdet : (gamma x).det ≠ 0) (Lambda : ℂ) :
    (∑ i : SpatialIndex, ∑ j : SpatialIndex,
      (gamma x)⁻¹ i j * spatialRic gamma x i j) + (tau gamma x)^2 -
        bilinearNormSq gamma x - 2 * Lambda =
      hamiltonian gamma Lambda x + ∑ i : SpatialIndex, ∑ j : SpatialIndex,
        (gamma x)⁻¹ i j *
          (coordinateRicci gamma x i.succ j.succ - Lambda * gamma x i j) := by
  rw [spatial_residual_trace gamma hsym x hgamma hdet Lambda]
  unfold hamiltonian
  rw [ricci_time_time gamma hsym x hgamma hdet]
  ring

/-- For the same actual Gaussian flow, C=H00+trace_gamma S. If its spatial
Einstein residual vanishes at the point, the same constraint equals H00.
Symmetry is only required on a time-and-space neighborhood of that point. -/
theorem actual_constraint_identity (gamma : SpatialField) (Lambda : ℂ) (x : Point)
    (hSym : ∀ᶠ y in 𝓝 x, ∀ i j, gamma y i j = gamma y j i)
    (hgamma : ∀ i j, AnalyticAt ℂ (fun y => gamma y i j) x)
    (hdet : (gamma x).det ≠ 0) :
    ((∑ i : SpatialIndex, ∑ j : SpatialIndex,
      (gamma x)⁻¹ i j * spatialRic gamma x i j) + (tau gamma x)^2 -
        bilinearNormSq gamma x - 2 * Lambda =
      hamiltonian gamma Lambda x + ∑ i : SpatialIndex, ∑ j : SpatialIndex,
        (gamma x)⁻¹ i j *
          (coordinateRicci gamma x i.succ j.succ - Lambda * gamma x i j)) ∧
    ((∀ i j : SpatialIndex,
      coordinateRicci gamma x i.succ j.succ - Lambda * gamma x i j = 0) →
      (∑ i : SpatialIndex, ∑ j : SpatialIndex,
        (gamma x)⁻¹ i j * spatialRic gamma x i j) + (tau gamma x)^2 -
          bilinearNormSq gamma x - 2 * Lambda = hamiltonian gamma Lambda x) := by
  let sigma : SpatialField := fun y i j => (gamma y i j + gamma y j i) / (2 : ℂ)
  have hsigmasym (y : Point) (i j : SpatialIndex) : sigma y i j = sigma y j i := by
    dsimp only [sigma]
    ring
  have he : sigma =ᶠ[𝓝 x] gamma := by
    filter_upwards [hSym] with y hy
    ext i j
    dsimp only [sigma]
    rw [hy i j]
    ring
  have hsigma (i j : SpatialIndex) : AnalyticAt ℂ (fun y => sigma y i j) x :=
    ((hgamma i j).fun_add (hgamma j i)).div_const (c := (2 : ℂ))
  have hsigmadet : (sigma x).det ≠ 0 := by simpa only [he.eq_of_nhds] using hdet
  have hK : extrinsic sigma x = extrinsic gamma x := by
    ext i j
    unfold extrinsic spatialFirst
    rw [chart_partial_congr
      (he.mono (fun y hy => congrArg (fun M => M i j) hy)) 0]
  have htau : tau sigma x = tau gamma x := by
    unfold tau raisedK
    rw [he.eq_of_nhds, hK]
  have hnorm : bilinearNormSq sigma x = bilinearNormSq gamma x := by
    unfold bilinearNormSq
    rw [he.eq_of_nhds, hK]
  have hRic : coordinateRicci sigma x = coordinateRicci gamma x :=
    coordinateRicci_congr he hsigmadet
  have hSpatial : spatialRic sigma x = spatialRic gamma x := spatialRic_congr he
  have hmain := constraint_identity_global sigma hsigmasym x hsigma hsigmadet Lambda
  have hreturn :
      (∑ i : SpatialIndex, ∑ j : SpatialIndex,
        (gamma x)⁻¹ i j * spatialRic gamma x i j) + (tau gamma x)^2 -
          bilinearNormSq gamma x - 2 * Lambda =
        hamiltonian gamma Lambda x + ∑ i : SpatialIndex, ∑ j : SpatialIndex,
          (gamma x)⁻¹ i j *
            (coordinateRicci gamma x i.succ j.succ - Lambda * gamma x i j) := by
    simpa only [hamiltonian, he.eq_of_nhds, htau, hnorm, hRic, hSpatial] using hmain
  refine ⟨hreturn, ?_⟩
  intro hspatial
  simpa only [hspatial, mul_zero, Finset.sum_const_zero, add_zero] using hreturn

end ProjectiveTwistorEinsteinGerms.ActualGaussianConstraintBridge


namespace ProjectiveTwistorEinsteinGerms.ActualGaussianFirstOrderSystem

open FixedTangent PlaneWaves CoordinateFields CKConstraintNormal
open GaussianCoordinateResidual GaussianCoordinateConnection GaussianCoordinateRicci
open GaussianSpatialEvolution
open scoped BigOperators Topology Matrix.Norms.Elementwise

abbrev Row := Fin 2 ⊕ SpatialIndex
abbrev State := Row → SpatialMatrix
abbrev Gradient := SpatialIndex → State
abbrev MetricJet := SpatialMatrix × (SpatialIndex → SpatialMatrix)
abbrev Joint := (ℂ × State) × Gradient

theorem state_component_count : Fintype.card (Row × SpatialIndex × SpatialIndex) = 45 := by
  decide

def entry (r : Row) (i j : SpatialIndex) : State →L[ℂ] ℂ :=
  (ContinuousLinearMap.proj (R := ℂ) j : (SpatialIndex → ℂ) →L[ℂ] ℂ).comp
    ((ContinuousLinearMap.proj (R := ℂ) i : SpatialMatrix →L[ℂ] (SpatialIndex → ℂ)).comp
      (ContinuousLinearMap.proj (R := ℂ) r : State →L[ℂ] SpatialMatrix))

theorem entry_apply (r : Row) (i j : SpatialIndex) (U : State) : entry r i j U = U r i j := rfl

def metricEntry (i j : SpatialIndex) : MetricJet →L[ℂ] ℂ :=
  (ContinuousLinearMap.proj j).comp
    ((ContinuousLinearMap.proj i).comp
      (ContinuousLinearMap.fst ℂ SpatialMatrix (SpatialIndex → SpatialMatrix)))

def firstEntry (a i j : SpatialIndex) : MetricJet →L[ℂ] ℂ :=
  (ContinuousLinearMap.proj j).comp ((ContinuousLinearMap.proj i).comp
    ((ContinuousLinearMap.proj a).comp
      (ContinuousLinearMap.snd ℂ SpatialMatrix (SpatialIndex → SpatialMatrix))))

def metricJetCLM : State →L[ℂ] MetricJet :=
  (ContinuousLinearMap.proj (Sum.inl (0 : Fin 2))).prod
    (ContinuousLinearMap.pi (fun a : SpatialIndex => ContinuousLinearMap.proj (Sum.inr a)))

/-- In a spatial direction a,the metric part changes by the stored P_a. -/
def metricDriftCLM (a : SpatialIndex) : State →L[ℂ] MetricJet :=
  (ContinuousLinearMap.proj (Sum.inr a)).prod 0

/-- Only derivatives of P enter the highest part of the actual spatial Ricci. -/
def highestInputCLM (a : SpatialIndex) : Gradient →L[ℂ] MetricJet :=
  (0 : Gradient →L[ℂ] SpatialMatrix).prod
    (ContinuousLinearMap.pi (fun b : SpatialIndex =>
      (ContinuousLinearMap.proj (R := ℂ) (Sum.inr b) : State →L[ℂ] SpatialMatrix).comp
        (ContinuousLinearMap.proj (R := ℂ) a : Gradient →L[ℂ] State)))

/-- The literal spatial-connection coefficient of the SAME metric/first jet. -/
def connectionCoefficient (i j k : SpatialIndex) (w : MetricJet) : ℂ :=
  ∑ l : SpatialIndex, w.1⁻¹ k l *
    ((w.2 i j l + w.2 j i l - w.2 l i j) / 2)

theorem analyticAt_connectionCoefficient (w : MetricJet) (hd : w.1.det ≠ 0)
    (i j k : SpatialIndex) : AnalyticAt ℂ (connectionCoefficient i j k) w := by
  apply Finset.analyticAt_fun_sum
  intro l _
  have hi : AnalyticAt ℂ (fun z : MetricJet => z.1⁻¹ k l) w :=
    AnalyticMatrixInverse.analyticAt_inverse_component (fun z : MetricJet => z.1)
      (fun a b => (metricEntry a b).analyticAt w) hd k l
  have hl : AnalyticAt ℂ (fun z : MetricJet =>
      (z.2 i j l + z.2 j i l - z.2 l i j) / 2) w :=
    ((((firstEntry i j l).analyticAt w).fun_add
      ((firstEntry j i l).analyticAt w)).fun_sub
        ((firstEntry l i j).analyticAt w)).div_const (c := (2 : ℂ))
  exact hi.fun_mul hl

def ricciLower (U : State) (i j : SpatialIndex) : ℂ :=
  ∑ a : SpatialIndex, (
    fderiv ℂ (connectionCoefficient i j a) (metricJetCLM U) (metricDriftCLM a U) -
      fderiv ℂ (connectionCoefficient a j a) (metricJetCLM U) (metricDriftCLM i U) +
      ∑ n : SpatialIndex,
        (connectionCoefficient a n a (metricJetCLM U) * connectionCoefficient i j n (metricJetCLM U) -
          connectionCoefficient i n a (metricJetCLM U) * connectionCoefficient a j n (metricJetCLM U)))

/-- A computed CLM in all independent spatial jets,not a normal-form witness. -/
def ricciHighestCLM (U : State) : Gradient →L[ℂ] SpatialMatrix :=
  ContinuousLinearMap.pi (fun i => ContinuousLinearMap.pi (fun j =>
    ∑ a : SpatialIndex, (
      (fderiv ℂ (connectionCoefficient i j a) (metricJetCLM U)).comp (highestInputCLM a) -
        (fderiv ℂ (connectionCoefficient a j a) (metricJetCLM U)).comp (highestInputCLM i))))

theorem ricciHighest_apply (U : State) (W : Gradient) (i j : SpatialIndex) :
    ricciHighestCLM U W i j = ∑ a : SpatialIndex, (
      fderiv ℂ (connectionCoefficient i j a) (metricJetCLM U) (highestInputCLM a W) -
        fderiv ℂ (connectionCoefficient a j a) (metricJetCLM U) (highestInputCLM i W)) := by
  change (∑ a : SpatialIndex,
    ((fderiv ℂ (connectionCoefficient i j a) (metricJetCLM U)).comp (highestInputCLM a) -
      (fderiv ℂ (connectionCoefficient a j a) (metricJetCLM U)).comp (highestInputCLM i))) W = _
  simp only [_root_.sum_apply, _root_.sub_apply, ContinuousLinearMap.comp_apply]

def ricciJet (U : State) (W : Gradient) (i j : SpatialIndex) : ℂ :=
  ricciLower U i j + ricciHighestCLM U W i j

def traceK (U : State) : ℂ :=
  ∑ i : SpatialIndex, ∑ j : SpatialIndex,
    (U (Sum.inl (0 : Fin 2)))⁻¹ i j * U (Sum.inl (1 : Fin 2)) i j

def squareK (U : State) (i j : SpatialIndex) : ℂ :=
  ∑ k : SpatialIndex, ∑ l : SpatialIndex,
    U (Sum.inl (1 : Fin 2)) i k * (U (Sum.inl (0 : Fin 2)))⁻¹ k l *
      U (Sum.inl (1 : Fin 2)) l j

def rhs0 (Lambda : ℂ) (U : State) : State
  | Sum.inl b => Fin.cases
      (fun i j => 2 * U (Sum.inl (1 : Fin 2)) i j)
      (fun _ : Fin 1 => fun i j => -ricciLower U i j - traceK U * U (Sum.inl (1 : Fin 2)) i j +
        2 * squareK U i j + Lambda * U (Sum.inl (0 : Fin 2)) i j) b
  | Sum.inr _ => 0

def highestCLM (U : State) : Gradient →L[ℂ] State :=
  ContinuousLinearMap.pi (fun r => ContinuousLinearMap.pi (fun i =>
    ContinuousLinearMap.pi (fun j => match r with
      | Sum.inl b => Fin.cases (0 : Gradient →L[ℂ] ℂ)
          (fun _ : Fin 1 => -((ContinuousLinearMap.proj j).comp
            ((ContinuousLinearMap.proj i).comp (ricciHighestCLM U)))) b
      | Sum.inr a => (2 : ℂ) • ((entry (Sum.inl (1 : Fin 2)) i j).comp
          (ContinuousLinearMap.proj a)))))

def rhs (Lambda : ℂ) (U : State) (W : Gradient) : State := rhs0 Lambda U + highestCLM U W

theorem rhs_components (Lambda : ℂ) (U : State) (W : Gradient) :
    (∀ i j, rhs Lambda U W (Sum.inl (0 : Fin 2)) i j = 2 * U (Sum.inl (1 : Fin 2)) i j) ∧
    (∀ i j, rhs Lambda U W (Sum.inl (1 : Fin 2)) i j =
      -ricciJet U W i j - traceK U * U (Sum.inl (1 : Fin 2)) i j +
        2 * squareK U i j + Lambda * U (Sum.inl (0 : Fin 2)) i j) ∧
    ∀ a i j, rhs Lambda U W (Sum.inr a) i j = 2 * W a (Sum.inl (1 : Fin 2)) i j := by
  refine ⟨?_, ?_, ?_⟩
  · intro i j
    change 2 * U (Sum.inl (1 : Fin 2)) i j + 0 = _
    exact add_zero _
  · intro i j
    change (-ricciLower U i j - traceK U * U (Sum.inl (1 : Fin 2)) i j +
      2 * squareK U i j + Lambda * U (Sum.inl (0 : Fin 2)) i j) +
      -(ricciHighestCLM U W i j) = _
    unfold ricciJet
    ring
  · intro a i j
    change 0 + 2 * W a (Sum.inl (1 : Fin 2)) i j = _
    exact zero_add _

private theorem analytic_eval
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    {f : E → F →L[ℂ] ℂ} {g : E → F} {x : E}
    (hf : AnalyticAt ℂ f x) (hg : AnalyticAt ℂ g x) :
    AnalyticAt ℂ (fun y => f y (g y)) x := by
  exact ((ContinuousLinearMap.id ℂ (F →L[ℂ] ℂ)).analyticAt_bilinear (f x, g x)).comp
    (f := fun y => (f y, g y)) (hf.prod hg)

/-- Joint analyticity in Lambda,state and ALL independent gradient entries.
Only the actual gamma determinant is needed at the seed. -/
theorem analyticAt_rhs (z : Joint) (hd : (z.1.2 (Sum.inl (0 : Fin 2))).det ≠ 0) :
    AnalyticAt ℂ (fun w : Joint => rhs w.1.1 w.1.2 w.2) z := by
  let : NormedAddCommGroup MetricJet := inferInstance
  let : NormedSpace ℂ MetricJet := inferInstance
  let : NormedAddCommGroup (MetricJet →L[ℂ] ℂ) :=
    ContinuousLinearMap.toNormedAddCommGroup
  let : NormedSpace ℂ (MetricJet →L[ℂ] ℂ) :=
    ContinuousLinearMap.toNormedSpace
  let S : Joint →L[ℂ] State := (ContinuousLinearMap.snd ℂ ℂ State).comp
    (ContinuousLinearMap.fst ℂ (ℂ × State) Gradient)
  let T : Joint →L[ℂ] ℂ := (ContinuousLinearMap.fst ℂ ℂ State).comp
    (ContinuousLinearMap.fst ℂ (ℂ × State) Gradient)
  have hs : AnalyticAt ℂ (fun w : Joint => w.1.2) z := S.analyticAt z
  have hjet : AnalyticAt ℂ (fun w : Joint => metricJetCLM w.1.2) z :=
    (metricJetCLM.analyticAt z.1.2).comp (f := fun w : Joint => w.1.2) hs
  have he (r : Row) (i j : SpatialIndex) :
      AnalyticAt ℂ (fun w : Joint => w.1.2 r i j) z := by
    have h := ((entry r i j).analyticAt z.1.2).comp (f := fun w : Joint => w.1.2) hs
    have hfun : (fun w : Joint => entry r i j w.1.2) = (fun w => w.1.2 r i j) := by
      funext w
      rfl
    change AnalyticAt ℂ (fun w : Joint => entry r i j w.1.2) z at h
    rw [hfun] at h
    exact h
  have hi (i j : SpatialIndex) : AnalyticAt ℂ
      (fun w : Joint => (w.1.2 (Sum.inl (0 : Fin 2)))⁻¹ i j) z :=
    AnalyticMatrixInverse.analyticAt_inverse_component
      (fun w : Joint => w.1.2 (Sum.inl (0 : Fin 2)))
      (he (Sum.inl (0 : Fin 2))) hd i j
  have hc (i j k : SpatialIndex) : AnalyticAt ℂ
      (fun w : Joint => connectionCoefficient i j k (metricJetCLM w.1.2)) z :=
    (analyticAt_connectionCoefficient (metricJetCLM z.1.2) hd i j k).comp
      (f := fun w : Joint => metricJetCLM w.1.2) hjet
  have hD (i j k : SpatialIndex) : AnalyticAt ℂ
      (fun w : Joint => fderiv ℂ (connectionCoefficient i j k) (metricJetCLM w.1.2)) z := by
    have hf : AnalyticAt ℂ (fderiv ℂ (connectionCoefficient i j k)) (metricJetCLM z.1.2) :=
      (analyticAt_connectionCoefficient (metricJetCLM z.1.2) hd i j k).fderiv
    exact hf.comp (f := fun w : Joint => metricJetCLM w.1.2) hjet
  have hDrift (a : SpatialIndex) : AnalyticAt ℂ
      (fun w : Joint => metricDriftCLM a w.1.2) z :=
    ((metricDriftCLM a).analyticAt z.1.2).comp (f := fun w : Joint => w.1.2) hs
  have hHigh (a : SpatialIndex) : AnalyticAt ℂ
      (fun w : Joint => highestInputCLM a w.2) z :=
    ((highestInputCLM a).analyticAt z.2).comp
      (f := fun w : Joint => w.2) analyticAt_snd
  have hLow (i j : SpatialIndex) : AnalyticAt ℂ (fun w : Joint => ricciLower w.1.2 i j) z := by
    apply Finset.analyticAt_fun_sum
    intro a _
    apply ((analytic_eval (hD i j a) (hDrift a)).fun_sub
      (analytic_eval (hD a j a) (hDrift i))).fun_add
    apply Finset.analyticAt_fun_sum
    intro n _
    exact ((hc a n a).fun_mul (hc i j n)).fun_sub ((hc i n a).fun_mul (hc a j n))
  have hTop (i j : SpatialIndex) : AnalyticAt ℂ
      (fun w : Joint => ricciHighestCLM w.1.2 w.2 i j) z := by
    simp_rw [ricciHighest_apply]
    apply Finset.analyticAt_fun_sum
    intro a _
    exact (analytic_eval (hD i j a) (hHigh a)).fun_sub (analytic_eval (hD a j a) (hHigh i))
  have hTrace : AnalyticAt ℂ (fun w : Joint => traceK w.1.2) z := by
    apply Finset.analyticAt_fun_sum
    intro i _
    apply Finset.analyticAt_fun_sum
    intro j _
    exact (hi i j).fun_mul (he (Sum.inl (1 : Fin 2)) i j)
  have hSquare (i j : SpatialIndex) : AnalyticAt ℂ (fun w : Joint => squareK w.1.2 i j) z := by
    apply Finset.analyticAt_fun_sum
    intro k _
    apply Finset.analyticAt_fun_sum
    intro l _
    exact ((he (Sum.inl (1 : Fin 2)) i k).fun_mul (hi k l)).fun_mul
      (he (Sum.inl (1 : Fin 2)) l j)
  apply AnalyticAt.pi
  intro r
  apply AnalyticAt.pi
  intro i
  apply AnalyticAt.pi
  intro j
  cases r with
  | inl b =>
    fin_cases b
    · change AnalyticAt ℂ (fun w : Joint => rhs w.1.1 w.1.2 w.2 (Sum.inl (0 : Fin 2)) i j) z
      have hh : AnalyticAt ℂ (fun w : Joint => 2 * w.1.2 (Sum.inl (1 : Fin 2)) i j) z :=
        analyticAt_const.fun_mul (he (Sum.inl (1 : Fin 2)) i j)
      have hfun : (fun w : Joint => rhs w.1.1 w.1.2 w.2 (Sum.inl (0 : Fin 2)) i j) =
          (fun w => 2 * w.1.2 (Sum.inl (1 : Fin 2)) i j) := by
        funext w
        exact (rhs_components w.1.1 w.1.2 w.2).1 i j
      rw [hfun]
      exact hh
    · change AnalyticAt ℂ (fun w : Joint => rhs w.1.1 w.1.2 w.2 (Sum.inl (1 : Fin 2)) i j) z
      have hh : AnalyticAt ℂ (fun w : Joint =>
          -(ricciLower w.1.2 i j + ricciHighestCLM w.1.2 w.2 i j) -
            traceK w.1.2 * w.1.2 (Sum.inl (1 : Fin 2)) i j +
            2 * squareK w.1.2 i j + w.1.1 * w.1.2 (Sum.inl (0 : Fin 2)) i j) z :=
        (((hLow i j).fun_add (hTop i j)).neg.fun_sub
          (hTrace.fun_mul (he (Sum.inl (1 : Fin 2)) i j))).fun_add
            (analyticAt_const.fun_mul (hSquare i j)) |>.fun_add
              ((T.analyticAt z).fun_mul (he (Sum.inl (0 : Fin 2)) i j))
      have hfun : (fun w : Joint => rhs w.1.1 w.1.2 w.2 (Sum.inl (1 : Fin 2)) i j) =
          (fun w => -(ricciLower w.1.2 i j + ricciHighestCLM w.1.2 w.2 i j) -
            traceK w.1.2 * w.1.2 (Sum.inl (1 : Fin 2)) i j + 2 * squareK w.1.2 i j +
              w.1.1 * w.1.2 (Sum.inl (0 : Fin 2)) i j) := by
        funext w
        exact (rhs_components w.1.1 w.1.2 w.2).2.1 i j
      rw [hfun]
      exact hh
  | inr a =>
    let E : Gradient →L[ℂ] ℂ := (entry (Sum.inl (1 : Fin 2)) i j).comp (ContinuousLinearMap.proj a)
    have hE : AnalyticAt ℂ (fun w : Joint => w.2 a (Sum.inl (1 : Fin 2)) i j) z := by
      have h := (E.analyticAt z.2).comp (f := fun w : Joint => w.2) analyticAt_snd
      have hfun : (fun w : Joint => E w.2) =
          (fun w => w.2 a (Sum.inl (1 : Fin 2)) i j) := by
        funext w
        rfl
      change AnalyticAt ℂ (fun w : Joint => E w.2) z at h
      rw [hfun] at h
      exact h
    have hh : AnalyticAt ℂ (fun w : Joint => 2 * w.2 a (Sum.inl (1 : Fin 2)) i j) z :=
      analyticAt_const.fun_mul hE
    have hfun : (fun w : Joint => rhs w.1.1 w.1.2 w.2 (Sum.inr a) i j) =
        (fun w => 2 * w.2 a (Sum.inl (1 : Fin 2)) i j) := by
      funext w
      exact (rhs_components w.1.1 w.1.2 w.2).2.2 a i j
    rw [hfun]
    exact hh

/-- In particular,the actual lower source and every computed highest column
are analytic on the SAME state space;there is no coefficient witness input. -/
theorem analyticAt_coefficients (z : ℂ × State)
    (hd : (z.2 (Sum.inl (0 : Fin 2))).det ≠ 0) :
    AnalyticAt ℂ (fun w : ℂ × State => rhs0 w.1 w.2) z ∧
    ∀ W : Gradient, AnalyticAt ℂ (fun w : ℂ × State => highestCLM w.2 W) z := by
  have hR (W : Gradient) : AnalyticAt ℂ
      (fun w : ℂ × State => rhs w.1 w.2 W) z :=
    (analyticAt_rhs (z, W) hd).comp (f := fun w : ℂ × State => (w, W))
      (analyticAt_id.prod analyticAt_const)
  have hZero : AnalyticAt ℂ (fun w : ℂ × State => rhs0 w.1 w.2) z := by
    simpa only [rhs, map_zero, add_zero] using hR (0 : Gradient)
  refine ⟨hZero, ?_⟩
  intro W
  have he : (fun w : ℂ × State => rhs w.1 w.2 W - rhs0 w.1 w.2) =
      fun w : ℂ × State => highestCLM w.2 W := by
    funext w
    change (rhs0 w.1 w.2 + highestCLM w.2 W) - rhs0 w.1 w.2 = _
    exact add_sub_cancel_left _ _
  rw [← he]
  exact (hR W).sub hZero

def actualState (gamma K : SpatialField) (x : Point) : State
  | Sum.inl b => Fin.cases (gamma x) (fun _ : Fin 1 => K x) b
  | Sum.inr a => fun i j => spatialFirst gamma x a.succ i j

def direction (a : Fin 4) : Point := Pi.single (chartIndex a) (1 : ℂ)

def actualGradient (U : Point → State) (x : Point) : Gradient :=
  fun a => fderiv ℂ U x (direction a.succ)

def Equation (Lambda : ℂ) (U : Point → State) (x : Point) : Prop :=
  fderiv ℂ U x (direction 0) = rhs Lambda (U x) (actualGradient U x)

private theorem chart_partial_fderiv {f : Point → ℂ} {x : Point}
    (hf : AnalyticAt ℂ f x) (a : Fin 4) :
    chartPartial a f x = fderiv ℂ f x (direction a) := by
  have hl : (fun t : ℂ => x + t • direction a) = fun t => shift x (chartIndex a) t := by
    funext t b
    by_cases h : b = chartIndex a
    · subst b
      simp [direction, shift]
    · simp [direction, shift, h]
  have h := DirectionalDerivatives.line_deriv_eq_directional hf (direction a)
  have hline : (fun t : ℂ => f (x + t • direction a)) =
      (fun t => f (shift x (chartIndex a) t)) := by
    funext t
    exact congrArg f (congrFun hl t)
  rw [hline] at h
  exact h

private theorem chart_partial_clm
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (L : E →L[ℂ] ℂ) (U : Point → E) (x : Point) (hU : AnalyticAt ℂ U x) (a : Fin 4) :
    chartPartial a (fun y => L (U y)) x = L (fderiv ℂ U x (direction a)) := by
  have h := L.hasFDerivAt.comp x hU.differentiableAt.hasFDerivAt
  simp only [Function.comp_def] at h
  have ha : AnalyticAt ℂ (fun y => L (U y)) x :=
    (L.analyticAt (U x)).comp (f := U) hU
  rw [chart_partial_fderiv ha a, h.fderiv]
  rfl

theorem analyticAt_actualState (gamma K : SpatialField) (x : Point)
    (hg : ∀ i j, AnalyticAt ℂ (fun y => gamma y i j) x)
    (hk : ∀ i j, AnalyticAt ℂ (fun y => K y i j) x) :
    AnalyticAt ℂ (actualState gamma K) x := by
  apply AnalyticAt.pi
  intro r
  apply AnalyticAt.pi
  intro i
  apply AnalyticAt.pi
  intro j
  cases r with
  | inl b => exact Fin.cases (hg i j) (fun _ : Fin 1 => hk i j) b
  | inr a => exact analyticAt_chartPartial (hg i j) a.succ

theorem connectionCoefficient_actual (gamma K : SpatialField) (x : Point)
    (i j k : SpatialIndex) :
    connectionCoefficient i j k (metricJetCLM (actualState gamma K x)) =
      spatialConnection gamma x i j k := by
  rw [spatialConnection_formula]
  rfl

private theorem metric_jet_direction (gamma K : SpatialField) (x : Point)
    (hg : ∀ i j, AnalyticAt ℂ (fun y => gamma y i j) x)
    (hk : ∀ i j, AnalyticAt ℂ (fun y => K y i j) x) (a : SpatialIndex) :
    fderiv ℂ (fun y => metricJetCLM (actualState gamma K y)) x (direction a.succ) =
      metricDriftCLM a (actualState gamma K x) +
        highestInputCLM a (actualGradient (actualState gamma K) x) := by
  have hU := analyticAt_actualState gamma K x hg hk
  have hd := metricJetCLM.hasFDerivAt.comp x hU.differentiableAt.hasFDerivAt
  simp only [Function.comp_def] at hd
  have he := congrArg (fun D : Point →L[ℂ] MetricJet => D (direction a.succ)) hd.fderiv
  refine he.trans ?_
  apply Prod.ext
  · ext i j
    change actualGradient (actualState gamma K) x a (Sum.inl (0 : Fin 2)) i j =
      spatialFirst gamma x a.succ i j + 0
    rw [add_zero]
    exact (chart_partial_clm (entry (Sum.inl (0 : Fin 2)) i j)
      (actualState gamma K) x hU a.succ).symm
  · ext b i j
    change actualGradient (actualState gamma K) x a (Sum.inr b) i j =
      0 + actualGradient (actualState gamma K) x a (Sum.inr b) i j
    exact (zero_add _).symm

private theorem connection_derivative_actual (gamma K : SpatialField) (x : Point)
    (hg : ∀ i j, AnalyticAt ℂ (fun y => gamma y i j) x)
    (hk : ∀ i j, AnalyticAt ℂ (fun y => K y i j) x) (hd : (gamma x).det ≠ 0)
    (a i j k : SpatialIndex) :
    chartPartial a.succ (fun y => spatialConnection gamma y i j k) x =
      fderiv ℂ (connectionCoefficient i j k) (metricJetCLM (actualState gamma K x))
        (metricDriftCLM a (actualState gamma K x)) +
      fderiv ℂ (connectionCoefficient i j k) (metricJetCLM (actualState gamma K x))
        (highestInputCLM a (actualGradient (actualState gamma K) x)) := by
  let H : Point → MetricJet := fun y => metricJetCLM (actualState gamma K y)
  have hH : AnalyticAt ℂ H x := (metricJetCLM.analyticAt (actualState gamma K x)).comp
    (f := actualState gamma K) (analyticAt_actualState gamma K x hg hk)
  have hdetH : (H x).1.det ≠ 0 := by
    change (gamma x).det ≠ 0
    exact hd
  have hc := analyticAt_connectionCoefficient (H x) hdetH i j k
  have he : (fun y => spatialConnection gamma y i j k) =
      (fun y => connectionCoefficient i j k (H y)) :=
    funext (fun y => (connectionCoefficient_actual gamma K y i j k).symm)
  have hD := hc.differentiableAt.hasFDerivAt.comp x hH.differentiableAt.hasFDerivAt
  simp only [Function.comp_def] at hD
  have ha : AnalyticAt ℂ (fun y => connectionCoefficient i j k (H y)) x :=
    hc.comp (f := H) hH
  rw [he, chart_partial_fderiv ha a.succ, hD.fderiv]
  change fderiv ℂ (connectionCoefficient i j k) (H x)
    (fderiv ℂ H x (direction a.succ)) = _
  rw [metric_jet_direction gamma K x hg hk a, map_add]

/-- Exact actual spatial Ricci recovery;no Ricci/principal-part witness. -/
theorem ricciJet_actual (gamma K : SpatialField) (x : Point)
    (hg : ∀ i j, AnalyticAt ℂ (fun y => gamma y i j) x)
    (hk : ∀ i j, AnalyticAt ℂ (fun y => K y i j) x) (hd : (gamma x).det ≠ 0)
    (i j : SpatialIndex) :
    ricciJet (actualState gamma K x) (actualGradient (actualState gamma K) x) i j =
      spatialRic gamma x i j := by
  unfold ricciJet ricciLower
  rw [ricciHighest_apply, ← Finset.sum_add_distrib]
  unfold spatialRic spatialRaisedCurvature
  apply Finset.sum_congr rfl
  intro a _
  rw [connection_derivative_actual gamma K x hg hk hd a i j a,
    connection_derivative_actual gamma K x hg hk hd i a j a]
  simp_rw [← connectionCoefficient_actual gamma K x]
  ring

/-- At the literal holonomic lift,the first-order Equation is exactly the
two original Gaussian equations together with the P-row evolution. A point
identity alone is NOT used to differentiate the first equation as a germ. -/
theorem actual_equation_iff (gamma K : SpatialField) (Lambda : ℂ) (x : Point)
    (hg : ∀ i j, AnalyticAt ℂ (fun y => gamma y i j) x)
    (hk : ∀ i j, AnalyticAt ℂ (fun y => K y i j) x) (hd : (gamma x).det ≠ 0) :
    Equation Lambda (actualState gamma K) x ↔
      (∀ i j, chartPartial 0 (fun y => gamma y i j) x = 2 * K x i j) ∧
      (∀ i j, chartPartial 0 (fun y => K y i j) x = -spatialRic gamma x i j -
        traceK (actualState gamma K x) * K x i j + 2 * squareK (actualState gamma K x) i j +
          Lambda * gamma x i j) ∧
      ∀ a i j : SpatialIndex, chartPartial 0 (fun y => spatialFirst gamma y a.succ i j) x =
        2 * chartPartial a.succ (fun y => K y i j) x := by
  have hU := analyticAt_actualState gamma K x hg hk
  have hD (r : Row) (i j : SpatialIndex) (a : Fin 4) :
      chartPartial a (fun y => actualState gamma K y r i j) x =
        fderiv ℂ (actualState gamma K) x (direction a) r i j := by
    have h := chart_partial_clm (entry r i j) (actualState gamma K) x hU a
    change chartPartial a (fun y => actualState gamma K y r i j) x =
      fderiv ℂ (actualState gamma K) x (direction a) r i j at h
    exact h
  have hR := rhs_components Lambda (actualState gamma K x) (actualGradient (actualState gamma K) x)
  have hRic (i j : SpatialIndex) := ricciJet_actual gamma K x hg hk hd i j
  constructor
  · intro he
    have hE (r : Row) (i j : SpatialIndex) :
        chartPartial 0 (fun y => actualState gamma K y r i j) x =
          rhs Lambda (actualState gamma K x) (actualGradient (actualState gamma K) x) r i j := by
      rw [hD]
      exact congrArg (fun T : State => T r i j) he
    refine ⟨?_, ?_, ?_⟩
    · intro i j
      exact (hE (Sum.inl (0 : Fin 2)) i j).trans (hR.1 i j)
    · intro i j
      have h := (hE (Sum.inl (1 : Fin 2)) i j).trans (hR.2.1 i j)
      rw [hRic i j] at h
      exact h
    · intro a i j
      have h := (hE (Sum.inr a) i j).trans (hR.2.2 a i j)
      change chartPartial 0 (fun y => spatialFirst gamma y a.succ i j) x =
        2 * fderiv ℂ (actualState gamma K) x (direction a.succ) (Sum.inl (1 : Fin 2)) i j at h
      rw [← hD (Sum.inl (1 : Fin 2)) i j a.succ] at h
      exact h
  · rintro ⟨hGamma, hK, hP⟩
    change fderiv ℂ (actualState gamma K) x (direction 0) =
      rhs Lambda (actualState gamma K x) (actualGradient (actualState gamma K) x)
    ext r i j
    rw [← hD]
    cases r with
    | inl b =>
      fin_cases b
      · change chartPartial 0 (fun y => gamma y i j) x =
          rhs Lambda (actualState gamma K x) (actualGradient (actualState gamma K) x)
            (Sum.inl (0 : Fin 2)) i j
        exact (hGamma i j).trans (hR.1 i j).symm
      · change chartPartial 0 (fun y => K y i j) x =
          rhs Lambda (actualState gamma K x) (actualGradient (actualState gamma K) x)
            (Sum.inl (1 : Fin 2)) i j
        have hh := hR.2.1 i j
        rw [hRic i j] at hh
        exact (hK i j).trans hh.symm
    | inr a =>
      change chartPartial 0 (fun y => spatialFirst gamma y a.succ i j) x =
        rhs Lambda (actualState gamma K x) (actualGradient (actualState gamma K) x) (Sum.inr a) i j
      have hh := hD (Sum.inl (1 : Fin 2)) i j a.succ
      change chartPartial a.succ (fun y => K y i j) x =
        actualGradient (actualState gamma K) x a (Sum.inl (1 : Fin 2)) i j at hh
      exact (hP a i j).trans ((congrArg (fun z : ℂ => 2 * z) hh).trans (hR.2.2 a i j).symm)

end ProjectiveTwistorEinsteinGerms.ActualGaussianFirstOrderSystem


namespace ProjectiveTwistorEinsteinGerms.ActualGaussianFiniteCKAdapter

open FixedTangent PlaneWaves CoordinateFields CKConstraintNormal
open GaussianCoordinateResidual GaussianCoordinateConnection ActualConstraintJets
open ActualGaussianFirstOrderSystem CKMajorizedSeriesAnalyticReconstruction
open CKActualQuasilinearPDEGerm
open scoped BigOperators Topology Matrix.Norms.Elementwise

abbrev FiniteState := Fin 45 → ℂ
abbrev FiniteGradient := SpatialIndex → FiniteState
abbrev NativePoint (q : Nat) := Fin (1 + (q + 1) + 3) → ℂ
abbrev Source (q : Nat) := (Option (Fin (q + 1) ⊕ SpatialIndex) ⊕ Fin 45) → ℂ
abbrev Parameter (q : Nat) := (Fin q → ℂ) × ℂ

def stateIndexEquiv : (Row × SpatialIndex × SpatialIndex) ≃ Fin 45 :=
  ((finSumFinEquiv : Row ≃ Fin 5).prodCongr
    (finProdFinEquiv : SpatialIndex × SpatialIndex ≃ Fin 9)).trans finProdFinEquiv

def stateLinearEquiv : State ≃ₗ[ℂ] FiniteState where
  toFun U j := U (stateIndexEquiv.symm j).1 (stateIndexEquiv.symm j).2.1
    (stateIndexEquiv.symm j).2.2
  invFun u r i j := u (stateIndexEquiv (r, i, j))
  left_inv U := by
    funext r i j
    change U (stateIndexEquiv.symm (stateIndexEquiv (r, i, j))).1
      (stateIndexEquiv.symm (stateIndexEquiv (r, i, j))).2.1
      (stateIndexEquiv.symm (stateIndexEquiv (r, i, j))).2.2 = U r i j
    rw [Equiv.symm_apply_apply]
  right_inv u := by
    funext j
    exact congrArg u (stateIndexEquiv.apply_symm_apply j)
  map_add' U V := by funext j; rfl
  map_smul' a U := by funext j; rfl

theorem encode_norm (U : State) : ‖stateLinearEquiv U‖ ≤ ‖U‖ := by
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg U)).mpr
  intro j
  exact (norm_le_pi_norm (U (stateIndexEquiv.symm j).1 (stateIndexEquiv.symm j).2.1)
    (stateIndexEquiv.symm j).2.2).trans
      ((norm_le_pi_norm (U (stateIndexEquiv.symm j).1) (stateIndexEquiv.symm j).2.1).trans
        (norm_le_pi_norm U (stateIndexEquiv.symm j).1))

theorem decode_norm (u : FiniteState) : ‖stateLinearEquiv.symm u‖ ≤ ‖u‖ := by
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg u)).mpr
  intro r
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg u)).mpr
  intro i
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg u)).mpr
  intro j
  exact norm_le_pi_norm u (stateIndexEquiv (r, i, j))

def stateIsometry : State ≃ₗᵢ[ℂ] FiniteState :=
  LinearIsometryEquiv.ofBounds stateLinearEquiv encode_norm decode_norm

def decodeStateCLM : FiniteState →L[ℂ] State :=
  stateIsometry.symm.toContinuousLinearEquiv.toContinuousLinearMap

def decodeGradientCLM : FiniteGradient →L[ℂ] Gradient :=
  ContinuousLinearMap.pi (fun a => decodeStateCLM.comp (ContinuousLinearMap.proj a))

def gradientBasis (j : Fin 45) (a : SpatialIndex) : Gradient :=
  Pi.single a (decodeStateCLM (Pi.single j (1 : ℂ)))

private def finiteGradientBasis (a : SpatialIndex) (j : Fin 45) : FiniteGradient :=
  Pi.single a (Pi.single j (1 : ℂ))

private theorem finite_gradient_basis_entry (a b : SpatialIndex) (j k : Fin 45) :
    finiteGradientBasis a j b k =
      if b = a then (if k = j then 1 else 0) else 0 := by
  classical
  by_cases h : b = a
  · subst b
    simp [finiteGradientBasis, Pi.single_apply]
  · simp [finiteGradientBasis, h]

private theorem finite_gradient_expansion (W : FiniteGradient) :
    W = ∑ a : SpatialIndex, ∑ j : Fin 45,
      W a j • finiteGradientBasis a j := by
  classical
  funext a j
  simp only [Finset.sum_apply, Pi.smul_apply, finite_gradient_basis_entry, smul_eq_mul]
  simp [mul_ite]

private theorem decode_gradient_basis (a : SpatialIndex) (j : Fin 45) :
    decodeGradientCLM (finiteGradientBasis a j) = gradientBasis j a := by
  classical
  funext b
  by_cases h : b = a
  · subst b
    simp [decodeGradientCLM, finiteGradientBasis, gradientBasis]
  · simp [decodeGradientCLM, finiteGradientBasis, gradientBasis, h, map_zero]

private theorem finite_linear_columns (H : FiniteGradient →L[ℂ] FiniteState)
    (W : FiniteGradient) (i : Fin 45) :
    H W i =
      ∑ j : Fin 45, ∑ a : SpatialIndex,
        H (finiteGradientBasis a j) i * W a j := by
  classical
  calc
    _ = H (∑ a : SpatialIndex, ∑ j : Fin 45, W a j • finiteGradientBasis a j) i :=
      congrArg (fun Z : FiniteGradient => H Z i)
        (finite_gradient_expansion W)
    _ = ∑ a : SpatialIndex, ∑ j : Fin 45,
        W a j * H (finiteGradientBasis a j) i := by
      simp only [map_sum, map_smul, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul]
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro a _
      exact mul_comm _ _

theorem highest_columns (U : State) (W : FiniteGradient) (i : Fin 45) :
    stateIsometry (highestCLM U (decodeGradientCLM W)) i =
      ∑ j : Fin 45, ∑ a : SpatialIndex,
        stateIsometry (highestCLM U (gradientBasis j a)) i * W a j := by
  let H : FiniteGradient →L[ℂ] FiniteState :=
    stateIsometry.toContinuousLinearEquiv.toContinuousLinearMap.comp
      ((highestCLM U).comp decodeGradientCLM)
  have h := finite_linear_columns H W i
  change stateIsometry (highestCLM U (decodeGradientCLM W)) i =
    ∑ j : Fin 45, ∑ a : SpatialIndex,
      stateIsometry (highestCLM U (decodeGradientCLM (finiteGradientBasis a j))) i * W a j at h
  simpa only [decode_gradient_basis] using h

def parameterIndexEquiv (q : Nat) : Fin (q + 1) ≃ (Fin q ⊕ Fin 1) := finSumFinEquiv.symm

def lambdaIndex (q : Nat) : Fin (q + 1) :=
  (parameterIndexEquiv q).symm (Sum.inr (0 : Fin 1))

def nativeParameterCLM (q : Nat) : NativePoint q →L[ℂ] Parameter q :=
  (ContinuousLinearMap.pi (fun i : Fin q => ContinuousLinearMap.proj
    ((jointIndexEquiv (q + 1) 3).symm
      (some (Sum.inl ((parameterIndexEquiv q).symm (Sum.inl i))))))).prod
    (ContinuousLinearMap.proj ((jointIndexEquiv (q + 1) 3).symm
      (some (Sum.inl (lambdaIndex q)))))

def nativeParameters (q : Nat) (Lambda0 : ℂ) (x : NativePoint q) : Parameter q :=
  ((0 : Fin q → ℂ), Lambda0) + nativeParameterCLM q x

def nativeSpatialCLM (q : Nat) : NativePoint q →L[ℂ] SpatialPoint :=
  ContinuousLinearMap.pi (fun a : SpatialIndex => ContinuousLinearMap.proj
    ((jointIndexEquiv (q + 1) 3).symm (some (Sum.inr a))))

def initialPointCLM (q : Nat) : NativePoint q →L[ℂ] Point :=
  gaussianPointCLM.comp ((0 : NativePoint q →L[ℂ] ℂ).prod (nativeSpatialCLM q))

def profilePoint (q : Nat) (Lambda0 : ℂ) (x : NativePoint q) : CoefficientBase (Parameter q) :=
  (nativeParameters q Lambda0 x, initialPointCLM q x)

theorem profilePoint_zero (q : Nat) (Lambda0 : ℂ) :
    profilePoint q Lambda0 0 = (((0 : Fin q → ℂ), Lambda0), (0 : Point)) := by
  simp only [profilePoint, nativeParameters, map_zero, add_zero]

def sourceLambdaCLM (q : Nat) : Source q →L[ℂ] ℂ :=
  ContinuousLinearMap.proj (Sum.inl (some (Sum.inl (lambdaIndex q))))

def sourceStateCLM (q : Nat) : Source q →L[ℂ] State :=
  decodeStateCLM.comp (ContinuousLinearMap.pi (fun i : Fin 45 =>
    ContinuousLinearMap.proj (Sum.inr i)))

def nativeF0 (q : Nat) (Lambda0 : ℂ) (i : Fin 45) (z : Source q) : ℂ :=
  stateIsometry (rhs0 (Lambda0 + sourceLambdaCLM q z) (sourceStateCLM q z)) i

def nativeA (q : Nat) (i j : Fin 45) (a : SpatialIndex) (z : Source q) : ℂ :=
  stateIsometry (highestCLM (sourceStateCLM q z) (gradientBasis j a)) i

theorem analyticAt_native_coefficients (q : Nat) (Lambda0 : ℂ) (z : Source q)
    (hd : ((sourceStateCLM q z) (Sum.inl (0 : Fin 2))).det ≠ 0) :
    (∀ i, AnalyticAt ℂ (nativeF0 q Lambda0 i) z) ∧
    ∀ i j a, AnalyticAt ℂ (nativeA q i j a) z := by
  let H : Source q → ℂ × State := fun w =>
    (Lambda0 + sourceLambdaCLM q w, sourceStateCLM q w)
  have hH : AnalyticAt ℂ H z :=
    (analyticAt_const.add ((sourceLambdaCLM q).analyticAt z)).prod
      ((sourceStateCLM q).analyticAt z)
  have hc := analyticAt_coefficients (H z) hd
  let E (i : Fin 45) : State →L[ℂ] ℂ := (ContinuousLinearMap.proj i).comp
    stateIsometry.toContinuousLinearEquiv.toContinuousLinearMap
  refine ⟨?_, ?_⟩
  · intro i
    exact ((E i).analyticAt _).comp
      (f := fun w : Source q => rhs0 (H w).1 (H w).2)
      (hc.1.comp (f := H) hH)
  · intro i j a
    exact ((E i).analyticAt _).comp
      (f := fun w : Source q => highestCLM (H w).2 (gradientBasis j a))
      ((hc.2 (gradientBasis j a)).comp (f := H) hH)

def profileState (q : Nat) (G0 K0 : Parameter q → SpatialField)
    (w : CoefficientBase (Parameter q)) : State := actualState (G0 w.1) (K0 w.1) w.2

def nativeProfile (q : Nat) (Lambda0 : ℂ) (G0 K0 : Parameter q → SpatialField)
    (i : Fin 45) (x : NativePoint q) : ℂ :=
  stateIsometry (profileState q G0 K0 (profilePoint q Lambda0 x)) i

theorem analyticAt_nativeProfile (q : Nat) (Lambda0 : ℂ) (G0 K0 : Parameter q → SpatialField)
    (hG : ∀ i j, AnalyticAt ℂ
      (fun w : CoefficientBase (Parameter q) => G0 w.1 w.2 i j) ((0, Lambda0), 0))
    (hK : ∀ i j, AnalyticAt ℂ
      (fun w : CoefficientBase (Parameter q) => K0 w.1 w.2 i j) ((0, Lambda0), 0)) :
    ∀ i, AnalyticAt ℂ (nativeProfile q Lambda0 G0 K0 i) 0 := by
  have hState : AnalyticAt ℂ (profileState q G0 K0) (((0 : Fin q → ℂ), Lambda0), 0) := by
    apply AnalyticAt.pi
    intro r
    apply AnalyticAt.pi
    intro i
    apply AnalyticAt.pi
    intro j
    cases r with
    | inl b => exact Fin.cases (hG i j) (fun _ : Fin 1 => hK i j) b
    | inr a => exact analyticAt_joint_spatialPartial (hG i j) a
  have hPoint : AnalyticAt ℂ (profilePoint q Lambda0) 0 :=
    (analyticAt_const.add ((nativeParameterCLM q).analyticAt 0)).prod ((initialPointCLM q).analyticAt 0)
  have hComp : AnalyticAt ℂ
      (fun x : NativePoint q => profileState q G0 K0 (profilePoint q Lambda0 x)) 0 :=
    hState.comp_of_eq hPoint (profilePoint_zero q Lambda0)
  intro i
  let E : State →L[ℂ] ℂ := (ContinuousLinearMap.proj i).comp
    stateIsometry.toContinuousLinearEquiv.toContinuousLinearMap
  exact (E.analyticAt _).comp
    (f := fun x : NativePoint q => profileState q G0 K0 (profilePoint q Lambda0 x)) hComp

def nativeState (q : Nat) (V : Fin 45 → NativePoint q → ℂ) (x : NativePoint q) : State :=
  decodeStateCLM (fun i => V i x)

def nativeGradient (q : Nat) (U : NativePoint q → State) (x : NativePoint q) : Gradient :=
  fun a => fderiv ℂ U x
    (Pi.single (ActualQuasilinearInitialProfile.tangentIndex (q + 1) 3 a) (1 : ℂ))

def NativeEquation (q : Nat) (Lambda0 : ℂ) (U : NativePoint q → State) (x : NativePoint q) : Prop :=
  fderiv ℂ U x (Pi.single (ActualQuasilinearInitialProfile.normalIndex (q + 1) 3) (1 : ℂ)) =
    rhs (nativeParameters q Lambda0 x).2 (U x) (nativeGradient q U x)

theorem native_equation_iff (q : Nat) (Lambda0 : ℂ)
    (V : Fin 45 → NativePoint q → ℂ) (x : NativePoint q)
    (hV : AnalyticAt ℂ (fun y i => V i y) x) :
    ActualQuasilinearInitialProfile.Equation (q + 1) 3 45
      (nativeF0 q Lambda0) (nativeA q) V x ↔
        NativeEquation q Lambda0 (nativeState q V) x := by
  have hd (e : NativePoint q) :
      stateIsometry (fderiv ℂ (nativeState q V) x e) =
        fderiv ℂ (fun y i => V i y) x e := by
    have h : HasFDerivAt (nativeState q V)
        (decodeStateCLM.comp (fderiv ℂ (fun y i => V i y) x)) x :=
      decodeStateCLM.hasFDerivAt.comp x hV.differentiableAt.hasFDerivAt
    rw [h.fderiv]
    exact stateIsometry.apply_symm_apply _
  have hs (i : Fin 45) (e : NativePoint q) : fderiv ℂ (V i) x e =
      stateIsometry (fderiv ℂ (nativeState q V) x e) i := by
    rw [hd]
    exact congrArg (fun L => L e) (fderiv_apply hV.differentiableAt i)
  let W : FiniteGradient := fun a j => fderiv ℂ (V j) x
    (Pi.single (ActualQuasilinearInitialProfile.tangentIndex (q + 1) 3 a) (1 : ℂ))
  have hW : decodeGradientCLM W = nativeGradient q (nativeState q V) x := by
    funext a
    apply stateIsometry.injective
    funext j
    change stateIsometry (stateIsometry.symm (W a)) j =
      stateIsometry (nativeGradient q (nativeState q V) x a) j
    rw [stateIsometry.apply_symm_apply]
    exact hs j _
  have hR (i : Fin 45) :
      stateIsometry (rhs (nativeParameters q Lambda0 x).2 (nativeState q V x)
        (nativeGradient q (nativeState q V) x)) i =
      nativeF0 q Lambda0 i (sourceTuple (q + 1) 3 45 V x) +
        ∑ j : Fin 45, ∑ a : SpatialIndex,
          nativeA q i j a (sourceTuple (q + 1) 3 45 V x) * W a j := by
    rw [rhs, map_add, Pi.add_apply, ← hW, highest_columns]
    rfl
  constructor
  · intro h
    change fderiv ℂ (nativeState q V) x
      (Pi.single (ActualQuasilinearInitialProfile.normalIndex (q + 1) 3) (1 : ℂ)) =
        rhs (nativeParameters q Lambda0 x).2 (nativeState q V x) (nativeGradient q (nativeState q V) x)
    apply stateIsometry.injective
    funext i
    rw [← hs, hR]
    exact h i
  · intro h
    change fderiv ℂ (nativeState q V) x
      (Pi.single (ActualQuasilinearInitialProfile.normalIndex (q + 1) 3) (1 : ℂ)) =
        rhs (nativeParameters q Lambda0 x).2 (nativeState q V x) (nativeGradient q (nativeState q V) x) at h
    intro i
    rw [hs, h, hR]

/-- One initialized CK call constructs the SAME analytic native State
family for the actual Gaussian RHS. G0/K0 are actual joint analytic inputs;
the P profile is their actual spatial derivative,not an extra input field.
The physical center is point0,parameter q0=0,Lambda0 arbitrary complex. -/
theorem exists_native_initialized_gaussian (q : Nat) (Lambda0 : ℂ)
    (G0 K0 : Parameter q → SpatialField)
    (hG : ∀ i j, AnalyticAt ℂ
      (fun w : CoefficientBase (Parameter q) => G0 w.1 w.2 i j) ((0, Lambda0), 0))
    (hK : ∀ i j, AnalyticAt ℂ
      (fun w : CoefficientBase (Parameter q) => K0 w.1 w.2 i j) ((0, Lambda0), 0))
    (hdet : (G0 ((0 : Fin q → ℂ), Lambda0) (0 : Point)).det ≠ 0) :
    ∃ r : ℝ, 0 < r ∧ ∃ V : Fin 45 → NativePoint q → ℂ,
      AnalyticOnNhd ℂ (fun x i => V i x) (Metric.ball 0 r) ∧
      AnalyticOnNhd ℂ (nativeState q V) (Metric.ball 0 r) ∧
      (∀ x : NativePoint q, ‖x‖ < r →
        x (ActualQuasilinearInitialProfile.normalIndex (q + 1) 3) = 0 →
          nativeState q V x = profileState q G0 K0 (profilePoint q Lambda0 x)) ∧
      ∀ x : NativePoint q, ‖x‖ < r → NativeEquation q Lambda0 (nativeState q V) x := by
  let b := nativeProfile q Lambda0 G0 K0
  let z : Source q := sourceTuple (q + 1) 3 45
    (ActualQuasilinearInitialProfile.extension (q + 1) 3 45 b) 0
  have hSeed : sourceStateCLM q z =
      profileState q G0 K0 (((0 : Fin q → ℂ), Lambda0), (0 : Point)) := by
    change stateIsometry.symm (stateIsometry (profileState q G0 K0
      (profilePoint q Lambda0 (ActualQuasilinearInitialProfile.eraseNormal (q + 1) 3 0)))) = _
    rw [stateIsometry.symm_apply_apply, map_zero, profilePoint_zero]
  have hd : ((sourceStateCLM q z) (Sum.inl (0 : Fin 2))).det ≠ 0 := by
    rw [hSeed]
    exact hdet
  obtain ⟨hF, hA⟩ := analyticAt_native_coefficients q Lambda0 z hd
  obtain ⟨r, hr, V, hAn, hPlane, hPDE⟩ :=
    ActualQuasilinearInitialProfile.exists_initialized_analytic_pde (q + 1) 3 45
      b (nativeF0 q Lambda0) (nativeA q)
      (analyticAt_nativeProfile q Lambda0 G0 K0 hG hK) hF hA
  refine ⟨r, hr, V, hAn, ?_, ?_, ?_⟩
  · intro x hx
    exact (decodeStateCLM.analyticAt _).comp
      (f := fun y : NativePoint q => fun i => V i y) (hAn x hx)
  · intro x hx hn
    have h : (fun i => V i x) = stateIsometry (profileState q G0 K0 (profilePoint q Lambda0 x)) :=
      funext (hPlane x hx hn)
    change stateIsometry.symm (fun i => V i x) = _
    rw [h, stateIsometry.symm_apply_apply]
  · intro x hx
    apply (native_equation_iff q Lambda0 V x (hAn x (by
      simpa only [Metric.mem_ball, dist_zero_right] using hx))).mp
    exact hPDE x hx

def actualToNativeCLM (q : Nat) : CoefficientBase (Parameter q) →L[ℂ] NativePoint q :=
  ContinuousLinearMap.pi (fun j => match jointIndexEquiv (q + 1) 3 j with
    | none => (ContinuousLinearMap.proj (chartIndex 0)).comp
        (ContinuousLinearMap.snd ℂ (Parameter q) Point)
    | some (Sum.inl b) => match parameterIndexEquiv q b with
      | Sum.inl i => (ContinuousLinearMap.proj i).comp
          ((ContinuousLinearMap.fst ℂ (Fin q → ℂ) ℂ).comp
            (ContinuousLinearMap.fst ℂ (Parameter q) Point))
      | Sum.inr _ => (ContinuousLinearMap.snd ℂ (Fin q → ℂ) ℂ).comp
          (ContinuousLinearMap.fst ℂ (Parameter q) Point)
    | some (Sum.inr a) => (ContinuousLinearMap.proj (chartIndex a.succ)).comp
        (ContinuousLinearMap.snd ℂ (Parameter q) Point))

def pullbackChart (q : Nat) (Lambda0 : ℂ)
    (w : CoefficientBase (Parameter q)) : NativePoint q :=
  actualToNativeCLM q (w - (((0 : Fin q → ℂ), Lambda0), (0 : Point)))

theorem pullback_data (q : Nat) (Lambda0 : ℂ) (w : CoefficientBase (Parameter q)) :
    nativeParameters q Lambda0 (pullbackChart q Lambda0 w) = w.1 ∧
    pullbackChart q Lambda0 w (ActualQuasilinearInitialProfile.normalIndex (q + 1) 3) =
      w.2 (chartIndex 0) ∧
    ∀ a : SpatialIndex, nativeSpatialCLM q (pullbackChart q Lambda0 w) a = w.2 (chartIndex a.succ) := by
  refine ⟨?_, ?_, ?_⟩
  · apply Prod.ext
    · funext i
      simp [nativeParameters, nativeParameterCLM, pullbackChart, actualToNativeCLM]
    · simp [nativeParameters, nativeParameterCLM, pullbackChart, actualToNativeCLM,
        lambdaIndex, sub_eq_add_neg, add_comm]
  · simp [pullbackChart, actualToNativeCLM, ActualQuasilinearInitialProfile.normalIndex]
  · intro a
    simp [nativeSpatialCLM, pullbackChart, actualToNativeCLM]

theorem pullback_directions (q : Nat) :
    actualToNativeCLM q (0, ActualGaussianFirstOrderSystem.direction 0) =
      Pi.single (ActualQuasilinearInitialProfile.normalIndex (q + 1) 3) (1 : ℂ) ∧
    ∀ a : SpatialIndex, actualToNativeCLM q (0, ActualGaussianFirstOrderSystem.direction a.succ) =
      Pi.single (ActualQuasilinearInitialProfile.tangentIndex (q + 1) 3 a) (1 : ℂ) := by
  classical
  constructor
  · funext j
    obtain ⟨s, rfl⟩ := (jointIndexEquiv (q + 1) 3).symm.surjective j
    cases s with
    | none => simp [actualToNativeCLM, ActualGaussianFirstOrderSystem.direction,
        ActualQuasilinearInitialProfile.normalIndex]
    | some b =>
      cases b with
      | inl b =>
        cases hb : parameterIndexEquiv q b <;>
          simp [actualToNativeCLM, hb, ActualQuasilinearInitialProfile.normalIndex,
            (jointIndexEquiv (q + 1) 3).symm.injective.eq_iff]
      | inr a => simp [actualToNativeCLM, ActualGaussianFirstOrderSystem.direction,
          ActualQuasilinearInitialProfile.normalIndex,
          (jointIndexEquiv (q + 1) 3).symm.injective.eq_iff, chartIndex.injective.eq_iff]
  · intro a
    funext j
    obtain ⟨s, rfl⟩ := (jointIndexEquiv (q + 1) 3).symm.surjective j
    cases s with
    | none => simp [actualToNativeCLM, ActualGaussianFirstOrderSystem.direction,
        ActualQuasilinearInitialProfile.tangentIndex,
        (jointIndexEquiv (q + 1) 3).symm.injective.eq_iff, chartIndex.injective.eq_iff]
    | some b =>
      cases b with
      | inl b =>
        cases hb : parameterIndexEquiv q b <;>
          simp [actualToNativeCLM, hb, ActualQuasilinearInitialProfile.tangentIndex,
            (jointIndexEquiv (q + 1) 3).symm.injective.eq_iff]
      | inr b => simp [actualToNativeCLM, ActualGaussianFirstOrderSystem.direction,
          ActualQuasilinearInitialProfile.tangentIndex, Pi.single_apply,
          (jointIndexEquiv (q + 1) 3).symm.injective.eq_iff, chartIndex.injective.eq_iff]

private theorem analytic_pullback (q : Nat) (Lambda0 : ℂ) (w : CoefficientBase (Parameter q)) :
    AnalyticAt ℂ (pullbackChart q Lambda0) w :=
  ((actualToNativeCLM q).analyticAt _).comp
    (f := fun v : CoefficientBase (Parameter q) => v - (((0 : Fin q → ℂ), Lambda0), (0 : Point)))
    (analyticAt_id.sub analyticAt_const)

private theorem profile_on_plane (q : Nat) (Lambda0 : ℂ) (w : CoefficientBase (Parameter q))
    (hw : w.2 (chartIndex 0) = 0) : profilePoint q Lambda0 (pullbackChart q Lambda0 w) = w := by
  apply Prod.ext (pullback_data q Lambda0 w).1
  funext i
  obtain ⟨b, rfl⟩ := chartIndex.surjective i
  refine Fin.cases ?_ (fun a => ?_) b
  · change slicePoint 0 (nativeSpatialCLM q (pullbackChart q Lambda0 w)) (chartIndex 0) = _
    rw [slicePoint_time, hw]
  · change slicePoint 0 (nativeSpatialCLM q (pullbackChart q Lambda0 w)) (chartIndex a.succ) = _
    rw [slicePoint_spatial, (pullback_data q Lambda0 w).2.2 a]

def actualFamily (q : Nat) (Lambda0 : ℂ) (V : Fin 45 → NativePoint q → ℂ)
    (w : CoefficientBase (Parameter q)) : State := nativeState q V (pullbackChart q Lambda0 w)

def StateEquation (q : Nat) (U : CoefficientBase (Parameter q) → State)
    (w : CoefficientBase (Parameter q)) : Prop :=
  fderiv ℂ U w (0, ActualGaussianFirstOrderSystem.direction 0) =
    rhs w.1.2 (U w) (fun a => fderiv ℂ U w (0, ActualGaussianFirstOrderSystem.direction a.succ))

private theorem pullback_fderiv (q : Nat) (Lambda0 : ℂ) (F : NativePoint q → State)
    (w : CoefficientBase (Parameter q)) (h : CoefficientBase (Parameter q))
    (hF : AnalyticAt ℂ F (pullbackChart q Lambda0 w)) :
    fderiv ℂ (fun v => F (pullbackChart q Lambda0 v)) w h =
      fderiv ℂ F (pullbackChart q Lambda0 w) (actualToNativeCLM q h) := by
  have hc : HasFDerivAt (pullbackChart q Lambda0) (actualToNativeCLM q) w :=
    (actualToNativeCLM q).hasFDerivAt.comp w
      ((hasFDerivAt_id w).sub_const (((0 : Fin q → ℂ), Lambda0), (0 : Point)))
  have hd : HasFDerivAt (fun v => F (pullbackChart q Lambda0 v))
      ((fderiv ℂ F (pullbackChart q Lambda0 w)).comp (actualToNativeCLM q)) w :=
    hF.differentiableAt.hasFDerivAt.comp w hc
  rw [hd.fderiv]
  rfl

/-- A concrete joint actual State family on a positive ORIGINAL-Pi ball.
The native initialized theorem is called once;continuity chooses a valid
smaller actual ball. No radius/isometry or derivative witness is assumed. -/
theorem exists_actual_initialized_gaussian (q : Nat) (Lambda0 : ℂ)
    (G0 K0 : Parameter q → SpatialField)
    (hG : ∀ i j, AnalyticAt ℂ
      (fun w : CoefficientBase (Parameter q) => G0 w.1 w.2 i j) ((0, Lambda0), 0))
    (hK : ∀ i j, AnalyticAt ℂ
      (fun w : CoefficientBase (Parameter q) => K0 w.1 w.2 i j) ((0, Lambda0), 0))
    (hdet : (G0 ((0 : Fin q → ℂ), Lambda0) (0 : Point)).det ≠ 0) :
    ∃ r : ℝ, 0 < r ∧ ∃ V : Fin 45 → NativePoint q → ℂ,
      AnalyticOnNhd ℂ (actualFamily q Lambda0 V)
        (Metric.ball (((0 : Fin q → ℂ), Lambda0), (0 : Point)) r) ∧
      (∀ w ∈ Metric.ball (((0 : Fin q → ℂ), Lambda0), (0 : Point)) r,
        w.2 (chartIndex 0) = 0 → actualFamily q Lambda0 V w = profileState q G0 K0 w) ∧
      ∀ w ∈ Metric.ball (((0 : Fin q → ℂ), Lambda0), (0 : Point)) r,
        StateEquation q (actualFamily q Lambda0 V) w := by
  obtain ⟨rho, hrho, V, _hV, hAn, hPlane, hPDE⟩ :=
    exists_native_initialized_gaussian q Lambda0 G0 K0 hG hK hdet
  have hz : pullbackChart q Lambda0 (((0 : Fin q → ℂ), Lambda0), (0 : Point)) = 0 := by
    simp only [pullbackChart, sub_self, map_zero]
  have ht : Filter.Tendsto (pullbackChart q Lambda0)
      (𝓝 (((0 : Fin q → ℂ), Lambda0), (0 : Point))) (𝓝 0) := by
    simpa only [hz] using
      (analytic_pullback q Lambda0 (((0 : Fin q → ℂ), Lambda0), (0 : Point))).continuousAt.tendsto
  have hn := ht.eventually (Metric.ball_mem_nhds (0 : NativePoint q) hrho)
  obtain ⟨r, hr, hBall⟩ := Metric.mem_nhds_iff.mp hn
  have hIn (w : CoefficientBase (Parameter q))
      (hw : w ∈ Metric.ball (((0 : Fin q → ℂ), Lambda0), (0 : Point)) r) :
      ‖pullbackChart q Lambda0 w‖ < rho := by
    have hp : pullbackChart q Lambda0 w ∈ Metric.ball (0 : NativePoint q) rho := hBall hw
    simpa only [Metric.mem_ball, dist_zero_right] using hp
  refine ⟨r, hr, V, ?_, ?_, ?_⟩
  · intro w hw
    exact (hAn _ (hBall hw)).comp (f := pullbackChart q Lambda0) (analytic_pullback q Lambda0 w)
  · intro w hw htime
    have h := hPlane _ (hIn w hw) ((pullback_data q Lambda0 w).2.1.trans htime)
    rw [profile_on_plane q Lambda0 w htime] at h
    exact h
  · intro w hw
    have ha := hAn _ (hBall hw)
    have hd (a : Fin 4) :
        fderiv ℂ (actualFamily q Lambda0 V) w (0, ActualGaussianFirstOrderSystem.direction a) =
          fderiv ℂ (nativeState q V) (pullbackChart q Lambda0 w)
            (actualToNativeCLM q (0, ActualGaussianFirstOrderSystem.direction a)) :=
      pullback_fderiv q Lambda0 (nativeState q V) w _ ha
    have hn0 := (hd 0).trans (congrArg
      (fderiv ℂ (nativeState q V) (pullbackChart q Lambda0 w)) (pullback_directions q).1)
    have hsp : (fun a => fderiv ℂ (actualFamily q Lambda0 V) w
        (0, ActualGaussianFirstOrderSystem.direction a.succ)) =
        nativeGradient q (nativeState q V) (pullbackChart q Lambda0 w) := by
      funext a
      exact (hd a.succ).trans (congrArg
        (fderiv ℂ (nativeState q V) (pullbackChart q Lambda0 w)) ((pullback_directions q).2 a))
    have hp := hPDE _ (hIn w hw)
    have hl := congrArg Prod.snd (pullback_data q Lambda0 w).1
    change fderiv ℂ (nativeState q V) (pullbackChart q Lambda0 w)
      (Pi.single (ActualQuasilinearInitialProfile.normalIndex (q + 1) 3) (1 : ℂ)) =
        rhs (nativeParameters q Lambda0 (pullbackChart q Lambda0 w)).2
          (nativeState q V (pullbackChart q Lambda0 w))
          (nativeGradient q (nativeState q V) (pullbackChart q Lambda0 w)) at hp
    change fderiv ℂ (actualFamily q Lambda0 V) w (0, ActualGaussianFirstOrderSystem.direction 0) = _
    rw [hn0, hsp]
    rw [hl] at hp
    exact hp

end ProjectiveTwistorEinsteinGerms.ActualGaussianFiniteCKAdapter


namespace ProjectiveTwistorEinsteinGerms.ActualGaussianHolonomicity

open FixedTangent PlaneWaves CoordinateFields CKConstraintNormal
open GaussianCoordinateResidual GaussianCoordinateConnection GaussianCoordinateRicci
open GaussianSpatialEvolution ActualGaussianFirstOrderSystem DirectionalDerivatives
open scoped Topology Matrix.Norms.Elementwise
open Filter

variable {P : Type*} [NormedAddCommGroup P]

/-- The gamma row of the SAME actual State family. -/
def recoveredGamma (U : P × Point → State) (q : P) : SpatialField :=
  fun x => U (q, x) (Sum.inl (0 : Fin 2))

/-- The independent K row,subsequently proved to be actual extrinsic gamma. -/
def recoveredK (U : P × Point → State) (q : P) : SpatialField :=
  fun x => U (q, x) (Sum.inl (1 : Fin 2))

private def timeLine (x : Point) (z : ℂ) : Point :=
  fun b => if b = chartIndex 0 then z else x b

private theorem timeLine_coordinate (x : Point) (z : ℂ) :
    timeLine x z (chartIndex 0) = z := by simp [timeLine]

private theorem timeLine_self (x : Point) : timeLine x (x (chartIndex 0)) = x := by
  ext b
  by_cases hb : b = chartIndex 0
  · subst b; simp [timeLine]
  · simp [timeLine, hb]

private theorem timeLine_add (x : Point) (z h : ℂ) :
    timeLine x (z + h) = shift (timeLine x z) (chartIndex 0) h := by
  ext b
  by_cases hb : b = chartIndex 0
  · subst b; simp [timeLine, shift]
  · simp [timeLine, shift, hb]

private theorem timeLine_mem (q0 q : P) (x0 x : Point) (r : ℝ)
    (hr : 0 < r) (hplane : x0 (chartIndex 0) = 0)
    (hx : (q, x) ∈ Metric.ball (q0, x0) r) (z : ℂ)
    (hz : z ∈ Metric.ball (0 : ℂ) r) :
    (q, timeLine x z) ∈ Metric.ball (q0, x0) r := by
  have hp : dist q q0 < r ∧ dist x x0 < r := by
    simpa only [Metric.mem_ball, Prod.dist_eq, max_lt_iff] using hx
  have hc := (dist_pi_lt_iff hr).mp hp.2
  have ht : dist (timeLine x z) x0 < r := by
    apply (dist_pi_lt_iff hr).mpr
    intro b
    by_cases hb : b = chartIndex 0
    · subst b
      simpa only [timeLine_coordinate, hplane, Metric.mem_ball] using hz
    · simpa only [timeLine, hb, ite_false] using hc b
  simpa only [Metric.mem_ball, Prod.dist_eq, max_lt_iff] using And.intro hp.1 ht

private theorem time_coordinate_mem (q0 q : P) (x0 x : Point) (r : ℝ)
    (hr : 0 < r) (hplane : x0 (chartIndex 0) = 0)
    (hx : (q, x) ∈ Metric.ball (q0, x0) r) :
    x (chartIndex 0) ∈ Metric.ball (0 : ℂ) r := by
  have hp : dist q q0 < r ∧ dist x x0 < r := by
    simpa only [Metric.mem_ball, Prod.dist_eq, max_lt_iff] using hx
  simpa only [Metric.mem_ball, hplane] using ((dist_pi_lt_iff hr).mp hp.2 (chartIndex 0))

variable [NormedSpace ℂ P]

private theorem fixed_q_mem {q0 q : P} {x0 x : Point} {r : ℝ}
    (hx : (q, x) ∈ Metric.ball (q0, x0) r) :
    ∀ᶠ y in 𝓝 x, (q, y) ∈ Metric.ball (q0, x0) r := by
  have hi : AnalyticAt ℂ (fun y : Point => (q, y)) x := analyticAt_const.prod analyticAt_id
  exact hi.continuousAt.tendsto.eventually (Metric.isOpen_ball.mem_nhds hx)

private theorem entry_analytic {U : P × Point → State} {q : P} {x : Point}
    (hU : AnalyticAt ℂ U (q, x)) (r : Row) (i j : SpatialIndex) :
    AnalyticAt ℂ (fun y => U (q, y) r i j) x := by
  have h := (((entry r i j).analyticAt (U (q, x))).comp (f := U) hU).comp
    (f := fun y : Point => (q, y)) (analyticAt_const.prod analyticAt_id)
  simpa only [entry, Function.comp_def, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply] using! h

private theorem line_hasDerivAt {f : Point → ℂ} {x : Point}
    (hf : AnalyticAt ℂ f x) (a : Fin 4) :
    HasDerivAt (fun z : ℂ => f (shift x (chartIndex a) z)) (chartPartial a f x) 0 := by
  have hf' : AnalyticAt ℂ f (shift x (chartIndex a) 0) := by
    simpa only [shift_zero] using hf
  exact (hf'.comp (FiniteWaveGeometry.analyticAt_shift x (chartIndex a))).differentiableAt.hasDerivAt

private theorem partial_congr {f g : Point → ℂ} {x : Point}
    (he : f =ᶠ[𝓝 x] g) (a : Fin 4) : chartPartial a f x = chartPartial a g x := by
  have ht : Tendsto (shift x (chartIndex a)) (𝓝 (0 : ℂ)) (𝓝 x) := by
    simpa only [shift_zero] using
      ((continuous_shift x (chartIndex a)).continuousAt (x := (0 : ℂ))).tendsto
  exact (he.comp_tendsto ht).deriv_eq

private theorem partial_directional {f : Point → ℂ} {x : Point}
    (hf : AnalyticAt ℂ f x) (a : Fin 4) :
    chartPartial a f x = directional (direction a) f x := by
  have he (z : ℂ) : x + z • direction a = shift x (chartIndex a) z := by
    ext b
    by_cases hb : b = chartIndex a
    · subst b; simp [direction, shift]
    · simp [direction, shift, hb]
  simpa only [he, chartPartial, coordPartial] using!
    line_deriv_eq_directional hf (direction a)

private theorem partial_commute {f : Point → ℂ} {x : Point}
    (hf : AnalyticAt ℂ f x) (a b : Fin 4) :
    chartPartial a (chartPartial b f) x = chartPartial b (chartPartial a f) x := by
  have ha : chartPartial a f =ᶠ[𝓝 x] directional (direction a) f :=
    hf.eventually_analyticAt.mono (fun _ hy => partial_directional hy a)
  have hb : chartPartial b f =ᶠ[𝓝 x] directional (direction b) f :=
    hf.eventually_analyticAt.mono (fun _ hy => partial_directional hy b)
  rw [partial_directional (analyticAt_chartPartial hf b) a,
    partial_directional (analyticAt_chartPartial hf a) b]
  unfold directional
  rw [hb.fderiv_eq (𝕜 := ℂ), ha.fderiv_eq (𝕜 := ℂ)]
  exact directional_commute hf _ _

private theorem partial_sub {f g : Point → ℂ} {x : Point}
    (hf : AnalyticAt ℂ f x) (hg : AnalyticAt ℂ g x) (a : Fin 4) :
    chartPartial a (fun y => f y - g y) x = chartPartial a f x - chartPartial a g x :=
  ((line_hasDerivAt hf a).fun_sub (line_hasDerivAt hg a)).deriv

private theorem partial_entry {U : P × Point → State} {q : P} {x : Point}
    (hU : AnalyticAt ℂ U (q, x)) (r : Row) (i j : SpatialIndex) (a : Fin 4) :
    chartPartial a (fun y => U (q, y) r i j) x =
      (fderiv ℂ (fun y => U (q, y)) x (direction a)) r i j := by
  have hu : AnalyticAt ℂ (fun y : Point => U (q, y)) x :=
    hU.comp (f := fun y : Point => (q, y)) (analyticAt_const.prod analyticAt_id)
  have hd : HasFDerivAt (fun y : Point => U (q, y) r i j)
      ((entry r i j).comp (fderiv ℂ (fun y => U (q, y)) x)) x :=
    (entry r i j).hasFDerivAt.comp x hu.differentiableAt.hasFDerivAt
  rw [partial_directional (entry_analytic hU r i j) a, directional]
  exact congrArg (fun L : Point →L[ℂ] ℂ => L (direction a)) hd.fderiv

private theorem time_rows (Lambda : ℂ) (U : P × Point → State) (q : P) (x : Point)
    (hU : AnalyticAt ℂ U (q, x))
    (he : Equation Lambda (fun y => U (q, y)) x) :
    (∀ i j, chartPartial 0 (fun y => recoveredGamma U q y i j) x =
      2 * recoveredK U q x i j) ∧
    ∀ a i j, chartPartial 0 (fun y => U (q, y) (.inr a) i j) x =
      2 * chartPartial a.succ (fun y => recoveredK U q y i j) x := by
  have hR := rhs_components Lambda (U (q, x)) (actualGradient (fun y => U (q, y)) x)
  have hE (r : Row) (i j : SpatialIndex) :
      chartPartial 0 (fun y => U (q, y) r i j) x =
        rhs Lambda (U (q, x)) (actualGradient (fun y => U (q, y)) x) r i j := by
    rw [partial_entry hU r i j 0]
    exact congrArg (fun T : State => T r i j) he
  constructor
  · intro i j
    exact (hE (.inl (0 : Fin 2)) i j).trans (hR.1 i j)
  · intro a i j
    have h := (hE (.inr a) i j).trans (hR.2.2 a i j)
    change chartPartial 0 (fun y => U (q, y) (.inr a) i j) x =
      2 * (fderiv ℂ (fun y => U (q, y)) x (direction a.succ)) (.inl (1 : Fin 2)) i j at h
    exact h.trans (congrArg (fun z : ℂ => 2 * z)
      (partial_entry hU (.inl (1 : Fin 2)) i j a.succ).symm)

private def defect (U : P × Point → State) (q : P)
    (a i j : SpatialIndex) (x : Point) : ℂ :=
  U (q, x) (.inr a) i j - chartPartial a.succ (fun y => recoveredGamma U q y i j) x

private theorem defect_analytic {U : P × Point → State} {q : P} {x : Point}
    (hU : AnalyticAt ℂ U (q, x)) (a i j : SpatialIndex) :
    AnalyticAt ℂ (defect U q a i j) x :=
  (entry_analytic hU (.inr a) i j).fun_sub
    (analyticAt_chartPartial (entry_analytic hU (.inl (0 : Fin 2)) i j) a.succ)

private theorem defect_time_zero (Lambda : ℂ) (U : P × Point → State) (q : P) (x : Point)
    (hU : AnalyticAt ℂ U (q, x))
    (he : ∀ᶠ y in 𝓝 x, Equation Lambda (fun z => U (q, z)) y)
    (a i j : SpatialIndex) : chartPartial 0 (defect U q a i j) x = 0 := by
  have hi : AnalyticAt ℂ (fun y : Point => (q, y)) x := analyticAt_const.prod analyticAt_id
  have ht : Tendsto (fun y : Point => (q, y)) (𝓝 x) (𝓝 (q, x)) :=
    hi.continuousAt.tendsto
  have hN : (fun y => chartPartial 0 (fun z => recoveredGamma U q z i j) y) =ᶠ[𝓝 x]
      (fun y => 2 * recoveredK U q y i j) := by
    filter_upwards [he, ht.eventually hU.eventually_analyticAt] with y hy hay
    exact (time_rows Lambda U q y hay hy).1 i j
  have hP := (time_rows Lambda U q x hU he.self_of_nhds).2 a i j
  have hg : AnalyticAt ℂ (fun y => recoveredGamma U q y i j) x :=
    entry_analytic hU (.inl (0 : Fin 2)) i j
  unfold defect
  rw [partial_sub (entry_analytic hU (.inr a) i j)
      (analyticAt_chartPartial hg a.succ) 0,
    partial_commute hg 0 a.succ, partial_congr hN a.succ]
  have hc : chartPartial a.succ (fun y => 2 * recoveredK U q y i j) x =
      2 * chartPartial a.succ (fun y => recoveredK U q y i j) x :=
    WaveMetricGeometry.coordPartial_const_mul 2 _ x (chartIndex a.succ)
  rw [hc, hP, sub_self]

private theorem tangent_time_unchanged (x : Point) (a : SpatialIndex) (z : ℂ) :
    shift x (chartIndex a.succ) z (chartIndex 0) = x (chartIndex 0) := by
  have hn : chartIndex 0 ≠ chartIndex a.succ := by
    intro h
    exact Fin.succ_ne_zero a (chartIndex.injective h).symm
  simp only [shift, ite_eq_right hn, add_zero]

private theorem initial_spatial_identity (U : P × Point → State)
    (G0 K0 : P → SpatialField) (q0 : P) (x0 : Point) (r : ℝ)
    (hU : AnalyticOnNhd ℂ U (Metric.ball (q0, x0) r))
    (hG0 : ∀ i j, AnalyticOnNhd ℂ (fun v : P × Point => G0 v.1 v.2 i j)
      (Metric.ball (q0, x0) r))
    (hK0 : ∀ i j, AnalyticOnNhd ℂ (fun v : P × Point => K0 v.1 v.2 i j)
      (Metric.ball (q0, x0) r))
    (hInitial : ∀ v ∈ Metric.ball (q0, x0) r, v.2 (chartIndex 0) = 0 →
      U v = actualState (G0 v.1) (K0 v.1) v.2)
    (v : P × Point) (hv : v ∈ Metric.ball (q0, x0) r)
    (hn : v.2 (chartIndex 0) = 0) (a i j : SpatialIndex) :
    U v (.inr a) i j = chartPartial a.succ (fun y => recoveredGamma U v.1 y i j) v.2 := by
  have hLine : AnalyticAt ℂ
      (fun z : ℂ => (v.1, shift v.2 (chartIndex a.succ) z)) 0 :=
    analyticAt_const.prod (FiniteWaveGeometry.analyticAt_shift v.2 (chartIndex a.succ))
  have ht : Tendsto (fun z : ℂ => (v.1, shift v.2 (chartIndex a.succ) z))
      (𝓝 0) (𝓝 v) := by simpa only [shift_zero] using hLine.continuousAt.tendsto
  have hEq : (fun z : ℂ => recoveredGamma U v.1 (shift v.2 (chartIndex a.succ) z) i j)
      =ᶠ[𝓝 0] (fun z => G0 v.1 (shift v.2 (chartIndex a.succ) z) i j) := by
    filter_upwards [ht.eventually (Metric.isOpen_ball.mem_nhds hv)] with z hz
    exact congrArg (fun T : State => T (.inl (0 : Fin 2)) i j)
      (hInitial _ hz ((tangent_time_unchanged v.2 a z).trans hn))
  have hg0 (b c : SpatialIndex) : AnalyticAt ℂ (fun y => G0 v.1 y b c) v.2 :=
    (hG0 b c v hv).comp (f := fun y : Point => (v.1, y))
      (analyticAt_const.prod analyticAt_id)
  have hk0 (b c : SpatialIndex) : AnalyticAt ℂ (fun y => K0 v.1 y b c) v.2 :=
    (hK0 b c v hv).comp (f := fun y : Point => (v.1, y))
      (analyticAt_const.prod analyticAt_id)
  have hSeed := analyticAt_actualState (G0 v.1) (K0 v.1) v.2 hg0 hk0
  have hG : AnalyticAt ℂ (fun y => G0 v.1 y i j) v.2 := by
    simpa only [Function.comp_def, entry, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.proj_apply, actualState, Fin.cases_zero] using!
      ((entry (.inl (0 : Fin 2)) i j).analyticAt _).comp
        (f := actualState (G0 v.1) (K0 v.1)) hSeed
  have hd : chartPartial a.succ (fun y => recoveredGamma U v.1 y i j) v.2 =
      chartPartial a.succ (fun y => G0 v.1 y i j) v.2 :=
    (line_hasDerivAt (entry_analytic (hU v hv) (.inl (0 : Fin 2)) i j) a.succ).deriv.symm.trans
      (hEq.deriv_eq.trans (line_hasDerivAt hG a.succ).deriv)
  have hP := congrArg (fun T : State => T (.inr a) i j) (hInitial v hv hn)
  change U v (.inr a) i j = chartPartial a.succ (fun y => G0 v.1 y i j) v.2 at hP
  exact hP.trans hd.symm

private theorem timeSlice_hasDerivAt {f : Point → ℂ} (x : Point) (z : ℂ)
    (hf : AnalyticAt ℂ f (timeLine x z)) :
    HasDerivAt (fun w : ℂ => f (timeLine x w))
      (chartPartial 0 f (timeLine x z)) z := by
  have h := line_hasDerivAt hf 0
  have h' : HasDerivAt (fun t : ℂ => f (shift (timeLine x z) (chartIndex 0) t))
      (chartPartial 0 f (timeLine x z)) ((fun w : ℂ => w - z) z) := by
    simpa only [sub_self] using h
  have hc := h'.comp (h := fun w : ℂ => w - z) z ((hasDerivAt_id z).sub_const z)
  simp only [Function.comp_def] at hc
  have he : (fun w : ℂ => f (shift (timeLine x z) (chartIndex 0) (w - z))) =
      (fun w => f (timeLine x w)) := by
    funext w
    rw [← timeLine_add, show z + (w - z) = w by ring]
  rw [he] at hc
  simpa only [mul_one] using hc

private theorem defect_zero_on_ball (Lambda : P → ℂ) (U : P × Point → State)
    (G0 K0 : P → SpatialField) (q0 : P) (x0 : Point) (r : ℝ)
    (hr : 0 < r) (hplane : x0 (chartIndex 0) = 0)
    (hU : AnalyticOnNhd ℂ U (Metric.ball (q0, x0) r))
    (hG0 : ∀ i j, AnalyticOnNhd ℂ (fun v : P × Point => G0 v.1 v.2 i j)
      (Metric.ball (q0, x0) r))
    (hK0 : ∀ i j, AnalyticOnNhd ℂ (fun v : P × Point => K0 v.1 v.2 i j)
      (Metric.ball (q0, x0) r))
    (he : ∀ v ∈ Metric.ball (q0, x0) r,
      Equation (Lambda v.1) (fun y => U (v.1, y)) v.2)
    (hInitial : ∀ v ∈ Metric.ball (q0, x0) r, v.2 (chartIndex 0) = 0 →
      U v = actualState (G0 v.1) (K0 v.1) v.2)
    (q : P) (x : Point) (hx : (q, x) ∈ Metric.ball (q0, x0) r)
    (a i j : SpatialIndex) : defect U q a i j x = 0 := by
  have hMem (z : ℂ) (hz : z ∈ Metric.ball (0 : ℂ) r) :
      (q, timeLine x z) ∈ Metric.ball (q0, x0) r :=
    timeLine_mem q0 q x0 x r hr hplane hx z hz
  have hd (z : ℂ) (hz : z ∈ Metric.ball (0 : ℂ) r) :
      HasDerivAt (fun w : ℂ => defect U q a i j (timeLine x w)) 0 z := by
    have hp := hMem z hz
    have hevent : ∀ᶠ y in 𝓝 (timeLine x z), Equation (Lambda q) (fun w => U (q, w)) y :=
      (fixed_q_mem hp).mono (fun y hy => he (q, y) hy)
    have hz0 := defect_time_zero (Lambda q) U q (timeLine x z) (hU _ hp) hevent a i j
    simpa only [hz0] using timeSlice_hasDerivAt x z (defect_analytic (hU _ hp) a i j)
  have hConst := Metric.isOpen_ball.is_const_of_deriv_eq_zero
    (convex_ball (0 : ℂ) r).isPreconnected
    (fun z hz => (hd z hz).differentiableAt.differentiableWithinAt)
    (fun z hz => (hd z hz).deriv)
    (time_coordinate_mem q0 q x0 x r hr hplane hx) (Metric.mem_ball_self hr)
  have hInit := initial_spatial_identity U G0 K0 q0 x0 r hU hG0 hK0 hInitial
    (q, timeLine x 0) (hMem 0 (Metric.mem_ball_self hr)) (timeLine_coordinate x 0) a i j
  have hZero : defect U q a i j (timeLine x 0) = 0 := sub_eq_zero.mpr hInit
  simpa only [timeLine_self, hZero] using hConst

/-- Holonomicity and actual K recovery for the SAME joint analytic U on the
SAME positive original-Pi ball. Only whole-plane actual G0/K0 data are used.
The final determinant implication is the actual Gaussian K evolution;no
symmetry propagation,Bianchi or Einstein-family conclusion is made. -/
theorem recover_holonomic_state_and_actual_extrinsic
    (Lambda : P → ℂ) (U : P × Point → State) (G0 K0 : P → SpatialField)
    (q0 : P) (x0 : Point) (r : ℝ) (hr : 0 < r) (hplane : x0 (chartIndex 0) = 0)
    (hU : AnalyticOnNhd ℂ U (Metric.ball (q0, x0) r))
    (hG0 : ∀ i j, AnalyticOnNhd ℂ (fun v : P × Point => G0 v.1 v.2 i j)
      (Metric.ball (q0, x0) r))
    (hK0 : ∀ i j, AnalyticOnNhd ℂ (fun v : P × Point => K0 v.1 v.2 i j)
      (Metric.ball (q0, x0) r))
    (he : ∀ v ∈ Metric.ball (q0, x0) r,
      Equation (Lambda v.1) (fun y => U (v.1, y)) v.2)
    (hInitial : ∀ v ∈ Metric.ball (q0, x0) r, v.2 (chartIndex 0) = 0 →
      U v = actualState (G0 v.1) (K0 v.1) v.2) :
    AnalyticOnNhd ℂ (fun v : P × Point => recoveredGamma U v.1 v.2) (Metric.ball (q0, x0) r) ∧
    AnalyticOnNhd ℂ (fun v : P × Point => recoveredK U v.1 v.2) (Metric.ball (q0, x0) r) ∧
    (∀ v ∈ Metric.ball (q0, x0) r,
      U v = actualState (recoveredGamma U v.1) (recoveredK U v.1) v.2 ∧
      recoveredK U v.1 v.2 = extrinsic (recoveredGamma U v.1) v.2 ∧
      ((recoveredGamma U v.1 v.2).det ≠ 0 → ∀ i j,
        chartPartial 0 (fun y => extrinsic (recoveredGamma U v.1) y i j) v.2 =
          -spatialRic (recoveredGamma U v.1) v.2 i j -
            tau (recoveredGamma U v.1) v.2 * extrinsic (recoveredGamma U v.1) v.2 i j +
            2 * secondFundamentalSquare (recoveredGamma U v.1) v.2 i j +
            Lambda v.1 * recoveredGamma U v.1 v.2 i j)) ∧
    (∀ v ∈ Metric.ball (q0, x0) r, v.2 (chartIndex 0) = 0 →
      recoveredGamma U v.1 v.2 = G0 v.1 v.2 ∧ recoveredK U v.1 v.2 = K0 v.1 v.2) := by
  have hRec (v : P × Point) (hv : v ∈ Metric.ball (q0, x0) r) :
      U v = actualState (recoveredGamma U v.1) (recoveredK U v.1) v.2 := by
    ext row i j
    cases row with
    | inl b => fin_cases b <;> rfl
    | inr a =>
      exact sub_eq_zero.mp
        (defect_zero_on_ball Lambda U G0 K0 q0 x0 r hr hplane hU hG0 hK0 he hInitial
          v.1 v.2 hv a i j)
  have hK (v : P × Point) (hv : v ∈ Metric.ball (q0, x0) r) :
      recoveredK U v.1 v.2 = extrinsic (recoveredGamma U v.1) v.2 := by
    ext i j
    change recoveredK U v.1 v.2 i j =
      (1 / 2 : ℂ) * chartPartial 0 (fun y => recoveredGamma U v.1 y i j) v.2
    rw [(time_rows (Lambda v.1) U v.1 v.2 (hU v hv) (he v hv)).1 i j]
    ring
  have hGAn : AnalyticOnNhd ℂ (fun v : P × Point => recoveredGamma U v.1 v.2)
      (Metric.ball (q0, x0) r) := by
    intro v hv
    let L : State →L[ℂ] SpatialMatrix := ContinuousLinearMap.proj (R := ℂ) (.inl (0 : Fin 2))
    simpa only [L, recoveredGamma, Function.comp_def, ContinuousLinearMap.proj_apply] using!
      (L.analyticAt (U v)).comp (f := U) (hU v hv)
  have hKAn : AnalyticOnNhd ℂ (fun v : P × Point => recoveredK U v.1 v.2)
      (Metric.ball (q0, x0) r) := by
    intro v hv
    let L : State →L[ℂ] SpatialMatrix := ContinuousLinearMap.proj (R := ℂ) (.inl (1 : Fin 2))
    simpa only [L, recoveredK, Function.comp_def, ContinuousLinearMap.proj_apply] using!
      (L.analyticAt (U v)).comp (f := U) (hU v hv)
  refine ⟨hGAn, hKAn, ?_, ?_⟩
  · intro v hv
    refine ⟨hRec v hv, hK v hv, ?_⟩
    intro hdet
    have hState : (fun y => U (v.1, y)) =ᶠ[𝓝 v.2]
        actualState (recoveredGamma U v.1) (recoveredK U v.1) :=
      (fixed_q_mem hv).mono (fun y hy => hRec (v.1, y) hy)
    have hD := hState.fderiv_eq (𝕜 := ℂ)
    have hActualEquation : Equation (Lambda v.1)
        (actualState (recoveredGamma U v.1) (recoveredK U v.1)) v.2 := by
      have hh := he v hv
      unfold Equation actualGradient at hh ⊢
      rw [hD] at hh
      change (fderiv ℂ (actualState (recoveredGamma U v.1) (recoveredK U v.1)) v.2) (direction 0) =
        rhs (Lambda v.1) (U v) (fun a =>
          (fderiv ℂ (actualState (recoveredGamma U v.1) (recoveredK U v.1)) v.2) (direction a.succ)) at hh
      rw [hRec v hv] at hh
      exact hh
    have hGamma (i j : SpatialIndex) : AnalyticAt ℂ
        (fun y => recoveredGamma U v.1 y i j) v.2 :=
      entry_analytic (hU v hv) (.inl (0 : Fin 2)) i j
    have hKappa (i j : SpatialIndex) : AnalyticAt ℂ
        (fun y => recoveredK U v.1 y i j) v.2 :=
      entry_analytic (hU v hv) (.inl (1 : Fin 2)) i j
    have hEvolution := ((actual_equation_iff (recoveredGamma U v.1) (recoveredK U v.1)
      (Lambda v.1) v.2 hGamma hKappa hdet).mp hActualEquation).2.1
    have hTrace : traceK (actualState (recoveredGamma U v.1) (recoveredK U v.1) v.2) =
        tau (recoveredGamma U v.1) v.2 := by
      change (∑ i : SpatialIndex, ∑ j : SpatialIndex,
        (recoveredGamma U v.1 v.2)⁻¹ i j * recoveredK U v.1 v.2 i j) = _
      rw [hK v hv]
      rfl
    have hSquare (i j : SpatialIndex) :
        squareK (actualState (recoveredGamma U v.1) (recoveredK U v.1) v.2) i j =
          secondFundamentalSquare (recoveredGamma U v.1) v.2 i j := by
      change (∑ k : SpatialIndex, ∑ l : SpatialIndex,
        recoveredK U v.1 v.2 i k * (recoveredGamma U v.1 v.2)⁻¹ k l *
          recoveredK U v.1 v.2 l j) = _
      rw [hK v hv]
      rfl
    intro i j
    have hKpartial : chartPartial 0 (fun y => recoveredK U v.1 y i j) v.2 =
        chartPartial 0 (fun y => extrinsic (recoveredGamma U v.1) y i j) v.2 :=
      partial_congr ((fixed_q_mem hv).mono (fun y hy =>
        congrArg (fun A : SpatialMatrix => A i j) (hK (v.1, y) hy))) 0
    have hh := hEvolution i j
    rw [hKpartial, hTrace, hSquare i j, hK v hv] at hh
    exact hh
  · intro v hv hn
    exact ⟨congrArg (fun T : State => T (.inl (0 : Fin 2))) (hInitial v hv hn),
      congrArg (fun T : State => T (.inl (1 : Fin 2))) (hInitial v hv hn)⟩

end ProjectiveTwistorEinsteinGerms.ActualGaussianHolonomicity


namespace ProjectiveTwistorEinsteinGerms.ActualGaussianSymmetricRHS

open FixedTangent PlaneWaves CoordinateFields CKConstraintNormal
open GaussianCoordinateResidual ActualGaussianFirstOrderSystem
open scoped Topology Matrix.Norms.Elementwise

def SymmetricRows (U : State) : Prop := ∀ r i j, U r i j = U r j i

def symmetrizer : State →L[ℂ] State :=
  ContinuousLinearMap.pi (fun r => ContinuousLinearMap.pi (fun i =>
    ContinuousLinearMap.pi (fun j => (1 / 2 : ℂ) • (entry r i j + entry r j i))))

def gradientSymmetrizer : Gradient →L[ℂ] Gradient :=
  ContinuousLinearMap.pi (fun a => symmetrizer.comp (ContinuousLinearMap.proj a))

theorem symmetrizer_apply (U : State) (r : Row) (i j : SpatialIndex) :
    symmetrizer U r i j = (U r i j + U r j i) / 2 := by
  change (1 / 2 : ℂ) * (U r i j + U r j i) = _
  ring

theorem symmetrizer_properties (U : State) :
    symmetrizer (symmetrizer U) = symmetrizer U ∧
    SymmetricRows (symmetrizer U) ∧
    (symmetrizer U = U ↔ SymmetricRows U) := by
  have hSym : SymmetricRows (symmetrizer U) := by
    intro r i j
    simp only [symmetrizer_apply]
    ring
  refine ⟨?_, hSym, ?_⟩
  · ext r i j
    simp only [symmetrizer_apply]
    ring
  · constructor
    · intro h
      rw [← h]
      exact hSym
    · intro h
      ext r i j
      rw [symmetrizer_apply, h r j i]
      ring

theorem symmetrizer_norm_le (U : State) : ‖symmetrizer U‖ ≤ ‖U‖ := by
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg U)).mpr
  intro r
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg U)).mpr
  intro i
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg U)).mpr
  intro j
  have h (a b : SpatialIndex) : ‖U r a b‖ ≤ ‖U‖ :=
    (norm_le_pi_norm (U r a) b).trans ((norm_le_pi_norm (U r) a).trans (norm_le_pi_norm U r))
  rw [symmetrizer_apply]
  calc
    ‖(U r i j + U r j i) / 2‖ = ‖U r i j + U r j i‖ / 2 := by rw [norm_div]; norm_num
    _ ≤ (‖U r i j‖ + ‖U r j i‖) / 2 :=
      div_le_div_of_nonneg_right (norm_add_le _ _) (by norm_num)
    _ ≤ ‖U‖ := (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr (by
      convert add_le_add (h i j) (h j i) using 1; ring)

theorem gradientSymmetrizer_idempotent (W : Gradient) :
    gradientSymmetrizer (gradientSymmetrizer W) = gradientSymmetrizer W := by
  funext a
  exact (symmetrizer_properties (W a)).1

theorem projected_seed_unit (U : State) (hs : SymmetricRows U)
    (hd : (U (Sum.inl (0 : Fin 2))).det ≠ 0) :
    ((symmetrizer U) (Sum.inl (0 : Fin 2))).det ≠ 0 := by
  rw [(symmetrizer_properties U).2.2.mpr hs]
  exact hd

def projectedF0 (Lambda : ℂ) (U : State) : State :=
  symmetrizer (rhs0 Lambda (symmetrizer U))

def projectedHighestCLM (U : State) : Gradient →L[ℂ] State :=
  symmetrizer.comp ((highestCLM (symmetrizer U)).comp gradientSymmetrizer)

def projectedRhs (Lambda : ℂ) (U : State) (W : Gradient) : State :=
  projectedF0 Lambda U + projectedHighestCLM U W

theorem projectedRhs_eq (Lambda : ℂ) (U : State) (W : Gradient) :
    projectedRhs Lambda U W = symmetrizer (rhs Lambda (symmetrizer U) (gradientSymmetrizer W)) := by
  rw [rhs, map_add]
  rfl

/-- The determinant condition is on the ACTUAL PROJECTED gamma seed. -/
theorem analyticAt_projected_coefficients (z : ℂ × State)
    (hd : ((symmetrizer z.2) (Sum.inl (0 : Fin 2))).det ≠ 0) :
    AnalyticAt ℂ (fun w : ℂ × State => projectedF0 w.1 w.2) z ∧
    ∀ W : Gradient, AnalyticAt ℂ (fun w : ℂ × State => projectedHighestCLM w.2 W) z := by
  let H : ℂ × State → ℂ × State := fun w => (w.1, symmetrizer w.2)
  have hH : AnalyticAt ℂ H z := analyticAt_fst.prod
    ((symmetrizer.analyticAt z.2).comp (f := fun w : ℂ × State => w.2) analyticAt_snd)
  have hc := analyticAt_coefficients (H z) hd
  refine ⟨?_, ?_⟩
  · exact (symmetrizer.analyticAt _).comp (f := fun w : ℂ × State => rhs0 (H w).1 (H w).2)
      (hc.1.comp (f := H) hH)
  · intro W
    exact (symmetrizer.analyticAt _).comp
      (f := fun w : ℂ × State => highestCLM (H w).2 (gradientSymmetrizer W))
      ((hc.2 (gradientSymmetrizer W)).comp (f := H) hH)

theorem analyticAt_projected_rhs (z : Joint)
    (hd : ((symmetrizer z.1.2) (Sum.inl (0 : Fin 2))).det ≠ 0) :
    AnalyticAt ℂ (fun w : Joint => projectedRhs w.1.1 w.1.2 w.2) z := by
  let S : Joint →L[ℂ] State := (ContinuousLinearMap.snd ℂ ℂ State).comp
    (ContinuousLinearMap.fst ℂ (ℂ × State) Gradient)
  let L : Joint →L[ℂ] ℂ := (ContinuousLinearMap.fst ℂ ℂ State).comp
    (ContinuousLinearMap.fst ℂ (ℂ × State) Gradient)
  let H : Joint → Joint := fun w => ((w.1.1, symmetrizer w.1.2), gradientSymmetrizer w.2)
  have hH : AnalyticAt ℂ H z :=
    ((L.analyticAt z).prod ((symmetrizer.analyticAt z.1.2).comp (f := S) (S.analyticAt z))).prod
      ((gradientSymmetrizer.analyticAt z.2).comp (f := fun w : Joint => w.2) analyticAt_snd)
  have hr := (analyticAt_rhs (H z) hd).comp (f := H) hH
  have he : (fun w : Joint => projectedRhs w.1.1 w.1.2 w.2) =
      (fun w : Joint => symmetrizer (rhs (H w).1.1 (H w).1.2 (H w).2)) :=
    funext (fun w => projectedRhs_eq w.1.1 w.1.2 w.2)
  rw [he]
  exact (symmetrizer.analyticAt _).comp (f := fun w : Joint => rhs (H w).1.1 (H w).1.2 (H w).2) hr

/-- Only gamma/P rows are recovered under actual row/gradient symmetry.
There is deliberately NO assertion about the Ricci-containing K row. -/
theorem projected_gamma_P_rows (Lambda : ℂ) (U : State) (W : Gradient)
    (hU : SymmetricRows U) (hW : ∀ a, SymmetricRows (W a)) :
    (∀ i j, projectedRhs Lambda U W (Sum.inl (0 : Fin 2)) i j =
      2 * U (Sum.inl (1 : Fin 2)) i j) ∧
    ∀ a i j, projectedRhs Lambda U W (Sum.inr a) i j = 2 * W a (Sum.inl (1 : Fin 2)) i j := by
  have hu : symmetrizer U = U := (symmetrizer_properties U).2.2.mpr hU
  have hw : gradientSymmetrizer W = W := by
    funext a
    exact (symmetrizer_properties (W a)).2.2.mpr (hW a)
  constructor
  · intro i j
    rw [projectedRhs_eq, hu, hw, symmetrizer_apply,
      (rhs_components Lambda U W).1 i j, (rhs_components Lambda U W).1 j i, hU _ j i]
    ring
  · intro a i j
    rw [projectedRhs_eq, hu, hw, symmetrizer_apply,
      (rhs_components Lambda U W).2.2 a i j, (rhs_components Lambda U W).2.2 a j i, hW a _ j i]
    ring

end ProjectiveTwistorEinsteinGerms.ActualGaussianSymmetricRHS


namespace ProjectiveTwistorEinsteinGerms.ActualGaussianFirstRowsRecovery

open FixedTangent PlaneWaves CoordinateFields CKConstraintNormal
open GaussianCoordinateResidual GaussianCoordinateConnection GaussianCoordinateRicci
open ActualGaussianFirstOrderSystem ActualGaussianHolonomicity
open scoped Topology Matrix.Norms.Elementwise
open Filter

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℂ P]

/-- Precisely the two actual rows needed for holonomicity. No K evolution. -/
def TimeRows (U : P × Point → State) (v : P × Point) : Prop :=
  (∀ i j, chartPartial 0 (fun y => recoveredGamma U v.1 y i j) v.2 =
    2 * recoveredK U v.1 v.2 i j) ∧
  ∀ a i j, chartPartial 0 (fun y => U (v.1, y) (.inr a) i j) v.2 =
    2 * chartPartial a.succ (fun y => recoveredK U v.1 y i j) v.2

private theorem defect_time_zero_of_rows (U : P × Point → State) (q : P) (x : Point)
    (hU : AnalyticAt ℂ U (q, x))
    (hRows : ∀ᶠ y in 𝓝 x, TimeRows U (q, y)) (a i j : SpatialIndex) :
    chartPartial 0 (ActualGaussianHolonomicity.defect U q a i j) x = 0 := by
  have hN : (fun y => chartPartial 0 (fun z => recoveredGamma U q z i j) y) =ᶠ[𝓝 x]
      (fun y => 2 * recoveredK U q y i j) :=
    hRows.mono (fun _ hy => hy.1 i j)
  have hP := (hRows.self_of_nhds).2 a i j
  have hg : AnalyticAt ℂ (fun y => recoveredGamma U q y i j) x :=
    ActualGaussianHolonomicity.entry_analytic hU (.inl (0 : Fin 2)) i j
  unfold ActualGaussianHolonomicity.defect
  rw [ActualGaussianHolonomicity.partial_sub
      (ActualGaussianHolonomicity.entry_analytic hU (.inr a) i j)
      (analyticAt_chartPartial hg a.succ) 0,
    ActualGaussianHolonomicity.partial_commute hg 0 a.succ,
    ActualGaussianHolonomicity.partial_congr hN a.succ]
  have hc : chartPartial a.succ (fun y => 2 * recoveredK U q y i j) x =
      2 * chartPartial a.succ (fun y => recoveredK U q y i j) x :=
    WaveMetricGeometry.coordPartial_const_mul 2 _ x (chartIndex a.succ)
  rw [hc, hP, sub_self]

private theorem defect_zero_on_ball_of_rows (U : P × Point → State)
    (G0 K0 : P → SpatialField) (q0 : P) (x0 : Point) (r : ℝ)
    (hr : 0 < r) (hplane : x0 (chartIndex 0) = 0)
    (hU : AnalyticOnNhd ℂ U (Metric.ball (q0, x0) r))
    (hG0 : ∀ i j, AnalyticOnNhd ℂ (fun v : P × Point => G0 v.1 v.2 i j)
      (Metric.ball (q0, x0) r))
    (hK0 : ∀ i j, AnalyticOnNhd ℂ (fun v : P × Point => K0 v.1 v.2 i j)
      (Metric.ball (q0, x0) r))
    (hRows : ∀ v ∈ Metric.ball (q0, x0) r, TimeRows U v)
    (hInitial : ∀ v ∈ Metric.ball (q0, x0) r, v.2 (chartIndex 0) = 0 →
      U v = actualState (G0 v.1) (K0 v.1) v.2)
    (q : P) (x : Point) (hx : (q, x) ∈ Metric.ball (q0, x0) r)
    (a i j : SpatialIndex) : ActualGaussianHolonomicity.defect U q a i j x = 0 := by
  have hMem (z : ℂ) (hz : z ∈ Metric.ball (0 : ℂ) r) :
      (q, ActualGaussianHolonomicity.timeLine x z) ∈ Metric.ball (q0, x0) r :=
    ActualGaussianHolonomicity.timeLine_mem q0 q x0 x r hr hplane hx z hz
  have hd (z : ℂ) (hz : z ∈ Metric.ball (0 : ℂ) r) :
      HasDerivAt (fun w : ℂ => ActualGaussianHolonomicity.defect U q a i j
        (ActualGaussianHolonomicity.timeLine x w)) 0 z := by
    have hp := hMem z hz
    have hNear : ∀ᶠ y in 𝓝 (ActualGaussianHolonomicity.timeLine x z), TimeRows U (q, y) :=
      (ActualGaussianHolonomicity.fixed_q_mem hp).mono (fun y hy => hRows (q, y) hy)
    have hz0 := defect_time_zero_of_rows U q (ActualGaussianHolonomicity.timeLine x z)
      (hU _ hp) hNear a i j
    simpa only [hz0] using ActualGaussianHolonomicity.timeSlice_hasDerivAt x z
      (ActualGaussianHolonomicity.defect_analytic (hU _ hp) a i j)
  have hConst := Metric.isOpen_ball.is_const_of_deriv_eq_zero
    (convex_ball (0 : ℂ) r).isPreconnected
    (fun z hz => (hd z hz).differentiableAt.differentiableWithinAt)
    (fun z hz => (hd z hz).deriv)
    (ActualGaussianHolonomicity.time_coordinate_mem q0 q x0 x r hr hplane hx)
    (Metric.mem_ball_self hr)
  have hInit := ActualGaussianHolonomicity.initial_spatial_identity U G0 K0 q0 x0 r
    hU hG0 hK0 hInitial (q, ActualGaussianHolonomicity.timeLine x 0)
    (hMem 0 (Metric.mem_ball_self hr)) (ActualGaussianHolonomicity.timeLine_coordinate x 0) a i j
  have hZero : ActualGaussianHolonomicity.defect U q a i j
      (ActualGaussianHolonomicity.timeLine x 0) = 0 := sub_eq_zero.mpr hInit
  simpa only [ActualGaussianHolonomicity.timeLine_self, hZero] using hConst

/-- First/P-only actual holonomicity,with the SAME U and SAME original-Pi
ball. No full evolution Equation,Kdot,Ricci symmetry or defect witness. -/
theorem recover_from_time_rows (U : P × Point → State) (G0 K0 : P → SpatialField)
    (q0 : P) (x0 : Point) (r : ℝ) (hr : 0 < r) (hplane : x0 (chartIndex 0) = 0)
    (hU : AnalyticOnNhd ℂ U (Metric.ball (q0, x0) r))
    (hG0 : ∀ i j, AnalyticOnNhd ℂ (fun v : P × Point => G0 v.1 v.2 i j)
      (Metric.ball (q0, x0) r))
    (hK0 : ∀ i j, AnalyticOnNhd ℂ (fun v : P × Point => K0 v.1 v.2 i j)
      (Metric.ball (q0, x0) r))
    (hRows : ∀ v ∈ Metric.ball (q0, x0) r, TimeRows U v)
    (hInitial : ∀ v ∈ Metric.ball (q0, x0) r, v.2 (chartIndex 0) = 0 →
      U v = actualState (G0 v.1) (K0 v.1) v.2) :
    AnalyticOnNhd ℂ (fun v : P × Point => recoveredGamma U v.1 v.2)
      (Metric.ball (q0, x0) r) ∧
    AnalyticOnNhd ℂ (fun v : P × Point => recoveredK U v.1 v.2)
      (Metric.ball (q0, x0) r) ∧
    (∀ v ∈ Metric.ball (q0, x0) r,
      U v = actualState (recoveredGamma U v.1) (recoveredK U v.1) v.2 ∧
      recoveredK U v.1 v.2 = extrinsic (recoveredGamma U v.1) v.2) ∧
    (∀ v ∈ Metric.ball (q0, x0) r, v.2 (chartIndex 0) = 0 →
      recoveredGamma U v.1 v.2 = G0 v.1 v.2 ∧ recoveredK U v.1 v.2 = K0 v.1 v.2) := by
  have hRec (v : P × Point) (hv : v ∈ Metric.ball (q0, x0) r) :
      U v = actualState (recoveredGamma U v.1) (recoveredK U v.1) v.2 := by
    ext row i j
    cases row with
    | inl b => fin_cases b <;> rfl
    | inr a =>
      exact sub_eq_zero.mp
        (defect_zero_on_ball_of_rows U G0 K0 q0 x0 r hr hplane hU hG0 hK0
          hRows hInitial v.1 v.2 hv a i j)
  have hK (v : P × Point) (hv : v ∈ Metric.ball (q0, x0) r) :
      recoveredK U v.1 v.2 = extrinsic (recoveredGamma U v.1) v.2 := by
    ext i j
    change recoveredK U v.1 v.2 i j =
      (1 / 2 : ℂ) * chartPartial 0 (fun y => recoveredGamma U v.1 y i j) v.2
    rw [(hRows v hv).1 i j]
    ring
  have hGAn : AnalyticOnNhd ℂ (fun v : P × Point => recoveredGamma U v.1 v.2)
      (Metric.ball (q0, x0) r) := by
    intro v hv
    let L : State →L[ℂ] SpatialMatrix := ContinuousLinearMap.proj (R := ℂ) (.inl (0 : Fin 2))
    simpa only [L, recoveredGamma, Function.comp_def, ContinuousLinearMap.proj_apply] using!
      (L.analyticAt (U v)).comp (f := U) (hU v hv)
  have hKAn : AnalyticOnNhd ℂ (fun v : P × Point => recoveredK U v.1 v.2)
      (Metric.ball (q0, x0) r) := by
    intro v hv
    let L : State →L[ℂ] SpatialMatrix := ContinuousLinearMap.proj (R := ℂ) (.inl (1 : Fin 2))
    simpa only [L, recoveredK, Function.comp_def, ContinuousLinearMap.proj_apply] using!
      (L.analyticAt (U v)).comp (f := U) (hU v hv)
  refine ⟨hGAn, hKAn, (fun v hv => ⟨hRec v hv, hK v hv⟩), ?_⟩
  intro v hv hn
  exact ⟨congrArg (fun T : State => T (.inl (0 : Fin 2))) (hInitial v hv hn),
    congrArg (fun T : State => T (.inl (1 : Fin 2))) (hInitial v hv hn)⟩

end ProjectiveTwistorEinsteinGerms.ActualGaussianFirstRowsRecovery


namespace ProjectiveTwistorEinsteinGerms.ActualGaussianProjectedSymmetry

open FixedTangent PlaneWaves CoordinateFields CKConstraintNormal
open GaussianCoordinateResidual GaussianCoordinateConnection
open ActualGaussianFirstOrderSystem ActualGaussianHolonomicity
open ActualGaussianSymmetricRHS ActualGaussianFirstRowsRecovery
open scoped Topology Matrix.Norms.Elementwise
open Filter

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℂ P]

def ProjectedEquation (Lambda : P → ℂ) (U : P × Point → State) (v : P × Point) : Prop :=
  fderiv ℂ (fun y => U (v.1, y)) v.2 (direction 0) =
    projectedRhs (Lambda v.1) (U v) (actualGradient (fun y => U (v.1, y)) v.2)

theorem rhs_symmetric (Lambda : ℂ) (U : State) (W : Gradient) :
    SymmetricRows (projectedRhs Lambda U W) := by
  rw [projectedRhs_eq]
  exact (symmetrizer_properties _).2.1

private theorem time_component (Lambda : P → ℂ) (U : P × Point → State) (q : P) (x : Point)
    (hU : AnalyticAt ℂ U (q, x)) (he : ProjectedEquation Lambda U (q, x))
    (row : Row) (i j : SpatialIndex) :
    chartPartial 0 (fun y => U (q, y) row i j) x =
      projectedRhs (Lambda q) (U (q, x)) (actualGradient (fun y => U (q, y)) x) row i j := by
  rw [ActualGaussianHolonomicity.partial_entry hU row i j 0]
  exact congrArg (fun T : State => T row i j) he

private def antisym (U : P × Point → State) (q : P) (row : Row)
    (i j : SpatialIndex) (x : Point) : ℂ := U (q, x) row i j - U (q, x) row j i

private theorem antisym_analytic (U : P × Point → State) (q : P) (x : Point)
    (hU : AnalyticAt ℂ U (q, x)) (row : Row) (i j : SpatialIndex) :
    AnalyticAt ℂ (antisym U q row i j) x :=
  (ActualGaussianHolonomicity.entry_analytic hU row i j).fun_sub
    (ActualGaussianHolonomicity.entry_analytic hU row j i)

private theorem antisym_time_zero (Lambda : P → ℂ) (U : P × Point → State)
    (q : P) (x : Point) (hU : AnalyticAt ℂ U (q, x))
    (he : ProjectedEquation Lambda U (q, x)) (row : Row) (i j : SpatialIndex) :
    chartPartial 0 (antisym U q row i j) x = 0 := by
  change chartPartial 0 (fun y => U (q, y) row i j - U (q, y) row j i) x = 0
  rw [ActualGaussianHolonomicity.partial_sub
    (ActualGaussianHolonomicity.entry_analytic hU row i j)
    (ActualGaussianHolonomicity.entry_analytic hU row j i) 0]
  apply sub_eq_zero.mpr
  exact (time_component Lambda U q x hU he row i j).trans
    ((rhs_symmetric (Lambda q) (U (q, x))
      (actualGradient (fun y => U (q, y)) x) row i j).trans
      (time_component Lambda U q x hU he row j i).symm)

theorem row_symmetry_on_ball (Lambda : P → ℂ) (U : P × Point → State)
    (q0 : P) (x0 : Point) (r : ℝ) (hr : 0 < r) (hplane : x0 (chartIndex 0) = 0)
    (hU : AnalyticOnNhd ℂ U (Metric.ball (q0, x0) r))
    (he : ∀ v ∈ Metric.ball (q0, x0) r, ProjectedEquation Lambda U v)
    (hInitial : ∀ v ∈ Metric.ball (q0, x0) r, v.2 (chartIndex 0) = 0 →
      SymmetricRows (U v)) :
    ∀ v ∈ Metric.ball (q0, x0) r, SymmetricRows (U v) := by
  intro v hv row i j
  have hMem (z : ℂ) (hz : z ∈ Metric.ball (0 : ℂ) r) :
      (v.1, ActualGaussianHolonomicity.timeLine v.2 z) ∈ Metric.ball (q0, x0) r :=
    ActualGaussianHolonomicity.timeLine_mem q0 v.1 x0 v.2 r hr hplane hv z hz
  have hd (z : ℂ) (hz : z ∈ Metric.ball (0 : ℂ) r) :
      HasDerivAt (fun w : ℂ => antisym U v.1 row i j
        (ActualGaussianHolonomicity.timeLine v.2 w)) 0 z := by
    have hp := hMem z hz
    have hz0 := antisym_time_zero Lambda U v.1 (ActualGaussianHolonomicity.timeLine v.2 z)
      (hU _ hp) (he _ hp) row i j
    simpa only [hz0] using ActualGaussianHolonomicity.timeSlice_hasDerivAt v.2 z
      (antisym_analytic U v.1 _ (hU _ hp) row i j)
  have hConst := Metric.isOpen_ball.is_const_of_deriv_eq_zero
    (convex_ball (0 : ℂ) r).isPreconnected
    (fun z hz => (hd z hz).differentiableAt.differentiableWithinAt)
    (fun z hz => (hd z hz).deriv)
    (ActualGaussianHolonomicity.time_coordinate_mem q0 v.1 x0 v.2 r hr hplane hv)
    (Metric.mem_ball_self hr)
  have hInit := hInitial (v.1, ActualGaussianHolonomicity.timeLine v.2 0)
    (hMem 0 (Metric.mem_ball_self hr)) (ActualGaussianHolonomicity.timeLine_coordinate v.2 0)
  have hZero : antisym U v.1 row i j (ActualGaussianHolonomicity.timeLine v.2 0) = 0 :=
    sub_eq_zero.mpr (hInit row i j)
  have hh : antisym U v.1 row i j v.2 = 0 := by
    simpa only [ActualGaussianHolonomicity.timeLine_self, hZero] using hConst
  exact sub_eq_zero.mp hh

theorem gradient_rows_symmetric (U : P × Point → State) (q : P) (x : Point)
    (hU : AnalyticAt ℂ U (q, x))
    (hNear : ∀ᶠ y in 𝓝 x, SymmetricRows (U (q, y))) :
    ∀ a, SymmetricRows (actualGradient (fun y => U (q, y)) x a) := by
  intro a row i j
  have hEq : (fun y => U (q, y) row i j) =ᶠ[𝓝 x] (fun y => U (q, y) row j i) :=
    hNear.mono (fun _ hy => hy row i j)
  have hd := ActualGaussianHolonomicity.partial_congr hEq a.succ
  exact (ActualGaussianHolonomicity.partial_entry hU row i j a.succ).symm.trans
    (hd.trans (ActualGaussianHolonomicity.partial_entry hU row j i a.succ))

theorem time_rows_of_projected_symmetry (Lambda : P → ℂ) (U : P × Point → State)
    (q : P) (x : Point) (hU : AnalyticAt ℂ U (q, x))
    (he : ProjectedEquation Lambda U (q, x)) (hs : SymmetricRows (U (q, x)))
    (hW : ∀ a, SymmetricRows (actualGradient (fun y => U (q, y)) x a)) :
    TimeRows U (q, x) := by
  have hR := projected_gamma_P_rows (Lambda q) (U (q, x))
    (actualGradient (fun y => U (q, y)) x) hs hW
  constructor
  · intro i j
    exact (time_component Lambda U q x hU he (.inl (0 : Fin 2)) i j).trans (hR.1 i j)
  · intro a i j
    have h := (time_component Lambda U q x hU he (.inr a) i j).trans (hR.2 a i j)
    change chartPartial 0 (fun y => U (q, y) (.inr a) i j) x =
      2 * (fderiv ℂ (fun y => U (q, y)) x (direction a.succ)) (.inl (1 : Fin 2)) i j at h
    exact h.trans (congrArg (fun z : ℂ => 2 * z)
      (ActualGaussianHolonomicity.partial_entry hU (.inl (1 : Fin 2)) i j a.succ).symm)

theorem time_rows_on_ball (Lambda : P → ℂ) (U : P × Point → State)
    (q0 : P) (x0 : Point) (r : ℝ)
    (hU : AnalyticOnNhd ℂ U (Metric.ball (q0, x0) r))
    (he : ∀ v ∈ Metric.ball (q0, x0) r, ProjectedEquation Lambda U v)
    (hs : ∀ v ∈ Metric.ball (q0, x0) r, SymmetricRows (U v)) :
    ∀ v ∈ Metric.ball (q0, x0) r, TimeRows U v := by
  intro v hv
  have hNear : ∀ᶠ y in 𝓝 v.2, SymmetricRows (U (v.1, y)) :=
    (ActualGaussianHolonomicity.fixed_q_mem hv).mono (fun y hy => hs (v.1, y) hy)
  exact time_rows_of_projected_symmetry Lambda U v.1 v.2 (hU v hv) (he v hv)
    (hs v hv) (gradient_rows_symmetric U v.1 v.2 (hU v hv) hNear)

end ProjectiveTwistorEinsteinGerms.ActualGaussianProjectedSymmetry


namespace ProjectiveTwistorEinsteinGerms.ActualGaussianProjectedCKExistence

open FixedTangent PlaneWaves CoordinateFields CKConstraintNormal
open GaussianCoordinateResidual GaussianCoordinateConnection ActualConstraintJets
open ActualGaussianFirstOrderSystem ActualGaussianFiniteCKAdapter ActualGaussianSymmetricRHS
open CKActualQuasilinearPDEGerm
open scoped BigOperators Topology Matrix.Norms.Elementwise
open Filter

def projectedNativeF0 (q : Nat) (Lambda0 : ℂ) (i : Fin 45) (z : Source q) : ℂ :=
  stateIsometry (projectedF0 (Lambda0 + sourceLambdaCLM q z) (sourceStateCLM q z)) i

def projectedNativeA (q : Nat) (i j : Fin 45) (a : SpatialIndex) (z : Source q) : ℂ :=
  stateIsometry (projectedHighestCLM (sourceStateCLM q z) (gradientBasis j a)) i

def projectedProfile (q : Nat) (Lambda0 : ℂ) (G0 K0 : Parameter q → SpatialField)
    (i : Fin 45) (x : NativePoint q) : ℂ :=
  stateIsometry (symmetrizer (profileState q G0 K0 (profilePoint q Lambda0 x))) i

def NativeProjectedEquation (q : Nat) (Lambda0 : ℂ) (U : NativePoint q → State)
    (x : NativePoint q) : Prop :=
  fderiv ℂ U x (Pi.single (ActualQuasilinearInitialProfile.normalIndex (q + 1) 3) (1 : ℂ)) =
    projectedRhs (nativeParameters q Lambda0 x).2 (U x) (nativeGradient q U x)

def ProjectedStateEquation (q : Nat) (U : CoefficientBase (Parameter q) → State)
    (v : CoefficientBase (Parameter q)) : Prop :=
  fderiv ℂ U v (0, direction 0) =
    projectedRhs v.1.2 (U v) (fun a => fderiv ℂ U v (0, direction a.succ))

theorem profile_symmetric_of_germ (q : Nat) (G0 K0 : Parameter q → SpatialField)
    (v : CoefficientBase (Parameter q))
    (hs : ∀ᶠ w in 𝓝 v,
      (∀ i j, G0 w.1 w.2 i j = G0 w.1 w.2 j i) ∧
      (∀ i j, K0 w.1 w.2 i j = K0 w.1 w.2 j i)) :
    SymmetricRows (profileState q G0 K0 v) := by
  have ht : Filter.Tendsto (fun y : Point => (v.1, y)) (𝓝 v.2) (𝓝 v) :=
    (show AnalyticAt ℂ (fun y : Point => (v.1, y)) v.2 from
      analyticAt_const.prod analyticAt_id).continuousAt.tendsto
  intro r i j
  cases r with
  | inl b =>
    fin_cases b
    · exact Filter.EventuallyEq.eq_of_nhds (hs.mono (fun _ h => h.1 i j))
    · exact Filter.EventuallyEq.eq_of_nhds (hs.mono (fun _ h => h.2 i j))
  | inr a =>
    exact ActualConstraintPrincipal.partial_congr
      (ht.eventually (hs.mono (fun _ h => h.1 i j))) a

private theorem profile_analytic (q : Nat) (Lambda0 : ℂ) (G0 K0 : Parameter q → SpatialField)
    (hG : ∀ i j, AnalyticAt ℂ
      (fun v : CoefficientBase (Parameter q) => G0 v.1 v.2 i j) ((0, Lambda0), 0))
    (hK : ∀ i j, AnalyticAt ℂ
      (fun v : CoefficientBase (Parameter q) => K0 v.1 v.2 i j) ((0, Lambda0), 0)) :
    ∀ i, AnalyticAt ℂ (projectedProfile q Lambda0 G0 K0 i) 0 := by
  let L : FiniteState →L[ℂ] FiniteState :=
    stateIsometry.toContinuousLinearEquiv.toContinuousLinearMap.comp
      (symmetrizer.comp decodeStateCLM)
  have hb : AnalyticAt ℂ (fun x : NativePoint q => fun i => nativeProfile q Lambda0 G0 K0 i x) 0 :=
    AnalyticAt.pi (analyticAt_nativeProfile q Lambda0 G0 K0 hG hK)
  have he : (fun x : NativePoint q => fun i => projectedProfile q Lambda0 G0 K0 i x) =
      fun x => L (fun i => nativeProfile q Lambda0 G0 K0 i x) := by
    funext x
    change stateIsometry (symmetrizer (profileState q G0 K0 (profilePoint q Lambda0 x))) =
      stateIsometry (symmetrizer (stateIsometry.symm
        (stateIsometry (profileState q G0 K0 (profilePoint q Lambda0 x)))))
    rw [stateIsometry.symm_apply_apply]
  have hAll : AnalyticAt ℂ (fun x : NativePoint q => fun i => projectedProfile q Lambda0 G0 K0 i x) 0 := by
    rw [he]
    exact (L.analyticAt _).comp
      (f := fun x : NativePoint q => fun i => nativeProfile q Lambda0 G0 K0 i x) hb
  intro i
  exact ((ContinuousLinearMap.proj (R := ℂ) i).analyticAt _).comp
    (f := fun x : NativePoint q => fun j => projectedProfile q Lambda0 G0 K0 j x) hAll

private theorem coefficients_analytic (q : Nat) (Lambda0 : ℂ) (z : Source q)
    (hd : ((symmetrizer (sourceStateCLM q z)) (.inl (0 : Fin 2))).det ≠ 0) :
    (∀ i, AnalyticAt ℂ (projectedNativeF0 q Lambda0 i) z) ∧
    ∀ i j a, AnalyticAt ℂ (projectedNativeA q i j a) z := by
  let H : Source q → ℂ × State := fun w => (Lambda0 + sourceLambdaCLM q w, sourceStateCLM q w)
  have hH : AnalyticAt ℂ H z :=
    (analyticAt_const.add ((sourceLambdaCLM q).analyticAt z)).prod ((sourceStateCLM q).analyticAt z)
  have hc := analyticAt_projected_coefficients (H z) hd
  let E (i : Fin 45) : State →L[ℂ] ℂ := (ContinuousLinearMap.proj i).comp
    stateIsometry.toContinuousLinearEquiv.toContinuousLinearMap
  refine ⟨?_, ?_⟩
  · intro i
    exact ((E i).analyticAt _).comp
      (f := fun w : Source q => projectedF0 (H w).1 (H w).2) (hc.1.comp (f := H) hH)
  · intro i j a
    exact ((E i).analyticAt _).comp
      (f := fun w : Source q => projectedHighestCLM (H w).2 (gradientBasis j a))
      ((hc.2 (gradientBasis j a)).comp (f := H) hH)

private theorem columns (H : Gradient →L[ℂ] State) (W : FiniteGradient) (i : Fin 45) :
    stateIsometry (H (decodeGradientCLM W)) i =
      ∑ j : Fin 45, ∑ a : SpatialIndex, stateIsometry (H (gradientBasis j a)) i * W a j := by
  let L : FiniteGradient →L[ℂ] FiniteState :=
    stateIsometry.toContinuousLinearEquiv.toContinuousLinearMap.comp (H.comp decodeGradientCLM)
  have h := ActualGaussianFiniteCKAdapter.finite_linear_columns L W i
  change stateIsometry (H (decodeGradientCLM W)) i =
    ∑ j : Fin 45, ∑ a : SpatialIndex,
      stateIsometry (H (decodeGradientCLM (ActualGaussianFiniteCKAdapter.finiteGradientBasis a j))) i *
        W a j at h
  simpa only [ActualGaussianFiniteCKAdapter.decode_gradient_basis] using h

private theorem native_equation (q : Nat) (Lambda0 : ℂ) (V : Fin 45 → NativePoint q → ℂ)
    (x : NativePoint q) (hV : AnalyticAt ℂ (fun y i => V i y) x)
    (he : ActualQuasilinearInitialProfile.Equation (q + 1) 3 45
      (projectedNativeF0 q Lambda0) (projectedNativeA q) V x) :
    NativeProjectedEquation q Lambda0 (nativeState q V) x := by
  have hd (e : NativePoint q) : stateIsometry (fderiv ℂ (nativeState q V) x e) =
      fderiv ℂ (fun y i => V i y) x e := by
    have h : HasFDerivAt (nativeState q V)
        (decodeStateCLM.comp (fderiv ℂ (fun y i => V i y) x)) x :=
      decodeStateCLM.hasFDerivAt.comp x hV.differentiableAt.hasFDerivAt
    rw [h.fderiv]
    exact stateIsometry.apply_symm_apply _
  have hs (i : Fin 45) (e : NativePoint q) : fderiv ℂ (V i) x e =
      stateIsometry (fderiv ℂ (nativeState q V) x e) i := by
    rw [hd]
    exact congrArg (fun L => L e) (fderiv_apply hV.differentiableAt i)
  let W : FiniteGradient := fun a j => fderiv ℂ (V j) x
    (Pi.single (ActualQuasilinearInitialProfile.tangentIndex (q + 1) 3 a) (1 : ℂ))
  have hW : decodeGradientCLM W = nativeGradient q (nativeState q V) x := by
    funext a
    apply stateIsometry.injective
    funext j
    change stateIsometry (stateIsometry.symm (W a)) j =
      stateIsometry (nativeGradient q (nativeState q V) x a) j
    rw [stateIsometry.apply_symm_apply]
    exact hs j _
  have hR (i : Fin 45) : stateIsometry
      (projectedRhs (nativeParameters q Lambda0 x).2 (nativeState q V x)
        (nativeGradient q (nativeState q V) x)) i =
      projectedNativeF0 q Lambda0 i (sourceTuple (q + 1) 3 45 V x) +
        ∑ j : Fin 45, ∑ a : SpatialIndex,
          projectedNativeA q i j a (sourceTuple (q + 1) 3 45 V x) * W a j := by
    rw [projectedRhs, map_add, Pi.add_apply, ← hW, columns]
    rfl
  change fderiv ℂ (nativeState q V) x
    (Pi.single (ActualQuasilinearInitialProfile.normalIndex (q + 1) 3) (1 : ℂ)) = _
  apply stateIsometry.injective
  funext i
  rw [← hs, hR]
  exact he i

private theorem native_exists (q : Nat) (Lambda0 : ℂ) (G0 K0 : Parameter q → SpatialField)
    (hG : ∀ i j, AnalyticAt ℂ
      (fun v : CoefficientBase (Parameter q) => G0 v.1 v.2 i j) ((0, Lambda0), 0))
    (hK : ∀ i j, AnalyticAt ℂ
      (fun v : CoefficientBase (Parameter q) => K0 v.1 v.2 i j) ((0, Lambda0), 0))
    (hdet : (G0 ((0 : Fin q → ℂ), Lambda0) (0 : Point)).det ≠ 0)
    (hSym : ∀ᶠ v : CoefficientBase (Parameter q) in 𝓝 (((0 : Fin q → ℂ), Lambda0), (0 : Point)),
      (∀ i j, G0 v.1 v.2 i j = G0 v.1 v.2 j i) ∧ (∀ i j, K0 v.1 v.2 i j = K0 v.1 v.2 j i)) :
    ∃ r : ℝ, 0 < r ∧ ∃ V : Fin 45 → NativePoint q → ℂ,
      AnalyticOnNhd ℂ (nativeState q V) (Metric.ball 0 r) ∧
      (∀ x : NativePoint q, ‖x‖ < r →
        x (ActualQuasilinearInitialProfile.normalIndex (q + 1) 3) = 0 →
        nativeState q V x = symmetrizer (profileState q G0 K0 (profilePoint q Lambda0 x))) ∧
      ∀ x : NativePoint q, ‖x‖ < r → NativeProjectedEquation q Lambda0 (nativeState q V) x := by
  let b := projectedProfile q Lambda0 G0 K0
  let I := profileState q G0 K0 (((0 : Fin q → ℂ), Lambda0), (0 : Point))
  have hI : symmetrizer I = I := (symmetrizer_properties I).2.2.mpr
    (profile_symmetric_of_germ q G0 K0 _ hSym)
  let z : Source q := sourceTuple (q + 1) 3 45
    (ActualQuasilinearInitialProfile.extension (q + 1) 3 45 b) 0
  have hSeed : sourceStateCLM q z = I := by
    change stateIsometry.symm (stateIsometry (symmetrizer (profileState q G0 K0
      (profilePoint q Lambda0 (ActualQuasilinearInitialProfile.eraseNormal (q + 1) 3 0))))) = I
    rw [stateIsometry.symm_apply_apply, map_zero, profilePoint_zero]
    exact hI
  have hd : ((symmetrizer (sourceStateCLM q z)) (.inl (0 : Fin 2))).det ≠ 0 := by
    rw [hSeed, hI]
    exact hdet
  obtain ⟨hF, hA⟩ := coefficients_analytic q Lambda0 z hd
  obtain ⟨r, hr, V, hAn, hPlane, hPDE⟩ :=
    ActualQuasilinearInitialProfile.exists_initialized_analytic_pde (q + 1) 3 45
      b (projectedNativeF0 q Lambda0) (projectedNativeA q)
      (profile_analytic q Lambda0 G0 K0 hG hK) hF hA
  refine ⟨r, hr, V, ?_, ?_, ?_⟩
  · intro x hx
    exact (decodeStateCLM.analyticAt _).comp
      (f := fun y : NativePoint q => fun i => V i y) (hAn x hx)
  · intro x hx hn
    have h : (fun i => V i x) =
        stateIsometry (symmetrizer (profileState q G0 K0 (profilePoint q Lambda0 x))) :=
      funext (hPlane x hx hn)
    change stateIsometry.symm (fun i => V i x) = _
    rw [h, stateIsometry.symm_apply_apply]
  · intro x hx
    exact native_equation q Lambda0 V x
      (hAn x (by simpa only [Metric.mem_ball, dist_zero_right] using hx)) (hPDE x hx)

private theorem analytic_chart (q : Nat) (Lambda0 : ℂ) (v : CoefficientBase (Parameter q)) :
    AnalyticAt ℂ (pullbackChart q Lambda0) v :=
  ((actualToNativeCLM q).analyticAt _).comp
    (f := fun w : CoefficientBase (Parameter q) => w - (((0 : Fin q → ℂ), Lambda0), (0 : Point)))
    (analyticAt_id.sub analyticAt_const)

private theorem profile_on_plane (q : Nat) (Lambda0 : ℂ) (v : CoefficientBase (Parameter q))
    (hv : v.2 (chartIndex 0) = 0) : profilePoint q Lambda0 (pullbackChart q Lambda0 v) = v := by
  apply Prod.ext (pullback_data q Lambda0 v).1
  funext i
  obtain ⟨b, rfl⟩ := chartIndex.surjective i
  refine Fin.cases ?_ (fun a => ?_) b
  · change slicePoint 0 (nativeSpatialCLM q (pullbackChart q Lambda0 v)) (chartIndex 0) = _
    rw [slicePoint_time, hv]
  · change slicePoint 0 (nativeSpatialCLM q (pullbackChart q Lambda0 v)) (chartIndex a.succ) = _
    rw [slicePoint_spatial, (pullback_data q Lambda0 v).2.2 a]

private theorem chart_fderiv (q : Nat) (Lambda0 : ℂ) (F : NativePoint q → State)
    (v h : CoefficientBase (Parameter q)) (hF : AnalyticAt ℂ F (pullbackChart q Lambda0 v)) :
    fderiv ℂ (fun w => F (pullbackChart q Lambda0 w)) v h =
      fderiv ℂ F (pullbackChart q Lambda0 v) (actualToNativeCLM q h) := by
  have hc : HasFDerivAt (pullbackChart q Lambda0) (actualToNativeCLM q) v :=
    (actualToNativeCLM q).hasFDerivAt.comp v
      ((hasFDerivAt_id v).sub_const (((0 : Fin q → ℂ), Lambda0), (0 : Point)))
  have hd : HasFDerivAt (fun w => F (pullbackChart q Lambda0 w))
      ((fderiv ℂ F (pullbackChart q Lambda0 v)).comp (actualToNativeCLM q)) v :=
    hF.differentiableAt.hasFDerivAt.comp v hc
  rw [hd.fderiv]
  rfl

/-- A NEW projected CK solution on an original positive Pi ball,with the
original actual whole-time0 G0/K0/dG0 profile recovered from joint-near
initial symmetry. No propagation,holonomicity or deprojection is concluded. -/
theorem exists_actual_projected_gaussian (q : Nat) (Lambda0 : ℂ)
    (G0 K0 : Parameter q → SpatialField)
    (hG : ∀ i j, AnalyticAt ℂ
      (fun v : CoefficientBase (Parameter q) => G0 v.1 v.2 i j) ((0, Lambda0), 0))
    (hK : ∀ i j, AnalyticAt ℂ
      (fun v : CoefficientBase (Parameter q) => K0 v.1 v.2 i j) ((0, Lambda0), 0))
    (hdet : (G0 ((0 : Fin q → ℂ), Lambda0) (0 : Point)).det ≠ 0)
    (hSym : ∀ᶠ v : CoefficientBase (Parameter q) in 𝓝 (((0 : Fin q → ℂ), Lambda0), (0 : Point)),
      (∀ i j, G0 v.1 v.2 i j = G0 v.1 v.2 j i) ∧ (∀ i j, K0 v.1 v.2 i j = K0 v.1 v.2 j i)) :
    ∃ r : ℝ, 0 < r ∧ ∃ V : Fin 45 → NativePoint q → ℂ,
      AnalyticOnNhd ℂ (actualFamily q Lambda0 V)
        (Metric.ball (((0 : Fin q → ℂ), Lambda0), (0 : Point)) r) ∧
      (∀ v ∈ Metric.ball (((0 : Fin q → ℂ), Lambda0), (0 : Point)) r,
        v.2 (chartIndex 0) = 0 → actualFamily q Lambda0 V v = profileState q G0 K0 v) ∧
      ∀ v ∈ Metric.ball (((0 : Fin q → ℂ), Lambda0), (0 : Point)) r,
        ProjectedStateEquation q (actualFamily q Lambda0 V) v := by
  obtain ⟨rho, hrho, V, hAn, hPlane, hPDE⟩ := native_exists q Lambda0 G0 K0 hG hK hdet hSym
  let c : CoefficientBase (Parameter q) := (((0 : Fin q → ℂ), Lambda0), (0 : Point))
  have hz : pullbackChart q Lambda0 c = 0 := by simp only [pullbackChart, c, sub_self, map_zero]
  have ht : Filter.Tendsto (pullbackChart q Lambda0) (𝓝 c) (𝓝 0) := by
    simpa only [hz] using (analytic_chart q Lambda0 c).continuousAt.tendsto
  obtain ⟨s, hs, hSymBall⟩ := Metric.mem_nhds_iff.mp hSym
  have hNear : ∀ᶠ v : CoefficientBase (Parameter q) in 𝓝 c,
      pullbackChart q Lambda0 v ∈ Metric.ball (0 : NativePoint q) rho ∧ v ∈ Metric.ball c s :=
    (ht.eventually (Metric.ball_mem_nhds (0 : NativePoint q) hrho)).and (Metric.ball_mem_nhds c hs)
  obtain ⟨epsilon, hepsilon, hBall⟩ := Metric.mem_nhds_iff.mp hNear
  let r := min (epsilon / 2) s
  have hr : 0 < r := lt_min (half_pos hepsilon) hs
  have hSub : Metric.ball c r ⊆ Metric.ball c epsilon :=
    Metric.ball_subset_ball ((min_le_left (epsilon / 2) s).trans (half_le_self hepsilon.le))
  have hData (v : CoefficientBase (Parameter q)) (hv : v ∈ Metric.ball c r) := hBall (hSub hv)
  have hSymAt (v : CoefficientBase (Parameter q)) (hv : v ∈ Metric.ball c r) :
      SymmetricRows (profileState q G0 K0 v) := by
    have hNear : ∀ᶠ w in 𝓝 v, w ∈ Metric.ball c s :=
      Metric.isOpen_ball.mem_nhds (hData v hv).2
    exact profile_symmetric_of_germ q G0 K0 v (hNear.mono (fun _ hw => hSymBall hw))
  have hIn (v : CoefficientBase (Parameter q)) (hv : v ∈ Metric.ball c r) :
      ‖pullbackChart q Lambda0 v‖ < rho := by
    simpa only [Metric.mem_ball, dist_zero_right] using (hData v hv).1
  refine ⟨r, hr, V, ?_, ?_, ?_⟩
  · intro v hv
    exact (hAn _ (hData v hv).1).comp (f := pullbackChart q Lambda0) (analytic_chart q Lambda0 v)
  · intro v hv htime
    have h := hPlane _ (hIn v hv) ((pullback_data q Lambda0 v).2.1.trans htime)
    rw [profile_on_plane q Lambda0 v htime] at h
    exact h.trans ((symmetrizer_properties _).2.2.mpr (hSymAt v hv))
  · intro v hv
    have ha := hAn _ (hData v hv).1
    have hd (a : Fin 4) : fderiv ℂ (actualFamily q Lambda0 V) v (0, direction a) =
        fderiv ℂ (nativeState q V) (pullbackChart q Lambda0 v) (actualToNativeCLM q (0, direction a)) :=
      chart_fderiv q Lambda0 (nativeState q V) v _ ha
    have hn := (hd 0).trans (congrArg (fderiv ℂ (nativeState q V) (pullbackChart q Lambda0 v))
      (pullback_directions q).1)
    have hsp : (fun a => fderiv ℂ (actualFamily q Lambda0 V) v (0, direction a.succ)) =
        nativeGradient q (nativeState q V) (pullbackChart q Lambda0 v) := by
      funext a
      exact (hd a.succ).trans (congrArg (fderiv ℂ (nativeState q V) (pullbackChart q Lambda0 v))
        ((pullback_directions q).2 a))
    have hp := hPDE _ (hIn v hv)
    have hl := congrArg Prod.snd (pullback_data q Lambda0 v).1
    change fderiv ℂ (nativeState q V) (pullbackChart q Lambda0 v)
      (Pi.single (ActualQuasilinearInitialProfile.normalIndex (q + 1) 3) (1 : ℂ)) =
        projectedRhs (nativeParameters q Lambda0 (pullbackChart q Lambda0 v)).2
          (nativeState q V (pullbackChart q Lambda0 v))
          (nativeGradient q (nativeState q V) (pullbackChart q Lambda0 v)) at hp
    change fderiv ℂ (actualFamily q Lambda0 V) v (0, direction 0) = _
    rw [hn, hsp]
    rw [hl] at hp
    exact hp

end ProjectiveTwistorEinsteinGerms.ActualGaussianProjectedCKExistence


namespace ProjectiveTwistorEinsteinGerms.ActualGaussianLocalSpatialEinstein

open FixedTangent PlaneWaves CoordinateFields CKConstraintNormal
open GaussianCoordinateResidual GaussianCoordinateConnection GaussianCoordinateRicci
open GaussianSpatialEvolution
open scoped BigOperators Topology
open Filter

private theorem extrinsic_germ_congr {gamma sigma : SpatialField} {x : Point}
    (he : gamma =ᶠ[𝓝 x] sigma) :
    extrinsic gamma =ᶠ[𝓝 x] extrinsic sigma := by
  filter_upwards [he.eventuallyEq_nhds] with y hy
  ext i j
  unfold extrinsic spatialFirst
  rw [ActualGaussianConstraintBridge.chart_partial_congr
    (hy.mono (fun z hz => congrArg (fun M : SpatialMatrix => M i j) hz)) 0]

/-- The actual K=extrinsic(gamma) evolution implies the SAME actual spatial
Einstein equation. Only full-Point-near metric symmetry is assumed. The
ordinary inverse and all time/spatial derivatives belong to this gamma. -/
theorem spatial_einstein_of_actual_extrinsic_evolution
    (gamma : SpatialField) (Lambda : ℂ) (x : Point)
    (hgamma : ∀ i j, AnalyticAt ℂ (fun y => gamma y i j) x)
    (hdet : (gamma x).det ≠ 0)
    (hSym : ∀ᶠ y in 𝓝 x, ∀ i j, gamma y i j = gamma y j i)
    (hEvolution : ∀ i j,
      chartPartial 0 (fun y => extrinsic gamma y i j) x =
        -spatialRic gamma x i j - tau gamma x * extrinsic gamma x i j +
          2 * secondFundamentalSquare gamma x i j + Lambda * gamma x i j) :
    ∀ i j, coordinateRicci gamma x i.succ j.succ = Lambda * gamma x i j := by
  let sigma : SpatialField :=
    ActualConstraintLocalSymmetryBridge.symmetrize (fun _ : Unit => gamma) ()
  have hsigmaSym (y : Point) (i j : SpatialIndex) : sigma y i j = sigma y j i :=
    ActualConstraintLocalSymmetryBridge.symmetrize_symmetric
      (fun _ : Unit => gamma) () y i j
  have he : sigma =ᶠ[𝓝 x] gamma := by
    filter_upwards [hSym] with y hy
    ext i j
    change (gamma y i j + gamma y j i) / (2 : ℂ) = gamma y i j
    rw [hy i j]
    ring
  have hValue : sigma x = gamma x := he.eq_of_nhds
  have hsigmaAn (i j : SpatialIndex) : AnalyticAt ℂ (fun y => sigma y i j) x := by
    change AnalyticAt ℂ (fun y => (gamma y i j + gamma y j i) / (2 : ℂ)) x
    exact ((hgamma i j).fun_add (hgamma j i)).div_const (c := (2 : ℂ))
  have hsigmaDet : (sigma x).det ≠ 0 := by
    rw [hValue]
    exact hdet

  -- Full Point germ equality,not just equal values at the evolution point.
  have hK : extrinsic sigma =ᶠ[𝓝 x] extrinsic gamma := extrinsic_germ_congr he
  have hKValue : extrinsic sigma x = extrinsic gamma x := hK.eq_of_nhds
  have hKTime (i j : SpatialIndex) :
      chartPartial 0 (fun y => extrinsic sigma y i j) x =
        chartPartial 0 (fun y => extrinsic gamma y i j) x :=
    ActualGaussianConstraintBridge.chart_partial_congr
      (hK.mono (fun y hy => congrArg (fun M : SpatialMatrix => M i j) hy)) 0
  have hRic : spatialRic sigma x = spatialRic gamma x :=
    ActualGaussianConstraintBridge.spatialRic_congr he
  have hInverse : (sigma x)⁻¹ = (gamma x)⁻¹ := congrArg (fun M : SpatialMatrix => M⁻¹) hValue
  have hTau : tau sigma x = tau gamma x := by
    unfold tau raisedK
    rw [hInverse, hKValue]
  have hSquare (i j : SpatialIndex) :
      secondFundamentalSquare sigma x i j = secondFundamentalSquare gamma x i j := by
    unfold secondFundamentalSquare
    rw [hInverse, hKValue]
  have hSigmaEvolution (i j : SpatialIndex) :
      chartPartial 0 (fun y => extrinsic sigma y i j) x =
        -spatialRic sigma x i j - tau sigma x * extrinsic sigma x i j +
          2 * secondFundamentalSquare sigma x i j + Lambda * sigma x i j := by
    rw [hKTime, hRic, hTau, hKValue, hSquare, hValue]
    exact hEvolution i j

  -- The global API uses timeSecond=evolutionRhs. Its normalization is
  -- derived from the actual extrinsic equation,with no second-jet witness.
  have hNormal (i j : SpatialIndex) :
      timeSecond sigma x i j = evolutionRhs sigma Lambda x i j := by
    have h := hSigmaEvolution i j
    rw [time_derivative_extrinsic] at h
    have hFirst : spatialFirst sigma x 0 i j = 2 * extrinsic sigma x i j := by
      unfold extrinsic
      ring
    unfold evolutionRhs
    rw [hFirst, timeFirstSquare_eq_fourSquare]
    linear_combination 2 * h
  have hSpatialSigma (i j : SpatialIndex) :
      coordinateRicci sigma x i.succ j.succ = Lambda * sigma x i j :=
    (spatial_einstein_iff_evolution sigma hsigmaSym x hsigmaAn hsigmaDet Lambda i j).mpr
      (hNormal i j)
  have hCoordinateRicci : coordinateRicci sigma x = coordinateRicci gamma x :=
    ActualGaussianConstraintBridge.coordinateRicci_congr he hsigmaDet
  intro i j
  simpa only [hCoordinateRicci, hValue] using hSpatialSigma i j

end ProjectiveTwistorEinsteinGerms.ActualGaussianLocalSpatialEinstein


namespace ProjectiveTwistorEinsteinGerms.ActualGaussianMixedRicciSymmetry

open FixedTangent PlaneWaves CoordinateFields CKConstraintNormal
open GaussianCoordinateResidual GaussianCoordinateConnection GaussianCoordinateRicci
open GaussianSpatialEvolution ActualConstraintPrincipal ActualConformalScalarCurvature
open scoped BigOperators Topology Matrix.Norms.Elementwise
open Filter

private def metricPartial (g : SpatialField) (a : Fin 4) : SpatialField :=
  fun y i j => chartPartial a (fun z => g z i j) y
private def traceConnection (g : SpatialField) (a : Fin 4) (y : Point) : ℂ :=
  ∑ k : Fin 4, chartConnection g y k a k
private def traceMetric (g : SpatialField) (a : Fin 4) (y : Point) : ℂ :=
  (1 / 2 : ℂ) * ∑ i : SpatialIndex, ∑ j : SpatialIndex, (g y)⁻¹ i j * metricPartial g a y i j
private def contraction (G H J : SpatialMatrix) : ℂ :=
  ∑ a : SpatialIndex, ∑ b : SpatialIndex, ∑ r : SpatialIndex, ∑ s : SpatialIndex,
    (G a r * H r s * G s b) * J a b

private theorem inverse_sym (M : SpatialMatrix) (hs : ∀ i j, M i j = M j i)
    (i j : SpatialIndex) : M⁻¹ i j = M⁻¹ j i := by
  have ht : M.transpose = M := by ext a b; exact hs b a
  have hi : (M⁻¹).transpose = M⁻¹ := by rw [Matrix.transpose_nonsing_inv, ht]
  exact congrArg (fun A : SpatialMatrix => A j i) hi

private theorem block_sym (M : SpatialMatrix) (hs : ∀ i j, M i j = M j i)
    (a b : Fin 4) : blockMetric M a b = blockMetric M b a := by
  refine Fin.cases ?_ (fun i => ?_) a
  · exact Fin.cases rfl (fun _ => rfl) b
  · exact Fin.cases rfl (fun j => hs i j) b

private theorem torsion (g : SpatialField) (x : Point)
    (hs : ∀ᶠ y in 𝓝 x, ∀ i j, g y i j = g y j i) (a b c : Fin 4) :
    chartConnection g x a b c = chartConnection g x b a c := by
  have hFirst (n i j : Fin 4) : firstChart g x n i j = firstChart g x n j i := by
    rw [firstChart_eq, firstChart_eq]
    exact ActualGaussianHolonomicity.partial_congr
      (hs.mono (fun y hy => block_sym (g y) hy i j)) n
  simp only [chartConnection_eq_sum, lowerChart_eq]
  apply Finset.sum_congr rfl
  intro n _
  rw [hFirst n a b]
  ring

private theorem trace_connection (g : SpatialField) (x : Point)
    (hs : ∀ᶠ y in 𝓝 x, ∀ i j, g y i j = g y j i) (a : Fin 4) :
    traceConnection g a x = traceMetric g a x := by
  have hs0 (i j : SpatialIndex) : g x i j = g x j i :=
    Filter.EventuallyEq.eq_of_nhds (hs.mono (fun _ h => h i j))
  have hG (i j : SpatialIndex) : (g x)⁻¹ i j = (g x)⁻¹ j i := inverse_sym (g x) hs0 i j
  have hP (r : Fin 4) (i j : SpatialIndex) : metricPartial g r x i j = metricPartial g r x j i :=
    ActualGaussianHolonomicity.partial_congr (hs.mono (fun _ h => h i j)) r
  refine Fin.cases ?_ (fun i => ?_) a
  · unfold traceConnection traceMetric
    rw [Fin.sum_univ_succ]
    simp only [chartConnection_time_time, chartConnection_spatial_time_spatial, zero_add]
    simp only [metricPartial, extrinsic, spatialFirst, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro k _
    ring
  · have hCancel : (∑ j : SpatialIndex, ∑ l : SpatialIndex,
        (g x)⁻¹ j l * metricPartial g j.succ x i l) =
        ∑ j : SpatialIndex, ∑ l : SpatialIndex,
          (g x)⁻¹ j l * metricPartial g l.succ x j i := by
      conv_rhs => rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro l _
      rw [hG l j, hP j.succ l i]
    unfold traceConnection
    rw [Fin.sum_univ_succ]
    simp only [chartConnection_time_spatial_time, zero_add,
      chartConnection_spatial_spatial_spatial, spatialLowerConnection]
    change (∑ j : SpatialIndex, ∑ l : SpatialIndex, (g x)⁻¹ j l *
      ((metricPartial g j.succ x i l + metricPartial g i.succ x j l -
        metricPartial g l.succ x j i) / 2)) = traceMetric g i.succ x
    have he (j l : SpatialIndex) : (g x)⁻¹ j l *
        ((metricPartial g j.succ x i l + metricPartial g i.succ x j l -
          metricPartial g l.succ x j i) / 2) = (1 / 2 : ℂ) *
        ((g x)⁻¹ j l * metricPartial g j.succ x i l +
          (g x)⁻¹ j l * metricPartial g i.succ x j l -
          (g x)⁻¹ j l * metricPartial g l.succ x j i) := by ring
    simp_rw [he]
    simp only [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    rw [hCancel]
    unfold traceMetric
    ring

private theorem contraction_trace (G H J : SpatialMatrix) (hs : ∀ i j, J i j = J j i) :
    contraction G H J = Matrix.trace ((G * H) * (G * J)) := by
  calc
    _ = ∑ a : SpatialIndex, ∑ b : SpatialIndex, ∑ s : SpatialIndex, ∑ r : SpatialIndex,
        (G a r * H r s * G s b) * J b a := by
      unfold contraction
      apply Finset.sum_congr rfl; intro a _
      apply Finset.sum_congr rfl; intro b _
      rw [Finset.sum_comm]
      simp only [hs a b]
    _ = Matrix.trace (((G * H) * G) * J) := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Finset.sum_mul]
    _ = _ := by rw [Matrix.mul_assoc]

private theorem contraction_comm (G H J : SpatialMatrix)
    (hH : ∀ i j, H i j = H j i) (hJ : ∀ i j, J i j = J j i) :
    contraction G H J = contraction G J H := by
  rw [contraction_trace G H J hJ, contraction_trace G J H hH]
  exact Matrix.trace_mul_comm (G * H) (G * J)

private theorem inverse_derivative (g : SpatialField) (x : Point)
    (hg : ∀ i j, AnalyticAt ℂ (fun y => g y i j) x) (hd : (g x).det ≠ 0)
    (hs : ∀ᶠ y in 𝓝 x, ∀ i j, g y i j = g y j i) (a : Fin 4) (i j : SpatialIndex) :
    chartPartial a (fun y => (g y)⁻¹ i j) x =
      -(∑ r : SpatialIndex, ∑ s : SpatialIndex,
        (g x)⁻¹ i r * metricPartial g a x r s * (g x)⁻¹ s j) := by
  refine Fin.cases ?_ (fun k => ?_) a
  · have h := congrArg (fun A : SpatialMatrix => A i j)
      (ActualGaussianConstraintBridge.timeDerivative_inverse g x hg hd)
    simpa only [ActualGaussianConstraintBridge.timeDerivative, Matrix.neg_apply,
      Matrix.mul_apply, Finset.mul_sum, mul_assoc, metricPartial] using! h
  · exact (actual_conformal_scalar_curvature_reduction g (fun _ => 1) x hg
      analyticAt_const hd one_ne_zero hs).1 k i j

private theorem derivative_traceMetric (g : SpatialField) (x : Point)
    (hg : ∀ i j, AnalyticAt ℂ (fun y => g y i j) x) (hd : (g x).det ≠ 0)
    (hs : ∀ᶠ y in 𝓝 x, ∀ i j, g y i j = g y j i) (a b : Fin 4) :
    chartPartial b (traceMetric g a) x = (1 / 2 : ℂ) *
      (-contraction ((g x)⁻¹) (metricPartial g b x) (metricPartial g a x) +
        ∑ i : SpatialIndex, ∑ j : SpatialIndex,
          (g x)⁻¹ i j * chartPartial b (fun y => metricPartial g a y i j) x) := by
  have hi (i j : SpatialIndex) := AnalyticMatrixInverse.analyticAt_inverse_component g hg hd i j
  have hp (i j : SpatialIndex) : AnalyticAt ℂ (fun y => metricPartial g a y i j) x :=
    analyticAt_chartPartial (hg i j) a
  have h := HasDerivAt.fun_sum (u := Finset.univ) (fun i _ =>
    HasDerivAt.fun_sum (u := Finset.univ) (fun j _ =>
      (ActualGaussianHolonomicity.line_hasDerivAt (hi i j) b).fun_mul
        (ActualGaussianHolonomicity.line_hasDerivAt (hp i j) b)))
  have hSum : chartPartial b
      (fun y => ∑ i : SpatialIndex, ∑ j : SpatialIndex, (g y)⁻¹ i j * metricPartial g a y i j) x =
      ∑ i : SpatialIndex, ∑ j : SpatialIndex,
        (chartPartial b (fun y => (g y)⁻¹ i j) x * metricPartial g a x i j +
          (g x)⁻¹ i j * chartPartial b (fun y => metricPartial g a y i j) x) := by
    simpa only [chartPartial, coordPartial, shift_zero] using! h.deriv
  calc
    _ = (1 / 2 : ℂ) * chartPartial b
        (fun y => ∑ i : SpatialIndex, ∑ j : SpatialIndex,
          (g y)⁻¹ i j * metricPartial g a y i j) x :=
      WaveMetricGeometry.coordPartial_const_mul (1 / 2 : ℂ) _ x (chartIndex b)
    _ = _ := by
      rw [hSum]
      simp_rw [inverse_derivative g x hg hd hs]
      simp only [neg_mul, Finset.sum_mul, Finset.sum_neg_distrib, Finset.sum_add_distrib]
      rfl

private theorem analytic_connection (g : SpatialField) (x : Point)
    (hg : ∀ i j, AnalyticAt ℂ (fun y => g y i j) x) (hd : (g x).det ≠ 0)
    (a b c : Fin 4) : AnalyticAt ℂ (fun y => chartConnection g y a b c) x := by
  refine Fin.cases ?_ (fun i => ?_) a
  · refine Fin.cases ?_ (fun j => ?_) b
    · simp_rw [chartConnection_time_time]; exact analyticAt_const
    · refine Fin.cases ?_ (fun k => ?_) c
      · simp_rw [chartConnection_time_spatial_time]; exact analyticAt_const
      · simp_rw [chartConnection_time_spatial_spatial]; exact analyticAt_raisedK g hg hd k j
  · refine Fin.cases ?_ (fun j => ?_) b
    · refine Fin.cases ?_ (fun k => ?_) c
      · simp_rw [chartConnection_spatial_time_time]; exact analyticAt_const
      · simp_rw [chartConnection_spatial_time_spatial]; exact analyticAt_raisedK g hg hd k i
    · refine Fin.cases ?_ (fun k => ?_) c
      · simp_rw [chartConnection_spatial_spatial_time]; exact analyticAt_extrinsic g hg i j
      · exact analyticAt_spatialConnection g hg hd i j k

private theorem ricci_antisym (g : SpatialField) (x : Point)
    (hg : ∀ i j, AnalyticAt ℂ (fun y => g y i j) x) (hd : (g x).det ≠ 0)
    (hTor : ∀ a b c, chartConnection g x a b c = chartConnection g x b a c)
    (hNear : ∀ᶠ y in 𝓝 x, ∀ a b c, chartConnection g y a b c = chartConnection g y b a c)
    (i j : Fin 4) : coordinateRicci g x i j - coordinateRicci g x j i =
      chartPartial j (traceConnection g i) x - chartPartial i (traceConnection g j) x := by
  let A := fun b c => ∑ a : Fin 4, chartPartial a (fun y => chartConnection g y b c a) x
  let D := fun b c => ∑ a : Fin 4, chartPartial b (fun y => chartConnection g y a c a) x
  let B := fun b c => ∑ a : Fin 4, ∑ n : Fin 4, chartConnection g x a n a * chartConnection g x b c n
  let C := fun b c => ∑ a : Fin 4, ∑ n : Fin 4, chartConnection g x b n a * chartConnection g x a c n
  have he (b c : Fin 4) : coordinateRicci g x b c = A b c - D b c + B b c - C b c := by
    rw [coordinateRicci_eq_trace g x hd]
    simp_rw [chartRaisedCurvature_eq]
    dsimp only [A, D, B, C]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
    ring
  have hA : A i j = A j i := by
    apply Finset.sum_congr rfl; intro a _
    exact ActualGaussianHolonomicity.partial_congr (hNear.mono (fun _ hy => hy i j a)) a
  have hB : B i j = B j i := by dsimp only [B]; simp only [hTor i j]
  have hC : C i j = C j i := by
    dsimp only [C]
    conv_rhs => rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro a _
    apply Finset.sum_congr rfl; intro n _
    rw [hTor j a n, hTor n i a]
    ring
  have hD (b c : Fin 4) : chartPartial b (traceConnection g c) x = D b c := by
    have h := HasDerivAt.fun_sum (u := Finset.univ) (fun a _ =>
      ActualGaussianHolonomicity.line_hasDerivAt (analytic_connection g x hg hd a c a) b)
    simpa only [D, traceConnection, chartPartial, coordPartial] using! h.deriv
  rw [he i j, he j i, hA, hB, hC, hD j i, hD i j]
  ring

/-- The SAME actual mixed Ricci symmetry from the minimal local metric germ.
No independent K,torsion/curl/connection/curvature symmetry witness is input. -/
theorem mixedRicci_symmetric_at (gamma : SpatialField) (x : Point)
    (hgamma : ∀ i j, AnalyticAt ℂ (fun y => gamma y i j) x)
    (hdet : (gamma x).det ≠ 0)
    (hsym : ∀ᶠ y in 𝓝 x, ∀ i j, gamma y i j = gamma y j i) :
    ∀ i : SpatialIndex, coordinateRicci gamma x 0 i.succ = coordinateRicci gamma x i.succ 0 := by
  have hTorNear : ∀ᶠ y in 𝓝 x, ∀ a b c,
      chartConnection gamma y a b c = chartConnection gamma y b a c :=
    hsym.eventually_nhds.mono (fun y hy => torsion gamma y hy)
  have hTrace (a : Fin 4) : traceConnection gamma a =ᶠ[𝓝 x] traceMetric gamma a :=
    hsym.eventually_nhds.mono (fun y hy => trace_connection gamma y hy a)
  have hP (a : Fin 4) (i j : SpatialIndex) :
      metricPartial gamma a x i j = metricPartial gamma a x j i :=
    ActualGaussianHolonomicity.partial_congr (hsym.mono (fun _ h => h i j)) a
  have hMixed (a b : Fin 4) :
      (∑ i : SpatialIndex, ∑ j : SpatialIndex, (gamma x)⁻¹ i j *
        chartPartial b (fun y => metricPartial gamma a y i j) x) =
      ∑ i : SpatialIndex, ∑ j : SpatialIndex, (gamma x)⁻¹ i j *
        chartPartial a (fun y => metricPartial gamma b y i j) x := by
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro j _
    exact congrArg (fun z : ℂ => (gamma x)⁻¹ i j * z)
      (ActualGaussianHolonomicity.partial_commute (hgamma i j) b a)
  have hCurl (a b : Fin 4) : chartPartial b (traceConnection gamma a) x =
      chartPartial a (traceConnection gamma b) x := by
    rw [ActualGaussianHolonomicity.partial_congr (hTrace a) b,
      ActualGaussianHolonomicity.partial_congr (hTrace b) a,
      derivative_traceMetric gamma x hgamma hdet hsym a b,
      derivative_traceMetric gamma x hgamma hdet hsym b a,
      contraction_comm ((gamma x)⁻¹) (metricPartial gamma b x) (metricPartial gamma a x)
        (hP b) (hP a), hMixed a b]
  intro i
  apply sub_eq_zero.mp
  rw [ricci_antisym gamma x hgamma hdet (torsion gamma x hsym) hTorNear 0 i.succ,
    hCurl 0 i.succ, sub_self]

end ProjectiveTwistorEinsteinGerms.ActualGaussianMixedRicciSymmetry


namespace ProjectiveTwistorEinsteinGerms.ActualGaussianCodazziConnection

open FixedTangent PlaneWaves CoordinateFields CKConstraintNormal
open GaussianCoordinateResidual GaussianCoordinateConnection GaussianCoordinateRicci
open GaussianSpatialEvolution
open ActualConstraintPrincipal ActualConstraintJets
open scoped BigOperators Topology Matrix.Norms.Elementwise
open Filter

private theorem spatial_time (g : SpatialField) (x : Point) (i k : SpatialIndex) :
    chartConnection g x i.succ 0 k.succ = raisedK g x k i :=
  chartConnection_spatial_time_spatial g x i k

private theorem partial_tau (g : SpatialField) (x : Point)
    (hg : ∀ i j, AnalyticAt ℂ (fun y => g y i j) x) (hd : (g x).det ≠ 0)
    (a : Fin 4) : chartPartial a (tau g) x =
      ∑ i : SpatialIndex, chartPartial a (fun y => raisedK g y i i) x := by
  have h := HasDerivAt.fun_sum (u := Finset.univ) (fun i _ =>
    ActualGaussianHolonomicity.line_hasDerivAt (analyticAt_raisedK g hg hd i i) a)
  simpa only [tau, chartPartial, coordPartial] using! h.deriv

private theorem time_trace_zero (g : SpatialField) (x : Point) (i : SpatialIndex) :
    chartRaisedCurvature g x 0 i.succ 0 0 = 0 := by
  rw [chartRaisedCurvature_eq, Fin.sum_univ_succ]
  simp [chartConnection_time_time, chartConnection_spatial_time_time,
    chartConnection_time_spatial_time, chartPartial, coordPartial]

private theorem spatial_trace (g : SpatialField) (x : Point) (i k : SpatialIndex) :
    chartRaisedCurvature g x k.succ i.succ 0 k.succ =
      chartPartial k.succ (fun y => raisedK g y k i) x -
        chartPartial i.succ (fun y => raisedK g y k k) x +
          ∑ l : SpatialIndex,
            (spatialConnection g x k l k * raisedK g x l i -
              spatialConnection g x i l k * raisedK g x l k) := by
  rw [chartRaisedCurvature_eq, Fin.sum_univ_succ]
  simp only [spatial_time, chartConnection_spatial_time_time,
    mul_zero, sub_self, zero_add]
  rfl

/-- The same actual Ric_{i0}, before identifying the expression with spatial
covariant divergence of actual K. No symmetry or Einstein hypothesis. -/
theorem ricci_spatial_time_connection_formula (gamma : SpatialField) (x : Point)
    (hgamma : ∀ i j, AnalyticAt ℂ (fun y => gamma y i j) x)
    (hdet : (gamma x).det ≠ 0) (i : SpatialIndex) :
    coordinateRicci gamma x i.succ 0 =
      (∑ k : SpatialIndex, chartPartial k.succ (fun y => raisedK gamma y k i) x) -
        chartPartial i.succ (tau gamma) x +
          ∑ k : SpatialIndex, ∑ l : SpatialIndex,
            (spatialConnection gamma x k l k * raisedK gamma x l i -
              spatialConnection gamma x i l k * raisedK gamma x l k) := by
  rw [coordinateRicci_eq_trace gamma x hdet, Fin.sum_univ_succ,
    time_trace_zero, zero_add]
  simp_rw [spatial_trace]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib,
    partial_tau gamma x hgamma hdet i.succ]

/-- The actual momentum Ric_{0i} has the same expression, using metric-derived
mixed Ricci symmetry rather than an independent curvature witness. -/
theorem momentum_connection_formula (gamma : SpatialField) (x : Point)
    (hgamma : ∀ i j, AnalyticAt ℂ (fun y => gamma y i j) x)
    (hdet : (gamma x).det ≠ 0)
    (hsym : ∀ᶠ y in 𝓝 x, ∀ i j, gamma y i j = gamma y j i) (i : SpatialIndex) :
    momentum gamma x i =
      (∑ k : SpatialIndex, chartPartial k.succ (fun y => raisedK gamma y k i) x) -
        chartPartial i.succ (tau gamma) x +
          ∑ k : SpatialIndex, ∑ l : SpatialIndex,
            (spatialConnection gamma x k l k * raisedK gamma x l i -
              spatialConnection gamma x i l k * raisedK gamma x l k) := by
  exact (ActualGaussianMixedRicciSymmetry.mixedRicci_symmetric_at gamma x
    hgamma hdet hsym i).trans
      (ricci_spatial_time_connection_formula gamma x hgamma hdet i)

/-- Explicitly lower the free index of the original raised momentum residual.
This finite inverse-pair identity also applies to independent initial K. -/
theorem lower_raised_momentum (gamma K : SpatialField) (T : Point → ℂ)
    (x : Point) (hdet : (gamma x).det ≠ 0) (i : SpatialIndex) :
    (∑ j : SpatialIndex, gamma x i j *
      (raisedDivTensor gamma K x j -
        ∑ a : SpatialIndex, (gamma x)⁻¹ j a * spatialPartial a T x)) =
      (∑ b : SpatialIndex, ∑ c : SpatialIndex,
        (gamma x)⁻¹ b c * covariantTwo gamma K x b c i) - spatialPartial i T x := by
  let D : SpatialVector := fun a => ∑ b : SpatialIndex, ∑ c : SpatialIndex,
    (gamma x)⁻¹ b c * covariantTwo gamma K x b c a
  let grad : SpatialVector := fun a => spatialPartial a T x
  have hD : raisedDivTensor gamma K x = ((gamma x)⁻¹).mulVec D := by
    funext j
    simp only [raisedDivTensor, Matrix.mulVec, dotProduct, D, Finset.mul_sum, mul_assoc]
  have hPair : gamma x * (gamma x)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv (gamma x) (isUnit_iff_ne_zero.mpr hdet)
  have hA : (gamma x).mulVec (raisedDivTensor gamma K x) = D := by
    rw [hD, Matrix.mulVec_mulVec, hPair, Matrix.one_mulVec]
  have hB : (gamma x).mulVec (((gamma x)⁻¹).mulVec grad) = grad := by
    rw [Matrix.mulVec_mulVec, hPair, Matrix.one_mulVec]
  change ((gamma x).mulVec
    (raisedDivTensor gamma K x - ((gamma x)⁻¹).mulVec grad)) i = D i - grad i
  rw [Matrix.mulVec_sub, hA, hB]
  rfl

/-- Vanishing of raised and lowered momentum are equivalent for the SAME
ordinary nondegenerate metric;no symmetry or differential witness is input. -/
theorem raised_momentum_zero_iff_lowered (gamma K : SpatialField) (T : Point → ℂ)
    (x : Point) (hdet : (gamma x).det ≠ 0) :
    (∀ j : SpatialIndex, raisedDivTensor gamma K x j -
      (∑ a : SpatialIndex, (gamma x)⁻¹ j a * spatialPartial a T x) = 0) ↔
    (∀ i : SpatialIndex,
      (∑ b : SpatialIndex, ∑ c : SpatialIndex,
        (gamma x)⁻¹ b c * covariantTwo gamma K x b c i) - spatialPartial i T x = 0) := by
  constructor
  · intro hz i
    rw [← lower_raised_momentum gamma K T x hdet i]
    simp only [hz, mul_zero, Finset.sum_const_zero]
  · intro hz
    let R : SpatialVector := fun j => raisedDivTensor gamma K x j -
      ∑ a : SpatialIndex, (gamma x)⁻¹ j a * spatialPartial a T x
    have hL : (gamma x).mulVec R = 0 := by
      funext i
      change (∑ j : SpatialIndex, gamma x i j * R j) = 0
      exact (lower_raised_momentum gamma K T x hdet i).trans (hz i)
    have hR := congrArg (fun z : SpatialVector => ((gamma x)⁻¹).mulVec z) hL
    rw [Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul (gamma x) (isUnit_iff_ne_zero.mpr hdet),
      Matrix.one_mulVec, Matrix.mulVec_zero] at hR
    intro i
    exact congrFun hR i

end ProjectiveTwistorEinsteinGerms.ActualGaussianCodazziConnection


namespace ProjectiveTwistorEinsteinGerms.ActualGaussianInitialPlaneConstraints

open FixedTangent PlaneWaves CoordinateFields CKConstraintNormal
open GaussianCoordinateResidual GaussianCoordinateConnection GaussianCoordinateRicci
open GaussianSpatialEvolution ActualConstraintPrincipal ActualConstraintJets
open ActualScalarConstraintNormal
open scoped BigOperators Topology
open Filter

def traceTensor (gamma T : SpatialField) (x : Point) : ℂ :=
  ∑ i : SpatialIndex, ∑ j : SpatialIndex, (gamma x)⁻¹ i j * T x i j

def raisedMomentum (gamma T : SpatialField) (x : Point) : SpatialVector := fun i =>
  raisedDivTensor gamma T x i -
    (∑ a : SpatialIndex, (gamma x)⁻¹ i a * spatialPartial a (traceTensor gamma T) x)

private theorem shift_time_unchanged (x : Point) (a : SpatialIndex) (z : ℂ) :
    shift x (chartIndex a.succ) z (chartIndex 0) = x (chartIndex 0) := by
  have hn : chartIndex 0 ≠ chartIndex a.succ := by
    intro h
    exact Fin.succ_ne_zero a (chartIndex.injective h).symm
  simp only [shift, ite_eq_right hn, add_zero]

private theorem plane_partial_congr {f g : Point → ℂ} {x : Point}
    (hx : x (chartIndex 0) = 0)
    (h : ∀ᶠ y in 𝓝 x, y (chartIndex 0) = 0 → f y = g y)
    (a : SpatialIndex) : spatialPartial a f x = spatialPartial a g x := by
  have ht : Tendsto (shift x (chartIndex a.succ)) (𝓝 (0 : ℂ)) (𝓝 x) := by
    simpa only [shift_zero] using
      ((continuous_shift x (chartIndex a.succ)).continuousAt (x := (0 : ℂ))).tendsto
  have he : (fun z : ℂ => f (shift x (chartIndex a.succ) z)) =ᶠ[𝓝 0]
      (fun z => g (shift x (chartIndex a.succ) z)) := by
    filter_upwards [ht.eventually h] with z hz
    exact hz ((shift_time_unchanged x a z).trans hx)
  exact he.deriv_eq

private theorem plane_partial_germ {f g : Point → ℂ} {x : Point}
    (h : ∀ᶠ y in 𝓝 x, y (chartIndex 0) = 0 → f y = g y)
    (a : SpatialIndex) :
    ∀ᶠ y in 𝓝 x, y (chartIndex 0) = 0 → spatialPartial a f y = spatialPartial a g y := by
  filter_upwards [h.eventually_nhds] with y hy
  intro hy0
  exact plane_partial_congr hy0 hy a

/-- Actual first and second spatial jets are fixed by the local whole
Gaussian-time-zero profile. No time derivative equality is asserted. -/
theorem spatial_jets_of_plane_eq {gamma G0 : SpatialField} {x : Point}
    (hx : x (chartIndex 0) = 0)
    (h : ∀ᶠ y in 𝓝 x, y (chartIndex 0) = 0 → gamma y = G0 y) :
    gamma x = G0 x ∧
    (∀ a i j, spatialPartial a (fun y => gamma y i j) x =
      spatialPartial a (fun y => G0 y i j) x) ∧
    (∀ a b i j, spatialPartial a (spatialPartial b (fun y => gamma y i j)) x =
      spatialPartial a (spatialPartial b (fun y => G0 y i j)) x) := by
  have hc (i j : SpatialIndex) : ∀ᶠ y in 𝓝 x, y (chartIndex 0) = 0 →
      gamma y i j = G0 y i j :=
    h.mono (fun y hy hy0 => congrArg (fun M : SpatialMatrix => M i j) (hy hy0))
  refine ⟨h.self_of_nhds hx, ?_, ?_⟩
  · intro a i j
    exact plane_partial_congr hx (hc i j) a
  · intro a b i j
    exact plane_partial_congr hx (plane_partial_germ (hc i j) b) a

private theorem connection_plane_germ {gamma eta : SpatialField} {x : Point}
    (h : ∀ᶠ y in 𝓝 x, y (chartIndex 0) = 0 → gamma y = eta y) :
    ∀ᶠ y in 𝓝 x, y (chartIndex 0) = 0 → ∀ i j k,
      spatialConnection gamma y i j k = spatialConnection eta y i j k := by
  filter_upwards [h.eventually_nhds] with y hy
  intro hy0
  have hv : gamma y = eta y := hy.self_of_nhds hy0
  have hd (a i j : SpatialIndex) : spatialPartial a (fun z => gamma z i j) y =
      spatialPartial a (fun z => eta z i j) y :=
    plane_partial_congr hy0
      (hy.mono (fun z hz hz0 => congrArg (fun M : SpatialMatrix => M i j) (hz hz0))) a
  have hl (i j k : SpatialIndex) :
      spatialLowerConnection gamma y i j k = spatialLowerConnection eta y i j k := by
    change (spatialPartial i (fun z => gamma z j k) y +
      spatialPartial j (fun z => gamma z i k) y -
      spatialPartial k (fun z => gamma z i j) y) / 2 = _
    change _ = (spatialPartial i (fun z => eta z j k) y +
      spatialPartial j (fun z => eta z i k) y -
      spatialPartial k (fun z => eta z i j) y) / 2
    rw [hd, hd, hd]
  intro i j k
  rw [spatialConnection_formula, spatialConnection_formula]
  simp only [hv, hl]

private theorem spatial_ricci_plane_congr {gamma eta : SpatialField} {x : Point}
    (hx : x (chartIndex 0) = 0)
    (h : ∀ᶠ y in 𝓝 x, y (chartIndex 0) = 0 → gamma y = eta y) :
    spatialRic gamma x = spatialRic eta x := by
  have hc := connection_plane_germ h
  have hc0 (i j k : SpatialIndex) :
      spatialConnection gamma x i j k = spatialConnection eta x i j k :=
    hc.self_of_nhds hx i j k
  have hd (a i j k : SpatialIndex) :
      chartPartial a.succ (fun y => spatialConnection gamma y i j k) x =
        chartPartial a.succ (fun y => spatialConnection eta y i j k) x :=
    plane_partial_congr hx (hc.mono (fun y hy hy0 => hy hy0 i j k)) a
  funext i j
  unfold spatialRic
  apply Finset.sum_congr rfl
  intro a _
  unfold spatialRaisedCurvature
  rw [hd, hd]
  simp only [hc0]

private theorem trace_plane_germ {gamma eta T S : SpatialField} {x : Point}
    (hg : ∀ᶠ y in 𝓝 x, y (chartIndex 0) = 0 → gamma y = eta y)
    (hT : ∀ᶠ y in 𝓝 x, y (chartIndex 0) = 0 → T y = S y) :
    ∀ᶠ y in 𝓝 x, y (chartIndex 0) = 0 → traceTensor gamma T y = traceTensor eta S y := by
  filter_upwards [hg, hT] with y hy ht
  intro hy0
  simp only [traceTensor, hy hy0, ht hy0]

private theorem covariant_two_plane_congr {gamma eta T S : SpatialField} {x : Point}
    (hx : x (chartIndex 0) = 0)
    (hg : ∀ᶠ y in 𝓝 x, y (chartIndex 0) = 0 → gamma y = eta y)
    (hT : ∀ᶠ y in 𝓝 x, y (chartIndex 0) = 0 → T y = S y)
    (b c a : SpatialIndex) : covariantTwo gamma T x b c a = covariantTwo eta S x b c a := by
  have hc (i j k : SpatialIndex) : connection3 gamma x i j k = connection3 eta x i j k :=
    (connection_plane_germ hg).self_of_nhds hx i j k
  have hd : spatialPartial b (fun y => T y c a) x = spatialPartial b (fun y => S y c a) x :=
    plane_partial_congr hx
      (hT.mono (fun y hy hy0 => congrArg (fun M : SpatialMatrix => M c a) (hy hy0))) b
  simp only [covariantTwo, hd, hc, hT.self_of_nhds hx]

private theorem raised_momentum_plane_congr {gamma eta T S : SpatialField} {x : Point}
    (hx : x (chartIndex 0) = 0)
    (hg : ∀ᶠ y in 𝓝 x, y (chartIndex 0) = 0 → gamma y = eta y)
    (hT : ∀ᶠ y in 𝓝 x, y (chartIndex 0) = 0 → T y = S y) :
    raisedMomentum gamma T x = raisedMomentum eta S x := by
  have hd (a : SpatialIndex) : spatialPartial a (traceTensor gamma T) x =
      spatialPartial a (traceTensor eta S) x :=
    plane_partial_congr hx (trace_plane_germ hg hT) a
  have hc (b c a : SpatialIndex) : covariantTwo gamma T x b c a = covariantTwo eta S x b c a :=
    covariant_two_plane_congr hx hg hT b c a
  funext i
  simp only [raisedMomentum, raisedDivTensor, hg.self_of_nhds hx, hd, hc]

/-- The actual spatial scalar,trace,norm square and raised momentum have
the SAME initial values. The K here is actual extrinsic gamma throughout. -/
theorem actual_initial_constraint_values (gamma G0 K0 : SpatialField) (x : Point)
    (hx : x (chartIndex 0) = 0)
    (hProfile : ∀ᶠ y in 𝓝 x, y (chartIndex 0) = 0 →
      gamma y = G0 y ∧ extrinsic gamma y = K0 y) :
    spatialScalar gamma x = spatialScalar G0 x ∧
    tau gamma x = traceTensor G0 K0 x ∧
    bilinearNormSq gamma x = bilinearSquare G0 x (K0 x) ∧
    raisedMomentum gamma (extrinsic gamma) x = raisedMomentum G0 K0 x := by
  have hg := hProfile.mono (fun y hy hy0 => (hy hy0).1)
  have hK := hProfile.mono (fun y hy hy0 => (hy hy0).2)
  have hRic := spatial_ricci_plane_congr hx hg
  have hTrace := (trace_plane_germ hg hK).self_of_nhds hx
  refine ⟨?_, ?_, ?_, raised_momentum_plane_congr hx hg hK⟩
  · simp only [spatialScalar, hg.self_of_nhds hx, hRic]
  · change traceTensor gamma (extrinsic gamma) x = traceTensor G0 K0 x
    exact hTrace
  · simp only [bilinearNormSq, bilinearSquare, hg.self_of_nhds hx, hK.self_of_nhds hx]

/-- Initial scalar and full raised momentum constraints transfer to actual
H00 and actual raised momentum. Ricci(0,i)=0 still needs actual Codazzi;
it is deliberately NOT inferred from a raised free-index expression. -/
theorem initial_hamiltonian_and_raised_momentum_zero
    (gamma G0 K0 : SpatialField) (Lambda : ℂ) (x : Point)
    (hx : x (chartIndex 0) = 0)
    (hgamma : ∀ i j, AnalyticAt ℂ (fun y => gamma y i j) x)
    (hdet : (gamma x).det ≠ 0)
    (hSym : ∀ᶠ y in 𝓝 x, ∀ i j, gamma y i j = gamma y j i)
    (hProfile : ∀ᶠ y in 𝓝 x, y (chartIndex 0) = 0 →
      gamma y = G0 y ∧ extrinsic gamma y = K0 y)
    (hSpatial : ∀ i j, coordinateRicci gamma x i.succ j.succ = Lambda * gamma x i j)
    (hScalar : spatialScalar G0 x + (traceTensor G0 K0 x) ^ 2 -
      bilinearSquare G0 x (K0 x) - 2 * Lambda = 0)
    (hMomentum : raisedMomentum G0 K0 x = 0) :
    hamiltonian gamma Lambda x = 0 ∧ raisedMomentum gamma (extrinsic gamma) x = 0 := by
  obtain ⟨hR, hT, hN, hM⟩ := actual_initial_constraint_values gamma G0 K0 x hx hProfile
  have hC : spatialScalar gamma x + (tau gamma x) ^ 2 - bilinearNormSq gamma x - 2 * Lambda = 0 := by
    rw [hR, hT, hN]
    exact hScalar
  have hGauss := (ActualGaussianConstraintBridge.actual_constraint_identity
    gamma Lambda x hSym hgamma hdet).2 (fun i j => sub_eq_zero.mpr (hSpatial i j))
  change spatialScalar gamma x + (tau gamma x) ^ 2 - bilinearNormSq gamma x - 2 * Lambda =
    hamiltonian gamma Lambda x at hGauss
  exact ⟨hGauss.symm.trans hC, hM.trans hMomentum⟩

end ProjectiveTwistorEinsteinGerms.ActualGaussianInitialPlaneConstraints


namespace ProjectiveTwistorEinsteinGerms.ActualGaussianContractedBianchi

open FixedTangent PlaneWaves CoordinateFields CoordinateCurvature CKConstraintNormal
open GaussianCoordinateResidual GaussianCoordinateConnection
open scoped BigOperators Topology Matrix.Norms.Elementwise
open Filter

private def matrixPartial (a : Fin 4) (A : Point → Matrix (Fin 4) (Fin 4) ℂ)
    (x : Point) : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of (fun b c => chartPartial a (fun y => A y b c) x)

private def connectionMatrix (gamma : SpatialField) (x : Point) (a : Fin 4) :
    Matrix (Fin 4) (Fin 4) ℂ := Matrix.of (fun b c => chartConnection gamma x a c b)

private theorem block_sym (M : SpatialMatrix) (hs : ∀ i j, M i j = M j i)
    (a b : Fin 4) : blockMetric M a b = blockMetric M b a := by
  refine Fin.cases ?_ (fun i => ?_) a
  · exact Fin.cases rfl (fun _ => rfl) b
  · exact Fin.cases rfl (fun j => hs i j) b

private theorem first_sym (gamma : SpatialField) (x : Point)
    (hs : ∀ᶠ y in 𝓝 x, ∀ i j, gamma y i j = gamma y j i) (a b c : Fin 4) :
    firstChart gamma x a b c = firstChart gamma x a c b := by
  rw [firstChart_eq, firstChart_eq]
  exact ActualGaussianHolonomicity.partial_congr
    (hs.mono (fun y hy => block_sym (gamma y) hy b c)) a

private theorem lowered_connection (gamma : SpatialField) (x : Point)
    (hd : (gamma x).det ≠ 0) (a b c : Fin 4) :
    (∑ m : Fin 4, blockMetric (gamma x) c m * chartConnection gamma x a b m) =
      lowerChart gamma x a b c := by
  calc
    _ = ∑ m : Index, metric gamma x (chartIndex c) m *
        connection (metric gamma) (inverse gamma) x (chartIndex a) (chartIndex b) m := by
      simpa only [GaussianCoordinateResidual.metric, chartConnection, Equiv.symm_apply_apply] using
        chartIndex.sum_comp (fun m : Index => metric gamma x (chartIndex c) m *
          connection (metric gamma) (inverse gamma) x (chartIndex a) (chartIndex b) m)
    _ = _ := CoordinateFields.lower_connection (metric gamma) (inverse gamma) x
      (metric_inverse gamma x hd).1 (chartIndex a) (chartIndex b) (chartIndex c)

/-- Actual full four-direction torsion from ONLY nearby metric symmetry. -/
theorem actual_torsion_free (gamma : SpatialField) (x : Point)
    (hsym : ∀ᶠ y in 𝓝 x, ∀ i j, gamma y i j = gamma y j i) (a b c : Fin 4) :
    chartConnection gamma x a b c = chartConnection gamma x b a c := by
  simp only [chartConnection_eq_sum, lowerChart_eq]
  apply Finset.sum_congr rfl
  intro n _
  rw [first_sym gamma x hsym n a b]
  ring

/-- The SAME Gaussian LC preserves the SAME actual metric in all directions.
Gaussian time0 is included;near symmetry is not strengthened to global. -/
theorem actual_metric_compatible (gamma : SpatialField) (x : Point)
    (hdet : (gamma x).det ≠ 0)
    (hsym : ∀ᶠ y in 𝓝 x, ∀ i j, gamma y i j = gamma y j i) (a b c : Fin 4) :
    chartPartial a (fun y => blockMetric (gamma y) b c) x =
      (∑ m : Fin 4, chartConnection gamma x a b m * blockMetric (gamma x) m c) +
        (∑ m : Fin 4, blockMetric (gamma x) b m * chartConnection gamma x a c m) := by
  have hs0 : ∀ i j, gamma x i j = gamma x j i := hsym.self_of_nhds
  calc
    _ = firstChart gamma x a b c := (firstChart_eq gamma x a b c).symm
    _ = lowerChart gamma x a b c + lowerChart gamma x a c b := by
      rw [lowerChart_eq, lowerChart_eq, first_sym gamma x hsym a c b]
      ring
    _ = (∑ m : Fin 4, blockMetric (gamma x) c m * chartConnection gamma x a b m) +
        (∑ m : Fin 4, blockMetric (gamma x) b m * chartConnection gamma x a c m) := by
      rw [lowered_connection gamma x hdet, lowered_connection gamma x hdet]
    _ = _ := by
      congr 1
      apply Finset.sum_congr rfl
      intro m _
      rw [block_sym (gamma x) hs0 c m]
      ring

private theorem analytic_block (A : SpatialField) (x : Point)
    (hA : ∀ i j, AnalyticAt ℂ (fun y => A y i j) x) (b c : Fin 4) :
    AnalyticAt ℂ (fun y => blockMetric (A y) b c) x := by
  refine Fin.cases ?_ (fun i => ?_) b
  · exact Fin.cases analyticAt_const (fun _ => analyticAt_const) c
  · exact Fin.cases analyticAt_const (fun j => hA i j) c

private theorem partial_product (A B : Point → Matrix (Fin 4) (Fin 4) ℂ)
    (x : Point) (a : Fin 4)
    (hA : ∀ i j, AnalyticAt ℂ (fun y => A y i j) x)
    (hB : ∀ i j, AnalyticAt ℂ (fun y => B y i j) x) :
    matrixPartial a (fun y => A y * B y) x = matrixPartial a A x * B x + A x * matrixPartial a B x := by
  ext i j
  have h := HasDerivAt.fun_sum (u := Finset.univ) (fun k _ =>
    (ActualGaussianHolonomicity.line_hasDerivAt (hA i k) a).fun_mul
      (ActualGaussianHolonomicity.line_hasDerivAt (hB k j) a))
  simpa only [matrixPartial, Matrix.of_apply, Matrix.mul_apply, Matrix.add_apply,
    chartPartial, coordPartial, shift_zero, Finset.sum_add_distrib] using! h.deriv

private theorem partial_congr {A B : Point → Matrix (Fin 4) (Fin 4) ℂ} {x : Point}
    (he : A =ᶠ[𝓝 x] B) (a : Fin 4) : matrixPartial a A x = matrixPartial a B x := by
  ext b c
  exact ActualGaussianHolonomicity.partial_congr
    (he.mono (fun _ h => congrArg (fun M => M b c) h)) a

private theorem partial_metric_matrix (gamma : SpatialField) (x : Point)
    (hd : (gamma x).det ≠ 0)
    (hs : ∀ᶠ y in 𝓝 x, ∀ i j, gamma y i j = gamma y j i) (a : Fin 4) :
    matrixPartial a (fun y => blockMetric (gamma y)) x =
      (connectionMatrix gamma x a).transpose * blockMetric (gamma x) +
        blockMetric (gamma x) * connectionMatrix gamma x a := by
  ext b c
  exact actual_metric_compatible gamma x hd hs a b c

private theorem partial_inverse_matrix (gamma : SpatialField) (x : Point)
    (hg : ∀ i j, AnalyticAt ℂ (fun y => gamma y i j) x) (hd : (gamma x).det ≠ 0)
    (hs : ∀ᶠ y in 𝓝 x, ∀ i j, gamma y i j = gamma y j i) (a : Fin 4) :
    matrixPartial a (fun y => blockMetric ((gamma y)⁻¹)) x =
      -(connectionMatrix gamma x a * blockMetric ((gamma x)⁻¹)) -
        blockMetric ((gamma x)⁻¹) * (connectionMatrix gamma x a).transpose := by
  let G : Point → Matrix (Fin 4) (Fin 4) ℂ := fun y => blockMetric (gamma y)
  let I : Point → Matrix (Fin 4) (Fin 4) ℂ := fun y => blockMetric ((gamma y)⁻¹)
  let B : Matrix (Fin 4) (Fin 4) ℂ := connectionMatrix gamma x a
  have hGI : G x * I x = 1 := blockMetric_mul_one _ _
    (Matrix.mul_nonsing_inv (gamma x) (isUnit_iff_ne_zero.mpr hd))
  have hIG : I x * G x = 1 := blockMetric_mul_one _ _
    (Matrix.nonsing_inv_mul (gamma x) (isUnit_iff_ne_zero.mpr hd))
  have hNear : (fun y => I y * G y) =ᶠ[𝓝 x] (fun _ => 1) := by
    filter_upwards [(AnalyticMatrixInverse.analyticAt_det gamma hg).continuousAt.eventually_ne hd]
      with y hy
    exact blockMetric_mul_one _ _ (Matrix.nonsing_inv_mul (gamma y) (isUnit_iff_ne_zero.mpr hy))
  have hG (i j : Fin 4) : AnalyticAt ℂ (fun y => G y i j) x := analytic_block gamma x hg i j
  have hI (i j : Fin 4) : AnalyticAt ℂ (fun y => I y i j) x :=
    analytic_block (fun y => (gamma y)⁻¹) x
      (AnalyticMatrixInverse.analyticAt_inverse_component gamma hg hd) i j
  have hZero : matrixPartial a (fun y => I y * G y) x = 0 := by
    rw [partial_congr hNear a]
    ext i j
    simp [matrixPartial, chartPartial, coordPartial]
  have hProduct := partial_product I G x a hI hG
  rw [hZero] at hProduct
  have hRight := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℂ => M * I x) hProduct.symm
  have hz : matrixPartial a I x + I x * matrixPartial a G x * I x = 0 := by
    simpa only [Matrix.add_mul, Matrix.zero_mul, Matrix.mul_assoc, hGI, Matrix.mul_one] using hRight
  have hTerm : I x * matrixPartial a G x * I x = B * I x + I x * B.transpose := by
    rw [partial_metric_matrix gamma x hd hs a]
    change I x * (B.transpose * G x + G x * B) * I x = _
    calc
      _ = (I x * B.transpose) * (G x * I x) + (I x * G x) * (B * I x) := by
        simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
      _ = I x * B.transpose + B * I x := by rw [hGI, hIG, Matrix.mul_one, Matrix.one_mul]
      _ = _ := add_comm _ _
  rw [hTerm] at hz
  ext i j
  have hij := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℂ => M i j) hz
  change matrixPartial a I x i j + ((B * I x) i j + (I x * B.transpose) i j) = 0 at hij
  change matrixPartial a I x i j = -(B * I x) i j - (I x * B.transpose) i j
  linear_combination hij

/-- Actual inverse compatibility in ALL four Gaussian directions/slots. -/
theorem actual_full_inverse_metric_compatible (gamma : SpatialField) (x : Point)
    (hgamma : ∀ i j, AnalyticAt ℂ (fun y => gamma y i j) x) (hdet : (gamma x).det ≠ 0)
    (hsym : ∀ᶠ y in 𝓝 x, ∀ i j, gamma y i j = gamma y j i)
    (a b c : Fin 4) :
    chartPartial a (fun y => blockMetric ((gamma y)⁻¹) b c) x =
      -(∑ m : Fin 4, chartConnection gamma x a m b * blockMetric ((gamma x)⁻¹) m c) -
        (∑ m : Fin 4, chartConnection gamma x a m c * blockMetric ((gamma x)⁻¹) b m) := by
  have h := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℂ => M b c)
    (partial_inverse_matrix gamma x hgamma hdet hsym a)
  simpa only [matrixPartial, connectionMatrix, Matrix.of_apply, Matrix.mul_apply,
    Matrix.transpose_apply, Matrix.neg_apply, Matrix.sub_apply, mul_comm] using h

/-- Spatial upper slots,including their ACTUAL time/spatial derivatives.
For a=k.succ this is precisely the ordinary spatial inverse compatibility. -/
theorem actual_inverse_metric_compatible (gamma : SpatialField) (x : Point)
    (hgamma : ∀ i j, AnalyticAt ℂ (fun y => gamma y i j) x) (hdet : (gamma x).det ≠ 0)
    (hsym : ∀ᶠ y in 𝓝 x, ∀ i j, gamma y i j = gamma y j i)
    (a : Fin 4) (i j : SpatialIndex) :
    chartPartial a (fun y => (gamma y)⁻¹ i j) x =
      -(∑ r : SpatialIndex, chartConnection gamma x a r.succ i.succ * (gamma x)⁻¹ r j) -
        (∑ r : SpatialIndex, chartConnection gamma x a r.succ j.succ * (gamma x)⁻¹ i r) := by
  have h := actual_full_inverse_metric_compatible gamma x hgamma hdet hsym a i.succ j.succ
  simpa only [Fin.sum_univ_succ, blockMetric_spatial_spatial, blockMetric_time_spatial,
    blockMetric_spatial_time, mul_zero, zero_mul, zero_add] using h

/-- Actual lower-two-slot covariant derivative,with BOTH negative insertions. -/
def covariantTensorDerivative (gamma : SpatialField)
    (E : Point → Matrix (Fin 4) (Fin 4) ℂ) (a : Fin 4) (x : Point) :
    Matrix (Fin 4) (Fin 4) ℂ := Matrix.of (fun b c =>
  chartPartial a (fun y => E y b c) x -
    (∑ m : Fin 4, chartConnection gamma x a b m * E x m c) -
    (∑ m : Fin 4, chartConnection gamma x a c m * E x b m))

def metricContraction (gamma : SpatialField)
    (E : Point → Matrix (Fin 4) (Fin 4) ℂ) (x : Point) : ℂ :=
  ∑ b : Fin 4, ∑ c : Fin 4, blockMetric ((gamma x)⁻¹) b c * E x b c

private theorem sum_swap_first_third (F : Fin 4 → Fin 4 → Fin 4 → ℂ) :
    (∑ b, ∑ c, ∑ m, F b c m) = ∑ m, ∑ c, ∑ b, F b c m := by
  calc
    _ = ∑ b, ∑ m, ∑ c, F b c m := by
      apply Finset.sum_congr rfl; intro b _; exact Finset.sum_comm
    _ = ∑ m, ∑ b, ∑ c, F b c m := Finset.sum_comm
    _ = _ := by apply Finset.sum_congr rfl; intro m _; exact Finset.sum_comm

/-- ACTUAL metric contraction commutes with actual covariant differentiation.
Compatibility is derived above from gamma,not supplied as an input. -/
theorem actual_contraction_derivative (gamma : SpatialField) (x : Point)
    (hgamma : ∀ i j, AnalyticAt ℂ (fun y => gamma y i j) x) (hdet : (gamma x).det ≠ 0)
    (hsym : ∀ᶠ y in 𝓝 x, ∀ i j, gamma y i j = gamma y j i)
    (E : Point → Matrix (Fin 4) (Fin 4) ℂ)
    (hE : ∀ b c, AnalyticAt ℂ (fun y => E y b c) x) (a : Fin 4) :
    chartPartial a (metricContraction gamma E) x =
      metricContraction gamma (covariantTensorDerivative gamma E a) x := by
  let I : Matrix (Fin 4) (Fin 4) ℂ := blockMetric ((gamma x)⁻¹)
  have hI (b c : Fin 4) : AnalyticAt ℂ (fun y => blockMetric ((gamma y)⁻¹) b c) x :=
    analytic_block (fun y => (gamma y)⁻¹) x
      (AnalyticMatrixInverse.analyticAt_inverse_component gamma hgamma hdet) b c
  have h := HasDerivAt.fun_sum (u := Finset.univ) (fun b _ =>
    HasDerivAt.fun_sum (u := Finset.univ) (fun c _ =>
      (ActualGaussianHolonomicity.line_hasDerivAt (hI b c) a).fun_mul
        (ActualGaussianHolonomicity.line_hasDerivAt (hE b c) a)))
  have hD : chartPartial a (metricContraction gamma E) x =
      ∑ b : Fin 4, ∑ c : Fin 4,
        (chartPartial a (fun y => blockMetric ((gamma y)⁻¹) b c) x * E x b c +
          I b c * chartPartial a (fun y => E y b c) x) := by
    simpa only [metricContraction, I, chartPartial, coordPartial, shift_zero] using! h.deriv
  have hFirst : (∑ b : Fin 4, ∑ c : Fin 4, ∑ m : Fin 4,
      (chartConnection gamma x a m b * I m c) * E x b c) =
      ∑ b : Fin 4, ∑ c : Fin 4, I b c *
        (∑ m : Fin 4, chartConnection gamma x a b m * E x m c) := by
    rw [sum_swap_first_third]
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro b _
    apply Finset.sum_congr rfl; intro c _
    apply Finset.sum_congr rfl; intro m _
    ring
  have hSecond : (∑ b : Fin 4, ∑ c : Fin 4, ∑ m : Fin 4,
      (chartConnection gamma x a m c * I b m) * E x b c) =
      ∑ b : Fin 4, ∑ c : Fin 4, I b c *
        (∑ m : Fin 4, chartConnection gamma x a c m * E x b m) := by
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro b _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro c _
    apply Finset.sum_congr rfl; intro m _
    ring
  calc
    _ = -(∑ b : Fin 4, ∑ c : Fin 4, ∑ m : Fin 4,
          (chartConnection gamma x a m b * I m c) * E x b c) -
        (∑ b : Fin 4, ∑ c : Fin 4, ∑ m : Fin 4,
          (chartConnection gamma x a m c * I b m) * E x b c) +
        (∑ b : Fin 4, ∑ c : Fin 4, I b c * chartPartial a (fun y => E y b c) x) := by
      rw [hD]
      simp_rw [actual_full_inverse_metric_compatible gamma x hgamma hdet hsym a]
      simp only [sub_mul, neg_mul, Finset.sum_mul, Finset.sum_sub_distrib,
        Finset.sum_neg_distrib, Finset.sum_add_distrib, I]
    _ = _ := by
      rw [hFirst, hSecond]
      simp only [metricContraction, covariantTensorDerivative, Matrix.of_apply,
        mul_sub, Finset.sum_sub_distrib, I]
      ring

end ProjectiveTwistorEinsteinGerms.ActualGaussianContractedBianchi


namespace ProjectiveTwistorEinsteinGerms.ActualGaussianCodazzi

open FixedTangent PlaneWaves CoordinateFields CKConstraintNormal
open GaussianCoordinateResidual GaussianCoordinateConnection GaussianCoordinateRicci
open GaussianSpatialEvolution ActualConstraintPrincipal ActualConstraintJets
open ActualScalarConstraintNormal ActualGaussianInitialPlaneConstraints
open scoped BigOperators Topology
open Filter

private theorem finite_codazzi (G K : SpatialMatrix)
    (C D : SpatialIndex → SpatialIndex → SpatialIndex → ℂ)
    (hK : ∀ i j, K i j = K j i)
    (hC : ∀ a b c, C a b c = C b a c)
    (hD : ∀ a i j, D a i j = D a j i) (i : SpatialIndex) :
    (∑ k : SpatialIndex, ∑ j : SpatialIndex,
      (((-(∑ r : SpatialIndex, C k r k * G r j) -
          (∑ r : SpatialIndex, C k r j * G k r)) * K i j) + G k j * D k i j)) +
      (∑ k : SpatialIndex, ∑ l : SpatialIndex,
        (C k l k * (∑ j : SpatialIndex, G l j * K i j) -
          C i l k * (∑ j : SpatialIndex, G l j * K k j))) =
      ∑ b : SpatialIndex, ∑ c : SpatialIndex,
        G b c * (D b c i - (∑ r : SpatialIndex, C b c r * K r i) -
          (∑ r : SpatialIndex, C b i r * K c r)) := by
  let A : ℂ := ∑ k : SpatialIndex, ∑ j : SpatialIndex, ∑ r : SpatialIndex,
    C k r k * G r j * K i j
  let B : ℂ := ∑ k : SpatialIndex, ∑ j : SpatialIndex, ∑ r : SpatialIndex,
    C k r j * G k r * K i j
  let T : ℂ := ∑ k : SpatialIndex, ∑ l : SpatialIndex, ∑ j : SpatialIndex,
    C k l k * G l j * K i j
  let N : ℂ := ∑ k : SpatialIndex, ∑ l : SpatialIndex, ∑ j : SpatialIndex,
    C i l k * G l j * K k j
  let D0 : ℂ := ∑ b : SpatialIndex, ∑ c : SpatialIndex, G b c * D b i c
  let D1 : ℂ := ∑ b : SpatialIndex, ∑ c : SpatialIndex, G b c * D b c i
  let B1 : ℂ := ∑ b : SpatialIndex, ∑ c : SpatialIndex, ∑ r : SpatialIndex,
    G b c * C b c r * K r i
  let N1 : ℂ := ∑ b : SpatialIndex, ∑ c : SpatialIndex, ∑ r : SpatialIndex,
    G b c * C b i r * K c r
  have hT : T = A := by
    dsimp only [T, A]
    apply Finset.sum_congr rfl
    intro k _
    exact Finset.sum_comm
  have hB : B = B1 := by
    dsimp only [B, B1]
    calc
      _ = ∑ k : SpatialIndex, ∑ r : SpatialIndex, ∑ j : SpatialIndex,
          C k r j * G k r * K i j := by
        apply Finset.sum_congr rfl
        intro k _
        exact Finset.sum_comm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro k _
        apply Finset.sum_congr rfl
        intro r _
        apply Finset.sum_congr rfl
        intro j _
        rw [hK i j]
        ring
  have hN : N = N1 := by
    dsimp only [N, N1]
    calc
      _ = ∑ l : SpatialIndex, ∑ k : SpatialIndex, ∑ j : SpatialIndex,
          C i l k * G l j * K k j := Finset.sum_comm
      _ = ∑ l : SpatialIndex, ∑ j : SpatialIndex, ∑ k : SpatialIndex,
          C i l k * G l j * K k j := by
        apply Finset.sum_congr rfl
        intro l _
        exact Finset.sum_comm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro l _
        apply Finset.sum_congr rfl
        intro j _
        apply Finset.sum_congr rfl
        intro k _
        rw [hC i l k, hK k j]
        ring
  have hDerivative : D0 = D1 := by
    dsimp only [D0, D1]
    apply Finset.sum_congr rfl
    intro b _
    apply Finset.sum_congr rfl
    intro c _
    rw [hD b i c]
  calc
    _ = D0 - A - B + T - N := by
      simp only [D0, A, B, T, N, sub_mul, neg_mul, Finset.sum_mul,
        Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        Finset.sum_neg_distrib, mul_assoc]
      ring
    _ = D1 - B1 - N1 := by rw [hT, hB, hN, hDerivative]; ring
    _ = _ := by
      simp only [D1, B1, N1, mul_sub, Finset.mul_sum,
        Finset.sum_sub_distrib, mul_assoc]

private theorem extrinsic_sym_near (gamma : SpatialField) (x : Point)
    (hs : ∀ᶠ y in 𝓝 x, ∀ i j, gamma y i j = gamma y j i) :
    ∀ᶠ y in 𝓝 x, ∀ i j, extrinsic gamma y i j = extrinsic gamma y j i := by
  filter_upwards [hs.eventually_nhds] with y hy
  intro i j
  unfold extrinsic spatialFirst
  rw [ActualGaussianConstraintBridge.chart_partial_congr (hy.mono (fun z hz => hz i j)) 0]

private theorem spatial_torsion (gamma : SpatialField) (x : Point)
    (hs : ∀ᶠ y in 𝓝 x, ∀ i j, gamma y i j = gamma y j i)
    (i j k : SpatialIndex) : spatialConnection gamma x i j k = spatialConnection gamma x j i k := by
  rw [spatialConnection_formula, spatialConnection_formula]
  apply Finset.sum_congr rfl
  intro l _
  have hp : spatialFirst gamma x l.succ i j = spatialFirst gamma x l.succ j i :=
    ActualConstraintPrincipal.partial_congr (hs.mono (fun y hy => hy i j)) l
  unfold spatialLowerConnection
  rw [hp]
  ring

/-- Actual Codazzi for the SAME Gaussian metric. The input consists only
of gamma component analyticity,ordinary determinant unit and local metric
symmetry;K,inverse compatibility and spatial torsion are all computed. -/
theorem momentum_eq_spatial_covariant_divergence
    (gamma : SpatialField) (x : Point)
    (hgamma : ∀ i j, AnalyticAt ℂ (fun y => gamma y i j) x)
    (hdet : (gamma x).det ≠ 0)
    (hSym : ∀ᶠ y in 𝓝 x, ∀ i j, gamma y i j = gamma y j i)
    (i : SpatialIndex) :
    momentum gamma x i =
      (∑ b : SpatialIndex, ∑ c : SpatialIndex,
        (gamma x)⁻¹ b c * covariantTwo gamma (extrinsic gamma) x b c i) -
          spatialPartial i (tau gamma) x := by
  let G : SpatialMatrix := (gamma x)⁻¹
  let K : SpatialMatrix := extrinsic gamma x
  let C := spatialConnection gamma x
  let D := fun a i j : SpatialIndex => spatialPartial a (fun y => extrinsic gamma y i j) x
  have hK : ∀ a b, K a b = K b a := (extrinsic_sym_near gamma x hSym).self_of_nhds
  have hC : ∀ a b c, C a b c = C b a c := spatial_torsion gamma x hSym
  have hD (a b c : SpatialIndex) : D a b c = D a c b :=
    ActualConstraintPrincipal.partial_congr
      ((extrinsic_sym_near gamma x hSym).mono (fun y hy => hy b c)) a
  have hInv (a b : SpatialIndex) : AnalyticAt ℂ (fun y => (gamma y)⁻¹ a b) x :=
    AnalyticMatrixInverse.analyticAt_inverse_component gamma hgamma hdet a b
  have hExtrinsic (a b : SpatialIndex) : AnalyticAt ℂ (fun y => extrinsic gamma y a b) x :=
    analyticAt_extrinsic gamma hgamma a b
  have hInversePartial (a b c : SpatialIndex) :
      spatialPartial a (fun y => (gamma y)⁻¹ b c) x =
        -(∑ r : SpatialIndex, C a r b * G r c) -
          (∑ r : SpatialIndex, C a r c * G b r) := by
    simpa only [C, G, spatialPartial, spatialConnection] using
      ActualGaussianContractedBianchi.actual_inverse_metric_compatible
        gamma x hgamma hdet hSym a.succ b c
  have hRaised (k : SpatialIndex) : spatialPartial k (fun y => raisedK gamma y k i) x =
      ∑ j : SpatialIndex,
        (((-(∑ r : SpatialIndex, C k r k * G r j) -
            (∑ r : SpatialIndex, C k r j * G k r)) * K i j) + G k j * D k i j) := by
    change spatialPartial k (fun y => ∑ j : SpatialIndex,
      (gamma y)⁻¹ k j * extrinsic gamma y i j) x = _
    rw [partial_sum (fun j => (hInv k j).fun_mul (hExtrinsic i j)) k]
    apply Finset.sum_congr rfl
    intro j _
    rw [partial_mul (hInv k j) (hExtrinsic i j) k, hInversePartial]
  have hFinite := finite_codazzi G K C D hK hC hD i
  have hContract :
      (∑ k : SpatialIndex, spatialPartial k (fun y => raisedK gamma y k i) x) +
        (∑ k : SpatialIndex, ∑ l : SpatialIndex,
          (spatialConnection gamma x k l k * raisedK gamma x l i -
            spatialConnection gamma x i l k * raisedK gamma x l k)) =
        ∑ b : SpatialIndex, ∑ c : SpatialIndex,
          (gamma x)⁻¹ b c * covariantTwo gamma (extrinsic gamma) x b c i := by
    simp_rw [hRaised]
    simpa only [G, K, C, D, raisedK, covariantTwo, connection3, spatialConnection] using hFinite
  rw [ActualGaussianCodazziConnection.momentum_connection_formula gamma x hgamma hdet hSym i]
  change (∑ k : SpatialIndex, spatialPartial k (fun y => raisedK gamma y k i) x) -
    spatialPartial i (tau gamma) x +
    (∑ k : SpatialIndex, ∑ l : SpatialIndex,
      (spatialConnection gamma x k l k * raisedK gamma x l i -
        spatialConnection gamma x i l k * raisedK gamma x l k)) = _
  linear_combination hContract

/-- Whole-time0 actual profiles and the original full raised momentum
constraint give the actual M_i=Ric_{0i}=0,with explicit metric lowering. -/
theorem initial_momentum_zero (gamma G0 K0 : SpatialField) (x : Point)
    (hx : x (chartIndex 0) = 0)
    (hgamma : ∀ i j, AnalyticAt ℂ (fun y => gamma y i j) x)
    (hdet : (gamma x).det ≠ 0)
    (hSym : ∀ᶠ y in 𝓝 x, ∀ i j, gamma y i j = gamma y j i)
    (hProfile : ∀ᶠ y in 𝓝 x, y (chartIndex 0) = 0 →
      gamma y = G0 y ∧ extrinsic gamma y = K0 y)
    (hMomentum : raisedMomentum G0 K0 x = 0) : ∀ i, momentum gamma x i = 0 := by
  obtain ⟨_hR, _hT, _hN, hM⟩ := actual_initial_constraint_values gamma G0 K0 x hx hProfile
  have hZero : raisedMomentum gamma (extrinsic gamma) x = 0 := hM.trans hMomentum
  have hz (j : SpatialIndex) : raisedDivTensor gamma (extrinsic gamma) x j -
      (∑ a : SpatialIndex, (gamma x)⁻¹ j a * spatialPartial a (tau gamma) x) = 0 := by
    change raisedMomentum gamma (extrinsic gamma) x j = 0
    exact congrFun hZero j
  intro i
  rw [momentum_eq_spatial_covariant_divergence gamma x hgamma hdet hSym i]
  exact (ActualGaussianCodazziConnection.raised_momentum_zero_iff_lowered
    gamma (extrinsic gamma) (tau gamma) x hdet).mp hz i

/-- Both actual initial H and M vanish. No independent Kdot,curvature,
compatibility or contracted-Bianchi witness is required. -/
theorem initial_residuals_zero (gamma G0 K0 : SpatialField) (Lambda : ℂ) (x : Point)
    (hx : x (chartIndex 0) = 0)
    (hgamma : ∀ i j, AnalyticAt ℂ (fun y => gamma y i j) x)
    (hdet : (gamma x).det ≠ 0)
    (hSym : ∀ᶠ y in 𝓝 x, ∀ i j, gamma y i j = gamma y j i)
    (hProfile : ∀ᶠ y in 𝓝 x, y (chartIndex 0) = 0 →
      gamma y = G0 y ∧ extrinsic gamma y = K0 y)
    (hSpatial : ∀ i j, coordinateRicci gamma x i.succ j.succ = Lambda * gamma x i j)
    (hScalar : spatialScalar G0 x + (traceTensor G0 K0 x) ^ 2 -
      bilinearSquare G0 x (K0 x) - 2 * Lambda = 0)
    (hMomentum : raisedMomentum G0 K0 x = 0) :
    hamiltonian gamma Lambda x = 0 ∧ ∀ i, momentum gamma x i = 0 := by
  have hH := (initial_hamiltonian_and_raised_momentum_zero gamma G0 K0 Lambda x hx
    hgamma hdet hSym hProfile hSpatial hScalar hMomentum).1
  exact ⟨hH, initial_momentum_zero gamma G0 K0 x hx hgamma hdet hSym hProfile hMomentum⟩

end ProjectiveTwistorEinsteinGerms.ActualGaussianCodazzi


namespace ProjectiveTwistorEinsteinGerms.ActualGaussianRicciSymmetry

open FixedTangent PlaneWaves CoordinateFields CKConstraintNormal
open GaussianCoordinateResidual GaussianCoordinateConnection GaussianCoordinateRicci
open GaussianSpatialEvolution ActualConstraintPrincipal
open scoped BigOperators Topology Matrix.Norms.Elementwise
open Filter

/-- Full actual spacetime Ricci symmetry from the SAME ordinary analytic
metric germ;no independent curvature/evolution/Einstein witness. -/
theorem coordinateRicci_symmetric_at (gamma : SpatialField) (x : Point)
    (hgamma : ∀ i j, AnalyticAt ℂ (fun y => gamma y i j) x)
    (hdet : (gamma x).det ≠ 0)
    (hsym : ∀ᶠ y in 𝓝 x, ∀ i j, gamma y i j = gamma y j i) :
    ∀ i j : Fin 4, coordinateRicci gamma x i j = coordinateRicci gamma x j i := by
  have hTorNear : ∀ᶠ y in 𝓝 x, ∀ a b c,
      chartConnection gamma y a b c = chartConnection gamma y b a c :=
    hsym.eventually_nhds.mono (fun y hy => ActualGaussianMixedRicciSymmetry.torsion gamma y hy)
  have hTrace (a : Fin 4) : ActualGaussianMixedRicciSymmetry.traceConnection gamma a =ᶠ[𝓝 x] ActualGaussianMixedRicciSymmetry.traceMetric gamma a :=
    hsym.eventually_nhds.mono (fun y hy => ActualGaussianMixedRicciSymmetry.trace_connection gamma y hy a)
  have hP (a : Fin 4) (i j : SpatialIndex) :
      ActualGaussianMixedRicciSymmetry.metricPartial gamma a x i j = ActualGaussianMixedRicciSymmetry.metricPartial gamma a x j i :=
    ActualGaussianHolonomicity.partial_congr (hsym.mono (fun _ h => h i j)) a
  have hMixed (a b : Fin 4) :
      (∑ i : SpatialIndex, ∑ j : SpatialIndex, (gamma x)⁻¹ i j *
        chartPartial b (fun y => ActualGaussianMixedRicciSymmetry.metricPartial gamma a y i j) x) =
      ∑ i : SpatialIndex, ∑ j : SpatialIndex, (gamma x)⁻¹ i j *
        chartPartial a (fun y => ActualGaussianMixedRicciSymmetry.metricPartial gamma b y i j) x := by
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro j _
    exact congrArg (fun z : ℂ => (gamma x)⁻¹ i j * z)
      (ActualGaussianHolonomicity.partial_commute (hgamma i j) b a)
  have hCurl (a b : Fin 4) : chartPartial b (ActualGaussianMixedRicciSymmetry.traceConnection gamma a) x =
      chartPartial a (ActualGaussianMixedRicciSymmetry.traceConnection gamma b) x := by
    rw [ActualGaussianHolonomicity.partial_congr (hTrace a) b,
      ActualGaussianHolonomicity.partial_congr (hTrace b) a,
      ActualGaussianMixedRicciSymmetry.derivative_traceMetric gamma x hgamma hdet hsym a b,
      ActualGaussianMixedRicciSymmetry.derivative_traceMetric gamma x hgamma hdet hsym b a,
      ActualGaussianMixedRicciSymmetry.contraction_comm ((gamma x)⁻¹) (ActualGaussianMixedRicciSymmetry.metricPartial gamma b x) (ActualGaussianMixedRicciSymmetry.metricPartial gamma a x)
        (hP b) (hP a), hMixed a b]
  intro i j
  apply sub_eq_zero.mp
  rw [ActualGaussianMixedRicciSymmetry.ricci_antisym gamma x hgamma hdet (ActualGaussianMixedRicciSymmetry.torsion gamma x hsym) hTorNear i j,
    hCurl i j, sub_self]


end ProjectiveTwistorEinsteinGerms.ActualGaussianRicciSymmetry


namespace ProjectiveTwistorEinsteinGerms.ActualGaussianDifferentialBianchi

open FixedTangent PlaneWaves CoordinateFields CKConstraintNormal
open GaussianCoordinateResidual GaussianCoordinateConnection GaussianCoordinateRicci
open scoped BigOperators Topology Matrix.Norms.Elementwise
open Filter

/-- Row e is the upper output;column d is the lower vector input.
The two connection-direction slots are a,b,with their ORIGINAL order. -/
def raisedCurvatureMatrix (gamma : SpatialField) (a b : Fin 4) (x : Point) :
    Matrix (Fin 4) (Fin 4) ℂ := Matrix.of (fun e d => chartRaisedCurvature gamma x a b d e)

/-- The actual derivative,including ALL three lower and one upper correction. -/
def covariantRaisedCurvatureDerivative (gamma : SpatialField) (x : Point)
    (a b c d e : Fin 4) : ℂ :=
  chartPartial a (fun y => chartRaisedCurvature gamma y b c d e) x -
    (∑ n : Fin 4, chartConnection gamma x a b n * chartRaisedCurvature gamma x n c d e) -
    (∑ n : Fin 4, chartConnection gamma x a c n * chartRaisedCurvature gamma x b n d e) -
    (∑ n : Fin 4, chartConnection gamma x a d n * chartRaisedCurvature gamma x b c n e) +
    (∑ n : Fin 4, chartConnection gamma x a n e * chartRaisedCurvature gamma x b c d n)

private def connectionField (gamma : SpatialField) (a : Fin 4)
    (x : Point) : Matrix (Fin 4) (Fin 4) ℂ :=
  ActualGaussianContractedBianchi.connectionMatrix gamma x a

private abbrev dMatrix (a : Fin 4) (F : Point → Matrix (Fin 4) (Fin 4) ℂ) (x : Point) :=
  ActualGaussianContractedBianchi.matrixPartial a F x

private theorem analytic_connection_entry (gamma : SpatialField) (x : Point)
    (hg : ∀ i j, AnalyticAt ℂ (fun y => gamma y i j) x) (hd : (gamma x).det ≠ 0)
    (a d e : Fin 4) : AnalyticAt ℂ (fun y => chartConnection gamma y a d e) x :=
  ActualGaussianMixedRicciSymmetry.analytic_connection gamma x hg hd a d e

private theorem curvature_matrix_formula (gamma : SpatialField) (x : Point) (a b : Fin 4) :
    raisedCurvatureMatrix gamma a b x =
      dMatrix a (connectionField gamma b) x - dMatrix b (connectionField gamma a) x +
        connectionField gamma a x * connectionField gamma b x -
          connectionField gamma b x * connectionField gamma a x := by
  ext e d
  change chartRaisedCurvature gamma x a b d e = _
  rw [chartRaisedCurvature_eq]
  simp only [connectionField, dMatrix, ActualGaussianContractedBianchi.matrixPartial,
    ActualGaussianContractedBianchi.connectionMatrix, Matrix.of_apply,
    Matrix.add_apply, Matrix.sub_apply, Matrix.mul_apply, Finset.sum_sub_distrib]
  ring

private theorem matrix_second_partial_commute (gamma : SpatialField) (x : Point)
    (hg : ∀ i j, AnalyticAt ℂ (fun y => gamma y i j) x) (hd : (gamma x).det ≠ 0)
    (a b c : Fin 4) :
    dMatrix a (fun y => dMatrix b (connectionField gamma c) y) x =
      dMatrix b (fun y => dMatrix a (connectionField gamma c) y) x := by
  ext e d
  exact ActualGaussianHolonomicity.partial_commute
    (analytic_connection_entry gamma x hg hd c d e) a b

private theorem curvature_derivative (gamma : SpatialField) (x : Point)
    (hg : ∀ i j, AnalyticAt ℂ (fun y => gamma y i j) x) (hd : (gamma x).det ≠ 0)
    (a b c : Fin 4) :
    dMatrix a (raisedCurvatureMatrix gamma b c) x =
      dMatrix a (fun y => dMatrix b (connectionField gamma c) y) x -
        dMatrix a (fun y => dMatrix c (connectionField gamma b) y) x +
        (dMatrix a (connectionField gamma b) x * connectionField gamma c x +
          connectionField gamma b x * dMatrix a (connectionField gamma c) x) -
        (dMatrix a (connectionField gamma c) x * connectionField gamma b x +
          connectionField gamma c x * dMatrix a (connectionField gamma b) x) := by
  ext e d
  have hG (r s t : Fin 4) := analytic_connection_entry gamma x hg hd r s t
  have h := ((ActualGaussianHolonomicity.line_hasDerivAt
      (analyticAt_chartPartial (hG c d e) b) a).fun_sub
      (ActualGaussianHolonomicity.line_hasDerivAt
        (analyticAt_chartPartial (hG b d e) c) a)).fun_add
    (HasDerivAt.fun_sum (u := Finset.univ) (fun n _ =>
      ((ActualGaussianHolonomicity.line_hasDerivAt (hG b n e) a).fun_mul
        (ActualGaussianHolonomicity.line_hasDerivAt (hG c d n) a)).fun_sub
      ((ActualGaussianHolonomicity.line_hasDerivAt (hG c n e) a).fun_mul
        (ActualGaussianHolonomicity.line_hasDerivAt (hG b d n) a))))
  have hF : (fun y => raisedCurvatureMatrix gamma b c y e d) =
      (fun y => chartPartial b (fun z => chartConnection gamma z c d e) y -
        chartPartial c (fun z => chartConnection gamma z b d e) y +
        ∑ n : Fin 4, (chartConnection gamma y b n e * chartConnection gamma y c d n -
          chartConnection gamma y c n e * chartConnection gamma y b d n)) := by
    funext y
    exact chartRaisedCurvature_eq gamma y b c d e
  have hD : chartPartial a (fun y => raisedCurvatureMatrix gamma b c y e d) x =
      chartPartial a (chartPartial b (fun z => chartConnection gamma z c d e)) x -
        chartPartial a (chartPartial c (fun z => chartConnection gamma z b d e)) x +
        ∑ n : Fin 4,
          ((chartPartial a (fun y => chartConnection gamma y b n e) x * chartConnection gamma x c d n +
            chartConnection gamma x b n e * chartPartial a (fun y => chartConnection gamma y c d n) x) -
           (chartPartial a (fun y => chartConnection gamma y c n e) x * chartConnection gamma x b d n +
            chartConnection gamma x c n e * chartPartial a (fun y => chartConnection gamma y b d n) x)) := by
    rw [hF]
    simpa only [chartPartial, coordPartial, shift_zero] using! h.deriv
  change chartPartial a (fun y => raisedCurvatureMatrix gamma b c y e d) x = _
  rw [hD]
  simp only [dMatrix, connectionField, ActualGaussianContractedBianchi.matrixPartial,
    ActualGaussianContractedBianchi.connectionMatrix, Matrix.of_apply, Matrix.add_apply,
    Matrix.sub_apply, Matrix.mul_apply, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  ring

private theorem matrix_differential_bianchi (gamma : SpatialField) (x : Point)
    (hg : ∀ i j, AnalyticAt ℂ (fun y => gamma y i j) x) (hd : (gamma x).det ≠ 0)
    (a b c : Fin 4) :
    (dMatrix a (raisedCurvatureMatrix gamma b c) x +
      connectionField gamma a x * raisedCurvatureMatrix gamma b c x -
        raisedCurvatureMatrix gamma b c x * connectionField gamma a x) +
    (dMatrix b (raisedCurvatureMatrix gamma c a) x +
      connectionField gamma b x * raisedCurvatureMatrix gamma c a x -
        raisedCurvatureMatrix gamma c a x * connectionField gamma b x) +
    (dMatrix c (raisedCurvatureMatrix gamma a b) x +
      connectionField gamma c x * raisedCurvatureMatrix gamma a b x -
        raisedCurvatureMatrix gamma a b x * connectionField gamma c x) = 0 := by
  rw [curvature_derivative gamma x hg hd a b c,
    curvature_derivative gamma x hg hd b c a,
    curvature_derivative gamma x hg hd c a b]
  simp_rw [curvature_matrix_formula]
  rw [matrix_second_partial_commute gamma x hg hd a b c,
    matrix_second_partial_commute gamma x hg hd b c a,
    matrix_second_partial_commute gamma x hg hd c a b]
  noncomm_ring

private theorem raised_skew (gamma : SpatialField) (x : Point) (a b d e : Fin 4) :
    chartRaisedCurvature gamma x a b d e = -chartRaisedCurvature gamma x b a d e := by
  rw [chartRaisedCurvature_eq, chartRaisedCurvature_eq]
  simp only [Finset.sum_sub_distrib]
  ring

/-- The computed actual ALL-four-direction raised differential Bianchi.
Only actual gamma analytic germs,ordinary determinant unit and near symmetry
are inputs. No independent connection/curvature/Bianchi/commutation witness. -/
theorem actual_differential_bianchi (gamma : SpatialField) (x : Point)
    (hgamma : ∀ i j, AnalyticAt ℂ (fun y => gamma y i j) x)
    (hdet : (gamma x).det ≠ 0)
    (hsym : ∀ᶠ y in 𝓝 x, ∀ i j, gamma y i j = gamma y j i)
    (a b c d e : Fin 4) :
    covariantRaisedCurvatureDerivative gamma x a b c d e +
      covariantRaisedCurvatureDerivative gamma x b c a d e +
      covariantRaisedCurvatureDerivative gamma x c a b d e = 0 := by
  have hEndo := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℂ => M e d)
    (matrix_differential_bianchi gamma x hgamma hdet a b c)
  simp only [dMatrix, connectionField, ActualGaussianContractedBianchi.matrixPartial,
    ActualGaussianContractedBianchi.connectionMatrix, raisedCurvatureMatrix, Matrix.of_apply,
    Matrix.add_apply, Matrix.sub_apply, Matrix.mul_apply] at hEndo
  change _ = (0 : ℂ) at hEndo
  have hSwap (r s t : Fin 4) :
      (∑ n : Fin 4, chartRaisedCurvature gamma x s t n e * chartConnection gamma x r d n) =
      ∑ n : Fin 4, chartConnection gamma x r d n * chartRaisedCurvature gamma x s t n e := by
    apply Finset.sum_congr rfl; intro n _; exact mul_comm _ _
  rw [hSwap a b c, hSwap b c a, hSwap c a b] at hEndo
  have hCancel (n : Fin 4) :
      chartConnection gamma x a b n * chartRaisedCurvature gamma x n c d e +
      chartConnection gamma x a c n * chartRaisedCurvature gamma x b n d e +
      chartConnection gamma x b c n * chartRaisedCurvature gamma x n a d e +
      chartConnection gamma x b a n * chartRaisedCurvature gamma x c n d e +
      chartConnection gamma x c a n * chartRaisedCurvature gamma x n b d e +
      chartConnection gamma x c b n * chartRaisedCurvature gamma x a n d e = 0 := by
    rw [ActualGaussianContractedBianchi.actual_torsion_free gamma x hsym b a n,
      ActualGaussianContractedBianchi.actual_torsion_free gamma x hsym c a n,
      ActualGaussianContractedBianchi.actual_torsion_free gamma x hsym c b n,
      raised_skew gamma x c n d e, raised_skew gamma x n b d e, raised_skew gamma x a n d e]
    ring
  have hDir :
      (∑ n : Fin 4, chartConnection gamma x a b n * chartRaisedCurvature gamma x n c d e) +
      (∑ n : Fin 4, chartConnection gamma x a c n * chartRaisedCurvature gamma x b n d e) +
      (∑ n : Fin 4, chartConnection gamma x b c n * chartRaisedCurvature gamma x n a d e) +
      (∑ n : Fin 4, chartConnection gamma x b a n * chartRaisedCurvature gamma x c n d e) +
      (∑ n : Fin 4, chartConnection gamma x c a n * chartRaisedCurvature gamma x n b d e) +
      (∑ n : Fin 4, chartConnection gamma x c b n * chartRaisedCurvature gamma x a n d e) = 0 := by
    simpa only [Finset.sum_add_distrib] using
      (Finset.sum_eq_zero (fun n (_ : n ∈ (Finset.univ : Finset (Fin 4))) => hCancel n))
  unfold covariantRaisedCurvatureDerivative
  linear_combination hEndo - hDir

end ProjectiveTwistorEinsteinGerms.ActualGaussianDifferentialBianchi


namespace ProjectiveTwistorEinsteinGerms.ActualGaussianCurvatureMetricSkew

open FixedTangent PlaneWaves CoordinateFields CKConstraintNormal
open GaussianCoordinateResidual GaussianCoordinateConnection GaussianCoordinateRicci
open scoped BigOperators Topology Matrix.Norms.Elementwise
open Filter

private abbrev dMatrix := ActualGaussianContractedBianchi.matrixPartial

private def connectionField (gamma : SpatialField) (a : Fin 4) (x : Point) :
    Matrix (Fin 4) (Fin 4) ℂ := ActualGaussianContractedBianchi.connectionMatrix gamma x a

/-- Literal actual curvature,with row e the upper output and col d the
vector input. This agrees definitionally with the differential-Bianchi
candidate's matrix convention;no dependence on that candidate is needed. -/
def raisedCurvatureMatrix (gamma : SpatialField) (a b : Fin 4) (x : Point) :
    Matrix (Fin 4) (Fin 4) ℂ := Matrix.of (fun e d => chartRaisedCurvature gamma x a b d e)

private theorem curvature_matrix_formula (gamma : SpatialField) (a b : Fin 4) (x : Point) :
    raisedCurvatureMatrix gamma a b x =
      dMatrix a (connectionField gamma b) x - dMatrix b (connectionField gamma a) x +
        connectionField gamma a x * connectionField gamma b x -
        connectionField gamma b x * connectionField gamma a x := by
  ext e d
  simp only [raisedCurvatureMatrix, dMatrix, ActualGaussianContractedBianchi.matrixPartial,
    connectionField, ActualGaussianContractedBianchi.connectionMatrix,
    Matrix.of_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.mul_apply,
    chartRaisedCurvature_eq, Finset.sum_sub_distrib]
  ring

private theorem product_analytic
    (A B : Point → Matrix (Fin 4) (Fin 4) ℂ) (x : Point)
    (hA : ∀ i j, AnalyticAt ℂ (fun y => A y i j) x)
    (hB : ∀ i j, AnalyticAt ℂ (fun y => B y i j) x) (i j : Fin 4) :
    AnalyticAt ℂ (fun y => (A y * B y) i j) x := by
  change AnalyticAt ℂ (fun y => ∑ k : Fin 4, A y i k * B y k j) x
  apply Finset.analyticAt_fun_sum
  intro k _
  exact (hA i k).fun_mul (hB k j)

private theorem partial_add (A B : Point → Matrix (Fin 4) (Fin 4) ℂ)
    (x : Point) (a : Fin 4)
    (hA : ∀ i j, AnalyticAt ℂ (fun y => A y i j) x)
    (hB : ∀ i j, AnalyticAt ℂ (fun y => B y i j) x) :
    dMatrix a (fun y => A y + B y) x = dMatrix a A x + dMatrix a B x := by
  ext i j
  change chartPartial a (fun y => A y i j + B y i j) x =
    chartPartial a (fun y => A y i j) x + chartPartial a (fun y => B y i j) x
  exact ((ActualGaussianHolonomicity.line_hasDerivAt (hA i j) a).fun_add
    (ActualGaussianHolonomicity.line_hasDerivAt (hB i j) a)).deriv

private theorem partial_transpose (A : Point → Matrix (Fin 4) (Fin 4) ℂ)
    (x : Point) (a : Fin 4) :
    dMatrix a (fun y => (A y).transpose) x = (dMatrix a A x).transpose := rfl

/-- Actual curvature preserves the SAME Gaussian metric infinitesimally.
Only gamma component analyticity,ordinary determinant unit and nearby
metric symmetry are inputs. All four Gaussian directions are included. -/
theorem actual_curvature_metric_skew (gamma : SpatialField) (x : Point)
    (hgamma : ∀ i j, AnalyticAt ℂ (fun y => gamma y i j) x)
    (hdet : (gamma x).det ≠ 0)
    (hSym : ∀ᶠ y in 𝓝 x, ∀ i j, gamma y i j = gamma y j i)
    (a b : Fin 4) :
    (raisedCurvatureMatrix gamma a b x).transpose * blockMetric (gamma x) +
      blockMetric (gamma x) * raisedCurvatureMatrix gamma a b x = 0 := by
  let g : Point → Matrix (Fin 4) (Fin 4) ℂ := fun y => blockMetric (gamma y)
  let B := connectionField gamma
  have hg (i j : Fin 4) : AnalyticAt ℂ (fun y => g y i j) x :=
    ActualGaussianContractedBianchi.analytic_block gamma x hgamma i j
  have hB (c i j : Fin 4) : AnalyticAt ℂ (fun y => B c y i j) x :=
    ActualGaussianMixedRicciSymmetry.analytic_connection gamma x hgamma hdet c j i
  have hBT (c i j : Fin 4) : AnalyticAt ℂ (fun y => (B c y).transpose i j) x := hB c j i
  have hUnitNear : ∀ᶠ y in 𝓝 x, (gamma y).det ≠ 0 :=
    (AnalyticMatrixInverse.analyticAt_det gamma hgamma).continuousAt.eventually_ne hdet
  have hMC (c : Fin 4) : (fun y => dMatrix c g y) =ᶠ[𝓝 x]
      (fun y => (B c y).transpose * g y + g y * B c y) := by
    filter_upwards [hUnitNear, hSym.eventually_nhds] with y hy hs
    exact ActualGaussianContractedBianchi.partial_metric_matrix gamma y hy hs c
  have hMC0 (c : Fin 4) : dMatrix c g x = (B c x).transpose * g x + g x * B c x :=
    Filter.EventuallyEq.eq_of_nhds (hMC c)
  have hDMC (c d : Fin 4) :
      dMatrix c (fun y => dMatrix d g y) x =
        ((dMatrix c (B d) x).transpose * g x + (B d x).transpose * dMatrix c g x) +
          (dMatrix c g x * B d x + g x * dMatrix c (B d) x) := by
    calc
      _ = dMatrix c (fun y => (B d y).transpose * g y + g y * B d y) x :=
        ActualGaussianContractedBianchi.partial_congr (hMC d) c
      _ = dMatrix c (fun y => (B d y).transpose * g y) x +
          dMatrix c (fun y => g y * B d y) x :=
        partial_add _ _ x c
          (product_analytic (fun y => (B d y).transpose) g x (hBT d) hg)
          (product_analytic g (B d) x hg (hB d))
      _ = (dMatrix c (fun y => (B d y).transpose) x * g x +
          (B d x).transpose * dMatrix c g x) +
          (dMatrix c g x * B d x + g x * dMatrix c (B d) x) :=
        congrArg₂ (fun A B : Matrix (Fin 4) (Fin 4) ℂ => A + B)
          (ActualGaussianContractedBianchi.partial_product (fun y => (B d y).transpose) g x c
            (hBT d) hg)
          (ActualGaussianContractedBianchi.partial_product g (B d) x c hg (hB d))
      _ = _ := by rw [partial_transpose]
  have hMixed : dMatrix a (fun y => dMatrix b g y) x =
      dMatrix b (fun y => dMatrix a g y) x := by
    ext i j
    exact ActualGaussianHolonomicity.partial_commute (hg i j) a b
  simp only [hDMC a b, hDMC b a, hMC0 a, hMC0 b] at hMixed
  let A := B a x
  let Q := B b x
  let P := dMatrix a (B b) x
  let T := dMatrix b (B a) x
  let M := g x
  let R := P - T + A * Q - Q * A
  have hMixed' :
      (P.transpose * M + Q.transpose * (A.transpose * M + M * A)) +
        ((A.transpose * M + M * A) * Q + M * P) =
      (T.transpose * M + A.transpose * (Q.transpose * M + M * Q)) +
        ((Q.transpose * M + M * Q) * A + M * T) := by
    simpa only [A, Q, P, T, M] using hMixed
  simp only [curvature_matrix_formula]
  change R.transpose * M + M * R = 0
  calc
    _ = ((P.transpose * M + Q.transpose * (A.transpose * M + M * A)) +
          ((A.transpose * M + M * A) * Q + M * P)) -
        ((T.transpose * M + A.transpose * (Q.transpose * M + M * Q)) +
          ((Q.transpose * M + M * Q) * A + M * T)) := by
      dsimp only [R]
      simp only [Matrix.transpose_sub, Matrix.transpose_add, Matrix.transpose_mul]
      noncomm_ring
    _ = 0 := sub_eq_zero.mpr hMixed'

/-- Last-pair antisymmetry of the SAME actual lowered curvature:
R_abcd=sum_m g_dm R^m_abc. No curvature-symmetry witness is an input. -/
theorem lowered_curvature_last_pair (gamma : SpatialField) (x : Point)
    (hgamma : ∀ i j, AnalyticAt ℂ (fun y => gamma y i j) x)
    (hdet : (gamma x).det ≠ 0)
    (hSym : ∀ᶠ y in 𝓝 x, ∀ i j, gamma y i j = gamma y j i)
    (a b c d : Fin 4) :
    (∑ m : Fin 4, blockMetric (gamma x) d m * chartRaisedCurvature gamma x a b c m) =
      -(∑ m : Fin 4, blockMetric (gamma x) c m * chartRaisedCurvature gamma x a b d m) := by
  have hs (i j : Fin 4) : blockMetric (gamma x) i j = blockMetric (gamma x) j i :=
    ActualGaussianContractedBianchi.block_sym (gamma x) hSym.self_of_nhds i j
  have h := congrArg (fun N : Matrix (Fin 4) (Fin 4) ℂ => N c d)
    (actual_curvature_metric_skew gamma x hgamma hdet hSym a b)
  change (∑ m : Fin 4, raisedCurvatureMatrix gamma a b x m c * blockMetric (gamma x) m d) +
    (∑ m : Fin 4, blockMetric (gamma x) c m * raisedCurvatureMatrix gamma a b x m d) = 0 at h
  have hLower :
      (∑ m : Fin 4, raisedCurvatureMatrix gamma a b x m c * blockMetric (gamma x) m d) =
        (∑ m : Fin 4, blockMetric (gamma x) d m * chartRaisedCurvature gamma x a b c m) := by
    apply Finset.sum_congr rfl
    intro m _
    rw [hs m d]
    change chartRaisedCurvature gamma x a b c m * blockMetric (gamma x) d m = _
    ring
  rw [hLower] at h
  change (∑ m : Fin 4, blockMetric (gamma x) d m * chartRaisedCurvature gamma x a b c m) +
    (∑ m : Fin 4, blockMetric (gamma x) c m * chartRaisedCurvature gamma x a b d m) = 0 at h
  linear_combination h

end ProjectiveTwistorEinsteinGerms.ActualGaussianCurvatureMetricSkew


namespace ProjectiveTwistorEinsteinGerms.ActualGaussianJointPropagation

open FixedTangent PlaneWaves CoordinateFields CKConstraintNormal
open GaussianCoordinateResidual GaussianCoordinateConnection GaussianCoordinateRicci
open GaussianSpatialEvolution ActualConstraintPrincipal ActualConstraintJets
open ActualScalarConstraintNormal ActualGaussianFiniteCKAdapter
open CKMajorizedSeriesAnalyticReconstruction
open scoped BigOperators Topology Matrix.Norms.Elementwise
open Filter

abbrev PropagationSource (q : Nat) := (Option (Fin (q + 1) ⊕ Fin 3) ⊕ Fin 4) → ℂ

/-- Gaussian time is THIS normal; all three spatial variables are tangent. -/
def pointCLM (q : Nat) : NativePoint q →L[ℂ] Point :=
  gaussianPointCLM.comp
    ((ContinuousLinearMap.proj (ActualQuasilinearInitialProfile.normalIndex (q + 1) 3)).prod
      (nativeSpatialCLM q))

def chartCLM (q : Nat) : NativePoint q →L[ℂ] CoefficientBase (Parameter q) :=
  (nativeParameterCLM q).prod (pointCLM q)

def jointChart (q : Nat) (p0 : Parameter q) (x : NativePoint q) :
    CoefficientBase (Parameter q) := (p0, 0) + chartCLM q x

def jointInverse (q : Nat) (p0 : Parameter q) (w : CoefficientBase (Parameter q)) : NativePoint q :=
  actualToNativeCLM q (w - (p0, 0))

def sourceNativeCLM (q : Nat) : PropagationSource q →L[ℂ] NativePoint q :=
  ContinuousLinearMap.pi (fun a => ContinuousLinearMap.proj
    (Sum.inl (jointIndexEquiv (q + 1) 3 a)))

def sourceBase (q : Nat) (p0 : Parameter q) (s : PropagationSource q) :
    CoefficientBase (Parameter q) := jointChart q p0 (sourceNativeCLM q s)

private theorem chart_linear_inverse (q : Nat) (w : CoefficientBase (Parameter q)) :
    chartCLM q (actualToNativeCLM q w) = w := by
  apply Prod.ext
  · apply Prod.ext
    · funext i
      simp [chartCLM, nativeParameterCLM, actualToNativeCLM]
    · simp [chartCLM, nativeParameterCLM, actualToNativeCLM, lambdaIndex]
  · funext b
    obtain ⟨a, rfl⟩ := chartIndex.surjective b
    refine Fin.cases ?_ (fun i => ?_) a
    · simp [chartCLM, pointCLM, gaussianPointCLM, actualToNativeCLM,
        ActualQuasilinearInitialProfile.normalIndex]
    · simp [chartCLM, pointCLM, gaussianPointCLM, nativeSpatialCLM, actualToNativeCLM,
        ActualQuasilinearInitialProfile.normalIndex]

private theorem chart_inverse (q : Nat) (p0 : Parameter q) (w : CoefficientBase (Parameter q)) :
    jointChart q p0 (jointInverse q p0 w) = w := by
  change (p0, 0) + chartCLM q (actualToNativeCLM q (w - (p0, 0))) = w
  rw [chart_linear_inverse]
  abel

private theorem chart_zero (q : Nat) (p0 : Parameter q) : jointChart q p0 0 = (p0, 0) := by
  simp only [jointChart, map_zero, add_zero]

private theorem source_zero (q : Nat) (p0 : Parameter q) : sourceBase q p0 0 = (p0, 0) := by
  simp only [sourceBase, map_zero, chart_zero]

private theorem chart_analytic (q : Nat) (p0 : Parameter q) (x : NativePoint q) :
    AnalyticAt ℂ (jointChart q p0) x :=
  analyticAt_const.fun_add ((chartCLM q).analyticAt x)

private theorem chart_hasFDerivAt (q : Nat) (p0 : Parameter q) (x : NativePoint q) :
    HasFDerivAt (jointChart q p0) (chartCLM q) x := by
  exact ((chartCLM q).hasFDerivAt (x := x)).const_add (p0, 0)

private theorem chart_normal (q : Nat) :
    chartCLM q (Pi.single (ActualQuasilinearInitialProfile.normalIndex (q + 1) 3) (1 : ℂ)) =
      (0, ActualGaussianFirstOrderSystem.direction 0) := by
  rw [← (pullback_directions q).1, chart_linear_inverse]

private theorem chart_tangent (q : Nat) (a : SpatialIndex) :
    chartCLM q (Pi.single (ActualQuasilinearInitialProfile.tangentIndex (q + 1) 3 a) (1 : ℂ)) =
      (0, ActualGaussianFirstOrderSystem.direction a.succ) := by
  rw [← (pullback_directions q).2 a, chart_linear_inverse]

private theorem chart_time (q : Nat) (p0 : Parameter q) (x : NativePoint q) :
    (jointChart q p0 x).2 (chartIndex 0) =
      x (ActualQuasilinearInitialProfile.normalIndex (q + 1) 3) := by
  simp [jointChart, chartCLM, pointCLM, gaussianPointCLM]

private theorem joint_partial_analytic {q : Nat} {F : CoefficientBase (Parameter q) → ℂ}
    {w : CoefficientBase (Parameter q)} (hF : AnalyticAt ℂ F w) (a : Fin 4) :
    AnalyticAt ℂ (fun v : CoefficientBase (Parameter q) =>
      chartPartial a (fun y => F (v.1, y)) v.2) w := by
  simpa only [chartPartial, MultiParameterNativeJets.coordinatePartial] using!
    MultiParameterNativeJets.analyticAt_coordinatePartial hF (chartIndex a)

private theorem joint_partial_fderiv {q : Nat} {F : CoefficientBase (Parameter q) → ℂ}
    {w : CoefficientBase (Parameter q)} (hF : AnalyticAt ℂ F w) (a : Fin 4) :
    chartPartial a (fun y => F (w.1, y)) w.2 =
      fderiv ℂ F w (0, ActualGaussianFirstOrderSystem.direction a) := by
  simpa only [chartPartial, MultiParameterNativeJets.coordinatePartial,
    MultiParameterNativeJets.coordinateDirection, ActualGaussianFirstOrderSystem.direction,
    DirectionalDerivatives.directional] using!
      MultiParameterNativeJets.coordinatePartial_eq_directional hF (chartIndex a)

private theorem native_derivative {q : Nat} (p0 : Parameter q)
    {F : CoefficientBase (Parameter q) → ℂ} {x : NativePoint q}
    (hF : AnalyticAt ℂ F (jointChart q p0 x)) :
    fderiv ℂ (fun y => F (jointChart q p0 y)) x
        (Pi.single (ActualQuasilinearInitialProfile.normalIndex (q + 1) 3) (1 : ℂ)) =
        chartPartial 0 (fun y => F ((jointChart q p0 x).1, y)) (jointChart q p0 x).2 ∧
      ∀ a : SpatialIndex, fderiv ℂ (fun y => F (jointChart q p0 y)) x
        (Pi.single (ActualQuasilinearInitialProfile.tangentIndex (q + 1) 3 a) (1 : ℂ)) =
        chartPartial a.succ (fun y => F ((jointChart q p0 x).1, y)) (jointChart q p0 x).2 := by
  have he : HasFDerivAt (fun y : NativePoint q => F (jointChart q p0 y))
      ((fderiv ℂ F (jointChart q p0 x)).comp (chartCLM q)) x :=
    hF.differentiableAt.hasFDerivAt.comp x (chart_hasFDerivAt q p0 x)
  constructor
  · rw [he.fderiv, ContinuousLinearMap.comp_apply, chart_normal]
    exact (joint_partial_fderiv hF 0).symm
  · intro a
    rw [he.fderiv, ContinuousLinearMap.comp_apply, chart_tangent]
    exact (joint_partial_fderiv hF a.succ).symm

private theorem joint_extrinsic_analytic {q : Nat}
    (gamma : CoefficientBase (Parameter q) → SpatialMatrix) {w : CoefficientBase (Parameter q)}
    (hg : ∀ i j, AnalyticAt ℂ (fun v => gamma v i j) w) (i j : SpatialIndex) :
    AnalyticAt ℂ (fun v : CoefficientBase (Parameter q) =>
      extrinsic (fun y => gamma (v.1, y)) v.2 i j) w := by
  change AnalyticAt ℂ (fun v : CoefficientBase (Parameter q) => (1 / 2 : ℂ) *
    chartPartial 0 (fun y => gamma (v.1, y) i j) v.2) w
  exact analyticAt_const.fun_mul (joint_partial_analytic (hg i j) 0)

private theorem joint_raisedK_analytic {q : Nat}
    (gamma : CoefficientBase (Parameter q) → SpatialMatrix) {w : CoefficientBase (Parameter q)}
    (hg : ∀ i j, AnalyticAt ℂ (fun v => gamma v i j) w) (hd : (gamma w).det ≠ 0)
    (i j : SpatialIndex) : AnalyticAt ℂ (fun v : CoefficientBase (Parameter q) =>
      raisedK (fun y => gamma (v.1, y)) v.2 i j) w := by
  unfold raisedK
  apply Finset.analyticAt_fun_sum Finset.univ
  intro k _
  exact (AnalyticMatrixInverse.analyticAt_inverse_component gamma hg hd i k).fun_mul
    (joint_extrinsic_analytic gamma hg j k)

private theorem joint_tau_analytic {q : Nat}
    (gamma : CoefficientBase (Parameter q) → SpatialMatrix) {w : CoefficientBase (Parameter q)}
    (hg : ∀ i j, AnalyticAt ℂ (fun v => gamma v i j) w) (hd : (gamma w).det ≠ 0) :
    AnalyticAt ℂ (fun v : CoefficientBase (Parameter q) =>
      tau (fun y => gamma (v.1, y)) v.2) w := by
  unfold tau
  apply Finset.analyticAt_fun_sum Finset.univ
  intro i _
  exact joint_raisedK_analytic gamma hg hd i i

/-- Literal homogeneous zeroth-order coefficients, computed from SAME gamma. -/
def zerothRhs (q : Nat) (p0 : Parameter q)
    (gamma : CoefficientBase (Parameter q) → SpatialMatrix) (i : Fin 4)
    (s : PropagationSource q) : ℂ :=
  let w := sourceBase q p0 s
  let g : SpatialField := fun y => gamma (w.1, y)
  Fin.cases
    (-2 * tau g w.2 * s (.inr 0) -
      2 * ∑ a : SpatialIndex, ∑ b : SpatialIndex, (gamma w)⁻¹ a b *
        (∑ k : SpatialIndex, spatialConnection g w.2 a b k * s (.inr k.succ)))
    (fun l => -tau g w.2 * s (.inr l.succ)) i

def gradientRhs (q : Nat) (p0 : Parameter q)
    (gamma : CoefficientBase (Parameter q) → SpatialMatrix)
    (i j : Fin 4) (a : Fin 3) (s : PropagationSource q) : ℂ :=
  Fin.cases
    (Fin.cases 0 (fun k => 2 * (gamma (sourceBase q p0 s))⁻¹ a k) j)
    (fun l => Fin.cases (if l = a then (1 / 2 : ℂ) else 0) (fun _ => 0) j) i

def nativeResidual (q : Nat) (p0 : Parameter q)
    (H : CoefficientBase (Parameter q) → ℂ)
    (M : CoefficientBase (Parameter q) → SpatialVector) (i : Fin 4) (x : NativePoint q) : ℂ :=
  Fin.cases (H (jointChart q p0 x)) (fun j => M (jointChart q p0 x) j) i

/-- The computed actual Gaussian propagation PDE. It is an explicit
upstream condition; contracted Bianchi is not an input hidden in a field. -/
def Propagation (q : Nat) (gamma : CoefficientBase (Parameter q) → SpatialMatrix)
    (H : CoefficientBase (Parameter q) → ℂ)
    (M : CoefficientBase (Parameter q) → SpatialVector)
    (w : CoefficientBase (Parameter q)) : Prop :=
  let g : SpatialField := fun y => gamma (w.1, y)
  chartPartial 0 (fun y => H (w.1, y)) w.2 =
      2 * (∑ a : SpatialIndex, ∑ b : SpatialIndex, (gamma w)⁻¹ a b *
        (chartPartial a.succ (fun y => M (w.1, y) b) w.2 -
          ∑ k : SpatialIndex, spatialConnection g w.2 a b k * M w k)) -
        2 * tau g w.2 * H w ∧
  ∀ i : SpatialIndex, chartPartial 0 (fun y => M (w.1, y) i) w.2 =
    chartPartial i.succ (fun y => H (w.1, y)) w.2 / 2 - tau g w.2 * M w i

private theorem source_projection (q : Nat) (p0 : Parameter q)
    (U : Fin 4 → NativePoint q → ℂ) (x : NativePoint q) :
    sourceBase q p0 (CKActualQuasilinearPDEGerm.sourceTuple (q + 1) 3 4 U x) =
      jointChart q p0 x := by
  apply congrArg (jointChart q p0)
  funext a
  simp only [sourceNativeCLM, ContinuousLinearMap.coe_pi', ContinuousLinearMap.proj_apply,
    CKActualQuasilinearPDEGerm.sourceTuple, Equiv.symm_apply_apply]

private theorem rhs_components (q : Nat) (p0 : Parameter q)
    (gamma : CoefficientBase (Parameter q) → SpatialMatrix)
    (U : Fin 4 → NativePoint q → ℂ) (x : NativePoint q)
    (D : Fin 4 → SpatialIndex → ℂ) (i : Fin 4) :
    zerothRhs q p0 gamma i (CKActualQuasilinearPDEGerm.sourceTuple (q + 1) 3 4 U x) +
      (∑ j : Fin 4, ∑ a : Fin 3,
        gradientRhs q p0 gamma i j a (CKActualQuasilinearPDEGerm.sourceTuple (q + 1) 3 4 U x) * D j a) =
      let w := jointChart q p0 x
      let g : SpatialField := fun y => gamma (w.1, y)
      Fin.cases
        (2 * (∑ a : SpatialIndex, ∑ b : SpatialIndex, (gamma w)⁻¹ a b *
          (D b.succ a - ∑ k : SpatialIndex, spatialConnection g w.2 a b k * U k.succ x)) -
            2 * tau g w.2 * U 0 x)
        (fun l => D 0 l / 2 - tau g w.2 * U l.succ x) i := by
  simp only [zerothRhs, gradientRhs, source_projection,
    CKActualQuasilinearPDEGerm.sourceTuple]
  refine Fin.cases ?_ (fun l => ?_) i
  · simp only [Fin.cases_zero, Fin.cases_succ, Fin.sum_univ_succ]
    ring
  · simp only [Fin.cases_succ]
    fin_cases l <;>
      norm_num [Fin.sum_univ_succ, Fin.cases_zero, Fin.cases_succ] <;> ring

private theorem analytic_source_data (q : Nat) (p0 : Parameter q)
    (gamma : CoefficientBase (Parameter q) → SpatialMatrix)
    (hg : ∀ i j, AnalyticAt ℂ (fun v => gamma v i j) (p0, 0))
    (hd : (gamma (p0, 0)).det ≠ 0) :
    (∀ i, AnalyticAt ℂ (zerothRhs q p0 gamma i) 0) ∧
      ∀ i j a, AnalyticAt ℂ (gradientRhs q p0 gamma i j a) 0 := by
  have hBase : AnalyticAt ℂ (sourceBase q p0) 0 :=
    (chart_analytic q p0 (sourceNativeCLM q 0)).comp
      (f := sourceNativeCLM q) ((sourceNativeCLM q).analyticAt 0)
  have hG (i j : SpatialIndex) : AnalyticAt ℂ
      (fun s => (gamma (sourceBase q p0 s))⁻¹ i j) 0 := by
    have h : AnalyticAt ℂ (fun v => (gamma v)⁻¹ i j) (sourceBase q p0 0) := by
      rw [source_zero]
      exact AnalyticMatrixInverse.analyticAt_inverse_component gamma hg hd i j
    exact h.comp (f := sourceBase q p0) hBase
  have hC (i j k : SpatialIndex) : AnalyticAt ℂ (fun s =>
      spatialConnection (fun y => gamma ((sourceBase q p0 s).1, y))
        (sourceBase q p0 s).2 i j k) 0 := by
    have h : AnalyticAt ℂ (fun v : CoefficientBase (Parameter q) =>
        spatialConnection (fun y => gamma (v.1, y)) v.2 i j k) (sourceBase q p0 0) := by
      rw [source_zero]
      exact analyticAt_joint_spatialConnection (fun p y => gamma (p, y)) hg hd i j k
    exact h.comp (f := sourceBase q p0) hBase
  have hT : AnalyticAt ℂ (fun s => tau (fun y => gamma ((sourceBase q p0 s).1, y))
      (sourceBase q p0 s).2) 0 := by
    have h : AnalyticAt ℂ (fun v : CoefficientBase (Parameter q) =>
        tau (fun y => gamma (v.1, y)) v.2) (sourceBase q p0 0) := by
      rw [source_zero]
      exact joint_tau_analytic gamma hg hd
    exact h.comp (f := sourceBase q p0) hBase
  have hS (i : Fin 4) : AnalyticAt ℂ (fun s : PropagationSource q => s (.inr i)) 0 := by
    apply
      ((ContinuousLinearMap.proj (R := ℂ)
        (Sum.inr i : Option (Fin (q + 1) ⊕ Fin 3) ⊕ Fin 4) :
        PropagationSource q →L[ℂ] ℂ).analyticAt (0 : PropagationSource q)).congr
    filter_upwards [] with s
    exact ContinuousLinearMap.proj_apply _ s
  constructor
  · intro i
    refine Fin.cases ?_ (fun l => ?_) i
    · apply (((analyticAt_const.fun_mul hT).fun_mul (hS 0)).fun_sub
        (analyticAt_const.fun_mul ?_))
      apply Finset.analyticAt_fun_sum Finset.univ
      intro a _
      apply Finset.analyticAt_fun_sum Finset.univ
      intro b _
      apply (hG a b).fun_mul
      apply Finset.analyticAt_fun_sum Finset.univ
      intro k _
      exact (hC a b k).fun_mul (hS k.succ)
    · exact hT.neg.fun_mul (hS l.succ)
  · intro i j a
    refine Fin.cases ?_ (fun l => ?_) i
    · refine Fin.cases ?_ (fun k => ?_) j
      · exact analyticAt_const
      · exact analyticAt_const.fun_mul (hG a k)
    · refine Fin.cases ?_ (fun _ => ?_) j <;> exact analyticAt_const

/-- Joint finite-parameter uniqueness, with ONE original-Pi ball. The actual
gamma supplies all coefficient analyticity. Only the displayed computed
propagation PDE and zero initial plane are upstream mathematical conditions. -/
theorem joint_zero_germ_of_propagation (q : Nat) (p0 : Parameter q)
    (gamma : CoefficientBase (Parameter q) → SpatialMatrix)
    (hg : ∀ i j, AnalyticAt ℂ (fun v => gamma v i j) (p0, 0))
    (hd : (gamma (p0, 0)).det ≠ 0)
    (H : CoefficientBase (Parameter q) → ℂ) (M : CoefficientBase (Parameter q) → SpatialVector)
    (hH : AnalyticAt ℂ H (p0, 0))
    (hM : ∀ i, AnalyticAt ℂ (fun v => M v i) (p0, 0))
    (hPlane : ∀ᶠ w in 𝓝 ((p0, 0) : CoefficientBase (Parameter q)),
      w.2 (chartIndex 0) = 0 → H w = 0 ∧ ∀ i, M w i = 0)
    (hProp : ∀ᶠ w in 𝓝 ((p0, 0) : CoefficientBase (Parameter q)), Propagation q gamma H M w) :
    ((fun w : CoefficientBase (Parameter q) => (H w, M w)) =ᶠ[𝓝 (p0, 0)]
      (fun _ => (0, 0))) ∧
    ∃ r : ℝ, 0 < r ∧ ∀ w ∈ Metric.ball ((p0, 0) : CoefficientBase (Parameter q)) r,
      H w = 0 ∧ ∀ i, M w i = 0 := by
  let U := nativeResidual q p0 H M
  have hT : Tendsto (jointChart q p0) (𝓝 (0 : NativePoint q)) (𝓝 (p0, 0)) := by
    simpa only [chart_zero] using (chart_analytic q p0 0).continuousAt.tendsto
  have hU (i : Fin 4) : AnalyticAt ℂ (U i) 0 := by
    have hH' : AnalyticAt ℂ H (jointChart q p0 0) := by rw [chart_zero]; exact hH
    have hM' (j : SpatialIndex) : AnalyticAt ℂ (fun v => M v j) (jointChart q p0 0) := by
      rw [chart_zero]; exact hM j
    refine Fin.cases ?_ (fun j => ?_) i
    · exact hH'.comp (f := jointChart q p0) (chart_analytic q p0 0)
    · exact (hM' j).comp (f := jointChart q p0) (chart_analytic q p0 0)
  have hPU (i : Fin 4) : ∀ᶠ x in 𝓝 (0 : NativePoint q),
      x (ActualQuasilinearInitialProfile.normalIndex (q + 1) 3) = 0 → U i x = 0 := by
    filter_upwards [hT.eventually hPlane] with x hx
    intro hn
    have hz := hx ((chart_time q p0 x).trans hn)
    exact Fin.cases hz.1 (fun j => hz.2 j) i
  have hNear : ∀ᶠ w in 𝓝 ((p0, 0) : CoefficientBase (Parameter q)),
      AnalyticAt ℂ H w ∧ (∀ i, AnalyticAt ℂ (fun v => M v i) w) ∧ Propagation q gamma H M w := by
    filter_upwards [hH.eventually_analyticAt,
      Filter.eventually_all.mpr (fun i => (hM i).eventually_analyticAt), hProp] with w hh hm hp
    exact ⟨hh, hm, hp⟩
  have hPDE (i : Fin 4) :
      (fun x => fderiv ℂ (U i) x
        (Pi.single (ActualQuasilinearInitialProfile.normalIndex (q + 1) 3) (1 : ℂ))) =ᶠ[𝓝 0]
      (fun x => zerothRhs q p0 gamma i (CKActualQuasilinearPDEGerm.sourceTuple (q + 1) 3 4 U x) +
        ∑ j : Fin 4, ∑ a : Fin 3,
          gradientRhs q p0 gamma i j a (CKActualQuasilinearPDEGerm.sourceTuple (q + 1) 3 4 U x) *
            fderiv ℂ (U j) x
              (Pi.single (ActualQuasilinearInitialProfile.tangentIndex (q + 1) 3 a) (1 : ℂ))) := by
    filter_upwards [hT.eventually hNear] with x hx
    obtain ⟨hh, hm, hp⟩ := hx
    let w := jointChart q p0 x
    let D : Fin 4 → SpatialIndex → ℂ := fun j a => Fin.cases
      (chartPartial a.succ (fun y => H (w.1, y)) w.2)
      (fun k => chartPartial a.succ (fun y => M (w.1, y) k) w.2) j
    have hTang (j : Fin 4) (a : Fin 3) : fderiv ℂ (U j) x
        (Pi.single (ActualQuasilinearInitialProfile.tangentIndex (q + 1) 3 a) (1 : ℂ)) = D j a := by
      refine Fin.cases ?_ (fun k => ?_) j
      · exact (native_derivative p0 hh).2 a
      · exact (native_derivative p0 (hm k)).2 a
    have hNormal : fderiv ℂ (U i) x
        (Pi.single (ActualQuasilinearInitialProfile.normalIndex (q + 1) 3) (1 : ℂ)) =
        Fin.cases (chartPartial 0 (fun y => H (w.1, y)) w.2)
          (fun k => chartPartial 0 (fun y => M (w.1, y) k) w.2) i := by
      refine Fin.cases ?_ (fun k => ?_) i
      · exact (native_derivative p0 hh).1
      · exact (native_derivative p0 (hm k)).1
    rw [hNormal]
    simp_rw [hTang]
    rw [rhs_components]
    refine Fin.cases ?_ (fun l => ?_) i
    · simpa only [D, U, nativeResidual, Fin.cases_zero, Fin.cases_succ] using hp.1
    · simpa only [D, U, nativeResidual, Fin.cases_zero, Fin.cases_succ] using hp.2 l
  obtain ⟨hF0, hA⟩ := analytic_source_data q p0 gamma hg hd
  have hZeroPDE (i : Fin 4) :
      (fun x => fderiv ℂ (fun _ : NativePoint q => (0 : ℂ)) x
        (Pi.single (ActualQuasilinearInitialProfile.normalIndex (q + 1) 3) (1 : ℂ))) =ᶠ[𝓝 0]
      (fun x => zerothRhs q p0 gamma i
          (CKActualQuasilinearPDEGerm.sourceTuple (q + 1) 3 4 (fun _ _ => 0) x) +
        ∑ j : Fin 4, ∑ a : Fin 3,
          gradientRhs q p0 gamma i j a
            (CKActualQuasilinearPDEGerm.sourceTuple (q + 1) 3 4 (fun _ _ => 0) x) *
            fderiv ℂ (fun _ : NativePoint q => (0 : ℂ)) x
              (Pi.single (ActualQuasilinearInitialProfile.tangentIndex (q + 1) 3 a) (1 : ℂ))) := by
    apply Filter.Eventually.of_forall
    intro x
    refine Fin.cases ?_ (fun l => ?_) i <;>
      simp [zerothRhs, CKActualQuasilinearPDEGerm.sourceTuple]
  have hEq := CKActualQuasilinearPDEGerm.actual_analytic_germ_unique (q + 1) 3 4
    (zerothRhs q p0 gamma) (gradientRhs q p0 gamma) hF0 hA U (fun _ _ => 0) hU
    (fun _ => analyticAt_const) hPU
    (fun _ => Filter.Eventually.of_forall (fun _ _ => rfl)) hPDE hZeroPDE
  have hTi : Tendsto (jointInverse q p0) (𝓝 ((p0, 0) : CoefficientBase (Parameter q)))
      (𝓝 (0 : NativePoint q)) := by
    have ha : AnalyticAt ℂ (jointInverse q p0) (p0, 0) :=
      ((actualToNativeCLM q).analyticAt _).comp
        (f := fun w : CoefficientBase (Parameter q) => w - (p0, 0))
        (analyticAt_id.sub analyticAt_const)
    simpa only [jointInverse, sub_self, map_zero] using ha.continuousAt.tendsto
  have hZero : (fun w : CoefficientBase (Parameter q) => (H w, M w)) =ᶠ[𝓝 (p0, 0)]
      (fun _ => (0, 0)) := by
    filter_upwards [hEq.comp_tendsto hTi] with w hw
    apply Prod.ext
    · simpa only [Function.comp_apply, U, nativeResidual, Fin.cases_zero, chart_inverse] using congrFun hw 0
    · ext i
      simpa only [Function.comp_apply, U, nativeResidual, Fin.cases_succ, chart_inverse, Pi.zero_apply] using
        congrFun hw i.succ
  obtain ⟨r, hr, hBall⟩ := Metric.mem_nhds_iff.mp hZero
  refine ⟨hZero, r, hr, ?_⟩
  intro w hw
  exact ⟨congrArg Prod.fst (hBall hw), fun i => congrFun (congrArg Prod.snd (hBall hw)) i⟩

private theorem joint_connection_analytic {q : Nat}
    (gamma : CoefficientBase (Parameter q) → SpatialMatrix) {w : CoefficientBase (Parameter q)}
    (hg : ∀ i j, AnalyticAt ℂ (fun v => gamma v i j) w) (hd : (gamma w).det ≠ 0)
    (a b c : Fin 4) : AnalyticAt ℂ (fun v : CoefficientBase (Parameter q) =>
      chartConnection (fun y => gamma (v.1, y)) v.2 a b c) w := by
  refine Fin.cases ?_ (fun i => ?_) a
  · refine Fin.cases ?_ (fun j => ?_) b
    · simp_rw [chartConnection_time_time]; exact analyticAt_const
    · refine Fin.cases ?_ (fun k => ?_) c
      · simp_rw [chartConnection_time_spatial_time]; exact analyticAt_const
      · simp_rw [chartConnection_time_spatial_spatial]
        exact joint_raisedK_analytic gamma hg hd k j
  · refine Fin.cases ?_ (fun j => ?_) b
    · refine Fin.cases ?_ (fun k => ?_) c
      · simp_rw [chartConnection_spatial_time_time]; exact analyticAt_const
      · simp_rw [chartConnection_spatial_time_spatial]
        exact joint_raisedK_analytic gamma hg hd k i
    · refine Fin.cases ?_ (fun k => ?_) c
      · simp_rw [chartConnection_spatial_spatial_time]
        exact joint_extrinsic_analytic gamma hg i j
      · exact analyticAt_joint_spatialConnection (fun p y => gamma (p, y)) hg hd i j k

private theorem joint_ricci_analytic {q : Nat}
    (gamma : CoefficientBase (Parameter q) → SpatialMatrix) {w : CoefficientBase (Parameter q)}
    (hg : ∀ i j, AnalyticAt ℂ (fun v => gamma v i j) w) (hd : (gamma w).det ≠ 0)
    (b c : Fin 4) : AnalyticAt ℂ (fun v : CoefficientBase (Parameter q) =>
      coordinateRicci (fun y => gamma (v.1, y)) v.2 b c) w := by
  have hR (a b c d : Fin 4) : AnalyticAt ℂ (fun v : CoefficientBase (Parameter q) =>
      chartRaisedCurvature (fun y => gamma (v.1, y)) v.2 a b c d) w := by
    simp_rw [chartRaisedCurvature_eq]
    apply ((joint_partial_analytic (joint_connection_analytic gamma hg hd b c d) a).fun_sub
      (joint_partial_analytic (joint_connection_analytic gamma hg hd a c d) b)).fun_add
    apply Finset.analyticAt_fun_sum Finset.univ
    intro n _
    exact ((joint_connection_analytic gamma hg hd a n d).fun_mul
      (joint_connection_analytic gamma hg hd b c n)).fun_sub
        ((joint_connection_analytic gamma hg hd b n d).fun_mul
          (joint_connection_analytic gamma hg hd a c n))
  have hTrace : AnalyticAt ℂ (fun v : CoefficientBase (Parameter q) =>
      ∑ a : Fin 4, chartRaisedCurvature (fun y => gamma (v.1, y)) v.2 a b c a) w := by
    apply Finset.analyticAt_fun_sum Finset.univ
    intro a _
    exact hR a b c a
  apply hTrace.congr
  filter_upwards [(AnalyticMatrixInverse.analyticAt_det gamma hg).continuousAt.eventually_ne hd]
    with v hv
  exact (coordinateRicci_eq_trace (fun y => gamma (v.1, y)) v.2 hv b c).symm

def actualH (q : Nat) (gamma : CoefficientBase (Parameter q) → SpatialMatrix)
    (Lambda : Parameter q → ℂ) (w : CoefficientBase (Parameter q)) : ℂ :=
  hamiltonian (fun y => gamma (w.1, y)) (Lambda w.1) w.2

def actualM (q : Nat) (gamma : CoefficientBase (Parameter q) → SpatialMatrix)
    (w : CoefficientBase (Parameter q)) : SpatialVector :=
  momentum (fun y => gamma (w.1, y)) w.2

/-- The same actual joint H/M,with their analyticity derived from gamma and
analytic parameter-only Lambda. Bianchi-to-Propagation remains upstream. -/
theorem actual_residual_zero_on_joint_ball (q : Nat) (p0 : Parameter q)
    (gamma : CoefficientBase (Parameter q) → SpatialMatrix) (Lambda : Parameter q → ℂ)
    (hg : ∀ i j, AnalyticAt ℂ (fun v => gamma v i j) (p0, 0))
    (hd : (gamma (p0, 0)).det ≠ 0) (hLambda : AnalyticAt ℂ Lambda p0)
    (hPlane : ∀ᶠ w in 𝓝 ((p0, 0) : CoefficientBase (Parameter q)),
      w.2 (chartIndex 0) = 0 → actualH q gamma Lambda w = 0 ∧ ∀ i, actualM q gamma w i = 0)
    (hProp : ∀ᶠ w in 𝓝 ((p0, 0) : CoefficientBase (Parameter q)),
      Propagation q gamma (actualH q gamma Lambda) (actualM q gamma) w) :
    ((fun w : CoefficientBase (Parameter q) => (actualH q gamma Lambda w, actualM q gamma w))
      =ᶠ[𝓝 (p0, 0)] (fun _ => (0, 0))) ∧
    ∃ r : ℝ, 0 < r ∧ ∀ w ∈ Metric.ball ((p0, 0) : CoefficientBase (Parameter q)) r,
      actualH q gamma Lambda w = 0 ∧ ∀ i, actualM q gamma w i = 0 := by
  have hH : AnalyticAt ℂ (actualH q gamma Lambda) (p0, 0) :=
    (joint_ricci_analytic gamma hg hd 0 0).fun_add
      (hLambda.comp (f := fun w : CoefficientBase (Parameter q) => w.1) analyticAt_fst)
  have hM (i : SpatialIndex) : AnalyticAt ℂ (fun w => actualM q gamma w i) (p0, 0) :=
    joint_ricci_analytic gamma hg hd 0 i.succ
  exact joint_zero_germ_of_propagation q p0 gamma hg hd
    (actualH q gamma Lambda) (actualM q gamma) hH hM hPlane hProp

end ProjectiveTwistorEinsteinGerms.ActualGaussianJointPropagation


namespace ProjectiveTwistorEinsteinGerms.ActualGaussianEinsteinFromResiduals

open FixedTangent PlaneWaves CoordinateFields CKConstraintNormal
open GaussianCoordinateResidual GaussianCoordinateConnection GaussianCoordinateRicci
open GaussianSpatialEvolution
open scoped BigOperators Topology Matrix.Norms.Elementwise
open Filter

/-- Recombine actual H=0,M=0 and actual spatial Einstein into ALL four-by-four
coordinate Einstein components,using metric-derived full Ricci symmetry. -/
theorem coordinate_einstein_of_residuals (gamma : SpatialField) (Lambda : ℂ) (x : Point)
    (hgamma : ∀ i j, AnalyticAt ℂ (fun y => gamma y i j) x)
    (hdet : (gamma x).det ≠ 0)
    (hSym : ∀ᶠ y in 𝓝 x, ∀ i j, gamma y i j = gamma y j i)
    (hSpatial : ∀ i j, coordinateRicci gamma x i.succ j.succ = Lambda * gamma x i j)
    (hH : hamiltonian gamma Lambda x = 0)
    (hM : ∀ i, momentum gamma x i = 0) :
    ∀ a b : Fin 4, coordinateRicci gamma x a b = Lambda * blockMetric (gamma x) a b := by
  have hRic := ActualGaussianRicciSymmetry.coordinateRicci_symmetric_at
    gamma x hgamma hdet hSym
  intro a b
  refine Fin.cases ?_ (fun i => ?_) a
  · refine Fin.cases ?_ (fun j => ?_) b
    · change coordinateRicci gamma x 0 0 = Lambda * (-1)
      change coordinateRicci gamma x 0 0 + Lambda = 0 at hH
      linear_combination hH
    · simpa only [momentum, blockMetric_time_spatial, mul_zero] using hM j
  · refine Fin.cases ?_ (fun j => ?_) b
    · calc
        _ = coordinateRicci gamma x 0 i.succ := hRic i.succ 0
        _ = 0 := hM i
        _ = _ := by simp only [blockMetric_spatial_time, mul_zero]
    · exact hSpatial i j

/-- Return to the original Index-labelled metric and ordinary actual LC
Ricci,not merely a renamed four-component tensor. -/
theorem einstein_of_residuals (gamma : SpatialField) (Lambda : ℂ) (x : Point)
    (hgamma : ∀ i j, AnalyticAt ℂ (fun y => gamma y i j) x)
    (hdet : (gamma x).det ≠ 0)
    (hSym : ∀ᶠ y in 𝓝 x, ∀ i j, gamma y i j = gamma y j i)
    (hSpatial : ∀ i j, coordinateRicci gamma x i.succ j.succ = Lambda * gamma x i j)
    (hH : hamiltonian gamma Lambda x = 0)
    (hM : ∀ i, momentum gamma x i = 0) :
    ∀ a b : Index,
      WaveMetricGeometry.ricci (GaussianCoordinateResidual.metric gamma) (inverse gamma) x a b =
        Lambda * GaussianCoordinateResidual.metric gamma x a b := by
  have h := coordinate_einstein_of_residuals gamma Lambda x hgamma hdet hSym hSpatial hH hM
  intro a b
  obtain ⟨i,rfl⟩ := chartIndex.surjective a
  obtain ⟨j,rfl⟩ := chartIndex.surjective b
  change coordinateRicci gamma x i j =
    Lambda * chartMatrix (GaussianCoordinateResidual.metric gamma x) i j
  rw [chart_metric]
  exact h i j

end ProjectiveTwistorEinsteinGerms.ActualGaussianEinsteinFromResiduals


namespace ProjectiveTwistorEinsteinGerms.ActualGaussianBianchiContractions

open FixedTangent PlaneWaves CoordinateFields CKConstraintNormal
open GaussianCoordinateResidual GaussianCoordinateConnection GaussianCoordinateRicci
open ActualGaussianContractedBianchi ActualGaussianDifferentialBianchi
open scoped BigOperators Topology Matrix.Norms.Elementwise
open Filter

/-- Actual lower-two-slot covariant derivative of the SAME coordinate Ricci. -/
def ricciDerivative (gamma : SpatialField) (x : Point) (a b d : Fin 4) : ℂ :=
  covariantTensorDerivative gamma (fun y => coordinateRicci gamma y) a x b d

/-- Actual Einstein divergence,with the SAME metric/inverse/Ricci and two
lower-slot corrections. This unfolds to the old conditional658 expression. -/
def actualEinsteinDivergence (gamma : SpatialField) (Lambda : ℂ) (x : Point) (b : Fin 4) : ℂ :=
  ∑ a : Fin 4, ∑ c : Fin 4, blockMetric ((gamma x)⁻¹) a c *
    covariantTensorDerivative gamma
      (fun y => chartMatrix (einsteinResidual gamma Lambda y)) a x c b

def ricciDivergence (gamma : SpatialField) (x : Point) (b : Fin 4) : ℂ :=
  ∑ a : Fin 4, ∑ c : Fin 4, blockMetric ((gamma x)⁻¹) a c * ricciDerivative gamma x a c b

private theorem curvature_analytic (gamma : SpatialField) (x : Point)
    (hg : ∀ i j, AnalyticAt ℂ (fun y => gamma y i j) x) (hd : (gamma x).det ≠ 0)
    (a b d e : Fin 4) : AnalyticAt ℂ (fun y => chartRaisedCurvature gamma y a b d e) x := by
  have hc (r s t : Fin 4) := ActualGaussianMixedRicciSymmetry.analytic_connection gamma x hg hd r s t
  simp_rw [chartRaisedCurvature_eq]
  apply ((analyticAt_chartPartial (hc b d e) a).fun_sub
    (analyticAt_chartPartial (hc a d e) b)).fun_add
  apply Finset.analyticAt_fun_sum
  intro n _
  exact ((hc a n e).fun_mul (hc b d n)).fun_sub ((hc b n e).fun_mul (hc a d n))

private theorem partial_ricci_trace (gamma : SpatialField) (x : Point)
    (hg : ∀ i j, AnalyticAt ℂ (fun y => gamma y i j) x) (hd : (gamma x).det ≠ 0)
    (a b d : Fin 4) :
    chartPartial a (fun y => coordinateRicci gamma y b d) x =
      ∑ c : Fin 4, chartPartial a (fun y => chartRaisedCurvature gamma y c b d c) x := by
  have hTrace : (fun y => coordinateRicci gamma y b d) =ᶠ[𝓝 x]
      (fun y => ∑ c : Fin 4, chartRaisedCurvature gamma y c b d c) := by
    filter_upwards [(AnalyticMatrixInverse.analyticAt_det gamma hg).continuousAt.eventually_ne hd]
      with y hy
    exact coordinateRicci_eq_trace gamma y hy b d
  rw [ActualGaussianHolonomicity.partial_congr hTrace a]
  exact (HasDerivAt.fun_sum (u := Finset.univ) (fun c _ =>
    ActualGaussianHolonomicity.line_hasDerivAt (curvature_analytic gamma x hg hd c b d c) a)).deriv

private theorem trace_covariant_curvature (gamma : SpatialField) (x : Point)
    (hg : ∀ i j, AnalyticAt ℂ (fun y => gamma y i j) x) (hd : (gamma x).det ≠ 0)
    (a b d : Fin 4) :
    (∑ c : Fin 4, covariantRaisedCurvatureDerivative gamma x a c b d c) =
      ricciDerivative gamma x a b d := by
  have hCancel : (∑ c : Fin 4, ∑ n : Fin 4,
      chartConnection gamma x a c n * chartRaisedCurvature gamma x n b d c) =
      ∑ c : Fin 4, ∑ n : Fin 4,
        chartConnection gamma x a n c * chartRaisedCurvature gamma x c b d n :=
    Finset.sum_comm
  have hB : (∑ c : Fin 4, ∑ n : Fin 4,
      chartConnection gamma x a b n * chartRaisedCurvature gamma x c n d c) =
      ∑ n : Fin 4, chartConnection gamma x a b n * coordinateRicci gamma x n d := by
    rw [Finset.sum_comm]
    simp_rw [coordinateRicci_eq_trace gamma x hd]
    simp only [Finset.mul_sum]
  have hD : (∑ c : Fin 4, ∑ n : Fin 4,
      chartConnection gamma x a d n * chartRaisedCurvature gamma x c b n c) =
      ∑ n : Fin 4, chartConnection gamma x a d n * coordinateRicci gamma x b n := by
    rw [Finset.sum_comm]
    simp_rw [coordinateRicci_eq_trace gamma x hd]
    simp only [Finset.mul_sum]
  calc
    _ = (∑ c : Fin 4, chartPartial a (fun y => chartRaisedCurvature gamma y c b d c) x) -
        (∑ n : Fin 4, chartConnection gamma x a b n * coordinateRicci gamma x n d) -
        (∑ n : Fin 4, chartConnection gamma x a d n * coordinateRicci gamma x b n) := by
      unfold covariantRaisedCurvatureDerivative
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
      rw [hCancel, hB, hD]
      ring
    _ = _ := by
      unfold ricciDerivative covariantTensorDerivative
      simp only [Matrix.of_apply]
      rw [partial_ricci_trace gamma x hg hd a b d]

private theorem covariant_curvature_first_skew (gamma : SpatialField) (x : Point)
    (a b c d e : Fin 4) :
    covariantRaisedCurvatureDerivative gamma x a b c d e =
      -covariantRaisedCurvatureDerivative gamma x a c b d e := by
  have hD : chartPartial a (fun y => chartRaisedCurvature gamma y c b d e) x =
      -chartPartial a (fun y => chartRaisedCurvature gamma y b c d e) x := by
    have he : (fun y => chartRaisedCurvature gamma y c b d e) =ᶠ[𝓝 x]
        (fun y => -chartRaisedCurvature gamma y b c d e) :=
      Filter.Eventually.of_forall (fun y => ActualGaussianDifferentialBianchi.raised_skew gamma y c b d e)
    rw [ActualGaussianHolonomicity.partial_congr he a]
    simpa only [chartPartial, neg_one_mul] using
      WaveMetricGeometry.coordPartial_const_mul (-1) (fun y => chartRaisedCurvature gamma y b c d e) x (chartIndex a)
  have hReverse : covariantRaisedCurvatureDerivative gamma x a c b d e =
      -chartPartial a (fun y => chartRaisedCurvature gamma y b c d e) x +
      (∑ n : Fin 4, chartConnection gamma x a c n * chartRaisedCurvature gamma x b n d e) +
      (∑ n : Fin 4, chartConnection gamma x a b n * chartRaisedCurvature gamma x n c d e) +
      (∑ n : Fin 4, chartConnection gamma x a d n * chartRaisedCurvature gamma x b c n e) -
      (∑ n : Fin 4, chartConnection gamma x a n e * chartRaisedCurvature gamma x b c d n) := by
    unfold covariantRaisedCurvatureDerivative
    rw [hD]
    simp_rw [show ∀ n : Fin 4, chartRaisedCurvature gamma x n b d e =
        -chartRaisedCurvature gamma x b n d e from
          fun n => ActualGaussianDifferentialBianchi.raised_skew gamma x n b d e,
      show ∀ n : Fin 4, chartRaisedCurvature gamma x c n d e =
        -chartRaisedCurvature gamma x n c d e from
          fun n => ActualGaussianDifferentialBianchi.raised_skew gamma x c n d e,
      show ∀ n : Fin 4, chartRaisedCurvature gamma x c b n e =
        -chartRaisedCurvature gamma x b c n e from
          fun n => ActualGaussianDifferentialBianchi.raised_skew gamma x c b n e,
      show ∀ n : Fin 4, chartRaisedCurvature gamma x c b d n =
        -chartRaisedCurvature gamma x b c d n from
          fun n => ActualGaussianDifferentialBianchi.raised_skew gamma x c b d n]
    simp only [mul_neg, Finset.sum_neg_distrib]
    ring
  rw [hReverse]
  unfold covariantRaisedCurvatureDerivative
  ring

/-- First ACTUAL contraction: upper output and cyclic direction are traced.
No pair swap,first algebraic Bianchi or Ricci symmetry is assumed. -/
theorem actual_once_contracted_bianchi (gamma : SpatialField) (x : Point)
    (hgamma : ∀ i j, AnalyticAt ℂ (fun y => gamma y i j) x) (hdet : (gamma x).det ≠ 0)
    (hsym : ∀ᶠ y in 𝓝 x, ∀ i j, gamma y i j = gamma y j i) (a b d : Fin 4) :
    (∑ c : Fin 4, covariantRaisedCurvatureDerivative gamma x c a b d c) =
      ricciDerivative gamma x a b d - ricciDerivative gamma x b a d := by
  have hSum := Finset.sum_eq_zero (fun c (_ : c ∈ (Finset.univ : Finset (Fin 4))) =>
    actual_differential_bianchi gamma x hgamma hdet hsym a b c d c)
  have hFirst : (∑ c : Fin 4, covariantRaisedCurvatureDerivative gamma x a b c d c) =
      -ricciDerivative gamma x a b d := by
    simp_rw [covariant_curvature_first_skew gamma x a b]
    rw [Finset.sum_neg_distrib, trace_covariant_curvature gamma x hgamma hdet a b d]
  simp only [Finset.sum_add_distrib] at hSum
  rw [hFirst, trace_covariant_curvature gamma x hgamma hdet b a d] at hSum
  linear_combination hSum

private theorem inverse_curvature_metric_skew (gamma : SpatialField) (x : Point)
    (hg : ∀ i j, AnalyticAt ℂ (fun y => gamma y i j) x) (hd : (gamma x).det ≠ 0)
    (hs : ∀ᶠ y in 𝓝 x, ∀ i j, gamma y i j = gamma y j i) (a b : Fin 4) :
    raisedCurvatureMatrix gamma a b x * blockMetric ((gamma x)⁻¹) +
      blockMetric ((gamma x)⁻¹) * (raisedCurvatureMatrix gamma a b x).transpose = 0 := by
  let R := raisedCurvatureMatrix gamma a b x
  let G := blockMetric (gamma x)
  let I := blockMetric ((gamma x)⁻¹)
  have hGI : G * I = 1 := blockMetric_mul_one _ _
    (Matrix.mul_nonsing_inv (gamma x) (isUnit_iff_ne_zero.mpr hd))
  have hIG : I * G = 1 := blockMetric_mul_one _ _
    (Matrix.nonsing_inv_mul (gamma x) (isUnit_iff_ne_zero.mpr hd))
  have hSkew : R.transpose * G + G * R = 0 :=
    ActualGaussianCurvatureMetricSkew.actual_curvature_metric_skew gamma x hg hd hs a b
  have h1 : I * (R.transpose * G) * I = I * R.transpose := by
    rw [Matrix.mul_assoc, Matrix.mul_assoc, hGI, Matrix.mul_one]
  have h2 : I * (G * R) * I = R * I := by
    rw [← Matrix.mul_assoc I G R, hIG, Matrix.one_mul]
  calc
    _ = I * (R.transpose * G + G * R) * I := by
      rw [Matrix.mul_add, Matrix.add_mul, h1, h2]
      exact add_comm _ _
    _ = 0 := by rw [hSkew, Matrix.mul_zero, Matrix.zero_mul]

/-- Second-trace ALGEBRAIC gate for the SAME actual curvature.
First-direction antisymmetry and actual last-pair metric skew suffice. -/
theorem raised_curvature_inverse_contraction (gamma : SpatialField) (x : Point)
    (hgamma : ∀ i j, AnalyticAt ℂ (fun y => gamma y i j) x) (hdet : (gamma x).det ≠ 0)
    (hsym : ∀ᶠ y in 𝓝 x, ∀ i j, gamma y i j = gamma y j i) (a e : Fin 4) :
    (∑ b : Fin 4, ∑ d : Fin 4,
      blockMetric ((gamma x)⁻¹) b d * chartRaisedCurvature gamma x a b d e) =
      ∑ f : Fin 4, blockMetric ((gamma x)⁻¹) e f * coordinateRicci gamma x a f := by
  let I := blockMetric ((gamma x)⁻¹)
  have hISym (b d : Fin 4) : I b d = I d b :=
    ActualGaussianContractedBianchi.block_sym ((gamma x)⁻¹)
      (ActualGaussianMixedRicciSymmetry.inverse_sym (gamma x) hsym.self_of_nhds) b d
  have hEntry (b : Fin 4) :
      (∑ d : Fin 4, I b d * chartRaisedCurvature gamma x a b d e) +
      (∑ f : Fin 4, I e f * chartRaisedCurvature gamma x a b f b) = 0 := by
    have h := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℂ => M e b)
      (inverse_curvature_metric_skew gamma x hgamma hdet hsym a b)
    have hFirst : (∑ d : Fin 4, raisedCurvatureMatrix gamma a b x e d * I d b) =
        ∑ d : Fin 4, I b d * chartRaisedCurvature gamma x a b d e := by
      apply Finset.sum_congr rfl; intro d _
      rw [hISym d b]
      change chartRaisedCurvature gamma x a b d e * I b d = _
      ring
    change (∑ d : Fin 4, raisedCurvatureMatrix gamma a b x e d * I d b) +
      (∑ f : Fin 4, I e f * raisedCurvatureMatrix gamma a b x b f) = 0 at h
    rw [hFirst] at h
    exact h
  have hSum := Finset.sum_eq_zero (fun b (_ : b ∈ (Finset.univ : Finset (Fin 4))) => hEntry b)
  have hTrace (f : Fin 4) :
      (∑ b : Fin 4, chartRaisedCurvature gamma x a b f b) = -coordinateRicci gamma x a f := by
    simp_rw [show ∀ b : Fin 4, chartRaisedCurvature gamma x a b f b =
        -chartRaisedCurvature gamma x b a f b from
          fun b => ActualGaussianDifferentialBianchi.raised_skew gamma x a b f b]
    rw [Finset.sum_neg_distrib, ← coordinateRicci_eq_trace gamma x hdet a f]
  have hSecond : (∑ b : Fin 4, ∑ f : Fin 4, I e f * chartRaisedCurvature gamma x a b f b) =
      -(∑ f : Fin 4, I e f * coordinateRicci gamma x a f) := by
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, hTrace]
    simp only [mul_neg, Finset.sum_neg_distrib]
  simp only [Finset.sum_add_distrib] at hSum
  rw [hSecond] at hSum
  linear_combination hSum

private theorem ricci_analytic (gamma : SpatialField) (x : Point)
    (hg : ∀ i j, AnalyticAt ℂ (fun y => gamma y i j) x) (hd : (gamma x).det ≠ 0)
    (b d : Fin 4) : AnalyticAt ℂ (fun y => coordinateRicci gamma y b d) x := by
  have ht : AnalyticAt ℂ (fun y => ∑ c : Fin 4, chartRaisedCurvature gamma y c b d c) x := by
    apply Finset.analyticAt_fun_sum
    intro c _
    exact curvature_analytic gamma x hg hd c b d c
  apply ht.congr
  filter_upwards [(AnalyticMatrixInverse.analyticAt_det gamma hg).continuousAt.eventually_ne hd]
    with y hy
  exact (coordinateRicci_eq_trace gamma y hy b d).symm

private theorem ricci_derivative_sym (gamma : SpatialField) (x : Point)
    (hg : ∀ i j, AnalyticAt ℂ (fun y => gamma y i j) x) (hd : (gamma x).det ≠ 0)
    (hs : ∀ᶠ y in 𝓝 x, ∀ i j, gamma y i j = gamma y j i) (a b d : Fin 4) :
    ricciDerivative gamma x a b d = ricciDerivative gamma x a d b := by
  have hNear : ∀ᶠ y in 𝓝 x, ∀ i j : Fin 4, coordinateRicci gamma y i j = coordinateRicci gamma y j i := by
    filter_upwards [Filter.eventually_all.mpr (fun i => Filter.eventually_all.mpr
      (fun j => (hg i j).eventually_analyticAt)),
      (AnalyticMatrixInverse.analyticAt_det gamma hg).continuousAt.eventually_ne hd,
      hs.eventually_nhds] with y hy hD hS
    exact ActualGaussianRicciSymmetry.coordinateRicci_symmetric_at gamma y hy hD hS
  have hPoint := hNear.self_of_nhds
  have hDerivative := ActualGaussianHolonomicity.partial_congr
    (hNear.mono (fun _ hy => hy b d)) a
  have hB : (∑ n : Fin 4, chartConnection gamma x a b n * coordinateRicci gamma x n d) =
      ∑ n : Fin 4, chartConnection gamma x a b n * coordinateRicci gamma x d n := by
    apply Finset.sum_congr rfl; intro n _; rw [hPoint n d]
  have hD : (∑ n : Fin 4, chartConnection gamma x a d n * coordinateRicci gamma x b n) =
      ∑ n : Fin 4, chartConnection gamma x a d n * coordinateRicci gamma x n b := by
    apply Finset.sum_congr rfl; intro n _; rw [hPoint b n]
  unfold ricciDerivative covariantTensorDerivative
  simp only [Matrix.of_apply]
  rw [hDerivative, hB, hD]
  ring

private abbrev dMatrix := ActualGaussianContractedBianchi.matrixPartial
private abbrev Bmatrix := ActualGaussianContractedBianchi.connectionMatrix

private theorem covariant_tensor_matrix (gamma : SpatialField)
    (E : Point → Matrix (Fin 4) (Fin 4) ℂ) (x : Point) (a : Fin 4) :
    covariantTensorDerivative gamma E a x = dMatrix a E x -
      (Bmatrix gamma x a).transpose * E x - E x * Bmatrix gamma x a := by
  ext b d
  simp only [covariantTensorDerivative, dMatrix, Bmatrix,
    ActualGaussianContractedBianchi.matrixPartial, ActualGaussianContractedBianchi.connectionMatrix,
    Matrix.of_apply, Matrix.sub_apply, Matrix.mul_apply, Matrix.transpose_apply, mul_comm]

private theorem raising_derivative (gamma : SpatialField) (x : Point)
    (hg : ∀ i j, AnalyticAt ℂ (fun y => gamma y i j) x) (hd : (gamma x).det ≠ 0)
    (hs : ∀ᶠ y in 𝓝 x, ∀ i j, gamma y i j = gamma y j i)
    (E : Point → Matrix (Fin 4) (Fin 4) ℂ)
    (hE : ∀ b d, AnalyticAt ℂ (fun y => E y b d) x) (c : Fin 4) :
    dMatrix c (fun y => blockMetric ((gamma y)⁻¹) * (E y).transpose) x +
      Bmatrix gamma x c * (blockMetric ((gamma x)⁻¹) * (E x).transpose) -
      (blockMetric ((gamma x)⁻¹) * (E x).transpose) * Bmatrix gamma x c =
        blockMetric ((gamma x)⁻¹) * (covariantTensorDerivative gamma E c x).transpose := by
  have hI (b d : Fin 4) : AnalyticAt ℂ (fun y => blockMetric ((gamma y)⁻¹) b d) x :=
    ActualGaussianContractedBianchi.analytic_block (fun y => (gamma y)⁻¹) x
      (AnalyticMatrixInverse.analyticAt_inverse_component gamma hg hd) b d
  have hProd : dMatrix c (fun y => blockMetric ((gamma y)⁻¹) * (E y).transpose) x =
      dMatrix c (fun y => blockMetric ((gamma y)⁻¹)) x * (E x).transpose +
        blockMetric ((gamma x)⁻¹) * dMatrix c (fun y => (E y).transpose) x :=
    ActualGaussianContractedBianchi.partial_product
      (fun y => blockMetric ((gamma y)⁻¹)) (fun y => (E y).transpose) x c hI (fun b d => hE d b)
  have hInv : dMatrix c (fun y => blockMetric ((gamma y)⁻¹)) x =
      -(Bmatrix gamma x c * blockMetric ((gamma x)⁻¹)) -
        blockMetric ((gamma x)⁻¹) * (Bmatrix gamma x c).transpose :=
    ActualGaussianContractedBianchi.partial_inverse_matrix gamma x hg hd hs c
  have hTrans : dMatrix c (fun y => (E y).transpose) x = (dMatrix c E x).transpose := rfl
  rw [hProd, hInv, hTrans, covariant_tensor_matrix]
  simp only [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_transpose]
  noncomm_ring

private def curvatureContraction (gamma : SpatialField) (x : Point) : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of (fun e a => ∑ b : Fin 4, ∑ d : Fin 4,
    blockMetric ((gamma x)⁻¹) b d * chartRaisedCurvature gamma x a b d e)

private theorem weighted_sum_swap (I : Matrix (Fin 4) (Fin 4) ℂ) (Q : Fin 4 → ℂ)
    (F : Fin 4 → Fin 4 → Fin 4 → ℂ) :
    (∑ b : Fin 4, ∑ d : Fin 4, I b d * (∑ n : Fin 4, Q n * F n b d)) =
      ∑ n : Fin 4, Q n * (∑ b : Fin 4, ∑ d : Fin 4, I b d * F n b d) := by
  simp only [Finset.mul_sum]
  rw [ActualGaussianContractedBianchi.sum_swap_first_third]
  apply Finset.sum_congr rfl; intro n _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro b _
  apply Finset.sum_congr rfl; intro d _
  ring

private theorem contracted_curvature_derivative (gamma : SpatialField) (x : Point)
    (hg : ∀ i j, AnalyticAt ℂ (fun y => gamma y i j) x) (hd : (gamma x).det ≠ 0)
    (hs : ∀ᶠ y in 𝓝 x, ∀ i j, gamma y i j = gamma y j i) (c a e : Fin 4) :
    (∑ b : Fin 4, ∑ d : Fin 4, blockMetric ((gamma x)⁻¹) b d *
      covariantRaisedCurvatureDerivative gamma x c a b d e) =
      (dMatrix c (curvatureContraction gamma) x +
        Bmatrix gamma x c * curvatureContraction gamma x -
          curvatureContraction gamma x * Bmatrix gamma x c) e a := by
  let I := blockMetric ((gamma x)⁻¹)
  let T : Point → Matrix (Fin 4) (Fin 4) ℂ :=
    fun y => Matrix.of (fun b d => chartRaisedCurvature gamma y a b d e)
  have hT (b d : Fin 4) : AnalyticAt ℂ (fun y => T y b d) x := curvature_analytic gamma x hg hd a b d e
  have hPartial := actual_contraction_derivative gamma x hg hd hs T hT c
  have hLow : (∑ b : Fin 4, ∑ d : Fin 4, I b d *
      (∑ n : Fin 4, chartConnection gamma x c a n * chartRaisedCurvature gamma x n b d e)) =
      ∑ n : Fin 4, chartConnection gamma x c a n * curvatureContraction gamma x e n :=
    weighted_sum_swap I (fun n => chartConnection gamma x c a n)
      (fun n b d => chartRaisedCurvature gamma x n b d e)
  have hUp : (∑ b : Fin 4, ∑ d : Fin 4, I b d *
      (∑ n : Fin 4, chartConnection gamma x c n e * chartRaisedCurvature gamma x a b d n)) =
      ∑ n : Fin 4, chartConnection gamma x c n e * curvatureContraction gamma x n a :=
    weighted_sum_swap I (fun n => chartConnection gamma x c n e)
      (fun n b d => chartRaisedCurvature gamma x a b d n)
  have hPartial' : chartPartial c (fun y => curvatureContraction gamma y e a) x =
      ∑ b : Fin 4, ∑ d : Fin 4, I b d *
        (chartPartial c (fun y => chartRaisedCurvature gamma y a b d e) x -
          (∑ n : Fin 4, chartConnection gamma x c b n * chartRaisedCurvature gamma x a n d e) -
          (∑ n : Fin 4, chartConnection gamma x c d n * chartRaisedCurvature gamma x a b n e)) := by
    have hFun : metricContraction gamma T =
        (fun y => curvatureContraction gamma y e a) := by
      funext y
      rfl
    rw [hFun] at hPartial
    simpa only [metricContraction, covariantTensorDerivative, Matrix.of_apply, T, I] using hPartial
  calc
    _ = (∑ b : Fin 4, ∑ d : Fin 4, I b d *
          (chartPartial c (fun y => chartRaisedCurvature gamma y a b d e) x -
            (∑ n : Fin 4, chartConnection gamma x c b n * chartRaisedCurvature gamma x a n d e) -
            (∑ n : Fin 4, chartConnection gamma x c d n * chartRaisedCurvature gamma x a b n e))) -
        (∑ n : Fin 4, chartConnection gamma x c a n * curvatureContraction gamma x e n) +
        (∑ n : Fin 4, chartConnection gamma x c n e * curvatureContraction gamma x n a) := by
      unfold covariantRaisedCurvatureDerivative
      simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib] at hLow hUp ⊢
      rw [hLow, hUp]
      ring
    _ = _ := by
      rw [← hPartial']
      simp only [dMatrix, Bmatrix, ActualGaussianContractedBianchi.matrixPartial,
        ActualGaussianContractedBianchi.connectionMatrix, Matrix.of_apply,
        Matrix.add_apply, Matrix.sub_apply, Matrix.mul_apply, mul_comm]
      ring

private theorem twice_contracted_curvature_derivative (gamma : SpatialField) (x : Point)
    (hg : ∀ i j, AnalyticAt ℂ (fun y => gamma y i j) x) (hd : (gamma x).det ≠ 0)
    (hs : ∀ᶠ y in 𝓝 x, ∀ i j, gamma y i j = gamma y j i) (c a e : Fin 4) :
    (∑ b : Fin 4, ∑ d : Fin 4, blockMetric ((gamma x)⁻¹) b d *
      covariantRaisedCurvatureDerivative gamma x c a b d e) =
      ∑ f : Fin 4, blockMetric ((gamma x)⁻¹) e f * ricciDerivative gamma x c a f := by
  have hNear : curvatureContraction gamma =ᶠ[𝓝 x]
      (fun y => blockMetric ((gamma y)⁻¹) * (coordinateRicci gamma y).transpose) := by
    filter_upwards [Filter.eventually_all.mpr (fun i => Filter.eventually_all.mpr
      (fun j => (hg i j).eventually_analyticAt)),
      (AnalyticMatrixInverse.analyticAt_det gamma hg).continuousAt.eventually_ne hd,
      hs.eventually_nhds] with y hy hD hS
    ext e a
    exact raised_curvature_inverse_contraction gamma y hy hD hS a e
  have hM : dMatrix c (curvatureContraction gamma) x +
      Bmatrix gamma x c * curvatureContraction gamma x -
        curvatureContraction gamma x * Bmatrix gamma x c =
      blockMetric ((gamma x)⁻¹) *
        (covariantTensorDerivative gamma (fun y => coordinateRicci gamma y) c x).transpose := by
    have hDeriv : dMatrix c (curvatureContraction gamma) x =
        dMatrix c (fun y => blockMetric ((gamma y)⁻¹) * (coordinateRicci gamma y).transpose) x :=
      ActualGaussianContractedBianchi.partial_congr hNear c
    rw [hDeriv, Filter.EventuallyEq.eq_of_nhds hNear]
    exact raising_derivative gamma x hg hd hs (fun y => coordinateRicci gamma y)
      (ricci_analytic gamma x hg hd) c
  rw [contracted_curvature_derivative gamma x hg hd hs c a e]
  have h := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℂ => M e a) hM
  simpa only [ricciDerivative, Matrix.mul_apply, Matrix.transpose_apply] using h
private def scalarField (gamma : SpatialField) : Point → ℂ :=
  WaveMetricGeometry.scalarCurvature (metric gamma) (inverse gamma)

private theorem scalar_contraction (gamma : SpatialField) :
    scalarField gamma = metricContraction gamma (fun y => coordinateRicci gamma y) := by
  funext y
  exact scalar_coordinates gamma y

private theorem scalar_analytic (gamma : SpatialField) (x : Point)
    (hg : ∀ i j, AnalyticAt ℂ (fun y => gamma y i j) x) (hd : (gamma x).det ≠ 0) :
    AnalyticAt ℂ (scalarField gamma) x := by
  rw [scalar_contraction]
  apply Finset.analyticAt_fun_sum; intro b _
  apply Finset.analyticAt_fun_sum; intro d _
  have hI := ActualGaussianContractedBianchi.analytic_block (fun y => (gamma y)⁻¹) x
    (AnalyticMatrixInverse.analyticAt_inverse_component gamma hg hd) b d
  exact hI.fun_mul (ricci_analytic gamma x hg hd b d)

/-- ACTUAL twice-contracted Bianchi from the SAME metric germ. No Bianchi,
Ricci symmetry,compatibility,pair-swap or first-algebraic-Bianchi witness. -/
theorem actual_contracted_bianchi (gamma : SpatialField) (x : Point)
    (hgamma : ∀ i j, AnalyticAt ℂ (fun y => gamma y i j) x) (hdet : (gamma x).det ≠ 0)
    (hsym : ∀ᶠ y in 𝓝 x, ∀ i j, gamma y i j = gamma y j i) (a : Fin 4) :
    2 * ricciDivergence gamma x a =
      chartPartial a (WaveMetricGeometry.scalarCurvature (metric gamma) (inverse gamma)) x := by
  let I := blockMetric ((gamma x)⁻¹)
  have hLeft : (∑ b : Fin 4, ∑ d : Fin 4, I b d *
      (∑ c : Fin 4, covariantRaisedCurvatureDerivative gamma x c a b d c)) =
      ricciDivergence gamma x a := by
    calc
      _ = ∑ c : Fin 4, ∑ b : Fin 4, ∑ d : Fin 4,
          I b d * covariantRaisedCurvatureDerivative gamma x c a b d c := by
        simp only [Finset.mul_sum]
        rw [ActualGaussianContractedBianchi.sum_swap_first_third]
        apply Finset.sum_congr rfl; intro c _; exact Finset.sum_comm
      _ = ∑ c : Fin 4, ∑ f : Fin 4, I c f * ricciDerivative gamma x c a f := by
        apply Finset.sum_congr rfl; intro c _
        exact twice_contracted_curvature_derivative gamma x hgamma hdet hsym c a c
      _ = _ := by
        unfold ricciDivergence
        apply Finset.sum_congr rfl; intro c _
        apply Finset.sum_congr rfl; intro f _
        exact congrArg (fun z : ℂ => I c f * z)
          (ricci_derivative_sym gamma x hgamma hdet hsym c a f)
  have hScalar : (∑ b : Fin 4, ∑ d : Fin 4, I b d * ricciDerivative gamma x a b d) =
      chartPartial a (scalarField gamma) x := by
    have h := actual_contraction_derivative gamma x hgamma hdet hsym
      (fun y => coordinateRicci gamma y) (ricci_analytic gamma x hgamma hdet) a
    simpa only [scalar_contraction, metricContraction, ricciDerivative, I] using h.symm
  have hOther : (∑ b : Fin 4, ∑ d : Fin 4, I b d * ricciDerivative gamma x b a d) =
      ricciDivergence gamma x a := by
    unfold ricciDivergence
    apply Finset.sum_congr rfl; intro b _
    apply Finset.sum_congr rfl; intro d _
    exact congrArg (fun z : ℂ => I b d * z)
      (ricci_derivative_sym gamma x hgamma hdet hsym b a d)
  have hEach (b d : Fin 4) : I b d *
      ((∑ c : Fin 4, covariantRaisedCurvatureDerivative gamma x c a b d c) -
        ricciDerivative gamma x a b d + ricciDerivative gamma x b a d) = 0 := by
    rw [actual_once_contracted_bianchi gamma x hgamma hdet hsym a b d]
    ring
  have hSum := Finset.sum_eq_zero (fun b (_ : b ∈ (Finset.univ : Finset (Fin 4))) =>
    Finset.sum_eq_zero (fun d (_ : d ∈ (Finset.univ : Finset (Fin 4))) => hEach b d))
  simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib] at hSum
  rw [hLeft, hScalar, hOther] at hSum
  change 2 * ricciDivergence gamma x a = chartPartial a (scalarField gamma) x
  linear_combination hSum
private theorem einstein_covariant_derivative (gamma : SpatialField) (x : Point)
    (hg : ∀ i j, AnalyticAt ℂ (fun y => gamma y i j) x) (hd : (gamma x).det ≠ 0)
    (hs : ∀ᶠ y in 𝓝 x, ∀ i j, gamma y i j = gamma y j i)
    (Lambda : ℂ) (a b c : Fin 4) :
    covariantTensorDerivative gamma (fun y => chartMatrix (einsteinResidual gamma Lambda y)) a x b c =
      ricciDerivative gamma x a b c - chartPartial a (scalarField gamma) x / 2 * blockMetric (gamma x) b c := by
  have hG := ActualGaussianContractedBianchi.analytic_block gamma x hg b c
  have hScalar := scalar_analytic gamma x hg hd
  have h := ((ActualGaussianHolonomicity.line_hasDerivAt (ricci_analytic gamma x hg hd b c) a).fun_sub
      (((ActualGaussianHolonomicity.line_hasDerivAt hScalar a).div_const (2 : ℂ)).fun_mul
        (ActualGaussianHolonomicity.line_hasDerivAt hG a))).fun_add
      ((hasDerivAt_const (0 : ℂ) Lambda).fun_mul (ActualGaussianHolonomicity.line_hasDerivAt hG a))
  have hEFun : (fun y => chartMatrix (einsteinResidual gamma Lambda y) b c) =
      (fun y => coordinateRicci gamma y b c - scalarField gamma y / 2 * blockMetric (gamma y) b c +
        Lambda * blockMetric (gamma y) b c) := by
    funext y
    exact einsteinResidual_coordinates gamma Lambda y b c
  have hPartial : chartPartial a (fun y => chartMatrix (einsteinResidual gamma Lambda y) b c) x =
      chartPartial a (fun y => coordinateRicci gamma y b c) x -
        (chartPartial a (scalarField gamma) x / 2 * blockMetric (gamma x) b c +
          scalarField gamma x / 2 * chartPartial a (fun y => blockMetric (gamma y) b c) x) +
        Lambda * chartPartial a (fun y => blockMetric (gamma y) b c) x := by
    rw [hEFun]
    simpa only [shift_zero, chartPartial, coordPartial, zero_mul, zero_add] using! h.deriv
  have hMC := actual_metric_compatible gamma x hd hs a b c
  change chartPartial a (fun y => chartMatrix (einsteinResidual gamma Lambda y) b c) x -
      (∑ m : Fin 4, chartConnection gamma x a b m * chartMatrix (einsteinResidual gamma Lambda x) m c) -
      (∑ m : Fin 4, chartConnection gamma x a c m * chartMatrix (einsteinResidual gamma Lambda x) b m) = _
  rw [hPartial]
  unfold ricciDerivative covariantTensorDerivative
  simp only [Matrix.of_apply, einsteinResidual_coordinates, scalarField]
  simp only [Fin.sum_univ_succ] at hMC ⊢
  linear_combination
    (Lambda - WaveMetricGeometry.scalarCurvature (metric gamma) (inverse gamma) x / 2) * hMC

/-- The SAME actual Einstein tensor has ZERO actual LC divergence.
Final inputs are only the actual metric analytic germ,ordinary det unit,
near metric symmetry and constant Lambda. No geometric identity witness. -/
theorem actual_einstein_divergence_zero (gamma : SpatialField) (Lambda : ℂ) (x : Point)
    (hgamma : ∀ i j, AnalyticAt ℂ (fun y => gamma y i j) x) (hdet : (gamma x).det ≠ 0)
    (hsym : ∀ᶠ y in 𝓝 x, ∀ i j, gamma y i j = gamma y j i) (b : Fin 4) :
    actualEinsteinDivergence gamma Lambda x b = 0 := by
  let I := blockMetric ((gamma x)⁻¹)
  have hPair (a b : Fin 4) :
      (∑ c : Fin 4, I a c * blockMetric (gamma x) c b) = if a = b then 1 else 0 := by
    simpa only [I, Matrix.mul_apply, Matrix.one_apply] using
      congrArg (fun M : Matrix (Fin 4) (Fin 4) ℂ => M a b)
        (blockMetric_mul_one ((gamma x)⁻¹) (gamma x)
          (Matrix.nonsing_inv_mul (gamma x) (isUnit_iff_ne_zero.mpr hdet)))
  have hGradient : (∑ a : Fin 4, ∑ c : Fin 4, I a c *
      (chartPartial a (scalarField gamma) x / 2 * blockMetric (gamma x) c b)) =
      chartPartial b (scalarField gamma) x / 2 := by
    calc
      _ = ∑ a : Fin 4, (chartPartial a (scalarField gamma) x / 2) *
          (∑ c : Fin 4, I a c * blockMetric (gamma x) c b) := by
        simp only [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro a _
        apply Finset.sum_congr rfl; intro c _
        ring
      _ = _ := by simp_rw [hPair]; simp [mul_ite]
  have hEquation : actualEinsteinDivergence gamma Lambda x b =
      ricciDivergence gamma x b - chartPartial b (scalarField gamma) x / 2 := by
    unfold actualEinsteinDivergence
    simp_rw [einstein_covariant_derivative gamma x hgamma hdet hsym Lambda]
    simp only [mul_sub, Finset.sum_sub_distrib]
    rw [hGradient]
    rfl
  rw [hEquation]
  have h := actual_contracted_bianchi gamma x hgamma hdet hsym b
  change 2 * ricciDivergence gamma x b = chartPartial b (scalarField gamma) x at h
  linear_combination (1 / 2 : ℂ) * h

end ProjectiveTwistorEinsteinGerms.ActualGaussianBianchiContractions


namespace ProjectiveTwistorEinsteinGerms.ActualGaussianPropagationEquation

open FixedTangent PlaneWaves CoordinateFields CKConstraintNormal
open GaussianCoordinateResidual GaussianCoordinateConnection GaussianCoordinateRicci
open GaussianSpatialEvolution ActualConstraintPrincipal
open scoped BigOperators Topology Matrix.Norms.Elementwise
open Filter

/-- Derivative slot a,first lower tensor slot c,second lower tensor slot b.
The TWO negative LC insertions are the actual C276 computed derivative. -/
def covariantDivergence (gamma : SpatialField)
    (E : Point → Matrix (Fin 4) (Fin 4) ℂ) (x : Point) (b : Fin 4) : ℂ :=
  ∑ a : Fin 4, ∑ c : Fin 4, blockMetric ((gamma x)⁻¹) a c *
    ActualGaussianContractedBianchi.covariantTensorDerivative gamma E a x c b

/-- Literal actual Einstein divergence; definitionally the same contraction
as ActualGaussianBianchiContractions.actualEinsteinDivergence. -/
def actualEinsteinDivergence (gamma : SpatialField) (Lambda : ℂ)
    (x : Point) (b : Fin 4) : ℂ :=
  covariantDivergence gamma
    (fun y => chartMatrix (einsteinResidual gamma Lambda y)) x b

/-- Spatial lower-one-form divergence,in the original inverse and chart. -/
def spatialCovectorDivergence (gamma : SpatialField)
    (M : Point → SpatialIndex → ℂ) (x : Point) : ℂ :=
  ∑ i : SpatialIndex, ∑ j : SpatialIndex, (gamma x)⁻¹ i j *
    (chartPartial i.succ (fun y => M y j) x -
      (∑ k : SpatialIndex, spatialConnection gamma x i j k * M x k))

private def reducedTensor (gamma : SpatialField) (H : Point → ℂ)
    (M : Point → SpatialIndex → ℂ) (x : Point) : Matrix (Fin 4) (Fin 4) ℂ :=
  Fin.cases (Fin.cases (H x / 2) (fun j => M x j))
    (fun i => Fin.cases (M x i) (fun j => H x / 2 * gamma x i j))

private theorem inverse_sym (gamma : SpatialField) (x : Point)
    (hsym : ∀ᶠ y in 𝓝 x, ∀ i j, gamma y i j = gamma y j i)
    (i j : SpatialIndex) : (gamma x)⁻¹ i j = (gamma x)⁻¹ j i := by
  have ht : (gamma x).transpose = gamma x := by
    ext a b
    exact hsym.self_of_nhds b a
  have hi : ((gamma x)⁻¹).transpose = (gamma x)⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, ht]
  exact congrArg (fun M : SpatialMatrix => M j i) hi

private theorem extrinsic_sym (gamma : SpatialField) (x : Point)
    (hsym : ∀ᶠ y in 𝓝 x, ∀ i j, gamma y i j = gamma y j i)
    (i j : SpatialIndex) : extrinsic gamma x i j = extrinsic gamma x j i := by
  unfold extrinsic spatialFirst
  rw [ActualGaussianConstraintBridge.chart_partial_congr
    (hsym.mono (fun _ h => h i j)) 0]

private theorem half_partial (H : Point → ℂ) (x : Point) (a : Fin 4) :
    chartPartial a (fun y => H y / 2) x = chartPartial a H x / 2 := by
  simpa only [chartPartial, div_eq_mul_inv, mul_comm] using
    WaveMetricGeometry.coordPartial_const_mul ((2 : ℂ)⁻¹) H x (chartIndex a)

private theorem product_half_partial {gamma : SpatialField} {H : Point → ℂ} {x : Point}
    (hH : AnalyticAt ℂ H x)
    (hg : ∀ i j, AnalyticAt ℂ (fun y => gamma y i j) x)
    (a : Fin 4) (i j : SpatialIndex) :
    chartPartial a (fun y => H y / 2 * gamma y i j) x =
      chartPartial a H x / 2 * gamma x i j + H x / 2 *
        chartPartial a (fun y => gamma y i j) x := by
  have hH' : AnalyticAt ℂ (fun y => H y / 2) x := hH.div_const
  have hd (f : Point → ℂ) (hf : AnalyticAt ℂ f x) :
      HasDerivAt (fun t : ℂ => f (shift x (chartIndex a) t)) (chartPartial a f x) 0 := by
    have hf' : AnalyticAt ℂ f (shift x (chartIndex a) 0) := by
      simpa only [shift_zero] using hf
    exact (hf'.comp (FiniteWaveGeometry.analyticAt_shift x (chartIndex a))).differentiableAt.hasDerivAt
  simpa only [shift_zero, half_partial] using! ((hd _ hH').fun_mul (hd _ (hg i j))).deriv

private theorem block_contraction (G : SpatialMatrix) (F : Fin 4 → Fin 4 → ℂ) :
    (∑ a : Fin 4, ∑ c : Fin 4, blockMetric G a c * F a c) =
      -F 0 0 + ∑ i : SpatialIndex, ∑ j : SpatialIndex, G i j * F i.succ j.succ := by
  calc
    _ = (∑ c : Fin 4, blockMetric G 0 c * F 0 c) +
        ∑ i : SpatialIndex, ∑ c : Fin 4, blockMetric G i.succ c * F i.succ c :=
      Fin.sum_univ_succ _
    _ = _ := by
      congr 1
      · rw [Fin.sum_univ_succ]
        simp only [blockMetric_time_time, blockMetric_time_spatial, neg_one_mul,
          zero_mul, Finset.sum_const_zero, add_zero]
      · apply Finset.sum_congr rfl
        intro i _
        rw [Fin.sum_univ_succ]
        simp only [blockMetric_spatial_time, blockMetric_spatial_spatial, zero_mul, zero_add]

private theorem divergence_split (gamma : SpatialField)
    (E : Point → Matrix (Fin 4) (Fin 4) ℂ) (x : Point) (b : Fin 4) :
    covariantDivergence gamma E x b =
      -(chartPartial 0 (fun y => E y 0 b) x -
        (∑ n : Fin 4, chartConnection gamma x 0 0 n * E x n b) -
        (∑ n : Fin 4, chartConnection gamma x 0 b n * E x 0 n)) +
      ∑ i : SpatialIndex, ∑ j : SpatialIndex, (gamma x)⁻¹ i j *
        (chartPartial i.succ (fun y => E y j.succ b) x -
          (∑ n : Fin 4, chartConnection gamma x i.succ j.succ n * E x n b) -
          (∑ n : Fin 4, chartConnection gamma x i.succ b n * E x j.succ n)) := by
  change (∑ a : Fin 4, ∑ c : Fin 4, blockMetric ((gamma x)⁻¹) a c *
    (chartPartial a (fun y => E y c b) x -
      (∑ n : Fin 4, chartConnection gamma x a c n * E x n b) -
      (∑ n : Fin 4, chartConnection gamma x a b n * E x c n))) = _
  exact block_contraction _ _

private theorem inverse_metric_pair (gamma : SpatialField) (x : Point)
    (hdet : (gamma x).det ≠ 0) (i j : SpatialIndex) :
    (∑ k : SpatialIndex, (gamma x)⁻¹ i k * gamma x k j) = if i = j then 1 else 0 := by
  simpa only [Matrix.mul_apply, Matrix.one_apply] using
    congrArg (fun A : SpatialMatrix => A i j)
      (Matrix.nonsing_inv_mul (gamma x) (isUnit_iff_ne_zero.mpr hdet))

private theorem raisedK_lowered (gamma : SpatialField) (x : Point)
    (hsym : ∀ᶠ y in 𝓝 x, ∀ i j, gamma y i j = gamma y j i)
    (hdet : (gamma x).det ≠ 0) (i j : SpatialIndex) :
    (∑ k : SpatialIndex, raisedK gamma x k i * gamma x j k) = extrinsic gamma x i j := by
  calc
    _ = ∑ l : SpatialIndex, extrinsic gamma x i l *
        (∑ k : SpatialIndex, (gamma x)⁻¹ l k * gamma x k j) := by
      simp only [raisedK, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro l _
      apply Finset.sum_congr rfl
      intro k _
      rw [inverse_sym gamma x hsym k l, hsym.self_of_nhds j k]
      ring
    _ = _ := by simp_rw [inverse_metric_pair gamma x hdet]; simp [mul_ite]

private theorem gradient_contraction (gamma : SpatialField) (x : Point)
    (hdet : (gamma x).det ≠ 0) (D : SpatialIndex → ℂ) (l : SpatialIndex) :
    (∑ i : SpatialIndex, ∑ j : SpatialIndex, (gamma x)⁻¹ i j * (D i * gamma x j l)) = D l := by
  calc
    _ = ∑ i : SpatialIndex, D i *
        (∑ j : SpatialIndex, (gamma x)⁻¹ i j * gamma x j l) := by
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ = _ := by simp_rw [inverse_metric_pair gamma x hdet]; simp [mul_ite]

private theorem mixed_K_cancellation (gamma : SpatialField) (x : Point)
    (hsym : ∀ᶠ y in 𝓝 x, ∀ i j, gamma y i j = gamma y j i)
    (M : SpatialIndex → ℂ) (l : SpatialIndex) :
    (∑ k : SpatialIndex, raisedK gamma x k l * M k) -
      (∑ i : SpatialIndex, ∑ j : SpatialIndex,
        (gamma x)⁻¹ i j * extrinsic gamma x i l * M j) = 0 := by
  apply sub_eq_zero.mpr
  simp only [raisedK, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [inverse_sym gamma x hsym j i, extrinsic_sym gamma x hsym l i]

private theorem spatial_metric_compatible (gamma : SpatialField) (x : Point)
    (hdet : (gamma x).det ≠ 0)
    (hsym : ∀ᶠ y in 𝓝 x, ∀ i j, gamma y i j = gamma y j i)
    (a i j : SpatialIndex) :
    chartPartial a.succ (fun y => gamma y i j) x =
      (∑ k : SpatialIndex, spatialConnection gamma x a i k * gamma x k j) +
        (∑ k : SpatialIndex, spatialConnection gamma x a j k * gamma x i k) := by
  calc
    _ = (∑ k : SpatialIndex, spatialConnection gamma x a i k * gamma x k j) +
        (∑ k : SpatialIndex, gamma x i k * spatialConnection gamma x a j k) := by
      simpa only [Fin.sum_univ_succ, blockMetric_spatial_spatial,
        blockMetric_time_spatial, blockMetric_spatial_time, spatialConnection,
        mul_zero, zero_mul, zero_add] using
        ActualGaussianContractedBianchi.actual_metric_compatible gamma x hdet hsym
          a.succ i.succ j.succ
    _ = _ := by
      congr 1
      apply Finset.sum_congr rfl
      intro k _
      exact mul_comm _ _

/- Symbolic replacement region. Only Fin4 sums are split below. The old
Fin3 connection/raisedK/tau definitions stay folded throughout this region. -/
private theorem sum4 (f : Fin 4 → ℂ) :
    (∑ a : Fin 4, f a) = f 0 + ∑ i : SpatialIndex, f i.succ :=
  Fin.sum_univ_succ f

private theorem time_spatial_raised (gamma : SpatialField) (x : Point)
    (i k : SpatialIndex) :
    chartConnection gamma x 0 i.succ k.succ = raisedK gamma x k i :=
  chartConnection_time_spatial_spatial gamma x i k

private theorem spatial_time_raised (gamma : SpatialField) (x : Point)
    (i k : SpatialIndex) :
    chartConnection gamma x i.succ 0 k.succ = raisedK gamma x k i :=
  chartConnection_spatial_time_spatial gamma x i k

private theorem spatial_connection_alias (gamma : SpatialField) (x : Point)
    (i j k : SpatialIndex) :
    chartConnection gamma x i.succ j.succ k.succ = spatialConnection gamma x i j k := rfl

private theorem sum_middle (f g : SpatialIndex → ℂ) (h : ℂ) :
    (∑ k : SpatialIndex, f k * (h * g k)) = h * ∑ k : SpatialIndex, f k * g k := by
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  ring

private theorem sum2_sub2 (A B C : SpatialIndex → SpatialIndex → ℂ) (r s : ℂ) :
    (∑ i : SpatialIndex, ∑ j : SpatialIndex, (A i j - r * B i j - s * C i j)) =
      (∑ i : SpatialIndex, ∑ j : SpatialIndex, A i j) -
        r * (∑ i : SpatialIndex, ∑ j : SpatialIndex, B i j) -
        s * (∑ i : SpatialIndex, ∑ j : SpatialIndex, C i j) := by
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum]

private theorem sum2_four (A B C D : SpatialIndex → SpatialIndex → ℂ) (r s h : ℂ) :
    (∑ i : SpatialIndex, ∑ j : SpatialIndex,
      (r * A i j - s * B i j + h * C i j - D i j)) =
      r * (∑ i : SpatialIndex, ∑ j : SpatialIndex, A i j) -
        s * (∑ i : SpatialIndex, ∑ j : SpatialIndex, B i j) +
        h * (∑ i : SpatialIndex, ∑ j : SpatialIndex, C i j) -
        (∑ i : SpatialIndex, ∑ j : SpatialIndex, D i j) := by
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]

private theorem scalar_time_rearrange (g dm k h c r : ℂ) :
    g * (dm - (k * h + c) - h * r) =
      g * (dm - c) - h * (g * k) - h * (g * r) := by ring

private theorem scalar_time_finish (d v t h : ℂ) :
    -(d / 2) + (v - (h / 2) * t - (h / 2) * t) = -d / 2 + v - t * h := by ring

private theorem scalar_spatial_rearrange (g dh z h p k ml c1 c2 ki mj : ℂ) :
    g * (dh / 2 * z + h * p - (k * ml + h * c1) - (ki * mj + h * c2)) =
      (1 / 2 : ℂ) * (g * (dh * z)) - ml * (g * k) +
        h * (g * (p - c1 - c2)) - g * ki * mj := by ring

private theorem scalar_spatial_collect (mt rt gr mi tr h mc km : ℂ) :
    -(mt - rt) + ((1 / 2 : ℂ) * gr - mi * tr + h * mc - km) =
      -mt + gr / 2 - tr * mi + h * mc + (rt - km) := by ring

private theorem reduced_time_symbolic (gamma : SpatialField) (x : Point)
    (H : Point → ℂ) (M : Point → SpatialIndex → ℂ) :
    covariantDivergence gamma (reducedTensor gamma H M) x 0 =
      -(chartPartial 0 H x / 2) +
        (spatialCovectorDivergence gamma M x -
          (H x / 2) * (∑ i : SpatialIndex, ∑ j : SpatialIndex,
            (gamma x)⁻¹ i j * extrinsic gamma x i j) -
          (H x / 2) * (∑ i : SpatialIndex, ∑ j : SpatialIndex, (gamma x)⁻¹ i j *
            (∑ k : SpatialIndex, raisedK gamma x k i * gamma x j k))) := by
  calc
    _ = -(chartPartial 0 H x / 2) +
        (∑ i : SpatialIndex, ∑ j : SpatialIndex,
          ((gamma x)⁻¹ i j *
              (chartPartial i.succ (fun y => M y j) x -
                ∑ k : SpatialIndex, spatialConnection gamma x i j k * M x k) -
            (H x / 2) * ((gamma x)⁻¹ i j * extrinsic gamma x i j) -
            (H x / 2) * ((gamma x)⁻¹ i j *
              (∑ k : SpatialIndex, raisedK gamma x k i * gamma x j k)))) := by
      rw [divergence_split]
      simp only [sum4, reducedTensor, Fin.cases_zero, Fin.cases_succ,
        chartConnection_time_time,
        chartConnection_spatial_time_time, chartConnection_spatial_spatial_time,
        spatial_time_raised, spatial_connection_alias, half_partial,
        zero_mul, Finset.sum_const_zero, zero_add, sub_zero]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      rw [sum_middle]
      exact scalar_time_rearrange _ _ _ _ _ _
    _ = _ := by
      simp only [sum2_sub2, spatialCovectorDivergence]

private theorem reduced_spatial_symbolic (gamma : SpatialField) (x : Point)
    (H : Point → ℂ) (M : Point → SpatialIndex → ℂ)
    (hH : AnalyticAt ℂ H x) (hg : ∀ i j, AnalyticAt ℂ (fun y => gamma y i j) x)
    (l : SpatialIndex) :
    covariantDivergence gamma (reducedTensor gamma H M) x l.succ =
      -chartPartial 0 (fun y => M y l) x +
        (∑ i : SpatialIndex, ∑ j : SpatialIndex,
          (gamma x)⁻¹ i j * (chartPartial i.succ H x * gamma x j l)) / 2 -
        tau gamma x * M x l +
        (H x / 2) * (∑ i : SpatialIndex, ∑ j : SpatialIndex, (gamma x)⁻¹ i j *
          (chartPartial i.succ (fun y => gamma y j l) x -
            (∑ k : SpatialIndex, spatialConnection gamma x i j k * gamma x k l) -
            (∑ k : SpatialIndex, spatialConnection gamma x i l k * gamma x j k))) +
        ((∑ k : SpatialIndex, raisedK gamma x k l * M x k) -
          (∑ i : SpatialIndex, ∑ j : SpatialIndex,
            (gamma x)⁻¹ i j * extrinsic gamma x i l * M x j)) := by
  have hTrace : (∑ i : SpatialIndex, ∑ j : SpatialIndex,
      (gamma x)⁻¹ i j * extrinsic gamma x i j) = tau gamma x :=
    (tau_eq_covariant_trace gamma x).symm
  calc
    _ = -(chartPartial 0 (fun y => M y l) x -
          ∑ k : SpatialIndex, raisedK gamma x k l * M x k) +
        (∑ i : SpatialIndex, ∑ j : SpatialIndex,
          ((1 / 2 : ℂ) * ((gamma x)⁻¹ i j * (chartPartial i.succ H x * gamma x j l)) -
            M x l * ((gamma x)⁻¹ i j * extrinsic gamma x i j) +
            (H x / 2) * ((gamma x)⁻¹ i j *
              (chartPartial i.succ (fun y => gamma y j l) x -
                (∑ k : SpatialIndex, spatialConnection gamma x i j k * gamma x k l) -
                (∑ k : SpatialIndex, spatialConnection gamma x i l k * gamma x j k))) -
            (gamma x)⁻¹ i j * extrinsic gamma x i l * M x j)) := by
      rw [divergence_split]
      simp only [sum4, reducedTensor, Fin.cases_zero, Fin.cases_succ,
        chartConnection_time_time, chartConnection_time_spatial_time,
        chartConnection_spatial_spatial_time,
        time_spatial_raised, spatial_connection_alias,
        product_half_partial hH hg, zero_mul, Finset.sum_const_zero,
        zero_add, sub_zero]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      rw [sum_middle, sum_middle]
      exact scalar_spatial_rearrange _ _ _ _ _ _ _ _ _ _ _
    _ = _ := by
      rw [sum2_four, hTrace]
      exact scalar_spatial_collect _ _ _ _ _ _ _ _

private theorem reduced_divergence_formula (gamma : SpatialField) (x : Point)
    (hsym : ∀ᶠ y in 𝓝 x, ∀ i j, gamma y i j = gamma y j i)
    (hg : ∀ i j, AnalyticAt ℂ (fun y => gamma y i j) x)
    (hdet : (gamma x).det ≠ 0) (H : Point → ℂ)
    (M : Point → SpatialIndex → ℂ) (hH : AnalyticAt ℂ H x) :
    covariantDivergence gamma (reducedTensor gamma H M) x 0 =
      -chartPartial 0 H x / 2 + spatialCovectorDivergence gamma M x - tau gamma x * H x ∧
    (∀ l : SpatialIndex,
      covariantDivergence gamma (reducedTensor gamma H M) x l.succ =
        -chartPartial 0 (fun y => M y l) x +
          chartPartial l.succ H x / 2 - tau gamma x * M x l) := by
  have hKC : (∑ i : SpatialIndex, ∑ j : SpatialIndex, (gamma x)⁻¹ i j *
      (∑ k : SpatialIndex, raisedK gamma x k i * gamma x j k)) = tau gamma x := by
    simp_rw [raisedK_lowered gamma x hsym hdet]
    exact (tau_eq_covariant_trace gamma x).symm
  have hTrace : (∑ i : SpatialIndex, ∑ j : SpatialIndex,
      (gamma x)⁻¹ i j * extrinsic gamma x i j) = tau gamma x :=
    (tau_eq_covariant_trace gamma x).symm
  have hMC := spatial_metric_compatible gamma x hdet hsym
  constructor
  · have h := reduced_time_symbolic gamma x H M
    rw [hTrace, hKC] at h
    exact h.trans (scalar_time_finish _ _ _ _)
  · intro l
    have hGrad := gradient_contraction gamma x hdet
      (fun i => chartPartial i.succ H x) l
    have hMetric : (∑ i : SpatialIndex, ∑ j : SpatialIndex, (gamma x)⁻¹ i j *
        (chartPartial i.succ (fun y => gamma y j l) x -
          (∑ k : SpatialIndex, spatialConnection gamma x i j k * gamma x k l) -
          (∑ k : SpatialIndex, spatialConnection gamma x i l k * gamma x j k))) = 0 := by
      simp_rw [hMC]
      simp
    have hCancel := mixed_K_cancellation gamma x hsym (M x) l
    have h := reduced_spatial_symbolic gamma x H M hH hg l
    rw [hGrad, hMetric, hCancel] at h
    simpa only [mul_zero, add_zero] using h

private theorem divergence_congr {gamma : SpatialField}
    {E F : Point → Matrix (Fin 4) (Fin 4) ℂ} {x : Point}
    (h : E =ᶠ[𝓝 x] F) (b : Fin 4) :
    covariantDivergence gamma E x b = covariantDivergence gamma F x b := by
  unfold covariantDivergence ActualGaussianContractedBianchi.covariantTensorDerivative
  simp only [Matrix.of_apply]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro c _
  rw [ActualGaussianConstraintBridge.chart_partial_congr
    (h.mono (fun _ hy => congrArg (fun A => A c b) hy)) a, Filter.EventuallyEq.eq_of_nhds h]

private theorem analytic_raised_curvature (gamma : SpatialField) (x : Point)
    (hg : ∀ i j, AnalyticAt ℂ (fun y => gamma y i j) x)
    (hd : (gamma x).det ≠ 0) (a b c d : Fin 4) :
    AnalyticAt ℂ (fun y => chartRaisedCurvature gamma y a b c d) x := by
  have hC := ActualGaussianMixedRicciSymmetry.analytic_connection gamma x hg hd
  simp_rw [chartRaisedCurvature_eq]
  apply ((analyticAt_chartPartial (hC b c d) a).fun_sub
    (analyticAt_chartPartial (hC a c d) b)).fun_add
  apply Finset.analyticAt_fun_sum
  intro n _
  exact ((hC a n d).fun_mul (hC b c n)).fun_sub ((hC b n d).fun_mul (hC a c n))

private theorem analytic_ricci (gamma : SpatialField) (x : Point)
    (hg : ∀ i j, AnalyticAt ℂ (fun y => gamma y i j) x)
    (hd : (gamma x).det ≠ 0) (b c : Fin 4) :
    AnalyticAt ℂ (fun y => coordinateRicci gamma y b c) x := by
  have hTrace : AnalyticAt ℂ
      (fun y => ∑ a : Fin 4, chartRaisedCurvature gamma y a b c a) x := by
    apply Finset.analyticAt_fun_sum
    intro a _
    exact analytic_raised_curvature gamma x hg hd a b c a
  apply hTrace.congr
  filter_upwards [(AnalyticMatrixInverse.analyticAt_det gamma hg).continuousAt.eventually_ne hd]
    with y hy
  exact (coordinateRicci_eq_trace gamma y hy b c).symm

/-- Actual Gaussian propagation,with fullPoint NEAR metric symmetry only.
The upstream divergence is the actual Einstein tensor's computed divergence;
its vanishing is not proved here. Mixed Ricci/K symmetry are NOT inputs. -/
theorem actual_propagation_of_contracted_bianchi (gamma : SpatialField) (Lambda : ℂ)
    (x : Point) (hgamma : ∀ i j, AnalyticAt ℂ (fun y => gamma y i j) x)
    (hdet : (gamma x).det ≠ 0)
    (hsym : ∀ᶠ y in 𝓝 x, ∀ i j, gamma y i j = gamma y j i)
    (hSpatial : ∀ᶠ y in 𝓝 x, ∀ i j,
      coordinateRicci gamma y i.succ j.succ = Lambda * gamma y i j)
    (hBianchi : ∀ b : Fin 4, actualEinsteinDivergence gamma Lambda x b = 0) :
    chartPartial 0 (hamiltonian gamma Lambda) x =
      2 * spatialCovectorDivergence gamma (momentum gamma) x -
        2 * tau gamma x * hamiltonian gamma Lambda x ∧
    (∀ i : SpatialIndex, chartPartial 0 (fun y => momentum gamma y i) x =
      chartPartial i.succ (hamiltonian gamma Lambda) x / 2 - tau gamma x * momentum gamma x i) := by
  have hANear : ∀ᶠ y in 𝓝 x, ∀ i j,
      AnalyticAt ℂ (fun z => gamma z i j) y :=
    Filter.eventually_all.mpr (fun i =>
      Filter.eventually_all.mpr (fun j => (hgamma i j).eventually_analyticAt))
  have hDNear := (AnalyticMatrixInverse.analyticAt_det gamma hgamma).continuousAt.eventually_ne hdet
  have hMixed : ∀ᶠ y in 𝓝 x, ∀ i : SpatialIndex,
      coordinateRicci gamma y i.succ 0 = coordinateRicci gamma y 0 i.succ := by
    filter_upwards [hANear, hDNear, hsym.eventually_nhds] with y hA hD hS
    intro i
    exact ActualGaussianRicciSymmetry.coordinateRicci_symmetric_at gamma y hA hD hS i.succ 0
  have hE : (fun y => chartMatrix (einsteinResidual gamma Lambda y)) =ᶠ[𝓝 x]
      reducedTensor gamma (hamiltonian gamma Lambda) (momentum gamma) := by
    filter_upwards [hSpatial, hMixed, hDNear, hsym] with y hS hM hD hG
    ext a b
    refine Fin.cases ?_ (fun i => ?_) a
    · refine Fin.cases ?_ (fun j => ?_) b
      · exact einsteinResidual_time_time gamma Lambda y hG hD hS
      · exact einsteinResidual_time_spatial gamma Lambda y j
    · refine Fin.cases ?_ (fun j => ?_) b
      · exact (einsteinResidual_spatial_time gamma Lambda y i).trans (hM i)
      · exact einsteinResidual_spatial_spatial gamma Lambda y hG hD hS i j
  have hH : AnalyticAt ℂ (hamiltonian gamma Lambda) x :=
    (analytic_ricci gamma x hgamma hdet 0 0).fun_add analyticAt_const
  have hD (b : Fin 4) : covariantDivergence gamma
      (reducedTensor gamma (hamiltonian gamma Lambda) (momentum gamma)) x b = 0 :=
    (divergence_congr hE b).symm.trans (hBianchi b)
  obtain ⟨h0, hi⟩ := reduced_divergence_formula gamma x hsym hgamma hdet
    (hamiltonian gamma Lambda) (momentum gamma) hH
  constructor
  · have hz := h0.symm.trans (hD 0)
    linear_combination -2 * hz
  · intro i
    have hz := (hi i).symm.trans (hD i.succ)
    linear_combination -hz

end ProjectiveTwistorEinsteinGerms.ActualGaussianPropagationEquation
