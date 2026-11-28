module

public import ProjectiveTwistorEinsteinGerms.Curvature.GaussianCoordinateConnection
public import ProjectiveTwistorEinsteinGerms.Curvature.MultiParameterNativeJets

/-!
# The actual time-time Ricci component of the same Gaussian metric

The inverse contraction removes the existing last-slot lowering.  The
Gaussian connection is the one already derived from the same metric.
The norm square is bilinear, with no complex conjugation.  Analyticity is
used only to differentiate the finite trace of the actual coefficients.
No evolution solution, contracted Bianchi identity or spin lift is assumed.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.GaussianCoordinateRicci

open FixedTangent PlaneWaves CoordinateFields CKConstraintNormal
open GaussianCoordinateResidual GaussianCoordinateConnection
open scoped BigOperators

theorem ricci_eq_raisedTrace (g inverse : MetricField) (x : Point)
    (hi : inverse x * g x = 1) (b c : Index) :
    WaveMetricGeometry.ricci g inverse x b c = ∑ a, raisedCurvature g inverse x a b c a := by
  unfold WaveMetricGeometry.ricci curvature
  calc
    _ = ∑ a, ∑ m, (inverse x * g x) a m * raisedCurvature g inverse x a b c m := by
      apply Finset.sum_congr rfl
      intro a _
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro m _
      rw [Matrix.mul_apply, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro d _
      ring
    _ = _ := by
      rw [hi]
      simp [Matrix.one_apply, ite_mul]

def raisedK (gamma : SpatialField) (x : Point) (i j : SpatialIndex) : ℂ :=
  ∑ k : SpatialIndex, (gamma x)⁻¹ i k * extrinsic gamma x j k

def tau (gamma : SpatialField) (x : Point) : ℂ := ∑ i : SpatialIndex, raisedK gamma x i i

def kineticTrace (gamma : SpatialField) (x : Point) : ℂ :=
  ∑ i : SpatialIndex, ∑ j : SpatialIndex, raisedK gamma x i j * raisedK gamma x j i

def bilinearNormSq (gamma : SpatialField) (x : Point) : ℂ :=
  ∑ i : SpatialIndex, ∑ j : SpatialIndex, ∑ k : SpatialIndex, ∑ l : SpatialIndex,
    (gamma x)⁻¹ i k * (gamma x)⁻¹ j l * extrinsic gamma x i j * extrinsic gamma x k l

theorem tau_eq_covariant_trace (gamma : SpatialField) (x : Point) :
    tau gamma x = ∑ i : SpatialIndex, ∑ j : SpatialIndex,
      (gamma x)⁻¹ i j * extrinsic gamma x i j := rfl

private theorem sum_swap_first_third (F : SpatialIndex → SpatialIndex → SpatialIndex → ℂ) :
    (∑ i, ∑ j, ∑ k, F i j k) = ∑ k, ∑ j, ∑ i, F i j k := by
  calc
    _ = ∑ i, ∑ k, ∑ j, F i j k := by
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_comm]
    _ = ∑ k, ∑ i, ∑ j, F i j k := by rw [Finset.sum_comm]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro k _
      rw [Finset.sum_comm]

theorem kineticTrace_eq_bilinearNormSq (gamma : SpatialField)
    (hsym : ∀ y i j, gamma y i j = gamma y j i) (x : Point) :
    kineticTrace gamma x = bilinearNormSq gamma x := by
  have ht : (gamma x).transpose = gamma x := by
    ext i j
    exact hsym x j i
  have hi : ((gamma x)⁻¹).transpose = (gamma x)⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, ht]
  have hG (i j : SpatialIndex) : (gamma x)⁻¹ i j = (gamma x)⁻¹ j i :=
    congrArg (fun M : SpatialMatrix => M j i) hi
  unfold kineticTrace raisedK bilinearNormSq
  simp only [Finset.sum_mul]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [sum_swap_first_third]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro l _
  rw [hG l j, extrinsic_symmetric gamma hsym x l k]
  ring

theorem analyticAt_chartPartial {f : Point → ℂ} {x : Point}
    (hf : AnalyticAt ℂ f x) (a : Fin 4) : AnalyticAt ℂ (chartPartial a f) x := by
  have h := MultiParameterNativeJets.analyticAt_coordinatePartial
    (P := ℂ) (F := fun u : ℂ × Point => f u.2) (u := (0, x))
      (hf.comp analyticAt_snd) (chartIndex a)
  simpa only [MultiParameterNativeJets.coordinatePartial, chartPartial] using!
    h.comp (f := fun y : Point => ((0 : ℂ), y)) (analyticAt_const.prod analyticAt_id)

theorem analyticAt_extrinsic (gamma : SpatialField) {x : Point}
    (hgamma : ∀ i j, AnalyticAt ℂ (fun y => gamma y i j) x) (i j : SpatialIndex) :
    AnalyticAt ℂ (fun y => extrinsic gamma y i j) x :=
  analyticAt_const.fun_mul (analyticAt_chartPartial (hgamma i j) 0)

theorem analyticAt_raisedK (gamma : SpatialField) {x : Point}
    (hgamma : ∀ i j, AnalyticAt ℂ (fun y => gamma y i j) x) (hdet : (gamma x).det ≠ 0)
    (i j : SpatialIndex) : AnalyticAt ℂ (fun y => raisedK gamma y i j) x := by
  unfold raisedK
  apply Finset.analyticAt_fun_sum
  intro k _
  exact (AnalyticMatrixInverse.analyticAt_inverse_component gamma hgamma hdet i k).fun_mul
    (analyticAt_extrinsic gamma hgamma j k)

theorem analyticAt_tau (gamma : SpatialField) {x : Point}
    (hgamma : ∀ i j, AnalyticAt ℂ (fun y => gamma y i j) x) (hdet : (gamma x).det ≠ 0) :
    AnalyticAt ℂ (tau gamma) x := by
  unfold tau
  apply Finset.analyticAt_fun_sum
  intro i _
  exact analyticAt_raisedK gamma hgamma hdet i i

theorem time_derivative_tau (gamma : SpatialField) (x : Point)
    (hgamma : ∀ i j, AnalyticAt ℂ (fun y => gamma y i j) x) (hdet : (gamma x).det ≠ 0) :
    chartPartial 0 (tau gamma) x =
      ∑ i : SpatialIndex, chartPartial 0 (fun y => raisedK gamma y i i) x := by
  have hd (i : SpatialIndex) :
      HasDerivAt (fun t : ℂ => raisedK gamma (shift x (chartIndex 0) t) i i)
        (chartPartial 0 (fun y => raisedK gamma y i i) x) 0 := by
    have hf := analyticAt_raisedK gamma hgamma hdet i i
    have hf' : AnalyticAt ℂ (fun y => raisedK gamma y i i) (shift x (chartIndex 0) 0) := by
      simpa only [shift_zero] using hf
    exact (hf'.comp (FiniteWaveGeometry.analyticAt_shift x (chartIndex 0))).differentiableAt.hasDerivAt
  exact (HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => hd i)).deriv

def chartRaisedCurvature (gamma : SpatialField) (x : Point) (a b c d : Fin 4) : ℂ :=
  raisedCurvature (metric gamma) (inverse gamma) x
    (chartIndex a) (chartIndex b) (chartIndex c) (chartIndex d)

theorem coordinateRicci_eq_trace (gamma : SpatialField) (x : Point) (hdet : (gamma x).det ≠ 0)
    (b c : Fin 4) : coordinateRicci gamma x b c =
      ∑ a : Fin 4, chartRaisedCurvature gamma x a b c a := by
  change WaveMetricGeometry.ricci (metric gamma) (inverse gamma) x (chartIndex b) (chartIndex c) = _
  rw [ricci_eq_raisedTrace _ _ x (metric_inverse gamma x hdet).2]
  exact (chartIndex.sum_comp (fun a => raisedCurvature (metric gamma) (inverse gamma) x
    a (chartIndex b) (chartIndex c) a)).symm

theorem chartRaisedCurvature_eq (gamma : SpatialField) (x : Point) (a b c d : Fin 4) :
    chartRaisedCurvature gamma x a b c d =
      chartPartial a (fun y => chartConnection gamma y b c d) x -
        chartPartial b (fun y => chartConnection gamma y a c d) x +
          ∑ n : Fin 4, (chartConnection gamma x a n d * chartConnection gamma x b c n -
            chartConnection gamma x b n d * chartConnection gamma x a c n) := by
  unfold chartRaisedCurvature raisedCurvature
  rw [← chartIndex.sum_comp (fun n =>
    connection (metric gamma) (inverse gamma) x (chartIndex a) n (chartIndex d) *
      connection (metric gamma) (inverse gamma) x (chartIndex b) (chartIndex c) n -
    connection (metric gamma) (inverse gamma) x (chartIndex b) n (chartIndex d) *
      connection (metric gamma) (inverse gamma) x (chartIndex a) (chartIndex c) n)]
  rfl

theorem chartRaisedCurvature_same_first (gamma : SpatialField) (x : Point) (a c d : Fin 4) :
    chartRaisedCurvature gamma x a a c d = 0 := by
  rw [chartRaisedCurvature_eq]
  simp

theorem chartRaisedCurvature_spatial_zero_zero_trace (gamma : SpatialField) (x : Point)
    (i : SpatialIndex) :
    chartRaisedCurvature gamma x i.succ 0 0 i.succ =
      -chartPartial 0 (fun y => raisedK gamma y i i) x -
        ∑ j : SpatialIndex, raisedK gamma x i j * raisedK gamma x j i := by
  rw [chartRaisedCurvature_eq, Fin.sum_univ_succ]
  simp [chartPartial, coordPartial, chartConnection_time_time,
    chartConnection_time_spatial_spatial, chartConnection_spatial_time_spatial,
    raisedK, Finset.sum_neg_distrib, sub_eq_add_neg, mul_comm]

theorem ricci_time_time_kineticTrace (gamma : SpatialField) (x : Point)
    (hgamma : ∀ i j, AnalyticAt ℂ (fun y => gamma y i j) x) (hdet : (gamma x).det ≠ 0) :
    coordinateRicci gamma x 0 0 = -chartPartial 0 (tau gamma) x - kineticTrace gamma x := by
  rw [coordinateRicci_eq_trace gamma x hdet, Fin.sum_univ_succ, chartRaisedCurvature_same_first]
  simp only [zero_add, chartRaisedCurvature_spatial_zero_zero_trace]
  rw [Finset.sum_sub_distrib, Finset.sum_neg_distrib, ← time_derivative_tau gamma x hgamma hdet]
  rfl

theorem ricci_time_time (gamma : SpatialField)
    (hsym : ∀ y i j, gamma y i j = gamma y j i) (x : Point)
    (hgamma : ∀ i j, AnalyticAt ℂ (fun y => gamma y i j) x) (hdet : (gamma x).det ≠ 0) :
    coordinateRicci gamma x 0 0 = -chartPartial 0 (tau gamma) x - bilinearNormSq gamma x := by
  rw [ricci_time_time_kineticTrace gamma x hgamma hdet,
    kineticTrace_eq_bilinearNormSq gamma hsym x]

end ProjectiveTwistorEinsteinGerms.GaussianCoordinateRicci
