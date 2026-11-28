module

public import ProjectiveTwistorEinsteinGerms.Curvature.MetricSolder
public import ProjectiveTwistorEinsteinGerms.Curvature.FiniteWaveGeometry

/-!
# The actual Levi-Civita connection in the same constructed metric solder

The coordinate derivative, metric, inverse and Christoffel symbols are the
existing actual fields. Invertibility is derived from the constructed frame.
Metric compatibility and differentiation of the actual constant Gram matrix
derive the eta-skew identity; it is not an extra connection hypothesis.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.MetricFrameConnection

open FixedTangent PlaneWaves CoordinateFields MetricFrameOperations
open scoped BigOperators Topology
open Filter

def solderMatrix (M : Matrix Index Index ℂ) : Matrix Index Index ℂ :=
  fun a b => MetricSolder.solder M (Pi.single b 1) a

theorem solderMatrix_eq (M : Matrix Index Index ℂ)
    (hD : IndefiniteMetricFrame.Admissible M) (hM : ∀ a b, M a b = M b a) :
    solderMatrix M = LinearMap.toMatrix' (MetricFrameBasis.frameEquiv M hD hM).toLinearMap := by
  ext a b
  exact (congrFun (MetricSolder.frameEquiv_apply M hD hM (Pi.single b 1)) a).symm

theorem solderMatrix_mulVec (M : Matrix Index Index ℂ)
    (hD : IndefiniteMetricFrame.Admissible M) (hM : ∀ a b, M a b = M b a) (v : Point) :
    (solderMatrix M).mulVec v = MetricSolder.solder M v := by
  rw [solderMatrix_eq M hD hM, LinearMap.toMatrix'_mulVec]
  exact MetricSolder.frameEquiv_apply M hD hM v

theorem solderMatrix_inverse (M : Matrix Index Index ℂ)
    (hD : IndefiniteMetricFrame.Admissible M) (hM : ∀ a b, M a b = M b a) :
    (solderMatrix M)⁻¹ =
      LinearMap.toMatrix' (MetricFrameBasis.frameEquiv M hD hM).symm.toLinearMap := by
  let e := MetricFrameBasis.frameEquiv M hD hM
  have hr : solderMatrix M * LinearMap.toMatrix' e.symm.toLinearMap = 1 := by
    rw [solderMatrix_eq M hD hM, ← LinearMap.toMatrix'_comp]
    change LinearMap.toMatrix' (e.toLinearMap.comp e.symm.toLinearMap) = 1
    rw [e.comp_symm, LinearMap.toMatrix'_id]
  have hu := Matrix.isUnit_det_of_right_inverse hr
  exact left_inv_eq_right_inv (Matrix.nonsing_inv_mul _ hu) hr

theorem solderMatrix_mul_inverse (M : Matrix Index Index ℂ)
    (hD : IndefiniteMetricFrame.Admissible M) (hM : ∀ a b, M a b = M b a) :
    solderMatrix M * (solderMatrix M)⁻¹ = 1 := by
  rw [solderMatrix_inverse M hD hM, solderMatrix_eq M hD hM,
    ← LinearMap.toMatrix'_comp]
  rw [LinearEquiv.comp_symm, LinearMap.toMatrix'_id]

theorem solderMatrix_inverse_mulVec (M : Matrix Index Index ℂ)
    (hD : IndefiniteMetricFrame.Admissible M) (hM : ∀ a b, M a b = M b a) (v : Point) :
    ((solderMatrix M)⁻¹).mulVec v = (MetricFrameBasis.frameEquiv M hD hM).symm v := by
  rw [solderMatrix_inverse M hD hM, LinearMap.toMatrix'_mulVec]
  rfl

def connectionVector (g inverse : MetricField) (x : Point) (a : Index) (v : Point) : Point :=
  fun m => ∑ n, connection g inverse x a n m * v n

def solderDerivative (g : MetricField) (x : Point) (a i : Index) : Point :=
  fun m => coordPartial a (fun y => solderMatrix (g y) m i) x

def covariantSolder (g inverse : MetricField) (x : Point) (a i : Index) : Point :=
  solderDerivative g x a i + connectionVector g inverse x a (fun m => solderMatrix (g x) m i)

/-- This is S inverse times (partial S plus Gamma S), with no chosen inverse field. -/
def frameConnection (g inverse : MetricField) (x : Point) (a : Index) : Matrix Index Index ℂ :=
  (solderMatrix (g x))⁻¹ * (show Matrix Index Index ℂ from fun m i => covariantSolder g inverse x a i m)

theorem frameConnection_column (g inverse : MetricField) (x : Point) (a i : Index)
    (hD : IndefiniteMetricFrame.Admissible (g x)) (hM : ∀ b c, g x b c = g x c b) :
    MetricSolder.solder (g x) (fun k => frameConnection g inverse x a k i) =
      covariantSolder g inverse x a i := by
  rw [← solderMatrix_mulVec (g x) hD hM]
  change (solderMatrix (g x)).mulVec
    (((solderMatrix (g x))⁻¹).mulVec (covariantSolder g inverse x a i)) = _
  rw [Matrix.mulVec_mulVec, solderMatrix_mul_inverse (g x) hD hM, Matrix.one_mulVec]

theorem metric_compatible (g inverse : MetricField) (x : Point)
    (hi : g x * inverse x = 1) (hM : ∀ y b c, g y b c = g y c b) (a b c : Index) :
    metricFirst g x a b c = (∑ m, g x c m * connection g inverse x a b m) +
      ∑ m, g x b m * connection g inverse x a c m := by
  rw [lower_connection g inverse x hi, lower_connection g inverse x hi]
  apply (CoordinateCurvature.lowerConnection_metric_compatibility (metricFirst g x) _ a b c).symm
  intro i j k
  apply congrArg (fun f : Point → ℂ => coordPartial i f x)
  funext y
  exact hM y j k

theorem pair_connection_left (g inverse : MetricField) (x : Point) (a : Index)
    (hM : ∀ b c, g x b c = g x c b) (u v : Point) :
    pair (g x) (connectionVector g inverse x a u) v =
      ∑ b, ∑ c, (∑ m, g x c m * connection g inverse x a b m) * u b * v c := by
  simp only [pair, connectionVector, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro c _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro m _
  rw [hM m c]
  ring

theorem pair_connection_right (g inverse : MetricField) (x : Point) (a : Index) (u v : Point) :
    pair (g x) u (connectionVector g inverse x a v) =
      ∑ b, ∑ c, (∑ m, g x b m * connection g inverse x a c m) * u b * v c := by
  simp only [pair, connectionVector, Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro b _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro c _
  apply Finset.sum_congr rfl
  intro m _
  ring

theorem metric_compatible_pair (g inverse : MetricField) (x : Point)
    (hi : g x * inverse x = 1) (hM : ∀ y b c, g y b c = g y c b)
    (a : Index) (u v : Point) :
    (∑ b, ∑ c, metricFirst g x a b c * u b * v c) =
      pair (g x) (connectionVector g inverse x a u) v +
        pair (g x) u (connectionVector g inverse x a v) := by
  rw [pair_connection_left g inverse x a (hM x), pair_connection_right]
  simp only [metric_compatible g inverse x hi hM, add_mul, Finset.sum_add_distrib]

theorem pair_single (M : Matrix Index Index ℂ) (i j : Index) :
    pair M (Pi.single i 1) (Pi.single j 1) = M i j := by
  simp [pair, Pi.single_apply]

theorem differentiated_gram (g : MetricField) (x : Point)
    (hx : x ∈ AnalyticMetricFrame.domain g) (hM : ∀ y b c, g y b c = g y c b)
    (hg : ∀ b c, AnalyticAt ℂ (fun y => g y b c) x) (a i j : Index) :
    (∑ b, ∑ c, metricFirst g x a b c * solderMatrix (g x) b i * solderMatrix (g x) c j) +
      pair (g x) (solderDerivative g x a i) (fun c => solderMatrix (g x) c j) +
      pair (g x) (fun b => solderMatrix (g x) b i) (solderDerivative g x a j) = 0 := by
  have hD := AnalyticMetricFrame.admissible_of_mem_domain hx
  have hs (i b : Index) : AnalyticAt ℂ (fun y => solderMatrix (g y) b i) x :=
    MetricSolder.analyticAt_solder_component hg hD (Pi.single i 1) b
  have hm (b c : Index) : HasDerivAt (fun t => g (shift x a t) b c)
      (metricFirst g x a b c) 0 := by
    have hh : AnalyticAt ℂ (fun y => g y b c) (shift x a 0) := by
      simpa only [shift_zero] using hg b c
    exact (hh.comp (FiniteWaveGeometry.analyticAt_shift x a)).differentiableAt.hasDerivAt
  have hd (i b : Index) : HasDerivAt (fun t => solderMatrix (g (shift x a t)) b i)
      (solderDerivative g x a i b) 0 := by
    have hh : AnalyticAt ℂ (fun y => solderMatrix (g y) b i) (shift x a 0) := by
      simpa only [shift_zero] using hs i b
    exact (hh.comp (FiniteWaveGeometry.analyticAt_shift x a)).differentiableAt.hasDerivAt
  have hp := HasDerivAt.fun_sum (u := Finset.univ) (fun b _ =>
    HasDerivAt.fun_sum (u := Finset.univ) (fun c _ =>
      ((hm b c).fun_mul (hd i b)).fun_mul (hd j c)))
  have ht : Tendsto (shift x a) (𝓝 0) (𝓝 x) := by
    have hc : ContinuousAt (shift x a) 0 := (continuous_shift x a).continuousAt
    simpa only [shift_zero] using hc.tendsto
  have he : (fun t => pair (g (shift x a t))
      (fun b => solderMatrix (g (shift x a t)) b i)
      (fun c => solderMatrix (g (shift x a t)) c j)) =ᶠ[𝓝 0] (fun _ => metric i j) := by
    filter_upwards [ht.eventually ((AnalyticMetricFrame.isOpen_domain g).mem_nhds hx)] with t ht
    exact (MetricSolder.solder_pair (g (shift x a t))
      (AnalyticMetricFrame.admissible_of_mem_domain ht) (hM (shift x a t))
      (Pi.single i 1) (Pi.single j 1)).trans (pair_single metric i j)
  have hz := (hp.congr_of_eventuallyEq he.symm).unique (hasDerivAt_const 0 (metric i j))
  simpa only [shift_zero, add_mul, Finset.sum_add_distrib, pair, solderDerivative] using hz

theorem covariantSolder_skew_pair (g inverse : MetricField) (x : Point)
    (hx : x ∈ AnalyticMetricFrame.domain g) (hM : ∀ y b c, g y b c = g y c b)
    (hg : ∀ b c, AnalyticAt ℂ (fun y => g y b c) x) (hi : g x * inverse x = 1)
    (a i j : Index) :
    pair (g x) (covariantSolder g inverse x a i) (fun c => solderMatrix (g x) c j) +
      pair (g x) (fun b => solderMatrix (g x) b i) (covariantSolder g inverse x a j) = 0 := by
  have hd := differentiated_gram g x hx hM hg a i j
  rw [metric_compatible_pair g inverse x hi hM] at hd
  have hl (u v w : Point) : pair (g x) (u + v) w = pair (g x) u w + pair (g x) v w := by
    simp only [pair, Pi.add_apply, mul_add, add_mul, Finset.sum_add_distrib]
  have hr (u v w : Point) : pair (g x) u (v + w) = pair (g x) u v + pair (g x) u w := by
    simp only [pair, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  unfold covariantSolder
  rw [hl, hr]
  linear_combination hd

theorem frameConnection_eta_skew (g inverse : MetricField) (x : Point)
    (hx : x ∈ AnalyticMetricFrame.domain g) (hM : ∀ y b c, g y b c = g y c b)
    (hg : ∀ b c, AnalyticAt ℂ (fun y => g y b c) x) (hi : g x * inverse x = 1)
    (a i j : Index) :
    (∑ k, metric k j * frameConnection g inverse x a k i) +
      (∑ k, metric i k * frameConnection g inverse x a k j) = 0 := by
  have hD := AnalyticMetricFrame.admissible_of_mem_domain hx
  have hh := covariantSolder_skew_pair g inverse x hx hM hg hi a i j
  rw [← frameConnection_column g inverse x a i hD (hM x),
    ← frameConnection_column g inverse x a j hD (hM x)] at hh
  change pair (g x) (MetricSolder.solder (g x) (fun k => frameConnection g inverse x a k i))
      (MetricSolder.solder (g x) (Pi.single j 1)) +
    pair (g x) (MetricSolder.solder (g x) (Pi.single i 1))
      (MetricSolder.solder (g x) (fun k => frameConnection g inverse x a k j)) = 0 at hh
  rw [MetricSolder.solder_pair _ hD (hM x), MetricSolder.solder_pair _ hD (hM x)] at hh
  simpa [pair, Pi.single_apply] using hh

end ProjectiveTwistorEinsteinGerms.MetricFrameConnection
