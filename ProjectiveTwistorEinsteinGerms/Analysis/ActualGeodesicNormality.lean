module

public import ProjectiveTwistorEinsteinGerms.Analysis.ActualGeodesicAcceleration

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.ActualGeodesicNormality

open FixedTangent PlaneWaves CoordinateFields Filter Matrix
open ActualNonlinearMetricPullback (jacobian pullback)
open ActualCoordinateCalculus ActualSpinTaylor ActualGeodesicAcceleration
open ActualLCTransformation ActualMetricCovariantSlotCommutator
open ActualMarkedMetricTaylor (matrixTaylor frameMatrix)
open ActualRadialNormalBridge GenericAnalyticGeodesic
open GenericGeodesicVelocityJacobian (Input)
open scoped BigOperators Topology

theorem quadratic_matrix_contraction (M : Matrix Index Index ℂ) (v : Point) :
    (∑ a : Index, ∑ b : Index, M a b * v a * v b) = v ⬝ᵥ (M *ᵥ v) := by
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  ring

theorem quadratic_jacobian_contraction (J Θ : Matrix Index Index ℂ) (v : Point) :
    (∑ a : Index, ∑ b : Index,
      (∑ r : Index, ∑ q : Index, Θ q r * J q a * J r b) * v a * v b) =
      ∑ q : Index, ∑ r : Index, Θ q r * (J *ᵥ v) q * (J *ᵥ v) r := by
  have hm (a b : Index) : (∑ r : Index, ∑ q : Index, Θ q r * J q a * J r b) =
      (J.transpose * Θ * J) a b := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro r _
    apply Finset.sum_congr rfl
    intro q _
    ring
  simp_rw [hm]
  rw [quadratic_matrix_contraction, quadratic_matrix_contraction,
    ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]

/-- Contract the actual LC transformation and cancel the SAME ordinary Jacobian inverse. -/
theorem radial_zero_of_acceleration (χ : Point → Point) (g : MetricField) (x : Point)
    (hχ : AnalyticAt ℂ χ x)
    (hg : ∀ p q, AnalyticAt ℂ (fun y => g y p q) (χ x))
    (hs : ∀ᶠ y in 𝓝 (χ x), ∀ p q, g y p q = g y q p)
    (hd : (pullback χ g x).det ≠ 0)
    (heq : ∀ p : Index, hessianAction χ x x p =
      -(∑ q : Index, ∑ r : Index,
        connection g (ordinaryMetricInverse g) (χ x) q r p *
          (jacobian χ x *ᵥ x) q * (jacobian χ x *ᵥ x) r)) :
    ∀ m : Index, (∑ a : Index, ∑ b : Index,
      connection (pullback χ g) (ordinaryMetricInverse (pullback χ g)) x a b m * x a * x b) = 0 := by
  let A : Index → Index → Point := fun a b m =>
    connection (pullback χ g) (ordinaryMetricInverse (pullback χ g)) x a b m
  let Q : Index → Index → Point := fun a b p => connectionNumerator χ g x a p b
  let R : Point := ∑ a : Index, ∑ b : Index, (x a * x b) • A a b
  let S : Point := ∑ a : Index, ∑ b : Index, (x a * x b) • Q a b
  have hLC (a b : Index) : jacobian χ x *ᵥ A a b = Q a b := by
    funext p
    exact connection_coordinate_law χ g x hχ hg hs hd a p b
  have hpush : jacobian χ x *ᵥ R = S := by
    change (jacobian χ x).mulVecLin
      (∑ a : Index, ∑ b : Index, (x a * x b) • A a b) =
      ∑ a : Index, ∑ b : Index, (x a * x b) • Q a b
    simp only [map_sum, map_smul, Matrix.mulVecLin_apply, hLC]
  have hS : S = 0 := by
    funext p
    change (∑ a : Index, ∑ b : Index, (x a * x b) • Q a b) p = 0
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    have ht (a b : Index) : (x a * x b) * Q a b p =
        coordPartial a (fun y => jacobian χ y p b) x * x a * x b +
        (∑ r : Index, ∑ q : Index,
          connection g (ordinaryMetricInverse g) (χ x) q r p *
            jacobian χ x q a * jacobian χ x r b) * x a * x b := by
      rw [show Q a b p = connectionNumerator χ g x a p b from rfl,
        connectionNumerator_apply]
      ring
    simp_rw [ht, Finset.sum_add_distrib]
    change hessianAction χ x x p + _ = 0
    have hquad := quadratic_jacobian_contraction (jacobian χ x)
      (fun q r : Index => connection g (ordinaryMetricInverse g) (χ x) q r p) x
    exact (congrArg (fun z : ℂ => hessianAction χ x x p + z) hquad).trans (by
      rw [heq p]
      exact neg_add_cancel _)
  have hInv : (jacobian χ x)⁻¹ * jacobian χ x = 1 :=
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (pullback_det_factors χ g x hd).1)
  have hR : R = 0 := by
    have hz := congrArg (fun v : Point => (jacobian χ x)⁻¹ *ᵥ v) (hpush.trans hS)
    simpa only [Matrix.mulVec_mulVec, hInv, Matrix.one_mulVec, Matrix.mulVec_zero] using hz
  intro m
  have hm := congrArg (fun v : Point => v m) hR
  change (∑ a : Index, ∑ b : Index, (x a * x b) • A a b) m = 0 at hm
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hm
  apply Eq.trans _ hm
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  change A a b m * x a * x b = (x a * x b) * A a b m
  ring

variable {P : Type*} [NormedAddCommGroup P]

theorem radial_zero_of_same_geodesic (g : P → MetricField) (q₀ : P) (x₀ : Point)
    (r : ℝ) (h : ℂ) (hhr : h ∈ Metric.ball (0 : ℂ) r)
    (E : Point ≃ₗ[ℂ] Point) (X V : Input P → Point) (χ : Point → Point)
    (hχ : AnalyticAt ℂ χ 0) (hχ0 : χ 0 = x₀)
    (hg : ∀ p q, AnalyticAt ℂ (fun y => g q₀ y p q) x₀)
    (hs : ∀ᶠ y in 𝓝 x₀, ∀ p q, g q₀ y p q = g q₀ y q p)
    (hd : ∀ᶠ ξ in 𝓝 (0 : Point), (pullback χ (g q₀) ξ).det ≠ 0)
    (hχX : ∀ x, χ x = X ((q₀, h⁻¹ • E x), h))
    (hODE : ∀ y ∈ Metric.ball ((q₀, (0 : Point)), (0 : ℂ)) r,
      HasDerivAt (fun s : ℂ => X (y.1, s)) (V y) y.2 ∧
      HasDerivAt (fun s : ℂ => V (y.1, s))
        (acceleration g y.1.1 (X y) (V y)) y.2)
    (hscale : ∀ t : ℂ, ‖t‖ ≤ 1 → ∀ (q : P) (v : Point) (s : ℂ),
      ((q, t • v), s) ∈ Metric.ball ((q₀, (0 : Point)), (0 : ℂ)) r →
      ((q, v), t * s) ∈ Metric.ball ((q₀, (0 : Point)), (0 : ℂ)) r →
      X ((q, t • v), s) = X ((q, v), t * s)) :
    ∀ᶠ ξ in 𝓝 (0 : Point), ∀ m : Index,
      (∑ a : Index, ∑ b : Index,
        connection (pullback χ (g q₀)) (ordinaryMetricInverse (pullback χ (g q₀))) ξ a b m *
          ξ a * ξ b) = 0 := by
  have hG : ∀ᶠ y in 𝓝 x₀, ∀ p q, AnalyticAt ℂ (fun z => g q₀ z p q) y :=
    eventually_all.mpr (fun p => eventually_all.mpr (fun q => (hg p q).eventually_analyticAt))
  have hT : Tendsto χ (𝓝 0) (𝓝 x₀) := by
    simpa only [hχ0] using hχ.continuousAt.tendsto
  have hEq := equation_of_same_geodesic g q₀ r h hhr E X V χ hχ hχX hODE hscale
  filter_upwards [hχ.eventually_analyticAt, hT.eventually hG,
    hT.eventually hs.eventually_nhds, hd, hEq] with ξ hχξ hgξ hsξ hdξ heqξ
  exact radial_zero_of_acceleration χ (g q₀) ξ hχξ hgξ hsξ hdξ heqξ

/-- An actual marked analytic normal chart for the supplied metric and SAME frame.
Its radial condition is proved from the constructed geodesic ODE, never assumed. -/
theorem exists_marked_analytic_normal_chart (g : MetricField) (x₀ : Point)
    (hg : ∀ p q, AnalyticAt ℂ (fun y => g y p q) x₀) (hd : (g x₀).det ≠ 0)
    (hs : ∀ᶠ y in 𝓝 x₀, ∀ p q, g y p q = g y q p)
    (E : Point ≃ₗ[ℂ] Point)
    (hGram : (frameMatrix E).transpose * g x₀ * frameMatrix E = FixedTangent.metric) :
    ∃ (χ ψ : Point → Point) (hχ : AnalyticAt ℂ χ 0) (hχ0 : χ 0 = x₀),
      AnalyticAt ℂ ψ x₀ ∧ ψ x₀ = 0 ∧
      HasFDerivAt χ E.toContinuousLinearEquiv.toContinuousLinearMap 0 ∧
      (fun x => ψ (χ x)) =ᶠ[𝓝 0] (fun x => x) ∧
      (fun x => χ (ψ x)) =ᶠ[𝓝 x₀] (fun x => x) ∧
      (∀ᶠ ξ in 𝓝 (0 : Point), ∀ m : Index,
        (∑ a : Index, ∑ b : Index,
          connection (pullback χ g) (ordinaryMetricInverse (pullback χ g)) ξ a b m *
            ξ a * ξ b) = 0) ∧
      FormalNormalMetric.IsMarkedMetric (matrixTaylor (pullback χ g)
        (ActualNonlinearMetricPullback.pullback_analytic χ hχ g x₀ hχ0 hg)) ∧
      FormalNormalMetric.GeodesicNormal (matrixTaylor (pullback χ g)
        (ActualNonlinearMetricPullback.pullback_analytic χ hχ g x₀ hχ0 hg)) := by
  let G : Point → MetricField := fun _ => g
  have hG : ∀ p q, AnalyticAt ℂ (fun y : Point × Point => G y.1 y.2 p q)
      ((0 : Point), x₀) := by
    intro p q
    have hSnd : AnalyticAt ℂ (fun y : Point × Point => y.2) ((0 : Point), x₀) :=
      analyticAt_snd
    exact (hg p q).comp_of_eq hSnd rfl
  obtain ⟨X, V, r, h, χ, ψ, _hr, _hh, hhr, hχ, hψ, hχ0, hψ0, hD,
      hχX, hleft, hright, hODE, hscale⟩ :=
    ActualMarkedGeodesicChart.exists_same_marked_geodesic_chart G 0 x₀ hG hd E
  have hA := ActualNonlinearMetricPullback.pullback_analytic χ hχ g x₀ hχ0 hg
  have hdet := ActualNonlinearMetricPullback.pullback_det_germ χ hχ g x₀ E hχ0 hg hD hGram
  have hRad := radial_zero_of_same_geodesic G 0 x₀ r h hhr E X V χ hχ hχ0 hg hs hdet hχX
    (fun y hy => (hODE y hy).2.2)
    (fun t ht q v s hL hR => (hscale t ht q v s hL hR).1)
  refine ⟨χ, ψ, hχ, hχ0, hψ, hψ0, hD, hleft, hright, hRad,
    ActualNonlinearMetricPullback.pullback_Taylor_marked χ hχ g x₀ E hχ0 hg hs hD hGram, ?_⟩
  exact geodesicNormal_of_actual_radial (pullback χ g) hA
    (ActualNonlinearMetricPullback.pullback_origin_det_ne_zero χ g x₀ E hχ0 hD hGram)
    (ActualNonlinearMetricPullback.pullback_symmetric_germ χ hχ g x₀ hχ0 hs) hRad

end ProjectiveTwistorEinsteinGerms.ActualGeodesicNormality
