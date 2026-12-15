module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_6e_designated_path_composition_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_7_affine_recognition_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_8_3_physical_arrow_groupoid_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_fixed_mark_canonical_affine_composition_v1
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Analytic.Uniqueness

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology BigOperators Matrix Classical

/- The coordinate-change calculations below are the local ones from
S_h_4c2c_exact_moving_recenter_double_shift_thin_v1_v1 and the analytic
pullback calculation from S_8_3_general_germ_physical_hom_v1_v1. Here
they are used on the specified parents instead of shrinking the incoming
point into an auxiliary ball depending on the outgoing arrow. -/

private lemma path1_jacobian_id_at (F : Point → Point) (x : Point)
    (hDF : HasFDerivAt F (ContinuousLinearMap.id ℂ Point) x) :
    ActualNonlinearMetricPullback.jacobian F x = 1 := by
  change LinearMap.toMatrix' (fderiv ℂ F x).toLinearMap = 1
  rw [hDF.fderiv]
  exact LinearMap.toMatrix'_id


private lemma path1_hasFDerivAt_jacobian (F : Point → Point) (x : Point)
    (hF : DifferentiableAt ℂ F x) :
    HasFDerivAt F (Matrix.toLin' (ActualNonlinearMetricPullback.jacobian F x)).toContinuousLinearMap x := by
  have hclm : (Matrix.toLin' (ActualNonlinearMetricPullback.jacobian F x)).toContinuousLinearMap =
      fderiv ℂ F x := by
    apply ContinuousLinearMap.ext; intro v
    change (LinearMap.toMatrix' (fderiv ℂ F x).toLinearMap).mulVec v = fderiv ℂ F x v
    exact LinearMap.toMatrix'_mulVec (fderiv ℂ F x).toLinearMap v
  rw [hclm]
  exact hF.hasFDerivAt


private lemma path1_toCLM_comp (M N : Matrix Index Index ℂ) :
    (Matrix.toLin' M).toContinuousLinearMap.comp (Matrix.toLin' N).toContinuousLinearMap =
      (Matrix.toLin' (M * N)).toContinuousLinearMap := by
  apply ContinuousLinearMap.ext; intro v
  change M.mulVec (N.mulVec v) = (M * N).mulVec v
  exact Matrix.mulVec_mulVec v M N


private lemma path1_pullback_comp_at (Ξ₁ Ξ₂ : Point → Point) (h : MetricField) (y : Point)
    (h₁ : DifferentiableAt ℂ Ξ₁ (Ξ₂ y)) (h₂ : DifferentiableAt ℂ Ξ₂ y) :
    ActualNonlinearMetricPullback.pullback (fun z => Ξ₁ (Ξ₂ z)) h y =
      ActualNonlinearMetricPullback.pullback Ξ₂ (ActualNonlinearMetricPullback.pullback Ξ₁ h) y := by
  have hjac : ActualNonlinearMetricPullback.jacobian (fun z => Ξ₁ (Ξ₂ z)) y =
      ActualNonlinearMetricPullback.jacobian Ξ₁ (Ξ₂ y) *
        ActualNonlinearMetricPullback.jacobian Ξ₂ y := by
    change LinearMap.toMatrix' (fderiv ℂ (Ξ₁ ∘ Ξ₂) y).toLinearMap = _
    rw [fderiv_comp y h₁ h₂]
    exact LinearMap.toMatrix'_comp (fderiv ℂ Ξ₁ (Ξ₂ y)).toLinearMap (fderiv ℂ Ξ₂ y).toLinearMap
  change (ActualNonlinearMetricPullback.jacobian (fun z => Ξ₁ (Ξ₂ z)) y)ᵀ * h (Ξ₁ (Ξ₂ y)) *
      ActualNonlinearMetricPullback.jacobian (fun z => Ξ₁ (Ξ₂ z)) y =
    (ActualNonlinearMetricPullback.jacobian Ξ₂ y)ᵀ *
      ((ActualNonlinearMetricPullback.jacobian Ξ₁ (Ξ₂ y))ᵀ * h (Ξ₁ (Ξ₂ y)) *
        ActualNonlinearMetricPullback.jacobian Ξ₁ (Ξ₂ y)) *
      ActualNonlinearMetricPullback.jacobian Ξ₂ y
  rw [hjac, Matrix.transpose_mul]
  simp only [Matrix.mul_assoc]


private lemma path1_pullback_comp_germ (Ξ₁ Ξ₂ : Point → Point) (h g₁ g₂ : MetricField) (x : Point)
    (h₁ : AnalyticAt ℂ Ξ₁ (Ξ₂ x)) (h₂ : AnalyticAt ℂ Ξ₂ x)
    (hp₁ : ActualNonlinearMetricPullback.pullback Ξ₁ h =ᶠ[𝓝 (Ξ₂ x)] g₁)
    (hp₂ : ActualNonlinearMetricPullback.pullback Ξ₂ g₁ =ᶠ[𝓝 x] g₂) :
    ActualNonlinearMetricPullback.pullback (fun z => Ξ₁ (Ξ₂ z)) h =ᶠ[𝓝 x] g₂ := by
  have hT : Tendsto Ξ₂ (𝓝 x) (𝓝 (Ξ₂ x)) := h₂.continuousAt.tendsto
  filter_upwards [hT.eventually h₁.eventually_analyticAt, hT.eventually hp₁,
    h₂.eventually_analyticAt, hp₂] with y hy1 hy2 hy3 hy4
  rw [path1_pullback_comp_at Ξ₁ Ξ₂ h y hy1.differentiableAt hy3.differentiableAt]
  change (ActualNonlinearMetricPullback.jacobian Ξ₂ y)ᵀ *
      ActualNonlinearMetricPullback.pullback Ξ₁ h (Ξ₂ y) *
      ActualNonlinearMetricPullback.jacobian Ξ₂ y = g₂ y
  rw [hy2]; exact hy4


private lemma path1_right_inv_of_left_inv (φ ψ : Point → Point) (a : Point)
    (hφ : AnalyticAt ℂ φ a) (hψ : AnalyticAt ℂ ψ (φ a))
    (hleft : (fun x => ψ (φ x)) =ᶠ[𝓝 a] id) :
    (fun z => φ (ψ z)) =ᶠ[𝓝 (φ a)] id := by
  have hcomp_d : (fderiv ℂ ψ (φ a)).comp (fderiv ℂ φ a) = ContinuousLinearMap.id ℂ Point := by
    have hd := (hψ.differentiableAt.hasFDerivAt.comp a hφ.differentiableAt.hasFDerivAt).fderiv
    rw [← hd]
    change fderiv ℂ (fun x => ψ (φ x)) a = ContinuousLinearMap.id ℂ Point
    rw [Filter.EventuallyEq.fderiv_eq hleft, fderiv_id]
  let Mφ := ActualNonlinearMetricPullback.jacobian φ a
  let Mψ := ActualNonlinearMetricPullback.jacobian ψ (φ a)
  have hmul1 : Mψ * Mφ = 1 := by
    have h1 := LinearMap.toMatrix'_comp (fderiv ℂ ψ (φ a)).toLinearMap (fderiv ℂ φ a).toLinearMap
    change LinearMap.toMatrix' (fderiv ℂ ψ (φ a)).toLinearMap *
        LinearMap.toMatrix' (fderiv ℂ φ a).toLinearMap = 1
    rw [← h1]
    have h2 : ((fderiv ℂ ψ (φ a)).comp (fderiv ℂ φ a)).toLinearMap = LinearMap.id := by
      rw [hcomp_d]; rfl
    change LinearMap.toMatrix' ((fderiv ℂ ψ (φ a)).comp (fderiv ℂ φ a)).toLinearMap = 1
    rw [h2]; exact LinearMap.toMatrix'_id
  have hdetφ : Mφ.det ≠ 0 := by
    intro hz
    have h1 := congrArg Matrix.det hmul1
    rw [Matrix.det_mul, hz, mul_zero, Matrix.det_one] at h1
    exact zero_ne_one h1
  have hinv_eq : Mψ = Mφ⁻¹ := by
    calc Mψ = Mψ * 1 := (Matrix.mul_one Mψ).symm
      _ = Mψ * (Mφ * Mφ⁻¹) := by rw [Matrix.mul_nonsing_inv Mφ (isUnit_iff_ne_zero.mpr hdetφ)]
      _ = (Mψ * Mφ) * Mφ⁻¹ := (Matrix.mul_assoc Mψ Mφ Mφ⁻¹).symm
      _ = Mφ⁻¹ := by rw [hmul1, Matrix.one_mul]
  have hmul2 : Mφ * Mψ = 1 := by
    rw [hinv_eq]
    exact Matrix.mul_nonsing_inv Mφ (isUnit_iff_ne_zero.mpr hdetφ)
  let L_eq : Point ≃L[ℂ] Point :=
    (LinearEquiv.ofLinearMap (Matrix.toLin' Mφ) (Matrix.toLin' Mψ)
      (by rw [← Matrix.toLin'_mul, hmul2, Matrix.toLin'_one])
      (by rw [← Matrix.toLin'_mul, hmul1, Matrix.toLin'_one])).toContinuousLinearEquiv
  have hLeq : (L_eq : Point →L[ℂ] Point) = fderiv ℂ φ a := by
    apply ContinuousLinearMap.ext; intro v
    change (LinearMap.toMatrix' (fderiv ℂ φ a).toLinearMap).mulVec v = fderiv ℂ φ a v
    exact LinearMap.toMatrix'_mulVec (fderiv ℂ φ a).toLinearMap v
  have hstrict : HasStrictFDerivAt φ (L_eq : Point →L[ℂ] Point) a := by
    rw [hLeq]; exact hφ.hasStrictFDerivAt
  let e := hstrict.toOpenPartialHomeomorph φ
  have ha_src : a ∈ e.source := hstrict.mem_toOpenPartialHomeomorph_source
  have hφa_tgt : φ a ∈ e.target := e.map_source ha_src
  have hesymm_φa : e.symm (φ a) = a := e.left_inv ha_src
  have htend : Tendsto e.symm (𝓝 (φ a)) (𝓝 a) := by
    have hc := (e.continuousOn_symm.continuousAt (e.open_target.mem_nhds hφa_tgt)).tendsto
    rw [hesymm_φa] at hc
    exact hc
  filter_upwards [e.open_target.mem_nhds hφa_tgt, htend.eventually hleft] with z hz hle
  have hrinv : φ (e.symm z) = z := e.right_inv hz
  change ψ (φ (e.symm z)) = e.symm z at hle
  rw [hrinv] at hle
  change φ (ψ z) = z
  rw [hle, hrinv]


private lemma path1_normalChart_inv_near {Λ : ℂ} {g hN : MetricField} {ρ : ℝ}
    {E : Point → Matrix Index Index ℂ} {φ ψ : Point → Point}
    (hNC : IsCanonicalNormalChartOf Λ g hN ρ E φ ψ) {a : Point} (ha : a ∈ Metric.ball (0 : Point) ρ) :
    ∃ W ∈ 𝓝 (φ a), IsOpen W ∧ ∀ z ∈ W,
      AnalyticAt ℂ ψ z ∧ ψ z ∈ Metric.ball (0 : Point) ρ ∧ φ (ψ z) = z := by
  have hBa := hNC.2.2.2.2.2.2.2.2.2.2 a ha
  have hLeft : (fun x => ψ (φ x)) =ᶠ[𝓝 a] id :=
    Filter.Eventually.mono (Metric.isOpen_ball.mem_nhds ha) fun x hx =>
      (hNC.2.2.2.2.2.2.2.2.2.2 x hx).2.2.1
  have hRight : (fun z => φ (ψ z)) =ᶠ[𝓝 (φ a)] id :=
    path1_right_inv_of_left_inv φ ψ a hBa.1 hBa.2.1 hLeft
  have hBall : ∀ᶠ z in 𝓝 (φ a), ψ z ∈ Metric.ball (0 : Point) ρ :=
    hBa.2.1.continuousAt.preimage_mem_nhds (by rw [hBa.2.2.1]; exact Metric.isOpen_ball.mem_nhds ha)
  have hAll : ∀ᶠ z in 𝓝 (φ a),
      AnalyticAt ℂ ψ z ∧ ψ z ∈ Metric.ball (0 : Point) ρ ∧ φ (ψ z) = z := by
    filter_upwards [hBa.2.1.eventually_analyticAt, hBall, hRight] with z h1 h2 h3
    exact ⟨h1, h2, h3⟩
  rcases mem_nhds_iff.mp hAll with ⟨W, hWsub, hWo, hmem⟩
  exact ⟨W, hWo.mem_nhds hmem, hWo, fun z hz => hWsub hz⟩


private lemma path1_genToNormal {Λ : ℂ} {g₁ g₂ hN₁ hN₂ : MetricField} {ρ₁ ρ₂ : ℝ}
    {E₁ E₂ : Point → Matrix Index Index ℂ} {φ₁ ψ₁ φ₂ ψ₂ : Point → Point}
    {F : Point → Point} {A : FullSpinGroup.Spin}
    (hNC₁ : IsCanonicalNormalChartOf Λ g₁ hN₁ ρ₁ E₁ φ₁ ψ₁)
    (hNC₂ : IsCanonicalNormalChartOf Λ g₂ hN₂ ρ₂ E₂ φ₂ ψ₂)
    (hGen : IsGeneralPhysicalSpinIsometry g₁ g₂ ρ₂ E₂ φ₂ ψ₂ F A) :
    IsPhysicalSpinIsometry hN₁ hN₂ ρ₂ E₂ (fun u => ψ₂ (F (φ₁ u))) A ∧
    (fun u => ψ₂ (F (φ₁ u))) 0 = ψ₂ (F 0) := by
  rcases hGen with ⟨hFan, ha2, hφψF, hDF, hPullF⟩
  have hB2 := hNC₂.2.2.2.2.2.2.2.2.2.2 (ψ₂ (F 0)) ha2
  have hB10 := hNC₁.2.2.2.2.2.2.2.2.2.2 0 (Metric.mem_ball_self hNC₁.1.1)
  have hψ2F : AnalyticAt ℂ ψ₂ (F 0) := by
    have h := hB2.2.1; rwa [hφψF] at h
  have hφ10 : φ₁ 0 = 0 := hNC₁.2.2.2.1
  have hFφ1 : AnalyticAt ℂ (fun u => F (φ₁ u)) 0 := hFan.comp_of_eq hNC₁.2.2.1 hφ10
  have hAn : AnalyticAt ℂ (fun u => ψ₂ (F (φ₁ u))) 0 := hψ2F.comp_of_eq hFφ1 (by simp [hφ10])
  have h0 : (fun u => ψ₂ (F (φ₁ u))) 0 = ψ₂ (F 0) := by simp [hφ10]
  have hLeft2 : (fun x => ψ₂ (φ₂ x)) =ᶠ[𝓝 (ψ₂ (F 0))] id :=
    Filter.Eventually.mono (Metric.isOpen_ball.mem_nhds ha2) fun x hx =>
      (hNC₂.2.2.2.2.2.2.2.2.2.2 x hx).2.2.1
  have hMul2 : ActualNonlinearMetricPullback.jacobian ψ₂ (F 0) *
      ActualNonlinearMetricPullback.jacobian φ₂ (ψ₂ (F 0)) = 1 := by
    have hDcomp := (hB2.2.1.differentiableAt.hasFDerivAt.comp (ψ₂ (F 0))
      hB2.1.differentiableAt.hasFDerivAt).fderiv
    have hId : fderiv ℂ (fun x => ψ₂ (φ₂ x)) (ψ₂ (F 0)) = ContinuousLinearMap.id ℂ Point := by
      rw [Filter.EventuallyEq.fderiv_eq hLeft2, fderiv_id]
    have h1 : (fderiv ℂ ψ₂ (F 0)).comp (fderiv ℂ φ₂ (ψ₂ (F 0))) = ContinuousLinearMap.id ℂ Point := by
      have h0' := hDcomp.symm.trans hId
      rwa [hφψF] at h0'
    change LinearMap.toMatrix' (fderiv ℂ ψ₂ (F 0)).toLinearMap *
        LinearMap.toMatrix' (fderiv ℂ φ₂ (ψ₂ (F 0))).toLinearMap = 1
    rw [← LinearMap.toMatrix'_comp]
    have h2 : ((fderiv ℂ ψ₂ (F 0)).comp (fderiv ℂ φ₂ (ψ₂ (F 0)))).toLinearMap = LinearMap.id := by
      rw [h1]; rfl
    change LinearMap.toMatrix' ((fderiv ℂ ψ₂ (F 0)).comp (fderiv ℂ φ₂ (ψ₂ (F 0)))).toLinearMap = 1
    rw [h2]; exact LinearMap.toMatrix'_id
  have hDcomp1 : HasFDerivAt (fun u => ψ₂ (F (φ₁ u)))
      ((Matrix.toLin' (ActualNonlinearMetricPullback.jacobian ψ₂ (F 0))).toContinuousLinearMap.comp
        ((Matrix.toLin' ((ActualNonlinearMetricPullback.jacobian φ₂ (ψ₂ (F 0)) *
          E₂ (ψ₂ (F 0))) * FullSpinGroup.vectorMatrix A)).toContinuousLinearMap.comp
          (ContinuousLinearMap.id ℂ Point))) 0 := by
    have hd1 : HasFDerivAt (fun u => F (φ₁ u))
        ((Matrix.toLin' ((ActualNonlinearMetricPullback.jacobian φ₂ (ψ₂ (F 0)) *
          E₂ (ψ₂ (F 0))) * FullSpinGroup.vectorMatrix A)).toContinuousLinearMap.comp
          (ContinuousLinearMap.id ℂ Point)) 0 := by
      have hDF' : HasFDerivAt F
          (Matrix.toLin' ((ActualNonlinearMetricPullback.jacobian φ₂ (ψ₂ (F 0)) *
            E₂ (ψ₂ (F 0))) * FullSpinGroup.vectorMatrix A)).toContinuousLinearMap (φ₁ 0) := by
        rw [hφ10]; exact hDF
      exact hDF'.comp 0 hNC₁.2.2.2.2.1
    have hd2 : HasFDerivAt ψ₂
        (Matrix.toLin' (ActualNonlinearMetricPullback.jacobian ψ₂ (F 0))).toContinuousLinearMap
        (F (φ₁ 0)) := by
      rw [hφ10]; exact path1_hasFDerivAt_jacobian ψ₂ (F 0) hψ2F.differentiableAt
    exact hd2.comp 0 hd1
  have hD : HasFDerivAt (fun u => ψ₂ (F (φ₁ u)))
      (Matrix.toLin' (E₂ (ψ₂ (F 0)) * FullSpinGroup.vectorMatrix A)).toContinuousLinearMap 0 := by
    rw [ContinuousLinearMap.comp_id, path1_toCLM_comp, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      hMul2, Matrix.one_mul] at hDcomp1
    exact hDcomp1
  have hPullψ2 : ActualNonlinearMetricPullback.pullback ψ₂ hN₂ =ᶠ[𝓝 (F 0)] g₂ := by
    have h := hB2.2.2.2.2; rwa [hφψF] at h
  have hPull1 : ActualNonlinearMetricPullback.pullback (fun u => ψ₂ (F u)) hN₂ =ᶠ[𝓝 (0 : Point)] g₁ :=
    path1_pullback_comp_germ ψ₂ F hN₂ g₂ g₁ 0 hψ2F hFan hPullψ2 hPullF
  have hPull : ActualNonlinearMetricPullback.pullback (fun u => ψ₂ (F (φ₁ u))) hN₂ =ᶠ[𝓝 (0 : Point)] hN₁ :=
    path1_pullback_comp_germ (fun z => ψ₂ (F z)) φ₁ hN₂ g₁ hN₁ 0
      (by rw [hφ10]; exact hψ2F.comp hFan) hNC₁.2.2.1
      (by rw [hφ10]; exact hPull1) hB10.2.2.2.1
  exact ⟨⟨hAn, by rw [h0]; exact ha2, by rw [h0]; exact hD, hPull⟩, h0⟩


private lemma path1_normalToGen {Λ : ℂ} {g₁ g₂ hN₁ hN₂ : MetricField} {ρ₁ ρ₂ : ℝ}
    {E₁ E₂ : Point → Matrix Index Index ℂ} {φ₁ ψ₁ φ₂ ψ₂ : Point → Point}
    {Ξ : Point → Point} {A : FullSpinGroup.Spin}
    (hNC₁ : IsCanonicalNormalChartOf Λ g₁ hN₁ ρ₁ E₁ φ₁ ψ₁)
    (hNC₂ : IsCanonicalNormalChartOf Λ g₂ hN₂ ρ₂ E₂ φ₂ ψ₂)
    (hPhys : IsPhysicalSpinIsometry hN₁ hN₂ ρ₂ E₂ Ξ A) :
    IsGeneralPhysicalSpinIsometry g₁ g₂ ρ₂ E₂ φ₂ ψ₂ (fun x => φ₂ (Ξ (ψ₁ x))) A ∧
    (fun x => φ₂ (Ξ (ψ₁ x))) 0 = φ₂ (Ξ 0) := by
  rcases hPhys with ⟨hΞan, hΞ0ball, hDΞ, hPullΞ⟩
  have hB2 := hNC₂.2.2.2.2.2.2.2.2.2.2 (Ξ 0) hΞ0ball
  have hB10 := hNC₁.2.2.2.2.2.2.2.2.2.2 0 (Metric.mem_ball_self hNC₁.1.1)
  have hψ10 : ψ₁ 0 = 0 := hNC₁.2.2.2.2.2.2.1
  have hAn : AnalyticAt ℂ (fun x => φ₂ (Ξ (ψ₁ x))) 0 := by
    have h1 : AnalyticAt ℂ (fun x => Ξ (ψ₁ x)) 0 := hΞan.comp_of_eq hNC₁.2.2.2.2.2.1 hψ10
    exact hB2.1.comp_of_eq h1 (by simp [hψ10])
  have hF0 : (fun x => φ₂ (Ξ (ψ₁ x))) 0 = φ₂ (Ξ 0) := by simp [hψ10]
  have hψ2F0 : ψ₂ ((fun x => φ₂ (Ξ (ψ₁ x))) 0) = Ξ 0 := by rw [hF0]; exact hB2.2.2.1
  have hD1 : HasFDerivAt (fun x => φ₂ (Ξ (ψ₁ x)))
      ((Matrix.toLin' (ActualNonlinearMetricPullback.jacobian φ₂ (Ξ 0))).toContinuousLinearMap.comp
        ((Matrix.toLin' (E₂ (Ξ 0) * FullSpinGroup.vectorMatrix A)).toContinuousLinearMap.comp
          (ContinuousLinearMap.id ℂ Point))) 0 := by
    have hd1 : HasFDerivAt (fun x => Ξ (ψ₁ x))
        ((Matrix.toLin' (E₂ (Ξ 0) * FullSpinGroup.vectorMatrix A)).toContinuousLinearMap.comp
          (ContinuousLinearMap.id ℂ Point)) 0 := by
      have hDΞ' : HasFDerivAt Ξ
          (Matrix.toLin' (E₂ (Ξ 0) * FullSpinGroup.vectorMatrix A)).toContinuousLinearMap (ψ₁ 0) := by
        rw [hψ10]; exact hDΞ
      exact hDΞ'.comp 0 hNC₁.2.2.2.2.2.2.2.1
    have hd2 : HasFDerivAt φ₂
        (Matrix.toLin' (ActualNonlinearMetricPullback.jacobian φ₂ (Ξ 0))).toContinuousLinearMap
        (Ξ (ψ₁ 0)) := by
      rw [hψ10]; exact path1_hasFDerivAt_jacobian φ₂ (Ξ 0) hB2.1.differentiableAt
    exact hd2.comp 0 hd1
  have hD : HasFDerivAt (fun x => φ₂ (Ξ (ψ₁ x)))
      (Matrix.toLin' ((ActualNonlinearMetricPullback.jacobian φ₂ (Ξ 0) * E₂ (Ξ 0)) *
        FullSpinGroup.vectorMatrix A)).toContinuousLinearMap 0 := by
    rw [ContinuousLinearMap.comp_id, path1_toCLM_comp, ← Matrix.mul_assoc] at hD1
    exact hD1
  have hPull1 : ActualNonlinearMetricPullback.pullback (fun u => φ₂ (Ξ u)) g₂ =ᶠ[𝓝 (0 : Point)] hN₁ :=
    path1_pullback_comp_germ φ₂ Ξ g₂ hN₂ hN₁ 0 hB2.1 hΞan hB2.2.2.2.1 hPullΞ
  have hPull : ActualNonlinearMetricPullback.pullback (fun x => φ₂ (Ξ (ψ₁ x))) g₂ =ᶠ[𝓝 (0 : Point)] g₁ :=
    path1_pullback_comp_germ (fun u => φ₂ (Ξ u)) ψ₁ g₂ hN₁ g₁ 0
      (by rw [hψ10]; exact hB2.1.comp hΞan) hNC₁.2.2.2.2.2.1
      (by rw [hψ10]; exact hPull1) (by rw [hNC₁.2.2.2.1] at hB10; exact hB10.2.2.2.2)
  exact ⟨⟨hAn, by rw [hψ2F0]; exact hΞ0ball, by rw [hψ2F0, hF0], by rw [hψ2F0]; exact hD, hPull⟩, hF0⟩


private lemma pathPullbackId (g : MetricField) :
    ActualNonlinearMetricPullback.pullback id g = g := by
  funext x; ext a b
  unfold ActualNonlinearMetricPullback.pullback ActualNonlinearMetricPullback.jacobian
  have hJ : LinearMap.toMatrix' (fderiv ℂ (id : MPt → MPt) x).toLinearMap = 1 := by
    rw [fderiv_id]; ext p q; simp [LinearMap.toMatrix'_apply, Matrix.one_apply, Pi.single_apply]
  rw [hJ, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]; rfl

private lemma pathReduction
    (ι κ : Type) (C₁ : CalibratedAffineTuple ι) (C₂ : CalibratedAffineTuple κ)
    (ρ' : ℝ) (E₂ : Point → Matrix Index Index ℂ) (φ₂ ψ₂ : Point → Point)
    (h : CalibratedAffineHom ι κ) (A : FullSpinGroup.Spin) :
    IsCalibratedAffinePhysicalArrow C₁ C₂ ρ' E₂ φ₂ ψ₂ h A ↔
      (AnalyticAt ℂ h.base 0 ∧
        ψ₂ (h.base 0) ∈ Metric.ball (0 : Point) ρ' ∧
        φ₂ (ψ₂ (h.base 0)) = h.base 0 ∧
        HasFDerivAt h.base
          (Matrix.toLin' ((ActualNonlinearMetricPullback.jacobian φ₂ (ψ₂ (h.base 0)) *
            E₂ (ψ₂ (h.base 0))) * FullSpinGroup.vectorMatrix A)).toContinuousLinearMap 0) ∧
      IsCalibratedAffineComparison C₁ (calibratedAffineBasePullback h.base C₂) { h with base := id } := by
  constructor
  · intro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩
    exact ⟨⟨h1, h2, h3, h4⟩, analyticAt_id, rfl, hasFDerivAt_id 0, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩
  · intro ⟨⟨h1, h2, h3, h4⟩, _, _, _, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩

private theorem pathEdgeIsometry
    (hThinAff : T_5_7_affine_recognition_v1)
    {Lam : ℂ} {ι κ : Type} {C₁ : CalibratedAffineTuple ι} {C₂ : CalibratedAffineTuple κ}
    {g₁ g₂ : MetricField} {ρ₂ : ℝ} {E₂ : Point → Matrix Index Index ℂ} {φ₂ ψ₂ : Point → Point}
    {h : CalibratedAffineHom ι κ} {A : FullSpinGroup.Spin}
    (hC₁ : IsCalibratedAffineObject Lam C₁) (hg₁ : CalibratedAffineRecovers C₁ g₁)
    (hAdm₂ : ∀ (F : Point → Point) (B : FullSpinGroup.Spin),
      AnalyticAt ℂ F 0 → ψ₂ (F 0) ∈ Metric.ball (0 : Point) ρ₂ → φ₂ (ψ₂ (F 0)) = F 0 →
      HasFDerivAt F
        (Matrix.toLin' ((ActualNonlinearMetricPullback.jacobian φ₂ (ψ₂ (F 0)) * E₂ (ψ₂ (F 0))) *
          FullSpinGroup.vectorMatrix B)).toContinuousLinearMap 0 →
      IsCalibratedAffineObject Lam (calibratedAffineBasePullback F C₂) ∧
      CalibratedAffineRecovers (calibratedAffineBasePullback F C₂)
        (ActualNonlinearMetricPullback.pullback F g₂))
    (hArr : IsCalibratedAffinePhysicalArrow C₁ C₂ ρ₂ E₂ φ₂ ψ₂ h A) :
    IsGeneralPhysicalSpinIsometry g₁ g₂ ρ₂ E₂ φ₂ ψ₂ h.base A := by
  obtain ⟨⟨hAn, hBall, hφψ, hFD⟩, hComp⟩ :=
    (pathReduction ι κ C₁ C₂ ρ₂ E₂ φ₂ ψ₂ h A).mp hArr
  obtain ⟨hObjPb, hRecPb⟩ := hAdm₂ h.base A hAn hBall hφψ hFD
  have hIsoId :=
    (hThinAff.2.2.1 Lam ι κ C₁ (calibratedAffineBasePullback h.base C₂)
      hC₁ hObjPb g₁ _ hg₁ hRecPb).1 { h with base := id } hComp
  have hPbEq : ActualNonlinearMetricPullback.pullback h.base g₂ =ᶠ[𝓝 (0 : Point)] g₁ := by
    simpa only [pathPullbackId] using hIsoId.2.2.2
  exact ⟨hAn,hBall,hφψ,hFD,hPbEq⟩

private theorem pathCLMOne :
    (Matrix.toLin' (1 : Matrix Index Index ℂ)).toContinuousLinearMap =
      ContinuousLinearMap.id ℂ Point := by
  apply ContinuousLinearMap.ext; intro v
  change (1 : Matrix Index Index ℂ).mulVec v = v
  exact Matrix.one_mulVec v

private theorem pathPullbackAnalytic (Ξ : Point → Point) (h : MetricField) (x : Point)
    (hΞ : AnalyticAt ℂ Ξ x) (hh : ∀ p q, AnalyticAt ℂ (fun y => h y p q) (Ξ x)) (i j : Index) :
    AnalyticAt ℂ (fun y => ActualNonlinearMetricPullback.pullback Ξ h y i j) x := by
  have hjac_an (p k : Index) :
      AnalyticAt ℂ (fun y => ActualNonlinearMetricPullback.jacobian Ξ y p k) x := by
    have hfun : (fun y => ActualNonlinearMetricPullback.jacobian Ξ y p k) =
        fun y => ((ContinuousLinearMap.proj p : Point →L[ℂ] ℂ).comp
          (ContinuousLinearMap.apply ℂ Point (Pi.single k (1 : ℂ)))) (fderiv ℂ Ξ y) := by
      funext y
      change (LinearMap.toMatrix' (fderiv ℂ Ξ y).toLinearMap) p k = _
      rw [LinearMap.toMatrix'_apply]
      rfl
    rw [hfun]
    exact (((ContinuousLinearMap.proj p : Point →L[ℂ] ℂ).comp
      (ContinuousLinearMap.apply ℂ Point (Pi.single k (1 : ℂ)))).analyticAt (fderiv ℂ Ξ x)).comp
      hΞ.fderiv
  have hfun : (fun y => ActualNonlinearMetricPullback.pullback Ξ h y i j) =
      fun y => ∑ q : Index, ∑ p : Index,
        ActualNonlinearMetricPullback.jacobian Ξ y p i * h (Ξ y) p q *
          ActualNonlinearMetricPullback.jacobian Ξ y q j := by
    funext y
    change ((ActualNonlinearMetricPullback.jacobian Ξ y)ᵀ * h (Ξ y) *
      ActualNonlinearMetricPullback.jacobian Ξ y) i j = _
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
  rw [hfun]
  exact Finset.analyticAt_fun_sum Finset.univ fun q _ =>
    Finset.analyticAt_fun_sum Finset.univ fun p _ =>
      ((hjac_an p i).mul (AnalyticAt.comp (g := fun z => h z p q) (f := Ξ) (x := x)
        (hh p q) hΞ)).mul (hjac_an q j)

private theorem pathExtendIsometry {Λ : ℂ} {g h : MetricField} {r t : ℝ}
    {E : Point → Matrix Index Index ℂ} {G : Point → Point} {A : FullSpinGroup.Spin}
    (hg : IsMarkedNormalEinsteinOn Λ g r) (hh : IsMarkedNormalEinsteinOn Λ h t)
    (hG : IsPhysicalSpinIsometry g h t E G A)
    {P : Set Point} (hP : IsOpen P) (hc : IsPreconnected P) (h0 : 0 ∈ P)
    (hs : P ⊆ Metric.ball (0 : Point) r) (ha : AnalyticOnNhd ℂ G P)
    (hm : Set.MapsTo G P (Metric.ball (0 : Point) t)) :
    ∀ x ∈ P, ActualNonlinearMetricPullback.pullback G h =ᶠ[𝓝 x] g := by
  intro x hx
  filter_upwards [hP.mem_nhds hx] with y hy
  ext i j
  have h1 : AnalyticOnNhd ℂ (fun z => ActualNonlinearMetricPullback.pullback G h z i j) P :=
    fun z hz => pathPullbackAnalytic G h z (ha z hz) (hh.2.2 _ (hm hz)).1 i j
  have h2 : AnalyticOnNhd ℂ (fun z => g z i j) P := fun z hz => (hg.2.2 _ (hs hz)).1 i j
  exact h1.eqOn_of_preconnected_of_eventuallyEq h2 hc h0
    (hG.2.2.2.mono fun z hz => congrArg (fun m : Matrix Index Index ℂ => m i j) hz) hy

private theorem pathIdentity (hRec : T_5_7_affine_recognition_v1)
    {Λ : ℂ} {ι : Type} {C : CalibratedAffineTuple ι} {g : MetricField}
    {M : J6eCanonicalModelData Λ} {r : ℝ} (hC : IsCalibratedAffineObject Λ C)
    (hM : IsCanonicalNormalChartOf Λ g M.hN_can r M.E_can M.φ_can M.ψ_can) :
    IsCalibratedAffinePhysicalArrow C C r M.E_can M.φ_can M.ψ_can
      (idCalibratedAffineHom C) 1 := by
  have hψ := hM.2.2.2.2.2.2.1
  have hφ := hM.2.2.2.1
  have hJ := path1_jacobian_id_at _ _ hM.2.2.2.2.1
  have hA := hRec.2.1.1 Λ ι C hC
  refine ⟨analyticAt_id, ?_, ?_, ?_, hA.2.2.2⟩
  · change M.ψ_can 0 ∈ _
    rw [hψ]
    exact Metric.mem_ball_self hM.1.1
  · change M.φ_can (M.ψ_can 0) = 0
    rw [hψ, hφ]
  · change HasFDerivAt id (Matrix.toLin' ((ActualNonlinearMetricPullback.jacobian
        M.φ_can (M.ψ_can 0) * M.E_can (M.ψ_can 0)) *
        FullSpinGroup.vectorMatrix 1)).toContinuousLinearMap (0 : Point)
    rw [hψ, hJ, hM.2.1.1, FullSpinGroup.vectorMatrix_one,
      Matrix.one_mul, Matrix.one_mul, pathCLMOne]
    exact hasFDerivAt_id 0

set_option maxHeartbeats 650000 in
private theorem pathStep
    (hRec : T_5_7_affine_recognition_v1)
    (hGrp : T_8_3_physical_arrow_groupoid_v1)
    (hComp : T_h_4c2c_fixed_mark_canonical_affine_composition_v1)
    {Λ : ℂ} {ι κ μ : Type}
    {C : CalibratedAffineTuple ι} {D : CalibratedAffineTuple κ} {U : CalibratedAffineTuple μ}
    {M N L : J6eCanonicalModelData Λ} {r t l : ℝ} {g g' g'' : MetricField}
    (hC : IsCalibratedAffineObject Λ C) (hg : CalibratedAffineRecovers C g)
    (hM : IsCanonicalNormalChartOf Λ g M.hN_can r M.E_can M.φ_can M.ψ_can)
    (hD : IsCalibratedAffineObject Λ D) (hg' : CalibratedAffineRecovers D g')
    (hN : j6eCalPullbackAdm Λ D g' N.hN_can t N.E_can N.φ_can N.ψ_can)
    (hL : j6eCalPullbackAdm Λ U g'' L.hN_can l L.E_can L.φ_can L.ψ_can)
    {f : CalibratedAffineHom ι κ} {h : CalibratedAffineHom κ μ}
    {A B K : FullSpinGroup.Spin} {c : Point}
    (hf : IsCalibratedAffinePhysicalArrow C D t N.E_can N.φ_can N.ψ_can f B)
    (hh : IsCalibratedAffinePhysicalArrow D U l L.E_can L.φ_can L.ψ_can h A)
    (hp : j6ePathParent D U N L t l h A (f.base 0))
    (hs : IsDoubleShift L.hN_can l L.E_can (L.ψ_can (h.base 0))
      (FullSpinGroup.vectorAction A (N.ψ_can (f.base 0))) c K) :
    IsCalibratedAffinePhysicalArrow C U l L.E_can L.φ_can L.ψ_can
      (h4CompAffHom D f h) (K * A * B) ∧
    IsArrowComposite L.hN_can l L.E_can (L.ψ_can (h.base 0)) A
      (N.ψ_can (f.base 0)) B (L.ψ_can (h.base (f.base 0))) (K * A * B) := by
  obtain ⟨han, hinv, hSrc, hTgt, hSky, ⟨P, hP, hc, hseg, hsub, ha, hm⟩, _⟩ := hp
  have hF := pathEdgeIsometry hRec hC hg hN.2 hf
  have hG := pathEdgeIsometry hRec hD hg' hL.2 hh
  obtain ⟨hX, hx⟩ := path1_genToNormal hM hN.1 hF
  obtain ⟨hY, hy⟩ := path1_genToNormal hN.1 hL.1 hG
  let X := fun u => N.ψ_can (f.base (M.φ_can u))
  let Y := fun u => L.ψ_can (h.base (N.φ_can u))
  change X 0 = N.ψ_can (f.base 0) at hx
  change Y 0 = L.ψ_can (h.base 0) at hy
  have h0 : 0 ∈ P := by
    simpa only [Complex.ofReal_zero, zero_smul] using hseg 0 ⟨le_rfl, zero_le_one⟩
  have hcont := pathExtendIsometry hN.1.1 hL.1.1 hY hP hc h0 hsub ha hm
  have hs' : IsDoubleShift L.hN_can l L.E_can (Y 0)
      (FullSpinGroup.vectorAction A (X 0)) c K := by rw [hy, hx]; exact hs
  obtain ⟨heq, hIso, hLabel, _⟩ := hGrp.2.1 Λ L.hN_can N.hN_can M.hN_can l t r
    L.E_can N.E_can Y X A B c K hL.1.1 hL.1.2.1 hN.1.1 hN.1.2.1 hM.1 hY hX
    (fun s ht => by
      rw [hx]
      have hz := hseg s ht
      exact ⟨hsub hz, ha _ hz, hm hz, hcont _ hz⟩) hs'
  have hXY : Y (X 0) = L.ψ_can (h.base (f.base 0)) := by
    rw [hx]
    unfold Y
    rw [hf.2.2.1]
  rw [hy, hx, ← heq, hXY] at hLabel
  refine ⟨?_, hLabel⟩
  let H := h4CompAffHom D f h
  have hH := (path1_normalToGen hM hL.1 hIso).1
  have hball : L.ψ_can (H.base 0) ∈ Metric.ball (0 : Point) l := by
    rw [← show Y (X 0) = L.ψ_can (H.base 0) from hXY]
    exact hIso.2.1
  obtain ⟨V, hv, _, iv⟩ := path1_normalChart_inv_near hN.1 hf.2.1
  obtain ⟨W, hw, _, iw⟩ := path1_normalChart_inv_near hL.1 hball
  rw [hf.2.2.1] at hv
  change W ∈ 𝓝 (L.φ_can (L.ψ_can (h.base (f.base 0)))) at hw
  rw [hinv] at hw
  have hanH : AnalyticAt ℂ H.base 0 := han.comp hf.1
  have hbase : (fun z => L.φ_can (Y (X (M.ψ_can z)))) =ᶠ[𝓝 (0 : Point)] H.base := by
    filter_upwards [hM.2.2.2.2.2.2.2.2.2.1, hf.1.continuousAt.preimage_mem_nhds hv,
      hanH.continuousAt.preimage_mem_nhds hw] with z hz hvz hwz
    change M.φ_can (M.ψ_can z) = z at hz
    unfold Y X
    rw [hz, (iv _ hvz).2.2]
    exact (iw _ hwz).2.2
  have hd := hH.2.2.2.1
  rw [hbase.self_of_nhds] at hd
  have hDer := hd.congr_of_eventuallyEq hbase.symm
  have hFfix := ((pathReduction ι κ C D t N.E_can N.φ_can N.ψ_can f B).mp hf).2
  let Cf := calibratedAffineBasePullback f.base D
  let Ch := calibratedAffineBasePullback H.base U
  have hCf := (hN.2 f.base B hf.1 hf.2.1 hf.2.2.1 hf.2.2.2.1).1
  have hCh := (hL.2 H.base (K * A * B) hanH hball hinv hDer).1
  have hRight : IsCalibratedAffineComparison Cf Ch { h with base := id } := by
    obtain ⟨_, _, _, _, _, _, a, b, d, e, m, n, p, _⟩ := hh
    refine ⟨analyticAt_id, rfl, hasFDerivAt_id 0, hSrc, hTgt, a, b, d, e, m, n, p, ?_⟩
    filter_upwards [hf.1.continuousAt.eventually hSky] with z hz
    exact hz
  exact (pathReduction ι μ C U l L.E_can L.φ_can L.ψ_can H (K * A * B)).2
    ⟨⟨hanH, hball, hinv, hDer⟩, hComp Λ ι κ μ C Cf Ch { f with base := id }
      { h with base := id } hC hCf hCh hFfix hRight⟩

set_option maxHeartbeats 550000 in
theorem S_j_6e_designated_path_composition_v1_v1
    (hRec : T_5_7_affine_recognition_v1)
    (hGrp : T_8_3_physical_arrow_groupoid_v1)
    (hComp : T_h_4c2c_fixed_mark_canonical_affine_composition_v1) :
    T_j_6e_designated_path_composition_v1 := by
  intro Λ k ι C M r g hC h A hh hp
  let F := j6ePathBase (fun i => (h i).base)
  have hshift := fun i : Fin k => (hp i).2.2.2.2.2.2
  choose c K hs using hshift
  let H := Fin.induction (motive := fun i : Fin (k+1) => CalibratedAffineHom (ι 0) (ι i))
    (idCalibratedAffineHom (C 0)) (fun i f => h4CompAffHom (C i.castSucc) f (h i))
  let S := Fin.induction (motive := fun _ : Fin (k+1) => FullSpinGroup.Spin)
    1 (fun i B => K i * A i * B)
  have hb : ∀ i : Fin (k+1), (H i).base = F i := by
    intro i
    induction i using Fin.induction with
    | zero => rfl
    | succ i ih =>
      change (h i).base ∘ (H i.castSucc).base = (h i).base ∘ F i.castSucc
      rw [ih]
  let good := fun i : Fin (k+1) =>
    IsCalibratedAffinePhysicalArrow (C 0) (C i) (r i) (M i).E_can
      (M i).φ_can (M i).ψ_can (H i) (S i)
  have step : ∀ i : Fin k, good i.castSucc → good i.succ ∧
      IsArrowComposite (M i.succ).hN_can (r i.succ) (M i.succ).E_can
        ((M i.succ).ψ_can ((h i).base 0)) (A i)
        ((M i.castSucc).ψ_can (F i.castSucc 0)) (S i.castSucc)
        ((M i.succ).ψ_can (F i.succ 0)) (S i.succ) := by
    intro i ih
    have hstep := pathStep hRec hGrp hComp (M := M 0) (N := M i.castSucc) (L := M i.succ)
      (hC 0).1 (hC 0).2.1 (hC 0).2.2.1 (hC i.castSucc).1 (hC i.castSucc).2.1
      (hC i.castSucc).2.2 (hC i.succ).2.2 (f := H i.castSucc) (B := S i.castSucc) ih (hh i)
      (by rw [hb]; exact hp i) (c := c i) (K := K i) (by rw [hb]; exact hs i)
    obtain ⟨hg, hlabel⟩ := hstep
    rw [hb] at hlabel
    exact ⟨hg, hlabel⟩
  have hall : ∀ i : Fin (k+1), good i := by
    intro i
    induction i using Fin.induction with
    | zero => exact pathIdentity hRec (M := M 0) (hC 0).1 (hC 0).2.2.1
    | succ i ih => exact (step i ih).1
  exact ⟨H, S, rfl, rfl, fun i => ⟨hb i, hall i⟩,
    fun i => ⟨rfl, Filter.EventuallyEq.rfl, (step i (hall i.castSucc)).2⟩⟩

end ProjectiveTwistorEinsteinGerms.Cards
end
