module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_moving_recenter_and_spin_core_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_7_calibrated_affine_equivalence_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_8_3_physical_arrow_groupoid_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_8_3_ray_affine_physical_hom_v1
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Tactic.Linarith

/-!
# Proof of S2 Helper H1a1 (`T_h_4c2c_moving_recenter_and_spin_core_v1`)

Slim proof (3 `--uses` theorem cards, 0 warnings, standard axioms) closing:
- Clause (0): Object-level `calPullbackAdm` existence and shrinking.
- Clause (1): Moving-basepoint recentering `O2_pb`, sky-cover & affine-clock propagation,
  unique §8.3 double-shift spin `(c_end, K_AB)`, and direct `IsCalibratedAffinePhysicalArrow`
  for `g2_pb`.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology BigOperators Matrix Classical

/-! ### 1. Metric Pullback, Jacobian, Local Inverse, and Normal-Chart Helpers -/

private lemma h1_opCal {Lam : ℂ} {ι : Type} {O : IndependentOperatorTuple ι}
    (hO : IsIndependentOperatorObjectV2 Lam O) :
    IsCalibratedAffineObject Lam (opToCalibratedAffine O) :=
  hO.2.2.2.2.2.2.2.2.2.2.2.2.1


private lemma h1_opMod {Lam : ℂ} {ι : Type} {O : IndependentOperatorTuple ι}
    (hO : IsIndependentOperatorObjectV2 Lam O) :
    OpIsLocallyStandardModuleV2 O :=
  hO.2.2.2.2.2.2.2.2.2.2.2.2.2.1


private lemma h1_opMar {Lam : ℂ} {ι : Type} {O : IndependentOperatorTuple ι}
    (hO : IsIndependentOperatorObjectV2 Lam O) :
    OpHasSymbolAndRootMargins O :=
  hO.2.2.2.2.2.2.2.2.2.2.2.2.2.2


private lemma h1_atlasSame_symm {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt}
    {phi : ι → ι → P9Pt → P9Pt} (hAt : IsHoloAtlas 5 U O phi)
    {p q : ι × P9Pt} (h : AtlasSame O phi p q) : AtlasSame O phi q p :=
  ⟨by rw [← h.2]; exact hAt.2.2.2.2.1 p.1 q.1 h.1,
    by rw [← h.2]; exact hAt.2.2.2.2.2.1 p.1 q.1 p.2 h.1⟩


private lemma h1_atlasSame_trans {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt}
    {phi : ι → ι → P9Pt → P9Pt} (hAt : IsHoloAtlas 5 U O phi)
    {p q r : ι × P9Pt} (h1 : AtlasSame O phi p q) (h2 : AtlasSame O phi q r) :
    AtlasSame O phi p r := by
  have h3 := hAt.2.2.2.2.2.2.1 p.1 q.1 r.1 p.2 h1.1 (by rw [h1.2]; exact h2.1)
  exact ⟨h3.1, by rw [← h3.2, h1.2]; exact h2.2⟩


private lemma h1_jacobian_id_at (F : Point → Point) (x : Point)
    (hDF : HasFDerivAt F (ContinuousLinearMap.id ℂ Point) x) :
    ActualNonlinearMetricPullback.jacobian F x = 1 := by
  change LinearMap.toMatrix' (fderiv ℂ F x).toLinearMap = 1
  rw [hDF.fderiv]
  exact LinearMap.toMatrix'_id


private lemma h1_hasFDerivAt_jacobian (F : Point → Point) (x : Point)
    (hF : DifferentiableAt ℂ F x) :
    HasFDerivAt F (Matrix.toLin' (ActualNonlinearMetricPullback.jacobian F x)).toContinuousLinearMap x := by
  have hclm : (Matrix.toLin' (ActualNonlinearMetricPullback.jacobian F x)).toContinuousLinearMap =
      fderiv ℂ F x := by
    apply ContinuousLinearMap.ext; intro v
    change (LinearMap.toMatrix' (fderiv ℂ F x).toLinearMap).mulVec v = fderiv ℂ F x v
    exact LinearMap.toMatrix'_mulVec (fderiv ℂ F x).toLinearMap v
  rw [hclm]
  exact hF.hasFDerivAt


private lemma h1_toCLM_comp (M N : Matrix Index Index ℂ) :
    (Matrix.toLin' M).toContinuousLinearMap.comp (Matrix.toLin' N).toContinuousLinearMap =
      (Matrix.toLin' (M * N)).toContinuousLinearMap := by
  apply ContinuousLinearMap.ext; intro v
  change M.mulVec (N.mulVec v) = (M * N).mulVec v
  exact Matrix.mulVec_mulVec v M N


private lemma h1_pullback_comp_at (Ξ₁ Ξ₂ : Point → Point) (h : MetricField) (y : Point)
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


private lemma h1_pullback_comp_germ (Ξ₁ Ξ₂ : Point → Point) (h g₁ g₂ : MetricField) (x : Point)
    (h₁ : AnalyticAt ℂ Ξ₁ (Ξ₂ x)) (h₂ : AnalyticAt ℂ Ξ₂ x)
    (hp₁ : ActualNonlinearMetricPullback.pullback Ξ₁ h =ᶠ[𝓝 (Ξ₂ x)] g₁)
    (hp₂ : ActualNonlinearMetricPullback.pullback Ξ₂ g₁ =ᶠ[𝓝 x] g₂) :
    ActualNonlinearMetricPullback.pullback (fun z => Ξ₁ (Ξ₂ z)) h =ᶠ[𝓝 x] g₂ := by
  have hT : Tendsto Ξ₂ (𝓝 x) (𝓝 (Ξ₂ x)) := h₂.continuousAt.tendsto
  filter_upwards [hT.eventually h₁.eventually_analyticAt, hT.eventually hp₁,
    h₂.eventually_analyticAt, hp₂] with y hy1 hy2 hy3 hy4
  rw [h1_pullback_comp_at Ξ₁ Ξ₂ h y hy1.differentiableAt hy3.differentiableAt]
  change (ActualNonlinearMetricPullback.jacobian Ξ₂ y)ᵀ *
      ActualNonlinearMetricPullback.pullback Ξ₁ h (Ξ₂ y) *
      ActualNonlinearMetricPullback.jacobian Ξ₂ y = g₂ y
  rw [hy2]; exact hy4


private lemma h1_pullback_congr_germ (F₁ F₂ : Point → Point) (h : MetricField) (x : Point)
    (hF : F₁ =ᶠ[𝓝 x] F₂) :
    ActualNonlinearMetricPullback.pullback F₁ h =ᶠ[𝓝 x]
      ActualNonlinearMetricPullback.pullback F₂ h := by
  filter_upwards [hF, hF.eventually_nhds] with y hy hy_nhds
  have hjac : ActualNonlinearMetricPullback.jacobian F₁ y =
      ActualNonlinearMetricPullback.jacobian F₂ y := by
    change LinearMap.toMatrix' (fderiv ℂ F₁ y).toLinearMap =
      LinearMap.toMatrix' (fderiv ℂ F₂ y).toLinearMap
    rw [Filter.EventuallyEq.fderiv_eq hy_nhds]
  change (ActualNonlinearMetricPullback.jacobian F₁ y)ᵀ * h (F₁ y) *
      ActualNonlinearMetricPullback.jacobian F₁ y =
    (ActualNonlinearMetricPullback.jacobian F₂ y)ᵀ * h (F₂ y) *
      ActualNonlinearMetricPullback.jacobian F₂ y
  rw [hjac, hy]


private lemma h1_pullback_id (h : MetricField) :
    ActualNonlinearMetricPullback.pullback id h = h := by
  funext x
  have hjac : ActualNonlinearMetricPullback.jacobian id x = 1 :=
    h1_jacobian_id_at id x (hasFDerivAt_id x)
  change (ActualNonlinearMetricPullback.jacobian id x)ᵀ * h x *
      ActualNonlinearMetricPullback.jacobian id x = h x
  rw [hjac, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]


private lemma h1_right_inv_of_left_inv (φ ψ : Point → Point) (a : Point)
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


private lemma h1_normalChart_shrink {Λ : ℂ} {g hN : MetricField} {ρ₁ ρ₀ : ℝ}
    {E : Point → Matrix Index Index ℂ} {φ ψ : Point → Point}
    (hNC : IsCanonicalNormalChartOf Λ g hN ρ₁ E φ ψ) (h0 : 0 < ρ₀) (hle : ρ₀ ≤ ρ₁) :
    IsCanonicalNormalChartOf Λ g hN ρ₀ E φ ψ := by
  rcases hNC with ⟨hhN, hE, hφ0, hφz, hDφ, hψ0, hψz, hDψ, hψφ, hφψ, hBall⟩
  have hsub : Metric.ball (0 : Point) ρ₀ ⊆ Metric.ball (0 : Point) ρ₁ := Metric.ball_subset_ball hle
  refine ⟨⟨h0, hhN.2.1, fun x hx => hhN.2.2 x (hsub hx)⟩,
    ⟨hE.1, fun x hx => hE.2 x (hsub hx)⟩,
    hφ0, hφz, hDφ, hψ0, hψz, hDψ, hψφ, hφψ, fun x hx => hBall x (hsub hx)⟩


private lemma h1_normalChart_inv_near {Λ : ℂ} {g hN : MetricField} {ρ : ℝ}
    {E : Point → Matrix Index Index ℂ} {φ ψ : Point → Point}
    (hNC : IsCanonicalNormalChartOf Λ g hN ρ E φ ψ) {a : Point} (ha : a ∈ Metric.ball (0 : Point) ρ) :
    ∃ W ∈ 𝓝 (φ a), IsOpen W ∧ ∀ z ∈ W,
      AnalyticAt ℂ ψ z ∧ ψ z ∈ Metric.ball (0 : Point) ρ ∧ φ (ψ z) = z := by
  have hBa := hNC.2.2.2.2.2.2.2.2.2.2 a ha
  have hLeft : (fun x => ψ (φ x)) =ᶠ[𝓝 a] id :=
    Filter.Eventually.mono (Metric.isOpen_ball.mem_nhds ha) fun x hx =>
      (hNC.2.2.2.2.2.2.2.2.2.2 x hx).2.2.1
  have hRight : (fun z => φ (ψ z)) =ᶠ[𝓝 (φ a)] id :=
    h1_right_inv_of_left_inv φ ψ a hBa.1 hBa.2.1 hLeft
  have hBall : ∀ᶠ z in 𝓝 (φ a), ψ z ∈ Metric.ball (0 : Point) ρ :=
    hBa.2.1.continuousAt.preimage_mem_nhds (by rw [hBa.2.2.1]; exact Metric.isOpen_ball.mem_nhds ha)
  have hAll : ∀ᶠ z in 𝓝 (φ a),
      AnalyticAt ℂ ψ z ∧ ψ z ∈ Metric.ball (0 : Point) ρ ∧ φ (ψ z) = z := by
    filter_upwards [hBa.2.1.eventually_analyticAt, hBall, hRight] with z h1 h2 h3
    exact ⟨h1, h2, h3⟩
  rcases mem_nhds_iff.mp hAll with ⟨W, hWsub, hWo, hmem⟩
  exact ⟨W, hWo.mem_nhds hmem, hWo, fun z hz => hWsub hz⟩


private lemma h1_genToNormal {Λ : ℂ} {g₁ g₂ hN₁ hN₂ : MetricField} {ρ₁ ρ₂ : ℝ}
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
      rw [hφ10]; exact h1_hasFDerivAt_jacobian ψ₂ (F 0) hψ2F.differentiableAt
    exact hd2.comp 0 hd1
  have hD : HasFDerivAt (fun u => ψ₂ (F (φ₁ u)))
      (Matrix.toLin' (E₂ (ψ₂ (F 0)) * FullSpinGroup.vectorMatrix A)).toContinuousLinearMap 0 := by
    rw [ContinuousLinearMap.comp_id, h1_toCLM_comp, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      hMul2, Matrix.one_mul] at hDcomp1
    exact hDcomp1
  have hPullψ2 : ActualNonlinearMetricPullback.pullback ψ₂ hN₂ =ᶠ[𝓝 (F 0)] g₂ := by
    have h := hB2.2.2.2.2; rwa [hφψF] at h
  have hPull1 : ActualNonlinearMetricPullback.pullback (fun u => ψ₂ (F u)) hN₂ =ᶠ[𝓝 (0 : Point)] g₁ :=
    h1_pullback_comp_germ ψ₂ F hN₂ g₂ g₁ 0 hψ2F hFan hPullψ2 hPullF
  have hPull : ActualNonlinearMetricPullback.pullback (fun u => ψ₂ (F (φ₁ u))) hN₂ =ᶠ[𝓝 (0 : Point)] hN₁ :=
    h1_pullback_comp_germ (fun z => ψ₂ (F z)) φ₁ hN₂ g₁ hN₁ 0
      (by rw [hφ10]; exact hψ2F.comp hFan) hNC₁.2.2.1
      (by rw [hφ10]; exact hPull1) hB10.2.2.2.1
  exact ⟨⟨hAn, by rw [h0]; exact ha2, by rw [h0]; exact hD, hPull⟩, h0⟩


private lemma h1_normalToGen {Λ : ℂ} {g₁ g₂ hN₁ hN₂ : MetricField} {ρ₁ ρ₂ : ℝ}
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
      rw [hψ10]; exact h1_hasFDerivAt_jacobian φ₂ (Ξ 0) hB2.1.differentiableAt
    exact hd2.comp 0 hd1
  have hD : HasFDerivAt (fun x => φ₂ (Ξ (ψ₁ x)))
      (Matrix.toLin' ((ActualNonlinearMetricPullback.jacobian φ₂ (Ξ 0) * E₂ (Ξ 0)) *
        FullSpinGroup.vectorMatrix A)).toContinuousLinearMap 0 := by
    rw [ContinuousLinearMap.comp_id, h1_toCLM_comp, ← Matrix.mul_assoc] at hD1
    exact hD1
  have hPull1 : ActualNonlinearMetricPullback.pullback (fun u => φ₂ (Ξ u)) g₂ =ᶠ[𝓝 (0 : Point)] hN₁ :=
    h1_pullback_comp_germ φ₂ Ξ g₂ hN₂ hN₁ 0 hB2.1 hΞan hB2.2.2.2.1 hPullΞ
  have hPull : ActualNonlinearMetricPullback.pullback (fun x => φ₂ (Ξ (ψ₁ x))) g₂ =ᶠ[𝓝 (0 : Point)] g₁ :=
    h1_pullback_comp_germ (fun u => φ₂ (Ξ u)) ψ₁ g₂ hN₁ g₁ 0
      (by rw [hψ10]; exact hB2.1.comp hΞan) hNC₁.2.2.2.2.2.1
      (by rw [hψ10]; exact hPull1) (by rw [hNC₁.2.2.2.1] at hB10; exact hB10.2.2.2.2)
  exact ⟨⟨hAn, by rw [hψ2F0]; exact hΞ0ball, by rw [hψ2F0, hF0], by rw [hψ2F0]; exact hD, hPull⟩, hF0⟩


private lemma h1_rayRecovers_congr {ι : Type} {S : RayTuple ι} {g g' : MetricField}
    (hR : RayRecoversT S g) (heq : g' =ᶠ[𝓝 (0 : MPt)] g) : RayRecoversT S g' := by
  rcases S with ⟨U, O, φ, α, c, Q, G, H, I, Y, T⟩
  rcases hR with ⟨E, A, ιI, ξ, Hm, hFr, hEq⟩
  exact ⟨E, A, ιI, ξ, Hm, hFr, heq.trans hEq⟩


private lemma h1_calAff_isGeneralPhysSpinIso (h57 : T_5_7_calibrated_affine_equivalence_v1)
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
  have hRed := (h57.2.1.1 ι κ C₁ C₂ ρ₂ E₂ φ₂ ψ₂ h A).mp hArr
  obtain ⟨hAn, hBall, hφψ, hD⟩ := hRed.1
  have hPB := hAdm₂ h.base A hAn hBall hφψ hD
  obtain ⟨g₁₀, ι', hF₁, S₁, _, _, _, _, _, _, hUniq₁, _, _, hS₁, hRec₁, _⟩ := h57.1.2.1 Lam ι C₁ hC₁
  obtain ⟨g₂₀, κ', hF₂, S₂, _, _, _, _, _, _, hUniq₂, _, _, hS₂, hRec₂, _⟩ :=
    h57.1.2.1 Lam κ (calibratedAffineBasePullback h.base C₂) hPB.1
  have hRS₁ : RayRecoversT S₁ g₁ := h1_rayRecovers_congr hRec₁ (hUniq₁ g₁ hg₁)
  have hRS₂ : RayRecoversT S₂ (ActualNonlinearMetricPullback.pullback h.base g₂) :=
    h1_rayRecovers_congr hRec₂ (hUniq₂ _ hPB.2)
  obtain ⟨_, _, _, eMetCal, _, _, hMetCal, _⟩ :=
    h57.1.2.2.1 Lam ι κ ι' κ' hF₁ hF₂ C₁ (calibratedAffineBasePullback h.base C₂) S₁ S₂
      g₁ (ActualNonlinearMetricPullback.pullback h.base g₂) hC₁ hPB.1 hg₁ hPB.2 hS₁ hS₂ hRS₁ hRS₂
  let hFix : {f : CalibratedAffineHom ι κ // IsCalibratedAffineComparison C₁ (calibratedAffineBasePullback h.base C₂) f} :=
    ⟨{ h with base := id }, hRed.2⟩
  obtain ⟨F, hFq⟩ := Quot.exists_rep (eMetCal.symm (Quot.mk _ hFix))
  have hEq : eMetCal (Quot.mk _ F) = Quot.mk _ hFix := by rw [hFq, Equiv.apply_symm_apply]
  have hF_id : F.1 =ᶠ[𝓝 (0 : Point)] id := (hMetCal hFix F).mp hEq
  have hPull : ActualNonlinearMetricPullback.pullback h.base g₂ =ᶠ[𝓝 (0 : Point)] g₁ := by
    have h1 := h1_pullback_congr_germ F.1 id (ActualNonlinearMetricPullback.pullback h.base g₂) 0 hF_id
    rw [h1_pullback_id] at h1
    exact h1.symm.trans F.2.2.2.2
  exact ⟨hAn, hBall, hφψ, hD, hPull⟩


/-! ### 2. Sky-Cover Openness and Moving-Basepoint Operator Recentering Helpers -/

private lemma h1_p1p1Same_of_coord {σ τ : P1P1Chart} {q : ℂ × ℂ}
    (h1 : σ.1 ≠ τ.1 → q.1 ≠ 0) (h2 : σ.2 ≠ τ.2 → q.2 ≠ 0) :
    P1P1Same σ.1 σ.2 q τ.1 τ.2 (p1p1Coord σ τ q) := by
  constructor
  · by_cases he : σ.1 = τ.1
    · exact Or.inl ⟨he, by simp [p1p1Coord, p1FactorCoord, he]⟩
    · exact Or.inr ⟨he, h1 he, by simp [p1p1Coord, p1FactorCoord, he]⟩
  · by_cases he : σ.2 = τ.2
    · exact Or.inl ⟨he, by simp [p1p1Coord, p1FactorCoord, he]⟩
    · exact Or.inr ⟨he, h2 he, by simp [p1p1Coord, p1FactorCoord, he]⟩


private lemma h1_p1p1Coord_of_same {a1 b1 a2 b2 : Bool} {q1 q2 : ℂ × ℂ}
    (h : P1P1Same a1 b1 q1 a2 b2 q2) :
    (a1 ≠ a2 → q1.1 ≠ 0) ∧ (b1 ≠ b2 → q1.2 ≠ 0) ∧ p1p1Coord (a1, b1) (a2, b2) q1 = q2 := by
  refine ⟨fun hne => ?_, fun hne => ?_, Prod.ext ?_ ?_⟩
  · rcases h.1 with ⟨heq, _⟩ | ⟨_, hz, _⟩; exact absurd heq hne; exact hz
  · rcases h.2 with ⟨heq, _⟩ | ⟨_, hz, _⟩; exact absurd heq hne; exact hz
  · rcases h.1 with ⟨heq, hq⟩ | ⟨hne, _, hq⟩
    · simp [p1p1Coord, p1FactorCoord, heq, hq]
    · simp [p1p1Coord, p1FactorCoord, hne, hq]
  · rcases h.2 with ⟨heq, hq⟩ | ⟨hne, _, hq⟩
    · simp [p1p1Coord, p1FactorCoord, heq, hq]
    · simp [p1p1Coord, p1FactorCoord, hne, hq]


private lemma h1_p1p1Same_trans {a1 b1 a2 b2 a3 b3 : Bool} {q1 q2 q3 : ℂ × ℂ}
    (h12 : P1P1Same a1 b1 q1 a2 b2 q2) (h23 : P1P1Same a2 b2 q2 a3 b3 q3) :
    P1P1Same a1 b1 q1 a3 b3 q3 := by
  have factor : ∀ {c1 c2 c3 : Bool} {u1 u2 u3 : ℂ},
      P1Same c1 u1 c2 u2 → P1Same c2 u2 c3 u3 → P1Same c1 u1 c3 u3 := by
    intro c1 c2 c3 u1 u2 u3 h1 h2
    rcases h1 with ⟨rfl, rfl⟩ | ⟨hne1, hu1, rfl⟩
    · exact h2
    · rcases h2 with ⟨rfl, rfl⟩ | ⟨hne2, _, rfl⟩
      · exact Or.inr ⟨hne1, hu1, rfl⟩
      · have heq : c1 = c3 := by cases c1 <;> cases c2 <;> cases c3 <;> simp_all
        exact Or.inl ⟨heq, by rw [inv_inv]⟩
  exact ⟨factor h12.1 h23.1, factor h12.2 h23.2⟩


private lemma h1_p1_disk (c : Bool) (u : ℂ) :
    ∃ c' w, P1Same c u c' w ∧ w ∈ Metric.closedBall (0 : ℂ) 1 := by
  by_cases hu : ‖u‖ ≤ 1
  · exact ⟨c, u, Or.inl ⟨rfl, rfl⟩, by simpa [Metric.mem_closedBall] using hu⟩
  · push Not at hu
    have hnz : u ≠ 0 := by intro h0; rw [h0, norm_zero] at hu; linarith
    exact ⟨!c, u⁻¹, Or.inr ⟨by cases c <;> decide, hnz, rfl⟩,
      by rw [Metric.mem_closedBall, dist_zero_right, norm_inv]; exact inv_le_one_of_one_le₀ hu.le⟩


private lemma h1_chartsCoverSky_open_near {Lam : ℂ} {ι : Type}
    {O : IndependentOperatorTuple ι} {x0 : MPt} {V : ι → Set P9Pt}
    (hO : IsIndependentOperatorObjectV2 Lam O)
    (hLoc : h4HasLocalSkyModuleDataV1 O x0)
    (hVo : ∀ i, IsOpen (V i) ∧ V i ⊆ O.UY i)
    (hCov0 : ∀ ab1 ab2 z i, AtlasInChart O.OY (O.Q x0 ab1 ab2 z) i →
      atlasCoord O.phiY (O.Q x0 ab1 ab2 z) i ∈ V i) :
    ∃ W ∈ 𝓝 x0, IsOpen W ∧ ∀ x ∈ W,
      h4c2c_chartsCoverSky O x id V ∧
      IsAtlasNbhd O.UY O.OY O.phiY V {p | ∃ a b z, p = O.Q x a b z} := by
  have hAt : IsHoloAtlas 5 O.UY O.OY O.phiY := hO.2.2.2.2.2.2.2.2.2.2.2.2.1.1.1
  rcases hLoc with ⟨Wloc, hWloc_mem, hWloc_o, hQhol, hLocAt⟩
  have hMod0 : OpIsLocallyStandardModuleAtV2 O x0 := (hLocAt x0 (mem_of_mem_nhds hWloc_mem)).2.2
  let K : Set (ℂ × ℂ) := Metric.closedBall (0 : ℂ) 1 ×ˢ Metric.closedBall (0 : ℂ) 1
  have hK : IsCompact K := (isCompact_closedBall (0 : ℂ) 1).prod (isCompact_closedBall (0 : ℂ) 1)
  have hAB : ∀ a b : Bool, ∀ᶠ x in 𝓝 x0, ∀ z ∈ K, ∃ j : ι,
      let τ := O.modPatch j
      (a ≠ τ.1 → z.1 ≠ 0) ∧ (b ≠ τ.2 → z.2 ≠ 0) ∧
      AtlasInChart O.OY (O.Q x τ.1 τ.2 (p1p1Coord (a, b) τ z)) j ∧
      atlasCoord O.phiY (O.Q x τ.1 τ.2 (p1p1Coord (a, b) τ z)) j ∈ V j := by
    intro a b
    have hPt : ∀ z0 ∈ K, ∃ (Wx : Set MPt) (Uz : Set (ℂ × ℂ)),
        Wx ∈ 𝓝 x0 ∧ IsOpen Uz ∧ z0 ∈ Uz ∧
        ∀ x ∈ Wx, ∀ z ∈ Uz, ∃ j : ι,
          let τ := O.modPatch j
          (a ≠ τ.1 → z.1 ≠ 0) ∧ (b ≠ τ.2 → z.2 ≠ 0) ∧
          AtlasInChart O.OY (O.Q x τ.1 τ.2 (p1p1Coord (a, b) τ z)) j ∧
          atlasCoord O.phiY (O.Q x τ.1 τ.2 (p1p1Coord (a, b) τ z)) j ∈ V j := by
      intro z0 _
      obtain ⟨j, hj1, hj2, hjIn⟩ := hMod0.2.2.2.1 a b z0
      set τ := O.modPatch j
      set w0 := p1p1Coord (a, b) τ z0
      have hjV : atlasCoord O.phiY (O.Q x0 τ.1 τ.2 w0) j ∈ V j := hCov0 τ.1 τ.2 w0 j hjIn
      obtain ⟨k, hkEv, hkD⟩ := hQhol τ.1 τ.2 (x0, w0) ⟨mem_of_mem_nhds hWloc_mem, Set.mem_univ _⟩
      have hkj : AtlasSame O.OY O.phiY (k, atlasCoord O.phiY (O.Q x0 τ.1 τ.2 w0) k)
          (j, atlasCoord O.phiY (O.Q x0 τ.1 τ.2 w0) j) :=
        h1_atlasSame_trans hAt (h1_atlasSame_symm hAt ⟨hkEv.self_of_nhds, rfl⟩) ⟨hjIn, rfl⟩
      have hCoordCont : ContinuousAt (fun z : ℂ × ℂ => p1p1Coord (a, b) τ z) z0 := by
        refine ContinuousAt.prodMk ?_ ?_
        · by_cases h1 : a = τ.1
          · simp only [p1FactorCoord, h1, ↓reduceIte]
            exact continuous_fst.continuousAt
          · simp only [p1FactorCoord, h1, ↓reduceIte]
            exact (continuousAt_inv₀ (hj1 h1)).comp (g := Inv.inv) (f := Prod.fst) continuous_fst.continuousAt
        · by_cases h2 : b = τ.2
          · simp only [p1FactorCoord, h2, ↓reduceIte]
            exact continuous_snd.continuousAt
          · simp only [p1FactorCoord, h2, ↓reduceIte]
            exact (continuousAt_inv₀ (hj2 h2)).comp (g := Inv.inv) (f := Prod.snd) continuous_snd.continuousAt
      have hMapCont : ContinuousAt (fun p : MPt × (ℂ × ℂ) => (p.1, p1p1Coord (a, b) τ p.2)) (x0, z0) :=
        continuous_fst.continuousAt.prodMk
          (ContinuousAt.comp (g := fun z : ℂ × ℂ => p1p1Coord (a, b) τ z) (f := Prod.snd)
            hCoordCont continuous_snd.continuousAt)
      have hContK : ContinuousAt (fun p : MPt × (ℂ × ℂ) =>
          atlasCoord O.phiY (O.Q p.1 τ.1 τ.2 (p1p1Coord (a, b) τ p.2)) k) (x0, z0) :=
        ContinuousAt.comp (g := fun y : MPt × (ℂ × ℂ) => atlasCoord O.phiY (O.Q y.1 τ.1 τ.2 y.2) k)
          (f := fun p : MPt × (ℂ × ℂ) => (p.1, p1p1Coord (a, b) τ p.2))
          hkD.continuousAt hMapCont
      have hCphi : ContinuousAt (O.phiY k j) (atlasCoord O.phiY (O.Q x0 τ.1 τ.2 w0) k) :=
        (hAt.2.2.2.1 k j).continuousOn.continuousAt ((hAt.2.1 k j).1.mem_nhds hkj.1)
      have hP1 : ∀ᶠ p : MPt × (ℂ × ℂ) in 𝓝 (x0, z0),
          AtlasInChart O.OY (O.Q p.1 τ.1 τ.2 (p1p1Coord (a, b) τ p.2)) k :=
        hMapCont.tendsto.eventually hkEv
      have hP2 : ∀ᶠ p : MPt × (ℂ × ℂ) in 𝓝 (x0, z0),
          atlasCoord O.phiY (O.Q p.1 τ.1 τ.2 (p1p1Coord (a, b) τ p.2)) k ∈ O.OY k j :=
        hContK.preimage_mem_nhds ((hAt.2.1 k j).1.mem_nhds hkj.1)
      have hP3 : ∀ᶠ p : MPt × (ℂ × ℂ) in 𝓝 (x0, z0),
          O.phiY k j (atlasCoord O.phiY (O.Q p.1 τ.1 τ.2 (p1p1Coord (a, b) τ p.2)) k) ∈ V j :=
        (ContinuousAt.comp (g := O.phiY k j)
          (f := fun p : MPt × (ℂ × ℂ) => atlasCoord O.phiY (O.Q p.1 τ.1 τ.2 (p1p1Coord (a, b) τ p.2)) k)
          hCphi hContK).preimage_mem_nhds (by
          dsimp only [Function.comp_apply]; rw [hkj.2]; exact (hVo j).1.mem_nhds hjV)
      have hNz1 : ∀ᶠ p : MPt × (ℂ × ℂ) in 𝓝 (x0, z0), a ≠ τ.1 → p.2.1 ≠ 0 := by
        by_cases h1 : a = τ.1
        · exact Filter.Eventually.of_forall fun _ h => absurd h1 h
        · exact Filter.Eventually.mono
            (((continuous_fst.comp continuous_snd).continuousAt (x := (x0, z0))).preimage_mem_nhds
              (isOpen_ne.mem_nhds (hj1 h1))) fun _ hp _ => hp
      have hNz2 : ∀ᶠ p : MPt × (ℂ × ℂ) in 𝓝 (x0, z0), b ≠ τ.2 → p.2.2 ≠ 0 := by
        by_cases h2 : b = τ.2
        · exact Filter.Eventually.of_forall fun _ h => absurd h2 h
        · exact Filter.Eventually.mono
            (((continuous_snd.comp continuous_snd).continuousAt (x := (x0, z0))).preimage_mem_nhds
              (isOpen_ne.mem_nhds (hj2 h2))) fun _ hp _ => hp
      have hJoint : ∀ᶠ p : MPt × (ℂ × ℂ) in 𝓝 (x0, z0),
          (a ≠ τ.1 → p.2.1 ≠ 0) ∧ (b ≠ τ.2 → p.2.2 ≠ 0) ∧
          AtlasInChart O.OY (O.Q p.1 τ.1 τ.2 (p1p1Coord (a, b) τ p.2)) j ∧
          atlasCoord O.phiY (O.Q p.1 τ.1 τ.2 (p1p1Coord (a, b) τ p.2)) j ∈ V j := by
        filter_upwards [hNz1, hNz2, hP1, hP2, hP3] with p h1 h2 h3 h4 h5
        have hS : AtlasSame O.OY O.phiY (O.Q p.1 τ.1 τ.2 (p1p1Coord (a, b) τ p.2))
            (j, O.phiY k j (atlasCoord O.phiY (O.Q p.1 τ.1 τ.2 (p1p1Coord (a, b) τ p.2)) k)) :=
          h1_atlasSame_trans hAt
            (q := (k, atlasCoord O.phiY (O.Q p.1 τ.1 τ.2 (p1p1Coord (a, b) τ p.2)) k))
            ⟨h3, rfl⟩ ⟨h4, rfl⟩
        exact ⟨h1, h2, hS.1, by rw [show atlasCoord O.phiY _ j = _ from hS.2]; exact h5⟩
      rw [nhds_prod_eq, Filter.eventually_prod_iff] at hJoint
      rcases hJoint with ⟨Px, hPx, Pz, hPz, hProd⟩
      rcases mem_nhds_iff.mp hPz with ⟨Uz, hUzSub, hUzO, hz0Uz⟩
      exact ⟨{x | Px x}, Uz, hPx, hUzO, hz0Uz, fun x hx z hz => ⟨j, hProd hx (hUzSub hz)⟩⟩
    let WxF : ℂ × ℂ → Set MPt := fun z0 => if hz : z0 ∈ K then (hPt z0 hz).choose else Set.univ
    let UzF : ℂ × ℂ → Set (ℂ × ℂ) := fun z0 => if hz : z0 ∈ K then (hPt z0 hz).choose_spec.choose else ∅
    obtain ⟨s, hs⟩ := hK.elim_finite_subcover UzF (fun z0 => by
        by_cases hz : z0 ∈ K
        · simp only [UzF, hz, ↓reduceDIte]; exact (hPt z0 hz).choose_spec.choose_spec.2.1
        · simp only [UzF, hz, ↓reduceDIte]; exact isOpen_empty)
      (fun z0 hz0 => Set.mem_iUnion.mpr ⟨z0, by
        simp only [UzF, hz0, ↓reduceDIte]; exact (hPt z0 hz0).choose_spec.choose_spec.2.2.1⟩)
    have hAll : ∀ᶠ x in 𝓝 x0, ∀ z0 ∈ s.filter (· ∈ K), x ∈ WxF z0 := by
      rw [Filter.eventually_all_finset]; intro z0 hz0
      have hK0 : z0 ∈ K := (Finset.mem_filter.mp hz0).2
      simp only [WxF, dite_eq_left hK0]; exact (hPt z0 hK0).choose_spec.choose_spec.1
    filter_upwards [hAll] with x hx z hzK
    rcases Set.mem_iUnion₂.mp (hs hzK) with ⟨z0, hz0s, hzUz⟩
    by_cases hz0K : z0 ∈ K
    · have hx0 := hx z0 (Finset.mem_filter.mpr ⟨hz0s, hz0K⟩)
      simp only [WxF, dite_eq_left hz0K] at hx0; simp only [UzF, dite_eq_left hz0K] at hzUz
      exact (hPt z0 hz0K).choose_spec.choose_spec.2.2.2 x hx0 z hzUz
    · simp only [UzF, dite_eq_right hz0K] at hzUz; exact hzUz.elim
  have h4 : ∀ᶠ x in 𝓝 x0, ∀ a b : Bool, ∀ z ∈ K, ∃ j : ι,
      let τ := O.modPatch j
      (a ≠ τ.1 → z.1 ≠ 0) ∧ (b ≠ τ.2 → z.2 ≠ 0) ∧
      AtlasInChart O.OY (O.Q x τ.1 τ.2 (p1p1Coord (a, b) τ z)) j ∧
      atlasCoord O.phiY (O.Q x τ.1 τ.2 (p1p1Coord (a, b) τ z)) j ∈ V j := by
    rw [Filter.eventually_all]; intro a; rw [Filter.eventually_all]; intro b; exact hAB a b
  have hEv : ∀ᶠ x in 𝓝 x0,
      h4c2c_chartsCoverSky O x id V ∧
      IsAtlasNbhd O.UY O.OY O.phiY V {p | ∃ a b z, p = O.Q x a b z} := by
    filter_upwards [hWloc_mem, h4] with x hxW hKc
    have hSkyx : IsSkyAt O.OY O.phiY O.alphaY O.cY O.Q x := (hLocAt x hxW).1
    have hCov : h4c2c_chartsCoverSky O x id V := by
      intro a b z
      obtain ⟨a1, w1, hp1, hw1⟩ := h1_p1_disk a z.1
      obtain ⟨b1, w2, hp2, hw2⟩ := h1_p1_disk b z.2
      obtain ⟨j, h1, h2, hIn, hV⟩ := hKc a1 b1 (w1, w2) ⟨hw1, hw2⟩
      have hSame : P1P1Same a b z (O.modPatch j).1 (O.modPatch j).2
          (p1p1Coord (a1, b1) (O.modPatch j) (w1, w2)) :=
        h1_p1p1Same_trans ⟨hp1, hp2⟩ (h1_p1p1Same_of_coord h1 h2)
      obtain ⟨hc1, hc2, hEq⟩ := h1_p1p1Coord_of_same hSame
      rw [Prod.mk.eta] at hEq
      exact ⟨j, hc1, hc2, by simpa only [id_eq, hEq] using hIn, by simpa only [id_eq, hEq] using hV⟩
    refine ⟨hCov, hVo, ?_⟩
    rintro _ ⟨a, b, z, rfl⟩
    obtain ⟨j, h1, h2, hIn, hV⟩ := hCov a b z
    have hSame := hSkyx.1 a b z (O.modPatch j).1 (O.modPatch j).2
      (p1p1Coord (a, b) (O.modPatch j) z) (h1_p1p1Same_of_coord (σ := (a, b)) (τ := O.modPatch j) h1 h2)
    exact ⟨(j, atlasCoord O.phiY (O.Q x (O.modPatch j).1 (O.modPatch j).2
      (p1p1Coord (a, b) (O.modPatch j) z)) j), h1_atlasSame_trans hAt hSame ⟨hIn, rfl⟩, hV⟩
  rcases mem_nhds_iff.mp hEv with ⟨W, hWsub, hWo, hx0W⟩
  exact ⟨W, hWo.mem_nhds hx0W, hWo, fun x hx => hWsub hx⟩


private lemma h1_reindex_op_admitted {Lam : ℂ} {ι : Type}
    {O : IndependentOperatorTuple ι} {F : MPt → MPt}
    (hO : IsIndependentOperatorObjectV2 Lam O)
    (hFan : AnalyticAt ℂ F 0)
    (hCal : IsCalibratedAffineObject Lam (calibratedAffineBasePullback F (opToCalibratedAffine O)))
    {Wph Wmod Wmar : Set MPt}
    (hWph : IsOpen Wph ∧ F 0 ∈ Wph ∧ ∀ x ∈ Wph, ∀ (ab1 ab2 : Bool) (z : ℂ × ℂ) (t : ℂ), t ≠ 0 →
      (∀ i, AtlasInChart O.OY (O.Q x ab1 ab2 z) i →
        f1ContactToPhase (atlasCoord O.phiY (O.Q x ab1 ab2 z) i) t ∈ O.UOp i) ∧
      (∀ i j, AtlasInChart O.OY (O.Q x ab1 ab2 z) i → AtlasInChart O.OY (O.Q x ab1 ab2 z) j →
        f1ContactToPhase (atlasCoord O.phiY (O.Q x ab1 ab2 z) i) t ∈ O.OOp i j) ∧
      (∀ i j k, AtlasInChart O.OY (O.Q x ab1 ab2 z) i → AtlasInChart O.OY (O.Q x ab1 ab2 z) j →
        AtlasInChart O.OY (O.Q x ab1 ab2 z) k →
        f1ContactToPhase (atlasCoord O.phiY (O.Q x ab1 ab2 z) i) t ∈ O.O3Op i j k) ∧
      (∀ i j k l, AtlasInChart O.OY (O.Q x ab1 ab2 z) i → AtlasInChart O.OY (O.Q x ab1 ab2 z) j →
        AtlasInChart O.OY (O.Q x ab1 ab2 z) k → AtlasInChart O.OY (O.Q x ab1 ab2 z) l →
        f1ContactToPhase (atlasCoord O.phiY (O.Q x ab1 ab2 z) i) t ∈ O.O4Op i j k l))
    (hWmod : IsOpen Wmod ∧ F 0 ∈ Wmod ∧
      (∀ x ∈ Wmod, OpIsLocallyStandardModuleAtV2 O x) ∧
      (∀ i, ∀ x ∈ Wmod, ∀ pt ∈ O.modDom x i,
        AnalyticAt ℂ (fun xq : MPt × (ℂ × ℂ) => O.skyFrame xq.1 i xq.2) (x, pt.1)) ∧
      (∀ i j (ab1 ab2 : Bool), ∀ x ∈ Wmod, ∀ p : ℂ × ℂ,
        AtlasInChart O.OY (O.Q x ab1 ab2 p) i → AtlasInChart O.OY (O.Q x ab1 ab2 p) j →
        AnalyticAt ℂ (fun xp : MPt × (ℂ × ℂ) => O.rootTrans i j xp.1 ab1 ab2 xp.2) (x, p) ∧
        O.rootTrans i j x ab1 ab2 p ≠ 0 ∧
        (O.rootTrans i j x ab1 ab2 p) ^ 2 = O.rootSquareId i j x ab1 ab2 p ∧
        O.totalCanonCocycle i j x ab1 ab2 p =
          O.rootSquareId i j x ab1 ab2 p * O.baseCanonFactor i j x) ∧
      (∀ i (ab1 ab2 : Bool), ∀ x ∈ Wmod, ∀ p : ℂ × ℂ,
        AtlasInChart O.OY (O.Q x ab1 ab2 p) i →
        O.rootTrans i i x ab1 ab2 p = 1 ∧ O.rootSquareId i i x ab1 ab2 p = 1) ∧
      (∀ i j k (ab1 ab2 : Bool), ∀ x ∈ Wmod, ∀ p : ℂ × ℂ,
        AtlasInChart O.OY (O.Q x ab1 ab2 p) i → AtlasInChart O.OY (O.Q x ab1 ab2 p) j →
        AtlasInChart O.OY (O.Q x ab1 ab2 p) k →
        O.rootTrans i j x ab1 ab2 p * O.rootTrans j k x ab1 ab2 p = O.rootTrans i k x ab1 ab2 p ∧
        O.rootSquareId i j x ab1 ab2 p * O.rootSquareId j k x ab1 ab2 p =
          O.rootSquareId i k x ab1 ab2 p) ∧
      (∀ i j (x : MPt) (σ τ : P1P1Chart) (p : ℂ × ℂ), x ∈ Wmod →
        (σ.1 ≠ τ.1 → p.1 ≠ 0) → (σ.2 ≠ τ.2 → p.2 ≠ 0) →
        AtlasInChart O.OY (O.Q x σ.1 σ.2 p) i → AtlasInChart O.OY (O.Q x σ.1 σ.2 p) j →
        O.rootTrans i j x σ.1 σ.2 p = O.rootTrans i j x τ.1 τ.2 (p1p1Coord σ τ p) ∧
        O.rootSquareId i j x σ.1 σ.2 p = O.rootSquareId i j x τ.1 τ.2 (p1p1Coord σ τ p)) ∧
      (∀ i j, AnalyticOnNhd ℂ (O.baseCanonFactor i j) Wmod ∧
        ∀ x ∈ Wmod, O.baseCanonFactor i j x ≠ 0) ∧
      (∀ i, ∀ x ∈ Wmod, O.baseCanonFactor i i x = 1) ∧
      (∀ i j k, ∀ x ∈ Wmod,
        O.baseCanonFactor i j x * O.baseCanonFactor j k x = O.baseCanonFactor i k x) ∧
      (∀ x ∈ Wmod, f1IsConeLocalSystem (O.coneLocSys x)) ∧
      (∀ I J, ∀ q ∈ f1SkyConeSlitDom I ∩ f1SkyConeSlitDom J,
        AnalyticOnNhd ℂ (fun x => O.coneLocSys x I J q) Wmod) ∧
      AnalyticOnNhd ℂ O.coneFrame Wmod ∧
      (∀ x ∈ Wmod, O.coneFrame x ≠ 0) ∧
      (∃ h : MPt → F1ConeCoverIdx → F1QuadricPt → ℂ,
        (∀ x ∈ Wmod, f1IsConeLocalSystemIso (O.coneLocSys x) f1TrivialConeLocalSystem (h x)) ∧
        (∀ I, ∀ q ∈ f1SkyConeSlitDom I, AnalyticOnNhd ℂ (fun x => h x I q) Wmod) ∧
        ∀ x ∈ Wmod, h x ((false, false), false) f1CalibratedConePt = O.coneFrame x))
    (hWmar : IsOpen Wmar ∧ F 0 ∈ Wmar ∧ ∃ rLo rHi fLo fHi : ℝ,
      0 < rLo ∧ rLo ≤ rHi ∧ 0 < fLo ∧ fLo ≤ fHi ∧
      (∀ x ∈ Wmar, fLo ≤ ‖O.coneFrame x‖ ∧ ‖O.coneFrame x‖ ≤ fHi) ∧
      (∀ i j (ab1 ab2 : Bool), ∀ x ∈ Wmar, ∀ p : ℂ × ℂ, ‖p.1‖ ≤ 1 → ‖p.2‖ ≤ 1 →
        AtlasInChart O.OY (O.Q x ab1 ab2 p) i → AtlasInChart O.OY (O.Q x ab1 ab2 p) j →
        rLo ≤ ‖O.rootTrans i j x ab1 ab2 p‖ ∧ ‖O.rootTrans i j x ab1 ab2 p‖ ≤ rHi)) :
    IsIndependentOperatorObjectV2 Lam (h4ReindexPointV1 O F) ∧
    h4HasLocalSkyModuleDataV1 (h4ReindexPointV1 O F) 0 := by
  obtain ⟨Wfan, hWfan_sub, hWfan_o, h0_Wfan⟩ := mem_nhds_iff.mp hFan.eventually_analyticAt
  have hFcont : ContinuousOn F Wfan := fun x hx => (hWfan_sub hx).continuousAt.continuousWithinAt
  let W1 : Set MPt := Wfan ∩ F ⁻¹' Wph
  have hW1_o : IsOpen W1 := hFcont.isOpen_inter_preimage hWfan_o hWph.1
  have h0_W1 : (0 : MPt) ∈ W1 := ⟨h0_Wfan, hWph.2.1⟩
  let W2 : Set MPt := Wfan ∩ F ⁻¹' Wmod
  have hW2_o : IsOpen W2 := hFcont.isOpen_inter_preimage hWfan_o hWmod.1
  have h0_W2 : (0 : MPt) ∈ W2 := ⟨h0_Wfan, hWmod.2.1⟩
  let W3 : Set MPt := Wfan ∩ F ⁻¹' Wmar
  have hW3_o : IsOpen W3 := hFcont.isOpen_inter_preimage hWfan_o hWmar.1
  have h0_W3 : (0 : MPt) ∈ W3 := ⟨h0_Wfan, hWmar.2.1⟩
  rcases hWmod.2.2 with ⟨hm1, hm2, hm3, hm4, hm5, hm6, hm7, hm8, hm9, hm10, hm11, hm12, hm13,
    ⟨hCone, hCone1, hCone2, hCone3⟩⟩
  rcases hWmar.2.2 with ⟨rLo, rHi, fLo, fHi, hr1, hr2, hf1, hf2, hMf, hMr⟩
  have hInd : IsIndependentOperatorObjectV2 Lam (h4ReindexPointV1 O F) := by
    refine ⟨hO.1, hO.2.1, hO.2.2.1, hO.2.2.2.1, hO.2.2.2.2.1, hO.2.2.2.2.2.1,
      hO.2.2.2.2.2.2.1, hO.2.2.2.2.2.2.2.1,
      ⟨W1, hW1_o.mem_nhds h0_W1, hW1_o, fun x hx => hWph.2.2 (F x) hx.2⟩,
      hO.2.2.2.2.2.2.2.2.2.1, hO.2.2.2.2.2.2.2.2.2.2.1, hO.2.2.2.2.2.2.2.2.2.2.2.1,
      hCal, ?_, hO.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      ⟨W3, hW3_o.mem_nhds h0_W3, rLo, rHi, fLo, fHi, hr1, hr2, hf1, hf2,
        fun x hx => hMf (F x) hx.2, fun i j a b x hx => hMr i j a b (F x) hx.2⟩⟩
    refine ⟨W2, hW2_o.mem_nhds h0_W2, hW2_o,
      fun x hx => hm1 (F x) hx.2,
      fun i x hx pt hpt => by
        have hFx : AnalyticAt ℂ F x := hWfan_sub hx.1
        have hPair : AnalyticAt ℂ (fun xq : MPt × (ℂ × ℂ) => (F xq.1, xq.2)) (x, pt.1) :=
          (hFx.comp analyticAt_fst).prod analyticAt_snd
        exact AnalyticAt.comp (g := fun xq : MPt × (ℂ × ℂ) => O.skyFrame xq.1 i xq.2)
          (f := fun xq : MPt × (ℂ × ℂ) => (F xq.1, xq.2)) (hm2 i (F x) hx.2 pt hpt) hPair,
      fun i j a b x hx p h1 h2 => by
        have hFx : AnalyticAt ℂ F x := hWfan_sub hx.1
        have h := hm3 i j a b (F x) hx.2 p h1 h2
        have hPair : AnalyticAt ℂ (fun xp : MPt × (ℂ × ℂ) => (F xp.1, xp.2)) (x, p) :=
          (hFx.comp analyticAt_fst).prod analyticAt_snd
        exact ⟨AnalyticAt.comp (g := fun xp : MPt × (ℂ × ℂ) => O.rootTrans i j xp.1 a b xp.2)
          (f := fun xp : MPt × (ℂ × ℂ) => (F xp.1, xp.2)) h.1 hPair, h.2⟩,
      fun i a b x hx p h1 => hm4 i a b (F x) hx.2 p h1,
      fun i j k a b x hx p h1 h2 h3 => hm5 i j k a b (F x) hx.2 p h1 h2 h3,
      fun i j x σ τ p hx => hm6 i j (F x) σ τ p hx.2,
      fun i j => ⟨fun x hx => ((hm7 i j).1 (F x) hx.2).comp (hWfan_sub hx.1),
        fun x hx => (hm7 i j).2 (F x) hx.2⟩,
      fun i x hx => hm8 i (F x) hx.2,
      fun i j k x hx => hm9 i j k (F x) hx.2,
      fun x hx => hm10 (F x) hx.2,
      fun I J q hq x hx => (hm11 I J q hq (F x) hx.2).comp (hWfan_sub hx.1),
      fun x hx => (hm12 (F x) hx.2).comp (hWfan_sub hx.1),
      fun x hx => hm13 (F x) hx.2,
      ⟨fun x => hCone (F x), fun x hx => hCone1 (F x) hx.2,
        fun I q hq x hx => (hCone2 I q hq (F x) hx.2).comp (hWfan_sub hx.1),
        fun x hx => hCone3 (F x) hx.2⟩⟩
  rcases hCal.1.2.2.1 with ⟨Whol, hWhol_mem, hWhol⟩
  rcases mem_nhds_iff.mp hWhol_mem with ⟨W4, hW4_sub, hW4_o, h0_W4⟩
  rcases mem_nhds_iff.mp hCal.1.2.2.2 with ⟨W5, hW5_sub, hW5_o, h0_W5⟩
  let Wloc : Set MPt := W1 ∩ W2 ∩ W4 ∩ W5
  have hWloc_o : IsOpen Wloc := ((hW1_o.inter hW2_o).inter hW4_o).inter hW5_o
  have h0_Wloc : (0 : MPt) ∈ Wloc := ⟨⟨⟨h0_W1, h0_W2⟩, h0_W4⟩, h0_W5⟩
  refine ⟨hInd, Wloc, hWloc_o.mem_nhds h0_Wloc, hWloc_o,
    fun a b y hy => hWhol a b y ⟨hW4_sub hy.1.1.2, hy.2⟩,
    fun x hx => ⟨hW5_sub hx.2, hWph.2.2 (F x) hx.1.1.1.2, hm1 (F x) hx.1.1.2.2⟩⟩


/-! ### 3. Main Theorem Assembly (`T_h_4c2c_moving_recenter_and_spin_core_v1`) -/

/-- Proof of S2 Helper H1a1 (`T_h_4c2c_moving_recenter_and_spin_core_v1`). -/
theorem S_h_4c2c_moving_recenter_and_spin_core_v1_v1
    (h57 : T_5_7_calibrated_affine_equivalence_v1)
    (hGrp : T_8_3_physical_arrow_groupoid_v1)
    (hRA : T_8_3_ray_affine_physical_hom_v1) :
    T_h_4c2c_moving_recenter_and_spin_core_v1 := by
  dsimp only [T_h_4c2c_moving_recenter_and_spin_core_v1]
  refine ⟨?_, ?_⟩
  · -- Clause (0): Object-level `calPullbackAdm` existence and shrinking.
    intro Lam ι _ O hO
    have hC : IsCalibratedAffineObject Lam (opToCalibratedAffine O) := h1_opCal hO
    obtain ⟨g, κ, hFκ, S, _, _, _, _, _, hg, hUniq, _, _, hS, hRecS, _⟩ :=
      h57.1.2.1 Lam ι (opToCalibratedAffine O) hC
    constructor
    · obtain ⟨hN, ρ₀, E, φ, ψ, hRayAdm⟩ := (hRA.2.1 Lam κ hFκ S hS g hRecS).1
      obtain ⟨ρ, hρpos, hρle, hPB, _⟩ :=
        h57.2.1.2 Lam ι κ hFκ (opToCalibratedAffine O) S g hC hg hS hRecS hN ρ₀ E φ ψ hRayAdm
      exact ⟨g, hN, ρ, E, φ, ψ, hg, hUniq, h1_normalChart_shrink hRayAdm.1 hρpos hρle, hPB⟩
    · intro g' hN ρ₀ E φ ψ hg' hNC
      have hRecS' : RayRecoversT S g' := h1_rayRecovers_congr hRecS (hUniq g' hg')
      obtain ⟨ρ₁, hρ₁pos, hρ₁le, hRayAdm⟩ :=
        (hRA.2.1 Lam κ hFκ S hS g' hRecS').2 hN ρ₀ E φ ψ hNC
      obtain ⟨ρ, hρpos, hρle, hPB, _⟩ :=
        h57.2.1.2 Lam ι κ hFκ (opToCalibratedAffine O) S g' hC hg' hS hRecS' hN ρ₁ E φ ψ hRayAdm
      exact ⟨ρ, hρpos, hρle.trans hρ₁le, h1_normalChart_shrink hRayAdm.1 hρpos hρle, hPB⟩
  · -- Clause (1): Moving-basepoint recentering, §8.3 double-shift spin, and canonical glued `FMod2_x2`.
    intro Lam ι₂ ι₃ α₂₀ α₃₀ _ _ _ _ O2 O3 g2 g3 hN2 hN3 rho2 rho3 E2 E3 phi2 psi2 phi3 psi3
      c2 r2₀ r3₀ C2_0 C3_y3 hO2 hO3 hg2 hg3 hadm2 hadm3 hloc3 hclk3 hc2
    have hC2 : IsCalibratedAffineObject Lam (opToCalibratedAffine O2) := h1_opCal hO2
    have hC3 : IsCalibratedAffineObject Lam (opToCalibratedAffine O3) := h1_opCal hO3
    have hGen2 := h1_calAff_isGeneralPhysSpinIso h57 hC2 hg2 hadm3.2 hc2.1
    obtain ⟨hPhys2, hΞ20⟩ := h1_genToNormal hadm2.1 hadm3.1 hGen2
    dsimp only at hΞ20
    obtain ⟨δ_grp, hδgrp_pos, hδgrp_le, hGrpComp⟩ :=
      hGrp.2.2.1 Lam hN3 hN2 rho3 rho2 E3 E2 (fun u => psi3 (c2.affHom.base (phi2 u))) c2.spin
        hadm3.1.1 hadm3.1.2.1 hadm2.1.1 hadm2.1.2.1 hPhys2
    -- Collect open neighborhoods around 0 in O2 and around y3 := c2.affHom.base 0 in O3.
    obtain ⟨Wph2, hWph2_mem, hWph2_o, hWph2⟩ := hO2.2.2.2.2.2.2.2.2.1
    obtain ⟨Wmod2, hWmod2_mem, hWmod2_o, hWmod2⟩ := h1_opMod hO2
    obtain ⟨Wmar2_0, hWmar2_mem, hWmar2_spec⟩ := (h1_opMar hO2).2
    obtain ⟨Wmar2, hWmar2_sub, hWmar2_o, h0_Wmar2⟩ := mem_nhds_iff.mp hWmar2_mem
    obtain ⟨Wsky2_0, hWsky2_mem, hWsky2_hol⟩ := hC2.1.2.2.1
    obtain ⟨Wsky2_1, hWsky2_1_sub, hWsky2_1_o, h0_Wsky2_1⟩ := mem_nhds_iff.mp hWsky2_mem
    obtain ⟨Wsky2_2, hWsky2_2_sub, hWsky2_2_o, h0_Wsky2_2⟩ := mem_nhds_iff.mp hC2.1.2.2.2
    have hLoc2_0 : h4HasLocalSkyModuleDataV1 O2 0 := by
      let W := Wph2 ∩ Wmod2 ∩ Wsky2_1 ∩ Wsky2_2
      have hWo : IsOpen W := ((hWph2_o.inter hWmod2_o).inter hWsky2_1_o).inter hWsky2_2_o
      have h0W : (0 : MPt) ∈ W := ⟨⟨⟨mem_of_mem_nhds hWph2_mem, mem_of_mem_nhds hWmod2_mem⟩,
        h0_Wsky2_1⟩, h0_Wsky2_2⟩
      exact ⟨W, hWo.mem_nhds h0W, hWo,
        fun a b y hy => hWsky2_hol a b y ⟨hWsky2_1_sub hy.1.1.2, hy.2⟩,
        fun x hx => ⟨hWsky2_2_sub hx.2, hWph2 x hx.1.1.1, hWmod2.1 x hx.1.1.2⟩⟩
    obtain ⟨Wcov2, hWcov2_mem, hWcov2_o, hWcov2⟩ :=
      h1_chartsCoverSky_open_near hO2 hLoc2_0 hc2.1.2.2.2.2.1.1 hc2.2.2.1
    obtain ⟨Wcov3, hWcov3_mem, hWcov3_o, hWcov3⟩ :=
      h1_chartsCoverSky_open_near hO3 hloc3 hc2.1.2.2.2.2.2.1.1
        (fun a b z k hIn => (hc2.2.2.2.1 a b z k hIn).1)
    obtain ⟨Wloc3, hWloc3_mem, hWloc3_o, hWloc3_hol, hWloc3_at⟩ := hloc3
    obtain ⟨Wclk3, hWclk3_sub, hWclk3_o, hy3_Wclk3⟩ := mem_nhds_iff.mp hclk3
    obtain ⟨Winv3_0, hWinv3_mem, hWinv3_o, hWinv3⟩ :=
      h1_normalChart_inv_near hadm3.1 hc2.1.2.1
    have hWinv3_at : c2.affHom.base 0 ∈ Winv3_0 := by
      rw [← hc2.1.2.2.1]; exact mem_of_mem_nhds hWinv3_mem
    obtain ⟨Wan2, hWan2_sub, hWan2_o, h0_Wan2⟩ := mem_nhds_iff.mp hc2.1.1.eventually_analyticAt
    obtain ⟨Waff2, hWaff2_sub, hWaff2_o, h0_Waff2⟩ :=
      mem_nhds_iff.mp hc2.1.2.2.2.2.2.2.2.2.2.2.2.2.2
    have hC2_cont : ContinuousAt c2.affHom.base 0 := hc2.1.1.continuousAt
    have hW3_all : c2.affHom.base ⁻¹' (Wcov3 ∩ Wloc3 ∩ Wclk3 ∩ Winv3_0) ∈ 𝓝 (0 : MPt) :=
      hC2_cont.preimage_mem_nhds
        ((((hWcov3_o.inter hWloc3_o).inter hWclk3_o).inter hWinv3_o).mem_nhds
          ⟨⟨⟨mem_of_mem_nhds hWcov3_mem, mem_of_mem_nhds hWloc3_mem⟩, hy3_Wclk3⟩, hWinv3_at⟩)
    have hW2_all : Wph2 ∩ Wmod2 ∩ Wmar2 ∩ Wcov2 ∩ Wan2 ∩ Waff2 ∩
        c2.affHom.base ⁻¹' (Wcov3 ∩ Wloc3 ∩ Wclk3 ∩ Winv3_0) ∈ 𝓝 (0 : MPt) :=
      Filter.inter_mem
        (Filter.inter_mem
          (Filter.inter_mem
            (Filter.inter_mem
              (Filter.inter_mem (Filter.inter_mem hWph2_mem hWmod2_mem) (hWmar2_o.mem_nhds h0_Wmar2))
              hWcov2_mem)
            (hWan2_o.mem_nhds h0_Wan2))
          (hWaff2_o.mem_nhds h0_Waff2))
        hW3_all
    have hPhi2_mem : phi2 ⁻¹' (Wph2 ∩ Wmod2 ∩ Wmar2 ∩ Wcov2 ∩ Wan2 ∩ Waff2 ∩
        c2.affHom.base ⁻¹' (Wcov3 ∩ Wloc3 ∩ Wclk3 ∩ Winv3_0)) ∈ 𝓝 (0 : Point) :=
      hadm2.1.2.2.1.continuousAt.preimage_mem_nhds (by rw [hadm2.1.2.2.2.1]; exact hW2_all)
    obtain ⟨δ₀, hδ₀_pos, hδ₀_sub⟩ := Metric.mem_nhds_iff.mp hPhi2_mem
    let δ : ℝ := min δ_grp (min δ₀ rho2)
    have hδ_pos : 0 < δ := lt_min hδgrp_pos (lt_min hδ₀_pos hadm2.1.1.1)
    have hδ_le_rho2 : δ ≤ rho2 := (min_le_right _ _).trans (min_le_right _ _)
    refine ⟨δ, hδ_pos, hδ_le_rho2, ?_⟩
    intro ι₁ α₁ α₂ _ _ _ O1 c1 r1 r2x C1 C2_x2 hO1 hPsi2Ball hc1
    let x2 : MPt := c1.affHom.base 0
    let x3 : MPt := c2.affHom.base x2
    let O2_pb : IndependentOperatorTuple ι₂ := h4ReindexPointV1 O2 c1.affHom.base
    let g2_pb : CalibratedAffineHom ι₂ ι₃ :=
      { c2.affHom with base := fun u => c2.affHom.base (c1.affHom.base u) }
    have hC1 : IsCalibratedAffineObject Lam (opToCalibratedAffine O1) := h1_opCal hO1
    have hPsi2_grp : psi2 x2 ∈ Metric.ball (0 : Point) δ_grp :=
      Metric.ball_subset_ball (min_le_left _ _) hPsi2Ball
    have hPsi2_0 : psi2 x2 ∈ Metric.ball (0 : Point) δ₀ :=
      Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _)) hPsi2Ball
    have hx2_all := hδ₀_sub hPsi2_0
    rw [Set.mem_preimage, hc1.1.2.2.1] at hx2_all
    rcases hx2_all with ⟨⟨⟨⟨⟨⟨hx2_ph, hx2_mod⟩, hx2_mar⟩, hx2_cov⟩, hx2_an⟩, hx2_aff⟩,
      ⟨⟨⟨hx3_cov, hx3_loc⟩, hx3_clk⟩, hx3_inv⟩⟩
    -- (a) O2_pb admission and local sky/module data.
    have hPB2 := hadm2.2 c1.affHom.base c1.spin hc1.1.1 hc1.1.2.1 hc1.1.2.2.1 hc1.1.2.2.2.1
    have hRe2 := h1_reindex_op_admitted hO2 hc1.1.1 hPB2.1
      ⟨hWph2_o, hx2_ph, hWph2⟩ ⟨hWmod2_o, hx2_mod, hWmod2⟩
      ⟨hWmar2_o, hx2_mar, by
        rcases hWmar2_spec with ⟨rLo, rHi, fLo, fHi, hr1, hr2, hf1, hf2, hMf, hMr⟩
        exact ⟨rLo, rHi, fLo, fHi, hr1, hr2, hf1, hf2,
          fun x hx => hMf x (hWmar2_sub hx), fun i j a b x hx => hMr i j a b x (hWmar2_sub hx)⟩⟩
    have hO2_pb : IsIndependentOperatorObjectV2 Lam O2_pb := hRe2.1
    have hLoc2_pb : h4HasLocalSkyModuleDataV1 O2_pb 0 := hRe2.2
    have hLoc3_x3 : h4HasLocalSkyModuleDataV1 O3 x3 :=
      ⟨Wloc3, hWloc3_o.mem_nhds hx3_loc, hWloc3_o, hWloc3_hol, hWloc3_at⟩
    have hClk3_x3 : ∀ᶠ u in 𝓝 x3, h4MovingAffineClockAtV1 O3 u :=
      Filter.Eventually.mono (hWclk3_o.mem_nhds hx3_clk) hWclk3_sub
    -- (b) Normal chart of O1 and §8.3 double-shift composition for (c_end, K_AB).
    obtain ⟨g1, κ₁, hFκ₁, S₁, _, _, _, _, _, hg1, _, _, _, hS₁, hRecS₁, _⟩ :=
      h57.1.2.1 Lam ι₁ (opToCalibratedAffine O1) hC1
    obtain ⟨hN1, rho1, E1, phi1, psi1, hRayAdm1⟩ :=
      (hRA.2.1 Lam κ₁ hFκ₁ S₁ hS₁ g1 hRecS₁).1
    have hNC1 : IsCanonicalNormalChartOf Lam g1 hN1 rho1 E1 phi1 psi1 := hRayAdm1.1
    have hφ1z : phi1 0 = 0 := hNC1.2.2.2.1
    have hψ1z : psi1 0 = 0 := hNC1.2.2.2.2.2.2.1
    have hGen1 := h1_calAff_isGeneralPhysSpinIso h57 hC1 hg1 hadm2.2 hc1.1
    obtain ⟨hPhys1, hΞ10⟩ := h1_genToNormal hNC1 hadm2.1 hGen1
    dsimp only at hΞ10
    obtain ⟨⟨c_end, K_AB⟩, ⟨hCompArrow, hCEnd_eq, hPhysComp, _⟩, _⟩ :=
      hGrpComp hN1 rho1 (fun u => psi2 (c1.affHom.base (phi1 u))) c1.spin hNC1.1 hPhys1
        (by rw [hΞ10]; exact hPsi2_grp)
    rw [hΞ20, hΞ10] at hCompArrow
    have hc_end_psi3 : c_end = psi3 x3 := by
      dsimp only at hCEnd_eq
      rw [hCEnd_eq, hΞ10]; simp only [hc1.1.2.2.1]; rfl
    have hInv3_x3 := hWinv3 x3 hx3_inv
    have hNormalComp := h1_normalToGen hNC1 hadm3.1 hPhysComp
    have hBaseAgree : (fun x => phi3 (psi3 (c2.affHom.base (phi2 (psi2 (c1.affHom.base (phi1 (psi1 x)))))))) =ᶠ[𝓝 (0 : Point)]
        g2_pb.base := by
      obtain ⟨Winv2, hWinv2_mem, _, hWinv2⟩ := h1_normalChart_inv_near hadm2.1 hc1.1.2.1
      have hWinv2_x2 : Winv2 ∈ 𝓝 x2 := by rwa [hc1.1.2.2.1] at hWinv2_mem
      have hEv2 : ∀ᶠ x in 𝓝 (0 : Point), c1.affHom.base (phi1 (psi1 x)) ∈ Winv2 := by
        have hCont : ContinuousAt (fun x => c1.affHom.base (phi1 (psi1 x))) 0 := by
          have hψ1c : ContinuousAt psi1 0 := hNC1.2.2.2.2.2.1.continuousAt
          have hφ1c : ContinuousAt phi1 (psi1 0) := by rw [hψ1z]; exact hNC1.2.2.1.continuousAt
          have hc1c : ContinuousAt c1.affHom.base (phi1 (psi1 0)) := by rw [hψ1z, hφ1z]; exact hc1.1.1.continuousAt
          exact ContinuousAt.comp (g := c1.affHom.base) (f := phi1 ∘ psi1) hc1c
            (ContinuousAt.comp (g := phi1) (f := psi1) hφ1c hψ1c)
        have h0 : c1.affHom.base (phi1 (psi1 0)) = x2 := by
          rw [hψ1z, hφ1z]
        exact hCont.preimage_mem_nhds (by rwa [h0])
      have hEv3 : ∀ᶠ x in 𝓝 (0 : Point), c2.affHom.base (c1.affHom.base x) ∈ Winv3_0 := by
        have hCont : ContinuousAt (fun x => c2.affHom.base (c1.affHom.base x)) 0 :=
          (hWan2_sub hx2_an).continuousAt.comp hc1.1.1.continuousAt
        exact hCont.preimage_mem_nhds (hWinv3_o.mem_nhds hx3_inv)
      filter_upwards [hNC1.2.2.2.2.2.2.2.2.2.1, hEv2, hEv3] with x hx1 hx2 hx3
      change phi1 (psi1 x) = x at hx1
      rw [hx1] at hx2 ⊢
      rw [(hWinv2 _ hx2).2.2, (hWinv3 _ hx3).2.2]
    have hg2pb_An : AnalyticAt ℂ g2_pb.base 0 := (hWan2_sub hx2_an).comp hc1.1.1
    have hg2pb_D : HasFDerivAt g2_pb.base
        (Matrix.toLin' ((ActualNonlinearMetricPullback.jacobian phi3 (psi3 x3) * E3 (psi3 x3)) *
          FullSpinGroup.vectorMatrix K_AB)).toContinuousLinearMap 0 := by
      have hD := hNormalComp.1.2.2.2.1
      have h0Eq : (fun x => phi3 (psi3 (c2.affHom.base (phi2 (psi2 (c1.affHom.base (phi1 (psi1 x)))))))) 0 = x3 :=
        hBaseAgree.self_of_nhds
      rw [h0Eq] at hD
      exact hD.congr_of_eventuallyEq hBaseAgree.symm
    -- (c) Direct `IsCalibratedAffinePhysicalArrow` for `g2_pb` (no extra physicality hypothesis!).
    have hg2pb_arr : IsCalibratedAffinePhysicalArrow
        (opToCalibratedAffine O2_pb) (opToCalibratedAffine O3) rho3 E3 phi3 psi3 g2_pb K_AB := by
      rcases ((h57.2.1.1 ι₂ ι₃ (opToCalibratedAffine O2) (opToCalibratedAffine O3)
        rho3 E3 phi3 psi3 c2.affHom c2.spin).mp hc2.1).2 with
        ⟨_, _, _, _, _, h6, h7, h8, h9, h10, h11, h12, _⟩
      refine (h57.2.1.1 ι₂ ι₃ (opToCalibratedAffine O2_pb) (opToCalibratedAffine O3)
        rho3 E3 phi3 psi3 g2_pb K_AB).mpr ⟨⟨hg2pb_An, hInv3_x3.2.1, hInv3_x3.2.2, hg2pb_D⟩, ?_⟩
      refine ⟨analyticAt_id, rfl, hasFDerivAt_id 0, (hWcov2 x2 hx2_cov).2, (hWcov3 x3 hx3_cov).2,
        h6, h7, h8, h9, h10, h11, h12, ?_⟩
      filter_upwards [hc1.1.1.continuousAt.preimage_mem_nhds (hWaff2_o.mem_nhds hx2_aff)] with u hu
      exact hWaff2_sub hu
    have hAffSky_pb : ∀ᶠ u in 𝓝 (0 : MPt),
        h4c2c_affineSkyMapAt (opToCalibratedAffine O2_pb) (opToCalibratedAffine O3) g2_pb u := by
      filter_upwards [hc1.1.1.continuousAt.preimage_mem_nhds (hWaff2_o.mem_nhds hx2_aff)] with u hu
      exact hWaff2_sub hu
    exact ⟨hO2_pb, rfl, hLoc2_pb, hLoc3_x3, hClk3_x3,
      (hWcov2 x2 hx2_cov).1, (hWcov3 x3 hx3_cov).1, hAffSky_pb,
      fun j k => ⟨rfl, rfl, rfl, rfl⟩,
      c_end, K_AB,
      fun c' s' hA =>
        (hGrp.1 Lam hN3 rho3 E3 hadm3.1.1 hadm3.1.2.1).1
          (psi3 (c2.affHom.base 0)) c2.spin (psi2 x2) c1.spin c' s' c_end K_AB hA hCompArrow,
      hCompArrow, hc_end_psi3, by rw [hc_end_psi3]; exact hInv3_x3.2.1,
      by rw [hc_end_psi3]; exact hInv3_x3.2.2, hg2pb_arr⟩

end ProjectiveTwistorEinsteinGerms.Cards

end
