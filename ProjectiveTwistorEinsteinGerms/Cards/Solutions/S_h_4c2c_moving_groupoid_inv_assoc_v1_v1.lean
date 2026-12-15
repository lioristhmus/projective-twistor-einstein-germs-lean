module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_moving_groupoid_inv_assoc_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_7_calibrated_affine_equivalence_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_8_3_physical_arrow_groupoid_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_8_3_general_germ_physical_hom_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_aff_germ_cancellation_and_restriction_v1
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.FDeriv.Comp

/-!
# Proof of S2 Helper H1b (`T_h_4c2c_moving_groupoid_inv_assoc_v1`)

Slim proof (4 `--uses` theorem cards, 0 warnings, standard axioms) closing:
- Clause (1): `ℭ_Λ` / §8.3 unit/central laws, germ equivalence & left/right id laws, and 6D
  vertical rigidity (moving with `calPullbackAdm`, and fixed-mark `id` with ZERO `calPullbackAdm`).
- Clause (2): Moving inverse `(-A⁻¹ a, A⁻¹)` via unconditional `T_8_3_general_germ_physical_hom_v1`
  Clause (3b) (zero ray-radius shrink).
- Clause (3): Curved moving associativity `δ_assoc > 0` (`dL = dR ∧ LL = LR`) and `Fin k` directed
  path determinism.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology BigOperators Matrix Classical

/-! ### 1. Metric Pullback, Jacobian, Local Inverse, Normal-Chart, and `ℭ_Λ` Vertical-Rigidity Helpers -/

private lemma h1_opCal {Lam : ℂ} {ι : Type} {O : IndependentOperatorTuple ι}
    (hO : IsIndependentOperatorObjectV2 Lam O) :
    IsCalibratedAffineObject Lam (opToCalibratedAffine O) :=
  hO.2.2.2.2.2.2.2.2.2.2.2.2.1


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


private lemma h1_invInst_invol (a : Point) (A : FullSpinGroup.Spin) :
    inverseInstruction (inverseInstruction a A).1 (inverseInstruction a A).2 = (a, A) := by
  simp only [inverseInstruction, inv_inv]
  refine Prod.ext ?_ rfl
  change -((FullSpinGroup.vectorMatrix A).mulVec (-((FullSpinGroup.vectorMatrix A⁻¹).mulVec a))) = a
  rw [Matrix.mulVec_neg, neg_neg, Matrix.mulVec_mulVec, ← FullSpinGroup.vectorMatrix_mul,
    mul_inv_cancel, FullSpinGroup.vectorMatrix_one, Matrix.one_mulVec]


private lemma h1_rayRecovers_congr {ι : Type} {S : RayTuple ι} {g g' : MetricField}
    (hR : RayRecoversT S g) (heq : g' =ᶠ[𝓝 (0 : MPt)] g) : RayRecoversT S g' := by
  rcases S with ⟨U, O, φ, α, c, Q, G, H, I, Y, T⟩
  rcases hR with ⟨E, A, ιI, ξ, Hm, hFr, hEq⟩
  exact ⟨E, A, ιI, ξ, Hm, hFr, heq.trans hEq⟩


private lemma h1_calAff_base_congr {ι κ : Type}
    {C₁ : CalibratedAffineTuple ι} {C₂ : CalibratedAffineTuple κ}
    {F₁ F₂ : MPt → MPt} {h : CalibratedAffineHom ι κ}
    (hComp : IsCalibratedAffineComparison C₁ (calibratedAffineBasePullback F₁ C₂) { h with base := id })
    (hEq : F₁ =ᶠ[𝓝 (0 : Point)] F₂) :
    IsCalibratedAffineComparison C₁ (calibratedAffineBasePullback F₂ C₂) { h with base := id } := by
  have h0 : F₁ 0 = F₂ 0 := hEq.self_of_nhds
  rcases hComp with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩
  refine ⟨h1, h2, h3, h4, ?_, h6, h7, h8, h9, h10, h11, h12, ?_⟩
  · simpa [calibratedAffineBasePullback, h0] using h5
  · filter_upwards [h13, hEq] with x hx hFx
    simpa [calibratedAffineBasePullback, hFx] using hx


private lemma h1_calAff_pb_id_eq {ι κ : Type}
    {C₁ : CalibratedAffineTuple ι} {C₂ : CalibratedAffineTuple κ}
    {F : MPt → MPt} {h : CalibratedAffineHom ι κ}
    (hComp : IsCalibratedAffineComparison C₁ (calibratedAffineBasePullback F C₂) { h with base := id })
    (hEq : F =ᶠ[𝓝 (0 : Point)] id) :
    IsCalibratedAffineComparison C₁ C₂ { h with base := id } := by
  have h1 := h1_calAff_base_congr hComp hEq
  simpa [calibratedAffineBasePullback] using h1


private lemma h1_calAff_setBase_id {ι κ : Type}
    {C₁ : CalibratedAffineTuple ι} {C₂ : CalibratedAffineTuple κ}
    {h : CalibratedAffineHom ι κ}
    (hComp : IsCalibratedAffineComparison C₁ C₂ h) (hEq : h.base =ᶠ[𝓝 (0 : Point)] id) :
    IsCalibratedAffineComparison C₁ C₂ { h with base := id } := by
  rcases hComp with ⟨_, _, _, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩
  refine ⟨analyticAt_id, rfl, hasFDerivAt_id 0, h4, h5, h6, h7, h8, h9, h10, h11, h12, ?_⟩
  filter_upwards [h13, hEq] with x hx hbx
  simpa [hbx] using hx


private lemma h1_calAff_id_comp {Lam : ℂ} {ι : Type} {C : CalibratedAffineTuple ι}
    (hC : IsCalibratedAffineObject Lam C) :
    IsCalibratedAffineComparison C C (idCalibratedAffineHom C) := by
  have hAt : IsHoloAtlas 5 C.U C.O C.phi := hC.1.1
  have hCon : IsHoloContact C.U C.O C.phi C.alpha C.c := hC.1.2.1
  have hTor : IsCalibratedAffineTorsor C.U C.O C.phi C.c C.a := hC.2.2.2.1
  have hLift : IsCalibratedAffineSkyLift C.O C.phi C.c C.Q C.a C.tau := hC.2.2.2.2.1
  have hSky0 : IsSkyAt C.O C.phi C.alpha C.c C.Q 0 := hC.1.2.2.2.self_of_nhds
  have hNbhd : IsAtlasNbhd C.U C.O C.phi C.U {p | ∃ a b z, p = C.Q 0 a b z} := by
    refine ⟨fun i => ⟨hAt.1 i, Subset.rfl⟩, ?_⟩
    rintro _ ⟨a, b, z, rfl⟩
    have hIn : AtlasInChart C.O (C.Q 0 a b z) (C.Q 0 a b z).1 :=
      (hSky0.1 a b z a b z ⟨Or.inl ⟨rfl, rfl⟩, Or.inl ⟨rfl, rfl⟩⟩).1
    exact ⟨C.Q 0 a b z, ⟨hIn, (hAt.2.2.1 _).2 _ ((hAt.2.1 _ _).2 hIn)⟩, (hAt.2.1 _ _).2 hIn⟩
  have hMap : IsAtlasMapOn C.O C.phi C.O C.phi C.U id := by
    refine ⟨fun _ _ _ _ h => h, fun p hp => ⟨p.1, ?_, ?_⟩⟩
    · exact Filter.Eventually.mono ((hAt.1 p.1).mem_nhds hp) fun y hy => by
        show y ∈ C.O p.1 p.1; rw [(hAt.2.2.1 p.1).1]; exact hy
    · exact differentiableAt_id.congr_of_eventuallyEq
        (Filter.Eventually.mono ((hAt.1 p.1).mem_nhds hp) fun y hy => (hAt.2.2.1 p.1).2 y hy)
  refine ⟨analyticAt_id, rfl, hasFDerivAt_id 0, hNbhd, hNbhd, hMap, hMap,
    fun _ _ ⟨p0, hp, hm, hq⟩ => ⟨p0, h1_atlasSame_symm hAt hq, hm, h1_atlasSame_symm hAt hp⟩,
    fun _ _ ⟨p0, hq, hm, hp⟩ => ⟨p0, h1_atlasSame_symm hAt hp, hm, h1_atlasSame_symm hAt hq⟩,
    fun i j => by
      have hs : {y | y ∈ C.U i ∧ AtlasInChart C.O (i, y) j} = C.O i j :=
        Set.ext fun y => ⟨fun hy => hy.2, fun hy => ⟨(hAt.2.1 i j).2 hy, hy⟩⟩
      simpa [idCalibratedAffineHom, hs] using ⟨hCon.1.1 i j, hTor.1 i j⟩,
    fun i y j _ hIn => ⟨by
      have h1 := hCon.1.2.2 i j i y hIn (hAt.2.2.2.2.1 i j hIn)
      rw [hCon.1.2.1 i y ((hAt.2.1 i j).2 hIn)] at h1
      exact right_ne_zero_of_mul_eq_one h1,
      fun w => hCon.2.2.2.2 i j y hIn w⟩,
    fun i i2 j j2 y y2 _ _ hSame hIn1 hIn2 => by
      have hIn1' : AtlasSame C.O C.phi (i, y) (j, C.phi i j y) := ⟨hIn1, rfl⟩
      have hIn2' : AtlasSame C.O C.phi (i2, y2) (j2, C.phi i2 j2 y2) := ⟨hIn2, rfl⟩
      have hO_jj2 : C.phi i j y ∈ C.O j j2 :=
        (h1_atlasSame_trans hAt (h1_atlasSame_symm hAt hIn1') (h1_atlasSame_trans hAt hSame hIn2')).1
      have hSame2 : C.phi i i2 y = y2 := hSame.2
      have hc1 : C.c i2 j2 y2 * C.c i i2 y = C.c i j2 y := by
        rw [← hSame2]; exact hCon.1.2.2 i i2 j2 y hSame.1 (by rwa [hSame2])
      have hc2 : C.c j j2 (C.phi i j y) * C.c i j y = C.c i j2 y := hCon.1.2.2 i j j2 y hIn1 hO_jj2
      have ha1 : C.a i j2 y = C.a i2 j2 y2 + (C.c i2 j2 y2)⁻¹ * C.a i i2 y := by
        rw [← hSame2]; exact hTor.2.2 i i2 j2 y hSame.1 (by rwa [hSame2])
      have ha2 : C.a i j2 y = C.a j j2 (C.phi i j y) + (C.c j j2 (C.phi i j y))⁻¹ * C.a i j y :=
        hTor.2.2 i j j2 y hIn1 hO_jj2
      exact ⟨by simp [idCalibratedAffineHom, atlasCoord]; rw [hc1, hc2],
        by simp only [idCalibratedAffineHom, atlasCoord, id_eq]; linear_combination ha2 - ha1⟩,
    ?_⟩
  filter_upwards [hC.1.2.2.2, hLift] with x hSkyx hLiftx
  refine ⟨fun a z => (a, z), fun b z => (b, z), fun a b z => ?_⟩
  have hIn0 : AtlasInChart C.O (C.Q x a b z) (C.Q x a b z).1 :=
    (hSkyx.1 a b z a b z ⟨Or.inl ⟨rfl, rfl⟩, Or.inl ⟨rfl, rfl⟩⟩).1
  refine ⟨⟨C.Q x a b z, ⟨hIn0, (hAt.2.2.1 _).2 _ ((hAt.2.1 _ _).2 hIn0)⟩,
      (hAt.2.1 _ _).2 hIn0, ⟨hIn0, (hAt.2.2.1 _).2 _ ((hAt.2.1 _ _).2 hIn0)⟩⟩,
    fun i j hInI _ _ hInJ => hLiftx.2.2.2.1 a b z i j hInI hInJ⟩


private lemma h1_calAff_germEq_of_quot (hAff : T_h_4c2c_aff_germ_cancellation_and_restriction_v1)
    {Lam : ℂ} {ι κ : Type} {C₁ : CalibratedAffineTuple ι} {C₂ : CalibratedAffineTuple κ}
    (hC₁ : IsCalibratedAffineObject Lam C₁) (hC₂ : IsCalibratedAffineObject Lam C₂)
    (a b : {h : CalibratedAffineHom ι κ // IsCalibratedAffineComparison C₁ C₂ h})
    (hEq : (Quot.mk (fun x y : {h : CalibratedAffineHom ι κ // IsCalibratedAffineComparison C₁ C₂ h} =>
        CalibratedAffineComparisonGermEq C₁ C₂ x.1 y.1) a) = Quot.mk _ b) :
    CalibratedAffineComparisonGermEq C₁ C₂ a.1 b.1 := by
  have hRel := Quot.eq.mp hEq
  clear hEq
  induction hRel with
  | rel x y hxy => exact hxy
  | refl x =>
      rcases x.2 with ⟨_, _, _, hV, _, _, _, _, _, _, _, hCoc, _⟩
      exact hAff.2.1.1 hC₁ hC₂ hV hCoc
  | symm x y _ ih =>
      rcases y.2 with ⟨_, _, _, _, _, _, _, _, _, _, hU, _, _⟩
      exact hAff.2.1.2.1 hC₁ (fun i p j hp hj => (hU i p j hp hj).1) ih
  | trans x y z _ _ ih1 ih2 =>
      rcases y.2 with ⟨_, _, _, _, _, hFy, _, _, _, _, _, _, _⟩
      rcases z.2 with ⟨_, _, _, _, _, _, _, _, _, _, hUz, _, _⟩
      exact hAff.2.1.2.2 hC₁ hC₂ hFy.1 (fun i p j hp hj => (hUz i p j hp hj).1) ih1 ih2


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


private lemma h1_calAff_lift_genPhysSpinIso (h57 : T_5_7_calibrated_affine_equivalence_v1)
    {Lam : ℂ} {ι κ : Type} {C₁ : CalibratedAffineTuple ι} {C₂ : CalibratedAffineTuple κ}
    {g₁ g₂ : MetricField} {ρ₂ : ℝ} {E₂ : Point → Matrix Index Index ℂ} {φ₂ ψ₂ : Point → Point}
    {F : Point → Point} {A : FullSpinGroup.Spin}
    (hC₁ : IsCalibratedAffineObject Lam C₁) (hg₁ : CalibratedAffineRecovers C₁ g₁)
    (hAdm₂ : ∀ (G : Point → Point) (B : FullSpinGroup.Spin),
      AnalyticAt ℂ G 0 → ψ₂ (G 0) ∈ Metric.ball (0 : Point) ρ₂ → φ₂ (ψ₂ (G 0)) = G 0 →
      HasFDerivAt G
        (Matrix.toLin' ((ActualNonlinearMetricPullback.jacobian φ₂ (ψ₂ (G 0)) * E₂ (ψ₂ (G 0))) *
          FullSpinGroup.vectorMatrix B)).toContinuousLinearMap 0 →
      IsCalibratedAffineObject Lam (calibratedAffineBasePullback G C₂) ∧
      CalibratedAffineRecovers (calibratedAffineBasePullback G C₂)
        (ActualNonlinearMetricPullback.pullback G g₂))
    (hGen : IsGeneralPhysicalSpinIsometry g₁ g₂ ρ₂ E₂ φ₂ ψ₂ F A) :
    ∃ h : CalibratedAffineHom ι κ,
      IsCalibratedAffinePhysicalArrow C₁ C₂ ρ₂ E₂ φ₂ ψ₂ h A ∧ h.base = F := by
  rcases hGen with ⟨hFan, hBall, hφψ, hD, hPull⟩
  have hPB := hAdm₂ F A hFan hBall hφψ hD
  obtain ⟨g₁₀, ι', hF₁, S₁, _, _, _, _, _, _, hUniq₁, _, _, hS₁, hRec₁, _⟩ := h57.1.2.1 Lam ι C₁ hC₁
  obtain ⟨g₂₀, κ', hF₂, S₂, _, _, _, _, _, _, hUniq₂, _, _, hS₂, hRec₂, _⟩ :=
    h57.1.2.1 Lam κ (calibratedAffineBasePullback F C₂) hPB.1
  obtain ⟨_, _, _, eMetCal, _, _, hMetCal, _⟩ :=
    h57.1.2.2.1 Lam ι κ ι' κ' hF₁ hF₂ C₁ (calibratedAffineBasePullback F C₂) S₁ S₂
      g₁ (ActualNonlinearMetricPullback.pullback F g₂) hC₁ hPB.1 hg₁ hPB.2 hS₁ hS₂
      (h1_rayRecovers_congr hRec₁ (hUniq₁ g₁ hg₁)) (h1_rayRecovers_congr hRec₂ (hUniq₂ _ hPB.2))
  let FId : {G : MPt → MPt // IsFixedMarkIsometryVia G g₁ (ActualNonlinearMetricPullback.pullback F g₂)} :=
    ⟨id, analyticAt_id, rfl, hasFDerivAt_id 0, by rw [h1_pullback_id]; exact hPull⟩
  obtain ⟨h0, hh0⟩ := Quot.exists_rep (eMetCal (Quot.mk _ FId))
  have hBaseId : h0.1.base =ᶠ[𝓝 (0 : Point)] id := ((hMetCal h0 FId).mp hh0.symm).symm
  have hCompId := h1_calAff_setBase_id h0.2 hBaseId
  refine ⟨{ h0.1 with base := F }, ?_, rfl⟩
  exact (h57.2.1.1 ι κ C₁ C₂ ρ₂ E₂ φ₂ ψ₂ { h0.1 with base := F } A).mpr
    ⟨⟨hFan, hBall, hφψ, hD⟩, hCompId⟩


private lemma h1_calAff_vertical_rigidity_moving (h57 : T_5_7_calibrated_affine_equivalence_v1)
    (hAff : T_h_4c2c_aff_germ_cancellation_and_restriction_v1)
    {Lam : ℂ} {ι κ : Type} {C₁ : CalibratedAffineTuple ι} {C₂ : CalibratedAffineTuple κ}
    {g₂ : MetricField} {ρ₂ : ℝ} {E₂ : Point → Matrix Index Index ℂ} {φ₂ ψ₂ : Point → Point}
    {h₁ h₂ : CalibratedAffineHom ι κ} {A : FullSpinGroup.Spin}
    (hC₁ : IsCalibratedAffineObject Lam C₁)
    (hAdm₂ : ∀ (G : Point → Point) (B : FullSpinGroup.Spin),
      AnalyticAt ℂ G 0 → ψ₂ (G 0) ∈ Metric.ball (0 : Point) ρ₂ → φ₂ (ψ₂ (G 0)) = G 0 →
      HasFDerivAt G
        (Matrix.toLin' ((ActualNonlinearMetricPullback.jacobian φ₂ (ψ₂ (G 0)) * E₂ (ψ₂ (G 0))) *
          FullSpinGroup.vectorMatrix B)).toContinuousLinearMap 0 →
      IsCalibratedAffineObject Lam (calibratedAffineBasePullback G C₂) ∧
      CalibratedAffineRecovers (calibratedAffineBasePullback G C₂)
        (ActualNonlinearMetricPullback.pullback G g₂))
    (hArr₁ : IsCalibratedAffinePhysicalArrow C₁ C₂ ρ₂ E₂ φ₂ ψ₂ h₁ A)
    (hArr₂ : IsCalibratedAffinePhysicalArrow C₁ C₂ ρ₂ E₂ φ₂ ψ₂ h₂ A)
    (hBase : h₁.base =ᶠ[𝓝 (0 : Point)] h₂.base) :
    CalibratedAffinePhysicalArrowGermEq C₁ C₂ (h₁, A) (h₂, A) := by
  obtain ⟨g₁, ι', hF₁, S₁, _, _, _, _, _, hg₁, _, _, _, hS₁, hRec₁, _⟩ := h57.1.2.1 Lam ι C₁ hC₁
  have hGen₁ := h1_calAff_isGeneralPhysSpinIso h57 hC₁ hg₁ hAdm₂ hArr₁
  have hRed₁ := (h57.2.1.1 ι κ C₁ C₂ ρ₂ E₂ φ₂ ψ₂ h₁ A).mp hArr₁
  have hRed₂ := (h57.2.1.1 ι κ C₁ C₂ ρ₂ E₂ φ₂ ψ₂ h₂ A).mp hArr₂
  have hPB₁ := hAdm₂ h₁.base A hRed₁.1.1 hRed₁.1.2.1 hRed₁.1.2.2.1 hRed₁.1.2.2.2
  have hComp₂ : IsCalibratedAffineComparison C₁ (calibratedAffineBasePullback h₁.base C₂) { h₂ with base := id } :=
    h1_calAff_base_congr hRed₂.2 hBase.symm
  obtain ⟨g₂₀, κ', hF₂, S₂, _, _, _, _, _, _, hUniq₂, _, _, hS₂, hRec₂, _⟩ :=
    h57.1.2.1 Lam κ (calibratedAffineBasePullback h₁.base C₂) hPB₁.1
  obtain ⟨_, _, _, eMetCal, _, _, hMetCal, _⟩ :=
    h57.1.2.2.1 Lam ι κ ι' κ' hF₁ hF₂ C₁ (calibratedAffineBasePullback h₁.base C₂) S₁ S₂
      g₁ (ActualNonlinearMetricPullback.pullback h₁.base g₂) hC₁ hPB₁.1 hg₁ hPB₁.2 hS₁ hS₂ hRec₁
      (h1_rayRecovers_congr hRec₂ (hUniq₂ _ hPB₁.2))
  let FId : {G : MPt → MPt // IsFixedMarkIsometryVia G g₁ (ActualNonlinearMetricPullback.pullback h₁.base g₂)} :=
    ⟨id, analyticAt_id, rfl, hasFDerivAt_id 0, by rw [h1_pullback_id]; exact hGen₁.2.2.2.2⟩
  let a1 : {h : CalibratedAffineHom ι κ // IsCalibratedAffineComparison C₁ (calibratedAffineBasePullback h₁.base C₂) h} :=
    ⟨{ h₁ with base := id }, hRed₁.2⟩
  let a2 : {h : CalibratedAffineHom ι κ // IsCalibratedAffineComparison C₁ (calibratedAffineBasePullback h₁.base C₂) h} :=
    ⟨{ h₂ with base := id }, hComp₂⟩
  have hq1 : eMetCal (Quot.mk _ FId) = Quot.mk _ a1 := (hMetCal a1 FId).mpr EventuallyEq.rfl
  have hq2 : eMetCal (Quot.mk _ FId) = Quot.mk _ a2 := (hMetCal a2 FId).mpr EventuallyEq.rfl
  have hGerm := h1_calAff_germEq_of_quot hAff hC₁ hPB₁.1 a1 a2 (hq1.symm.trans hq2)
  exact ⟨⟨hBase, hGerm.2⟩, rfl⟩


private lemma h1_calAff_vertical_rigidity_id (h57 : T_5_7_calibrated_affine_equivalence_v1)
    (hAff : T_h_4c2c_aff_germ_cancellation_and_restriction_v1)
    {Lam : ℂ} {ι : Type} {C : CalibratedAffineTuple ι}
    {ρ : ℝ} {E : Point → Matrix Index Index ℂ} {φ ψ : Point → Point}
    {h : CalibratedAffineHom ι ι}
    (hC : IsCalibratedAffineObject Lam C)
    (hArr : IsCalibratedAffinePhysicalArrow C C ρ E φ ψ h 1)
    (hBase : h.base =ᶠ[𝓝 (0 : Point)] id) :
    CalibratedAffinePhysicalArrowGermEq C C (h, 1) (idCalibratedAffineHom C, 1) := by
  have hComp := h1_calAff_pb_id_eq ((h57.2.1.1 ι ι C C ρ E φ ψ h 1).mp hArr).2 hBase
  have hIdComp := h1_calAff_id_comp hC
  obtain ⟨g, κ, hF, S, _, _, _, _, _, hg, _, _, _, hS, hRec, _⟩ := h57.1.2.1 Lam ι C hC
  obtain ⟨_, _, _, eMetCal, _, _, hMetCal, _⟩ :=
    h57.1.2.2.1 Lam ι ι κ κ hF hF C C S S g g hC hC hg hg hS hS hRec hRec
  let FId : {G : MPt → MPt // IsFixedMarkIsometryVia G g g} :=
    ⟨id, analyticAt_id, rfl, hasFDerivAt_id 0, by rw [h1_pullback_id]⟩
  let a1 : {f : CalibratedAffineHom ι ι // IsCalibratedAffineComparison C C f} := ⟨{ h with base := id }, hComp⟩
  let a2 : {f : CalibratedAffineHom ι ι // IsCalibratedAffineComparison C C f} := ⟨idCalibratedAffineHom C, hIdComp⟩
  have hq1 : eMetCal (Quot.mk _ FId) = Quot.mk _ a1 := (hMetCal a1 FId).mpr EventuallyEq.rfl
  have hq2 : eMetCal (Quot.mk _ FId) = Quot.mk _ a2 := (hMetCal a2 FId).mpr EventuallyEq.rfl
  have hGerm := h1_calAff_germEq_of_quot hAff hC hC a1 a2 (hq1.symm.trans hq2)
  exact ⟨⟨hBase, hGerm.2⟩, rfl⟩


private lemma h1_calAff_right_id {Lam : ℂ} {ι κ : Type}
    {C₁ : CalibratedAffineTuple ι} {C₂ : CalibratedAffineTuple κ}
    {ρ : ℝ} {E : Point → Matrix Index Index ℂ} {φ ψ : Point → Point}
    {h : CalibratedAffineHom ι κ} {A : FullSpinGroup.Spin}
    (hC₁ : IsCalibratedAffineObject Lam C₁) (hC₂ : IsCalibratedAffineObject Lam C₂)
    (hArr : IsCalibratedAffinePhysicalArrow C₁ C₂ ρ E φ ψ h A) :
    CalibratedAffineComparisonGermEq C₁ C₂ (h4CompAffHom C₂ h (idCalibratedAffineHom C₂)) h := by
  have hAt₁ : IsHoloAtlas 5 C₁.U C₁.O C₁.phi := hC₁.1.1
  have hAt₂ : IsHoloAtlas 5 C₂.U C₂.O C₂.phi := hC₂.1.1
  rcases hArr with ⟨_, _, _, _, hVsrc, _, hFmap, _, _, _, _, _, hCoc, _⟩
  let hR := h4CompAffHom C₂ h (idCalibratedAffineHom C₂)
  have hEx : ∀ i y, y ∈ h.Vsrc i →
      ∃ j : κ, AtlasInChart C₂.O (h.f (i, y)) j ∧ atlasCoord C₂.phi (h.f (i, y)) j ∈ C₂.U j := by
    intro i y hy
    obtain ⟨j, hjEv, _⟩ := hFmap.2 (i, y) hy
    have hIn : AtlasInChart C₂.O (h.f (i, y)) j := hjEv.self_of_nhds
    exact ⟨j, hIn, (hAt₂.2.1 j _).2 (hAt₂.2.2.2.2.1 _ j hIn)⟩
  have hVsrcEq : ∀ i, hR.Vsrc i = h.Vsrc i := fun i => Set.ext fun y =>
    ⟨fun hy => hy.1, fun hy => ⟨hy, hEx i y hy⟩⟩
  have hFSame : ∀ i y, y ∈ h.Vsrc i → AtlasSame C₂.O C₂.phi (h.f (i, y)) (hR.f (i, y)) := by
    intro i y hy
    have hex := hEx i y hy
    simp only [hR, h4CompAffHom, idCalibratedAffineHom, hex, ↓reduceDIte, id_eq]
    exact ⟨hex.choose_spec.1, rfl⟩
  refine ⟨EventuallyEq.rfl, h.Vsrc, hVsrc,
    fun p ⟨p0, hp, hm⟩ => ⟨⟨p0, hp, by rw [hVsrcEq]; exact hm⟩, ⟨p0, hp, hm⟩⟩,
    fun p q _ => ⟨fun ⟨p0, hp, hm, hq⟩ => by
        rw [hVsrcEq] at hm
        exact ⟨p0, hp, hm, h1_atlasSame_trans hAt₂ (hFSame p0.1 p0.2 hm) hq⟩,
      fun ⟨p0, hp, hm, hq⟩ =>
        ⟨p0, hp, by rw [hVsrcEq]; exact hm, h1_atlasSame_trans hAt₂ (h1_atlasSame_symm hAt₂ (hFSame p0.1 p0.2 hm)) hq⟩⟩,
    ?_⟩
  intro i i2 j y y2 hy1 hy2 _ hSame hIn1 hIn2
  rw [hVsrcEq] at hy1
  have hex := hEx i y hy1
  set j0 := hex.choose
  have hj0 : AtlasInChart C₂.O (h.f (i, y)) j0 := hex.choose_spec.1
  have hEqU : hR.unit i j y = C₂.c j0 j (atlasCoord C₂.phi (h.f (i, y)) j0) * h.unit i j0 y := by
    simp only [hR, h4CompAffHom, idCalibratedAffineHom, hex, ↓reduceDIte]; rfl
  have hEqS : hR.shift i j y =
      (C₂.c j0 j (atlasCoord C₂.phi (h.f (i, y)) j0))⁻¹ * h.shift i j0 y +
        C₂.a j0 j (atlasCoord C₂.phi (h.f (i, y)) j0) := by
    simp only [hR, h4CompAffHom, idCalibratedAffineHom, hex, ↓reduceDIte]; rfl
  have hC := hCoc i i2 j0 j y y2 hy1 hy2 hSame hj0 hIn2
  rw [hEqU, hEqS]
  exact ⟨hC.1, hC.2⟩


/-! ### 2. Main Theorem Assembly (`T_h_4c2c_moving_groupoid_inv_assoc_v1`) -/

/-- Proof of S2 Helper H1b (`T_h_4c2c_moving_groupoid_inv_assoc_v1`). -/
theorem S_h_4c2c_moving_groupoid_inv_assoc_v1_v1
    (h57 : T_5_7_calibrated_affine_equivalence_v1)
    (hGrp : T_8_3_physical_arrow_groupoid_v1)
    (hGen : T_8_3_general_germ_physical_hom_v1)
    (hAff : T_h_4c2c_aff_germ_cancellation_and_restriction_v1) :
    T_h_4c2c_moving_groupoid_inv_assoc_v1 := by
  dsimp only [T_h_4c2c_moving_groupoid_inv_assoc_v1]
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ⟨?_, ?_⟩⟩
  · -- Clause (2a): `IsArrowComposite` uniqueness, unit/central laws, and `central ≠ 1`.
    refine ⟨FullSpinGroup.central_ne_one, fun {Lam g hN ρ E φ ψ} hNC =>
      hGrp.1 Lam hN ρ E hNC.1 hNC.2.1⟩
  · -- Clause (2b): `CalibratedAffineComparisonGermEq` equivalence, pullback reduction, left/right id.
    refine ⟨fun {Lam ι κ C1 C2 rho E phi psi h A} hC1 hC2 hArr =>
      ⟨((h57.2.1.1 ι κ C1 C2 rho E phi psi h A).mp hArr).2,
        hAff.2.1.1 hC1 hC2 hArr.2.2.2.2.1 hArr.2.2.2.2.2.2.2.2.2.2.2.2.1,
        hAff.2.2.2.1.2.1 hC1 hC2 hArr,
        h1_calAff_right_id hC1 hC2 hArr⟩,
      fun {Lam ι κ C1 C2 rho E phi psi h1 h2 A1 A2} hC1 hArr2 hG =>
        ⟨hAff.2.1.2.1 hC1 (fun i y j hy hj => (hArr2.2.2.2.2.2.2.2.2.2.2.2.1 i y j hy hj).1) hG.1,
          hG.2.symm⟩,
      fun {Lam ι κ C1 C2 rho E phi psi h1 h2 h3 A1 A2 A3} hC1 hC2 hArr2 hArr3 hG12 hG23 =>
        ⟨hAff.2.1.2.2 hC1 hC2 hArr2.2.2.2.2.2.2.1.1
          (fun i y j hy hj => (hArr3.2.2.2.2.2.2.2.2.2.2.2.1 i y j hy hj).1) hG12.1 hG23.1,
          hG12.2.trans hG23.2⟩⟩
  · -- Clause (2c): 6D vertical rigidity on `ℭ_Λ` (moving with `calPullbackAdm`, fixed-mark `id` without).
    exact ⟨fun hC1 _ _ hadm2 hArr1 hArr2 hBase =>
        h1_calAff_vertical_rigidity_moving h57 hAff hC1 hadm2.2 hArr1 hArr2 hBase,
      fun hC hArr hBase => h1_calAff_vertical_rigidity_id h57 hAff hC hArr hBase⟩
  · -- Clause (3): `ℭ_Λ` moving-basepoint inverse `(-A⁻¹ a, A⁻¹)` via unconditional `T_8_3_general_germ_physical_hom_v1` (3b).
    intro Lam ι₂ _ O2 g2 hN2 rho2 E2 phi2 psi2 A hO2 hg2 hadm2
    obtain ⟨δ_inv, hδ_pos, hδ_le, _, hM1b⟩ :=
      hGen.2.2.2 Lam hN2 rho2 E2 A hadm2.1.1 hadm2.1.2.1
    refine ⟨δ_inv, hδ_pos, hδ_le, ?_⟩
    intro ι₁ _ O1 g1 hN1 rho1 E1 phi1 psi1 h hO1 hg1 hadm1 hArr ha_ball haInv_ball
    set a : Point := psi2 (h.base 0)
    set a_inv : Point := (inverseInstruction a A).1
    set x1_inv : MPt := phi1 a_inv
    have hC1 : IsCalibratedAffineObject Lam (opToCalibratedAffine O1) := h1_opCal hO1
    have hC2 : IsCalibratedAffineObject Lam (opToCalibratedAffine O2) := h1_opCal hO2
    have hGenH := h1_calAff_isGeneralPhysSpinIso h57 hC1 hg1 hadm2.2 hArr
    obtain ⟨hPhysΞ, hΞ0⟩ := h1_genToNormal hadm1.1 hadm2.1 hGenH
    dsimp only at hΞ0
    have hCompFwd : IsArrowComposite hN2 rho2 E2 a A a_inv A⁻¹ 0 1 :=
      hGrp.2.2.2.1 Lam hN2 rho2 E2 hadm2.1.1 hadm2.1.2.1 a (Metric.ball_subset_ball hδ_le ha_ball) A
    have hCompRev : IsArrowComposite hN1 rho1 E1 a_inv A⁻¹ a A 0 1 := by
      have h1 := hGrp.2.2.2.1 Lam hN1 rho1 E1 hadm1.1.1 hadm1.1.2.1 a_inv haInv_ball A⁻¹
      have hInv : inverseInstruction a_inv A⁻¹ = (a, A) := h1_invInst_invol a A
      change IsArrowComposite hN1 rho1 E1 a_inv A⁻¹
        (inverseInstruction a_inv A⁻¹).1 (inverseInstruction a_inv A⁻¹).2 0 1 at h1
      rw [hInv] at h1
      exact h1
    obtain ⟨Ξ₀, Ψ, hGermΞ, hPhysΞ₀, _, hPhysΨ, _, hΨ0, hΞ₀Ψ, _, hΨΞ, _⟩ :=
      hM1b hN1 rho1 E1 (fun u => psi2 (h.base (phi1 u))) hadm1.1.1 hadm1.1.2.1 hPhysΞ
        (by rw [hΞ0]; exact ha_ball) (by rw [hΞ0]; exact haInv_ball)
    obtain ⟨hGenFwd, _⟩ := h1_normalToGen hadm1.1 hadm2.1 hPhysΞ₀
    obtain ⟨hGenInv, hFInv0⟩ := h1_normalToGen hadm2.1 hadm1.1 hPhysΨ
    obtain ⟨hFwd, hArrFwd, hFwdBase⟩ := h1_calAff_lift_genPhysSpinIso h57 hC1 hg1 hadm2.2 hGenFwd
    obtain ⟨hInv, hArrInv, hInvBase⟩ := h1_calAff_lift_genPhysSpinIso h57 hC2 hg2 hadm1.2 hGenInv
    have hFwd_eq : h.base =ᶠ[𝓝 (0 : Point)] hFwd.base := by
      rw [hFwdBase]
      obtain ⟨Winv2, hWinv2_mem, _, hWinv2⟩ := h1_normalChart_inv_near hadm2.1 hArr.2.1
      have hWinv2_h0 : Winv2 ∈ 𝓝 (h.base 0) := by rwa [hArr.2.2.1] at hWinv2_mem
      have hPsi1_ev : ∀ᶠ x in 𝓝 (0 : Point), psi2 (h.base (phi1 (psi1 x))) = Ξ₀ (psi1 x) :=
        (by simpa [hadm1.1.2.2.2.2.2.2.1] using hadm1.1.2.2.2.2.2.1.continuousAt.tendsto :
          Tendsto psi1 (𝓝 0) (𝓝 0)).eventually hGermΞ.1
      have hInW : ∀ᶠ x in 𝓝 (0 : Point), h.base x ∈ Winv2 :=
        hArr.1.continuousAt.preimage_mem_nhds hWinv2_h0
      filter_upwards [hadm1.1.2.2.2.2.2.2.2.2.2.1, hPsi1_ev, hInW] with x hx1 hx2 hx3
      change phi1 (psi1 x) = x at hx1
      rw [hx1] at hx2
      rw [← hx2, (hWinv2 _ hx3).2.2]
    have hRig := h1_calAff_vertical_rigidity_moving h57 hAff hC1 hadm2.2 hArr hArrFwd hFwd_eq
    have hLeftRT : (fun x => hInv.base (h.base x)) =ᶠ[𝓝 (0 : Point)] id := by
      rw [hInvBase]
      have hPsi1_t : Tendsto psi1 (𝓝 (0 : Point)) (𝓝 0) := by
        simpa [hadm1.1.2.2.2.2.2.2.1] using hadm1.1.2.2.2.2.2.1.continuousAt.tendsto
      filter_upwards [hadm1.1.2.2.2.2.2.2.2.2.2.1, hPsi1_t.eventually hΨΞ] with x hx1 hx2
      change phi1 (psi1 x) = x at hx1
      change Ψ (psi2 (h.base (phi1 (psi1 x)))) = psi1 x at hx2
      rw [hx1] at hx2
      change phi1 (Ψ (psi2 (h.base x))) = x
      rw [hx2, hx1]
    have hRightRT : (fun y => hFwd.base (hInv.base y)) =ᶠ[𝓝 (0 : Point)] id := by
      rw [hFwdBase, hInvBase]
      have hPsi2_t : Tendsto psi2 (𝓝 (0 : Point)) (𝓝 0) := by
        simpa [hadm2.1.2.2.2.2.2.2.1] using hadm2.1.2.2.2.2.2.1.continuousAt.tendsto
      have hInB1 : ∀ᶠ y in 𝓝 (0 : Point), Ψ (psi2 y) ∈ Metric.ball (0 : Point) rho1 := by
        have hCont : ContinuousAt (fun y => Ψ (psi2 y)) 0 := by
          have hΨc : ContinuousAt Ψ (psi2 0) := by rw [hadm2.1.2.2.2.2.2.2.1]; exact hPhysΨ.1.continuousAt
          exact hΨc.comp hadm2.1.2.2.2.2.2.1.continuousAt
        have h0 : Ψ (psi2 0) = a_inv := by rw [hadm2.1.2.2.2.2.2.2.1, hΨ0, hΞ0]
        exact hCont.preimage_mem_nhds (by rw [h0]; exact Metric.isOpen_ball.mem_nhds haInv_ball)
      filter_upwards [hadm2.1.2.2.2.2.2.2.2.2.2.1, hInB1, hPsi2_t.eventually hΞ₀Ψ] with y hy1 hy2 hy3
      change phi2 (psi2 y) = y at hy1
      change Ξ₀ (Ψ (psi2 y)) = psi2 y at hy3
      have hLeft1 : psi1 (phi1 (Ψ (psi2 y))) = Ψ (psi2 y) :=
        (hadm1.1.2.2.2.2.2.2.2.2.2.2 _ hy2).2.2.1
      change phi2 (Ξ₀ (psi1 (phi1 (Ψ (psi2 y))))) = y
      rw [hLeft1, hy3, hy1]
    refine ⟨hCompFwd, hCompRev, hFwd, hInv, hRig, hArrFwd, hArrInv, ?_, hLeftRT, hRightRT⟩
    rw [hInvBase, hFInv0, hΨ0, hΞ0]
  · -- Clause (4a): Curved moving-basepoint associativity `δ_assoc > 0` (`dL = dR ∧ LL = LR`).
    intro Lam ι₃ ι₄ _ _ O3 O4 g3 g4 hN3 hN4 rho3 rho4 E3 E4 phi3 psi3 phi4 psi4 h34 A B C
      hO3 hO4 hg3 hg4 hadm3 hadm4 hArr34
    have hC3 : IsCalibratedAffineObject Lam (opToCalibratedAffine O3) := h1_opCal hO3
    have hGen34 := h1_calAff_isGeneralPhysSpinIso h57 hC3 hg3 hadm4.2 hArr34
    obtain ⟨hPhys34, hΞ34_0⟩ := h1_genToNormal hadm3.1 hadm4.1 hGen34
    dsimp only at hΞ34_0
    obtain ⟨δ, hδ_pos, hδ_le, hAssoc⟩ :=
      hGrp.2.2.2.2.2.1 Lam hN4 hN3 rho4 rho3 E4 E3
        (fun u => psi4 (h34.base (phi3 u))) A B C hadm4.1.1 hadm4.1.2.1 hadm3.1.1 hadm3.1.2.1 hPhys34
    refine ⟨δ, hδ_pos, hδ_le, ?_⟩
    intro ι₁ ι₂ _ _ O1 O2 g2 hN2 rho2 E2 phi2 psi2 h12 h23 hO1 _ _ _ _ _ hb hc
    obtain ⟨ab, bc, dL, dR, AB, BC, LL, LR, h1, h2, h3, h4, hdEq, hLEq⟩ :=
      hAssoc (psi3 (h23.base 0)) hb (psi2 (h12.base 0)) hc
    rw [hΞ34_0] at h1 h4
    refine ⟨ab, bc, dL, dR, AB, BC, LL, LR, h1, h2, h3, h4, hdEq, hLEq, fun hL hR hArrL hArrR hBL hBR => ?_⟩
    subst hLEq
    exact h1_calAff_vertical_rigidity_moving h57 hAff (h1_opCal hO1) hadm4.2
      hArrL hArrR (hBL.trans hBR.symm)
  · -- Clause (4b): `Fin k` directed path determinism.
    intro Lam V E src tgt ι g hN ρ E_fr φ ψ h_e s_e hNC k v e base base' spin spin'
      hb0 hs0 hb0' hs0' hStep hStep'
    have hInd : ∀ m : ℕ, ∀ hm : m ≤ k,
        base' ⟨m, Nat.lt_succ_of_le hm⟩ =ᶠ[𝓝 (0 : Point)] base ⟨m, Nat.lt_succ_of_le hm⟩ ∧
        spin' ⟨m, Nat.lt_succ_of_le hm⟩ = spin ⟨m, Nat.lt_succ_of_le hm⟩ := by
      intro m
      induction m with
      | zero =>
          intro _
          exact ⟨by show base' 0 =ᶠ[𝓝 0] base 0; rw [hb0, hb0'],
            by show spin' 0 = spin 0; rw [hs0, hs0']⟩
      | succ m ih =>
          intro hm
          obtain ⟨hBprev, hSprev⟩ := ih (Nat.le_of_succ_le hm)
          let i : Fin k := ⟨m, hm⟩
          have h1 := hStep i
          have h2 := hStep' i
          have hBaseNext : base' i.succ =ᶠ[𝓝 (0 : Point)] base i.succ :=
            h2.1.trans (Filter.EventuallyEq.trans
              (hBprev.mono fun u hu => congrArg (h_e (e i)).base hu) h1.1.symm)
          have hPrev0 : base' i.castSucc 0 = base i.castSucc 0 := hBprev.self_of_nhds
          have hA2 : IsArrowComposite (hN (v i.succ)) (ρ (v i.succ)) (E_fr (v i.succ))
              (ψ (v i.succ) ((h_e (e i)).base 0)) (s_e (e i))
              (ψ (v i.castSucc) (base i.castSucc 0)) (spin i.castSucc)
              (ψ (v i.succ) (base' i.succ 0)) (spin' i.succ) := by
            change spin' i.castSucc = spin i.castSucc at hSprev
            rw [← hPrev0, ← hSprev]; exact h2.2
          have hSpinNext : spin' i.succ = spin i.succ :=
            ((hGrp.1 Lam (hN (v i.succ)) (ρ (v i.succ)) (E_fr (v i.succ))
              (hNC (v i.succ)).1 (hNC (v i.succ)).2.1).1 _ _ _ _ _ _ _ _ hA2 h1.2).2
          exact ⟨hBaseNext, hSpinNext⟩
    exact hInd k le_rfl


end ProjectiveTwistorEinsteinGerms.Cards

end
