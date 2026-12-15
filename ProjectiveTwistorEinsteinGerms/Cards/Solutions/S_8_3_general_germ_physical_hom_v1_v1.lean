module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_8_3_general_germ_physical_hom_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_8_3_spin_transport_and_lift_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_8_3_record_flow_readout_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_8_3_physical_isometry_hom_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_8_3_physical_arrow_groupoid_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_1_exists_normal_isometric
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_1_radial_frame_exists
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_1_record_fixed_mark_invariant
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Convex.PathConnected
public import Mathlib.Tactic.Linarith

/-!
# Proof of `T_8_3_general_germ_physical_hom_v1` (Section 8.3 Additive Bridge: H1 + M1)
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology BigOperators Matrix

/-! ### Part 0: Algebraic, pullback, inverse-function, and analyticity helpers -/

private theorem br_vectorAction_mul (A B : FullSpinGroup.Spin) (v : Point) :
    FullSpinGroup.vectorAction (A * B) v =
      FullSpinGroup.vectorAction A (FullSpinGroup.vectorAction B v) := by
  change (FullSpinGroup.vectorMatrix (A * B)).mulVec v =
    (FullSpinGroup.vectorMatrix A).mulVec ((FullSpinGroup.vectorMatrix B).mulVec v)
  rw [FullSpinGroup.vectorMatrix_mul, Matrix.mulVec_mulVec]

private theorem br_vectorAction_one (v : Point) :
    FullSpinGroup.vectorAction 1 v = v := by
  change (FullSpinGroup.vectorMatrix 1).mulVec v = v
  rw [FullSpinGroup.vectorMatrix_one, Matrix.one_mulVec]

private theorem br_vectorAction_neg (A : FullSpinGroup.Spin) (v : Point) :
    FullSpinGroup.vectorAction A (-v) = -(FullSpinGroup.vectorAction A v) := by
  change (FullSpinGroup.vectorMatrix A).mulVec (-v) = -((FullSpinGroup.vectorMatrix A).mulVec v)
  exact Matrix.mulVec_neg _ _

private theorem br_vectorAction_zero (A : FullSpinGroup.Spin) :
    FullSpinGroup.vectorAction A 0 = 0 := by
  change (FullSpinGroup.vectorMatrix A).mulVec 0 = 0
  exact Matrix.mulVec_zero _

private theorem br_vectorAction_continuous (A : FullSpinGroup.Spin) :
    Continuous (FullSpinGroup.vectorAction A) :=
  (Matrix.toLin' (FullSpinGroup.vectorMatrix A)).toContinuousLinearMap.continuous

private theorem br_toCLM_one :
    (Matrix.toLin' (1 : Matrix Index Index ℂ)).toContinuousLinearMap =
      ContinuousLinearMap.id ℂ Point := by
  apply ContinuousLinearMap.ext; intro v
  change (1 : Matrix Index Index ℂ).mulVec v = v
  exact Matrix.one_mulVec v

private theorem br_jacobian_id_at (F : Point → Point) (x : Point)
    (hDF : HasFDerivAt F (ContinuousLinearMap.id ℂ Point) x) :
    ActualNonlinearMetricPullback.jacobian F x = 1 := by
  change LinearMap.toMatrix' (fderiv ℂ F x).toLinearMap = 1
  rw [hDF.fderiv]
  exact LinearMap.toMatrix'_id

private theorem br_hasFDerivAt_jacobian (F : Point → Point) (x : Point)
    (hF : DifferentiableAt ℂ F x) :
    HasFDerivAt F (Matrix.toLin' (ActualNonlinearMetricPullback.jacobian F x)).toContinuousLinearMap
      x := by
  have hclm : (Matrix.toLin' (ActualNonlinearMetricPullback.jacobian F x)).toContinuousLinearMap =
      fderiv ℂ F x := by
    apply ContinuousLinearMap.ext; intro v
    change (LinearMap.toMatrix' (fderiv ℂ F x).toLinearMap).mulVec v = fderiv ℂ F x v
    exact LinearMap.toMatrix'_mulVec (fderiv ℂ F x).toLinearMap v
  rw [hclm]
  exact hF.hasFDerivAt

private theorem br_pullback_comp_at (Ξ₁ Ξ₂ : Point → Point) (h : MetricField) (y : Point)
    (h₁ : DifferentiableAt ℂ Ξ₁ (Ξ₂ y)) (h₂ : DifferentiableAt ℂ Ξ₂ y) :
    ActualNonlinearMetricPullback.pullback (fun z => Ξ₁ (Ξ₂ z)) h y =
      ActualNonlinearMetricPullback.pullback Ξ₂ (ActualNonlinearMetricPullback.pullback Ξ₁ h) y := by
  have hjac : ActualNonlinearMetricPullback.jacobian (fun z => Ξ₁ (Ξ₂ z)) y =
      ActualNonlinearMetricPullback.jacobian Ξ₁ (Ξ₂ y) *
        ActualNonlinearMetricPullback.jacobian Ξ₂ y := by
    change LinearMap.toMatrix' (fderiv ℂ (Ξ₁ ∘ Ξ₂) y).toLinearMap =
      LinearMap.toMatrix' (fderiv ℂ Ξ₁ (Ξ₂ y)).toLinearMap *
        LinearMap.toMatrix' (fderiv ℂ Ξ₂ y).toLinearMap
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

private theorem br_pullback_comp_germ (Ξ₁ Ξ₂ : Point → Point) (h g₁ g₂ : MetricField) (x : Point)
    (h₁ : AnalyticAt ℂ Ξ₁ (Ξ₂ x)) (h₂ : AnalyticAt ℂ Ξ₂ x)
    (hp₁ : ActualNonlinearMetricPullback.pullback Ξ₁ h =ᶠ[𝓝 (Ξ₂ x)] g₁)
    (hp₂ : ActualNonlinearMetricPullback.pullback Ξ₂ g₁ =ᶠ[𝓝 x] g₂) :
    ActualNonlinearMetricPullback.pullback (fun z => Ξ₁ (Ξ₂ z)) h =ᶠ[𝓝 x] g₂ := by
  have hT : Tendsto Ξ₂ (𝓝 x) (𝓝 (Ξ₂ x)) := h₂.continuousAt.tendsto
  filter_upwards [hT.eventually h₁.eventually_analyticAt, hT.eventually hp₁,
    h₂.eventually_analyticAt, hp₂] with y hy1 hy2 hy3 hy4
  rw [br_pullback_comp_at Ξ₁ Ξ₂ h y hy1.differentiableAt hy3.differentiableAt]
  change (ActualNonlinearMetricPullback.jacobian Ξ₂ y)ᵀ *
      ActualNonlinearMetricPullback.pullback Ξ₁ h (Ξ₂ y) *
      ActualNonlinearMetricPullback.jacobian Ξ₂ y = g₂ y
  rw [hy2]
  exact hy4

private theorem br_pullback_congr_germ (F₁ F₂ : Point → Point) (h : MetricField) (x : Point)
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

private theorem br_pullback_analytic_at (Ξ : Point → Point) (h : MetricField) (x : Point)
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

private theorem br_ball_preconnected (r : ℝ) : IsPreconnected (Metric.ball (0 : Point) r) := by
  have hconv : Convex ℝ (Metric.ball (0 : Point) r) := by
    intro x hx y hy a b ha hb hab
    rw [Metric.mem_ball, dist_zero_right] at hx hy ⊢
    calc ‖a • x + b • y‖
        ≤ ‖a • x‖ + ‖b • y‖ := norm_add_le _ _
      _ = a * ‖x‖ + b * ‖y‖ := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
            abs_of_nonneg ha, abs_of_nonneg hb]
      _ < r := by
          by_cases ha0 : a = 0
          · subst ha0
            have hb1 : b = 1 := by linarith
            subst hb1
            linarith
          · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
            have h1 : a * ‖x‖ < a * r := mul_lt_mul_of_pos_left hx ha_pos
            have h2 : b * ‖y‖ ≤ b * r := mul_le_mul_of_nonneg_left hy.le hb
            have h3 : a * r + b * r = r := by rw [← add_mul, hab, one_mul]
            linarith
  exact hconv.isPreconnected

private theorem br_right_inv_of_left_inv (φ ψ : Point → Point) (a : Point)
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
    rw [h2]
    exact LinearMap.toMatrix'_id
  have hdetφ : Mφ.det ≠ 0 := by
    intro hz
    have h1 := congrArg Matrix.det hmul1
    rw [Matrix.det_mul, hz, mul_zero, Matrix.det_one] at h1
    exact zero_ne_one h1
  have hinv_eq : Mψ = Mφ⁻¹ := by
    calc Mψ = Mψ * 1 := (Matrix.mul_one Mψ).symm
      _ = Mψ * (Mφ * Mφ⁻¹) := by
            rw [Matrix.mul_nonsing_inv Mφ (isUnit_iff_ne_zero.mpr hdetφ)]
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
    rw [hLeq]
    exact hφ.hasStrictFDerivAt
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

private theorem br_normal_shrink {Λ : ℂ} {hN : MetricField} {ρ₁ ρ₀ : ℝ}
    (hhN : IsMarkedNormalEinsteinOn Λ hN ρ₁) (h0 : 0 < ρ₀) (hle : ρ₀ ≤ ρ₁) :
    IsMarkedNormalEinsteinOn Λ hN ρ₀ :=
  ⟨h0, hhN.2.1, fun x hx => hhN.2.2 x (Metric.ball_subset_ball hle hx)⟩

private theorem br_radial_shrink {hN : MetricField} {ρ₁ ρ₀ : ℝ}
    {E : Point → Matrix Index Index ℂ}
    (hE : IsRadialFrameOn hN ρ₁ E) (hle : ρ₀ ≤ ρ₁) :
    IsRadialFrameOn hN ρ₀ E :=
  ⟨hE.1, fun x hx => hE.2 x (Metric.ball_subset_ball hle hx)⟩

private theorem br_markedGerm_of_normal {Λ : ℂ} {hN : MetricField} {ρ : ℝ}
    (hhN : IsMarkedNormalEinsteinOn Λ hN ρ) :
    IsMarkedEinsteinGerm Λ hN := by
  have h0 : (0 : Point) ∈ Metric.ball (0 : Point) ρ := Metric.mem_ball_self hhN.1
  refine ⟨(hhN.2.2 0 h0).1, ?_, hhN.2.1, ?_⟩
  · filter_upwards [Metric.ball_mem_nhds (0 : Point) hhN.1] with x hx
    exact (hhN.2.2 x hx).2.2.1
  · filter_upwards [Metric.ball_mem_nhds (0 : Point) hhN.1] with x hx
    exact (hhN.2.2 x hx).2.2.2.1

private theorem br_germRecordPair_fixedMark_eq
    (hRecInv : T_4_1_record_fixed_mark_invariant)
    (Λ : ℂ) (g h : MetricField)
    (hg : IsMarkedEinsteinGerm Λ g) (hh : IsMarkedEinsteinGerm Λ h)
    (hiso : FixedMarkIsometric g h) :
    germRecordPair Λ g = germRecordPair Λ h := by
  have heq := hRecInv Λ g h hg hh hiso
  funext r
  exact Prod.ext (congrFun heq.1 r) (congrFun heq.2 r)

private theorem br_equiv_subtype_symm_val {α : Type*} {P Q : α → Prop}
    (h : ∀ x, P x ↔ Q x) :
    ∃ e : {x : α // P x} ≃ {x : α // Q x}, ∀ y : {x : α // Q x}, (e.symm y).1 = y.1 :=
  ⟨{ toFun := fun x => ⟨x.1, (h x.1).mp x.2⟩
     invFun := fun y => ⟨y.1, (h y.1).mpr y.2⟩
     left_inv := fun _ => Subtype.ext rfl
     right_inv := fun _ => Subtype.ext rfl },
   fun _ => rfl⟩

/-! ### Part 1: Canonical normal chart, radial frame, and germ uniqueness -/

private theorem br_normal_chart_exists
    (hPA1 : T_8_3_physical_isometry_hom_v1)
    (hExNorm : T_4_1_exists_normal_isometric)
    (hRadEx : T_4_1_radial_frame_exists)
    (Λ : ℂ) (h : MetricField) (hh : IsMarkedEinsteinGerm Λ h) :
    ∃ (hN : MetricField) (ρh : ℝ) (Eh : Point → Matrix Index Index ℂ) (φh ψh : Point → Point),
      IsMarkedNormalEinsteinOn Λ hN ρh ∧
      IsRadialFrameOn hN ρh Eh ∧
      AnalyticAt ℂ φh 0 ∧ φh 0 = 0 ∧ HasFDerivAt φh (ContinuousLinearMap.id ℂ Point) 0 ∧
      AnalyticAt ℂ ψh 0 ∧ ψh 0 = 0 ∧ HasFDerivAt ψh (ContinuousLinearMap.id ℂ Point) 0 ∧
      (fun x => ψh (φh x)) =ᶠ[𝓝 (0 : Point)] id ∧
      (fun x => φh (ψh x)) =ᶠ[𝓝 (0 : Point)] id ∧
      (∀ x ∈ Metric.ball (0 : Point) ρh,
        AnalyticAt ℂ φh x ∧ AnalyticAt ℂ ψh (φh x) ∧ ψh (φh x) = x ∧
        ActualNonlinearMetricPullback.pullback φh h =ᶠ[𝓝 x] hN ∧
        ActualNonlinearMetricPullback.pullback ψh hN =ᶠ[𝓝 (φh x)] h) ∧
      ActualNonlinearMetricPullback.jacobian φh (ψh 0) * Eh (ψh 0) = 1 ∧
      ∀ x ∈ Metric.ball (0 : Point) ρh,
        (ActualNonlinearMetricPullback.jacobian φh (ψh (φh x)) * Eh (ψh (φh x)))ᵀ * h (φh x) *
          (ActualNonlinearMetricPullback.jacobian φh (ψh (φh x)) * Eh (ψh (φh x))) = metric := by
  obtain ⟨hN, ρ₁, _, hhN₁, hgh, hhg⟩ := hExNorm Λ h hh
  obtain ⟨ρ₂, hρ₂_pos, hρ₂_le, Eh, hEh₂⟩ := hRadEx Λ hN ρ₁ hhN₁
  have hhN₂ : IsMarkedNormalEinsteinOn Λ hN ρ₂ := br_normal_shrink hhN₁ hρ₂_pos hρ₂_le
  rcases hhg with ⟨φh, hφ_an, hφ0, hDφ, hpull_φ⟩
  rcases hgh with ⟨ψh, hψ_an, hψ0, hDψ, hpull_ψ⟩
  -- ψh ∘ φh is a fixed-mark isometry hN → hN, hence =ᶠ[𝓝 0] id by Card 4 rigidity
  have hψφ_iso : IsPhysicalSpinIsometry hN hN ρ₂ Eh (fun x => ψh (φh x)) 1 := by
    have hcomp_an : AnalyticAt ℂ (fun x => ψh (φh x)) 0 :=
      AnalyticAt.comp (g := ψh) (f := φh) (x := (0 : Point)) (by rw [hφ0]; exact hψ_an) hφ_an
    have hcomp_0 : ψh (φh 0) ∈ Metric.ball (0 : Point) ρ₂ := by
      rw [hφ0, hψ0]; exact Metric.mem_ball_self hρ₂_pos
    have hcomp_D : HasFDerivAt (fun x => ψh (φh x))
        (Matrix.toLin' (Eh (ψh (φh 0)) * FullSpinGroup.vectorMatrix 1)).toContinuousLinearMap 0 := by
      rw [hφ0, hψ0, hEh₂.1, FullSpinGroup.vectorMatrix_one, Matrix.mul_one, br_toCLM_one]
      have hd := (by rw [hφ0]; exact hDψ : HasFDerivAt ψh (ContinuousLinearMap.id ℂ Point) (φh 0)).comp
        (0 : Point) hDφ
      exact hd
    have hcomp_pull := br_pullback_comp_germ ψh φh hN h hN 0
      (by rw [hφ0]; exact hψ_an) hφ_an (by rw [hφ0]; exact hpull_ψ) hpull_φ
    exact ⟨hcomp_an, hcomp_0, hcomp_D, hcomp_pull⟩
  have hψφ_id : (fun x => ψh (φh x)) =ᶠ[𝓝 (0 : Point)] id :=
    (hPA1.2.2.2.1 Λ hN hN ρ₂ ρ₂ Eh hhN₂ hhN₂ hEh₂).2.1 (fun x => ψh (φh x)) id 1
      hψφ_iso (hPA1.2.2.2.2.2 Λ hN ρ₂ Eh hhN₂ hEh₂).1 (by rw [hφ0, hψ0]; rfl)
  have hφψ_id : (fun x => φh (ψh x)) =ᶠ[𝓝 (0 : Point)] id := by
    have hr := br_right_inv_of_left_inv φh ψh 0 hφ_an (by rw [hφ0]; exact hψ_an) hψφ_id
    rwa [hφ0] at hr
  have hφ_tend : Tendsto φh (𝓝 (0 : Point)) (𝓝 (0 : Point)) := by
    have ht := hφ_an.continuousAt.tendsto
    rw [hφ0] at ht
    exact ht
  have hgood : ∀ᶠ x in 𝓝 (0 : Point),
      x ∈ Metric.ball (0 : Point) ρ₂ ∧
      AnalyticAt ℂ φh x ∧
      AnalyticAt ℂ ψh (φh x) ∧
      ψh (φh x) = x ∧
      ActualNonlinearMetricPullback.pullback φh h =ᶠ[𝓝 x] hN ∧
      ActualNonlinearMetricPullback.pullback ψh hN =ᶠ[𝓝 (φh x)] h := by
    filter_upwards [Metric.ball_mem_nhds (0 : Point) hρ₂_pos, hφ_an.eventually_analyticAt,
      hφ_tend.eventually hψ_an.eventually_analyticAt, hψφ_id,
      hpull_φ.eventually_nhds, hφ_tend.eventually hpull_ψ.eventually_nhds] with
      x hx1 hx2 hx3 hx4 hx5 hx6
    exact ⟨hx1, hx2, hx3, hx4, hx5, hx6⟩
  obtain ⟨r, hr_pos, hr⟩ := Metric.eventually_nhds_iff.mp hgood
  let ρh : ℝ := min ρ₂ r
  have hρh_pos : 0 < ρh := lt_min hρ₂_pos hr_pos
  have hhN : IsMarkedNormalEinsteinOn Λ hN ρh := br_normal_shrink hhN₂ hρh_pos (min_le_left _ _)
  have hEh : IsRadialFrameOn hN ρh Eh := br_radial_shrink hEh₂ (min_le_left _ _)
  have hball_prop : ∀ x ∈ Metric.ball (0 : Point) ρh,
      AnalyticAt ℂ φh x ∧ AnalyticAt ℂ ψh (φh x) ∧ ψh (φh x) = x ∧
      ActualNonlinearMetricPullback.pullback φh h =ᶠ[𝓝 x] hN ∧
      ActualNonlinearMetricPullback.pullback ψh hN =ᶠ[𝓝 (φh x)] h := by
    intro x hx
    have hlt : dist x 0 < r := (Metric.mem_ball.mp hx).trans_le (min_le_right _ _)
    exact (hr hlt).2
  have hE0 : ActualNonlinearMetricPullback.jacobian φh (ψh 0) * Eh (ψh 0) = 1 := by
    rw [hψ0, br_jacobian_id_at φh 0 hDφ, hEh.1, Matrix.mul_one]
  have hgram : ∀ x ∈ Metric.ball (0 : Point) ρh,
      (ActualNonlinearMetricPullback.jacobian φh (ψh (φh x)) * Eh (ψh (φh x)))ᵀ * h (φh x) *
        (ActualNonlinearMetricPullback.jacobian φh (ψh (φh x)) * Eh (ψh (φh x))) = metric := by
    intro x hx
    rcases hball_prop x hx with ⟨_, _, hψφx, hpullx, _⟩
    rw [hψφx]
    calc (ActualNonlinearMetricPullback.jacobian φh x * Eh x)ᵀ * h (φh x) *
            (ActualNonlinearMetricPullback.jacobian φh x * Eh x)
        = (Eh x)ᵀ * ((ActualNonlinearMetricPullback.jacobian φh x)ᵀ * h (φh x) *
            ActualNonlinearMetricPullback.jacobian φh x) * Eh x := by
          rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
      _ = (Eh x)ᵀ * hN x * Eh x := by
          change (Eh x)ᵀ * ActualNonlinearMetricPullback.pullback φh h x * Eh x = _
          rw [hpullx.self_of_nhds]
      _ = metric := (hEh.2 x hx).2.1
  exact ⟨hN, ρh, Eh, φh, ψh, hhN, hEh, hφ_an, hφ0, hDφ, hψ_an, hψ0, hDψ,
    hψφ_id, hφψ_id, hball_prop, hE0, hgram⟩

private theorem br_normal_chart_unique
    (hSP1 : T_8_3_spin_transport_and_lift_v1)
    (hPA1 : T_8_3_physical_isometry_hom_v1)
    (Λ : ℂ) (h : MetricField)
    (hN₁ hN₂ : MetricField) (ρ₁ ρ₂ : ℝ) (E₁ E₂ : Point → Matrix Index Index ℂ)
    (φ₁ ψ₁ φ₂ ψ₂ : Point → Point)
    (hhN₁ : IsMarkedNormalEinsteinOn Λ hN₁ ρ₁) (hE₁ : IsRadialFrameOn hN₁ ρ₁ E₁)
    (hhN₂ : IsMarkedNormalEinsteinOn Λ hN₂ ρ₂) (hE₂ : IsRadialFrameOn hN₂ ρ₂ E₂)
    (hφ₁ : AnalyticAt ℂ φ₁ 0) (hφ₁0 : φ₁ 0 = 0)
    (hDφ₁ : HasFDerivAt φ₁ (ContinuousLinearMap.id ℂ Point) 0)
    (hpull_φ₁ : ActualNonlinearMetricPullback.pullback φ₁ h =ᶠ[𝓝 (0 : Point)] hN₁)
    (hψ₁ : AnalyticAt ℂ ψ₁ 0) (hψ₁0 : ψ₁ 0 = 0)
    (hDψ₁ : HasFDerivAt ψ₁ (ContinuousLinearMap.id ℂ Point) 0)
    (hpull_ψ₁ : ActualNonlinearMetricPullback.pullback ψ₁ hN₁ =ᶠ[𝓝 (0 : Point)] h)
    (hφ₂ : AnalyticAt ℂ φ₂ 0) (hφ₂0 : φ₂ 0 = 0)
    (hDφ₂ : HasFDerivAt φ₂ (ContinuousLinearMap.id ℂ Point) 0)
    (hpull_φ₂ : ActualNonlinearMetricPullback.pullback φ₂ h =ᶠ[𝓝 (0 : Point)] hN₂)
    (hψ₂ : AnalyticAt ℂ ψ₂ 0) (hψ₂0 : ψ₂ 0 = 0)
    (hDψ₂ : HasFDerivAt ψ₂ (ContinuousLinearMap.id ℂ Point) 0)
    (hpull_ψ₂ : ActualNonlinearMetricPullback.pullback ψ₂ hN₂ =ᶠ[𝓝 (0 : Point)] h) :
    hN₁ =ᶠ[𝓝 (0 : Point)] hN₂ ∧
    φ₁ =ᶠ[𝓝 (0 : Point)] φ₂ ∧
    ψ₁ =ᶠ[𝓝 (0 : Point)] ψ₂ ∧
    E₁ =ᶠ[𝓝 (0 : Point)] E₂ := by
  -- Step 1: ψ₂ ∘ φ₁ is a fixed-mark isometry hN₁ → hN₂, so it is IsPhysicalExpMap hN₂ ρ₂ E₂ 0 1, hence =ᶠ id
  have hiso12 : IsPhysicalSpinIsometry hN₁ hN₂ ρ₂ E₂ (fun x => ψ₂ (φ₁ x)) 1 := by
    have han := AnalyticAt.comp (g := ψ₂) (f := φ₁) (x := (0 : Point)) (by rw [hφ₁0]; exact hψ₂) hφ₁
    have hmem : ψ₂ (φ₁ 0) ∈ Metric.ball (0 : Point) ρ₂ := by
      rw [hφ₁0, hψ₂0]; exact Metric.mem_ball_self hhN₂.1
    have hD : HasFDerivAt (fun x => ψ₂ (φ₁ x))
        (Matrix.toLin' (E₂ (ψ₂ (φ₁ 0)) * FullSpinGroup.vectorMatrix 1)).toContinuousLinearMap 0 := by
      rw [hφ₁0, hψ₂0, hE₂.1, FullSpinGroup.vectorMatrix_one, Matrix.mul_one, br_toCLM_one]
      exact (by rw [hφ₁0]; exact hDψ₂ : HasFDerivAt ψ₂ (ContinuousLinearMap.id ℂ Point) (φ₁ 0)).comp
        (0 : Point) hDφ₁
    have hpull := br_pullback_comp_germ ψ₂ φ₁ hN₂ h hN₁ 0
      (by rw [hφ₁0]; exact hψ₂) hφ₁ (by rw [hφ₁0]; exact hpull_ψ₂) hpull_φ₁
    exact ⟨han, hmem, hD, hpull⟩
  have hexp12 : IsPhysicalExpMap hN₂ ρ₂ E₂ 0 1 (fun x => ψ₂ (φ₁ x)) := by
    have he := ((hPA1.2.2.2.1 Λ hN₁ hN₂ ρ₁ ρ₂ E₂ hhN₁ hhN₂ hE₂).1 (fun x => ψ₂ (φ₁ x)) 1 hiso12).1
    rw [hφ₁0, hψ₂0] at he
    exact he
  have hexp_id : IsPhysicalExpMap hN₂ ρ₂ E₂ 0 1 id :=
    ((hPA1.2.2.2.1 Λ hN₂ hN₂ ρ₂ ρ₂ E₂ hhN₂ hhN₂ hE₂).1 id 1
      (hPA1.2.2.2.2.2 Λ hN₂ ρ₂ E₂ hhN₂ hE₂).1).1
  have hψ₂φ₁_id : (fun x => ψ₂ (φ₁ x)) =ᶠ[𝓝 (0 : Point)] id :=
    (hPA1.1 Λ hN₂ ρ₂ E₂ hhN₂ hE₂ 0 (Metric.mem_ball_self hhN₂.1) 1).2 _ _ hexp12 hexp_id
  -- Similarly ψ₂ ∘ φ₂ =ᶠ id and φ₂ ∘ ψ₂ =ᶠ id
  have hiso22 : IsPhysicalSpinIsometry hN₂ hN₂ ρ₂ E₂ (fun x => ψ₂ (φ₂ x)) 1 := by
    have han := AnalyticAt.comp (g := ψ₂) (f := φ₂) (x := (0 : Point)) (by rw [hφ₂0]; exact hψ₂) hφ₂
    have hmem : ψ₂ (φ₂ 0) ∈ Metric.ball (0 : Point) ρ₂ := by
      rw [hφ₂0, hψ₂0]; exact Metric.mem_ball_self hhN₂.1
    have hD : HasFDerivAt (fun x => ψ₂ (φ₂ x))
        (Matrix.toLin' (E₂ (ψ₂ (φ₂ 0)) * FullSpinGroup.vectorMatrix 1)).toContinuousLinearMap 0 := by
      rw [hφ₂0, hψ₂0, hE₂.1, FullSpinGroup.vectorMatrix_one, Matrix.mul_one, br_toCLM_one]
      exact (by rw [hφ₂0]; exact hDψ₂ : HasFDerivAt ψ₂ (ContinuousLinearMap.id ℂ Point) (φ₂ 0)).comp
        (0 : Point) hDφ₂
    have hpull := br_pullback_comp_germ ψ₂ φ₂ hN₂ h hN₂ 0
      (by rw [hφ₂0]; exact hψ₂) hφ₂ (by rw [hφ₂0]; exact hpull_ψ₂) hpull_φ₂
    exact ⟨han, hmem, hD, hpull⟩
  have hψ₂φ₂_id : (fun x => ψ₂ (φ₂ x)) =ᶠ[𝓝 (0 : Point)] id :=
    (hPA1.2.2.2.1 Λ hN₂ hN₂ ρ₂ ρ₂ E₂ hhN₂ hhN₂ hE₂).2.1 _ id 1
      hiso22 (hPA1.2.2.2.2.2 Λ hN₂ ρ₂ E₂ hhN₂ hE₂).1 (by rw [hφ₂0, hψ₂0]; rfl)
  have hφ₂ψ₂_id : (fun x => φ₂ (ψ₂ x)) =ᶠ[𝓝 (0 : Point)] id := by
    have hr := br_right_inv_of_left_inv φ₂ ψ₂ 0 hφ₂ (by rw [hφ₂0]; exact hψ₂) hψ₂φ₂_id
    rwa [hφ₂0] at hr
  -- Hence φ₁ =ᶠ[𝓝 0] φ₂
  have hφ₁_tend : Tendsto φ₁ (𝓝 (0 : Point)) (𝓝 (0 : Point)) := by
    have ht := hφ₁.continuousAt.tendsto; rw [hφ₁0] at ht; exact ht
  have hφ_eq : φ₁ =ᶠ[𝓝 (0 : Point)] φ₂ := by
    filter_upwards [hψ₂φ₁_id, hφ₁_tend.eventually hφ₂ψ₂_id] with x hx1 hx2
    change ψ₂ (φ₁ x) = x at hx1
    change φ₂ (ψ₂ (φ₁ x)) = φ₁ x at hx2
    rw [hx1] at hx2
    exact hx2.symm
  -- Hence hN₁ =ᶠ[𝓝 0] hN₂
  have hhN_eq : hN₁ =ᶠ[𝓝 (0 : Point)] hN₂ :=
    hpull_φ₁.symm.trans ((br_pullback_congr_germ φ₁ φ₂ h 0 hφ_eq).trans hpull_φ₂)
  -- And ψ₁ =ᶠ[𝓝 0] ψ₂ (using ψ₁ ∘ φ₁ =ᶠ id and φ₁ =ᶠ φ₂)
  have hiso11 : IsPhysicalSpinIsometry hN₁ hN₁ ρ₁ E₁ (fun x => ψ₁ (φ₁ x)) 1 := by
    have han := AnalyticAt.comp (g := ψ₁) (f := φ₁) (x := (0 : Point)) (by rw [hφ₁0]; exact hψ₁) hφ₁
    have hmem : ψ₁ (φ₁ 0) ∈ Metric.ball (0 : Point) ρ₁ := by
      rw [hφ₁0, hψ₁0]; exact Metric.mem_ball_self hhN₁.1
    have hD : HasFDerivAt (fun x => ψ₁ (φ₁ x))
        (Matrix.toLin' (E₁ (ψ₁ (φ₁ 0)) * FullSpinGroup.vectorMatrix 1)).toContinuousLinearMap 0 := by
      rw [hφ₁0, hψ₁0, hE₁.1, FullSpinGroup.vectorMatrix_one, Matrix.mul_one, br_toCLM_one]
      exact (by rw [hφ₁0]; exact hDψ₁ : HasFDerivAt ψ₁ (ContinuousLinearMap.id ℂ Point) (φ₁ 0)).comp
        (0 : Point) hDφ₁
    have hpull := br_pullback_comp_germ ψ₁ φ₁ hN₁ h hN₁ 0
      (by rw [hφ₁0]; exact hψ₁) hφ₁ (by rw [hφ₁0]; exact hpull_ψ₁) hpull_φ₁
    exact ⟨han, hmem, hD, hpull⟩
  have hψ₁φ₁_id : (fun x => ψ₁ (φ₁ x)) =ᶠ[𝓝 (0 : Point)] id :=
    (hPA1.2.2.2.1 Λ hN₁ hN₁ ρ₁ ρ₁ E₁ hhN₁ hhN₁ hE₁).2.1 _ id 1
      hiso11 (hPA1.2.2.2.2.2 Λ hN₁ ρ₁ E₁ hhN₁ hE₁).1 (by rw [hφ₁0, hψ₁0]; rfl)
  have hψ₂_tend : Tendsto ψ₂ (𝓝 (0 : Point)) (𝓝 (0 : Point)) := by
    have ht := hψ₂.continuousAt.tendsto; rw [hψ₂0] at ht; exact ht
  have hψ_eq : ψ₁ =ᶠ[𝓝 (0 : Point)] ψ₂ := by
    filter_upwards [hφ₂ψ₂_id, hψ₂_tend.eventually hφ_eq, hψ₂_tend.eventually hψ₁φ₁_id] with y hy1 hy2 hy3
    change φ₂ (ψ₂ y) = y at hy1
    change φ₁ (ψ₂ y) = φ₂ (ψ₂ y) at hy2
    change ψ₁ (φ₁ (ψ₂ y)) = ψ₂ y at hy3
    rw [hy2, hy1] at hy3
    exact hy3
  -- Step 2: E₁ =ᶠ[𝓝 0] E₂ via Card 4 parallel frame pushforward with F = id along radial rays
  have hE_eq : E₁ =ᶠ[𝓝 (0 : Point)] E₂ := by
    have hgood : ∀ᶠ x in 𝓝 (0 : Point),
        x ∈ Metric.ball (0 : Point) ρ₁ ∧
        x ∈ Metric.ball (0 : Point) ρ₂ ∧
        ActualNonlinearMetricPullback.pullback id hN₂ =ᶠ[𝓝 x] hN₁ := by
      have hid_pull : ActualNonlinearMetricPullback.pullback id hN₂ =ᶠ[𝓝 (0 : Point)] hN₁ :=
        (OriginalAnalyticFormalRealization.pullback_eventually_eq_of_id id hN₂
          (Eventually.of_forall fun _ => rfl)).trans hhN_eq.symm
      filter_upwards [Metric.ball_mem_nhds (0 : Point) hhN₁.1,
        Metric.ball_mem_nhds (0 : Point) hhN₂.1, hid_pull.eventually_nhds] with x hx1 hx2 hx3
      exact ⟨hx1, hx2, hx3⟩
    obtain ⟨r, hr_pos, hr⟩ := Metric.eventually_nhds_iff.mp hgood
    filter_upwards [Metric.ball_mem_nhds (0 : Point) hr_pos] with x hx
    have hx_lt : ‖x‖ < r := by simpa only [Metric.mem_ball, dist_zero_right] using hx
    have htx (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : dist ((t : ℂ) • x) 0 < r := by
      rw [dist_zero_right, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1]
      exact (mul_le_of_le_one_left (norm_nonneg x) ht.2).trans_lt hx_lt
    have hx1 : x ∈ Metric.ball (0 : Point) ρ₁ := (hr (htx 1 ⟨zero_le_one, le_rfl⟩) |> fun h => by
      rw [Complex.ofReal_one, one_smul] at h; exact h.1)
    have hx2 : x ∈ Metric.ball (0 : Point) ρ₂ := (hr (htx 1 ⟨zero_le_one, le_rfl⟩) |> fun h => by
      rw [Complex.ofReal_one, one_smul] at h; exact h.2.1)
    have hrad1 := hSP1.2.2.2.2.1 Λ hN₁ ρ₁ E₁ x hhN₁ hE₁ hx1
    have hrad2 := hSP1.2.2.2.2.1 Λ hN₂ ρ₂ E₂ x hhN₂ hE₂ hx2
    have hMg_vec := (hSP1.2.2.1 Λ hN₁ ρ₁ E₁ (fun t => (t : ℂ) • x) (fun _ => x) hhN₁ hE₁
      (fun t ht => (hr (htx t ht)).1) continuousOn_const).1 (fun _ => 1) hrad1.2.2.1
    have hMg_ode : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ m k : Index,
        HasDerivWithinAt (fun s : ℝ => E₁ ((s : ℂ) • x) m k)
          (-(∑ p : Index, ∑ q : Index,
            connection hN₁ (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse hN₁)
              ((t : ℂ) • x) p q m * x p * E₁ ((t : ℂ) • x) q k))
          (Set.Icc (0 : ℝ) 1) t := by
      intro t ht m k
      simpa only [FullSpinGroup.vectorMatrix_one, Matrix.mul_one] using hMg_vec.2 t ht m k
    have hJ_id (y : Point) : ActualNonlinearMetricPullback.jacobian id y = 1 :=
      br_jacobian_id_at id y (hasFDerivAt_id y)
    have hS2 : IsSpinTransportAlong hN₂ E₂ (fun t => id ((t : ℂ) • x))
        (fun t => (ActualNonlinearMetricPullback.jacobian id ((t : ℂ) • x)).mulVec x)
        (fun _ => 1) := by
      have hvel : (fun t : ℝ => (ActualNonlinearMetricPullback.jacobian id ((t : ℂ) • x)).mulVec x) =
          fun _ => x := by
        funext t; rw [hJ_id, Matrix.one_mulVec]
      rw [hvel]
      exact hrad2.2.2.1
    have hinit : ActualNonlinearMetricPullback.jacobian id (((0 : ℝ) : ℂ) • x) *
        E₁ (((0 : ℝ) : ℂ) • x) = E₂ (id (((0 : ℝ) : ℂ) • x)) * FullSpinGroup.vectorMatrix 1 := by
      rw [hJ_id, Complex.ofReal_zero, zero_smul, id_eq, hE₁.1, hE₂.1,
        FullSpinGroup.vectorMatrix_one, Matrix.mul_one]
    have hpar := hPA1.2.2.1 Λ hN₁ hN₂ ρ₁ ρ₂ E₂ id (fun t => (t : ℂ) • x) (fun _ => x)
      (fun t => E₁ ((t : ℂ) • x)) (fun _ => 1) 1 hhN₁ hhN₂ hE₂
      (fun t ht => ⟨(hr (htx t ht)).1, (hrad1.2.1.2.2 t ht).2.1, analyticAt_id,
        (hr (htx t ht)).2.1, (hr (htx t ht)).2.2⟩)
      continuousOn_const hMg_ode hS2 hinit 1 ⟨zero_le_one, le_rfl⟩
    rw [hJ_id, Matrix.one_mul, Complex.ofReal_one, one_smul, id_eq, mul_one,
      FullSpinGroup.vectorMatrix_one, Matrix.mul_one] at hpar
    exact hpar
  exact ⟨hhN_eq, hφ_eq, hψ_eq, hE_eq⟩

/-! ### Part 2: General `IsMarkedEinsteinGerm` physical spin-isometry Hom bijection (H1) -/

private theorem br_chart_toGen_iso
    (g h gN hN : MetricField) (ρh : ℝ) (Eh : Point → Matrix Index Index ℂ)
    (φh ψh ψg : Point → Point)
    (hψg_an : AnalyticAt ℂ ψg 0) (hψg0 : ψg 0 = 0)
    (hDψg : HasFDerivAt ψg (ContinuousLinearMap.id ℂ Point) 0)
    (hpull_ψg0 : ActualNonlinearMetricPullback.pullback ψg gN =ᶠ[𝓝 (0 : Point)] g)
    (hball_h : ∀ x ∈ Metric.ball (0 : Point) ρh,
      AnalyticAt ℂ φh x ∧ AnalyticAt ℂ ψh (φh x) ∧ ψh (φh x) = x ∧
      ActualNonlinearMetricPullback.pullback φh h =ᶠ[𝓝 x] hN ∧
      ActualNonlinearMetricPullback.pullback ψh hN =ᶠ[𝓝 (φh x)] h)
    (F_N : Point → Point) (A : FullSpinGroup.Spin)
    (hN_iso : IsPhysicalSpinIsometry gN hN ρh Eh F_N A) :
    AnalyticAt ℂ (fun y => φh (F_N (ψg y))) 0 ∧
    ψh (φh (F_N (ψg 0))) ∈ Metric.ball (0 : Point) ρh ∧
    φh (ψh (φh (F_N (ψg 0)))) = φh (F_N (ψg 0)) ∧
    HasFDerivAt (fun y => φh (F_N (ψg y)))
      (Matrix.toLin' ((ActualNonlinearMetricPullback.jacobian φh (ψh (φh (F_N (ψg 0)))) *
        Eh (ψh (φh (F_N (ψg 0))))) * FullSpinGroup.vectorMatrix A)).toContinuousLinearMap 0 ∧
    ActualNonlinearMetricPullback.pullback (fun y => φh (F_N (ψg y))) h =ᶠ[𝓝 (0 : Point)] g := by
  have ha : F_N 0 ∈ Metric.ball (0 : Point) ρh := hN_iso.2.1
  have h0_eq : φh (F_N (ψg 0)) = φh (F_N 0) := by rw [hψg0]
  have hψ0_eq : ψh (φh (F_N (ψg 0))) = F_N 0 := by rw [h0_eq, (hball_h (F_N 0) ha).2.2.1]
  have han_inner : AnalyticAt ℂ (fun y => F_N (ψg y)) 0 :=
    AnalyticAt.comp (g := F_N) (f := ψg) (x := (0 : Point)) (by rw [hψg0]; exact hN_iso.1) hψg_an
  have han : AnalyticAt ℂ (fun y => φh (F_N (ψg y))) 0 :=
    AnalyticAt.comp (g := φh) (f := fun y => F_N (ψg y)) (x := (0 : Point))
      (by rw [hψg0]; exact (hball_h (F_N 0) ha).1) han_inner
  have hD_inner : HasFDerivAt (fun y => F_N (ψg y))
      (Matrix.toLin' (Eh (F_N 0) * FullSpinGroup.vectorMatrix A)).toContinuousLinearMap 0 := by
    have hd := (by rw [hψg0]; exact hN_iso.2.2.1 : HasFDerivAt F_N _ (ψg 0)).comp (0 : Point) hDψg
    exact hd
  have hD : HasFDerivAt (fun y => φh (F_N (ψg y)))
      (Matrix.toLin' ((ActualNonlinearMetricPullback.jacobian φh (ψh (φh (F_N (ψg 0)))) *
        Eh (ψh (φh (F_N (ψg 0))))) * FullSpinGroup.vectorMatrix A)).toContinuousLinearMap 0 := by
    have hDφ := br_hasFDerivAt_jacobian φh (F_N 0) (hball_h (F_N 0) ha).1.differentiableAt
    have hd := (by rw [hψg0]; exact hDφ : HasFDerivAt φh _ (F_N (ψg 0))).comp (0 : Point) hD_inner
    have hclm : (Matrix.toLin' (ActualNonlinearMetricPullback.jacobian φh (F_N 0))).toContinuousLinearMap.comp
          (Matrix.toLin' (Eh (F_N 0) * FullSpinGroup.vectorMatrix A)).toContinuousLinearMap =
        (Matrix.toLin' ((ActualNonlinearMetricPullback.jacobian φh (ψh (φh (F_N (ψg 0)))) *
          Eh (ψh (φh (F_N (ψg 0))))) * FullSpinGroup.vectorMatrix A)).toContinuousLinearMap := by
      apply ContinuousLinearMap.ext; intro v
      rw [hψ0_eq]
      change (ActualNonlinearMetricPullback.jacobian φh (F_N 0)).mulVec
          ((Eh (F_N 0) * FullSpinGroup.vectorMatrix A).mulVec v) =
        ((ActualNonlinearMetricPullback.jacobian φh (F_N 0) * Eh (F_N 0)) *
          FullSpinGroup.vectorMatrix A).mulVec v
      rw [Matrix.mulVec_mulVec, Matrix.mul_assoc]
    rw [hclm] at hd
    exact hd
  have hpull_inner : ActualNonlinearMetricPullback.pullback (fun y => F_N (ψg y)) hN =ᶠ[𝓝 (0 : Point)] g :=
    br_pullback_comp_germ F_N ψg hN gN g 0
      (by rw [hψg0]; exact hN_iso.1) hψg_an
      (by rw [hψg0]; exact hN_iso.2.2.2) hpull_ψg0
  have hpull : ActualNonlinearMetricPullback.pullback (fun y => φh (F_N (ψg y))) h =ᶠ[𝓝 (0 : Point)] g :=
    br_pullback_comp_germ φh (fun y => F_N (ψg y)) h hN g 0
      (by rw [hψg0]; exact (hball_h (F_N 0) ha).1) han_inner
      (by rw [hψg0]; exact (hball_h (F_N 0) ha).2.2.2.1) hpull_inner
  exact ⟨han, by rw [hψ0_eq]; exact ha, by rw [hψ0_eq, h0_eq], hD, hpull⟩

private theorem br_chart_toNorm_iso
    (g h gN hN : MetricField) (ρh : ℝ) (Eh : Point → Matrix Index Index ℂ)
    (φh ψh φg : Point → Point)
    (hφg_an : AnalyticAt ℂ φg 0) (hφg0 : φg 0 = 0)
    (hDφg : HasFDerivAt φg (ContinuousLinearMap.id ℂ Point) 0)
    (hpull_φg0 : ActualNonlinearMetricPullback.pullback φg g =ᶠ[𝓝 (0 : Point)] gN)
    (hball_h : ∀ x ∈ Metric.ball (0 : Point) ρh,
      AnalyticAt ℂ φh x ∧ AnalyticAt ℂ ψh (φh x) ∧ ψh (φh x) = x ∧
      ActualNonlinearMetricPullback.pullback φh h =ᶠ[𝓝 x] hN ∧
      ActualNonlinearMetricPullback.pullback ψh hN =ᶠ[𝓝 (φh x)] h)
    (F : Point → Point) (A : FullSpinGroup.Spin)
    (hF_an : AnalyticAt ℂ F 0) (hFa : ψh (F 0) ∈ Metric.ball (0 : Point) ρh)
    (hFφ : φh (ψh (F 0)) = F 0)
    (hDF : HasFDerivAt F
      (Matrix.toLin' ((ActualNonlinearMetricPullback.jacobian φh (ψh (F 0)) * Eh (ψh (F 0))) *
        FullSpinGroup.vectorMatrix A)).toContinuousLinearMap 0)
    (hpull_F : ActualNonlinearMetricPullback.pullback F h =ᶠ[𝓝 (0 : Point)] g) :
    IsPhysicalSpinIsometry gN hN ρh Eh (fun x => ψh (F (φg x))) A := by
  let a := ψh (F 0)
  have hψhφh_left : (fun x => ψh (φh x)) =ᶠ[𝓝 a] id := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hFa] with x hx
    exact (hball_h x hx).2.2.1
  have hJψφ : ActualNonlinearMetricPullback.jacobian ψh (φh a) *
      ActualNonlinearMetricPullback.jacobian φh a = 1 := by
    have hcomp_d : (fderiv ℂ ψh (φh a)).comp (fderiv ℂ φh a) = ContinuousLinearMap.id ℂ Point := by
      have hd := ((hball_h a hFa).2.1.differentiableAt.hasFDerivAt.comp a
        (hball_h a hFa).1.differentiableAt.hasFDerivAt).fderiv
      rw [← hd]
      change fderiv ℂ (fun x => ψh (φh x)) a = ContinuousLinearMap.id ℂ Point
      rw [Filter.EventuallyEq.fderiv_eq hψhφh_left, fderiv_id]
    have h1 := LinearMap.toMatrix'_comp (fderiv ℂ ψh (φh a)).toLinearMap (fderiv ℂ φh a).toLinearMap
    change LinearMap.toMatrix' (fderiv ℂ ψh (φh a)).toLinearMap *
        LinearMap.toMatrix' (fderiv ℂ φh a).toLinearMap = 1
    rw [← h1]
    have h2 : ((fderiv ℂ ψh (φh a)).comp (fderiv ℂ φh a)).toLinearMap = LinearMap.id := by
      rw [hcomp_d]; rfl
    change LinearMap.toMatrix' ((fderiv ℂ ψh (φh a)).comp (fderiv ℂ φh a)).toLinearMap = 1
    rw [h2]
    exact LinearMap.toMatrix'_id
  have hF0_eq : F 0 = φh a := hFφ.symm
  have h0_eq : ψh (F (φg 0)) = a := by rw [hφg0]
  have han_inner : AnalyticAt ℂ (fun x => F (φg x)) 0 :=
    AnalyticAt.comp (g := F) (f := φg) (x := (0 : Point)) (by rw [hφg0]; exact hF_an) hφg_an
  have hψ_at : AnalyticAt ℂ ψh (F (φg 0)) := by
    rw [hφg0, hF0_eq]; exact (hball_h a hFa).2.1
  have han : AnalyticAt ℂ (fun x => ψh (F (φg x))) 0 :=
    AnalyticAt.comp (g := ψh) (f := fun x => F (φg x)) (x := (0 : Point)) hψ_at han_inner
  have hD_inner : HasFDerivAt (fun x => F (φg x))
      (Matrix.toLin' ((ActualNonlinearMetricPullback.jacobian φh a * Eh a) *
        FullSpinGroup.vectorMatrix A)).toContinuousLinearMap 0 := by
    have hd := (by rw [hφg0]; exact hDF : HasFDerivAt F _ (φg 0)).comp (0 : Point) hDφg
    exact hd
  have hD : HasFDerivAt (fun x => ψh (F (φg x)))
      (Matrix.toLin' (Eh (ψh (F (φg 0))) * FullSpinGroup.vectorMatrix A)).toContinuousLinearMap 0 := by
    have hDψ := br_hasFDerivAt_jacobian ψh (F (φg 0)) hψ_at.differentiableAt
    have hd := hDψ.comp (0 : Point) hD_inner
    have hclm : (Matrix.toLin' (ActualNonlinearMetricPullback.jacobian ψh (F (φg 0)))).toContinuousLinearMap.comp
          (Matrix.toLin' ((ActualNonlinearMetricPullback.jacobian φh a * Eh a) *
            FullSpinGroup.vectorMatrix A)).toContinuousLinearMap =
        (Matrix.toLin' (Eh (ψh (F (φg 0))) * FullSpinGroup.vectorMatrix A)).toContinuousLinearMap := by
      apply ContinuousLinearMap.ext; intro v
      rw [h0_eq, hφg0, hF0_eq]
      change (ActualNonlinearMetricPullback.jacobian ψh (φh a)).mulVec
          (((ActualNonlinearMetricPullback.jacobian φh a * Eh a) *
            FullSpinGroup.vectorMatrix A).mulVec v) =
        (Eh a * FullSpinGroup.vectorMatrix A).mulVec v
      rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hJψφ, Matrix.one_mul]
    rw [hclm] at hd
    exact hd
  have hpull_inner : ActualNonlinearMetricPullback.pullback (fun x => F (φg x)) h =ᶠ[𝓝 (0 : Point)] gN :=
    br_pullback_comp_germ F φg h g gN 0
      (by rw [hφg0]; exact hF_an) hφg_an (by rw [hφg0]; exact hpull_F) hpull_φg0
  have hpull : ActualNonlinearMetricPullback.pullback (fun x => ψh (F (φg x))) hN =ᶠ[𝓝 (0 : Point)] gN :=
    br_pullback_comp_germ ψh (fun x => F (φg x)) hN h gN 0
      hψ_at han_inner (by rw [hφg0, hF0_eq]; exact (hball_h a hFa).2.2.2.2) hpull_inner
  exact ⟨han, by dsimp only; rw [h0_eq]; exact hFa, hD, hpull⟩

private theorem br_chart_roundtrip
    (h hN : MetricField) (ρh : ℝ) (φh ψh φg ψg : Point → Point)
    (hφg_an : AnalyticAt ℂ φg 0) (hφg0 : φg 0 = 0)
    (hψg_an : AnalyticAt ℂ ψg 0) (hψg0 : ψg 0 = 0)
    (hψgφg_id : (fun x => ψg (φg x)) =ᶠ[𝓝 (0 : Point)] id)
    (hφgψg_id : (fun x => φg (ψg x)) =ᶠ[𝓝 (0 : Point)] id)
    (hball_h : ∀ x ∈ Metric.ball (0 : Point) ρh,
      AnalyticAt ℂ φh x ∧ AnalyticAt ℂ ψh (φh x) ∧ ψh (φh x) = x ∧
      ActualNonlinearMetricPullback.pullback φh h =ᶠ[𝓝 x] hN ∧
      ActualNonlinearMetricPullback.pullback ψh hN =ᶠ[𝓝 (φh x)] h) :
    (∀ F_N : Point → Point, AnalyticAt ℂ F_N 0 → F_N 0 ∈ Metric.ball (0 : Point) ρh →
      (fun x => ψh (φh (F_N (ψg (φg x))))) =ᶠ[𝓝 (0 : Point)] F_N) ∧
    (∀ F : Point → Point, AnalyticAt ℂ F 0 → ψh (F 0) ∈ Metric.ball (0 : Point) ρh →
      φh (ψh (F 0)) = F 0 →
      (fun y => φh (ψh (F (φg (ψg y))))) =ᶠ[𝓝 (0 : Point)] F) ∧
    (∀ F₁ F₂ : Point → Point, F₁ =ᶠ[𝓝 (0 : Point)] F₂ →
      (fun y => φh (F₁ (ψg y))) =ᶠ[𝓝 (0 : Point)] (fun y => φh (F₂ (ψg y)))) ∧
    (∀ F₁ F₂ : Point → Point, F₁ =ᶠ[𝓝 (0 : Point)] F₂ →
      (fun x => ψh (F₁ (φg x))) =ᶠ[𝓝 (0 : Point)] (fun x => ψh (F₂ (φg x)))) := by
  have hψhφh_left (a : Point) (ha : a ∈ Metric.ball (0 : Point) ρh) :
      (fun x => ψh (φh x)) =ᶠ[𝓝 a] id := by
    filter_upwards [Metric.isOpen_ball.mem_nhds ha] with x hx
    exact (hball_h x hx).2.2.1
  have hφhψh_right (a : Point) (ha : a ∈ Metric.ball (0 : Point) ρh) :
      (fun z => φh (ψh z)) =ᶠ[𝓝 (φh a)] id :=
    br_right_inv_of_left_inv φh ψh a (hball_h a ha).1 (hball_h a ha).2.1 (hψhφh_left a ha)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro F_N hF_an hF0
    have hT : Tendsto (fun x => F_N (ψg (φg x))) (𝓝 (0 : Point)) (𝓝 (F_N 0)) := by
      have h1 : Tendsto (fun x => ψg (φg x)) (𝓝 (0 : Point)) (𝓝 (0 : Point)) := by
        have ht := (AnalyticAt.comp (g := ψg) (f := φg) (x := (0 : Point))
          (by rw [hφg0]; exact hψg_an) hφg_an).continuousAt.tendsto
        change Tendsto (fun x => ψg (φg x)) (𝓝 (0 : Point)) (𝓝 (ψg (φg 0))) at ht
        rw [hφg0, hψg0] at ht
        exact ht
      exact hF_an.continuousAt.tendsto.comp h1
    filter_upwards [hψgφg_id, hT.eventually (Metric.isOpen_ball.mem_nhds hF0)] with x hx1 hx2
    rw [(hball_h _ hx2).2.2.1]
    change ψg (φg x) = x at hx1
    rw [hx1]
  · intro F hF_an hFa hFφ
    have hT : Tendsto (fun y => F (φg (ψg y))) (𝓝 (0 : Point)) (𝓝 (φh (ψh (F 0)))) := by
      have h1 : Tendsto (fun y => φg (ψg y)) (𝓝 (0 : Point)) (𝓝 (0 : Point)) := by
        have ht := (AnalyticAt.comp (g := φg) (f := ψg) (x := (0 : Point))
          (by rw [hψg0]; exact hφg_an) hψg_an).continuousAt.tendsto
        change Tendsto (fun y => φg (ψg y)) (𝓝 (0 : Point)) (𝓝 (φg (ψg 0))) at ht
        rw [hψg0, hφg0] at ht
        exact ht
      have h2 := hF_an.continuousAt.tendsto.comp h1
      rwa [← hFφ] at h2
    filter_upwards [hφgψg_id, hT.eventually (hφhψh_right (ψh (F 0)) hFa)] with y hy1 hy2
    change φh (ψh (F (φg (ψg y)))) = F (φg (ψg y)) at hy2
    change φg (ψg y) = y at hy1
    rw [hy2, hy1]
  · intro F₁ F₂ h12
    have hT : Tendsto ψg (𝓝 (0 : Point)) (𝓝 (0 : Point)) := by
      have ht := hψg_an.continuousAt.tendsto; rw [hψg0] at ht; exact ht
    filter_upwards [hT.eventually h12] with y hy
    rw [hy]
  · intro F₁ F₂ h12
    have hT : Tendsto φg (𝓝 (0 : Point)) (𝓝 (0 : Point)) := by
      have ht := hφg_an.continuousAt.tendsto; rw [hφg0] at ht; exact ht
    filter_upwards [hT.eventually h12] with x hx
    rw [hx]

private theorem br_general_hom_equiv
    (Λ : ℂ) (g h gN hN : MetricField) (ρh : ℝ) (Eh : Point → Matrix Index Index ℂ)
    (φh ψh φg ψg : Point → Point)
    (hφg0 : φg 0 = 0)
    (hrec_g : germRecordPair Λ g = germRecordPair Λ gN)
    (hrec_h : germRecordPair Λ h = germRecordPair Λ hN)
    (htoGen_iso : ∀ (F_N : Point → Point) (A : FullSpinGroup.Spin),
      IsPhysicalSpinIsometry gN hN ρh Eh F_N A →
      AnalyticAt ℂ (fun y => φh (F_N (ψg y))) 0 ∧
      ψh (φh (F_N (ψg 0))) ∈ Metric.ball (0 : Point) ρh ∧
      φh (ψh (φh (F_N (ψg 0)))) = φh (F_N (ψg 0)) ∧
      HasFDerivAt (fun y => φh (F_N (ψg y)))
        (Matrix.toLin' ((ActualNonlinearMetricPullback.jacobian φh (ψh (φh (F_N (ψg 0)))) *
          Eh (ψh (φh (F_N (ψg 0))))) * FullSpinGroup.vectorMatrix A)).toContinuousLinearMap 0 ∧
      ActualNonlinearMetricPullback.pullback (fun y => φh (F_N (ψg y))) h =ᶠ[𝓝 (0 : Point)] g)
    (htoNorm_iso : ∀ (F : Point → Point) (A : FullSpinGroup.Spin),
      AnalyticAt ℂ F 0 → ψh (F 0) ∈ Metric.ball (0 : Point) ρh → φh (ψh (F 0)) = F 0 →
      HasFDerivAt F
        (Matrix.toLin' ((ActualNonlinearMetricPullback.jacobian φh (ψh (F 0)) * Eh (ψh (F 0))) *
          FullSpinGroup.vectorMatrix A)).toContinuousLinearMap 0 →
      ActualNonlinearMetricPullback.pullback F h =ᶠ[𝓝 (0 : Point)] g →
      IsPhysicalSpinIsometry gN hN ρh Eh (fun x => ψh (F (φg x))) A)
    (htoNorm_toGen : ∀ F_N : Point → Point, AnalyticAt ℂ F_N 0 → F_N 0 ∈ Metric.ball (0 : Point) ρh →
      (fun x => ψh (φh (F_N (ψg (φg x))))) =ᶠ[𝓝 (0 : Point)] F_N)
    (htoGen_toNorm : ∀ F : Point → Point, AnalyticAt ℂ F 0 → ψh (F 0) ∈ Metric.ball (0 : Point) ρh →
      φh (ψh (F 0)) = F 0 →
      (fun y => φh (ψh (F (φg (ψg y))))) =ᶠ[𝓝 (0 : Point)] F)
    (htoGen_congr : ∀ F₁ F₂ : Point → Point, F₁ =ᶠ[𝓝 (0 : Point)] F₂ →
      (fun y => φh (F₁ (ψg y))) =ᶠ[𝓝 (0 : Point)] (fun y => φh (F₂ (ψg y))))
    (htoNorm_congr : ∀ F₁ F₂ : Point → Point, F₁ =ᶠ[𝓝 (0 : Point)] F₂ →
      (fun x => ψh (F₁ (φg x))) =ᶠ[𝓝 (0 : Point)] (fun x => ψh (F₂ (φg x))))
    (eN :
      {p : Point × FullSpinGroup.Spin //
        p.1 ∈ Metric.ball (0 : Point) ρh ∧
        IsSourceArrow Λ (germRecordPair Λ hN) p.1 p.2 (germRecordPair Λ gN)} ≃
      Quot (fun q₁ q₂ : {q : (Point → Point) × FullSpinGroup.Spin //
          IsPhysicalSpinIsometry gN hN ρh Eh q.1 q.2} =>
        PhysicalSpinArrowGermEq q₁.1 q₂.1))
    (heN : ∀ q : {q : (Point → Point) × FullSpinGroup.Spin //
        IsPhysicalSpinIsometry gN hN ρh Eh q.1 q.2},
      (eN.symm (Quot.mk _ q)).1 = (q.1.1 0, q.1.2)) :
    ∃ e :
      {p : Point × FullSpinGroup.Spin //
        p.1 ∈ Metric.ball (0 : Point) ρh ∧
        IsSourceArrow Λ (germRecordPair Λ h) p.1 p.2 (germRecordPair Λ g)} ≃
      Quot (fun q₁ q₂ : {q : (Point → Point) × FullSpinGroup.Spin //
          AnalyticAt ℂ q.1 0 ∧
          ψh (q.1 0) ∈ Metric.ball (0 : Point) ρh ∧
          φh (ψh (q.1 0)) = q.1 0 ∧
          HasFDerivAt q.1
            (Matrix.toLin' ((ActualNonlinearMetricPullback.jacobian φh (ψh (q.1 0)) *
              Eh (ψh (q.1 0))) * FullSpinGroup.vectorMatrix q.2)).toContinuousLinearMap 0 ∧
          ActualNonlinearMetricPullback.pullback q.1 h =ᶠ[𝓝 (0 : Point)] g} =>
        PhysicalSpinArrowGermEq q₁.1 q₂.1),
      ∀ q, (e.symm (Quot.mk _ q)).1 = (ψh (q.1.1 0), q.1.2) := by
  let PhysN := {q : (Point → Point) × FullSpinGroup.Spin //
    IsPhysicalSpinIsometry gN hN ρh Eh q.1 q.2}
  let PhysG := {q : (Point → Point) × FullSpinGroup.Spin //
    AnalyticAt ℂ q.1 0 ∧
    ψh (q.1 0) ∈ Metric.ball (0 : Point) ρh ∧
    φh (ψh (q.1 0)) = q.1 0 ∧
    HasFDerivAt q.1
      (Matrix.toLin' ((ActualNonlinearMetricPullback.jacobian φh (ψh (q.1 0)) *
        Eh (ψh (q.1 0))) * FullSpinGroup.vectorMatrix q.2)).toContinuousLinearMap 0 ∧
    ActualNonlinearMetricPullback.pullback q.1 h =ᶠ[𝓝 (0 : Point)] g}
  let RelN : PhysN → PhysN → Prop := fun q₁ q₂ => PhysicalSpinArrowGermEq q₁.1 q₂.1
  let RelG : PhysG → PhysG → Prop := fun q₁ q₂ => PhysicalSpinArrowGermEq q₁.1 q₂.1
  have hsrc_iff (p : Point × FullSpinGroup.Spin) :
      (p.1 ∈ Metric.ball (0 : Point) ρh ∧
        IsSourceArrow Λ (germRecordPair Λ h) p.1 p.2 (germRecordPair Λ g)) ↔
      (p.1 ∈ Metric.ball (0 : Point) ρh ∧
        IsSourceArrow Λ (germRecordPair Λ hN) p.1 p.2 (germRecordPair Λ gN)) := by
    rw [hrec_h, hrec_g]
  obtain ⟨eSrc, heSrc⟩ := br_equiv_subtype_symm_val hsrc_iff
  let qToGen : Quot RelN → Quot RelG := Quot.lift
    (fun q => Quot.mk RelG ⟨(fun y => φh (q.1.1 (ψg y)), q.1.2), htoGen_iso q.1.1 q.1.2 q.2⟩)
    (fun q₁ q₂ hq => Quot.sound ⟨htoGen_congr q₁.1.1 q₂.1.1 hq.1, hq.2⟩)
  let qToNorm : Quot RelG → Quot RelN := Quot.lift
    (fun q => Quot.mk RelN ⟨(fun x => ψh (q.1.1 (φg x)), q.1.2),
      htoNorm_iso q.1.1 q.1.2 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2.1 q.2.2.2.2.2⟩)
    (fun q₁ q₂ hq => Quot.sound ⟨htoNorm_congr q₁.1.1 q₂.1.1 hq.1, hq.2⟩)
  let eQuot : Quot RelN ≃ Quot RelG :=
    { toFun := qToGen
      invFun := qToNorm
      left_inv := fun x => by
        refine Quot.inductionOn x (fun q => ?_)
        apply Quot.sound
        exact ⟨htoNorm_toGen q.1.1 q.2.1 q.2.2.1, rfl⟩
      right_inv := fun x => by
        refine Quot.inductionOn x (fun q => ?_)
        apply Quot.sound
        exact ⟨htoGen_toNorm q.1.1 q.2.1 q.2.2.1 q.2.2.2.1, rfl⟩ }
  refine ⟨eSrc.trans (eN.trans eQuot), fun q => ?_⟩
  let qN : PhysN := ⟨(fun x => ψh (q.1.1 (φg x)), q.1.2),
    htoNorm_iso q.1.1 q.1.2 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2.1 q.2.2.2.2.2⟩
  have h1 : ((eSrc.trans (eN.trans eQuot)).symm (Quot.mk RelG q)).1 =
      (eSrc.symm (eN.symm (eQuot.symm (Quot.mk RelG q)))).1 := by
    rw [Equiv.symm_trans_apply, Equiv.symm_trans_apply]
  have h2 : (eSrc.symm (eN.symm (eQuot.symm (Quot.mk RelG q)))).1 =
      (eN.symm (eQuot.symm (Quot.mk RelG q))).1 := heSrc _
  have h3 : eQuot.symm (Quot.mk RelG q) = Quot.mk RelN qN := rfl
  have h4 : (eN.symm (Quot.mk RelN qN)).1 = (qN.1.1 0, qN.1.2) := heN qN
  have h5 : (qN.1.1 0, qN.1.2) = (ψh (q.1.1 0), q.1.2) := by
    dsimp only [qN]
    rw [hφg0]
  exact h1.trans (h2.trans ((congrArg (fun x => (eN.symm x).1) h3).trans (h4.trans h5)))

private theorem br_general_hom_bijection
    (hPA1 : T_8_3_physical_isometry_hom_v1)
    (hExNorm : T_4_1_exists_normal_isometric)
    (hRadEx : T_4_1_radial_frame_exists)
    (hRecInv : T_4_1_record_fixed_mark_invariant)
    (Λ : ℂ) (g h : MetricField)
    (hg : IsMarkedEinsteinGerm Λ g) (hh : IsMarkedEinsteinGerm Λ h)
    (hN : MetricField) (ρh : ℝ) (Eh : Point → Matrix Index Index ℂ) (φh ψh : Point → Point)
    (hhN : IsMarkedNormalEinsteinOn Λ hN ρh) (hEh : IsRadialFrameOn hN ρh Eh)
    (hφh0 : φh 0 = 0)
    (hψh_an : AnalyticAt ℂ ψh 0) (hψh0 : ψh 0 = 0)
    (hDψh : HasFDerivAt ψh (ContinuousLinearMap.id ℂ Point) 0)
    (hball_h : ∀ x ∈ Metric.ball (0 : Point) ρh,
      AnalyticAt ℂ φh x ∧ AnalyticAt ℂ ψh (φh x) ∧ ψh (φh x) = x ∧
      ActualNonlinearMetricPullback.pullback φh h =ᶠ[𝓝 x] hN ∧
      ActualNonlinearMetricPullback.pullback ψh hN =ᶠ[𝓝 (φh x)] h) :
    (∀ p : Point × FullSpinGroup.Spin,
      p.1 ∈ Metric.ball (0 : Point) ρh →
      IsSourceArrow Λ (germRecordPair Λ h) p.1 p.2 (germRecordPair Λ g) →
      ∃ F : Point → Point,
        (AnalyticAt ℂ F 0 ∧
          ψh (F 0) ∈ Metric.ball (0 : Point) ρh ∧
          φh (ψh (F 0)) = F 0 ∧
          HasFDerivAt F
            (Matrix.toLin' ((ActualNonlinearMetricPullback.jacobian φh (ψh (F 0)) * Eh (ψh (F 0))) *
              FullSpinGroup.vectorMatrix p.2)).toContinuousLinearMap 0 ∧
          ActualNonlinearMetricPullback.pullback F h =ᶠ[𝓝 (0 : Point)] g) ∧
        F 0 = φh p.1 ∧
        ∀ F' : Point → Point,
          AnalyticAt ℂ F' 0 →
          ψh (F' 0) ∈ Metric.ball (0 : Point) ρh →
          φh (ψh (F' 0)) = F' 0 →
          HasFDerivAt F'
            (Matrix.toLin' ((ActualNonlinearMetricPullback.jacobian φh (ψh (F' 0)) * Eh (ψh (F' 0))) *
              FullSpinGroup.vectorMatrix p.2)).toContinuousLinearMap 0 →
          ActualNonlinearMetricPullback.pullback F' h =ᶠ[𝓝 (0 : Point)] g →
          F' 0 = φh p.1 →
          PhysicalSpinArrowGermEq (F', p.2) (F, p.2)) ∧
    (∀ (F : Point → Point) (A : FullSpinGroup.Spin),
      AnalyticAt ℂ F 0 →
      ψh (F 0) ∈ Metric.ball (0 : Point) ρh →
      φh (ψh (F 0)) = F 0 →
      HasFDerivAt F
        (Matrix.toLin' ((ActualNonlinearMetricPullback.jacobian φh (ψh (F 0)) * Eh (ψh (F 0))) *
          FullSpinGroup.vectorMatrix A)).toContinuousLinearMap 0 →
      ActualNonlinearMetricPullback.pullback F h =ᶠ[𝓝 (0 : Point)] g →
      ∃! p : Point × FullSpinGroup.Spin,
        p.1 ∈ Metric.ball (0 : Point) ρh ∧
        IsSourceArrow Λ (germRecordPair Λ h) p.1 p.2 (germRecordPair Λ g) ∧
        F 0 = φh p.1 ∧ p.2 = A) ∧
    (∃ e :
      {p : Point × FullSpinGroup.Spin //
        p.1 ∈ Metric.ball (0 : Point) ρh ∧
        IsSourceArrow Λ (germRecordPair Λ h) p.1 p.2 (germRecordPair Λ g)} ≃
      Quot (fun q₁ q₂ : {q : (Point → Point) × FullSpinGroup.Spin //
          AnalyticAt ℂ q.1 0 ∧
          ψh (q.1 0) ∈ Metric.ball (0 : Point) ρh ∧
          φh (ψh (q.1 0)) = q.1 0 ∧
          HasFDerivAt q.1
            (Matrix.toLin' ((ActualNonlinearMetricPullback.jacobian φh (ψh (q.1 0)) *
              Eh (ψh (q.1 0))) * FullSpinGroup.vectorMatrix q.2)).toContinuousLinearMap 0 ∧
          ActualNonlinearMetricPullback.pullback q.1 h =ᶠ[𝓝 (0 : Point)] g} =>
        PhysicalSpinArrowGermEq q₁.1 q₂.1),
      ∀ q, (e.symm (Quot.mk _ q)).1 = (ψh (q.1.1 0), q.1.2)) := by
  obtain ⟨gN, ρg, _, φg, ψg, hgN, _, hφg_an, hφg0, hDφg, hψg_an, hψg0, hDψg,
    hψgφg_id, hφgψg_id, hball_g, _, _⟩ :=
    br_normal_chart_exists hPA1 hExNorm hRadEx Λ g hg
  have hpull_φg0 : ActualNonlinearMetricPullback.pullback φg g =ᶠ[𝓝 (0 : Point)] gN :=
    (hball_g 0 (Metric.mem_ball_self hgN.1)).2.2.2.1
  have hpull_ψg0 : ActualNonlinearMetricPullback.pullback ψg gN =ᶠ[𝓝 (0 : Point)] g := by
    have h0 := (hball_g 0 (Metric.mem_ball_self hgN.1)).2.2.2.2
    rwa [hφg0] at h0
  have hg_fmi : FixedMarkIsometric g gN := ⟨ψg, hψg_an, hψg0, hDψg, hpull_ψg0⟩
  have hh_fmi : FixedMarkIsometric h hN :=
    ⟨ψh, hψh_an, hψh0, hDψh, (hball_h 0 (Metric.mem_ball_self hhN.1)).2.2.2.2 |> fun h0 => by
      rwa [hφh0] at h0⟩
  have hrec_g : germRecordPair Λ g = germRecordPair Λ gN :=
    br_germRecordPair_fixedMark_eq hRecInv Λ g gN hg (br_markedGerm_of_normal hgN) hg_fmi
  have hrec_h : germRecordPair Λ h = germRecordPair Λ hN :=
    br_germRecordPair_fixedMark_eq hRecInv Λ h hN hh (br_markedGerm_of_normal hhN) hh_fmi
  have htoGen_iso := br_chart_toGen_iso g h gN hN ρh Eh φh ψh ψg hψg_an hψg0 hDψg hpull_ψg0 hball_h
  have htoNorm_iso := br_chart_toNorm_iso g h gN hN ρh Eh φh ψh φg hφg_an hφg0 hDφg hpull_φg0 hball_h
  obtain ⟨htoNorm_toGen, htoGen_toNorm, htoGen_congr, htoNorm_congr⟩ :=
    br_chart_roundtrip h hN ρh φh ψh φg ψg hφg_an hφg0 hψg_an hψg0 hψgφg_id hφgψg_id hball_h
  have hhomN := hPA1.2.2.2.2.1 Λ gN hN ρg ρh Eh hgN hhN hEh
  refine ⟨?_, ?_, ?_⟩
  · -- (2a) Forward ∃!
    intro p hp1 hp2
    rw [hrec_h, hrec_g] at hp2
    obtain ⟨F_N, hFN_iso, hFN0, hFN_uniq⟩ := hhomN.1 p hp1 hp2
    refine ⟨fun y => φh (F_N (ψg y)), htoGen_iso F_N p.2 hFN_iso, ?_, ?_⟩
    · dsimp only; rw [hψg0, hFN0]
    · intro F' hF'_an hF'a hF'φ hDF' hpull' hF'0
      have hN' := htoNorm_iso F' p.2 hF'_an hF'a hF'φ hDF' hpull'
      have hN'0 : ψh (F' (φg 0)) = p.1 := by
        rw [hφg0, hF'0, (hball_h p.1 hp1).2.2.1]
      have heqN := hFN_uniq (fun x => ψh (F' (φg x))) hN' hN'0
      refine ⟨?_, rfl⟩
      exact (htoGen_toNorm F' hF'_an hF'a hF'φ).symm.trans
        (htoGen_congr (fun x => ψh (F' (φg x))) F_N heqN.1)
  · -- (2b) Backward ∃!
    intro F A hF_an hFa hFφ hDF hpull
    have hN_iso := htoNorm_iso F A hF_an hFa hFφ hDF hpull
    have hArrN : IsSourceArrow Λ (germRecordPair Λ hN) (ψh (F (φg 0))) A (germRecordPair Λ gN) :=
      ((hPA1.2.2.2.1 Λ gN hN ρg ρh Eh hgN hhN hEh).1 (fun x => ψh (F (φg x))) A hN_iso).2
    rw [hφg0, ← hrec_h, ← hrec_g] at hArrN
    refine ⟨(ψh (F 0), A), ⟨hFa, hArrN, hFφ.symm, rfl⟩, ?_⟩
    rintro ⟨a', A'⟩ ⟨ha', _, hF0', rfl⟩
    apply Prod.ext
    · rw [hF0', (hball_h a' ha').2.2.1]
    · rfl
  · -- (2c) Canonical Equiv via eSrc.trans (eN.trans eQuot)
    obtain ⟨eN, heN⟩ := hhomN.2.2
    exact br_general_hom_equiv Λ g h gN hN ρh Eh φh ψh φg ψg hφg0 hrec_g hrec_h
      htoGen_iso htoNorm_iso htoNorm_toGen htoGen_toNorm htoGen_congr htoNorm_congr eN heN

private theorem br_general_central
    (hSP1 : T_8_3_spin_transport_and_lift_v1)
    (hSP2 : T_8_3_record_flow_readout_v1)
    (Λ : ℂ) (h : MetricField)
    (hN : MetricField) (ρh : ℝ) (Eh : Point → Matrix Index Index ℂ) (φh ψh : Point → Point)
    (hhN : IsMarkedNormalEinsteinOn Λ hN ρh) (hEh : IsRadialFrameOn hN ρh Eh)
    (hφh0 : φh 0 = 0) (hDφh : HasFDerivAt φh (ContinuousLinearMap.id ℂ Point) 0)
    (hψh0 : ψh 0 = 0) :
    (AnalyticAt ℂ (id : Point → Point) 0 ∧
      ψh (id 0) ∈ Metric.ball (0 : Point) ρh ∧
      φh (ψh (id 0)) = id 0 ∧
      HasFDerivAt (id : Point → Point)
        (Matrix.toLin' ((ActualNonlinearMetricPullback.jacobian φh (ψh (id 0)) *
          Eh (ψh (id 0))) * FullSpinGroup.vectorMatrix 1)).toContinuousLinearMap 0 ∧
      ActualNonlinearMetricPullback.pullback id h =ᶠ[𝓝 (0 : Point)] h) ∧
    (AnalyticAt ℂ (id : Point → Point) 0 ∧
      ψh (id 0) ∈ Metric.ball (0 : Point) ρh ∧
      φh (ψh (id 0)) = id 0 ∧
      HasFDerivAt (id : Point → Point)
        (Matrix.toLin' ((ActualNonlinearMetricPullback.jacobian φh (ψh (id 0)) *
          Eh (ψh (id 0))) * FullSpinGroup.vectorMatrix FullSpinGroup.central)).toContinuousLinearMap 0 ∧
      ActualNonlinearMetricPullback.pullback id h =ᶠ[𝓝 (0 : Point)] h) ∧
    IsSourceArrow Λ (germRecordPair Λ h) 0 FullSpinGroup.central (germRecordPair Λ h) ∧
    ¬ PhysicalSpinArrowGermEq (id, FullSpinGroup.central) (id, 1) := by
  have hid_pull : ActualNonlinearMetricPullback.pullback id h =ᶠ[𝓝 (0 : Point)] h :=
    OriginalAnalyticFormalRealization.pullback_eventually_eq_of_id id h
      (Eventually.of_forall fun _ => rfl)
  have hE0 : ActualNonlinearMetricPullback.jacobian φh (ψh (id 0)) * Eh (ψh (id 0)) = 1 := by
    rw [id_eq, hψh0, br_jacobian_id_at φh 0 hDφh, hEh.1, Matrix.mul_one]
  have hmem : ψh (id 0) ∈ Metric.ball (0 : Point) ρh := by
    rw [id_eq, hψh0]; exact Metric.mem_ball_self hhN.1
  have hφψ0 : φh (ψh (id 0)) = id 0 := by rw [id_eq, hψh0, hφh0]
  have hD1 : HasFDerivAt (id : Point → Point)
      (Matrix.toLin' ((ActualNonlinearMetricPullback.jacobian φh (ψh (id 0)) *
        Eh (ψh (id 0))) * FullSpinGroup.vectorMatrix 1)).toContinuousLinearMap 0 := by
    rw [hE0, FullSpinGroup.vectorMatrix_one, Matrix.mul_one, br_toCLM_one]
    exact hasFDerivAt_id (0 : Point)
  have hDc : HasFDerivAt (id : Point → Point)
      (Matrix.toLin' ((ActualNonlinearMetricPullback.jacobian φh (ψh (id 0)) *
        Eh (ψh (id 0))) * FullSpinGroup.vectorMatrix FullSpinGroup.central)).toContinuousLinearMap 0 := by
    rw [hE0, hSP1.2.2.2.2.2.2.2.1, Matrix.mul_one, br_toCLM_one]
    exact hasFDerivAt_id (0 : Point)
  exact ⟨⟨analyticAt_id, hmem, hφψ0, hD1, hid_pull⟩,
    ⟨analyticAt_id, hmem, hφψ0, hDc, hid_pull⟩,
    (hSP2.2.2.2.1 Λ (germRecordPair Λ h)).2,
    fun heq => hSP1.2.2.2.2.2.2.1 heq.2⟩

/-! ### Part 3: Unconditional small-ball metric inverse (M1) -/

private theorem br_small_ball_unconditional_inverse
    (hSP1 : T_8_3_spin_transport_and_lift_v1)
    (hPA1 : T_8_3_physical_isometry_hom_v1)
    (hPA2 : T_8_3_physical_arrow_groupoid_v1)
    (Λ : ℂ) (h : MetricField) (ρh : ℝ) (Eh : Point → Matrix Index Index ℂ)
    (A : FullSpinGroup.Spin)
    (hh : IsMarkedNormalEinsteinOn Λ h ρh) (hEh : IsRadialFrameOn h ρh Eh) :
    ∃ δ > 0, δ ≤ ρh ∧
      (∀ a ∈ Metric.ball (0 : Point) δ,
        ∃ Ξ_a Ψ_a : Point → Point,
          IsPhysicalExpMap h ρh Eh a A Ξ_a ∧
          AnalyticAt ℂ Ψ_a 0 ∧
          Ψ_a 0 = (inverseInstruction a A).1 ∧
          (fun y => Ξ_a (Ψ_a y)) =ᶠ[𝓝 (0 : Point)] id ∧
          (fun x => Ψ_a (Ξ_a x)) =ᶠ[𝓝 (0 : Point)] id ∧
          ActualNonlinearMetricPullback.pullback Ψ_a
            (ActualNonlinearMetricPullback.pullback Ξ_a h) =ᶠ[𝓝 (0 : Point)] h) ∧
      (∀ (g : MetricField) (ρg : ℝ) (Eg : Point → Matrix Index Index ℂ) (Ξ : Point → Point),
        IsMarkedNormalEinsteinOn Λ g ρg →
        IsRadialFrameOn g ρg Eg →
        IsPhysicalSpinIsometry g h ρh Eh Ξ A →
        Ξ 0 ∈ Metric.ball (0 : Point) δ →
        (inverseInstruction (Ξ 0) A).1 ∈ Metric.ball (0 : Point) ρg →
        ∃ Ξ₀ Ψ : Point → Point,
          PhysicalSpinArrowGermEq (Ξ, A) (Ξ₀, A) ∧
          IsPhysicalSpinIsometry g h ρh Eh Ξ₀ A ∧
          IsPhysicalExpMap h ρh Eh (Ξ 0) A Ξ₀ ∧
          IsPhysicalSpinIsometry h g ρg Eg Ψ A⁻¹ ∧
          IsPhysicalExpMap g ρg Eg (inverseInstruction (Ξ 0) A).1 A⁻¹ Ψ ∧
          Ψ 0 = (inverseInstruction (Ξ 0) A).1 ∧
          (fun y => Ξ₀ (Ψ y)) =ᶠ[𝓝 (0 : Point)] id ∧
          (fun x => Ψ (Ξ₀ x)) =ᶠ[𝓝 (0 : Point)] id ∧
          (fun x => Ψ (Ξ x)) =ᶠ[𝓝 (0 : Point)] id ∧
          (AnalyticOnNhd ℂ Ξ (Metric.ball (0 : Point) ρg) →
            (fun y => Ξ (Ψ y)) =ᶠ[𝓝 (0 : Point)] id ∧
            (fun x => Ψ (Ξ x)) =ᶠ[𝓝 (0 : Point)] id)) := by
  -- Step 1: Jointly analytic double-shift map hMap around (0, 0) on h
  obtain ⟨δ_h, hMap, _, hδh_pos, hδh_sub, hhMap_an, _, _, hDS_h⟩ :=
    (hSP1.2.2.2.2.2.1 Λ h ρh Eh hh hEh).2 0 (Metric.mem_ball_self hh.1)
  have hhMap_zero_right (a : Point) (ha : a ∈ Metric.ball (0 : Point) δ_h) :
      hMap (a, 0) = a := by
    have h1 := hDS_h a ha 0 (Metric.mem_ball_self hδh_pos)
    have h2 := (hSP1.2.2.2.2.1 Λ h ρh Eh a hh hEh (hδh_sub ha)).2.2.2.2.2.2.2
    exact ((hSP1.2.2.2.2.2.1 Λ h ρh Eh hh hEh).1 a 0 _ _ _ _ h1 h2).1
  have hhMap_zero_left (c : Point) (hc : c ∈ Metric.ball (0 : Point) δ_h) :
      hMap (0, c) = c := by
    have h1 := hDS_h 0 (Metric.mem_ball_self hδh_pos) c hc
    have h2 := (hSP1.2.2.2.2.1 Λ h ρh Eh c hh hEh (hδh_sub hc)).2.2.2.1
    exact ((hSP1.2.2.2.2.2.1 Λ h ρh Eh hh hEh).1 0 c _ _ _ _ h1 h2).1
  -- Step 2: Analytic diffeomorphism Φ (a, v) = (a, hMap (a, vectorAction A v)) at (0, 0)
  let LA : Point →L[ℂ] Point := (Matrix.toLin' (FullSpinGroup.vectorMatrix A)).toContinuousLinearMap
  let f : Point × Point → Point := fun p => hMap (p.1, FullSpinGroup.vectorAction A p.2)
  let Φ : Point × Point → Point × Point := fun p => (p.1, f p)
  have hf_an : AnalyticAt ℂ f ((0 : Point), (0 : Point)) := by
    have harg : AnalyticAt ℂ (fun p : Point × Point => (p.1, FullSpinGroup.vectorAction A p.2))
        ((0 : Point), (0 : Point)) :=
      analyticAt_fst.prod (AnalyticAt.comp (g := LA) (f := Prod.snd) (x := ((0 : Point), (0 : Point)))
        (LA.analyticAt (0 : Point)) analyticAt_snd)
    have hdom : ((0 : Point), (0 : Point)) ∈ Metric.ball (0 : Point) δ_h ×ˢ Metric.ball (0 : Point) δ_h :=
      ⟨Metric.mem_ball_self hδh_pos, Metric.mem_ball_self hδh_pos⟩
    exact AnalyticAt.comp_of_eq (g := hMap) (f := fun p : Point × Point => (p.1, FullSpinGroup.vectorAction A p.2))
      (hhMap_an _ hdom) harg (by simp only [br_vectorAction_zero])
  have hΦ_an : AnalyticAt ℂ Φ ((0 : Point), (0 : Point)) := analyticAt_fst.prod hf_an
  have hΦ0 : Φ ((0 : Point), (0 : Point)) = ((0 : Point), (0 : Point)) := by
    apply Prod.ext
    · rfl
    · change hMap (0, FullSpinGroup.vectorAction A 0) = 0
      rw [br_vectorAction_zero]
      exact hhMap_zero_right 0 (Metric.mem_ball_self hδh_pos)
  let L_lin : (Point × Point) →ₗ[ℂ] (Point × Point) :=
    { toFun := fun p => (p.1, p.1 + FullSpinGroup.vectorAction A p.2)
      map_add' := fun p q => Prod.ext rfl (by
        change (p.1 + q.1) + FullSpinGroup.vectorAction A (p.2 + q.2) =
          (p.1 + FullSpinGroup.vectorAction A p.2) + (q.1 + FullSpinGroup.vectorAction A q.2)
        rw [map_add]
        abel)
      map_smul' := fun c p => Prod.ext rfl (by
        change c • p.1 + FullSpinGroup.vectorAction A (c • p.2) =
          c • (p.1 + FullSpinGroup.vectorAction A p.2)
        rw [map_smul, smul_add]) }
  let L_inv : (Point × Point) →ₗ[ℂ] (Point × Point) :=
    { toFun := fun p => (p.1, FullSpinGroup.vectorAction A⁻¹ (p.2 - p.1))
      map_add' := fun p q => Prod.ext rfl (by
        change FullSpinGroup.vectorAction A⁻¹ ((p.2 + q.2) - (p.1 + q.1)) =
          FullSpinGroup.vectorAction A⁻¹ (p.2 - p.1) + FullSpinGroup.vectorAction A⁻¹ (q.2 - q.1)
        have hsub : (p.2 + q.2) - (p.1 + q.1) = (p.2 - p.1) + (q.2 - q.1) := by abel
        rw [hsub, map_add])
      map_smul' := fun c p => Prod.ext rfl (by
        change FullSpinGroup.vectorAction A⁻¹ (c • p.2 - c • p.1) =
          c • FullSpinGroup.vectorAction A⁻¹ (p.2 - p.1)
        rw [← smul_sub, map_smul]) }
  let L_equiv : (Point × Point) ≃L[ℂ] (Point × Point) :=
    (LinearEquiv.ofLinearMap L_lin L_inv
      (LinearMap.ext fun p => Prod.ext rfl (by
        change p.1 + FullSpinGroup.vectorAction A (FullSpinGroup.vectorAction A⁻¹ (p.2 - p.1)) = p.2
        rw [← br_vectorAction_mul, mul_inv_cancel, br_vectorAction_one]
        abel))
      (LinearMap.ext fun p => Prod.ext rfl (by
        change FullSpinGroup.vectorAction A⁻¹ ((p.1 + FullSpinGroup.vectorAction A p.2) - p.1) = p.2
        rw [add_sub_cancel_left, ← br_vectorAction_mul, inv_mul_cancel, br_vectorAction_one]))).toContinuousLinearEquiv
  have hDΦ : HasFDerivAt Φ (L_equiv : (Point × Point) →L[ℂ] (Point × Point)) ((0 : Point), (0 : Point)) := by
    let Lf := fderiv ℂ f ((0 : Point), (0 : Point))
    have hLf_a (da : Point) : Lf (da, 0) = da := by
      have hseed : HasFDerivAt (fun a : Point => (a, (0 : Point)))
          ((ContinuousLinearMap.id ℂ Point).prod (0 : Point →L[ℂ] Point)) 0 :=
        (hasFDerivAt_id (0 : Point)).prodMk (hasFDerivAt_const (0 : Point) (0 : Point))
      have hd := HasFDerivAt.comp (0 : Point) (g := f) (f := fun a : Point => (a, (0 : Point)))
        hf_an.differentiableAt.hasFDerivAt hseed
      have hfeq : (fun a : Point => f (a, (0 : Point))) =ᶠ[𝓝 (0 : Point)] id := by
        filter_upwards [Metric.ball_mem_nhds (0 : Point) hδh_pos] with a ha
        change hMap (a, FullSpinGroup.vectorAction A 0) = a
        rw [br_vectorAction_zero]
        exact hhMap_zero_right a ha
      have heq := (hd.fderiv.symm.trans (Filter.EventuallyEq.fderiv_eq hfeq)).trans fderiv_id
      exact congrArg (fun M : Point →L[ℂ] Point => M da) heq
    have hLf_v (dv : Point) : Lf (0, dv) = FullSpinGroup.vectorAction A dv := by
      have hseed : HasFDerivAt (fun v : Point => ((0 : Point), v))
          ((0 : Point →L[ℂ] Point).prod (ContinuousLinearMap.id ℂ Point)) 0 :=
        (hasFDerivAt_const (0 : Point) (0 : Point)).prodMk (hasFDerivAt_id (0 : Point))
      have hd := HasFDerivAt.comp (0 : Point) (g := f) (f := fun v : Point => ((0 : Point), v))
        hf_an.differentiableAt.hasFDerivAt hseed
      have hA_ev : ∀ᶠ v in 𝓝 (0 : Point), FullSpinGroup.vectorAction A v ∈ Metric.ball (0 : Point) δ_h := by
        have ht := (br_vectorAction_continuous A).continuousAt (x := (0 : Point)) |>.tendsto
        rw [br_vectorAction_zero] at ht
        exact ht.eventually (Metric.ball_mem_nhds (0 : Point) hδh_pos)
      have hfeq : (fun v : Point => f ((0 : Point), v)) =ᶠ[𝓝 (0 : Point)] (fun v => LA v) := by
        filter_upwards [hA_ev] with v hv
        exact hhMap_zero_left (FullSpinGroup.vectorAction A v) hv
      have heq := (hd.fderiv.symm.trans (Filter.EventuallyEq.fderiv_eq hfeq)).trans LA.hasFDerivAt.fderiv
      exact congrArg (fun M : Point →L[ℂ] Point => M dv) heq
    have hd := hasFDerivAt_fst.prodMk hf_an.differentiableAt.hasFDerivAt
    apply hd.congr_fderiv
    apply ContinuousLinearMap.ext; intro dy
    apply Prod.ext
    · rfl
    · have hdecomp : dy = (dy.1, (0 : Point)) + ((0 : Point), dy.2) := by
        apply Prod.ext <;> simp only [Prod.fst_add, Prod.snd_add, add_zero, zero_add]
      change Lf dy = dy.1 + FullSpinGroup.vectorAction A dy.2
      calc Lf dy = Lf ((dy.1, 0) + (0, dy.2)) := congrArg Lf hdecomp
        _ = Lf (dy.1, 0) + Lf (0, dy.2) := Lf.map_add _ _
        _ = dy.1 + FullSpinGroup.vectorAction A dy.2 := by rw [hLf_a, hLf_v]
  have hstrict : HasStrictFDerivAt Φ (L_equiv : (Point × Point) →L[ℂ] (Point × Point)) ((0 : Point), (0 : Point)) := by
    rw [← hDΦ.fderiv]
    exact hΦ_an.hasStrictFDerivAt
  -- Step 3: Local analytic inverse e.symm of Φ on uniform balls around (0, 0)
  let e := hstrict.toOpenPartialHomeomorph Φ
  have he0_src : ((0 : Point), (0 : Point)) ∈ e.source := hstrict.mem_toOpenPartialHomeomorph_source
  have he0_tgt : ((0 : Point), (0 : Point)) ∈ e.target := by
    have h := e.map_source he0_src
    change Φ (0, 0) ∈ e.target at h
    rwa [hΦ0] at h
  have he_symm_an : AnalyticAt ℂ e.symm ((0 : Point), (0 : Point)) := by
    have hi := e.analyticAt_symm' he0_src hΦ_an hDΦ.fderiv
    change AnalyticAt ℂ e.symm (Φ (0, 0)) at hi
    rwa [hΦ0] at hi
  have hA_small : ∀ᶠ p : Point × Point in 𝓝 ((0 : Point), (0 : Point)),
      p.1 ∈ Metric.ball (0 : Point) δ_h ∧
      FullSpinGroup.vectorAction A p.2 ∈ Metric.ball (0 : Point) δ_h ∧
      p ∈ e.source := by
    have h2 : ∀ᶠ p : Point × Point in 𝓝 ((0 : Point), (0 : Point)),
        FullSpinGroup.vectorAction A p.2 ∈ Metric.ball (0 : Point) δ_h := by
      have hc : ContinuousAt (fun p : Point × Point => FullSpinGroup.vectorAction A p.2) (0, 0) :=
        ContinuousAt.comp (g := FullSpinGroup.vectorAction A) (f := Prod.snd) (x := ((0 : Point), (0 : Point)))
          (br_vectorAction_continuous A).continuousAt continuous_snd.continuousAt
      have ht := hc.tendsto
      rw [br_vectorAction_zero] at ht
      exact ht.eventually (Metric.ball_mem_nhds (0 : Point) hδh_pos)
    have h1 : ∀ᶠ p : Point × Point in 𝓝 ((0 : Point), (0 : Point)),
        p.1 ∈ Metric.ball (0 : Point) δ_h :=
      continuous_fst.continuousAt.tendsto.eventually (Metric.ball_mem_nhds (0 : Point) hδh_pos)
    filter_upwards [h1, h2, e.open_source.mem_nhds he0_src] with p hp1 hp2 hp3
    exact ⟨hp1, hp2, hp3⟩
  obtain ⟨r_s, hrs_pos, hrs⟩ := Metric.eventually_nhds_iff.mp hA_small
  have htgt_good : ∀ᶠ q : Point × Point in 𝓝 ((0 : Point), (0 : Point)),
      q ∈ e.target ∧ AnalyticAt ℂ e.symm q := by
    filter_upwards [e.open_target.mem_nhds he0_tgt, he_symm_an.eventually_analyticAt] with q hq1 hq2
    exact ⟨hq1, hq2⟩
  obtain ⟨r_t, hrt_pos, hrt⟩ := Metric.eventually_nhds_iff.mp htgt_good
  -- Choose uniform δ > 0 depending only on (h, ρh, Eh, A)
  have hAinv_small : ∀ᶠ a in 𝓝 (0 : Point),
      -(FullSpinGroup.vectorAction A⁻¹ a) ∈ Metric.ball (0 : Point) r_s := by
    have hc : Continuous (fun a : Point => -(FullSpinGroup.vectorAction A⁻¹ a)) :=
      (br_vectorAction_continuous A⁻¹).neg
    have ht := hc.continuousAt (x := (0 : Point)) |>.tendsto
    rw [br_vectorAction_zero, neg_zero] at ht
    exact ht.eventually (Metric.ball_mem_nhds (0 : Point) hrs_pos)
  obtain ⟨δ_inv, hδinv_pos, hδinv⟩ := Metric.eventually_nhds_iff.mp hAinv_small
  let δ : ℝ := min ρh (min δ_h (min r_s (min r_t δ_inv)))
  have hδ_pos : 0 < δ := lt_min hh.1 (lt_min hδh_pos (lt_min hrs_pos (lt_min hrt_pos hδinv_pos)))
  have hδ_le_ρh : δ ≤ ρh := min_le_left _ _
  have hδ_le_δh : δ ≤ δ_h := (min_le_right _ _).trans (min_le_left _ _)
  have hδ_le_rs : δ ≤ r_s := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hδ_le_rt : δ ≤ r_t := (min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_left _ _)))
  have hδ_le_dinv : δ ≤ δ_inv := (min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_right _ _)))
  -- Canonical biholomorphic inverse pair (Ξ_fn a, Ψ_fn a) for any a ∈ ball 0 δ
  let Ξ_fn : Point → Point → Point := fun a v => hMap (a, FullSpinGroup.vectorAction A v)
  let Ψ_fn : Point → Point → Point := fun a y => (e.symm (a, y)).2
  have hpair_prop (a : Point) (ha_δ : a ∈ Metric.ball (0 : Point) δ) :
      a ∈ Metric.ball (0 : Point) ρh ∧
      AnalyticOnNhd ℂ (Ξ_fn a) (Metric.ball (0 : Point) r_s) ∧
      (∀ v ∈ Metric.ball (0 : Point) r_s, Ξ_fn a v ∈ Metric.ball (0 : Point) ρh) ∧
      IsPhysicalExpMap h ρh Eh a A (Ξ_fn a) ∧
      AnalyticAt ℂ (Ψ_fn a) 0 ∧
      Ψ_fn a 0 = (inverseInstruction a A).1 ∧
      (fun y => Ξ_fn a (Ψ_fn a y)) =ᶠ[𝓝 (0 : Point)] id ∧
      (fun x => Ψ_fn a (Ξ_fn a x)) =ᶠ[𝓝 (0 : Point)] id ∧
      (∀ x ∈ Metric.ball (0 : Point) r_s, Ψ_fn a (Ξ_fn a x) = x) := by
    have ha_lt : ‖a‖ < δ := by simpa only [Metric.mem_ball, dist_zero_right] using ha_δ
    have ha_δh : a ∈ Metric.ball (0 : Point) δ_h := by
      rw [Metric.mem_ball, dist_zero_right]; exact ha_lt.trans_le hδ_le_δh
    have ha_ρh : a ∈ Metric.ball (0 : Point) ρh := hδh_sub ha_δh
    have ha_rs : ‖a‖ < r_s := ha_lt.trans_le hδ_le_rs
    have ha_rt : ‖a‖ < r_t := ha_lt.trans_le hδ_le_rt
    have ha_dinv : dist a 0 < δ_inv := by
      rw [dist_zero_right]; exact ha_lt.trans_le hδ_le_dinv
    have hp_rs (v : Point) (hv : v ∈ Metric.ball (0 : Point) r_s) :
        dist (a, v) ((0 : Point), (0 : Point)) < r_s := by
      rw [dist_eq_norm]
      change max ‖a - 0‖ ‖v - 0‖ < r_s
      rw [sub_zero, sub_zero]
      exact max_lt ha_rs (by simpa only [Metric.mem_ball, dist_zero_right] using hv)
    have hΞ_an_on : AnalyticOnNhd ℂ (Ξ_fn a) (Metric.ball (0 : Point) r_s) := by
      intro v hv
      have harg : AnalyticAt ℂ (fun w : Point => (a, FullSpinGroup.vectorAction A w)) v :=
        analyticAt_const.prod (LA.analyticAt v)
      have hmem : (a, FullSpinGroup.vectorAction A v) ∈
          Metric.ball (0 : Point) δ_h ×ˢ Metric.ball (0 : Point) δ_h :=
        ⟨ha_δh, (hrs (hp_rs v hv)).2.1⟩
      exact AnalyticAt.comp (g := hMap) (f := fun w : Point => (a, FullSpinGroup.vectorAction A w))
        (x := v) (hhMap_an _ hmem) harg
    have hΞ_ball (v : Point) (hv : v ∈ Metric.ball (0 : Point) r_s) :
        Ξ_fn a v ∈ Metric.ball (0 : Point) ρh := by
      have hds := hDS_h a ha_δh (FullSpinGroup.vectorAction A v) (hrs (hp_rs v hv)).2.1
      rcases hds with ⟨_, γ, _, _, hgeo, _, hend, _⟩
      change hMap (a, FullSpinGroup.vectorAction A v) ∈ Metric.ball (0 : Point) ρh
      rw [hend]
      exact (hgeo.2.2 1 ⟨zero_le_one, le_rfl⟩).1
    have hΞ_exp : IsPhysicalExpMap h ρh Eh a A (Ξ_fn a) := by
      obtain ⟨Ξ₀, _, hΞ₀_exp, _, _, _, _, _⟩ := (hPA1.1 Λ h ρh Eh hh hEh a ha_ρh A).1
      have hgerm : Ξ_fn a =ᶠ[𝓝 (0 : Point)] Ξ₀ := by
        filter_upwards [Metric.ball_mem_nhds (0 : Point) hrs_pos, hΞ₀_exp.2.2.2] with v hv hv0
        have hds := hDS_h a ha_δh (FullSpinGroup.vectorAction A v) (hrs (hp_rs v hv)).2.1
        rcases hds with ⟨_, γ₁, vel₁, _, hgeo₁, _, hend₁, _⟩
        rcases hv0 with ⟨γ₂, vel₂, hgeo₂, hend₂⟩
        have hveq : (Eh a * FullSpinGroup.vectorMatrix A).mulVec v =
            (Eh a).mulVec (FullSpinGroup.vectorAction A v) :=
          (Matrix.mulVec_mulVec v (Eh a) (FullSpinGroup.vectorMatrix A)).symm
        rw [hveq] at hgeo₂
        have hu := hSP1.2.2.2.1 Λ h ρh a ((Eh a).mulVec (FullSpinGroup.vectorAction A v))
          γ₁ vel₁ γ₂ vel₂ hh hgeo₁ hgeo₂ 1 ⟨zero_le_one, le_rfl⟩
        change hMap (a, FullSpinGroup.vectorAction A v) = Ξ₀ v
        rw [hend₁, hend₂, hu.1]
      refine ⟨hΞ_an_on 0 (Metric.mem_ball_self hrs_pos),
        hhMap_zero_right a ha_δh |> fun h0 => by
          change hMap (a, FullSpinGroup.vectorAction A 0) = a
          rw [br_vectorAction_zero]; exact h0,
        ?_, ?_⟩
      · exact hΞ₀_exp.2.2.1.congr_of_eventuallyEq hgerm
      · filter_upwards [Metric.ball_mem_nhds (0 : Point) hrs_pos] with v hv
        have hds := hDS_h a ha_δh (FullSpinGroup.vectorAction A v) (hrs (hp_rs v hv)).2.1
        rcases hds with ⟨_, γ, vel, _, hgeo, _, hend, _⟩
        have hveq : (Eh a * FullSpinGroup.vectorMatrix A).mulVec v =
            (Eh a).mulVec (FullSpinGroup.vectorAction A v) :=
          (Matrix.mulVec_mulVec v (Eh a) (FullSpinGroup.vectorMatrix A)).symm
        rw [← hveq] at hgeo
        exact ⟨γ, vel, hgeo, hend⟩
    have hq_rt (y : Point) (hy : y ∈ Metric.ball (0 : Point) r_t) :
        dist (a, y) ((0 : Point), (0 : Point)) < r_t := by
      rw [dist_eq_norm]
      change max ‖a - 0‖ ‖y - 0‖ < r_t
      rw [sub_zero, sub_zero]
      exact max_lt ha_rt (by simpa only [Metric.mem_ball, dist_zero_right] using hy)
    have hΨ_an : AnalyticAt ℂ (Ψ_fn a) 0 := by
      have harg : AnalyticAt ℂ (fun y : Point => (a, y)) 0 := analyticAt_const.prod analyticAt_id
      have hmem := (hrt (hq_rt 0 (Metric.mem_ball_self hrt_pos))).2
      exact analyticAt_snd.comp (AnalyticAt.comp (g := e.symm) (f := fun y : Point => (a, y))
        (x := (0 : Point)) hmem harg)
    have hΨ_left_all (x : Point) (hx : x ∈ Metric.ball (0 : Point) r_s) :
        Ψ_fn a (Ξ_fn a x) = x := by
      have hsrc : (a, x) ∈ e.source := (hrs (hp_rs x hx)).2.2
      have hl := e.left_inv hsrc
      exact congrArg Prod.snd hl
    have hΨ0 : Ψ_fn a 0 = (inverseInstruction a A).1 := by
      let b : Point := (inverseInstruction a A).1
      have hb_rs : b ∈ Metric.ball (0 : Point) r_s := hδinv ha_dinv
      have hΞb : Ξ_fn a b = 0 := by
        have hvec : FullSpinGroup.vectorAction A b = -a := by
          change FullSpinGroup.vectorAction A (-(FullSpinGroup.vectorAction A⁻¹ a)) = -a
          rw [br_vectorAction_neg, ← br_vectorAction_mul, mul_inv_cancel, br_vectorAction_one]
        have h1 := hDS_h a ha_δh (FullSpinGroup.vectorAction A b) (hrs (hp_rs b hb_rs)).2.1
        rw [hvec] at h1
        have h2 := (hSP1.2.2.2.2.1 Λ h ρh Eh a hh hEh ha_ρh).2.2.2.2.2.2.1
        change hMap (a, FullSpinGroup.vectorAction A b) = 0
        rw [hvec]
        exact ((hSP1.2.2.2.2.2.1 Λ h ρh Eh hh hEh).1 a (-a) _ _ _ _ h1 h2).1
      have hl := hΨ_left_all b hb_rs
      rw [hΞb] at hl
      exact hl
    have hΞΨ_id : (fun y => Ξ_fn a (Ψ_fn a y)) =ᶠ[𝓝 (0 : Point)] id := by
      filter_upwards [Metric.ball_mem_nhds (0 : Point) hrt_pos] with y hy
      have htgt : (a, y) ∈ e.target := (hrt (hq_rt y hy)).1
      have hr := e.right_inv htgt
      have h1 : (e.symm (a, y)).1 = a := congrArg Prod.fst hr
      have h2 : hMap ((e.symm (a, y)).1, FullSpinGroup.vectorAction A (e.symm (a, y)).2) = y :=
        congrArg Prod.snd hr
      rw [h1] at h2
      exact h2
    have hΨΞ_id : (fun x => Ψ_fn a (Ξ_fn a x)) =ᶠ[𝓝 (0 : Point)] id := by
      filter_upwards [Metric.ball_mem_nhds (0 : Point) hrs_pos] with x hx
      exact hΨ_left_all x hx
    exact ⟨ha_ρh, hΞ_an_on, hΞ_ball, hΞ_exp, hΨ_an, hΨ0, hΞΨ_id, hΨΞ_id, hΨ_left_all⟩
  refine ⟨δ, hδ_pos, hδ_le_ρh, ?_, ?_⟩
  · -- (3a) Completely unconditional (h, ρh, Eh, A)-only biholomorphic inverse pair
    intro a ha_δ
    obtain ⟨_, hΞ_an_on, _, hΞ_exp, hΨ_an, hΨ0, hΞΨ_id, hΨΞ_id, _⟩ := hpair_prop a ha_δ
    have ha_lt : ‖a‖ < δ := by simpa only [Metric.mem_ball, dist_zero_right] using ha_δ
    have ha_dinv : dist a 0 < δ_inv := by
      rw [dist_zero_right]
      exact ha_lt.trans_le hδ_le_dinv
    have hΨ0_rs : Ψ_fn a 0 ∈ Metric.ball (0 : Point) r_s := by
      rw [hΨ0]; exact hδinv ha_dinv
    have hpull_id : ActualNonlinearMetricPullback.pullback (Ψ_fn a)
        (ActualNonlinearMetricPullback.pullback (Ξ_fn a) h) =ᶠ[𝓝 (0 : Point)] h := by
      have h1 := br_pullback_comp_germ (Ξ_fn a) (Ψ_fn a) h
        (ActualNonlinearMetricPullback.pullback (Ξ_fn a) h)
        (ActualNonlinearMetricPullback.pullback (Ψ_fn a)
          (ActualNonlinearMetricPullback.pullback (Ξ_fn a) h)) 0
        (hΞ_an_on (Ψ_fn a 0) hΨ0_rs) hΨ_an (EventuallyEq.refl _ _) (EventuallyEq.refl _ _)
      have h2 := br_pullback_congr_germ (fun y => Ξ_fn a (Ψ_fn a y)) id h 0 hΞΨ_id
      have h3 := OriginalAnalyticFormalRealization.pullback_eventually_eq_of_id id h
        (Eventually.of_forall fun _ => rfl)
      exact h1.symm.trans (h2.trans h3)
    exact ⟨Ξ_fn a, Ψ_fn a, hΞ_exp, hΨ_an, hΨ0, hΞΨ_id, hΨΞ_id, hpull_id⟩
  · -- (3b) Unconditional small-ball metric inverse for any (g, ρg, Eg, Ξ)
    intro g ρg Eg Ξ hg hEg hIso ha_δ hinv_ρg
    let a : Point := Ξ 0
    obtain ⟨ha_ρh, hΞ_an_on, hΞ_ball, hΞ_exp, hΨ_an, hΨ0, hΞΨ_id, hΨΞ_id, hΨ_left_all⟩ :=
      hpair_prop a ha_δ
    have hArr : IsSourceArrow Λ (germRecordPair Λ h) a A (germRecordPair Λ g) :=
      ((hPA1.2.2.2.1 Λ g h ρg ρh Eh hg hh hEh).1 Ξ A hIso).2
    have hIso_a : IsPhysicalSpinIsometry g h ρh Eh (Ξ_fn a) A :=
      (hPA1.2.2.2.1 Λ g h ρg ρh Eh hg hh hEh).2.2 a ha_ρh A hArr (Ξ_fn a) hΞ_exp
    have hgerm_Ξ : Ξ =ᶠ[𝓝 (0 : Point)] Ξ_fn a :=
      (hPA1.2.2.2.1 Λ g h ρg ρh Eh hg hh hEh).2.1 Ξ (Ξ_fn a) A hIso hIso_a hΞ_exp.2.1.symm
    -- Analytic continuation of pullback (Ξ_fn a) h = g on the entire connected ball B = ball 0 (min ρg r_s)
    let R : ℝ := min ρg r_s
    have hR_pos : 0 < R := lt_min hg.1 hrs_pos
    have hpull_on_B : ∀ x ∈ Metric.ball (0 : Point) R,
        ActualNonlinearMetricPullback.pullback (Ξ_fn a) h x = g x := by
      intro x hx
      ext i j
      have h1 : AnalyticOnNhd ℂ (fun y => ActualNonlinearMetricPullback.pullback (Ξ_fn a) h y i j)
          (Metric.ball (0 : Point) R) := by
        intro y hy
        have hy_rs : y ∈ Metric.ball (0 : Point) r_s := Metric.ball_subset_ball (min_le_right _ _) hy
        exact br_pullback_analytic_at (Ξ_fn a) h y (hΞ_an_on y hy_rs)
          (hh.2.2 (Ξ_fn a y) (hΞ_ball y hy_rs)).1 i j
      have h2 : AnalyticOnNhd ℂ (fun y => g y i j) (Metric.ball (0 : Point) R) := fun y hy =>
        (hg.2.2 y (Metric.ball_subset_ball (min_le_left _ _) hy)).1 i j
      have hev : (fun y => ActualNonlinearMetricPullback.pullback (Ξ_fn a) h y i j) =ᶠ[𝓝 (0 : Point)]
          (fun y => g y i j) :=
        hIso_a.2.2.2.mono fun y hy => congrArg (fun M : Matrix Index Index ℂ => M i j) hy
      exact h1.eqOn_of_preconnected_of_eventuallyEq h2 (br_ball_preconnected R)
        (Metric.mem_ball_self hR_pos) hev hx
    -- Apply Card 5 (3b) to Ξ_fn a (whose segment hypothesis holds unconditionally inside B!)
    have hinv_rs : (inverseInstruction a A).1 ∈ Metric.ball (0 : Point) r_s := by
      have ha_lt : ‖a‖ < δ := by simpa only [Metric.mem_ball, dist_zero_right] using ha_δ
      have ha_dinv : dist a 0 < δ_inv := by
        rw [dist_zero_right]
        exact ha_lt.trans_le hδ_le_dinv
      exact hδinv ha_dinv
    have hinv_R : (inverseInstruction a A).1 ∈ Metric.ball (0 : Point) R := by
      rw [Metric.mem_ball, dist_zero_right]
      exact lt_min (by simpa only [Metric.mem_ball, dist_zero_right] using hinv_ρg)
        (by simpa only [Metric.mem_ball, dist_zero_right] using hinv_rs)
    have hgr3b := (hPA2.2.2.2.2.1 Λ h g ρh ρg Eh Eg (Ξ_fn a) A hh hEh hg hEg hIso_a).2
      (by rw [hΞ_exp.2.1]; exact hinv_ρg)
    obtain ⟨Ψ₀, _, hIsoΨ₀, hΨ₀0, hright₀, _⟩ := hgr3b
    have hseg₁ : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        (t : ℂ) • Ψ₀ 0 ∈ Metric.ball (0 : Point) ρg ∧
        AnalyticAt ℂ (Ξ_fn a) ((t : ℂ) • Ψ₀ 0) ∧
        Ξ_fn a ((t : ℂ) • Ψ₀ 0) ∈ Metric.ball (0 : Point) ρh ∧
        ActualNonlinearMetricPullback.pullback (Ξ_fn a) h =ᶠ[𝓝 ((t : ℂ) • Ψ₀ 0)] g := by
      intro t ht
      have htb_R : (t : ℂ) • Ψ₀ 0 ∈ Metric.ball (0 : Point) R := by
        rw [hΨ₀0, hΞ_exp.2.1, Metric.mem_ball, dist_zero_right, norm_smul, Complex.norm_real,
          Real.norm_eq_abs, abs_of_nonneg ht.1]
        have hlt : ‖(inverseInstruction a A).1‖ < R := by
          simpa only [Metric.mem_ball, dist_zero_right] using hinv_R
        exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans_lt hlt
      have htb_rs : (t : ℂ) • Ψ₀ 0 ∈ Metric.ball (0 : Point) r_s :=
        Metric.ball_subset_ball (min_le_right _ _) htb_R
      refine ⟨Metric.ball_subset_ball (min_le_left _ _) htb_R, hΞ_an_on _ htb_rs, hΞ_ball _ htb_rs, ?_⟩
      filter_upwards [Metric.isOpen_ball.mem_nhds htb_R] with z hz
      exact hpull_on_B z hz
    have hΞaΨ₀_id : (fun y => Ξ_fn a (Ψ₀ y)) =ᶠ[𝓝 (0 : Point)] id := (hright₀ hseg₁).2
    -- Identify Ψ₀ =ᶠ[𝓝 0] Ψ_fn a so Ψ_fn a inherits IsPhysicalSpinIsometry and IsPhysicalExpMap!
    have hΨ₀_eq_Ψa : Ψ₀ =ᶠ[𝓝 (0 : Point)] Ψ_fn a := by
      have hT : Tendsto Ψ₀ (𝓝 (0 : Point)) (𝓝 (inverseInstruction a A).1) := by
        have ht := hIsoΨ₀.1.continuousAt.tendsto
        rw [hΨ₀0, hΞ_exp.2.1] at ht
        exact ht
      filter_upwards [hT.eventually (Metric.isOpen_ball.mem_nhds hinv_rs), hΞaΨ₀_id] with y hy1 hy2
      have hl := hΨ_left_all (Ψ₀ y) hy1
      change Ξ_fn a (Ψ₀ y) = y at hy2
      rw [hy2] at hl
      exact hl.symm
    have hIsoΨa : IsPhysicalSpinIsometry h g ρg Eg (Ψ_fn a) A⁻¹ :=
      ⟨hΨ_an, by rw [hΨ0]; exact hinv_ρg,
        by
          rw [hΨ0]
          have hD := hIsoΨ₀.2.2.1.congr_of_eventuallyEq hΨ₀_eq_Ψa.symm
          rwa [hΨ₀0, hΞ_exp.2.1] at hD,
        (br_pullback_congr_germ (Ψ_fn a) Ψ₀ g 0 hΨ₀_eq_Ψa.symm).trans hIsoΨ₀.2.2.2⟩
    have hΨa_exp : IsPhysicalExpMap g ρg Eg (inverseInstruction a A).1 A⁻¹ (Ψ_fn a) := by
      have he := ((hPA1.2.2.2.1 Λ h g ρh ρg Eg hh hg hEg).1 (Ψ_fn a) A⁻¹ hIsoΨa).1
      rwa [hΨ0] at he
    have hΨaΞ_id : (fun x => Ψ_fn a (Ξ x)) =ᶠ[𝓝 (0 : Point)] id := by
      filter_upwards [hgerm_Ξ, hΨΞ_id] with x hx1 hx2
      change Ψ_fn a (Ξ x) = x
      rw [hx1]
      exact hx2
    refine ⟨Ξ_fn a, Ψ_fn a, ⟨hgerm_Ξ, rfl⟩, hIso_a, hΞ_exp, hIsoΨa, hΨa_exp, hΨ0,
      hΞΨ_id, hΨΞ_id, hΨaΞ_id, ?_⟩
    -- If Ξ itself is analytic on ball 0 ρg, identity theorem on B gives Ξ = Ξ_fn a on B ∋ Ψ_fn a 0!
    intro hΞ_an_ρg
    have hΞ_eq_on_B : ∀ x ∈ Metric.ball (0 : Point) R, Ξ x = Ξ_fn a x := by
      have h1 : AnalyticOnNhd ℂ Ξ (Metric.ball (0 : Point) R) := fun y hy =>
        hΞ_an_ρg y (Metric.ball_subset_ball (min_le_left _ _) hy)
      have h2 : AnalyticOnNhd ℂ (Ξ_fn a) (Metric.ball (0 : Point) R) := fun y hy =>
        hΞ_an_on y (Metric.ball_subset_ball (min_le_right _ _) hy)
      exact h1.eqOn_of_preconnected_of_eventuallyEq h2 (br_ball_preconnected R)
        (Metric.mem_ball_self hR_pos) hgerm_Ξ
    have hT : Tendsto (Ψ_fn a) (𝓝 (0 : Point)) (𝓝 (inverseInstruction a A).1) := by
      have ht := hΨ_an.continuousAt.tendsto
      rw [hΨ0] at ht
      exact ht
    have hΞΨa_id : (fun y => Ξ (Ψ_fn a y)) =ᶠ[𝓝 (0 : Point)] id := by
      filter_upwards [hT.eventually (Metric.isOpen_ball.mem_nhds hinv_R), hΞΨ_id] with y hy1 hy2
      change Ξ (Ψ_fn a y) = y
      rw [hΞ_eq_on_B (Ψ_fn a y) hy1]
      exact hy2
    exact ⟨hΞΨa_id, hΨaΞ_id⟩

/-! ### Main Theorem Assembly -/

theorem S_8_3_general_germ_physical_hom_v1_v1
    (hSP1 : T_8_3_spin_transport_and_lift_v1)
    (hSP2 : T_8_3_record_flow_readout_v1)
    (hPA1 : T_8_3_physical_isometry_hom_v1)
    (hPA2 : T_8_3_physical_arrow_groupoid_v1)
    (hExNorm : T_4_1_exists_normal_isometric)
    (hRadEx : T_4_1_radial_frame_exists)
    (hRecInv : T_4_1_record_fixed_mark_invariant) :
    T_8_3_general_germ_physical_hom_v1 := by
  refine ⟨fun Λ h hh =>
      ⟨br_normal_chart_exists hPA1 hExNorm hRadEx Λ h hh,
        br_normal_chart_unique hSP1 hPA1 Λ h⟩,
    fun Λ g h hg hh hN ρh Eh φh ψh hhN hEh _ hφ0 _ hψ_an hψ0 hDψ _ _ hball =>
      br_general_hom_bijection hPA1 hExNorm hRadEx hRecInv Λ g h hg hh hN ρh Eh φh ψh hhN hEh
        hφ0 hψ_an hψ0 hDψ hball,
    fun Λ h _ hN ρh Eh φh ψh hhN hEh _ hφ0 hDφ _ hψ0 _ =>
      br_general_central hSP1 hSP2 Λ h hN ρh Eh φh ψh hhN hEh hφ0 hDφ hψ0,
    br_small_ball_unconditional_inverse hSP1 hPA1 hPA2⟩

end ProjectiveTwistorEinsteinGerms.Cards
