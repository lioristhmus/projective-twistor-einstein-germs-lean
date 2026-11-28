module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_1_uniform_vertical_flows_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_1_uniform_complex_flow_v1
public import ProjectiveTwistorEinsteinGerms.Analysis.OriginalNativeFiniteMetricPreservation
public import Mathlib.Tactic.Linarith

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Set Filter Topology SpinConnectionAlgebra
open ActualGroupedAnalyticRecordSpace OriginalCartanTransport
open OriginalNativeCartanChart OriginalNativeCartanCoframe OriginalNativeCartanInverse
open OriginalNativeCartanForms OriginalNativeVerticalBasicness OriginalNativeSpatialIsomorphisms
open OriginalNativeSixVerticalGenerators OriginalNativeFiniteMetricPreservation
open OriginalConstantBasisDataJacobiR1 AnalyticLocalFlow UniformNativeCartanFamily

private theorem norm_column_single_le_one (k : Fin 10) :
    ‖(Pi.single k (1 : ℂ) : Column)‖ ≤ (1 : ℝ) := by
  refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun j => ?_
  rw [Pi.single_apply]
  split_ifs <;> simp

theorem S_6_1_uniform_vertical_flows_v1_v1 (hFlow : T_6_1_uniform_complex_flow_v1) :
    T_6_1_uniform_vertical_flows_v1 := by
  intro R M S
  obtain ⟨rVertFlow, hrPos, hrHalf, hBuild⟩ :=
    hFlow S.invRadius 2 S.invRadius_pos (by norm_num)
  refine ⟨rVertFlow, hrPos, hrHalf, ?_⟩
  intro Q _ _ _ Ω Z hΩ hZ hZM
  have hComp := S.family_composition Ω Z hZ hZM
  have hInvAn : AnalyticOnNhd ℂ
      (fun v : Q × Column => jointInverseCoframe S.columns (Z v.1, v.2))
      (Ω ×ˢ Metric.ball (0 : Column) S.invRadius) := hComp.2.2.2.1
  have hInvBnd : ∀ q ∈ Ω, ∀ x ∈ Metric.ball (0 : Column) S.invRadius,
      ‖jointInverseCoframe S.columns (Z q, x)‖ ≤ 2 :=
    fun q hq x hx => (hComp.2.2.2.2.2 q hq x hx).2.2.2
  have hEach (s : VerticalIndex) :
      ∃ Φs : Q × (Column × ℂ) → Column,
        AnalyticOnNhd ℂ Φs (Ω ×ˢ Metric.ball ((0 : Column), (0 : ℂ)) rVertFlow) ∧
        ∀ q ∈ Ω,
          (∀ x ∈ Metric.ball (0 : Column) rVertFlow, Φs (q, (x, 0)) = x) ∧
          ∀ p ∈ Metric.ball ((0 : Column), (0 : ℂ)) rVertFlow,
            ‖Φs (q, p)‖ ≤ 3 * S.invRadius / 4 ∧
            ‖Φs (q, p) - p.1‖ ≤ 2 * ‖p.2‖ ∧
            HasDerivAt (fun t : ℂ => Φs (q, (p.1, t)))
              (jointInverseCoframe S.columns (Z q, Φs (q, p)) (Pi.single (verticalSlot s) 1)) p.2 := by
    let Fs : Q × Column → Column := fun v =>
      jointInverseCoframe S.columns (Z v.1, v.2) (Pi.single (verticalSlot s) 1)
    have hFsAn : AnalyticOnNhd ℂ Fs (Ω ×ˢ Metric.ball (0 : Column) S.invRadius) := by
      intro v hv
      exact ((ContinuousLinearMap.apply ℂ Column (Pi.single (verticalSlot s) (1 : ℂ))).analyticAt
        _).comp (hInvAn v hv)
    have hFsBnd : ∀ v ∈ Ω ×ˢ Metric.ball (0 : Column) S.invRadius, ‖Fs v‖ ≤ 2 := by
      intro v hv
      dsimp [Fs]
      calc ‖jointInverseCoframe S.columns (Z v.1, v.2) (Pi.single (verticalSlot s) 1)‖
          ≤ ‖jointInverseCoframe S.columns (Z v.1, v.2)‖ *
              ‖(Pi.single (verticalSlot s) (1 : ℂ) : Column)‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ ≤ 2 * 1 := mul_le_mul (hInvBnd v.1 hv.1 v.2 hv.2)
            (norm_column_single_le_one (verticalSlot s)) (norm_nonneg _) (by norm_num)
        _ = 2 := mul_one 2
    exact hBuild Q Column Ω Fs hΩ hFsAn hFsBnd
  let ΦVert : VerticalIndex → Q × (Column × ℂ) → Column := fun s => Classical.choose (hEach s)
  have hSpec (s : VerticalIndex) := Classical.choose_spec (hEach s)
  refine ⟨ΦVert, fun s => (hSpec s).1, ?_⟩
  intro q hq hZq
  dsimp only
  intro s
  let C := S.chart (Z q) hZq
  have hCrad : C.radius = S.radius := S.chart_radius (Z q) hZq
  have hHasC : HasCoframe C := S.chart_hasCoframe (Z q) hZq
  have hFieldEq : ∀ x : Column,
      jointInverseCoframe S.columns (Z q, x) (Pi.single (verticalSlot s) 1) =
        verticalField C (generator s) x := by
    intro x
    unfold verticalField
    rw [tenCoordinates_generator s]
    unfold inverseCoframe jointInverseCoframe coframe jointCoframe
    rw [S.chart_columns (Z q) hZq]
  let Φq : Column × ℂ → Column := fun w => ΦVert s (q, w)
  have hΦqAn : AnalyticOnNhd ℂ Φq (Metric.ball ((0 : Column), (0 : ℂ)) rVertFlow) := fun w hw =>
    ((hSpec s).1 (q, w) ⟨hq, hw⟩).comp (analyticAt_const.prod analyticAt_id)
  have hInit : ∀ x ∈ Metric.ball (0 : Column) rVertFlow, Φq (x, 0) = x :=
    ((hSpec s).2 q hq).1
  have hJInit : ∀ x ∈ Metric.ball (0 : Column) rVertFlow,
      ∀ u : Column, fderiv ℂ Φq (x, 0) (u, 0) = u := by
    intro x hx u
    have hD := spatial_initial_derivative Φq 0 rVertFlow hInit x hx
    rw [← spatial_fderiv_apply Φq (x, 0)
      (hΦqAn (x, 0) (zero_section_mem_ball 0 x rVertFlow hx)).differentiableAt u, hD]
    rfl
  have hStay (y : Column × ℂ) (hy : y ∈ Metric.ball ((0 : Column), (0 : ℂ)) rVertFlow) :
      Φq y ∈ Metric.ball (0 : Column) S.invRadius := by
    rw [Metric.mem_ball, dist_zero_right]
    have hnb := (((hSpec s).2 q hq).2 y hy).1
    have hinv := S.invRadius_pos
    linarith
  have hODE (y : Column × ℂ) (hy : y ∈ Metric.ball ((0 : Column), (0 : ℂ)) rVertFlow) :
      HasDerivAt (fun t : ℂ => Φq (y.1, t)) (verticalField C (generator s) (Φq y)) y.2 := by
    rw [← hFieldEq (Φq y)]
    exact (((hSpec s).2 q hq).2 y hy).2.2
  have hMetricD (y : Column × ℂ) (hy : y ∈ Metric.ball ((0 : Column), (0 : ℂ)) rVertFlow)
      (u v : Column) :
      HasDerivAt (fun t : ℂ => nativeMetric C (Φq (y.1, t))
        (fderiv ℂ Φq (y.1, t) (u, 0)) (fderiv ℂ Φq (y.1, t) (v, 0))) 0 y.2 := by
    have hInvY := hStay y hy
    have hRadY : Φq y ∈ Metric.ball (0 : Column) C.radius := by
      rw [hCrad]
      exact Metric.ball_subset_ball S.invRadius_le_radius hInvY
    have hSmall : ‖1 - coframe C (Φq y)‖ < (1 / 2 : ℝ) :=
      ((S.uniform_inverse (Z q) hZq).2 (Φq y) hInvY).1
    have hZdiff : DifferentiableAt ℂ (verticalField C (generator s)) (Φq y) :=
      (analyticAt_verticalField C (generator s) (Φq y) hRadY hSmall).differentiableAt
    have hVar (w : Column) :
        HasDerivAt (fun t : ℂ => fderiv ℂ Φq (y.1, t) (w, 0))
          (fderiv ℂ (verticalField C (generator s)) (Φq y) (fderiv ℂ Φq y (w, 0))) y.2 :=
      variational_equation Φq (verticalField C (generator s)) 0 rVertFlow hΦqAn hODE y hy hZdiff w
    have hLie (w : Column) :
        lieTheta C (verticalField C (generator s)) (Φq y) w =
          -matrixAction (generator s) (theta C (Φq y) w) :=
      lieTheta_vertical C hHasC (generator s) (generator_etaSkew s) (Φq y) hRadY hSmall w
    exact hasDerivAt_pullback_metric_zero C (generator s) (generator_etaSkew s) Φq y u v
      hRadY (hODE y hy) hVar hLie
  refine ⟨hInit, ?_⟩
  intro p hp
  refine ⟨hStay p hp, (((hSpec s).2 q hq).2 p hp).2.1, hODE p hp, ?_⟩
  intro u v
  exact metric_preserved_on_solution_domain C Φq 0 rVertFlow hrPos hInit hJInit hMetricD p hp u v

end ProjectiveTwistorEinsteinGerms.Cards
