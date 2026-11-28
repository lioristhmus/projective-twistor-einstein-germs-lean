module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_1_cartan_ten_coframe_family_v1
public import ProjectiveTwistorEinsteinGerms.Analysis.OriginalNativeVerticalDistribution
public import ProjectiveTwistorEinsteinGerms.Analysis.OriginalNativeSixVerticalGenerators

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields FiniteCurvature Set Filter Topology
open ActualGroupedAnalyticRecordSpace ActualRecordOriginalField
open OriginalCartanTransport OriginalFlowPolynomialEvaluation OriginalFiniteWords
open OriginalCartanStandardExtension OriginalCartanNativePrimitives
open OriginalNativeCartanChart OriginalNativeCartanCoframe OriginalNativeCartanInverse
open OriginalNativeCartanForms OriginalNativeCartanStructure
open OriginalNativeVerticalDistribution OriginalNativeSixVerticalGenerators
open OriginalHorizontalCartanMetric OriginalHorizontalMetricDomain
open OriginalHorizontalLeviCivita OriginalHorizontalCurvature OriginalHorizontalEinstein
open OriginalHorizontalFreeRecord
open UniformNativeCartanFamily UniformOriginalEinsteinMetric DirectionalDerivatives SpinConnectionAlgebra
open scoped BigOperators

private theorem cartan_vertical_kernel_span {A R M : ℝ} {X₀ : Record R}
    (C : Chart A R M (fun i : Fin 10 => i) X₀) (x : Column)
    (h : ‖1 - coframe C x‖ < (1 / 2 : ℝ)) :
    (∀ s : Fin 3 ⊕ Fin 3, theta C x (frameColumn C x (verticalIndex s)) = 0) ∧
    LinearIndependent ℂ (fun s : Fin 3 ⊕ Fin 3 => frameColumn C x (verticalIndex s)) ∧
    Submodule.span ℂ (Set.range (fun s : Fin 3 ⊕ Fin 3 =>
      frameColumn C x (verticalIndex s))) = LinearMap.ker (theta C x).toLinearMap ∧
    Module.finrank ℂ (LinearMap.ker (theta C x).toLinearMap) = 6 := by
  have hθ0 : ∀ s : Fin 3 ⊕ Fin 3, theta C x (frameColumn C x (verticalIndex s)) = 0 := by
    intro s
    have hs := congrArg Prod.fst (split_frameColumn C x h (verticalIndex s))
    exact hs.trans (horizontal_component_zero s)
  have hLin : LinearIndependent ℂ (fun s : Fin 3 ⊕ Fin 3 => frameColumn C x (verticalIndex s)) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg s
    have hmap := congrArg (coframe C x) hg
    simp only [map_sum, map_smul, map_zero, coframe_frameColumn C x h] at hmap
    have hev := congrFun hmap (verticalIndex s)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hev
    have hsingle : ∀ t : Fin 3 ⊕ Fin 3,
        (Pi.single (verticalIndex t) (1 : ℂ) : Column) (verticalIndex s) =
          if t = s then 1 else 0 := by
      intro t
      rw [Pi.single_apply]
      by_cases hts : t = s
      · subst hts; simp
      · have hne : verticalIndex s ≠ verticalIndex t := fun heq =>
          hts (Sum.inr.inj (OriginalIndexSpinTenCoefficientBasisR1.tenSlotEquiv.injective heq)).symm
        simp [hts, hne]
    simp only [hsingle, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true] at hev
    exact hev
  have hDimKer : Module.finrank ℂ (LinearMap.ker (theta C x).toLinearMap) = 6 :=
    theta_kernel_finrank C x h
  have hSpanLe : Submodule.span ℂ (Set.range (fun s : Fin 3 ⊕ Fin 3 =>
      frameColumn C x (verticalIndex s))) ≤ LinearMap.ker (theta C x).toLinearMap := by
    rw [Submodule.span_le]
    rintro _ ⟨s, rfl⟩
    exact hθ0 s
  have hDimSpan : Module.finrank ℂ
      (Submodule.span ℂ (Set.range (fun s : Fin 3 ⊕ Fin 3 =>
        frameColumn C x (verticalIndex s)))) = 6 := by
    rw [finrank_span_eq_card hLin]
    simp
  have hEq : Submodule.span ℂ (Set.range (fun s : Fin 3 ⊕ Fin 3 =>
      frameColumn C x (verticalIndex s))) = LinearMap.ker (theta C x).toLinearMap :=
    Submodule.eq_of_le_of_finrank_eq hSpanLe (hDimSpan.trans hDimKer.symm)
  exact ⟨hθ0, hLin, hEq, hDimKer⟩

theorem S_6_1_cartan_ten_coframe_family_v1_v1 : T_6_1_cartan_ten_coframe_family_v1 := by
  intro R M hR hM
  let G := buildUniformOriginalMetricSystem R M hR hM
  let S := G.tenSystem
  refine ⟨G.rho_pos, G.rho_le_invRadius, S.invRadius_le_radius, ?_⟩
  intro Q _ _ Ω Z hZ hZM
  have hComp := S.family_composition Ω Z hZ hZM
  refine ⟨hComp.1, hComp.2.1, hComp.2.2.1, hComp.2.2.2.1, ?_, ?_⟩
  · intro q hq x hx
    have hInv := hComp.2.2.2.2.2 q hq x hx
    refine ⟨?_, hInv.2.2.2⟩
    have h1 : ‖jointCoframe S.columns (Z q, x)‖ ≤
        ‖(1 : End)‖ + ‖1 - jointCoframe S.columns (Z q, x)‖ := by
      have heq : jointCoframe S.columns (Z q, x) = 1 - (1 - jointCoframe S.columns (Z q, x)) := by
        abel
      calc ‖jointCoframe S.columns (Z q, x)‖
          = ‖1 - (1 - jointCoframe S.columns (Z q, x))‖ := congrArg norm heq
        _ ≤ ‖(1 : End)‖ + ‖1 - jointCoframe S.columns (Z q, x)‖ := norm_sub_le _ _
    have hone : ‖(1 : End)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
    linarith [hInv.1]
  · intro q hq hZq
    let C := S.chart (Z q) hZq
    have hCrad : C.radius = S.radius := S.chart_radius (Z q) hZq
    have hHasC : HasCoframe C := S.chart_hasCoframe (Z q) hZq
    have hUnifInv := (S.uniform_inverse (Z q) hZq).2
    have hCoEq : ∀ x, coframe C x = jointCoframe S.columns (Z q, x) := by
      intro x
      unfold coframe jointCoframe
      rw [S.chart_columns (Z q) hZq]
    have hInvEq : ∀ x, inverseCoframe C x = jointInverseCoframe S.columns (Z q, x) := by
      intro x
      unfold inverseCoframe jointInverseCoframe
      rw [hCoEq x]
    refine ⟨S.chart_constructed (Z q) hZq, hHasC, hCrad, coframe_mark C,
      S.stage_standard (Z q) hZq, ?_, ?_, ?_, fun x v => omega_etaSkew C x v, ?_, ?_,
      G.metricDomain (Z q) hZq, G.leviCivita (Z q) hZq, G.curvature (Z q) hZq,
      G.einstein (Z q) hZq, G.recoveredFamily_eq (Z q) hZq⟩
    · intro x hx
      have hPt := hComp.2.2.2.2.1 q hq x hx
      refine ⟨?_, hCoEq x⟩
      simpa only [hPt.1] using hPt.2.2.1
    · intro x hx
      obtain ⟨hSmall, hRight, hLeft, hNorm⟩ := hUnifInv x hx
      refine ⟨?_, hRight, hLeft, hNorm, hInvEq x⟩
      rw [norm_sub_rev]
      exact hSmall.le
    · intro x hx u v
      have hxC : x ∈ Metric.ball (0 : Column) C.radius := by rwa [hCrad]
      exact ⟨torsion_equation C hHasC x hxC u v, curvature_equation C hHasC x hxC u v⟩
    · intro x hx v p
      have hxC : x ∈ Metric.ball (0 : Column) C.radius := by rwa [hCrad]
      exact anchor_forms C x hxC v p
    · intro x hx
      exact cartan_vertical_kernel_span C x (hUnifInv x hx).1

end ProjectiveTwistorEinsteinGerms.Cards
