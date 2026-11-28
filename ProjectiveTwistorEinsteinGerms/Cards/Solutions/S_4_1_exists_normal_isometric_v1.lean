module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_1_exists_normal_isometric
public import ProjectiveTwistorEinsteinGerms.Analysis.OriginalAnalyticFormalRealization

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter
open scoped Topology BigOperators

theorem S_4_1_exists_normal_isometric_v1.refl_id :
    (LinearEquiv.refl ℂ Point).toContinuousLinearEquiv.toContinuousLinearMap =
      ContinuousLinearMap.id ℂ Point := by
  apply ContinuousLinearMap.ext
  intro v
  change ((LinearEquiv.refl ℂ Point).toContinuousLinearEquiv : Point → Point) v = v
  rw [LinearEquiv.coe_toContinuousLinearEquiv']
  rfl

/-- A local inverse of a map with identity derivative at the mark has identity derivative. -/
theorem S_4_1_exists_normal_isometric_v1.inverse_deriv (χ ψ : Point → Point)
    (hD : HasFDerivAt χ (ContinuousLinearMap.id ℂ Point) 0)
    (hψ : AnalyticAt ℂ ψ 0) (hψ0 : ψ 0 = 0)
    (hright : (fun x => χ (ψ x)) =ᶠ[𝓝 (0 : Point)] (fun x => x)) :
    HasFDerivAt ψ (ContinuousLinearMap.id ℂ Point) 0 := by
  have hχψ : HasFDerivAt χ (ContinuousLinearMap.id ℂ Point) (ψ 0) := by
    rw [hψ0]
    exact hD
  have hComp : HasFDerivAt (fun x => χ (ψ x))
      ((ContinuousLinearMap.id ℂ Point).comp (fderiv ℂ ψ 0)) 0 :=
    hχψ.comp 0 hψ.differentiableAt.hasFDerivAt
  have hIdComp : (ContinuousLinearMap.id ℂ Point).comp (fderiv ℂ ψ 0) = fderiv ℂ ψ 0 :=
    ContinuousLinearMap.ext (fun _ => rfl)
  have hEq : fderiv ℂ ψ 0 = ContinuousLinearMap.id ℂ Point := by
    calc
      fderiv ℂ ψ 0 = (ContinuousLinearMap.id ℂ Point).comp (fderiv ℂ ψ 0) := hIdComp.symm
      _ = fderiv ℂ (fun x => χ (ψ x)) 0 := hComp.fderiv.symm
      _ = fderiv ℂ (fun x : Point => x) 0 := hright.fderiv_eq
      _ = ContinuousLinearMap.id ℂ Point := (hasFDerivAt_id (0 : Point)).fderiv
  rw [← hEq]
  exact hψ.differentiableAt.hasFDerivAt

/-- The Einstein condition is carried to the pulled-back metric near the mark. -/
theorem S_4_1_exists_normal_isometric_v1.einstein (Λ : ℂ) (g : MetricField) (χ : Point → Point)
    (hχ : AnalyticAt ℂ χ 0) (hχ0 : χ 0 = 0)
    (hgA : ∀ i j, AnalyticAt ℂ (fun x => g x i j) 0)
    (hgS : ∀ᶠ x in 𝓝 (0 : Point), ∀ i j, g x i j = g x j i)
    (hgE : ∀ᶠ x in 𝓝 (0 : Point), ∀ b c,
      WaveMetricGeometry.ricci g (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse g)
        x b c = Λ * g x b c)
    (hkd : ∀ᶠ x in 𝓝 (0 : Point), (ActualNonlinearMetricPullback.pullback χ g x).det ≠ 0) :
    ∀ᶠ x in 𝓝 (0 : Point), ∀ b c,
      WaveMetricGeometry.ricci (ActualNonlinearMetricPullback.pullback χ g)
        (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse
          (ActualNonlinearMetricPullback.pullback χ g)) x b c =
        Λ * ActualNonlinearMetricPullback.pullback χ g x b c := by
  have hT : Tendsto χ (𝓝 (0 : Point)) (𝓝 0) := by
    have hT0 : Tendsto χ (𝓝 (0 : Point)) (𝓝 (χ 0)) := hχ.continuousAt.tendsto
    rw [hχ0] at hT0
    exact hT0
  have hG : ∀ᶠ y in 𝓝 (0 : Point), ∀ p q, AnalyticAt ℂ (fun z => g z p q) y :=
    eventually_all.mpr (fun p => eventually_all.mpr (fun q => (hgA p q).eventually_analyticAt))
  filter_upwards [hχ.eventually_analyticAt, hT.eventually hG, hT.eventually hgS.eventually_nhds,
    hkd, hT.eventually hgE] with x h1 h2 h3 h4 h5
  intro b c
  exact ActualRicciCoordinateNaturality.einstein_pullback χ g x h1 h2 h3 h4 Λ h5 b c

theorem S_4_1_exists_normal_isometric_v1 : T_4_1_exists_normal_isometric := by
  unfold T_4_1_exists_normal_isometric
  intro Λ g hg
  obtain ⟨hgA, hgS, hg0, hgE⟩ := hg
  have hd : (g 0).det ≠ 0 := by
    rw [hg0]
    exact isUnit_iff_ne_zero.mp (Matrix.isUnit_det_of_right_inverse metric_mul_self)
  have hGram : (ActualMarkedMetricTaylor.frameMatrix (LinearEquiv.refl ℂ Point)).transpose *
      g 0 * ActualMarkedMetricTaylor.frameMatrix (LinearEquiv.refl ℂ Point) = metric := by
    rw [OriginalHorizontalNormalCoordinates.identity_frameMatrix, Matrix.transpose_one,
      Matrix.one_mul, Matrix.mul_one, hg0]
  obtain ⟨χ, ψ, hχ, hχ0, hψ, hψ0, hD, _hleft, hright, hrad, _hm, _hgeo⟩ :=
    ActualGeodesicNormality.exists_marked_analytic_normal_chart g 0 hgA hd hgS
      (LinearEquiv.refl ℂ Point) hGram
  have hDid : HasFDerivAt χ (ContinuousLinearMap.id ℂ Point) 0 := by
    rw [← S_4_1_exists_normal_isometric_v1.refl_id]
    exact hD
  have hkA := ActualNonlinearMetricPullback.pullback_analytic χ hχ g 0 hχ0 hgA
  have hk0 := ActualNonlinearMetricPullback.pullback_origin χ g 0 (LinearEquiv.refl ℂ Point)
    hχ0 hD hGram
  have hkS := ActualNonlinearMetricPullback.pullback_symmetric_germ χ hχ g 0 hχ0 hgS
  have hkd := ActualNonlinearMetricPullback.pullback_det_germ χ hχ g 0
    (LinearEquiv.refl ℂ Point) hχ0 hgA hD hGram
  have hkE := S_4_1_exists_normal_isometric_v1.einstein Λ g χ hχ hχ0 hgA hgS hgE hkd
  have hkAx : ∀ᶠ x in 𝓝 (0 : Point), ∀ i j,
      AnalyticAt ℂ (fun y => ActualNonlinearMetricPullback.pullback χ g y i j) x :=
    eventually_all.mpr (fun i => eventually_all.mpr (fun j => (hkA i j).eventually_analyticAt))
  have hall := hkAx.and (hkd.and (hkS.and (hkE.and hrad)))
  obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff_ball.mp hall
  refine ⟨ActualNonlinearMetricPullback.pullback χ g, ρ, ⟨hkA, hkS, hk0, hkE⟩,
    ⟨hρ, hk0, fun x hx => hball x hx⟩, ?_, ?_⟩
  · refine ⟨ψ, hψ, hψ0,
      S_4_1_exists_normal_isometric_v1.inverse_deriv χ ψ hDid hψ hψ0 hright, ?_⟩
    exact (OriginalAnalyticFormalRealization.pullback_comp_germ ψ χ g hψ hψ0 hχ).symm.trans
      (OriginalAnalyticFormalRealization.pullback_eventually_eq_of_id (fun y => χ (ψ y)) g hright)
  · exact ⟨χ, hχ, hχ0, hDid, EventuallyEq.rfl⟩

end ProjectiveTwistorEinsteinGerms.Cards
