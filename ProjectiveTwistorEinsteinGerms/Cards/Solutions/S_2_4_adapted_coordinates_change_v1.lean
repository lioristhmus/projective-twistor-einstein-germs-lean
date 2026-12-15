module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_2_4_adapted_coordinates_change
public import ProjectiveTwistorEinsteinGerms.Analysis.OriginalAnalyticFormalRealization
public import ProjectiveTwistorEinsteinGerms.Analysis.OriginalSpinGeneratorReadout
public import ProjectiveTwistorEinsteinGerms.Analysis.ActualRicciCoordinateNaturality

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter
open scoped Topology

/-- Conjugating a fixed-mark isometry by a linear coordinate change. -/
theorem S_2_4_adapted_coordinates_change_v1.via_conj (E : Point ≃ₗ[ℂ] Point)
    (F : Point → Point) (g h : MetricField) (hv : IsFixedMarkIsometryVia F g h) :
    IsFixedMarkIsometryVia (fun y => E.symm (F (E y)))
      (ActualNonlinearMetricPullback.pullback (⇑E) g)
      (ActualNonlinearMetricPullback.pullback (⇑E) h) := by
  obtain ⟨hF, hF0, hFD, hFe⟩ := hv
  have hEa : AnalyticAt ℂ (⇑E) 0 := E.toContinuousLinearEquiv.toContinuousLinearMap.analyticAt 0
  have hEsa : ∀ x : Point, AnalyticAt ℂ (⇑E.symm) x := fun x =>
    E.symm.toContinuousLinearEquiv.toContinuousLinearMap.analyticAt x
  have hFE : AnalyticAt ℂ (fun y => F (E y)) 0 := hF.comp_of_eq hEa (map_zero E)
  have hG : AnalyticAt ℂ (fun y => E.symm (F (E y))) 0 := (hEsa _).comp hFE
  have hG0 : E.symm (F (E 0)) = 0 := by rw [map_zero E, hF0, map_zero E.symm]
  refine ⟨hG, hG0, ?_, ?_⟩
  · have h1 : HasFDerivAt (⇑E) E.toContinuousLinearEquiv.toContinuousLinearMap 0 :=
      E.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt
    have h2 : HasFDerivAt F (ContinuousLinearMap.id ℂ Point) (E 0) := by
      rw [map_zero E]
      exact hFD
    have h3 : HasFDerivAt (⇑E.symm) E.symm.toContinuousLinearEquiv.toContinuousLinearMap
        (F (E 0)) := E.symm.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt
    have hc := h3.comp (0 : Point) (h2.comp (0 : Point) h1)
    have hId : E.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
        ((ContinuousLinearMap.id ℂ Point).comp E.toContinuousLinearEquiv.toContinuousLinearMap) =
        ContinuousLinearMap.id ℂ Point := by
      apply ContinuousLinearMap.ext
      intro v
      change E.symm (E v) = v
      exact E.symm_apply_apply v
    rw [hId] at hc
    exact hc
  · have h1 : ActualNonlinearMetricPullback.pullback (fun y => E (E.symm (F (E y)))) h
        =ᶠ[𝓝 (0 : Point)] ActualNonlinearMetricPullback.pullback (fun y => E.symm (F (E y)))
          (ActualNonlinearMetricPullback.pullback (⇑E) h) :=
      OriginalAnalyticFormalRealization.pullback_comp_germ _ _ h hG hG0 hEa
    have hfun : (fun y => E (E.symm (F (E y)))) = fun y => F (E y) :=
      funext fun y => E.apply_symm_apply _
    rw [hfun] at h1
    have h2 := OriginalAnalyticFormalRealization.pullback_comp_germ (⇑E) F h hEa (map_zero E) hF
    have h3 := OriginalAnalyticFormalRealization.pullback_congr_germ (⇑E)
      (ActualNonlinearMetricPullback.pullback F h) g hEa (map_zero E) hFe
    exact h1.symm.trans (h2.trans h3)

/-- Fixed-mark isometry only depends on the germs of the two metrics. -/
theorem S_2_4_adapted_coordinates_change_v1.germ_congr (g₁ g₂ h₁ h₂ : MetricField)
    (hgh : FixedMarkIsometric g₁ h₁) (hg : g₁ =ᶠ[𝓝 (0 : Point)] g₂)
    (hh : h₁ =ᶠ[𝓝 (0 : Point)] h₂) : FixedMarkIsometric g₂ h₂ := by
  obtain ⟨F, hF, hF0, hD, he⟩ := hgh
  exact ⟨F, hF, hF0, hD,
    (OriginalAnalyticFormalRealization.pullback_congr_germ F h₂ h₁ hF hF0 hh.symm).trans
      (he.trans hg)⟩

theorem S_2_4_adapted_coordinates_change_v1.round_trip (E : Point ≃ₗ[ℂ] Point)
    (g : MetricField) :
    ActualNonlinearMetricPullback.pullback (⇑E.symm)
        (ActualNonlinearMetricPullback.pullback (⇑E) g) =ᶠ[𝓝 (0 : Point)] g := by
  have hEa : AnalyticAt ℂ (⇑E) 0 := E.toContinuousLinearEquiv.toContinuousLinearMap.analyticAt 0
  have hEsa : AnalyticAt ℂ (⇑E.symm) 0 :=
    E.symm.toContinuousLinearEquiv.toContinuousLinearMap.analyticAt 0
  have h1 : ActualNonlinearMetricPullback.pullback (fun y => E (E.symm y)) g =ᶠ[𝓝 (0 : Point)]
      ActualNonlinearMetricPullback.pullback (⇑E.symm)
        (ActualNonlinearMetricPullback.pullback (⇑E) g) :=
    OriginalAnalyticFormalRealization.pullback_comp_germ (⇑E.symm) (⇑E) g hEsa
      (map_zero E.symm) hEa
  exact h1.symm.trans (OriginalAnalyticFormalRealization.pullback_eventually_eq_of_id _ g
    (Eventually.of_forall fun y => E.apply_symm_apply y))

theorem S_2_4_adapted_coordinates_change_v1.fmi_iff (E : Point ≃ₗ[ℂ] Point)
    (g h : MetricField) :
    FixedMarkIsometric g h ↔
      FixedMarkIsometric (ActualNonlinearMetricPullback.pullback (⇑E) g)
        (ActualNonlinearMetricPullback.pullback (⇑E) h) := by
  constructor
  · rintro ⟨F, hv⟩
    exact ⟨_, S_2_4_adapted_coordinates_change_v1.via_conj E F g h hv⟩
  · rintro ⟨F, hv⟩
    have h2 := S_2_4_adapted_coordinates_change_v1.via_conj E.symm F _ _ hv
    exact S_2_4_adapted_coordinates_change_v1.germ_congr
      (ActualNonlinearMetricPullback.pullback (⇑E.symm)
        (ActualNonlinearMetricPullback.pullback (⇑E) g)) g
      (ActualNonlinearMetricPullback.pullback (⇑E.symm)
        (ActualNonlinearMetricPullback.pullback (⇑E) h)) h ⟨_, h2⟩
      (S_2_4_adapted_coordinates_change_v1.round_trip E g)
      (S_2_4_adapted_coordinates_change_v1.round_trip E h)

/-- A linear change preserving `η` keeps marked Einstein germs. -/
theorem S_2_4_adapted_coordinates_change_v1.einstein (Λ : ℂ) (E : Point ≃ₗ[ℂ] Point)
    (hGram : (ActualMarkedMetricTaylor.frameMatrix E).transpose * metric *
      ActualMarkedMetricTaylor.frameMatrix E = metric)
    (g : MetricField) (hg : IsMarkedEinsteinGerm Λ g) :
    IsMarkedEinsteinGerm Λ (ActualNonlinearMetricPullback.pullback (⇑E) g) := by
  obtain ⟨ha, hs, h0, hE⟩ := hg
  have hEa : AnalyticAt ℂ (⇑E) 0 := E.toContinuousLinearEquiv.toContinuousLinearMap.analyticAt 0
  have hD : HasFDerivAt (⇑E) E.toContinuousLinearEquiv.toContinuousLinearMap 0 :=
    E.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt
  have hG0 : (ActualMarkedMetricTaylor.frameMatrix E).transpose * g 0 *
      ActualMarkedMetricTaylor.frameMatrix E = metric := by
    rw [h0]
    exact hGram
  have hd := ActualNonlinearMetricPullback.pullback_origin_det_ne_zero (⇑E) g 0 E (map_zero E)
    hD hG0
  have hT : Tendsto (⇑E) (𝓝 (0 : Point)) (𝓝 0) := by
    have hT0 := hEa.continuousAt.tendsto
    rwa [map_zero E] at hT0
  have hg' : ∀ p q, AnalyticAt ℂ (fun y => g y p q) (E 0) := by
    rw [map_zero E]
    exact ha
  have hs' : ∀ᶠ y in 𝓝 (E 0), ∀ p q, g y p q = g y q p := by
    rw [map_zero E]
    exact hs
  refine ⟨ActualNonlinearMetricPullback.pullback_analytic (⇑E) hEa g 0 (map_zero E) ha,
    ActualNonlinearMetricPullback.pullback_symmetric_germ (⇑E) hEa g 0 (map_zero E) hs,
    ActualNonlinearMetricPullback.pullback_origin (⇑E) g 0 E (map_zero E) hD hG0, ?_⟩
  filter_upwards [ActualDoubleCovariantNaturality.coordinate_hypotheses (⇑E) g 0 hEa hg' hs' hd,
    hT.eventually hE] with y hy hEy
  exact fun b c => ActualRicciCoordinateNaturality.einstein_pullback (⇑E) g y hy.1 hy.2.1
    hy.2.2.1 hy.2.2.2 Λ hEy b c

/-- Reading the identity-framed jet back in all slots. -/
theorem S_2_4_adapted_coordinates_change_v1.slots (g : MetricField) (r : ℕ) :
    ActualSpinVerticalRecordReadout.slotsOfJet
      (FiniteCurvature.atOrderJet r (ActualPointMarkedScalarProjection.framedFamily
        (LinearEquiv.refl ℂ Point) (ActualFullRiemannJets.riemannJet g) 0)) =
      ActualFullRiemannJets.riemannJet g r 0 := by
  funext w
  simp only [ActualSpinVerticalRecordReadout.slotsOfJet, FiniteCurvature.atOrderJet,
    ActualPointMarkedScalarProjection.framedFamily, TensorCurvature.rawOfFamily_ofFn,
    TensorCurvature.components_tensor]
  refine (FrameContraction.transform_identity _ _).trans ?_
  congr 1
  funext t
  rcases t with i | k
  · rfl
  · fin_cases k <;> rfl

/-- The identity-framed jet of `L_s^* g` is the all-slot spin pullback of that of `g`. -/
theorem S_2_4_adapted_coordinates_change_v1.jet (Λ : ℂ) (s : FullSpinGroup.Spin)
    (g : MetricField) (hg : IsMarkedEinsteinGerm Λ g) (r : ℕ) :
    FiniteCurvature.atOrderJet r (ActualPointMarkedScalarProjection.framedFamily
        (LinearEquiv.refl ℂ Point) (ActualFullRiemannJets.riemannJet
          (ActualNonlinearMetricPullback.pullback (⇑(FullSpinGroup.vectorAction s)) g)) 0) =
      FiniteSpinAllJetProjection.jetPullback s r
        (FiniteCurvature.atOrderJet r (ActualPointMarkedScalarProjection.framedFamily
          (LinearEquiv.refl ℂ Point) (ActualFullRiemannJets.riemannJet g) 0)) := by
  obtain ⟨ha, hs, h0, -⟩ := hg
  have hEa : AnalyticAt ℂ (⇑(FullSpinGroup.vectorAction s)) 0 :=
    (FullSpinGroup.vectorAction s).toContinuousLinearEquiv.toContinuousLinearMap.analyticAt 0
  have hD : HasFDerivAt (⇑(FullSpinGroup.vectorAction s))
      (FullSpinGroup.vectorAction s).toContinuousLinearEquiv.toContinuousLinearMap 0 :=
    (FullSpinGroup.vectorAction s).toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt
  have hG0 : (ActualMarkedMetricTaylor.frameMatrix (FullSpinGroup.vectorAction s)).transpose *
      g 0 * ActualMarkedMetricTaylor.frameMatrix (FullSpinGroup.vectorAction s) = metric := by
    rw [h0]
    exact FiniteSpinOriginalSourceProjection.vectorAction_gram s
  have hd := ActualNonlinearMetricPullback.pullback_origin_det_ne_zero
    (⇑(FullSpinGroup.vectorAction s)) g 0 (FullSpinGroup.vectorAction s) (map_zero _) hD hG0
  funext v a b c d
  rw [← OriginalSpinGeneratorReadout.framedJet_standard s r,
    S_2_4_adapted_coordinates_change_v1.slots g r]
  simp only [FiniteCurvature.atOrderJet, ActualPointMarkedScalarProjection.framedFamily,
    TensorCurvature.rawOfFamily_ofFn, TensorCurvature.components_tensor,
    ActualSpinVerticalFrameReadout.framedJet, OriginalSpinGeneratorReadout.standard_markedEquiv]
  rw [← ActualFullJetCoordinateNaturality.riemannJet_marked_origin
    (⇑(FullSpinGroup.vectorAction s)) g 0 hEa (map_zero _) ha hs hd
    (FullSpinGroup.vectorAction s) hD r]
  exact FrameContraction.transform_identity _ _

theorem S_2_4_adapted_coordinates_change_v1.records (Λ : ℂ) (s : FullSpinGroup.Spin)
    (g : MetricField) (hg : IsMarkedEinsteinGerm Λ g) (r : ℕ) :
    germPlusRecord Λ
        (ActualNonlinearMetricPullback.pullback (⇑(FullSpinGroup.vectorAction s)) g) r =
      FiniteSpinCovariantAction.changedFrame s (r + 4) r (germPlusRecord Λ g r) ∧
    germMinusRecord Λ
        (ActualNonlinearMetricPullback.pullback (⇑(FullSpinGroup.vectorAction s)) g) r =
      FiniteSpinCovariantAction.changedFrame s r (r + 4) (germMinusRecord Λ g r) := by
  have hJ := S_2_4_adapted_coordinates_change_v1.jet Λ s g hg r
  unfold germPlusRecord germMinusRecord germRecordPair
  simp only [FiniteCurvature.sourceProjection]
  rw [hJ, OriginalSpinGeneratorReadout.pullback_scalar_subtraction,
    FiniteSpinAllJetProjection.plusInput_pullback, FiniteSpinAllJetProjection.minusInput_pullback]
  exact ⟨rfl, rfl⟩

theorem S_2_4_adapted_coordinates_change_v1 : T_2_4_adapted_coordinates_change := by
  unfold T_2_4_adapted_coordinates_change
  intro Λ s g h
  have hGram : (ActualMarkedMetricTaylor.frameMatrix (FullSpinGroup.vectorAction s)).transpose *
      metric * ActualMarkedMetricTaylor.frameMatrix (FullSpinGroup.vectorAction s) = metric :=
    FiniteSpinOriginalSourceProjection.vectorAction_gram s
  exact ⟨fun hg => ⟨S_2_4_adapted_coordinates_change_v1.einstein Λ _ hGram g hg,
      fun r => S_2_4_adapted_coordinates_change_v1.records Λ s g hg r⟩,
    fun F hv =>
      S_2_4_adapted_coordinates_change_v1.via_conj (FullSpinGroup.vectorAction s) F g h hv,
    S_2_4_adapted_coordinates_change_v1.fmi_iff (FullSpinGroup.vectorAction s) g h⟩

end ProjectiveTwistorEinsteinGerms.Cards
