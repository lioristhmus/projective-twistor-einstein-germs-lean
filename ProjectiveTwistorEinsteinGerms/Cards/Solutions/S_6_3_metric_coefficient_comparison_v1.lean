module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_metric_coefficient_comparison
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_a_4_coeff_records_determine_formal_metric
public import ProjectiveTwistorEinsteinGerms.Analysis.OriginalAnalyticFormalRealization

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent Spinor FiniteCurvature

/-- Free record coordinates are natural under complex algebra homomorphisms. -/
theorem S_6_3_metric_coefficient_comparison_v1.record_map {R S : Type} [CommRing R]
    [CommRing S] [Algebra ℂ R] [Algebra ℂ S] (φ : R →ₐ[ℂ] S)
    (g : FormalNormalMetric.Metric R) (hg : FormalNormalMetric.IsMarkedMetric g) (Λ : R)
    (r : ℕ) (p : ProjectionRow r) :
    recordOver (FormalMetricNaturality.mapMetric φ g) (φ Λ) r p = φ (recordOver g Λ r p) := by
  have hj : ∀ (s : ℕ) (v : FormalOrderedTensorSlots.Slots s → Index),
      MvPowerSeries.constantCoeff
          (FormalOrderedCovariantJets.curvatureJet (FormalMetricNaturality.mapMetric φ g) s v) =
        φ (MvPowerSeries.constantCoeff (FormalOrderedCovariantJets.curvatureJet g s v)) := by
    intro s v
    rw [← FormalMetricNaturality.mapSeries_curvatureJet φ g hg.2 s v,
      FormalOriginalCoefficientAlgebra.constantCoeff_mapSeries]
  simp only [recordOver, coefficientMapOver, atOrderJetOver, originRawOver, hj, map_sub,
    map_sum, map_mul, AlgHom.commutes]

theorem S_6_3_metric_coefficient_comparison_v1
    (h₁ : T_a_4_coeff_records_determine_formal_metric) :
    T_6_3_metric_coefficient_comparison := by
  unfold T_a_4_coeff_records_determine_formal_metric at h₁
  unfold T_6_3_metric_coefficient_comparison
  intro N R _ _ φ Λ g h hgm hgn hgE hhm hhn hhE hrec i j d
  let Uh : FreeLists (Amplitude.JetAlgebra N) := fun r =>
    ((mixedRecordLinearEquiv (Amplitude.JetAlgebra N) (r + 4) r).symm
        (fun k => recordOver h (φ Λ) r (0, k)),
      (mixedRecordLinearEquiv (Amplitude.JetAlgebra N) r (r + 4)).symm
        (fun k => recordOver h (φ Λ) r (1, (k.2, k.1))))
  have hUh : FreeRecordsOver h (φ Λ) Uh := by
    rintro r ⟨t, k⟩
    match t with
    | 0 => simp [Uh, FormalOriginalCompletedCurvature.originalAssignment, mixedComponent_inverse]
    | 1 => simp [Uh, FormalOriginalCompletedCurvature.originalAssignment, mixedComponent_inverse]
  have hg' : FreeRecordsOver (FormalMetricNaturality.mapMetric φ g) (φ Λ) Uh := by
    intro r p
    rw [S_6_3_metric_coefficient_comparison_v1.record_map φ g hgm Λ r p, ← hrec r p]
    exact hUh r p
  obtain ⟨⟨_, _, huniq⟩, _⟩ := h₁ (Amplitude.JetAlgebra N) Uh (φ Λ)
  have heq : FormalMetricNaturality.mapMetric φ g = h :=
    (huniq _ ⟨FormalMetricNaturality.mapMetric_isMarked φ g hgm,
      FormalOriginalCoefficientAlgebra.mapMetric_geodesicNormal φ g hgm.2 hgn,
      FormalOriginalCoefficientAlgebra.mapMetric_einstein φ g hgm.2 Λ hgE, hg'⟩).trans
      (huniq h ⟨hhm, hhn, hhE, hUh⟩).symm
  calc MvPowerSeries.coeff d (h i j)
      = MvPowerSeries.coeff d (FormalMetricNaturality.mapMetric φ g i j) := by rw [heq]
    _ = φ (MvPowerSeries.coeff d (g i j)) := rfl

end ProjectiveTwistorEinsteinGerms.Cards
