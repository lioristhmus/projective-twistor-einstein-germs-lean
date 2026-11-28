module

public import ProjectiveTwistorEinsteinGerms.Curvature.OriginalPaperLieDerivations
public import ProjectiveTwistorEinsteinGerms.Curvature.OriginalComplexSpinCandidate
public import ProjectiveTwistorEinsteinGerms.Curvature.OriginalPolynomialSectionJacobi
public import ProjectiveTwistorEinsteinGerms.Analysis.OriginalFormalEinstein

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.PaperCurvatureCompletion

open FixedTangent Spinor HighestCurvature FiniteCurvature
open OriginalPaperLieDerivations FormalNormalMetric FormalOriginalCompletedCurvature

/-- Changed-frame covariance for the SAME entire ordered original completion.
The inverse active-action label is explicit, so the tensor pulls back by the
specified Spin element, in every derivative slot and both chiral records. -/
def FiniteFrameLaw : Prop := ∀ (s : FullSpinGroup.Spin) (U : FreeLists ℂ) (Λ : ℂ),
  candidateFamily (SameMetricRealPrefixSpinCandidate.freeAction s⁻¹ U) Λ =
    FiniteSpinNativeTensorAction.familyAction s⁻¹ (candidateFamily U Λ)

/-- Protected v1.0 Lemma3.2, including finite frame covariance, all-section
Lie-Rinehart laws and the SAME completed C formal normal metric. Every law and
metric existence/uniqueness is a conclusion on independent complex lists. -/
theorem original_lemma_3_2 :
    CompletionLaw ∧ HorizontalLaw ∧ VerticalLaw ∧ BracketLaw ∧ CurvatureReadoutLaw ∧
      BianchiLaw ∧ CoefficientLieLaw ∧ FiniteFrameLaw ∧
      OriginalPolynomialSectionJacobi.LieRinehartLaws ∧
      (∀ (U : FreeLists ℂ) (Λ : ℂ), ∃! g : Metric ℂ,
        IsMarkedMetric g ∧ GeodesicNormal g ∧ HasCompletedCurvature g U Λ ∧
          (∀ b c : Index, FormalParallelRicci.ricci g b c = MvPowerSeries.C Λ * g b c)) := by
  obtain ⟨hc, hH, hV, hB, hR, hBi, hL⟩ := original_polynomial_derivations
  exact ⟨hc, hH, hV, hB, hR, hBi, hL,
    (fun s U Λ => OriginalComplexSpinCandidate.candidateFamily_familyAction s⁻¹ U Λ),
    OriginalPolynomialSectionJacobi.original_free_polynomial_Lie_Rinehart,
    OriginalFormalEinstein.existsUnique_marked_normal_prescribed_Einstein⟩

end ProjectiveTwistorEinsteinGerms.PaperCurvatureCompletion
