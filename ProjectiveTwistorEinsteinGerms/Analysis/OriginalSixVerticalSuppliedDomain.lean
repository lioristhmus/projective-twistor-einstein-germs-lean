module

public import ProjectiveTwistorEinsteinGerms.Analysis.OriginalSixVerticalUniformDomains

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.OriginalSixVerticalUniformDomains

open FixedTangent Spinor SpinConnectionAlgebra FullSpinGroup FiniteCurvature
open ActualGroupedAnalyticRecordSpace OriginalFiniteStepDomains OriginalCartanNativePrimitives
open OriginalSpinExponential OriginalSpinExponentialBound OriginalSpinGeneratorReadout
open OriginalSpinInfinitesimalTangentAction
open OriginalNativeCartanChart OriginalCartanTransport OriginalFlowPolynomialEvaluation
open OriginalRecordPolynomialSums OriginalUniformVerticalColumns AnalyticRadialLift
open scoped Topology

theorem exists_six_vertical_uniform_domains_on {R N : ℝ}
    (d : StepDomain 2 horizontalBudget N R) (hstrict : d.radius * d.K^2 < R) :
      ∃ hD : ∀ s : Slot, TraceFree (leftGenerator s),
      ∃ hF : ∀ s : Slot, TraceFree (rightGenerator s),
      ∃ δ : ℝ, 0 < δ ∧ δ ≤ timeRadius verticalBudget ∧
      ∃ K : Slot → ℝ, (∀ s, 0 ≤ K s) ∧
      ∃ Y : Slot → Record R × ℂ → C(Segment, Record d.radius),
      ∀ s : Slot,
        tangentAction (leftGenerator s) (rightGenerator s) = verticalFrame s ∧
        DomainOn d N (leftGenerator s) (rightGenerator s) (hD s) (hF s) δ (K s) (Y s) ∧
        ∀ (X : Record R) (z : ℂ), ‖z‖ < δ → ∀ p : RecordPolynomial,
          HasDerivAt (fun w => evaluation d.radius
            (verticalStep d (leftGenerator s) (rightGenerator s) (hD s) (hF s) X w) p)
            (evaluation d.radius
              (verticalStep d (leftGenerator s) (rightGenerator s) (hD s) (hF s) X z)
              (direction (verticalIndex s) p)) z := by
  classical
  have hR : 0 < R := d.source_pos
  have hN : 0 ≤ N := d.input_nonneg
  have hg (s : Slot) : ∃ hD : TraceFree (leftGenerator s),
      ∃ hF : TraceFree (rightGenerator s),
      tangentAction (leftGenerator s) (rightGenerator s) = verticalFrame s ∧
      ∀ (A M : ℝ) (d : StepDomain 2 A M R), d.radius * d.K^2 < R →
        ∀ (X : Record R) (z : ℂ), ‖z‖ < timeRadius verticalBudget → ∀ p : RecordPolynomial,
          HasDerivAt (fun w => evaluation d.radius
            (verticalStep d (leftGenerator s) (rightGenerator s) hD hF X w) p)
            (evaluation d.radius
              (verticalStep d (leftGenerator s) (rightGenerator s) hD hF X z)
              (direction (verticalIndex s) p)) z := by
    exact uniform_vertical_tenBasis_equation R hR verticalBudget verticalBudget_nonneg s
      (leftGenerator_bound s) (rightGenerator_bound s)
  choose hD hF hgen hODE using hg
  have hfamily (s : Slot) : ∃ r K : ℝ, 0 < r ∧ r ≤ timeRadius verticalBudget ∧ 0 ≤ K ∧
      ∃ Y : Record R × ℂ → C(Segment, Record d.radius),
        DomainOn d N (leftGenerator s) (rightGenerator s) (hD s) (hF s) r K Y := by
    exact exists_uniform_vertical_columns d hstrict verticalBudget N verticalBudget_nonneg hN
      (leftGenerator s) (rightGenerator s) (hD s) (hF s)
      (leftGenerator_bound s) (rightGenerator_bound s)
  choose r K hr _hrt hK Y hOn using hfamily
  let e : Slot ≃ Fin (Fintype.card Slot) := Fintype.equivFin Slot
  obtain ⟨δ, hδ, hδtime, hδr⟩ := OriginalCartanColumnExtension.finite_common_radius
    (Fintype.card Slot) (timeRadius verticalBudget)
    (timeRadius_pos verticalBudget verticalBudget_nonneg)
    (fun i => r (e.symm i)) (fun i => hr (e.symm i))
  have hle (s : Slot) : δ ≤ r s := by simpa only [Equiv.symm_apply_apply] using hδr (e s)
  refine ⟨hD, hF, δ, hδ, hδtime, K, hK, Y, ?_⟩
  intro s
  refine ⟨hgen s, domainOn_mono d N (leftGenerator s) (rightGenerator s)
    (hD s) (hF s) (Y s) (hOn s) (hle s), ?_⟩
  intro X z hz p
  exact hODE s horizontalBudget N d hstrict X z (hz.trans_le hδtime) p

end ProjectiveTwistorEinsteinGerms.OriginalSixVerticalUniformDomains
