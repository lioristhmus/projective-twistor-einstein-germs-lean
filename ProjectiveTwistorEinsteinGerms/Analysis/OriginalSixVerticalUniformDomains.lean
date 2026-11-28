module

public import ProjectiveTwistorEinsteinGerms.Analysis.OriginalUniformVerticalColumns
public import ProjectiveTwistorEinsteinGerms.Analysis.OriginalNativeCartanChart

/-!
All SIX actual native vertical basis flows share one positive time domain,
one numeric StepDomain and the same physical record target. The generators,
their trace-free certificates and record primitive equations are derived
from the original vertical basis. All data precede every initial record.
-/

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

abbrev Slot := Fin 3 ⊕ Fin 3

def leftGenerator (s : Slot) : SpinMatrix := alpha (LinearMap.toMatrix' (verticalFrame s))

def rightGenerator (s : Slot) : SpinMatrix := beta (LinearMap.toMatrix' (verticalFrame s))

theorem leftGenerator_bound (s : Slot) (i j : SpinIndex) :
    ‖leftGenerator s i j‖ ≤ verticalBudget := (verticalBudget_bounds s i j).1

theorem rightGenerator_bound (s : Slot) (i j : SpinIndex) :
    ‖rightGenerator s i j‖ ≤ verticalBudget := (verticalBudget_bounds s i j).2

/-- Source-only construction for all six actual vertical directions, before
all bounded original records. The same literal primitive label is retained. -/
theorem exists_six_vertical_uniform_domains (R N : ℝ) (hR : 0 < R) (hN : 0 ≤ N) :
    ∃ d : StepDomain 2 horizontalBudget N R,
      d.radius * d.K^2 < R ∧ OriginalNormalFiniteDomains.Normal d ∧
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
  obtain ⟨d, hstrict, hnormal⟩ := OriginalNormalFiniteDomains.nonempty_normal_strict_stepDomain
    2 horizontalBudget N R (by norm_num) horizontalBudget_nonneg hN hR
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
  refine ⟨d, hstrict, hnormal, hD, hF, δ, hδ, hδtime, K, hK, Y, ?_⟩
  intro s
  refine ⟨hgen s, domainOn_mono d N (leftGenerator s) (rightGenerator s)
    (hD s) (hF s) (Y s) (hOn s) (hle s), ?_⟩
  intro X z hz p
  exact hODE s horizontalBudget N d hstrict X z (hz.trans_le hδtime) p

end ProjectiveTwistorEinsteinGerms.OriginalSixVerticalUniformDomains
