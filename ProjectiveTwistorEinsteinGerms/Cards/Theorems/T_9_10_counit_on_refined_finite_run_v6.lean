module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_10_independent_rooted_source_counit_v1

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Amplitude Set Filter Metric
open scoped BigOperators Topology

/-- The counit at every specified independent input and slit root is preserved
when the finite lift is refined and the original unit is proved on that
refinement. Its analytic representative, operator, physical arrows and
chosen root are unchanged. The new finite equalities are proved afresh. -/
def T_9_10_counit_on_refined_finite_run_v6 : Prop :=
  ∀ {P : GenerationPresentation} (old : SameRootedSourceSelection P)
    (run : ∀ {k : ℕ} (a : GenerationInput k), IsGenerationInput a →
      Sec5ExecutionTranscript k × FiniteGenerationNormalization k),
    let pick : SameRootedSourceSelection P := { old with finite := @run }
    IsGenerationPresentation P →
    (∀ {k : ℕ} (a : GenerationInput k) (ha : IsGenerationInput a),
      HasSameRootedOriginalUnit P pick a ha) →
    ∀ (Λ : ℂ) {ι α : Type} (Q : IndependentOperatorTuple ι) (x : MPt → MPt)
      (R : H1LocalSlitProjectiveCalibrationV1 (α := α) (fun _ : MPt => Q) x),
      HasSameRootedIndependentCounitAt P old Λ Q x R →
      HasSameRootedIndependentCounitAt P pick Λ Q x R

end ProjectiveTwistorEinsteinGerms.Cards
end
