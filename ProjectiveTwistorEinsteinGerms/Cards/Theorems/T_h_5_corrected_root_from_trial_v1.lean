module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_5_executed_clock_preservation_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_3_section_spin_defs_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_2_prescribed_stored_interfaces_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_9_prefix_defs_v1

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Set Filter
open scoped Topology

/-- The actual pre-correction obstruction at order N+1 and the newly read
corrected root belong to one execution. The analytic optical density and
normalized finite root are compared through the same finite output, and
the optical components agree on the stored sky cores. -/
def T_h_5_corrected_root_from_trial_v1 : Prop :=
  ∀ {k : ℕ} (P : GenerationPresentation) (a : GenerationInput k)
    (E : Sec5ExecutionTranscript k) (F : FiniteGenerationNormalization k)
    (W : CartanGenerationWitness k) (B : AnalyticGenerationNormalization k),
    IsGenerationPresentation P → IsGenerationInput a → HasFixedRuleSec5Transcript P a E →
    IsCartanGenerationWitness P a W → IsFullFiniteSourceNormalizationV2 P a E F →
    HasFiniteSixComponentSectionProlongation P a E F →
    IsLaunchAnalyticNormalization P a W B → StoredTupleAgreementStrictV2 a F B →
    (∀ p ∈ F.nearby, ∀ N, HasH5ExecutedClockPreservationAt P a E N p) →
    ∀ p ∈ storedJetComparisonBase F B, ∀ N : ℕ,
      let M := N + 1
      let σB := fun ε => B.Y p ε (.density false)
      let χB := fun ε => storedEval (B.Y p ε) true
      let gB := fun ε => generationAuxMetric (B.Y p ε) (W.metric p ε)
      HasH5ExecutedClockPreservationAt P a E N p ∧
      ∃ (L : FiniteSourceMetricLift) (A : FinitePhysicalRayFlow)
        (S : ℂ → RayTuple K5Chart) (Y : ℂ → StoredRayTuple ℂ),
        IsFiniteSixComponentProlongationWitness P a E F M p L A S Y ∧
        IsFiniteRehitCauchyPushforward (E.stage M p) L Y S ∧
        (∀ s x, x ∈ StoredSkyCore s →
          F.X M p s x = jetTrunc M (fun ε => Y ε s x) ∧
          F.X M p s x = jetTrunc M (fun ε => B.Y p ε s x)) ∧
        ∃ r : ℝ, 0 < r ∧ r ≤ (F.domain M p).pointRadius ∧ r ≤ B.D.pointRadius ∧
          (∀ ε ∈ Metric.closedBall (0 : ℂ) B.Tc, σB ε 0 = 1) ∧
          ∀ x ∈ Metric.ball (0 : MPt) r,
            let σF := fun ε => Y ε (.density false)
            let gF := fun ε => generationAuxMetric (Y ε) (L.metric ε)
            F.X M p (.density false) x = jetTrunc M (fun ε => σB ε x) ∧
            jetTrunc M (fun ε => σF ε x) = jetTrunc M (fun ε => σB ε x) ∧
            (∀ q : Fin 6,
              jetTrunc M (fun ε => normalProlongationI (gF ε) (σF ε) x q) =
                jetTrunc M (fun ε => normalProlongationI (gB ε) (σB ε) x q)) ∧
            (∀ ε ∈ Metric.closedBall (0 : ℂ) B.Tc,
              HasSameAuxiliaryWholeSectionAt (χB ε) (W.metric p ε) (σB ε) (ε * a.label p) x ∧
              normalProlongationLambda (gB ε) (σB ε) x = ε * a.label p) ∧
            ∀ q : Fin 6,
              HasSum (ampTaylorCoeff (fun ε => normalProlongationI (gB ε) (σB ε) x q))
                (normalProlongationI (gB 1) (σB 1) x q)

end ProjectiveTwistorEinsteinGerms.Cards
end
