module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_3_milestone_interfaces_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_3_section_spin_defs_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_f_1_microdiff_algebra_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Set Filter
open scoped Topology

/-- The analytic normalized phase and the phase of the same finite re-hit
witness have identical six component jets on open neighborhoods of the
marked overlap. The comparison uses the actual forward multiplier in
both phases and is valid on each nonzero radial fiber. -/
def T_9_7_selected_normalized_phase_agrees_analytic_v1 : Prop :=
  ∀ {k : ℕ} (P : GenerationPresentation) (a : GenerationInput k) (E : Sec5ExecutionTranscript k)
    (F : FiniteGenerationNormalization k) (W : CartanGenerationWitness k)
    (B : AnalyticGenerationNormalization k) (N : ℕ) (p : GenerationParam k)
    (L : FiniteSourceMetricLift) (A : FinitePhysicalRayFlow)
    (S : ℂ → RayTuple K5Chart) (Y : ℂ → StoredRayTuple ℂ),
    IsFullFiniteSourceNormalizationV2 P a E F →
    IsLaunchAnalyticNormalization P a W B → StoredTupleAgreementStrictV2 a F B →
    p ∈ storedJetComparisonBase F B →
    IsFiniteSixComponentProlongationWitness P a E F N p L A S Y →
    ∀ i j z, CompactModelSkyOverlap i j z →
    ∀ᶠ y in 𝓝 z, ∀ q ∈ f1ConicSector, f1PhaseToContact q = y →
      let finite := fun ε => f1ContactSymplect (storedPoint (Y ε) i j)
        (Y ε (.multiplier i j false))
      let analytic := fun ε => f1ContactSymplect (storedPoint (B.Y p ε) i j)
        (B.Y p ε (.multiplier i j false))
      AnalyticAt ℂ (fun v : ℂ × F1PhasePt => finite v.1 v.2) (0,q) ∧
      AnalyticAt ℂ (fun v : ℂ × F1PhasePt => analytic v.1 v.2) (0,q) ∧
      (∀ l : Fin 3, jetTrunc N (fun ε => (finite ε q).1 l) = jetTrunc N (fun ε => (analytic ε q).1 l)) ∧
      ∀ l : Fin 3, jetTrunc N (fun ε => (finite ε q).2 l) = jetTrunc N (fun ε => (analytic ε q).2 l)

end ProjectiveTwistorEinsteinGerms.Cards

end
