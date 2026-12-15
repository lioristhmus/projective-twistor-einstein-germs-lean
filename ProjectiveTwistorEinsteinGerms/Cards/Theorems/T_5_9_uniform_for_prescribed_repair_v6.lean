module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_9_noncircular_trial_defs_v1

/-!
For the supplied repair presentation, the family-uniform fixed-rule §5 transcript carries the restriction
of each corrected graph and density to its predecessor.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Set
open scoped Topology

def T_5_9_uniform_for_prescribed_repair_v6 : Prop :=
  ∀ P : GenerationPresentation,
    IsP59RepairPresentation P →
    ∀ {k : ℕ} (a : GenerationInput k), IsGenerationInput a →
      ∃ (E : Sec5ExecutionTranscript k) (U : Set (GenerationParam k)),
        IsOpen U ∧ a.retained ⊆ U ∧ closure U ⊆ a.base ∧ IsCompact (closure U) ∧
        HasFamilyUniformSec5TranscriptV2 P a E ∧
        HasSec5TranscriptSupplementCore P a E ∧
        (∀ N : ℕ, ∃ (δ R rPt rDir η : ℝ),
          IsFamilyUniformStageData P a U δ R rPt rDir η (fun p => (E.stage N p, E.readout N p))) ∧
        (∀ p ∈ U,
          (∀ i j, P.independent i j → ∀ z ∈ (E.stage 1 p).overlap j i,
            (E.zeroLift 0 p).logCoeff i j 1 z = p59FirstLiftLog (a.input p) i j z) ∧
          ∀ N : ℕ,
            (∀ x ∈ Metric.ball (0 : MPt) (E.trialReadout N p).pointRadius,
              (∀ i (q : K5Dir), ‖q‖ < (E.trialReadout N p).directionRadius →
                residue (N + 1) ((E.trial N p).graph i x q) = ft2FlatScalar i x q) ∧
              ∀ a₁ b₁ : Bool,
                (E.trial N p).graph (false, false) x ![if a₁ then 1 else 0, if b₁ then 1 else 0] =
                  algebraMap ℂ _ (ft2FlatScalar (false, false) x ![if a₁ then 1 else 0, if b₁ then 1 else 0])) ∧
            (∀ i j,
              (∀ q : Fin 5, JetHolomorphicOn (N + 1) (fun z => (E.zeroLift N p).point i j z q)
                ((E.stage (N + 1) p).overlap i j)) ∧
              ∀ z ∈ (E.stage (N + 1) p).overlap i j,
                (fun q => residue (N + 1) ((E.zeroLift N p).point i j z q)) = k5Transition i j z)) ∧
        (∀ p ∈ U, ∀ N : ℕ, HasNonCircularSec5TrialStageAt P a E N p) ∧
        ∀ p ∈ U, ∀ N : ℕ,
          (∀ x ∈ Metric.ball (0 : MPt) (E.readout (N + 1) p).pointRadius, ∀ i : K5Chart,
            ∀ q ∈ Metric.ball (0 : K5Dir) (E.readout (N + 1) p).directionRadius,
              restriction N ((E.stage (N + 1) p).graph i x q) = (E.stage N p).graph i x q) ∧
          ∀ x : MPt, restriction N ((E.stage (N + 1) p).density x) = (E.stage N p).density x

end ProjectiveTwistorEinsteinGerms.Cards

end
