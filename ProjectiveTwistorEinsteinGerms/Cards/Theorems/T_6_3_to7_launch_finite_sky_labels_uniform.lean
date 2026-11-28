module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_2_normalization_successor_v10
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_sky_family
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_hit_atlas
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_holo_atlas

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter
open scoped Topology

/-- K1 for the finite witness, uniform in the amplitude: for `(ε, x)` near `(0, 0)` the
normalized sky `Q_ε(x)` is chart compatible and injective on labels. The hypotheses are those of
`launchFiniteSkyLabelsGerm` (v028; the ten conjuncts of v008 as they stand), the continuity of
the stored evaluation inverse in `(ε, x)` at `(0, 0)` and its value `0` there. -/
def T_6_3_to7_launch_finite_sky_labels_uniform : Prop :=
  ∀ {P : GenerationPresentation}, ∀ {Λ : ℂ}, ∀ {N : ℕ}, ∀ {D : GenerationDomains}, ∀ {L : FiniteSourceMetricLift}, ∀ {A : FinitePhysicalRayFlow}, ∀ {Y : ℂ → StoredRayTuple ℂ}, ∀ {normalized : ℂ → RayTuple K5Chart}, (HasCommonSkyBuffer D) → (IsLaunchFiniteMetricTransport N P Λ D L A) → (∀ᶠ ε in 𝓝 (0 : ℂ),
      IsPrescribedMoser P (generationRayForms (generationPhysicalRay P Λ L A ε)) D (Y ε) ∧
      IsLaunchChartNormalization P D (Y ε) (generationPhysicalRay P Λ L A ε) (normalized ε) ∧
      IsPrescribedAuxiliaryMetric D (Y ε) (L.metric ε) ∧
      IsStoredRayGeometry D (Y ε) (normalized ε) ∧
      IsLaunchFreshStoredOptics P D (Y ε) (normalized ε) (L.metric ε) ∧
      IsActualCentralStorage D (Y ε) (normalized ε) ∧
      IsPushedForwardSkies D (Y ε) (generationPhysicalRay P Λ L A ε) (normalized ε) ∧
      IsConjugateNormalizedOverlaps D (Y ε) (generationPhysicalRay P Λ L A ε) (normalized ε) ∧
      CentralDirectionStorage (Y ε) ∧ CentralHitTimeStorage D (Y ε)) → (ContinuousAt (fun v : ℂ × MPt => storedEval (Y v.1) true v.2)
      ((0 : ℂ), (0 : MPt))) → (storedEval (Y 0) true 0 = 0) → ∀ᶠ w : ℂ × MPt in 𝓝 ((0 : ℂ), (0 : MPt)), match normalized w.1 with
      | (_, O, φ, _, _, Q, _, _, _, _, _) =>
        IsSkyChartCompatible O φ (Q w.2) ∧
          ∀ a b u a' b' u', AtlasSame O φ (Q w.2 a b u) (Q w.2 a' b' u') →
            P1P1Same a b u a' b' u'

end ProjectiveTwistorEinsteinGerms.Cards
