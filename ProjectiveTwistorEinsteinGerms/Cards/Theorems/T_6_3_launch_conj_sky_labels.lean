module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_2_normalization_successor_v10
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_sky_family
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_hit_atlas
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_holo_atlas

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields
open scoped Topology

/-- K1 from the conjugated overlaps: compatibility and label injectivity pass from the
physical sky at `E⁻¹x` to the normalized sky at `x`. -/
def T_6_3_launch_conj_sky_labels : Prop :=
  ∀ {P : GenerationPresentation}, ∀ {D : GenerationDomains}, ∀ {Y : StoredRayTuple ℂ}, ∀ {physical : RayTuple K5Chart}, ∀ {normalized : RayTuple K5Chart}, (IsPushedForwardSkies D Y physical normalized) → (IsLaunchChartNormalization P D Y physical normalized) → (IsConjugateNormalizedOverlaps D Y physical normalized) → (∀ j, ∀ z ∈ D.chart j, storedMoser Y j true (storedMoser Y j false z) = z) → match physical, normalized with
    | (U₀, O₀, φ₀, _, _, Q₀, _, _, _, _, _), (U, O, φ, _, _, Q, _, _, _, _, _) =>
      IsHoloAtlas 5 U₀ O₀ φ₀ → IsHoloAtlas 5 U O φ →
      ∀ x ∈ Metric.ball (0 : MPt) D.pointRadius,
        (IsSkyChartCompatible O₀ φ₀ (Q₀ (storedEval Y true x)) →
          IsSkyChartCompatible O φ (Q x)) ∧
        ((∀ a b u a' b' u',
            AtlasSame O₀ φ₀ (Q₀ (storedEval Y true x) a b u)
              (Q₀ (storedEval Y true x) a' b' u') → P1P1Same a b u a' b' u') →
          ∀ a b u a' b' u', AtlasSame O φ (Q x a b u) (Q x a' b' u') →
            P1P1Same a b u a' b' u')

end ProjectiveTwistorEinsteinGerms.Cards
