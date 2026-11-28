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

/-- K1 for one amplitude on the set `x ∈ B(0, pointRadius)`, `‖E⁻¹x‖ < R/5`. -/
def T_6_3_to7_launch_finite_sky_labels_on : Prop :=
  ∀ {P : GenerationPresentation}, ∀ {D : GenerationDomains}, ∀ {Y : StoredRayTuple ℂ}, ∀ {Λ : ℂ}, ∀ {g : MetricField}, ∀ {F : Point → Matrix Index Index ℂ}, ∀ {γ : Point → Point → ℂ → Point}, ∀ {Atr : Point → Point → ℂ → Matrix (Fin 6) (Fin 6) ℂ}, ∀ {ρ₀ : ℝ}, ∀ {R : ℝ}, ∀ {K : ℝ}, ∀ {T : ℝ}, ∀ {normalized : RayTuple K5Chart}, (IsHitFlowData g F γ ρ₀ R K T) → (IsHitTransition F γ T R P.physicalChart (hitTransition F γ T R P.physicalChart)) → (IsPrescribedMoser P
      (generationRayForms (generationRayTupleWithFrame P Λ g F γ Atr R T)) D Y) → (IsLaunchChartNormalization P D Y
      (generationRayTupleWithFrame P Λ g F γ Atr R T) normalized) → (IsStoredRayGeometry D Y normalized) → (IsPushedForwardSkies D Y (generationRayTupleWithFrame P Λ g F γ Atr R T) normalized) → (IsConjugateNormalizedOverlaps D Y
      (generationRayTupleWithFrame P Λ g F γ Atr R T) normalized) → match normalized with
    | (_, O, φ, _, _, Q, _, _, _, _, _) =>
      ∀ x ∈ Metric.ball (0 : MPt) D.pointRadius, ‖storedEval Y true x‖ < R / 5 →
        IsSkyChartCompatible O φ (Q x) ∧
          ∀ a b u a' b' u', AtlasSame O φ (Q x a b u) (Q x a' b' u') →
            P1P1Same a b u a' b' u'

end ProjectiveTwistorEinsteinGerms.Cards
