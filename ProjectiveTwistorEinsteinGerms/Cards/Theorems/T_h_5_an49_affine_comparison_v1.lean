module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_3_section_spin_defs_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_2_an49_swap_ray_defs_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_2_an20_clock_ray_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_2_normalization_successor_v10
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_8_1_prop81_interfaces_v1

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Set Filter Metric
open scoped Topology

/-- The clock-calibrated translation vector in the actual normalized chart.
This is the chart vector of the same pulled-back bundle. -/
def h5AN49ClockTranslation (Y : StoredRayTuple ℂ) (S : RayTuple K5Chart) :
    K5Chart → P9Pt → (Fin 6 → ℂ) :=
  fun i z => (an20ChartUnit Y i z)⁻¹ • S.2.2.2.2.2.2.2.2.2.2 i z

/-- For the actual same-chart AN49 normalization, the physical clock
calibration is contact dual. On the same marked sky chart its germ is
the already selected contact-dual translation frame. -/
def T_h_5_an49_affine_comparison_v1 : Prop :=
  ∀ {k : ℕ} (P : GenerationPresentation) (a : GenerationInput k) (W : CartanGenerationWitness k)
    (B : AnalyticGenerationNormalization k) (p : GenerationParam k),
    IsCartanGenerationWitness P a W → IsLaunchAnalyticNormalization P a W B →
    p ∈ B.nearby →
    let Y := B.Y p 1
    let S := B.ray p 1
    let S₀ := W.ray p 1
    S = normalizedTractorCompletion Y S₀ S →
    B.comparison p 1 = an49Comparison B.D Y S₀.2.2.2.2.2.2.1 →
    (∀ i, ∀ z ∈ B.D.chart i, storedMoser Y i false z ∈ S₀.1 i) →
    ∀ V Tcal, IsContactDualTranslation S V Tcal →
      IsContactDualTranslation S V (h5AN49ClockTranslation Y S) ∧
      match S with
      | (_, O, φ, _, _, Q, _, _, _, _, _) =>
        ∀ (a₀ b₀ : Bool) (z₀ : ℂ × ℂ) (i : K5Chart),
          AtlasInChart O (Q 0 a₀ b₀ z₀) i → atlasCoord φ (Q 0 a₀ b₀ z₀) i ∈ V i →
          Tcal i =ᶠ[𝓝 (atlasCoord φ (Q 0 a₀ b₀ z₀) i)] h5AN49ClockTranslation Y S i

end ProjectiveTwistorEinsteinGerms.Cards
end
