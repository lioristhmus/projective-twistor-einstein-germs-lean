module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_5_an49_joint_position_readout_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_2_prescribed_stored_interfaces_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_3_section_spin_defs_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_6_calibrated_affine_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_ray_frame

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Set Filter Metric
open scoped Topology BigOperators

/-- Pass the position read from the fixed physical angular chart to a given
calibrated affine fiber whose reconstruction uses the same AN49 clock.
The two angle labels of the comparison may be different representatives
of the same physical sky point. -/
def T_h_5_an49_position_matches_calibrated_v1 : Prop :=
  ∀ {k : ℕ} (P : GenerationPresentation) (a : GenerationInput k)
    (W : CartanGenerationWitness k) (B : AnalyticGenerationNormalization k),
    IsCartanGenerationWitness P a W → IsLaunchAnalyticNormalization P a W B →
    ∀ p ∈ B.nearby, ∀ ε ∈ closedBall (0 : ℂ) B.Tc,
      let Y := B.Y p ε
      let S := B.ray p ε
      let S₀ := W.ray p ε
      S = normalizedTractorCompletion Y S₀ S →
      B.comparison p ε = an49Comparison B.D Y S₀.2.2.2.2.2.2.1 →
      ∀ (C : CalibratedAffineTuple K5Chart),
        match S with
        | (_, O, φ, _, _, Q, G, H, I, Ysec, Tr) =>
        (∀ᶠ x in 𝓝 (0 : MPt), ∀ a b z, AtlasSame O φ (C.Q x a b z) (Q x a b z)) →
        (∀ (E : MPt → Fin 6 → Bool → Bool → ℂ × ℂ → K5Chart → (Fin 6 → ℂ))
            (A : MPt → Fin 6 → Fin 6 → (MPt →L[ℂ] ℂ))
            (ιI ξ : MPt → (Fin 6 → ℂ)) (Hm : MPt → Matrix (Fin 6) (Fin 6) ℂ),
          (∀ᶠ x in 𝓝 (0 : MPt), IsRayFrameAt O φ Q G H I Ysec Tr E A ιI ξ Hm x) →
          ∀ᶠ x in 𝓝 (0 : MPt), ∀ (a b : Bool) (q : ℂ × ℂ) (i : K5Chart),
            AtlasInChart C.O (C.Q x a b q) i →
            let z := atlasCoord φ (C.Q x a b q) i
            (∑ l, ξ x l • E x l a b q i) =
              Ysec i z + C.tau x a b q i • ((an20ChartUnit Y i z)⁻¹ • Tr i z)) →
        ∀ᶠ x in 𝓝 (0 : MPt), ∀ i (q : ℂ × ℂ),
          let X := storedEval Y true x
          let u : H5PositionArg k := ((p,ε),(x,q))
          let z := h5AN49PositionPoint P W B i u
          let w := storedMoser Y i false z
          let e := P.physicalChart
          let F := W.frame p ε
          let γ := W.geodesic p ε
          let A₀ := W.parallelTractor p ε
          let φ₀ := hitTransition F γ W.timeRadius W.chartRadius e
          let E₀ := skyFrame F γ A₀ W.timeRadius W.chartRadius e φ₀
          z ∈ B.D.chart i →
          AtlasInChart C.O (C.Q x i.2 i.1 q) i →
          AtlasSame O φ (Q x i.2 i.1 q) (i,z) →
          AtlasSame S₀.2.1 S₀.2.2.1 (S₀.2.2.2.2.2.1 X (e i).1 (e i).2 (-q.1,-q.2)) (i,w) →
          ((∑ l, trX l • E₀ X l (e i).1 (e i).2 (-q.1,-q.2) i) =
            trX + h5AN49PositionClock P W B i u • ((an20ChartUnit Y i z)⁻¹ • tractorT e i w)) →
          C.tau x i.2 i.1 q i = h5AN49PositionClock P W B i u

end ProjectiveTwistorEinsteinGerms.Cards
end
