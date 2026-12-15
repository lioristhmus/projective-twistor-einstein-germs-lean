module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_5_vertical_density_evaluation_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_2_normalization_successor_v10

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Set Filter
open scoped Topology

/-- Read the auxiliary velocity of the same stored optical ray in the
physical density frame of its actual calibrated compact lift. The incidence
agreement is the restriction condition of the calibrated source construction.
The recovered physical metric in these coordinates is derived from the actual
base map of the normalization. -/
def T_h_5_an49_vertical_density_readout_v1 : Prop :=
  ∀ {k : ℕ} (P : GenerationPresentation) (a : GenerationInput k)
    (W : CartanGenerationWitness k) (B : AnalyticGenerationNormalization k),
    IsCartanGenerationWitness P a W → IsLaunchAnalyticNormalization P a W B →
    ∀ p ∈ B.nearby, ∀ ε ∈ Metric.closedBall (0 : ℂ) B.Tc,
      let Y := B.Y p ε
      let S := B.ray p ε
      ∀ (C : CalibratedAffineTuple K5Chart) (g : MetricField),
        IsCalibratedAffineObject (ε * a.label p) C →
        CalibratedAffineRecovers C g → RayRecoversT S g →
        match S with
        | (_,O,φ,α,c,Q,_,_,_,_,_) =>
          (∀ i j, C.O i j ⊆ O i j) → C.phi = φ → C.alpha = α →
          (∀ᶠ x in 𝓝 (0 : MPt), ∀ a b q, AtlasSame O φ (C.Q x a b q) (Q x a b q)) →
          ∃ U₀ : Set MPt, IsOpen U₀ ∧ (0 : MPt) ∈ U₀ ∧
            (∀ x ∈ U₀, g x = ActualNonlinearMetricPullback.pullback (storedEval Y true) (W.metric p ε) x) ∧
            ∀ i j, ∀ z ∈ C.O i j,
              ∃ (a b : Bool) (X : ℂ → MPt) (w : ℂ → ℂ × ℂ) (e f : Fin 2 → P9Pt)
                (U : Set ℂ) (G : ℂ → Fin 2 → Fin 2 → ℂ) (F : ℂ → P57Matrix ℂ)
                (unit : ℂˣ) (si sj : P9Pt → P57State ℂ),
                let τ := Y (.hitTime i j) z
                let σ := Y (.density false)
                τ ∈ U ∧ IsTangentSkyGraph O φ α Q i z a b X w e f U G ∧
                IsOpticalFundamentalOn U (opticalPotential G) F ∧
                storedEval Y true (X 0) = hitBase (P.physicalChart i) (storedMoser Y i false z) ∧
                storedEval Y true (X τ) =
                  hitBase (P.physicalChart j) (storedMoser Y j false (φ i j z)) ∧
                (unit : ℂ) = c i j z ∧
                (∀ l, Y (.hit i j l) z = atlasCoord φ (Q (X τ) a b (w τ)) j l) ∧
                storedOptical Y i j false z =
                  opticalHitMatrix (fun _ : P9Pt => unit) (fun _ => τ) (fun s _ => F s) z ∧
                p57Column (si z) = opticalCauchyJet (σ ∘ X) 0 ∧
                p57Column (si z) = (fun q => Y (.cauchy i q) z) ∧
                p57Column (sj (φ i j z)) = (fun q => Y (.cauchy j q) (φ i j z)) ∧
                ∀ s ∈ U, X s ∈ U₀ → AtlasInChart C.O (C.Q (X s) a b (w s)) i →
                  h5VerticalDensityEval C g (X s) a b (w s) i = (σ (X s)) ^ 2 • deriv X s

end ProjectiveTwistorEinsteinGerms.Cards
end
