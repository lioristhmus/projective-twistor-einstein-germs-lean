module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_sky_family
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_hit_atlas
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_holo_atlas_germ
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_generation_interfaces_v2
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_2_normalization_successor_v10
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_jet_truncation
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_3_amplitude_taylor
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_3_launch_group_interfaces_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_jet_holomorphic
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_3_launch_comparison_defs_v1
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Analysis.Convex.PathConnected

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Filter Metric
open scoped Topology

/-- The hit-time germ of Theorem 6.3 at a point of the compact model overlap, with `hV0`
discharged. Remaining hypotheses: the germs of groups 1 (`.moser`), 2 (`.contact`) and 3
(`.evaluation`), and the ray statement `ray`. -/
def T_6_3_tv_launch_hit_time_slices : Prop :=
  ∀ {k : ℕ}, ∀ {P : GenerationPresentation}, ∀ {a : GenerationInput k}, ∀ {E : Sec5ExecutionTranscript k}, ∀ {F : FiniteGenerationNormalization k}, ∀ {W : CartanGenerationWitness k}, ∀ {B : AnalyticGenerationNormalization k}, (IsLaunchFiniteSourceNormalization P a E F) → (IsCartanGenerationWitness P a W) → (IsLaunchAnalyticNormalization P a W B) → ∀ (N : ℕ), ∀ (p : GenerationParam k), (p ∈ storedJetComparisonBase F B) → (∀ (i : K5Chart) (j : Fin 5) (x : P9Pt), x ∈ StoredSkyCore (.moser i false j) →
      F.X N p (.moser i false j) =ᶠ[𝓝 x]
        fun y => jetTrunc N (fun ε => B.Y p ε (.moser i false j) y)) → (∀ (inv : Bool) (j : Index) (x : MPt), x ∈ StoredSkyCore (.evaluation inv j) →
      F.X N p (.evaluation inv j) =ᶠ[𝓝 x]
        fun y => jetTrunc N (fun ε => B.Y p ε (.evaluation inv j) y)) → (∀ (i j : K5Chart) (q : Fin 5) (x : P9Pt), x ∈ StoredSkyCore (.contact i j q) →
      F.X N p (.contact i j q) =ᶠ[𝓝 x]
        fun y => jetTrunc N (fun ε => B.Y p ε (.contact i j q) y)) → ∀ (i : K5Chart), ∀ (j : K5Chart), ∀ (x : P9Pt), (x ∈ StoredSkyCore (.hitTime i j)) → (∀ (L : FiniteSourceMetricLift) (A : FinitePhysicalRayFlow)
      (Q : ℂ → RayTuple K5Chart) (Y : ℂ → StoredRayTuple ℂ),
      TR4FiniteWitness P a E F N p L A Q Y →
        LaunchRayJetAgreement P N Y (B.Y p) Q (B.ray p) L.metric (W.metric p) i x) → F.X N p (.hitTime i j) =ᶠ[𝓝 x] fun y => jetTrunc N (fun ε => B.Y p ε (.hitTime i j) y)

end ProjectiveTwistorEinsteinGerms.Cards
