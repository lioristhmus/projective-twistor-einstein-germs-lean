module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_3_launch_group_interfaces_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_3_native_angle_hessian
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_3_optical_cauchy
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_3_optical_potential
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_3_optical_frame_algebra
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_jet_truncation
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_3_launch_comparison_defs_v1
public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Analytic.Composition
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.Analysis.Convex.PathConnected
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Analysis.Complex.CauchyIntegral

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Filter
open scoped Topology

/-- **Group 5, component `.optical i j false m n`.** For the successor normalizations (v009),
the germ comparisons of the multiplier (group 2) and of the hit time, and the native optical
agreement for every finite witness, give the germ comparison of the stored optical matrix
entry at every point of the compact overlap core. -/
def T_6_3_tp4_launch_optical_slices : Prop :=
  ∀ {k : ℕ}, ∀ {P : GenerationPresentation}, ∀ {a : GenerationInput k}, ∀ {E : Sec5ExecutionTranscript k}, ∀ {F : FiniteGenerationNormalization k}, ∀ {W : CartanGenerationWitness k}, ∀ {B : AnalyticGenerationNormalization k}, (IsLaunchFiniteSourceNormalization P a E F) → (IsLaunchAnalyticNormalization P a W B) → ∀ (N : ℕ), ∀ (p : GenerationParam k), (p ∈ storedJetComparisonBase F B) → ∀ (i : K5Chart), ∀ (j : K5Chart), ∀ (m : Fin 2), ∀ (n : Fin 2), ∀ (x : P9Pt), (x ∈ StoredSkyCore (.optical i j false m n)) → (F.X N p (.multiplier i j false) =ᶠ[𝓝 x]
      fun y => jetTrunc N (fun ε => B.Y p ε (.multiplier i j false) y)) → (F.X N p (.hitTime i j) =ᶠ[𝓝 x]
      fun y => jetTrunc N (fun ε => B.Y p ε (.hitTime i j) y)) → (∀ (L : FiniteSourceMetricLift) (A : FinitePhysicalRayFlow)
      (Q : ℂ → RayTuple K5Chart) (Y : ℂ → StoredRayTuple ℂ),
      TR4FiniteWitness P a E F N p L A Q Y →
        TP4NativeOpticalAgreement P N Y (B.Y p) Q (B.ray p) L.metric (W.metric p) i x) → F.X N p (.optical i j false m n) =ᶠ[𝓝 x]
      fun y => jetTrunc N (fun ε => B.Y p ε (.optical i j false m n) y)

end ProjectiveTwistorEinsteinGerms.Cards
