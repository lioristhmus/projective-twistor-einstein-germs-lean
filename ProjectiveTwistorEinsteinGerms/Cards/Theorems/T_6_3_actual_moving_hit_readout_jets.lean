module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_jet_truncation
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_canonical_ray
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_hit_atlas
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_germ_records
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_3_amplitude_taylor
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_jet_holomorphic
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_physical_hit_readout
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_3_spatial_taylor_slice
public import ProjectiveTwistorEinsteinGerms.Curvature.MultiParameterNativeJets
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Filter
open scoped Topology

/-- Read all five coordinates and the velocity factor of the two original
physical hits. The inverse radial frame is evaluated at each moving target
before truncation. Fixed-point frame equality is required only near the
common residue target. -/
def T_6_3_actual_moving_hit_readout_jets : Prop :=
  ∀ (N : ℕ), ∀ (c : Bool × Bool), ∀ (E : ℂ → Point → Matrix Index Index ℂ), ∀ (F : ℂ → Point → Matrix Index Index ℂ), ∀ (h : ℂ → PhysicalHitReadout), ∀ (k : ℂ → PhysicalHitReadout), (∀ ε, (h ε).frame = E ε) → (∀ ε, (k ε).frame = F ε) → (∀ᶠ ε in 𝓝 0, (h ε).valid c) → (∀ᶠ ε in 𝓝 0, (k ε).valid c) → (AnalyticAt ℂ (fun ε => (h ε).point) 0) → (AnalyticAt ℂ (fun ε => (k ε).point) 0) → (AnalyticAt ℂ (fun ε => deriv ((h ε).path (h ε).x (h ε).k) (h ε).time) 0) → (AnalyticAt ℂ (fun ε => deriv ((k ε).path (k ε).x (k ε).k) (k ε).time) 0) → (jetTruncVec N (fun ε => (h ε).point) = jetTruncVec N (fun ε => (k ε).point)) → (jetTruncVec N (fun ε => deriv ((h ε).path (h ε).x (h ε).k) (h ε).time) =
        jetTruncVec N (fun ε => deriv ((k ε).path (k ε).x (k ε).k) (k ε).time)) → (∀ i j, AnalyticAt ℂ (fun z : ℂ × Point => E z.1 z.2 i j) (0,(h 0).point)) → (∀ i j, AnalyticAt ℂ (fun z : ℂ × Point => F z.1 z.2 i j) (0,(h 0).point)) → (∀ᶠ y in 𝓝 (h 0).point, ∀ i j,
      jetTrunc N (fun ε => E ε y i j) = jetTrunc N (fun ε => F ε y i j)) → jetTruncVec N (fun ε => (h ε).w) = jetTruncVec N (fun ε => (k ε).w) ∧
      jetTrunc N (fun ε => (h ε).speed) = jetTrunc N (fun ε => (k ε).speed)

end ProjectiveTwistorEinsteinGerms.Cards
