module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_3_launch_group_interfaces_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_jet_truncation
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_3_amplitude_taylor
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Filter
open scoped Topology

/-- Statement of `tr2_launchRayJetAgreement_of_parts`. -/
def T_6_3_tr2_launch_ray_jet_agreement_of_parts : Prop :=
  ∀ {P : GenerationPresentation}, ∀ {N : ℕ}, ∀ {YF : ℂ → StoredRayTuple ℂ}, ∀ {YB : ℂ → StoredRayTuple ℂ}, ∀ {SF : ℂ → RayTuple K5Chart}, ∀ {SB : ℂ → RayTuple K5Chart}, ∀ {gF : ℂ → MetricField}, ∀ {gB : ℂ → MetricField}, ∀ {i : K5Chart}, ∀ {z : P9Pt}, ∀ {ρF : ℝ}, ∀ {ρB : ℝ}, ∀ {XF : ℂ → P9Pt → ℂ → MPt}, ∀ {XB : ℂ → P9Pt → ℂ → MPt}, (0 < ρF) → (0 < ρB) → (∀ᶠ y : ℂ × P9Pt in 𝓝 ((0 : ℂ), z),
      IsLaunchStoredRay P (YF y.1) (gF y.1) i y.2 ρF (XF y.1 y.2)) → (∀ᶠ y : ℂ × P9Pt in 𝓝 ((0 : ℂ), z),
      IsLaunchStoredRay P (YB y.1) (gB y.1) i y.2 ρB (XB y.1 y.2)) → (∀ u ∈ Metric.ball (0 : ℂ) ρF,
      AnalyticAt ℂ (fun y : ℂ × P9Pt × ℂ => XF y.1 y.2.1 y.2.2) ((0 : ℂ), z, u)) → (∀ u ∈ Metric.ball (0 : ℂ) ρB,
      AnalyticAt ℂ (fun y : ℂ × P9Pt × ℂ => XB y.1 y.2.1 y.2.2) ((0 : ℂ), z, u)) → (AnalyticAt ℂ
      (fun p : (ℂ × K5Dir) × MPt => launchRayField (YF p.1.1) (gF p.1.1) i p.1.2 p.2)
      (((0 : ℂ), launchRayAngle z), launchRayStart P (YF 0) i z)) → (AnalyticAt ℂ
      (fun p : (ℂ × K5Dir) × MPt => launchRayField (YB p.1.1) (gB p.1.1) i p.1.2 p.2)
      (((0 : ℂ), launchRayAngle z), launchRayStart P (YB 0) i z)) → (AnalyticAt ℂ (fun v : ℂ × P9Pt => launchRayStart P (YF v.1) i v.2) ((0 : ℂ), z)) → (AnalyticAt ℂ (fun v : ℂ × P9Pt => launchRayStart P (YB v.1) i v.2) ((0 : ℂ), z)) → (launchRayStart P (YB 0) i z = launchRayStart P (YF 0) i z) → (∀ (ρ : ℝ) (X : ℂ → P9Pt → ℂ → MPt), 0 < ρ →
      (∀ᶠ y : ℂ × P9Pt in 𝓝 ((0 : ℂ), z),
        IsLaunchStoredRay P (YF y.1) (gF y.1) i y.2 ρ (X y.1 y.2)) →
      ∀ᶠ y : ℂ × P9Pt in 𝓝 ((0 : ℂ), z), ∀ (x : ℂ → MPt) (U : Set ℂ),
        IsLaunchOpticsRay P (YF y.1) (SF y.1) (gF y.1) i y.2 x U →
          Set.EqOn x (X y.1 y.2) (U ∩ Metric.ball (0 : ℂ) ρ)) → (∀ (ρ : ℝ) (X : ℂ → P9Pt → ℂ → MPt), 0 < ρ →
      (∀ᶠ y : ℂ × P9Pt in 𝓝 ((0 : ℂ), z),
        IsLaunchStoredRay P (YB y.1) (gB y.1) i y.2 ρ (X y.1 y.2)) →
      ∀ᶠ y : ℂ × P9Pt in 𝓝 ((0 : ℂ), z), ∀ (x : ℂ → MPt) (U : Set ℂ),
        IsLaunchOpticsRay P (YB y.1) (SB y.1) (gB y.1) i y.2 x U →
          Set.EqOn x (X y.1 y.2) (U ∩ Metric.ball (0 : ℂ) ρ)) → (∀ᶠ w : K5Dir × MPt in 𝓝 (launchRayAngle z, launchRayStart P (YF 0) i z),
      ∀ k ≤ N, ampTaylorCoeff (fun ε => launchRayField (YF ε) (gF ε) i w.1 w.2 -
        launchRayField (YB ε) (gB ε) i w.1 w.2) k = 0) → (∀ᶠ z' in 𝓝 z, ∀ k ≤ N, ampTaylorCoeff (fun ε =>
      launchRayStart P (YF ε) i z' - launchRayStart P (YB ε) i z') k = 0) → LaunchRayJetAgreement P N YF YB SF SB gF gB i z

end ProjectiveTwistorEinsteinGerms.Cards
