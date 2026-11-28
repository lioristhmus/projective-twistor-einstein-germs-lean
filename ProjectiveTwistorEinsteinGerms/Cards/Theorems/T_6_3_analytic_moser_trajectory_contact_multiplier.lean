module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_generation_interfaces_v2
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_jet_holomorphic
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_jet_truncation
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_3_launch_comparison_defs_v1
public import ProjectiveTwistorEinsteinGerms.Analysis.AnalyticPathComposition
public import ProjectiveTwistorEinsteinGerms.Analysis.AnalyticNonlinearVolterra
public import ProjectiveTwistorEinsteinGerms.Analysis.ActualNormalMetricFirstJet
public import ProjectiveTwistorEinsteinGerms.Analysis.ActualRadialNormalBridge
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM
public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import ProjectiveTwistorEinsteinGerms.Analysis.AnalyticMatrixInverse

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open AnalyticRadialLift Filter Set
open scoped Topology Interval
local notation "MoserPath" => C(Segment, P9Pt)
local notation "Covector" => (P9Pt →L[ℂ] ℂ)

/-- The full initialized trajectory for the prescribed field gives the
multiplicative contact identity on a joint parameter and spatial germ.
The multiplier is the exponential of the actual real scalar integral. -/
def T_6_3_analytic_moser_trajectory_contact_multiplier : Prop :=
  ∀ {U : Type}, ∀ [NormedAddCommGroup U], ∀ [NormedSpace ℂ U], ∀ [CompleteSpace U], ∀ (γ : U → P9Pt → Covector), ∀ (θ : ℂ → ℂ), ∀ (ν : ℂ), ∀ (Y : U × ℂ × P9Pt → P9Pt), ∀ (p : U), ∀ (z : P9Pt), ∀ (initial : Segment), ∀ (endpoint : Segment), (0 < (initial : ℝ)) → ((endpoint : ℝ) < 1) → ((initial : ℝ) ≤ (endpoint : ℝ)) → (θ ((initial : ℝ) : ℂ) = 0) → (∀ s : ℂ, AnalyticAt ℂ θ s) → (∀ s : ℝ, HasDerivAt (fun t : ℝ => θ (t : ℂ)) ν s) → (AnalyticAt ℂ (fun q : U × P9Pt => γ q.1 q.2) (p,z)) → (γ p z = 0) → (∀ s : Segment, AnalyticAt ℂ Y (p,((s : ℝ) : ℂ),z)) → (∀ s : Segment, Y (p,((s : ℝ) : ℂ),z) = 0) → (∀ s : Segment, HasFDerivAt (fun w => Y (p,((s : ℝ) : ℂ),w)) (0 : P9Pt →L[ℂ] P9Pt) z) → (∀ s : Segment, ∀ᶠ q in 𝓝 (p,((s : ℝ) : ℂ),z),
      let α := generationMoserPathForm (γ q.1) (θ q.2.1)
      α q.2.2 (Y q) = 0 ∧
      ∀ w, α q.2.2 w = 0 → formDeriv α q.2.2 (Y q) w = -(ν * γ q.1 q.2.2 w)) → ∃ (Φ : U × P9Pt → MoserPath) (m : U × P9Pt → ℂ),
      AnalyticAt ℂ Φ (p,z) ∧ Φ (p,z) = ContinuousMap.const Segment z ∧
      (∀ s : Segment, HasFDerivAt (fun w => Φ (p,w) s) (ContinuousLinearMap.id ℂ P9Pt) z) ∧
      (∀ᶠ q in 𝓝 (p,z), ∀ s : Segment, Φ q s = q.2 +
        (∫ t in (initial : ℝ)..(s : ℝ),
          Y (q.1, ((Set.projIcc 0 1 zero_le_one t : ℝ) : ℂ),
            Φ q (Set.projIcc 0 1 zero_le_one t)))) ∧
      AnalyticAt ℂ m (p,z) ∧
      ∀ᶠ q in 𝓝 (p,z),
        m q = contactMoserMultiplier (initial : ℝ)
          (fun t => contactMoserRate (γ q.1) (θ (t : ℂ)) ν
            (fun w => Y (q.1,(t : ℂ),w)) (Φ q (Set.projIcc 0 1 zero_le_one t)))
          (endpoint : ℝ) ∧ m q ≠ 0 ∧
        (∀ w : P9Pt, generationMoserPathForm (γ q.1) (θ ((endpoint : ℝ) : ℂ))
          (Φ q endpoint) (fderiv ℂ (fun x => Φ (q.1,x) endpoint) q.2 w) =
            m q * k5AlphaCLM q.2 w)

end ProjectiveTwistorEinsteinGerms.Cards
