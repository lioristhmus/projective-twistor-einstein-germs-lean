module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_generation_interfaces_v2
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_3_launch_comparison_defs_v1
public import ProjectiveTwistorEinsteinGerms.Analysis.AnalyticPathComposition
public import ProjectiveTwistorEinsteinGerms.Analysis.AnalyticNonlinearVolterra

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open AnalyticRadialLift Filter
open scoped Topology Interval
local notation "MoserPath" => C(Segment, P9Pt)

/-- Differentiate the actual primitive equation of the analytic trajectory
with respect to its initial condition. The same time evaluation of the
spatial Fréchet derivative solves the variational ODE. -/
def T_6_3_analytic_moser_trajectory_variation : Prop :=
  ∀ (Φ : P9Pt → MoserPath), ∀ (V : P9Pt → MoserPath), ∀ (Y : ℝ → P9Pt → P9Pt), ∀ (initial : Segment), ∀ (x : P9Pt), (DifferentiableAt ℂ Φ x) → (DifferentiableAt ℂ V x) → (∀ᶠ w in 𝓝 x, Φ w = ContinuousMap.const Segment w + moserPrimitiveFrom initial (V w) ∧
      ∀ t : Segment, V w t = Y (t : ℝ) (Φ w t)) → (∀ t ∈ Set.Ioo (0 : ℝ) 1,
      DifferentiableAt ℂ (Y t) (Φ x (Set.projIcc (0 : ℝ) 1 zero_le_one t))) → (let flow := fun t w => Φ w (Set.projIcc (0 : ℝ) 1 zero_le_one t)
    let J := fun t => fderiv ℂ (flow t) x
    flow (initial : ℝ) x = x ∧ J (initial : ℝ) = ContinuousLinearMap.id ℂ P9Pt ∧
      ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt (fun s => flow s x) (Y t (flow t x)) t ∧
        ∀ v : P9Pt, HasDerivAt (fun s => J s v) (fderiv ℂ (Y t) (flow t x) (J t v)) t)

end ProjectiveTwistorEinsteinGerms.Cards
