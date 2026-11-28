module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_1_contact_lifts
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_jet_truncation
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_canonical_ray
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_3_amplitude_taylor
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_germ_records
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_jet_holomorphic
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_3_spatial_taylor_slice
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import ProjectiveTwistorEinsteinGerms.Curvature.MultiParameterNativeJets

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Amplitude Filter Set Metric
open scoped Topology

/-- From field jets to genuine time-one jets for the analytic families of
initialized paths. The common state domain and the uniform Gronwall constants
come from compactness of the real time interval at the marked trajectory. -/
def T_6_3_real_moser_path_endpoint_jets : Prop :=
  ∀ (N : ℕ), ∀ (V : ℂ × (ℂ × P9Pt) → P9Pt), ∀ (W : ℂ × (ℂ × P9Pt) → P9Pt), ∀ (z : P9Pt), (∀ t ∈ Icc (0:ℝ) 1, AnalyticAt ℂ V (0,(t:ℂ),z) ∧ AnalyticAt ℂ W (0,(t:ℂ),z)) → (∀ t ∈ Icc (0:ℝ) 1, ∀ᶠ q : ℂ × P9Pt in 𝓝 ((t:ℂ),z),
      jetTruncVec N (fun ε => V (ε,q)) = jetTruncVec N (fun ε => W (ε,q))) → ∀ (Φ : ℂ × P9Pt → C(Icc (0:ℝ) 1,P9Pt)), ∀ (Ψ : ℂ × P9Pt → C(Icc (0:ℝ) 1,P9Pt)), ∀ (clock : ℝ → Icc (0:ℝ) 1), (AnalyticAt ℂ Φ (0,z)) → (AnalyticAt ℂ Ψ (0,z)) → (Φ (0,z) = ContinuousMap.const _ z ∧ Ψ (0,z) = ContinuousMap.const _ z) → (∀ᶠ q : ℂ × P9Pt in 𝓝 (0,z), Φ q (clock 0) = q.2 ∧ Ψ q (clock 0) = q.2 ∧
      ∀ t ∈ Icc (0:ℝ) 1, HasDerivWithinAt (fun s => Φ q (clock s)) (V (q.1,(t:ℂ),Φ q (clock t))) (Icc 0 1) t ∧
        HasDerivWithinAt (fun s => Ψ q (clock s)) (W (q.1,(t:ℂ),Ψ q (clock t))) (Icc 0 1) t) → ∀ᶠ x in 𝓝 z, ∀ t ∈ Icc (0:ℝ) 1, jetTruncVec N (fun ε => Φ (ε,x) (clock t)) =
      jetTruncVec N (fun ε => Ψ (ε,x) (clock t))

end ProjectiveTwistorEinsteinGerms.Cards
