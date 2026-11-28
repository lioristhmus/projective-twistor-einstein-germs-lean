module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_3_launch_group_interfaces_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_jet_truncation
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_jet_holomorphic
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Analytic.Constructions

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Filter
open scoped Topology

/-- `startJet` from the jets of the forward Moser maps and of the forward evaluation. -/
def T_6_3_tr3_start_jet_of_components : Prop :=
  ∀ {P : GenerationPresentation}, ∀ {N : ℕ}, ∀ {YF : ℂ → StoredRayTuple ℂ}, ∀ {YB : ℂ → StoredRayTuple ℂ}, ∀ {i : K5Chart}, ∀ {z₀ : P9Pt}, (∀ s, AnalyticAt ℂ (fun v : ℂ × P9Pt => YF v.1 (.moser i false s) v.2) ((0 : ℂ), z₀)) → (∀ s, AnalyticAt ℂ (fun v : ℂ × P9Pt => YB v.1 (.moser i false s) v.2) ((0 : ℂ), z₀)) → (∀ s, AnalyticAt ℂ (fun v : ℂ × MPt => YF v.1 (.evaluation false s) v.2)
      ((0 : ℂ), hitBase (P.physicalChart i) (storedMoser (YF 0) i false z₀))) → (∀ s, AnalyticAt ℂ (fun v : ℂ × MPt => YB v.1 (.evaluation false s) v.2)
      ((0 : ℂ), hitBase (P.physicalChart i) (storedMoser (YF 0) i false z₀))) → (∀ᶠ z in 𝓝 z₀, ∀ s, jetTrunc N (fun ε => YF ε (.moser i false s) z) =
      jetTrunc N (fun ε => YB ε (.moser i false s) z)) → (∀ᶠ x in 𝓝 (hitBase (P.physicalChart i) (storedMoser (YF 0) i false z₀)), ∀ s,
      jetTrunc N (fun ε => YF ε (.evaluation false s) x) =
        jetTrunc N (fun ε => YB ε (.evaluation false s) x)) → ∀ᶠ z in 𝓝 z₀, ∀ k ≤ N, ampTaylorCoeff (fun ε =>
      launchRayStart P (YF ε) i z - launchRayStart P (YB ε) i z) k = 0

end ProjectiveTwistorEinsteinGerms.Cards
