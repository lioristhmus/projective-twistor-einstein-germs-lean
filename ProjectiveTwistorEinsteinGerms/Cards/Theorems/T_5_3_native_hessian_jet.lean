module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_3_native_angle_hessian
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_jet_truncation
public import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

@[expose] public section
noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Amplitude Filter Set
open scoped Topology

/-- Take the Hessian in the same fixed directions on each amplitude slice.
Its jet is forced by the retained scalar graph coefficients on the spatial
neighborhood, including the highest retained coefficient. -/
def T_5_3_native_hessian_jet : Prop :=
  ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] (N : ℕ) (V : Set (E × K5Dir)) {r : ℝ},
    (0 < r) →
    (IsOpen V) →
    ∀ (G H : ℂ × (E × K5Dir) → ℂ),
    (AnalyticOnNhd ℂ G (Metric.ball (0 : ℂ) r ×ˢ V)) →
    (AnalyticOnNhd ℂ H (Metric.ball (0 : ℂ) r ×ˢ V)) →
    (∀ u ∈ V, jetTrunc N (fun ε => G (ε,u)) = jetTrunc N (fun ε => H (ε,u))) →
    ∀ (p : E × K5Dir),
    (p ∈ V) →
    ∀ (a b : Fin 2),
    (jetTrunc N (fun ε => nativeAngleHessian (fun q => G (ε,p.1,q)) p.2 a b) =
    jetTrunc N (fun ε => nativeAngleHessian (fun q => H (ε,p.1,q)) p.2 a b))

end ProjectiveTwistorEinsteinGerms.Cards
