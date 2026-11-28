module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Analytic.Basic
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_jet_truncation
public import Mathlib.Analysis.Calculus.FDeriv.Basic

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Amplitude Filter
open scoped Topology

/-- Internal auxiliary card (Lemma 5.1). An equality of retained point jets near a source point also identifies
all retained spatial tangent jets there, including those of a stored inverse. -/
def T_5_1_spatial_derivative_trunc_eq_of_point_germ : Prop :=
  ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] (N : ℕ) (F G : ℂ × E → ℂ) (x v : E),
    (AnalyticAt ℂ F (0,x)) →
    (AnalyticAt ℂ G (0,x)) →
    ((fun y => jetTrunc N (fun ε => F (ε,y))) =ᶠ[𝓝 x]
      (fun y => jetTrunc N (fun ε => G (ε,y)))) →
    (jetTrunc N (fun ε => fderiv ℂ (fun y => F (ε,y)) x v) =
    jetTrunc N (fun ε => fderiv ℂ (fun y => G (ε,y)) x v))

end ProjectiveTwistorEinsteinGerms.Cards
