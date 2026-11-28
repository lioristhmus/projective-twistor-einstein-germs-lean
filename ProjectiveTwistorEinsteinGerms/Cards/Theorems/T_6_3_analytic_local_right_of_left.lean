module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_generation_interfaces_v2
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_jet_truncation
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_3_launch_comparison_defs_v1
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Filter Set
open scoped Topology

/-- A holomorphic left inverse on a neighborhood forces a right inverse
on an actual open target neighborhood in the same finite dimension. -/
def T_6_3_analytic_local_right_of_left : Prop :=
  ∀ {E : Type}, ∀ [NormedAddCommGroup E], ∀ [NormedSpace ℂ E], ∀ [FiniteDimensional ℂ E], ∀ [CompleteSpace E], ∀ (F : E → E), ∀ (J : E → E), ∀ (a : E), (AnalyticAt ℂ F a) → (AnalyticAt ℂ J (F a)) → (∀ᶠ x in 𝓝 a, J (F x) = x) → ∀ᶠ y in 𝓝 (F a), F (J y) = y

end ProjectiveTwistorEinsteinGerms.Cards
