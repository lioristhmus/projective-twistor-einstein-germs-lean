module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_2_normalization_successor_v10
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
public import Mathlib.Analysis.Analytic.Constructions

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Filter
open scoped Topology

/-- K2 with parameters: the local inverse of the launch label, uniform in the amplitude. -/
def T_6_3_to7_launch_label_local_inverse_param : Prop :=
  ∀ {Y : ℂ → StoredRayTuple ℂ}, ∀ (i : K5Chart), ∀ {r : ℝ}, ∀ {q₀ : K5Dir}, (‖q₀‖ < r) → (∀ s : Fin 2, AnalyticAt ℂ
      (fun v : ℂ × (MPt × K5Dir) => Y v.1 (.graphDirectionInverse i s) v.2)
      ((0 : ℂ), ((0 : MPt), q₀))) → (∀ q : K5Dir, ‖q‖ < r → generationLaunchLabel (Y 0) i 0 q = (q 0, q 1)) → ∀ᶠ y : (ℂ × MPt) × K5Dir in 𝓝 (((0 : ℂ), (0 : MPt)), q₀),
      ∃ ψ : MPt → K5Dir, ψ y.1.2 = y.2 ∧ DifferentiableAt ℂ ψ y.1.2 ∧
        ∀ᶠ x in 𝓝 y.1.2, generationLaunchLabel (Y y.1.1) i x (ψ x) =
          generationLaunchLabel (Y y.1.1) i y.1.2 y.2

end ProjectiveTwistorEinsteinGerms.Cards
