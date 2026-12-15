module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_7_1_ordinary_parameter_data_v1
public import ProjectiveTwistorEinsteinGerms.Analysis.AnalyticMatrixInverse
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Comp

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Filter Metric Set
open scoped Topology BigOperators Matrix

/-- Joint analytic representatives of the positive background metric germ.
The domain retains the given compact set and derivatives of every finite
order are the corresponding restrictions of the same representative. -/
def T_7_1_ordinary_parameter_metric_v1 : Prop :=
  ∀ {k : ℕ} {ι : Type} {Ω : Set (GenerationParam k)}
    (W : GenerationParam k → OrdinaryTuple ι),
    IsOrdinaryLineFamilyV4 Ω W →
    ∀ K : Set (GenerationParam k), IsCompact K → K ⊆ Ω →
      ∃ (U : Set (GenerationParam k)) (r : ℝ) (g : GenerationParam k → MetricField),
        IsOpen U ∧ K ⊆ U ∧ U ⊆ Ω ∧ 0 < r ∧
        (∀ i j, AnalyticOnNhd ℂ (fun y => g y.1 y.2 i j) (U ×ˢ ball (0 : MPt) r)) ∧
        (∀ p ∈ U, let Z := W p
          IsOrdinaryPhysicalScale Z.O Z.φ Z.ℓ Z.lam Z.aK Z.τ (g p) ∧
          ∀ h : MetricField, IsOrdinaryPhysicalScale Z.O Z.φ Z.ℓ Z.lam Z.aK Z.τ h →
            h =ᶠ[𝓝 (0 : MPt)] g p) ∧
        ∀ i j n, AnalyticOnNhd ℂ
          (fun y : GenerationParam k × MPt =>
            iteratedFDeriv ℂ n (fun s : GenerationParam k × MPt => g s.1 s.2 i j) y)
          (U ×ˢ ball (0 : MPt) r)

end ProjectiveTwistorEinsteinGerms.Cards
end
