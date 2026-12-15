module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_7_1_ordinary_parameter_data_v1
public import ProjectiveTwistorEinsteinGerms.Analysis.AnalyticMatrixInverse
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Comp

public import ProjectiveTwistorEinsteinGerms.Spinor.SpinTransportProduct

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Filter Metric Set
open scoped Topology BigOperators Matrix

/-- Joint second spin lift on the ordinary correspondence space.
M represents the push-forward of a common marked frame. In each fibre
it factors through an incidence frame E, with no regularity in q
assumed of E, A, B or of the chosen calibration. -/
def T_7_1_second_spin_germ_v4 : Prop :=
  ∀ {k : ℕ} {ι : Type} {Ω : Set (GenerationParam k)}
    (W : GenerationParam k → OrdinaryTuple ι), IsOrdinaryLineFamilyV4 Ω W →
    ∀ p ∈ Ω, ∀ (χ : GenerationParam k × MPt → MPt)
      (M : GenerationParam k × MPt → Matrix Index Index ℂ)
      (B : GenerationParam k → MPt → Matrix SpinIndex SpinIndex ℂ),
      AnalyticAt ℂ χ (p,0) →
      (∀ i j, AnalyticAt ℂ (fun t => M t i j) (p,0)) →
      (∀ᶠ q in 𝓝 p, let Z := W q
        χ (q,0) = 0 ∧ B q 0 = 1 ∧ (∀ i j, ContinuousAt (fun x => B q x i j) 0) ∧
        ∀ᶠ x in 𝓝 (0 : MPt),
          ∃ (E : Matrix Index Index ℂ) (A : Matrix SpinIndex SpinIndex ℂ)
            (u : SpinIndex → Bool → ℂ → ι → (Fin 3 → ℂ)) (l : Bool → ℂ → ι → ℂ),
            A.det = 1 ∧ (B q x).det = 1 ∧ M (q,x) = E * SpinTransportProduct.productMatrix A (B q x) ∧
            IsOrdinaryMarking Z.O Z.φ (fun y => Z.ℓ (χ (q,x) + E.mulVec y)) u ∧
            IsLineCentralCalibration Z.O Z.φ Z.lam Z.τ (Z.ℓ (χ (q,x))) l ∧
            IsOrdinaryRootCalibration Z.O Z.φ (fun y => Z.ℓ (χ (q,x) + E.mulVec y)) Z.aK l u) →
      ∃ b : GenerationParam k × MPt → Matrix SpinIndex SpinIndex ℂ,
        (∀ i j, AnalyticAt ℂ (fun t => b t i j) (p,0)) ∧
        ∀ᶠ q in 𝓝 p, ∀ᶠ x in 𝓝 (0 : MPt), b (q,x) = B q x

end ProjectiveTwistorEinsteinGerms.Cards
