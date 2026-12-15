module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_3_independent_ray_family_v4

public import ProjectiveTwistorEinsteinGerms.Analysis.AnalyticMatrixInverse
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Comp

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Filter Metric Set TopologicalSpace
open scoped Topology BigOperators Matrix

/-- A central trivialization of holomorphic rank-six bundles on the spin
sky extends locally in the external parameters. We keep all varying charts:
it is sufficient that a neighborhood of each initial visibility is open. -/
def T_4_3_sky_matrix_extension_v4 : Prop :=
  ∀ {P ι : Type} [NormedAddCommGroup P] [NormedSpace ℂ P] [CompleteSpace P] [FiniteDimensional ℂ P]
    (V : P → ι → Set SkySpinPoint) (G : P → ι → ι → SkySpinPoint → R4Mat)
    (B : ι → SkySpinPoint → R4Mat),
    (∀ x, ∃ i, x ∈ V 0 i) →
    (∀ i a b z, skySpinChart a b z ∈ V 0 i →
      ∀ᶠ w : P × R4Z in 𝓝 (0,z), skySpinChart a b w.2 ∈ V w.1 i) →
    (∀ᶠ t in 𝓝 (0 : P), ∀ x i, x ∈ V t i →
      G t i i x = 1 ∧ ∀ j l, x ∈ V t j → x ∈ V t l →
        G t j l x * G t i j x = G t i l x) →
    (∀ i j a b z, skySpinChart a b z ∈ V 0 i → skySpinChart a b z ∈ V 0 j →
      ∀ m n, AnalyticAt ℂ (fun w : P × R4Z => G w.1 i j (skySpinChart a b w.2) m n) (0,z)) →
    (∀ i x, x ∈ V 0 i → IsUnit (B i x).det ∧
      ∀ j, x ∈ V 0 j → G 0 i j x * B i x = B j x) →
    (∀ i a b z, skySpinChart a b z ∈ V 0 i → ∀ m n,
      AnalyticAt ℂ (fun y => B i (skySpinChart a b y) m n) z) →
    ∃ E : P → ι → SkySpinPoint → R4Mat,
      (∀ᶠ t in 𝓝 (0 : P), ∀ x i, x ∈ V t i →
        IsUnit (E t i x).det ∧
          ∀ j, x ∈ V t j → G t i j x * E t i x = E t j x) ∧
      (∀ i a b z, skySpinChart a b z ∈ V 0 i → ∀ m n,
        AnalyticAt ℂ (fun w : P × R4Z => E w.1 i (skySpinChart a b w.2) m n) (0,z)) ∧
      ∀ i x, x ∈ V 0 i → E 0 i x = B i x

end ProjectiveTwistorEinsteinGerms.Cards
