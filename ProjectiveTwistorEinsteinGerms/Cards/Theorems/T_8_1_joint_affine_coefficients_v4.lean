module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_3_independent_ray_family_v4

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_canonical_ray
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_8_1_prop81_interfaces_v1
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



/-- Recovery of the joint contact multiplier and affine translation from
a joint base map together with one pair of marked transversal readings.
Both germs are forced for every comparison lifting the same data.
The marked square root is taken on the total parameter space. -/
def T_8_1_joint_affine_coefficients_v4 : Prop :=
  ∀ {k : ℕ} (p : GenerationParam k) (y : GenerationParam k → R4Y)
    (α β : GenerationParam k → P81ContactForm)
    (K : GenerationParam k × R4Y → R4Y) (τ σ : GenerationParam k × R4Y → ℂ),
    ContinuousAt y p →
    AnalyticAt ℂ (fun t : GenerationParam k × R4Y => α t.1 t.2) (p,y p) →
    AnalyticAt ℂ (fun t : GenerationParam k × R4Y => β t.1 t.2) (p,K (p,y p)) →
    (∃ v, α p (y p) v ≠ 0) →
    AnalyticAt ℂ K (p,y p) →
    AnalyticAt ℂ τ (p,y p) → AnalyticAt ℂ σ (p,y p) →
    (∃ A : P81SourceComparison, A.IsContactAffine (α p) (β p) ∧ y p ∈ A.ray.source ∧
      (A.ray : R4Y → R4Y) =ᶠ[𝓝 (y p)] fun z => K (p,z)) →
    ∃ d u : GenerationParam k × R4Y → ℂ, AnalyticAt ℂ d (p,y p) ∧ d (p,y p) ≠ 0 ∧
      AnalyticAt ℂ u (p,y p) ∧
      (∀ᶠ q in 𝓝 p, ∀ A : P81SourceComparison, A.IsContactAffine (α q) (β q) →
        y q ∈ A.ray.source →
        ((A.ray : R4Y → R4Y) =ᶠ[𝓝 (y q)] fun z => K (q,z)) →
        (∀ᶠ z in 𝓝 (y q), (A.affine (z,τ (q,z))).2 = σ (q,z)) →
        (∀ᶠ z in 𝓝 (y q), A.unit z = d (q,z) ∧ A.shift z = u (q,z))) ∧
      ∀ r₀ : ℂ, r₀ ^ 2 = d (p,y p) →
        ∃ r : GenerationParam k × R4Y → ℂ, AnalyticAt ℂ r (p,y p) ∧ r (p,y p) = r₀ ∧
          (∀ᶠ z in 𝓝 (p,y p), r z ≠ 0 ∧ r z ^ 2 = d z) ∧
          ∀ s : GenerationParam k × R4Y → ℂ, ContinuousAt s (p,y p) → s (p,y p) = r₀ →
            (∀ᶠ z in 𝓝 (p,y p), s z ^ 2 = d z) → s =ᶠ[𝓝 (p,y p)] r

end ProjectiveTwistorEinsteinGerms.Cards
