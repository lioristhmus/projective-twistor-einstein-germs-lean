module
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Complex.Basic
@[expose] public section
namespace ProjectiveTwistorEinsteinGerms.Cards
open Filter Topology

/-- A surjective family of linear coordinates on a finite-rank target
admits a single local right inverse that lifts every holomorphic section. -/
def T_4_2_normal_local_lift : Prop :=
  ∀ (E V : Type) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup V] [NormedSpace ℂ V] (n : ℕ)
    (L : E → V →ₗ[ℂ] (Fin n → ℂ)) (x : E),
    Function.Surjective (L x) →
    (∀ᶠ y in 𝓝 x, ∀ v i, DifferentiableAt ℂ (fun z => L z v i) y) →
    ∃ lift : E → (Fin n → ℂ) → V, ∀ᶠ y in 𝓝 x,
      (∀ u, L y (lift y u) = u) ∧ ∀ f : E → Fin n → ℂ,
        DifferentiableAt ℂ f y → DifferentiableAt ℂ (fun z => lift z (f z)) y
end ProjectiveTwistorEinsteinGerms.Cards
