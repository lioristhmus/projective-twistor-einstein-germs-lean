module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Analytic.Basic
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_3_optical_cauchy
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Filter
open scoped Topology

/-- Internal auxiliary card (§5.3). Re-read the destination Cauchy column at a selected physical re-hit.
The inverse speed of the physical atlas is multiplied by the source to
target ratio of the two marked clock multipliers. The same density value
cancels from this derivative, so that the first-jet change is diagonal.
The two curves use the same four-evaluation map and density. -/
def T_5_3_density_at_selected_rehit : Prop :=
  ∀ {X : Type} (E₄ : X → X) (σ : X → ℂ) (ηi ηj : ℂ → X) (ci fi fj : ℂ → ℂ) (t₀ a mi mj : ℂ),
    (ηj =ᶠ[𝓝 (0 : ℂ)] fun t => ηi (t₀ + a*t)) →
    (fj 0 = 0) →
    (mj ≠ 0) →
    (σ (E₄ (ηi t₀)) ≠ 0) →
    (fi ∘ ci =ᶠ[𝓝 t₀] id) →
    (HasDerivAt ci (mi * (σ (E₄ (ηi t₀)))^2) t₀) →
    (HasDerivAt fj (mj * (σ (E₄ (ηi t₀)))^2)⁻¹ 0) →
    (DifferentiableAt ℂ (σ ∘ E₄ ∘ ηi ∘ fi) (ci t₀)) →
    (let r := fun u => ci (t₀ + a * fj u)
    let c := (mi / mj) * a
    let xi := E₄ ∘ ηi ∘ fi
    let xj := E₄ ∘ ηj ∘ fj
    r 0 = ci t₀ ∧ HasDerivAt r c 0 ∧ xi ∘ r =ᶠ[𝓝 (0 : ℂ)] xj ∧
      opticalCauchyJet (σ ∘ xj) 0 =
        (!![1, 0; 0, c] : Matrix (Fin 2) (Fin 2) ℂ).mulVec (opticalCauchyJet (σ ∘ xi) (ci t₀)))

end ProjectiveTwistorEinsteinGerms.Cards
