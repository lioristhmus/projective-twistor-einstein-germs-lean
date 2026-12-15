module

public import ProjectiveTwistorEinsteinGerms.Analysis.PlaneWaves
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.VectorField

/-!
# Commuting two-parameter holomorphic flow family (Block FL, Appendix E.2 / E.6)

Given two commuting analytic vector fields `E₀, E₁` on a product domain `B_{R_X} × D_{R_Y}` in
`Point × ℂ`, constructs a jointly analytic two-parameter flow `Ψ(λ; p)` on
`B_r × (B_r × D_{R_Y'})` (`R_Y' < R_Y`, uniform over the compact disc `|ζ| ≤ R_Y'`) satisfying:
* `Ψ 0 p = p`,
* `∂_{λ^0} Ψ = E₀(Ψ)` and `∂_{λ^1} Ψ = E₁(Ψ)`,
* the group law `Ψ μ (Ψ λ p) = Ψ (λ + μ) p`,
* invariance of `E₀, E₁` under the spatial differential `D_p Ψ(λ, p) (E_A p) = E_A(Ψ λ p)`.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves Metric

/-- Commuting 2-parameter holomorphic flow family uniform over a compact angular disc `|ζ| ≤ R_Y'`. -/
def T_holo_commuting_flow_family : Prop :=
  ∀ (R_X R_Y R_Y' : ℝ) (E₀ E₁ : Point × ℂ → Point × ℂ),
    0 < R_X → 0 < R_Y' → R_Y' < R_Y →
    AnalyticOnNhd ℂ E₀ (ball (0 : Point) R_X ×ˢ ball (0 : ℂ) R_Y) →
    AnalyticOnNhd ℂ E₁ (ball (0 : Point) R_X ×ˢ ball (0 : ℂ) R_Y) →
    (∀ p ∈ ball (0 : Point) R_X ×ˢ ball (0 : ℂ) R_Y, VectorField.lieBracket ℂ E₀ E₁ p = 0) →
    ∃ (r : ℝ) (Ψ : (Fin 2 → ℂ) → Point × ℂ → Point × ℂ),
      0 < r ∧ r ≤ R_X ∧
      AnalyticOnNhd ℂ (fun q : (Fin 2 → ℂ) × (Point × ℂ) => Ψ q.1 q.2)
        (ball (0 : Fin 2 → ℂ) r ×ˢ (ball (0 : Point) r ×ˢ ball (0 : ℂ) R_Y')) ∧
      (∀ p ∈ ball (0 : Point) r ×ˢ ball (0 : ℂ) R_Y', Ψ 0 p = p) ∧
      (∀ lam ∈ ball (0 : Fin 2 → ℂ) r, ∀ p ∈ ball (0 : Point) r ×ˢ ball (0 : ℂ) R_Y',
        Ψ lam p ∈ ball (0 : Point) R_X ×ˢ ball (0 : ℂ) R_Y ∧
        HasFDerivAt (fun mu : Fin 2 → ℂ => Ψ mu p)
          ((ContinuousLinearMap.proj (0 : Fin 2) : (Fin 2 → ℂ) →L[ℂ] ℂ).smulRight (E₀ (Ψ lam p)) +
            (ContinuousLinearMap.proj (1 : Fin 2) : (Fin 2 → ℂ) →L[ℂ] ℂ).smulRight (E₁ (Ψ lam p)))
          lam ∧
        fderiv ℂ (fun q => Ψ lam q) p (E₀ p) = E₀ (Ψ lam p) ∧
        fderiv ℂ (fun q => Ψ lam q) p (E₁ p) = E₁ (Ψ lam p)) ∧
      (∀ lam mu : Fin 2 → ℂ, lam ∈ ball (0 : Fin 2 → ℂ) r → mu ∈ ball (0 : Fin 2 → ℂ) r →
        lam + mu ∈ ball (0 : Fin 2 → ℂ) r →
        ∀ p ∈ ball (0 : Point) r ×ˢ ball (0 : ℂ) R_Y',
          Ψ lam p ∈ ball (0 : Point) r ×ˢ ball (0 : ℂ) R_Y' →
          Ψ mu (Ψ lam p) = Ψ (lam + mu) p)

end ProjectiveTwistorEinsteinGerms.Cards
