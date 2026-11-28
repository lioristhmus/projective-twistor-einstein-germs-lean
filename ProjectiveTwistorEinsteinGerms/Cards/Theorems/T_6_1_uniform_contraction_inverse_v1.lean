module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Complex.Basic

/-!
# General Banach Near-Identity Cauchy Bound and Uniform Analytic Contraction Inverse

Shared foundational lemma for Proposition 6.1 Plan B, serving both:
- Block A2 (`eQuotInv` on `Column = Fin 10 → ℂ` for the family-uniform 10D → 4D vertical-flow
  quotient submersion), and
- Block B (`ψ = χ⁻¹` on `Point = Index → ℂ` for uniform marked geodesic normal coordinates).
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- (1) General Banach-space near-identity Cauchy derivative bound: if `φ : X → X` is analytic on
`ball 0 r`, bounded by `B` there, and `fderiv ℂ φ 0 = 0`, then `‖fderiv ℂ φ x‖ ≤ 1/2` on
`ball 0 (min (r / 4) (r ^ 2 / (64 * (max B 0 + 1))))`.
(2) Uniform Banach-contraction analytic inverse: if `F : Q × X → X` is jointly analytic on
`U × ball 0 r` with `F(q, 0) = 0` and `‖D_x F(q, x) - id‖ ≤ 1/2` uniformly, then there exists a
jointly analytic two-sided inverse `G : Q × X → X` on `U × ball 0 (r / 4)` with `‖G(q, y)‖ ≤ 2 ‖y‖`
and left-inverse domain `ball 0 (r / 8)`. -/
def T_6_1_uniform_contraction_inverse_v1 : Prop :=
  (∀ (X : Type) [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    (r B : ℝ) (φ : X → X),
    0 < r →
    AnalyticOnNhd ℂ φ (Metric.ball (0 : X) r) →
    (∀ y ∈ Metric.ball (0 : X) r, ‖φ y‖ ≤ B) →
    fderiv ℂ φ 0 = 0 →
    ∀ x ∈ Metric.ball (0 : X) (min (r / 4) (r ^ 2 / (64 * (max B 0 + 1)))),
      ‖fderiv ℂ φ x‖ ≤ 1 / 2) ∧
  (∀ (Q X : Type) [NormedAddCommGroup Q] [NormedSpace ℂ Q] [CompleteSpace Q]
    [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    (U : Set Q) (r : ℝ) (F : Q × X → X),
    IsOpen U → 0 < r →
    AnalyticOnNhd ℂ F (U ×ˢ Metric.ball (0 : X) r) →
    (∀ q ∈ U, F (q, 0) = 0) →
    (∀ q ∈ U, ∀ x ∈ Metric.ball (0 : X) r,
      ‖fderiv ℂ (fun z => F (q, z)) x - ContinuousLinearMap.id ℂ X‖ ≤ 1 / 2) →
    ∃ G : Q × X → X,
      AnalyticOnNhd ℂ G (U ×ˢ Metric.ball (0 : X) (r / 4)) ∧
      ∀ q ∈ U,
        G (q, 0) = 0 ∧
        (HasFDerivAt (fun z => F (q, z)) (ContinuousLinearMap.id ℂ X) 0 →
          HasFDerivAt (fun z => G (q, z)) (ContinuousLinearMap.id ℂ X) 0) ∧
        (∀ y ∈ Metric.ball (0 : X) (r / 4),
          ‖G (q, y)‖ ≤ 2 * ‖y‖ ∧
          G (q, y) ∈ Metric.ball (0 : X) (r / 2) ∧
          F (q, G (q, y)) = y) ∧
        (∀ x ∈ Metric.ball (0 : X) (r / 8),
          F (q, x) ∈ Metric.ball (0 : X) (r / 4) ∧
          G (q, F (q, x)) = x))

end ProjectiveTwistorEinsteinGerms.Cards
