module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Complex.Basic

/-!
# Block D: Family-Uniform Finite-Order `iteratedFDeriv ℂ d` Cauchy Bounds

Provides both `(4a)` slice-uniform `(ε, spatial)` bounds over `a.base × closedBall 0 Tb` and
`(4b)` full joint `(p, ε, spatial)` bounds over `a.retained × closedBall 0 Tb` (for compact
`a.retained ⊆ a.base` open) for any uniformly bounded holomorphic map into a complex Banach space.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- General family-uniform `iteratedFDeriv ℂ d` Cauchy bounds on open product domains with a
positive spatial margin `δY > 0`:
(1) Slice-uniform `(ε, y)` bound over ALL `p ∈ base`, `ε ∈ closedBall 0 Tb`, `y ∈ V_inner`;
(2) Full joint `(p, ε, y)` bound over ALL `p ∈ retained` (compact `⊆ base`), `ε ∈ closedBall 0 Tb`,
    `y ∈ V_inner`. -/
def T_6_1_joint_iterated_fderiv_cauchy_v1 : Prop :=
  ∀ (P Y F : Type)
    [NormedAddCommGroup P] [NormedSpace ℂ P]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    (base retained : Set P) (Tb Tin : ℝ) (V_outer V_inner : Set Y) (δY M : ℝ)
    (f : (P × ℂ) × Y → F),
    IsOpen base → IsCompact retained → retained ⊆ base →
    Tb < Tin → 0 < δY → 0 ≤ M →
    (∀ y ∈ V_inner, Metric.closedBall y δY ⊆ V_outer) →
    AnalyticOnNhd ℂ f ((base ×ˢ Metric.ball (0 : ℂ) Tin) ×ˢ V_outer) →
    (∀ p ∈ base, ∀ ε ∈ Metric.ball (0 : ℂ) Tin, ∀ y ∈ V_outer, ‖f ((p, ε), y)‖ ≤ M) →
    ∀ d : ℕ, ∃ Cd : ℝ, 0 ≤ Cd ∧
      (∀ p ∈ base, ∀ ε ∈ Metric.closedBall (0 : ℂ) Tb, ∀ y ∈ V_inner,
        ‖iteratedFDeriv ℂ d (fun v : ℂ × Y => f ((p, v.1), v.2)) (ε, y)‖ ≤ Cd) ∧
      (∀ q ∈ retained ×ˢ Metric.closedBall (0 : ℂ) Tb, ∀ y ∈ V_inner,
        ‖iteratedFDeriv ℂ d f (q, y)‖ ≤ Cd)

end ProjectiveTwistorEinsteinGerms.Cards
