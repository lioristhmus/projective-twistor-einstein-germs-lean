module

public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- Analytic parameter dependence of a linear ODE on the unit time interval with a small
coefficient: if `A : E × ℂ → (F →L[ℂ] F)` (with `F` complete, and real scalars acting
through the complex ones) is analytic at `(p, s)` and
`‖A (p, s)‖ ≤ 1/2` for every `p ∈ W` and `s ∈ [0, 1]`, then there is `Y : E → ℝ → F` with
`Y p 0 = v` and `Y p' = -A (p, s) (Y p s)` on `[0, 1]` (derivative within `[0, 1]`), whose
time-one value `p ↦ Y p 1` is analytic on `W`, and which is the only solution of this initial
value problem on `[0, 1]`. -/
def T_holo_linear_ode_family : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E]
    (F : Type) [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedSpace ℝ F]
    [IsScalarTower ℝ ℂ F] [CompleteSpace F]
    (W : Set E) (A : E × ℂ → F →L[ℂ] F) (v : F),
    (∀ p ∈ W, ∀ s : ℝ, s ∈ Set.Icc (0 : ℝ) 1 →
      AnalyticAt ℂ A (p, (s : ℂ)) ∧ ‖A (p, (s : ℂ))‖ ≤ 1 / 2) →
    ∃ Y : E → ℝ → F,
      AnalyticOnNhd ℂ (fun p => Y p 1) W ∧
      ∀ p ∈ W, Y p 0 = v ∧
        (∀ s ∈ Set.Icc (0 : ℝ) 1,
          HasDerivWithinAt (Y p) (-(A (p, (s : ℂ)) (Y p s))) (Set.Icc (0 : ℝ) 1) s) ∧
        ∀ Z : ℝ → F, Z 0 = v →
          (∀ s ∈ Set.Icc (0 : ℝ) 1,
            HasDerivWithinAt Z (-(A (p, (s : ℂ)) (Z s))) (Set.Icc (0 : ℝ) 1) s) →
          ∀ s ∈ Set.Icc (0 : ℝ) 1, Z s = Y p s

end ProjectiveTwistorEinsteinGerms.Cards
