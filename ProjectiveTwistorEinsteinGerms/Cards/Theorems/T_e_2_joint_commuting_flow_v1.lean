module

public import ProjectiveTwistorEinsteinGerms.Analysis.PlaneWaves
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.VectorField

/-!
# Appendix E.2. Holomorphic simultaneous flows retaining a compact parameter set

On the full angular disc of radius four the two fields are jointly analytic,
and commute in each fiber. Both the time and the initial spatial point can vary
in one fixed ball for parameters in an open neighborhood of the retained compactum.
The differential in the initial value is taken with the parameter fixed.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves Metric

/-- A jointly holomorphic local action with a common domain for a parameter family.
The group law applies whenever the intermediate point is in the initial domain. -/
def T_e_2_joint_commuting_flow_v1 : Prop :=
  ∀ (P : Type) [NormedAddCommGroup P] [NormedSpace ℂ P] [FiniteDimensional ℂ P]
    (W K : Set P) (R : ℝ) (X Y : P → Point × ℂ → Point × ℂ),
    IsOpen W → IsCompact K → K ⊆ W → 0 < R →
    AnalyticOnNhd ℂ (fun q : P × (Point × ℂ) => X q.1 q.2)
      (W ×ˢ (ball (0 : Point) R ×ˢ ball (0 : ℂ) 4)) →
    AnalyticOnNhd ℂ (fun q : P × (Point × ℂ) => Y q.1 q.2)
      (W ×ˢ (ball (0 : Point) R ×ˢ ball (0 : ℂ) 4)) →
    (∀ b ∈ W, ∀ p ∈ ball (0 : Point) R ×ˢ ball (0 : ℂ) 4,
      VectorField.lieBracket ℂ (X b) (Y b) p = 0) →
    ∃ (U : Set P) (r : ℝ) (Ψ : P → (Fin 2 → ℂ) → Point × ℂ → Point × ℂ),
      IsOpen U ∧ K ⊆ U ∧ U ⊆ W ∧ 0 < r ∧ r ≤ R ∧
      AnalyticOnNhd ℂ (fun q : P × ((Fin 2 → ℂ) × (Point × ℂ)) => Ψ q.1 q.2.1 q.2.2)
        (U ×ˢ (ball (0 : Fin 2 → ℂ) r ×ˢ (ball (0 : Point) r ×ˢ ball (0 : ℂ) (7 / 2)))) ∧
      ∀ b ∈ U,
        (∀ p ∈ ball (0 : Point) r ×ˢ ball (0 : ℂ) (7 / 2), Ψ b 0 p = p) ∧
        (∀ lam ∈ ball (0 : Fin 2 → ℂ) r, ∀ p ∈ ball (0 : Point) r ×ˢ ball (0 : ℂ) (7 / 2),
          Ψ b lam p ∈ ball (0 : Point) R ×ˢ ball (0 : ℂ) 4 ∧
          HasFDerivAt (fun mu : Fin 2 → ℂ => Ψ b mu p)
            ((ContinuousLinearMap.proj (0 : Fin 2) : (Fin 2 → ℂ) →L[ℂ] ℂ).smulRight (X b (Ψ b lam p)) +
              (ContinuousLinearMap.proj (1 : Fin 2) : (Fin 2 → ℂ) →L[ℂ] ℂ).smulRight (Y b (Ψ b lam p)))
            lam ∧
          fderiv ℂ (fun q => Ψ b lam q) p (X b p) = X b (Ψ b lam p) ∧
          fderiv ℂ (fun q => Ψ b lam q) p (Y b p) = Y b (Ψ b lam p)) ∧
        (∀ lam mu : Fin 2 → ℂ, lam ∈ ball (0 : Fin 2 → ℂ) r → mu ∈ ball (0 : Fin 2 → ℂ) r →
          lam + mu ∈ ball (0 : Fin 2 → ℂ) r →
          ∀ p ∈ ball (0 : Point) r ×ˢ ball (0 : ℂ) (7 / 2),
            Ψ b lam p ∈ ball (0 : Point) r ×ˢ ball (0 : ℂ) (7 / 2) →
            Ψ b mu (Ψ b lam p) = Ψ b (lam + mu) p)

end ProjectiveTwistorEinsteinGerms.Cards
