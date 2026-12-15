module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_e_1_curved_penrose

/-!
# Theorem E.1 (Stage 2): Curved contour-derivative identity and §E.1 complete-fiber splitting
# (manuscript L3553–3560, L3585–3607)

For any marked normal Einstein background `(Λ, g, ρ, E)` (`IsMarkedNormalEinsteinOn Λ g ρ` and
`IsRadialFrameOn g ρ E`):
1. The frame connection `e1FrameConnMatrix g E` is analytic and `η`-skew on `ball 0 ρ`, so the
   primed spin connection `e1PrimedSpinConn g E` is analytic and trace-free on `ball 0 ρ`.
2. Chart-change equivariance of `e1RelDerivL`: if `f_N(x, ζ) = ζ^w f_S(x, ζ⁻¹)` on an open
   annular domain, then `D_{L_A^N} f_N (x, ζ) = ζ^(w + 1) D_{L_A^S} f_S (x, ζ⁻¹)`.
3. Universal curved contour-derivative identity (manuscript L3559–3560): for any open
   `P ⊆ ball 0 ρ`, `R > 1`, and holomorphic `F` on `P × {R⁻¹ < |ζ| < R}`, the massless
   divergence of `ψ = e1Spin4Contour F` equals the fiber residue of `D_{L_A^N} F` weighted by
   three primed spinors `π_{B_0} π_{B_1} π_{B_2}`. In particular, if `D_{L_A^N} F` is a
   two-chart `𝒪(-5)` coboundary on `ball 0 r × {R⁻¹ < |ζ| < R}`, then `ψ` satisfies
   `IsNegMasslessOn g E r ψ`.
4. §E.1 complete-fiber splitting (manuscript L3589–3606): for any negative massless field
   `IsNegMasslessOn g E ρ' ψ` (`ρ' ≤ ρ`):
   (a) `e1Spin4Contour (e1FiveTermLift ψ) x B = ψ x B` on `ball 0 ρ'`;
   (b) `e1SplitNorthL` and `e1SplitSouthL` are analytic on `ball 0 ρ' × ℂ` and satisfy
       `δ k = d_α h`, i.e.,
       `ζ^(-5) * e1SplitSouthL g E ψ A (x, ζ⁻¹) - e1SplitNorthL g E ψ A (x, ζ) =
         e1RelDerivL g E false A (-6) (e1FiveTermLift ψ) (x, ζ)`;
   (c) under `HasFlatCommutingAlpha g E R₀` (`R₀ ≤ ρ'`), `e1SplitNorm` is analytic on
       `ball 0 R₀ × ball 0 4`, satisfies `d_α k = 0` (`e1RelDiff1E = 0`) on `ball 0 R₀ × ball 0 4`,
       and obeys the uniform derivative-linear norm bound `‖k‖ ≤ C (‖ψ‖ + ‖Dψ‖)` on every compact
       subball `closedBall 0 r₁ × closedBall 0 3` (`0 < r₁ < R₀`).
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Metric

/-- Stage 2 main theorem: curved frame connection, chart-change equivariance, universal curved
contour-derivative identity (`P_Z` produces massless fields), and §E.1 complete-fiber splitting
`δ k = d_α h`, `d_α k = 0`, `‖k‖ ≤ C (‖ψ‖ + ‖Dψ‖)`. -/
def T_e_1_complete_fiber_splitting : Prop :=
  ∀ (Λ : ℂ) (g : MetricField) (ρ : ℝ) (E : Point → Matrix Index Index ℂ),
    IsMarkedNormalEinsteinOn Λ g ρ → IsRadialFrameOn g ρ E →
    -- (1) Analyticity and `η`-skewness of frame connection / trace-freeness of primed spin conn
    (∀ x ∈ ball (0 : Point) ρ, ∀ m : Index,
      (∀ i j, AnalyticAt ℂ (fun y => e1FrameConnMatrix g E y m i j) x) ∧
      SpinConnectionAlgebra.EtaSkew (e1FrameConnMatrix g E x m) ∧
      (∀ p q, AnalyticAt ℂ (fun y => e1PrimedSpinConn g E y m p q) x) ∧
      SpinConnectionAlgebra.TraceFree (e1PrimedSpinConn g E x m)) ∧
    -- (2) Chart-change equivariance of `e1RelDerivL`
    (∀ (P : Set Point) (r₁ r₂ : ℝ) (w : ℤ) (fN fS : Point × ℂ → ℂ),
      IsOpen P → P ⊆ ball (0 : Point) ρ → 0 < r₁ → r₁ < r₂ →
      DifferentiableOn ℂ fN (P ×ˢ {ζ : ℂ | r₁ < ‖ζ‖ ∧ ‖ζ‖ < r₂}) →
      DifferentiableOn ℂ fS (P ×ˢ {ξ : ℂ | r₂⁻¹ < ‖ξ‖ ∧ ‖ξ‖ < r₁⁻¹}) →
      (∀ x ∈ P, ∀ ζ : ℂ, r₁ < ‖ζ‖ → ‖ζ‖ < r₂ → fN (x, ζ) = ζ ^ w * fS (x, ζ⁻¹)) →
      ∀ x ∈ P, ∀ ζ : ℂ, r₁ < ‖ζ‖ → ‖ζ‖ < r₂ → ∀ A : SpinIndex,
        e1RelDerivL g E false A w fN (x, ζ) =
          ζ ^ (w + 1) * e1RelDerivL g E true A w fS (x, ζ⁻¹)) ∧
    -- (3) Universal curved contour-derivative identity and massless field corollary
    (∀ (P : Set Point) (R : ℝ) (F : Point × ℂ → ℂ),
      IsOpen P → P ⊆ ball (0 : Point) ρ → 1 < R →
      DifferentiableOn ℂ F (P ×ˢ {ζ : ℂ | R⁻¹ < ‖ζ‖ ∧ ‖ζ‖ < R}) →
      ∀ x ∈ P, ∀ (A : SpinIndex) (B : Fin 3 → SpinIndex),
        e1MasslessDiv g E (e1Spin4Contour F) x A B =
          (2 * Real.pi * Complex.I : ℂ)⁻¹ *
            circleIntegral (fun ζ : ℂ =>
              (∏ i : Fin 3, e1AlphaPiLow false ζ (B i)) *
                e1RelDerivL g E false A (-6) F (x, ζ)) 0 1) ∧
    (∀ (r R : ℝ) (F : Point × ℂ → ℂ) (aN aS : SpinIndex → Point × ℂ → ℂ),
      0 < r → r ≤ ρ → 1 < R →
      DifferentiableOn ℂ F (ball (0 : Point) r ×ˢ {ζ : ℂ | R⁻¹ < ‖ζ‖ ∧ ‖ζ‖ < R}) →
      (∀ A, DifferentiableOn ℂ (aN A) (ball (0 : Point) r ×ˢ ball (0 : ℂ) R)) →
      (∀ A, DifferentiableOn ℂ (aS A) (ball (0 : Point) r ×ˢ ball (0 : ℂ) R)) →
      (∀ A, ∀ x ∈ ball (0 : Point) r, ∀ ζ : ℂ, R⁻¹ < ‖ζ‖ → ‖ζ‖ < R →
        e1RelDerivL g E false A (-6) F (x, ζ) = ζ ^ (-5 : ℤ) * aS A (x, ζ⁻¹) - aN A (x, ζ)) →
      IsNegMasslessOn g E r (e1Spin4Contour F)) ∧
    -- (4) §E.1 complete-fiber splitting `P_Z(h) = ψ`, `δ k = d_α h`, `d_α k = 0`, norm bound
    (∀ (ρ' : ℝ) (ψ : Point → (Fin 4 → SpinIndex) → ℂ),
      ρ' ≤ ρ → IsNegMasslessOn g E ρ' ψ →
      (∀ x ∈ ball (0 : Point) ρ', ∀ B, e1Spin4Contour (e1FiveTermLift ψ) x B = ψ x B) ∧
      (∀ A, AnalyticOnNhd ℂ (e1SplitNorthL g E ψ A) (ball (0 : Point) ρ' ×ˢ Set.univ) ∧
        AnalyticOnNhd ℂ (e1SplitSouthL g E ψ A) (ball (0 : Point) ρ' ×ˢ Set.univ)) ∧
      (∀ x ∈ ball (0 : Point) ρ', ∀ ζ : ℂ, ζ ≠ 0 → ∀ A : SpinIndex,
        ζ ^ (-5 : ℤ) * e1SplitSouthL g E ψ A (x, ζ⁻¹) - e1SplitNorthL g E ψ A (x, ζ) =
          e1RelDerivL g E false A (-6) (e1FiveTermLift ψ) (x, ζ))) ∧
    (∀ (R₀ : ℝ), R₀ ≤ ρ → HasFlatCommutingAlpha g E R₀ →
      (∀ (ρ' : ℝ) (ψ : Point → (Fin 4 → SpinIndex) → ℂ),
        R₀ ≤ ρ' → ρ' ≤ ρ → IsNegMasslessOn g E ρ' ψ →
        (∀ a A, AnalyticOnNhd ℂ (e1SplitNorm g E ψ a A)
          (ball (0 : Point) R₀ ×ˢ ball (0 : ℂ) 4)) ∧
        (∀ a, ∀ p ∈ ball (0 : Point) R₀ ×ˢ ball (0 : ℂ) 4,
          e1RelDiff1E g E a (-6) (e1SplitNorm g E ψ a) p = 0)) ∧
      (∀ (r₁ : ℝ), 0 < r₁ → r₁ < R₀ →
        ∃ C : ℝ, 0 < C ∧
          ∀ (ρ' : ℝ) (ψ : Point → (Fin 4 → SpinIndex) → ℂ) (M₀ M₁ : ℝ),
            R₀ ≤ ρ' → ρ' ≤ ρ → IsNegMasslessOn g E ρ' ψ →
            0 ≤ M₀ → 0 ≤ M₁ →
            (∀ x ∈ closedBall (0 : Point) r₁, ∀ B,
              ‖ψ x B‖ ≤ M₀ ∧ ‖fderiv ℂ (fun y => ψ y B) x‖ ≤ M₁) →
            ∀ a A, ∀ p ∈ closedBall (0 : Point) r₁ ×ˢ closedBall (0 : ℂ) 3,
              ‖e1SplitNorm g E ψ a A p‖ ≤ C * (M₀ + M₁)))

end ProjectiveTwistorEinsteinGerms.Cards
