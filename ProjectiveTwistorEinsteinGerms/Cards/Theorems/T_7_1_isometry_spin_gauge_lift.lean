module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_7_1_spin_gauge_lift
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_7_alpha_descent_forms
public import ProjectiveTwistorEinsteinGerms.Spinor.SpinTransportProduct
public import ProjectiveTwistorEinsteinGerms.Analysis.ActualNonlinearMetricPullback

/-!
# Local `SO(4, ℂ) → SL(2, ℂ) × SL(2, ℂ)` spin-frame lift and alpha-incidence gauge covariance

Given two analytic symmetric metric fields `g, h` on `ball 0 ρ` with analytic orthonormal frames
`E_g, E_h` (`E_g 0 = 1`, `E_h 0 = 1`) and a fixed-mark analytic local isometry `χ`
(`χ 0 = 0`, `Dχ(0) = id`, `pullback χ g =ᶠ[𝓝 0] h`), constructs analytic `SL(2, ℂ)` spin-frame
maps `A, B` on `ball 0 r₁` (`A 0 = 1`, `B 0 = 1`) satisfying:
1. `jacobian χ x * E_h x = E_g (χ x) * productMatrix (A x) (B x)`;
2. exact primed spin-connection gauge transformation
   `B x * primedSpinConnDir h E_h x v = primedSpinConnDir g E_g (χ x) (fderiv ℂ χ x v) * B x + fderiv ℂ B x v`;
3. analyticity, nonvanishing multiplier (`‖μ - 1‖ < 1/4`), `P1Same` compatibility, derivative
   `d(spinMobius)/dζ = μ⁻²`, dual-spinor pairing `∑ (B · o_a) π'_a = μ⁻¹`, and exact gauge
   transformation laws for `alphaThetaForm`, `alphaField`, and `alphaLineAlpha` on `ball 0 r₁ × ball 0 4`.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Metric Filter
open scoped Topology BigOperators Matrix

/-- Local analytic `SL(2, ℂ) × SL(2, ℂ)` lift of a fixed-mark isometry between orthonormal frames
and exact gauge covariance of the projective alpha fields, weighted 1-form `alphaThetaForm`,
and relative tautological line connection `alphaLineAlpha`. -/
def T_7_1_isometry_spin_gauge_lift : Prop :=
  ∀ (g h : MetricField) (E_g E_h : Point → Matrix Index Index ℂ) (ρ : ℝ) (χ : Point → Point),
    0 < ρ →
    (∀ i j, AnalyticOnNhd ℂ (fun x => g x i j) (ball (0 : Point) ρ)) →
    (∀ x ∈ ball (0 : Point) ρ, ∀ i j, g x i j = g x j i) →
    (∀ i j, AnalyticOnNhd ℂ (fun x => h x i j) (ball (0 : Point) ρ)) →
    (∀ x ∈ ball (0 : Point) ρ, ∀ i j, h x i j = h x j i) →
    (∀ i j, AnalyticOnNhd ℂ (fun x => E_g x i j) (ball (0 : Point) ρ)) →
    E_g 0 = 1 →
    (∀ x ∈ ball (0 : Point) ρ, (E_g x)ᵀ * g x * E_g x = metric) →
    (∀ i j, AnalyticOnNhd ℂ (fun x => E_h x i j) (ball (0 : Point) ρ)) →
    E_h 0 = 1 →
    (∀ x ∈ ball (0 : Point) ρ, (E_h x)ᵀ * h x * E_h x = metric) →
    AnalyticAt ℂ χ 0 → χ 0 = 0 → HasFDerivAt χ (ContinuousLinearMap.id ℂ Point) 0 →
    ActualNonlinearMetricPullback.pullback χ g =ᶠ[𝓝 (0 : Point)] h →
    ∃ (r₁ : ℝ) (A B : Point → Matrix SpinIndex SpinIndex ℂ),
      0 < r₁ ∧ r₁ ≤ ρ ∧
      AnalyticOnNhd ℂ χ (ball (0 : Point) r₁) ∧
      (∀ x ∈ ball (0 : Point) r₁, χ x ∈ ball (0 : Point) ρ ∧
        ActualNonlinearMetricPullback.pullback χ g x = h x) ∧
      (∀ p q, AnalyticOnNhd ℂ (fun x => A x p q) (ball (0 : Point) r₁)) ∧
      (∀ p q, AnalyticOnNhd ℂ (fun x => B x p q) (ball (0 : Point) r₁)) ∧
      A 0 = 1 ∧ B 0 = 1 ∧
      (∀ x ∈ ball (0 : Point) r₁, (A x).det = 1 ∧ (B x).det = 1 ∧
        ActualNonlinearMetricPullback.jacobian χ x * E_h x =
          E_g (χ x) * SpinTransportProduct.productMatrix (A x) (B x)) ∧
      (∀ x ∈ ball (0 : Point) r₁, ∀ v : Point, ∀ p q : SpinIndex,
        (B x * primedSpinConnDir h E_h x v) p q =
          (primedSpinConnDir g E_g (χ x) (fderiv ℂ χ x v) * B x) p q +
            fderiv ℂ (fun y => B y p q) x v) ∧
      (∀ (a : Bool),
        AnalyticOnNhd ℂ (fun p : Point × ℂ => spinMobiusMult (B p.1) a p.2)
          (ball (0 : Point) r₁ ×ˢ ball (0 : ℂ) 4) ∧
        AnalyticOnNhd ℂ (fun p : Point × ℂ => spinMobius (B p.1) a p.2)
          (ball (0 : Point) r₁ ×ˢ ball (0 : ℂ) 4) ∧
        AnalyticOnNhd ℂ (spinIncidenceLift χ B a)
          (ball (0 : Point) r₁ ×ˢ ball (0 : ℂ) 4)) ∧
      (∀ (a : Bool) (p : Point × ℂ), p.1 ∈ ball (0 : Point) r₁ → p.2 ∈ ball (0 : ℂ) 4 →
        ‖spinMobiusMult (B p.1) a p.2 - 1‖ < 1 / 4 ∧
        spinMobiusMult (B p.1) a p.2 ≠ 0 ∧
        deriv (fun ζ => spinMobius (B p.1) a ζ) p.2 = (spinMobiusMult (B p.1) a p.2)⁻¹ ^ 2 ∧
        (∑ A' : SpinIndex, ((B p.1).mulVec (alphaDualSpinor a)) A' *
            alphaPiLow a (spinMobius (B p.1) a p.2) A') = (spinMobiusMult (B p.1) a p.2)⁻¹ ∧
        (∀ W : Point × ℂ,
          alphaThetaForm h E_h a p W =
            spinMobiusMult (B p.1) a p.2 ^ 2 *
              alphaThetaForm g E_g a (spinIncidenceLift χ B a p)
                (fderiv ℂ (spinIncidenceLift χ B a) p W)) ∧
        (∀ C : SpinIndex,
          fderiv ℂ (spinIncidenceLift χ B a) p (alphaField h E_h a C p) =
            spinMobiusMult (B p.1) a p.2 •
              ∑ D : SpinIndex, A p.1 D C •
                alphaField g E_g a D (spinIncidenceLift χ B a p)) ∧
        (∀ C : SpinIndex,
          fderiv ℂ (fun q : Point × ℂ => spinMobiusMult (B q.1) a q.2) p (alphaField h E_h a C p) +
            spinMobiusMult (B p.1) a p.2 *
              alphaLineAlpha
                (primedSpinConnDir g E_g (χ p.1)
                  (fderiv ℂ (spinIncidenceLift χ B a) p (alphaField h E_h a C p)).1)
                a (spinMobius (B p.1) a p.2) =
            alphaLineAlpha (primedSpinConnDir h E_h p.1 (alphaSpaceVec E_h a C p)) a p.2 *
              spinMobiusMult (B p.1) a p.2)) ∧
      (∀ (x : Point) (ζ : ℂ), x ∈ ball (0 : Point) r₁ →
        ζ ∈ ball (0 : ℂ) 4 → ζ ≠ 0 → ζ⁻¹ ∈ ball (0 : ℂ) 4 →
        spinMobius (B x) false ζ ≠ 0 ∧
        (spinMobius (B x) false ζ)⁻¹ = spinMobius (B x) true ζ⁻¹ ∧
        spinMobiusMult (B x) false ζ * spinMobius (B x) false ζ =
          ζ * spinMobiusMult (B x) true ζ⁻¹)

end ProjectiveTwistorEinsteinGerms.Cards
