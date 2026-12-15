module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_3_ordinary_label
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_germ_records
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_1_normal_frames
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_7_2_weyl_spinors
public import ProjectiveTwistorEinsteinGerms.Spinor.SpinConnectionAlgebra

/-!
# Proposition 7.1 (Stage 4A): Spin-curvature cubic vanishing, `SO(4, ℂ)` invariance, Schur's lemma,
and negative Weyl record vanishing

Three reusable geometric/algebraic bridges for Proposition 7.1:
1. **Cubic-vanishing + `SO(4, ℂ)` invariance**: for any algebraic curvature tensor `C` whose primed
   spin curvature `F⁻_{ab} = β(e, c ↦ ∑_d η^{ed} C_{abcd})` satisfies the incidence cubic identity
   `(ζ F⁻_{(A,0),b} - F⁻_{(A,1),b}) 0 1 - 2 ζ (·) 0 0 - ζ² (·) 1 0 = 0` for all `A, b, ζ`:
   * `C` is Einstein: `ricci C b c = (Scal(C) / 4) * η_{bc}`;
   * `readMinus (weylPart (Scal(C) / 4) C) = 0`;
   * for every `P ∈ SO(4, ℂ)` (`Pᵀ η P = η`, `P.det = 1`), the `P`-transformed tensor `C_P` also
     satisfies `readMinus (weylPart (Scal(C) / 4) C_P) = 0`.
2. **Schur's lemma on a ball**: if an analytic symmetric nondegenerate metric field `g` on
   `Metric.ball 0 r` (`r > 0`) satisfies `Ric(g, x) = (Scal(g, x) / 4) * g(x)` on `Metric.ball 0 r`,
   then `Scal(g, x) = markScalarCurvature g` for all `x ∈ Metric.ball 0 r`.
3. **Negative Weyl vanishing implies vanishing negative free records**: on a marked normal Einstein
   ball `(Λ, h, ρ)` with radial frame `E` on `Metric.ball 0 s` (`0 < s ≤ ρ`), if
   `negativeWeylSpinor Λ h E x A B C D = 0` for all `x ∈ Metric.ball 0 s`, then
   `∀ r : ℕ, germMinusRecord Λ h r = 0`.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields
open ActualMetricCovariantSlotCommutator
open scoped BigOperators Matrix

/-- Spin-curvature cubic vanishing + `SO(4, ℂ)` invariance, Schur's lemma on a ball, and vanishing
of negative free records from vanishing negative Weyl spinor on a normal ball. -/
def T_7_1_spin_curvature_algebra : Prop :=
  (∀ (C : OrderZeroCurvature.Tensor),
    OrderZeroCurvature.IsAlgebraic C →
    (let Fminus : Index → Index → SpinConnectionAlgebra.SpinMatrix :=
        fun a b => SpinConnectionAlgebra.beta
          (fun e c => ∑ d : Index, metricInverse e d * C a b c d)
      ∀ (A : SpinIndex) (b : Index) (ζ : ℂ),
        (ζ * Fminus (A, 0) b 0 1 - Fminus (A, 1) b 0 1) -
          2 * ζ * (ζ * Fminus (A, 0) b 0 0 - Fminus (A, 1) b 0 0) -
          ζ ^ 2 * (ζ * Fminus (A, 0) b 1 0 - Fminus (A, 1) b 1 0) = 0) →
    let Scal : ℂ := ∑ b : Index, ∑ c : Index, metricInverse b c * OrderZeroCurvature.ricci C b c
    (∀ b c : Index, OrderZeroCurvature.ricci C b c = (Scal / 4) * metric b c) ∧
    (∀ (P : Matrix Index Index ℂ), Pᵀ * metric * P = metric → P.det = 1 →
      let CP : OrderZeroCurvature.Tensor := fun a b c d =>
        ∑ a' : Index, ∑ b' : Index, ∑ c' : Index, ∑ d' : Index,
          C a' b' c' d' * P a' a * P b' b * P c' c * P d' d
      ∀ A B C' D : SpinIndex,
        OrderZeroCurvature.readMinus (OrderZeroCurvature.weylPart (Scal / 4) CP) A B C' D = 0)) ∧
  (∀ (g : MetricField) (r : ℝ), 0 < r →
    (∀ i j : Index, AnalyticOnNhd ℂ (fun x => g x i j) (Metric.ball (0 : Point) r)) →
    (∀ x ∈ Metric.ball (0 : Point) r, (g x).det ≠ 0) →
    (∀ x ∈ Metric.ball (0 : Point) r, ∀ i j : Index, g x i j = g x j i) →
    (∀ x ∈ Metric.ball (0 : Point) r, ∀ b c : Index,
      WaveMetricGeometry.ricci g (ordinaryMetricInverse g) x b c =
        (WaveMetricGeometry.scalarCurvature g (ordinaryMetricInverse g) x / 4) * g x b c) →
    ∀ x ∈ Metric.ball (0 : Point) r,
      WaveMetricGeometry.scalarCurvature g (ordinaryMetricInverse g) x = markScalarCurvature g) ∧
  (∀ (Λ : ℂ) (h : MetricField) (ρ s : ℝ) (E : Point → Matrix Index Index ℂ),
    IsMarkedNormalEinsteinOn Λ h ρ → 0 < s → s ≤ ρ → IsRadialFrameOn h s E →
    (∀ x ∈ Metric.ball (0 : Point) s, ∀ A B C' D : SpinIndex,
      negativeWeylSpinor Λ h E x A B C' D = 0) →
    ∀ r : ℕ, germMinusRecord Λ h r = 0)

end ProjectiveTwistorEinsteinGerms.Cards
