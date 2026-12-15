module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_7_2_weyl_spinors
public import ProjectiveTwistorEinsteinGerms.Spinor.SpinConnectionAlgebra

/-!
# Proposition 7.1 (Stage 4B): Framed Levi-Civita connection and primed spin curvature

For an analytic symmetric metric field `g` and an analytic `g`-orthonormal frame `E`
(`(E x)ᵀ * g x * E x = FixedTangent.metric`) on `Metric.ball 0 r` (`r > 0`), establishes the
properties of the framed Levi-Civita connection
`ω x a := (E x)⁻¹ * (∂_{E_a} E x + Γ(E_a) x * E x)` and its spin-connection components
`α x a := SpinConnectionAlgebra.alpha (ω x a)`, `β x a := SpinConnectionAlgebra.beta (ω x a)`:
1. Nondegeneracy `(g x).det ≠ 0` and `(E x).det ≠ 0` on `Metric.ball 0 r`.
2. Analyticity of `ω x a i j` on `Metric.ball 0 r`.
3. `EtaSkew (ω x a)`, `TraceFree (α x a)`, `TraceFree (β x a)`, and
   `ω x a = tensorSum (α x a) (β x a)`.
4. Torsion-free frame Lie bracket: `[E_a, E_b] = ∑ c, (ω x a c b - ω x b c a) * E_c`.
5. Primed spin curvature formula:
   `∂_{E_a} β_b - ∂_{E_b} β_a + [β_a, β_b] - ∑ c, (ω_a c b - ω_b c a) β_c = β(e, c ↦ ∑_d η^{ed} R_E(a,b,c,d))`.
6. Algebraic symmetries `OrderZeroCurvature.IsAlgebraic (framedCurvature g E x)`.
7. Framed-to-coordinate Ricci and scalar curvature equivalence on `Metric.ball 0 r`.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields
open ActualMetricCovariantSlotCommutator
open scoped BigOperators Matrix

/-- Framed Levi-Civita connection, Lie bracket, primed spin curvature, algebraic symmetries,
and framed-to-coordinate Ricci/scalar curvature bridge on a ball. -/
def T_7_1_framed_connection_curvature : Prop :=
  ∀ (g : MetricField) (E : Point → Matrix Index Index ℂ) (r : ℝ), 0 < r →
    (∀ i j : Index, AnalyticOnNhd ℂ (fun x => g x i j) (Metric.ball (0 : Point) r)) →
    (∀ x ∈ Metric.ball (0 : Point) r, ∀ i j : Index, g x i j = g x j i) →
    (∀ i j : Index, AnalyticOnNhd ℂ (fun x => E x i j) (Metric.ball (0 : Point) r)) →
    (∀ x ∈ Metric.ball (0 : Point) r, (E x)ᵀ * g x * E x = metric) →
    let ω : Point → Index → Matrix Index Index ℂ := fun x a =>
      (E x)⁻¹ * Matrix.of (fun m b =>
        (∑ p : Index, E x p a * coordPartial p (fun y => E y m b) x) +
          ∑ p : Index, ∑ q : Index,
            E x p a * connection g (ordinaryMetricInverse g) x p q m * E x q b)
    let α : Point → Index → SpinConnectionAlgebra.SpinMatrix :=
      fun x a => SpinConnectionAlgebra.alpha (ω x a)
    let β : Point → Index → SpinConnectionAlgebra.SpinMatrix :=
      fun x a => SpinConnectionAlgebra.beta (ω x a)
    (∀ x ∈ Metric.ball (0 : Point) r, (g x).det ≠ 0 ∧ (E x).det ≠ 0) ∧
    (∀ a i j : Index, AnalyticOnNhd ℂ (fun x => ω x a i j) (Metric.ball (0 : Point) r)) ∧
    (∀ x ∈ Metric.ball (0 : Point) r, ∀ a : Index,
      SpinConnectionAlgebra.EtaSkew (ω x a) ∧
      SpinConnectionAlgebra.TraceFree (α x a) ∧
      SpinConnectionAlgebra.TraceFree (β x a) ∧
      ω x a = SpinConnectionAlgebra.tensorSum (α x a) (β x a)) ∧
    (∀ x ∈ Metric.ball (0 : Point) r, ∀ a b m : Index,
      (∑ p : Index, E x p a * coordPartial p (fun y => E y m b) x) -
        (∑ p : Index, E x p b * coordPartial p (fun y => E y m a) x) =
        ∑ c : Index, (ω x a c b - ω x b c a) * E x m c) ∧
    (∀ x ∈ Metric.ball (0 : Point) r, ∀ a b : Index, ∀ p' q' : SpinIndex,
      (∑ s : Index, E x s a * coordPartial s (fun y => β y b p' q') x) -
        (∑ s : Index, E x s b * coordPartial s (fun y => β y a p' q') x) +
        (β x a * β x b - β x b * β x a) p' q' -
        ∑ c : Index, (ω x a c b - ω x b c a) * β x c p' q' =
        SpinConnectionAlgebra.beta
          (fun e c => ∑ d : Index, metricInverse e d * framedCurvature g E x a b c d) p' q') ∧
    (∀ x ∈ Metric.ball (0 : Point) r,
      OrderZeroCurvature.IsAlgebraic (framedCurvature g E x)) ∧
    (∀ x ∈ Metric.ball (0 : Point) r,
      let Scal_fr : ℂ := ∑ b : Index, ∑ c : Index,
        metricInverse b c * OrderZeroCurvature.ricci (framedCurvature g E x) b c
      WaveMetricGeometry.scalarCurvature g (ordinaryMetricInverse g) x = Scal_fr ∧
      ((∀ b c : Index, OrderZeroCurvature.ricci (framedCurvature g E x) b c =
          (Scal_fr / 4) * metric b c) →
        ∀ b c : Index, WaveMetricGeometry.ricci g (ordinaryMetricInverse g) x b c =
          (WaveMetricGeometry.scalarCurvature g (ordinaryMetricInverse g) x / 4) * g x b c))

end ProjectiveTwistorEinsteinGerms.Cards
