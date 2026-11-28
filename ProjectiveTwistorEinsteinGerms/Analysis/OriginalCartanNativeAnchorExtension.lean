module

public import ProjectiveTwistorEinsteinGerms.Analysis.OriginalCartanColumnExtension

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.OriginalCartanNativeAnchorExtension

open FixedTangent PlaneWaves Spinor FiniteCurvature SpinConnectionAlgebra
open ActualGroupedAnalyticRecordSpace NormalizedQGroupedInput NormalizedQGroupedCoefficientBounds
open ActualRecordNonlinearMajorantSum OriginalFiniteStepDomains
open OriginalCartanTransport OriginalCartanNativePrimitives OriginalCartanColumnExtension
open OriginalFlowPolynomialEvaluation OriginalCartanJointAnchor DirectionalDerivatives
open OriginalSpinExponential OriginalSpinExponentialBound OriginalSpinExponentialFlow
open OriginalSpinInfinitesimalTangentAction FullSpinBoundedParameters
open scoped Topology BigOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

def horizontalEvaluation {B A M R : ℝ} (d : StepDomain B A M R) (a : Index)
    (X : E → Record R) : E × ℂ → RecordPolynomial →ₐ[ℂ] ℂ :=
  fun y => evaluation d.radius (horizontalStep d a (X y.1) y.2)

def verticalEvaluation {A M R : ℝ} (d : StepDomain 2 A M R)
    (D F : SpinMatrix) (hD : TraceFree D) (hF : TraceFree F)
    (X : E → Record R) : E × ℂ → RecordPolynomial →ₐ[ℂ] ℂ :=
  fun y => evaluation d.radius (verticalStep d D F hD hF (X y.1) y.2)

/-- An actual horizontal native primitive constructs every transported old
column and the new literal column, with ALL anchors on a common positive ball.
Only the preceding-stage anchor is input; flow/derivative/analyticity witnesses
are derived from the actual weighted Record maps. -/
theorem exists_horizontal_extension {m : ℕ} {B A M R : ℝ}
    (d : StepDomain B A M R) (u : ℝ) (hu : 0 < u) (hur : u < d.radius)
    (hcap : theta groupedB u d.bound < 1) (a : Index) (ha : ‖basisDirection a‖ ≤ A)
    (X : E → Record R) (q₀ : E) (R₀ : ℝ) (hR₀ : 0 < R₀)
    (hX : AnalyticOnNhd ℂ X (Metric.ball q₀ R₀))
    (hbound : ∀ q ∈ Metric.ball q₀ R₀, ‖X q‖ ≤ M)
    (b : E → Fin m → Column) (v : Fin m → E) (hb : AnalyticAt ℂ b q₀)
    (hanchor : ∀ (i : Fin m) q, q ∈ Metric.ball q₀ R₀ → ∀ p,
      directional (v i) (fun w => evaluation R (X w) p) q =
        ∑ k : Fin 10, b q i k * evaluation R (X q) (direction k p)) :
    ∃ (c : E × ℂ → Fin (m+1) → Column) (r : ℝ), 0 < r ∧ r ≤ R₀ ∧
      ExtensionLaw (horizontalIndex a) (horizontalEvaluation d a X) b v q₀ c r := by
  let S := min R₀ d.time
  have hS : 0 < S := lt_min hR₀ d.time_pos
  have hparam : Metric.ball q₀ S ⊆ Metric.ball q₀ R₀ :=
    Metric.ball_subset_ball (min_le_left R₀ d.time)
  have hdom (y : E × ℂ) (hy : y ∈ Metric.ball (q₀, 0) S) :
      y.1 ∈ Metric.ball q₀ R₀ ∧ ‖y.2‖ < d.time := by
    have h := ball_projections q₀ S y hy
    exact ⟨hparam h.1, h.2.trans_le (min_le_right R₀ d.time)⟩
  obtain ⟨c, r, hr, hrs, hc⟩ := exists_column_extension (horizontalIndex a)
    (horizontalEvaluation d a X) (fun q => evaluation R (X q)) b v q₀ S hS
    (by
      intro p y hy
      exact evaluation_analyticAt d.radius (fun w : E × ℂ => horizontalStep d a (X w.1) w.2) y
        (horizontalStep_joint_analyticAt d a X y (hX y.1 (hdom y hy).1)
          (hbound y.1 (hdom y hy).1) ha (hdom y hy).2) p)
    hb
    (by
      intro p y hy
      exact horizontalStep_hasDerivAt d u hu hur hcap a (X y.1)
        (hbound y.1 (hdom y hy).1) ha y.2 (hdom y hy).2 p)
    (by
      intro q hq p
      exact horizontalStep_initial d a (X q) (hbound q (hparam hq)) ha p)
    (fun i q hq p => hanchor i q (hparam hq) p)
  exact ⟨c, r, hr, hrs.trans (min_le_left R₀ d.time), hc⟩

/-- The analogous genuine vertical extension for each ORIGINAL eta-skew
tenBasis direction. Factorization, native flow and ALL column/anchor solutions
are conclusions. No desired flow or residual-zero witness is an input. -/
theorem exists_vertical_extension {m : ℕ} {A M R : ℝ}
    (d : StepDomain 2 A M R) (hstrict : d.radius*d.K^2 < R)
    (s : Fin 3 ⊕ Fin 3) (L : ℝ) (hL : 0 ≤ L)
    (X : E → Record R) (q₀ : E) (R₀ : ℝ) (hR₀ : 0 < R₀)
    (hX : AnalyticOnNhd ℂ X (Metric.ball q₀ R₀))
    (b : E → Fin m → Column) (v : Fin m → E) (hb : AnalyticAt ℂ b q₀)
    (hanchor : ∀ (i : Fin m) q, q ∈ Metric.ball q₀ R₀ → ∀ p,
      directional (v i) (fun w => evaluation R (X w) p) q =
        ∑ k : Fin 10, b q i k * evaluation R (X q) (direction k p)) :
    let D := alpha (LinearMap.toMatrix' (verticalFrame s))
    let F := beta (LinearMap.toMatrix' (verticalFrame s))
    (∀ i j, ‖D i j‖ ≤ L) → (∀ i j, ‖F i j‖ ≤ L) →
    ∃ hD : TraceFree D, ∃ hF : TraceFree F,
      ∃ (c : E × ℂ → Fin (m+1) → Column) (r : ℝ), 0 < r ∧ r ≤ R₀ ∧
        ExtensionLaw (verticalIndex s) (verticalEvaluation d D F hD hF X) b v q₀ c r := by
  dsimp only
  intro hd hf
  obtain ⟨hD, hF, _hDF, htime⟩ :=
    uniform_vertical_tenBasis_equation R d.source_pos L hL s hd hf
  let S := min R₀ (timeRadius L)
  have hS : 0 < S := lt_min hR₀ (timeRadius_pos L hL)
  have hparam : Metric.ball q₀ S ⊆ Metric.ball q₀ R₀ :=
    Metric.ball_subset_ball (min_le_left R₀ (timeRadius L))
  have hdom (y : E × ℂ) (hy : y ∈ Metric.ball (q₀, 0) S) :
      y.1 ∈ Metric.ball q₀ R₀ ∧ ‖y.2‖ < timeRadius L := by
    have h := ball_projections q₀ S y hy
    exact ⟨hparam h.1, h.2.trans_le (min_le_right R₀ (timeRadius L))⟩
  obtain ⟨c, r, hr, hrs, hc⟩ := exists_column_extension (verticalIndex s)
    (verticalEvaluation d _ _ hD hF X) (fun q => evaluation R (X q)) b v q₀ S hS
    (by
      intro p y hy
      exact evaluation_analyticAt d.radius
        (fun w : E × ℂ => verticalStep d _ _ hD hF (X w.1) w.2) y
        (verticalStep_joint_analyticAt d hstrict _ _ hD hF X y
          (hX y.1 (hdom y hy).1)
          (entries_bound L hL _ _ hD hF hd hf y.2 (hdom y hy).2.le)) p)
    hb
    (by
      intro p y hy
      exact htime A M d hstrict (X y.1) y.2 (hdom y hy).2 p)
    (by
      intro q _ p
      exact verticalStep_initial d hstrict _ _ hD hF (X q) p)
    (fun i q hq p => hanchor i q (hparam hq) p)
  exact ⟨hD, hF, c, r, hr, hrs.trans (min_le_left R₀ (timeRadius L)), hc⟩

end ProjectiveTwistorEinsteinGerms.OriginalCartanNativeAnchorExtension
