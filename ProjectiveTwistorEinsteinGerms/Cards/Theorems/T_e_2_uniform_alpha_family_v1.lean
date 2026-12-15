module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_7_alpha_fields
public import Mathlib.Analysis.Calculus.VectorField

/-!
# Appendix E.2 and E.6. Uniform normalized alpha fields before the flow construction

The parameters range over an open set of a finite-dimensional complex normed space.
We start in marked normal coordinates with jointly holomorphic radial frames.
The common open parameter set retains an arbitrary nonempty compact subset.
No atlas, holomorphic flow or joint regularity of normalized fields is input.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Metric

/-- The two normalized fields and their relative line connections are jointly analytic
on a common parent. On each fiber the fields commute, are horizontal and have the specified
free projection, and the connection is relatively closed. This is the input to the
parameter-dependent flow construction. -/
def T_e_2_uniform_alpha_family_v1 : Prop :=
  ∀ (P : Type) [NormedAddCommGroup P] [NormedSpace ℂ P] [FiniteDimensional ℂ P]
    (W K : Set P) (Λ : P → ℂ) (g : P → MetricField) (ρ : ℝ)
    (E : P → Point → Matrix Index Index ℂ),
    IsOpen W → IsCompact K → K.Nonempty → K ⊆ W →
    (∀ p ∈ W, IsMarkedNormalEinsteinOn (Λ p) (g p) ρ ∧ IsRadialFrameOn (g p) ρ (E p) ∧
      ∀ x ∈ ball (0 : Point) ρ, ∀ A B C D : SpinIndex,
        negativeWeylSpinor (Λ p) (g p) (E p) x A B C D = 0) →
    (∀ i j, AnalyticOnNhd ℂ (fun q : P × Point => g q.1 q.2 i j) (W ×ˢ ball (0 : Point) ρ)) →
    (∀ i j, AnalyticOnNhd ℂ (fun q : P × Point => E q.1 q.2 i j) (W ×ˢ ball (0 : Point) ρ)) →
    ∃ (V : Set P) (R : ℝ), IsOpen V ∧ K ⊆ V ∧ V ⊆ W ∧ 0 < R ∧ R ≤ ρ ∧
      (∀ a A,
        AnalyticOnNhd ℂ (fun q : P × (Point × ℂ) => alphaFieldNorm (g q.1) (E q.1) a A q.2)
          (V ×ˢ (ball (0 : Point) R ×ˢ ball (0 : ℂ) 4)) ∧
        AnalyticOnNhd ℂ (fun q : P × (Point × ℂ) => alphaRelConn (g q.1) (E q.1) a A q.2)
          (V ×ˢ (ball (0 : Point) R ×ˢ ball (0 : ℂ) 4))) ∧
      ∀ p ∈ V, ∀ (a : Bool) (z : Point × ℂ), z.1 ∈ ball (0 : Point) R → z.2 ∈ ball (0 : ℂ) 4 →
        (alphaFreeMinor (E p) a z).det ≠ 0 ∧
        (∀ A : SpinIndex, AnalyticAt ℂ (alphaFieldNorm (g p) (E p) a A) z ∧
          alphaFree a (alphaFieldNorm (g p) (E p) a A z).1 = Pi.single A 1 ∧
          alphaThetaForm (g p) (E p) a z (alphaFieldNorm (g p) (E p) a A z) = 0) ∧
        VectorField.lieBracket ℂ (alphaFieldNorm (g p) (E p) a 0)
          (alphaFieldNorm (g p) (E p) a 1) z = 0 ∧
        (∀ A : SpinIndex, AnalyticAt ℂ (alphaRelConn (g p) (E p) a A) z) ∧
        fderiv ℂ (alphaRelConn (g p) (E p) a 1) z (alphaFieldNorm (g p) (E p) a 0 z) =
          fderiv ℂ (alphaRelConn (g p) (E p) a 0) z (alphaFieldNorm (g p) (E p) a 1 z)

end ProjectiveTwistorEinsteinGerms.Cards
