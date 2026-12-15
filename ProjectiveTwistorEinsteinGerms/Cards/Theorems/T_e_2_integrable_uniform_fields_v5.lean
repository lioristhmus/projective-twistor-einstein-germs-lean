module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_7_alpha_fields
public import Mathlib.Analysis.Calculus.VectorField

@[expose] public section

noncomputable section
open scoped Topology

namespace ProjectiveTwistorEinsteinGerms.Cards

open Filter
open FixedTangent PlaneWaves CoordinateFields Metric

/-- An integrable projective alpha distribution in a marked radial frame.
Involutivity is only required on the germ of each normalized basis.
No Einstein, Weyl or relative line-flatness hypothesis is imposed.
Uniform analyticity and commutation on a common parent. -/
def T_e_2_integrable_uniform_fields_v5 : Prop :=
  ∀ (P : Type) [NormedAddCommGroup P] [NormedSpace ℂ P] [FiniteDimensional ℂ P]
    (W K : Set P) (g : P → MetricField) (ρ : ℝ)
    (E : P → Point → Matrix Index Index ℂ),
    IsOpen W → IsCompact K → K.Nonempty → K ⊆ W →
    (∀ p ∈ W,
      (0 < ρ ∧ ∀ x ∈ ball (0 : Point) ρ, (g p x).det ≠ 0) ∧
      IsRadialFrameOn (g p) ρ (E p) ∧
      ∀ a : Bool, ∀ᶠ z : Point × ℂ in 𝓝 ((0 : Point),(0 : ℂ)),
        let X := alphaFieldNorm (g p) (E p) a
        ∃ c d : ℂ, VectorField.lieBracket ℂ (X 0) (X 1) z =
          c • X 0 z + d • X 1 z) →
    (∀ i j, AnalyticOnNhd ℂ (fun q : P × Point => g q.1 q.2 i j) (W ×ˢ ball (0 : Point) ρ)) →
    (∀ i j, AnalyticOnNhd ℂ (fun q : P × Point => E q.1 q.2 i j) (W ×ˢ ball (0 : Point) ρ)) →
    ∃ (V : Set P) (R : ℝ), IsOpen V ∧ K ⊆ V ∧ V ⊆ W ∧ 0 < R ∧ R ≤ ρ ∧
      (∀ a A,
        AnalyticOnNhd ℂ (fun q : P × (Point × ℂ) => alphaFieldNorm (g q.1) (E q.1) a A q.2)
          (V ×ˢ (ball (0 : Point) R ×ˢ ball (0 : ℂ) 4)) ∧
        AnalyticOnNhd ℂ (fun q : P × (Point × ℂ) => alphaRelConn (g q.1) (E q.1) a A q.2)
          (V ×ˢ (ball (0 : Point) R ×ˢ ball (0 : ℂ) 4))) ∧
      (∀ b ∈ V, ∀ m, primedSpinConn (g b) (E b) 0 m = 0) ∧
      ∀ p ∈ V, ∀ (a : Bool) (z : Point × ℂ), z.1 ∈ ball (0 : Point) R → z.2 ∈ ball (0 : ℂ) 4 →
        (alphaFreeMinor (E p) a z).det ≠ 0 ∧
        (∀ A : SpinIndex, AnalyticAt ℂ (alphaFieldNorm (g p) (E p) a A) z ∧
          alphaFree a (alphaFieldNorm (g p) (E p) a A z).1 = Pi.single A 1 ∧
          alphaThetaForm (g p) (E p) a z (alphaFieldNorm (g p) (E p) a A z) = 0) ∧
        VectorField.lieBracket ℂ (alphaFieldNorm (g p) (E p) a 0)
          (alphaFieldNorm (g p) (E p) a 1) z = 0 ∧
        (∀ A : SpinIndex, AnalyticAt ℂ (alphaRelConn (g p) (E p) a A) z)

end ProjectiveTwistorEinsteinGerms.Cards
