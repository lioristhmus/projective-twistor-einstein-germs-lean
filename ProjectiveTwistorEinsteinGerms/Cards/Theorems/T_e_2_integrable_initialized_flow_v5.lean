module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_7_alpha_fields
public import Mathlib.Analysis.Calculus.VectorField

@[expose] public section

noncomputable section
open scoped Topology

namespace ProjectiveTwistorEinsteinGerms.Cards

open Filter
open FixedTangent PlaneWaves CoordinateFields Metric
open scoped BigOperators

/-- An integrable projective alpha distribution in a marked radial frame.
Involutivity is only required on the germ of each normalized basis.
No Einstein, Weyl or relative line-flatness hypothesis is imposed.
Simultaneous flow with hits and sections in both charts. -/
def T_e_2_integrable_initialized_flow_v5 : Prop :=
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
    ∃ (V : Set P) (R s t : ℝ)
      (Ψ : P → Bool → (Fin 2 → ℂ) → Point × ℂ → Point × ℂ)
      (H : P → Bool → Point × ℂ → Fin 3 → ℂ)
      (Γ : P → Bool → (Fin 2 → ℂ) → (Fin 3 → ℂ) → Point × ℂ),
      IsOpen V ∧ K ⊆ V ∧ V ⊆ W ∧ 0 < t ∧ 4 * t ≤ s ∧ s ≤ R ∧ R ≤ ρ ∧
      (∀ b a p, H b a p = alphaProj a (Ψ b a (-alphaFree a p.1) p)) ∧
      (∀ b a y z, Γ b a y z = Ψ b a y (alphaSection a z)) ∧
      (∀ a A,
        AnalyticOnNhd ℂ (fun q : P × (Point × ℂ) => alphaFieldNorm (g q.1) (E q.1) a A q.2)
          (V ×ˢ (ball (0 : Point) R ×ˢ ball (0 : ℂ) 4)) ∧
        AnalyticOnNhd ℂ (fun q : P × (Point × ℂ) => alphaRelConn (g q.1) (E q.1) a A q.2)
          (V ×ˢ (ball (0 : Point) R ×ˢ ball (0 : ℂ) 4))) ∧
      (∀ a, AnalyticOnNhd ℂ (fun q : P × ((Fin 2 → ℂ) × (Point × ℂ)) => Ψ q.1 a q.2.1 q.2.2)
        (V ×ˢ (ball (0 : Fin 2 → ℂ) s ×ˢ (ball (0 : Point) s ×ˢ ball (0 : ℂ) (7 / 2))))) ∧
      (∀ a, AnalyticOnNhd ℂ (fun q : P × (Point × ℂ) => H q.1 a q.2)
        (V ×ˢ (ball (0 : Point) s ×ˢ ball (0 : ℂ) (7 / 2)))) ∧
      (∀ a, AnalyticOnNhd ℂ (fun q : P × ((Fin 2 → ℂ) × (Fin 3 → ℂ)) => Γ q.1 a q.2.1 q.2.2)
        (V ×ˢ (ball (0 : Fin 2 → ℂ) s ×ˢ
          {z : Fin 3 → ℂ | ‖z 0‖ < s ∧ ‖z 1‖ < s ∧ ‖z 2‖ < 7 / 2}))) ∧
      (∀ p ∈ V, ∀ (a : Bool) (z : Point × ℂ), z.1 ∈ ball (0 : Point) R → z.2 ∈ ball (0 : ℂ) 4 →
        (alphaFreeMinor (E p) a z).det ≠ 0 ∧
        (∀ A : SpinIndex, AnalyticAt ℂ (alphaFieldNorm (g p) (E p) a A) z ∧
          alphaFree a (alphaFieldNorm (g p) (E p) a A z).1 = Pi.single A 1 ∧
          alphaThetaForm (g p) (E p) a z (alphaFieldNorm (g p) (E p) a A z) = 0) ∧
        VectorField.lieBracket ℂ (alphaFieldNorm (g p) (E p) a 0)
          (alphaFieldNorm (g p) (E p) a 1) z = 0 ∧
        (∀ A : SpinIndex, AnalyticAt ℂ (alphaRelConn (g p) (E p) a A) z)) ∧
      ∀ b ∈ V, ∀ a,
        (∀ p ∈ ball (0 : Point) s ×ˢ ball (0 : ℂ) (7 / 2), Ψ b a 0 p = p) ∧
        (∀ y ∈ ball (0 : Fin 2 → ℂ) s, ∀ p ∈ ball (0 : Point) s ×ˢ ball (0 : ℂ) (7 / 2),
          Ψ b a y p ∈ ball (0 : Point) R ×ˢ ball (0 : ℂ) 4 ∧
          HasFDerivAt (fun u : Fin 2 → ℂ => Ψ b a u p)
            ((ContinuousLinearMap.proj (0 : Fin 2) : (Fin 2 → ℂ) →L[ℂ] ℂ).smulRight
                (alphaFieldNorm (g b) (E b) a 0 (Ψ b a y p)) +
              (ContinuousLinearMap.proj (1 : Fin 2) : (Fin 2 → ℂ) →L[ℂ] ℂ).smulRight
                (alphaFieldNorm (g b) (E b) a 1 (Ψ b a y p))) y ∧
          alphaFree a (Ψ b a y p).1 = alphaFree a p.1 + y) ∧
        (∀ y u : Fin 2 → ℂ, y ∈ ball (0 : Fin 2 → ℂ) s → u ∈ ball (0 : Fin 2 → ℂ) s →
          y + u ∈ ball (0 : Fin 2 → ℂ) s →
          ∀ p ∈ ball (0 : Point) s ×ˢ ball (0 : ℂ) (7 / 2),
            Ψ b a y p ∈ ball (0 : Point) s ×ˢ ball (0 : ℂ) (7 / 2) →
            Ψ b a u (Ψ b a y p) = Ψ b a (y + u) p) ∧
        (∀ ζ ∈ ball (0 : ℂ) (7 / 2), H b a (0, ζ) = ![0, 0, ζ] ∧
          ∀ dx dζ, fderiv ℂ (H b a) (0, ζ) (dx, dζ) =
            ![∑ A', dx (0, A') * alphaPiLow a ζ A', ∑ A', dx (1, A') * alphaPiLow a ζ A', dζ]) ∧
        (∀ y ∈ closedBall (0 : Fin 2 → ℂ) (2 * t),
          ∀ p ∈ closedBall (0 : Point) t ×ˢ closedBall (0 : ℂ) 2,
            Ψ b a y p ∈ ball (0 : Point) s ×ˢ ball (0 : ℂ) (7 / 2)) ∧
        (∀ p ∈ ball (0 : Point) t ×ˢ ball (0 : ℂ) 2,
          Γ b a (alphaFree a p.1) (H b a p) = p ∧
          (fderiv ℂ (H b a) p (0, 1)) 2 ≠ 0 ∧
          (∀ A : SpinIndex, fderiv ℂ (H b a) p (alphaFieldNorm (g b) (E b) a A p) = 0) ∧
          ∀ y ∈ ball (0 : Fin 2 → ℂ) t, H b a (Ψ b a y p) = H b a p) ∧
        (∀ z : Fin 3 → ℂ, ‖z 0‖ < t → ‖z 1‖ < t → ‖z 2‖ < 2 →
          Γ b a 0 z = alphaSection a z ∧ H b a (alphaSection a z) = z ∧
          ∀ y ∈ ball (0 : Fin 2 → ℂ) t,
            alphaFree a (Γ b a y z).1 = y ∧ H b a (Γ b a y z) = z)

end ProjectiveTwistorEinsteinGerms.Cards
