module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_einstein_germ
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_1_normal_frames
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_7_2_weyl_spinors
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_7_spin_swap

/-!
# Transport of Einstein metrics, radial frames, and chiral Weyl spinors under spin-factor swap (PB-3)

Proves that `spinSwap` preserves `IsMarkedEinsteinGerm`, `IsMarkedNormalEinsteinOn`,
`IsRadialFrameOn`, and `FixedMarkIsometric`, and interchanges `negativeWeylSpinor` with
`positiveWeylSpinor` point-for-point on the normal ball.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Metric

/-- Block PB-3a: invariance of marked Einstein germs, marked normal coordinates, radial
orthonormal frames, and fixed-mark isometries under `spinSwap`, together with exact exchange
`negativeWeylSpinor (spinSwap h, spinSwap E) = positiveWeylSpinor (h, E) ∘ spinSwapPoint`. -/
def T_7_2_swap_transport : Prop :=
  (∀ (Λ : ℂ) (g : MetricField),
    IsMarkedEinsteinGerm Λ g → IsMarkedEinsteinGerm Λ (spinSwapMetric g)) ∧
  (∀ (Λ : ℂ) (h : MetricField) (ρ : ℝ),
    IsMarkedNormalEinsteinOn Λ h ρ → IsMarkedNormalEinsteinOn Λ (spinSwapMetric h) ρ) ∧
  (∀ (h : MetricField) (ρ : ℝ) (E : Point → Matrix Index Index ℂ),
    IsRadialFrameOn h ρ E → IsRadialFrameOn (spinSwapMetric h) ρ (spinSwapFrame E)) ∧
  (∀ (g h : MetricField),
    FixedMarkIsometric g h → FixedMarkIsometric (spinSwapMetric g) (spinSwapMetric h)) ∧
  (∀ (Λ : ℂ) (h : MetricField) (E : Point → Matrix Index Index ℂ) (x : Point)
    (A B C D : SpinIndex),
    negativeWeylSpinor Λ (spinSwapMetric h) (spinSwapFrame E) x A B C D =
      positiveWeylSpinor Λ h E (spinSwapPoint x) A B C D) ∧
  (∀ (Λ : ℂ) (h : MetricField) (E : Point → Matrix Index Index ℂ) (x : Point)
    (A B C D : SpinIndex),
    positiveWeylSpinor Λ (spinSwapMetric h) (spinSwapFrame E) x A B C D =
      negativeWeylSpinor Λ h E (spinSwapPoint x) A B C D)

end ProjectiveTwistorEinsteinGerms.Cards
