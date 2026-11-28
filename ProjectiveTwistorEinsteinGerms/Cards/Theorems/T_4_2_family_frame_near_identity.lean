module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_1_normal_frames

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves

/-- A bounded analytic family of marked metrics has radial orthonormal frames
on one ball, where all frame and inverse-frame entries are within `1/100`
of the marked frame. The ball is chosen from the common metric bounds. -/
def T_4_2_family_frame_near_identity : Prop :=
  ∀ ρ₀ B : ℝ, 0 < ρ₀ →
    ∃ R : ℝ, 0 < R ∧ R < ρ₀ ∧
      ∀ (Q : Type) [NormedAddCommGroup Q] [NormedSpace ℂ Q] [CompleteSpace Q]
        (U : Set Q) (g : Q × Point → Matrix Index Index ℂ),
        IsOpen U →
        (∀ a b, AnalyticOnNhd ℂ (fun p => g p a b) (U ×ˢ Metric.ball (0 : Point) ρ₀)) →
        (∀ p ∈ U ×ˢ Metric.ball (0 : Point) ρ₀,
          (∀ a b, g p a b = g p b a) ∧ (g p).det ≠ 0 ∧
          ∀ a b, ‖g p a b‖ ≤ B ∧ ‖(g p)⁻¹ a b‖ ≤ B) →
        (∀ q ∈ U, g (q, 0) = metric) →
        ∃ F : Q × Point → Matrix Index Index ℂ,
          (∀ a b, AnalyticOnNhd ℂ (fun p => F p a b) (U ×ˢ Metric.ball (0 : Point) R)) ∧
          ∀ q ∈ U, IsRadialFrameOn (fun x => g (q, x)) R (fun x => F (q, x)) ∧
            ∀ x : Point, ‖x‖ < R → ∀ a b : Index,
              ‖F (q, x) a b - (1 : Matrix Index Index ℂ) a b‖ ≤ 1 / 100 ∧
              ‖(F (q, x))⁻¹ a b - (1 : Matrix Index Index ℂ) a b‖ ≤ 1 / 100

end ProjectiveTwistorEinsteinGerms.Cards
