module

public import ProjectiveTwistorEinsteinGerms.Analysis.OriginalAnalyticFormalRealization
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_1_normal_frames

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter
open scoped Topology BigOperators

/-- Uniform radial parallel frames for bounded analytic metric families (manuscript 516:
"radial spin parallel transport"). For every `ρ > 0` and bound `K` there is `0 < ρ' ≤ ρ` such
that for every open `U` in a complete complex normed space and every family `h` analytic on
`U × ball 0 ρ`, symmetric, nondegenerate, with entries of `h` and `h⁻¹` bounded by `K`, there is
a frame field `F` jointly analytic on `U × ball 0 ρ'` which, whenever `h_q(0) = η`, is a
radially parallel `h_q`-orthonormal frame on `ball 0 ρ'` with `F_q(0) = 1`. -/
def T_4_1_family_radial_frame : Prop :=
  ∀ ρ K : ℝ, 0 < ρ → ∃ ρ' : ℝ, 0 < ρ' ∧ ρ' ≤ ρ ∧
    ∀ (Q : Type) [NormedAddCommGroup Q] [NormedSpace ℂ Q] [CompleteSpace Q]
      (U : Set Q) (h : Q × Point → Matrix Index Index ℂ),
      IsOpen U →
      (∀ a b, AnalyticOnNhd ℂ (fun p => h p a b) (U ×ˢ Metric.ball (0 : Point) ρ)) →
      (∀ p ∈ U ×ˢ Metric.ball (0 : Point) ρ,
        (∀ a b, h p a b = h p b a) ∧ (h p).det ≠ 0 ∧
        ∀ a b, ‖h p a b‖ ≤ K ∧ ‖(h p)⁻¹ a b‖ ≤ K) →
      ∃ F : Q × Point → Matrix Index Index ℂ,
        (∀ i k, AnalyticOnNhd ℂ (fun p => F p i k) (U ×ˢ Metric.ball (0 : Point) ρ')) ∧
        ∀ q ∈ U, h (q, 0) = metric →
          IsRadialFrameOn (fun x => h (q, x)) ρ' (fun x => F (q, x))

end ProjectiveTwistorEinsteinGerms.Cards
