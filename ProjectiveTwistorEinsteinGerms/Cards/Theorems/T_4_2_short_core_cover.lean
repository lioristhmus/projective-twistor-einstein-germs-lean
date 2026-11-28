module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_sky_family
public import Mathlib.Analysis.InnerProductSpace.PiL2

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields WithLp

/-- All nonzero null velocities over one inner Hermitian ball have a compact-core
spin chart with their actual ray hit on its retained transverse parent. -/
def T_4_2_short_core_cover : Prop :=
  ∀ (g : MetricField) (F : Point → Matrix Index Index ℂ) (γ : Point → Point → ℂ → Point)
    (ρ₀ R K T : ℝ), IsHitFlowData g F γ ρ₀ R K T →
    ∀ δ : ℝ, 0 < δ → δ ≤ R →
    ∀ (x k : Point), ‖(toLp 2 x : EuclideanSpace ℂ Index)‖ < δ/5 →
      k ≠ 0 → metricPair (g x) k k = 0 →
      ∃ (c : Bool × Bool) (z : ℂ × ℂ) (a : ℂˣ),
        ‖z.1‖ ≤ 1 ∧ ‖z.2‖ ≤ 1 ∧ k = (a:ℂ) • (F x).mulVec (nullDir c z) ∧
        let b := skyBranch F γ T δ x c z
        skyHits F γ T δ x c z b.1 b.2.1 b.2.2 ∧
          ‖b.2.2‖ ≤ 32/15*‖x‖ ∧ ‖hitBase c b.1‖ ≤ 9/2*‖x‖ ∧ 17/20 ≤ ‖b.2.1‖

end ProjectiveTwistorEinsteinGerms.Cards
