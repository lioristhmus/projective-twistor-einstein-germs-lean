module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_moser_sky_defs_v1

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Metric Amplitude
open scoped Topology

/-- The only differential overlap input is the four-component conormal
transport at the true moving angle. The inverse metric, northern samples,
holomorphy of the quadratic, and its overlap transport are all outputs
of the graph computation. The spatial ball is independent of direction. -/
def T_5_moser_whole_sky_metric_v1 : Prop :=
  ∀ (N : ℕ) (R δ : ℝ), 1 < R → 0 < δ →
    ∀ (F : P1P1Chart → ℂ × (Point × K5Dir) → ℂ)
      (ind : P1P1Chart → P1P1Chart → Prop),
    (∀ σ τ, σ ≠ τ → ind σ τ ∨ ind τ σ) →
    (∀ x ∈ ball (0 : Point) δ, ∀ σ p, p ∈ p1p1ChartDomain R →
      AnalyticAt ℂ (F σ) (0, x, ![p.1, p.2])) →
    (∀ j : Fin 9, let u : ℂ × ℂ := nineDirectionGrid j
      ∀ᶠ y in 𝓝 (0 : Point), F (false, false) (0, y, ![u.1, u.2]) =
        y (0, 0) + u.1 * y (1, 0) + u.2 * y (0, 1) + u.1 * u.2 * y (1, 1)) →
    (∀ x ∈ ball (0 : Point) δ, ∀ σ τ, ind σ τ → ∀ p ∈ p1p1Overlap R σ τ,
      ∃ (z : P9Pt) (a : ℂ → ℂ × ℂ) (c : JetAlgebra N), (z 2, z 4) = p ∧
        z ∈ k5Overlap σ.swap τ.swap ∧ AnalyticAt ℂ a 0 ∧ a 0 = p1p1Coord σ τ p ∧
        a 0 ∈ p1p1ChartDomain R ∧ residue N c = k5Multiplier σ.swap τ.swap z ∧
        ∀ l : Index,
          jetTrunc N (fun e => fderiv ℂ (fun y => F τ (e, y, ![(a e).1, (a e).2])) x (Pi.single l 1)) =
            c * jetTrunc N (fun e => fderiv ℂ (fun y => F σ (e, y, ![p.1, p.2])) x (Pi.single l 1))) →
    let f := fun e x q => F (false, false) (e, x, q)
    let G := fun e x => (trialMetricOfGraph f e x)⁻¹
    ∃ d : ℝ, 0 < d ∧ d ≤ δ ∧ ∀ x ∈ ball (0 : Point) d, ∀ σ p, p ∈ p1p1ChartDomain R →
      nativeSkyQuadratic N F G x σ p = 0

end ProjectiveTwistorEinsteinGerms.Cards
