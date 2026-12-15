module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_hit_atlas

@[expose] public section
noncomputable section
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields

/-- Each actual marked short geodesic in a projective null-direction chart
has a complex parallel null frame throughout its buffered affine time disc.
Its first vector is the affine velocity and the last two span an orthonormal
screen. There is no input frame along the geodesic or at its initial point. -/
def T_5_3_parallel_sky_frame : Prop :=
  ∀ (g : MetricField) (F : Point → Matrix Index Index ℂ) (γ : Point → Point → ℂ → Point)
    (ρ R K T : ℝ), IsHitFlowData g F γ ρ R K T →
    ∀ (x : Point) (c : Bool × Bool) (z : ℂ × ℂ), ‖x‖ < R → ‖z.1‖ < 2 → ‖z.2‖ < 2 →
    let k := (F x).mulVec (nullDir c z)
    ∃ H : ℂ → Matrix Index Index ℂ, ∀ t : ℂ, ‖t‖ < T →
      (H t).col (0,0) = deriv (γ x k) t ∧ (H t).det ≠ 0 ∧
      (H t).transpose * g (γ x k t) * H t =
        Matrix.of (fun i j : Index => if j = Equiv.swap (0,0) (0,1) i then 1 else 0) ∧
      ∀ i : Index, HasDerivAt (fun s => (H s).col i)
        (-christoffelAction g (γ x k t) (deriv (γ x k) t) ((H t).col i)) t

end ProjectiveTwistorEinsteinGerms.Cards
