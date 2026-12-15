module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_tractor_bundle

@[expose] public section
noncomputable section
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields

/-- Any normalized null frame initially aligned with an actual affine ray
extends over the buffered time disc, with its first column the actual
velocity and every column Levi-Civita parallel. -/
def T_5_3_parallel_null_frame : Prop :=
  ∀ (g : MetricField) (F : Point → Matrix Index Index ℂ) (γ : Point → Point → ℂ → Point)
    (ρ R K T : ℝ), IsHitFlowData g F γ ρ R K T →
    ∀ (x : Point) (B : Matrix Index Index ℂ), ‖x‖ < R → ‖B.col (0,0)‖ < K →
    B.det ≠ 0 → B.transpose*g x*B =
      Matrix.of (fun i j : Index => if j = Equiv.swap (0,0) (0,1) i then 1 else 0) →
    let k := B.col (0,0)
    ∃ H : ℂ → Matrix Index Index ℂ, H 0 = B ∧ ∀ t : ℂ, ‖t‖ < T →
      (H t).col (0,0) = deriv (γ x k) t ∧ (H t).det ≠ 0 ∧
      (H t).transpose * g (γ x k t) * H t = B.transpose * g x * B ∧
      ∀ i : Index, HasDerivAt (fun s => (H s).col i)
        (-christoffelAction g (γ x k t) (deriv (γ x k) t) ((H t).col i)) t

end ProjectiveTwistorEinsteinGerms.Cards
