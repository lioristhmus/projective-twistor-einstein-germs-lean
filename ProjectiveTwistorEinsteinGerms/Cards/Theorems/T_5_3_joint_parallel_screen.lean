module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_tractor_bundle
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_hit_atlas
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_canonical_ray
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Set

/-- Internal auxiliary card (moser-field, Checks.JointParallelScreen.jointParallelScreen): a jointly analytic family of marked null frames is transported along the rays to a jointly analytic parallel screen with the same Gram matrix. -/
def T_5_3_joint_parallel_screen : Prop :=
  ∀ {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℂ Q] [FiniteDimensional ℂ Q] {Ω : Set Q},
    (IsOpen Ω) →
    ∀ {G F : Q × Point → (Matrix Index Index ℂ)} {γ : Q × (Point × Point × ℂ) → Point} {ρ R K T : ℝ},
    (0 < T) →
    (∀ i j, AnalyticOnNhd ℂ (fun z => G z i j) (Ω ×ˢ Metric.ball (0:Point) ρ)) →
    (AnalyticOnNhd ℂ γ (Ω ×ˢ flowDom R K T)) →
    (∀ q ∈ Ω, IsHitFlowData (fun x => G (q,x)) (fun x => F (q,x))
      (fun x k t => γ (q,x,k,t)) ρ R K T) →
    ∀ (x : Q → Point) (B : Q → (Matrix Index Index ℂ)),
    (AnalyticOnNhd ℂ x Ω) →
    (∀ i j, AnalyticOnNhd ℂ (fun q => B q i j) Ω) →
    (∀ q ∈ Ω, ‖x q‖ < R ∧ ‖(B q).col (0,0)‖ < K ∧ (B q).det ≠ 0 ∧
      (B q).transpose * G (q,x q) * B q = Matrix.of
        (fun i j : Index => if j = Equiv.swap (0,0) (0,1) i then 1 else 0)) →
    (let k := fun q => (B q).col (0,0)
    ∃ H : Q × ℂ → (Matrix Index Index ℂ), (∀ l i, AnalyticOnNhd ℂ (fun v => H v l i) (Ω ×ˢ Metric.ball (0:ℂ) T)) ∧
      ∀ q ∈ Ω, H (q,0) = B q ∧ ∀ t : ℂ, ‖t‖ < T →
        let ray := fun s : ℂ => γ (q,x q,k q,s)
        (H (q,t)).col (0,0) = deriv ray t ∧ (H (q,t)).det ≠ 0 ∧
        (H (q,t)).transpose * G (q,ray t) * H (q,t) = (B q).transpose * G (q,x q) * B q ∧
        ∀ i : Index, HasDerivAt (fun s => (H (q,s)).col i)
          (-christoffelAction (fun y => G (q,y)) (ray t) (deriv ray t) ((H (q,t)).col i)) t)

end ProjectiveTwistorEinsteinGerms.Cards
