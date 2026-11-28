module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_short_leaf_relation
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_hit_atlas

@[expose] public section
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Topology Filter

/-- At fixed time the actual null geodesic lift of every nearby transversal
remains in any prescribed open neighborhood of the original projective lift. -/
def T_4_2_short_open_slice : Prop :=
  ∀ (g : MetricField) (F : Point → Matrix Index Index ℂ) (γ : Point → Point → ℂ → Point)
    (ρ₀ R K T r : ℝ), IsHitFlowData g F γ ρ₀ R K T →
    ∀ (c : Bool × Bool) (w : Fin 5 → ℂ) (t : ℂ), w ∈ canonChart R c → ‖t‖ < T →
    ∀ (O : Set (ShortDirection g r)) (P : ShortDirection g r), P ∈ O → IsOpen O →
      let f := fun w' => γ (hitBase c w') (canonDir F c w')
      shortRep P (f w t) (deriv (f w) t) →
      ∀ᶠ w' in 𝓝 w, ∃ P' ∈ O, shortRep P' (f w' t) (deriv (f w') t)
end ProjectiveTwistorEinsteinGerms.Cards
