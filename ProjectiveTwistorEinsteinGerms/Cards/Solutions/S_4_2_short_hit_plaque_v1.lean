module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_short_graph_sublevel
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_short_hit_plaque

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields
open WithLp Set

/-- Lift the whole convex sublevel by the actual velocity. Recover its free parameter
from the distinguished coordinate and use both equalities in the accepted hit definition. -/
theorem S_4_2_short_hit_plaque_v1 (hgraph : T_4_2_short_graph_sublevel) :
    T_4_2_short_hit_plaque := by
  intro g F γ ρ₀ R K T hf x k hx hk U θ p hU hθ hcoord
  dsimp only
  intro V A a C Rp ha hR hm hj r hr
  let G := fun u => (toLp 2 (γ x k (θ u)) : EuclideanSpace ℂ Index)
  let S := {u ∈ U | ‖G u‖ < r}
  let lift := fun u => (γ x k (θ u), deriv (γ x k) (θ u))
  obtain ⟨_, _, _, _, _, _, hgeo, _⟩ := hf
  obtain ⟨_, _, hacc⟩ := hgeo.2 x k hx hk
  have hpre : IsPreconnected S := (hgraph G V A U a C Rp hU ha hR hm hj r hr).2
  have hcont : ContinuousOn lift S := by
    intro u hu
    have huU := hu.1
    have hpos : ContinuousAt (fun v => γ x k (θ v)) u :=
      (PiLp.continuous_ofLp 2 (fun _ : Index => ℂ)).continuousAt.comp (hj u huU).1.continuousAt
    have hvel := (hacc (θ u) (hcoord u huU).1).continuousAt
    exact hpos.continuousWithinAt.prodMk
      (hvel.comp_continuousWithinAt ((hθ u huU).mono (fun _ h => h.1)))
  refine ⟨hpre.image lift hcont, ?_, ?_⟩
  · rintro q ⟨u, hu, rfl⟩
    have hp := (hcoord u hu.1).2
    have hnorm : ‖γ x k (θ u)‖ ≤ ‖G u‖ :=
      (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 (PiLp.norm_apply_le (G u))
    refine ⟨hu.2, hnorm.trans_lt hu.2, ?_, congrArg lift hp⟩
    change γ x k (θ u) p ∈ S
    rwa [hp]
  · intro c w s u hu hhit hinner
    obtain ⟨_, hpos, hvel⟩ := hhit
    refine ⟨u, ⟨hu, ?_⟩, Prod.ext hpos hvel⟩
    simpa only [G, hpos] using hinner

end ProjectiveTwistorEinsteinGerms.Cards
