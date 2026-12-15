module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_sky_incidence

@[expose] public section
namespace ProjectiveTwistorEinsteinGerms.Cards

/-- Finitely many of the prescribed moving incidence patches cover a
compact sky core. Each selected closed angular piece remains in its
own prescribed patch throughout one common base neighbourhood, and
its central ray label set is compact in the actual chosen chart. -/
def T_4_3_compact_incidence_patch_cores : Prop :=
  ∀ (K : Set (ℂ × ℂ)), IsCompact K →
    ∀ (P : K → Set (MPt × (ℂ × ℂ))) (q : K → (MPt × (ℂ × ℂ)) → (Fin 5 → ℂ)),
      (∀ z : K, IsOpen (P z) ∧ ((0 : MPt),z.val) ∈ P z ∧ ContinuousOn (q z) (P z)) →
    ∃ (t : Finset K) (r : K → ℝ) (W : Set MPt), IsOpen W ∧ (0 : MPt) ∈ W ∧
      K ⊆ ⋃ z ∈ t, Metric.ball z.val (r z) ∧
      ∀ z ∈ t, 0 < r z ∧ W ×ˢ Metric.closedBall z.val (r z) ⊆ P z ∧
        IsCompact ((fun w : ℂ × ℂ => q z (0,w)) '' Metric.closedBall z.val (r z))

end ProjectiveTwistorEinsteinGerms.Cards
