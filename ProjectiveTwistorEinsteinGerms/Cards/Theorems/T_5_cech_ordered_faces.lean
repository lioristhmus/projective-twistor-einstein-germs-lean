module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_p1p1_cech

@[expose] public section
namespace ProjectiveTwistorEinsteinGerms.Cards

/-- On the simplex of charts actually containing a fixed point, a closed
ordered two-cochain is determined by its degenerate faces iii, the faces iji
with i>j, and the strictly increasing faces. -/
def T_5_cech_ordered_faces : Prop :=
  ∀ (J : Set (Fin 4)) (e : Fin 4 → Fin 4 → Fin 4 → ℂ),
    (∀ i ∈ J, ∀ j ∈ J, ∀ k ∈ J, ∀ l ∈ J, e j k l - e i k l + e i j l - e i j k = 0) →
    (∀ i ∈ J, e i i i = 0) →
    (∀ i ∈ J, ∀ j ∈ J, j < i → e i j i = 0) →
    (∀ i ∈ J, ∀ j ∈ J, ∀ k ∈ J, i < j → j < k → e i j k = 0) →
    ∀ i ∈ J, ∀ j ∈ J, ∀ k ∈ J, e i j k = 0

end ProjectiveTwistorEinsteinGerms.Cards
