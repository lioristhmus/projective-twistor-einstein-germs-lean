module

public import Mathlib.Topology.Constructions

@[expose] public section
namespace ProjectiveTwistorEinsteinGerms.Cards
open Set Topology Filter

/-- Descent of a transverse readout through an open map: around the image of
the chosen point an injective transverse parametrization is an open embedding. -/
def T_4_2_short_local_chart_descent : Prop :=
  ∀ (C B X : Type) [TopologicalSpace C] [TopologicalSpace B] [TopologicalSpace X]
    (π : C → X) (D : Set B) (a : D → X) (q : C) (W : C → B),
    IsOpenMap π → IsOpen D → Continuous a → Function.Injective a →
    (∀ᶠ v in 𝓝 q, ContinuousAt W v ∧ ∃ h : W v ∈ D, a ⟨W v,h⟩ = π v) →
    ∃ V : Set D, IsOpen V ∧ IsOpenEmbedding (fun b : V => a b.val) ∧
      π q ∈ range (fun b : V => a b.val)
end ProjectiveTwistorEinsteinGerms.Cards
