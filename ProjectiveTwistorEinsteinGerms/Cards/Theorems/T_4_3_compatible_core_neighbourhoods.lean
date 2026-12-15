module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.Separation.Hausdorff

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Filter Set Topology

/-- Shrink finitely many compact cores simultaneously so that the
specified local properties hold on every open core neighborhood and
the specified compatibility holds on every pair of neighborhoods. -/
def T_4_3_compatible_core_neighbourhoods : Prop :=
  ∀ (A : Type) [Fintype A] (K D : A → Set (Fin 5 → ℂ))
    (P : A → (Fin 5 → ℂ) → Prop) (R : A → A → (Fin 5 → ℂ) → (Fin 5 → ℂ) → Prop),
    (∀ a, IsCompact (K a) ∧ IsOpen (D a) ∧ K a ⊆ D a) →
    (∀ a, ∀ x ∈ K a, ∀ᶠ y in 𝓝 x, P a y) →
    (∀ a b, ∀ x ∈ K a, ∀ y ∈ K b, ∀ᶠ u in 𝓝 (x,y), R a b u.1 u.2) →
    ∃ W : A → Set (Fin 5 → ℂ),
      (∀ a, IsOpen (W a) ∧ K a ⊆ W a ∧ W a ⊆ D a ∧ ∀ y ∈ W a, P a y) ∧
      ∀ a b, ∀ x ∈ W a, ∀ y ∈ W b, R a b x y

end ProjectiveTwistorEinsteinGerms.Cards
