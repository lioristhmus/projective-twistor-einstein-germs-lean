module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_generation_interfaces_v2

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology BigOperators Matrix Classical

/-- Uniform simultaneous shrinking for the four contacts in a descent
diagram. Use the closed intermediate graph in the chain tests. This keeps
a limit of identifications in the small atlas from leaving the prescribed
parents, including when the parameter varies. -/
def T_h_1_uniform_contact_chain_buffers_v1 : Prop :=
  ∀ {A : Type} [TopologicalSpace A] {ι : Type} [Finite ι]
    (M : Set A) (K : Set P9Pt) (D : ι → ι → Set P9Pt)
    (φ : ι → ι → A → P9Pt → P9Pt) (G : ι → ι → ι → ι → Set (A × P9Pt)),
    IsCompact M → IsCompact K →
    (∀ i j, ∀ p ∈ M, ∀ z ∈ closure (D i j),
      ContinuousAt (fun s : A × P9Pt => φ i j s.1 s.2) (p,z)) →
    (∀ i j l m, IsOpen (G i j l m)) →
    (∀ i j l m, ∀ p ∈ M, ∀ z ∈ K, ∀ x ∈ K, ∀ y ∈ K, ∀ w ∈ K,
      z ∈ closure (D i j) → φ i j p z = x →
      x ∈ closure (D j l) → φ j l p x = y →
      z ∈ closure (D i m) → φ i m p z = w → (p,z) ∈ G i j l m) →
    ∃ (B : Set A) (V : Set P9Pt), IsOpen B ∧ M ⊆ B ∧ IsOpen V ∧ K ⊆ V ∧
      ∀ i j l m, ∀ p ∈ B, ∀ z ∈ V, ∀ x ∈ V, ∀ y ∈ V, ∀ w ∈ V,
        z ∈ closure (D i j) → φ i j p z = x →
        x ∈ closure (D j l) → φ j l p x = y →
        z ∈ closure (D i m) → φ i m p z = w → (p,z) ∈ G i j l m

end ProjectiveTwistorEinsteinGerms.Cards

end
