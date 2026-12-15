module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4_op_equivalence_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology BigOperators Matrix Classical

/-- Restrict each ambient ray atlas using a fixed set of labels on the
whole compact parameter set. The graph tests involve two successive
arrows and one further leg. They control the limit, inverse, composition
and the chosen fourfold parent with one common shrink. The affine shift
is the prescribed one throughout. -/
def T_h_1_uniform_calibrated_contact_atlas_v1 : Prop :=
  ∀ {A : Type} [TopologicalSpace A] {ι : Type} [Finite ι]
    (M Ω : Set A) (K V₀ : Set P9Pt) (D : ι → ι → Set P9Pt)
    (U : A → ι → Set P9Pt) (O : A → ι → ι → Set P9Pt)
    (φ : A → ι → ι → P9Pt → P9Pt)
    (α : A → ι → P9Pt → P9Pt →L[ℂ] ℂ) (c a : A → ι → ι → P9Pt → ℂ)
    (G : ι → ι → ι → ι → Set (A × P9Pt)),
    IsCompact M → IsOpen Ω → M ⊆ Ω → IsCompact K → IsOpen V₀ → K ⊆ V₀ →
    (∀ i j, IsOpen (D i j)) → (∀ i, V₀ ⊆ D i i) →
    (∀ p ∈ Ω, IsHoloAtlas 5 (U p) (O p) (φ p) ∧
      IsHoloContact (U p) (O p) (φ p) (α p) (c p)) →
    (∀ i j, ∀ p ∈ Ω, closure (D i j) ⊆ O p i j) →
    (∀ i j, ∀ p ∈ Ω, ∀ z ∈ closure (D i j),
      ContinuousAt (fun s : A × P9Pt => φ s.1 i j s.2) (p,z)) →
    (∀ i j, ∀ p ∈ Ω, DifferentiableOn ℂ (a p i j) (D i j)) →
    (∀ i j l m, ∀ p ∈ M, ∀ z ∈ K, ∀ x ∈ K, ∀ y ∈ K, ∀ w ∈ K,
      z ∈ closure (D i j) → φ p i j z = x →
      x ∈ closure (D j l) → φ p j l x = y →
      z ∈ closure (D i m) → φ p i m z = w →
      ∀ᶠ t in 𝓝 (p,z), let v := φ t.1 i j t.2
        t.2 ∈ D i j ∧ v ∈ D j i ∧ t.2 ∈ D i l ∧ t ∈ G i j l m ∧
        a t.1 i l t.2 = a t.1 j l v + (c t.1 j l v)⁻¹ * a t.1 i j t.2) →
    ∃ (B : Set A) (V : Set P9Pt),
      let R := fun p i j => {z ∈ V | z ∈ D i j ∧ φ p i j z ∈ V}
      IsOpen B ∧ M ⊆ B ∧ B ⊆ Ω ∧ IsOpen V ∧ K ⊆ V ∧ V ⊆ V₀ ∧
      (∀ i j, IsOpen {t : A × P9Pt | t.1 ∈ B ∧ t.2 ∈ R t.1 i j}) ∧
      (∀ p ∈ B, (∀ i, V ⊆ U p i) ∧ (∀ i j, R p i j ⊆ O p i j) ∧
        IsHoloAtlas 5 (fun _ => V) (R p) (φ p) ∧
        IsHoloContact (fun _ => V) (R p) (φ p) (α p) (c p) ∧
        IsCalibratedAffineTorsor (fun _ => V) (R p) (φ p) (c p) (a p) ∧
        ∀ i j l m, ∀ z ∈ R p i j, z ∈ R p i l → z ∈ R p i m → (p,z) ∈ G i j l m)

end ProjectiveTwistorEinsteinGerms.Cards

end
