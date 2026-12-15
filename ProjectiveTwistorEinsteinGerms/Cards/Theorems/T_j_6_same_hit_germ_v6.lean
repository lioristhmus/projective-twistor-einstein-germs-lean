module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_hit_atlas

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Filter Metric Set
open scoped Topology BigOperators Matrix Classical

/-- A common open refinement, with the *same* chart coordinates,
on which the two equivalence relations agree in both directions.
It contains an entire moving family of compact skies. -/
def T_j_6_same_hit_germ_v6 : Prop :=
  ∀ (Λ : ℂ) (g : MetricField) (ι : Type) [Fintype ι] (U : ι → Set (Fin 5 → ℂ)) (O : ι → ι → Set (Fin 5 → ℂ))
    (φ : ι → ι → (Fin 5 → ℂ) → (Fin 5 → ℂ)) (α : ι → (Fin 5 → ℂ) → ((Fin 5 → ℂ) →L[ℂ] ℂ))
    (c : ι → ι → (Fin 5 → ℂ) → ℂ) (Q : MPt → Bool → Bool → ℂ × ℂ → ι × (Fin 5 → ℂ))
    (G : ι → ι → (Fin 5 → ℂ) → Matrix (Fin 6) (Fin 6) ℂ)
    (H : ι → (Fin 5 → ℂ) → Matrix (Fin 6) (Fin 6) ℂ) (I Y T : ι → (Fin 5 → ℂ) → (Fin 6 → ℂ)),
    IsCanonicalRayOf Λ g (U,O,φ,α,c,Q,G,H,I,Y,T) →
    ∀ (f : MetricField) (E : Point → Matrix Index Index ℂ)
      (η : Point → Point → ℂ → Point) (σ R L V : ℝ),
    IsHitFlowData f E η σ R L V → f =ᶠ[𝓝 (0 : Point)] g →
    let lab := Equiv.refl (Bool × Bool)
    let ψ := hitTransition E η V R lab
    IsHitTransition E η V R lab ψ →
    IsSkyIncidence U O φ α c Q →
    IsHoloAtlas 5 (fun i => canonChart R i) (fun i j => hitOverlap E η V R i j) ψ →
    ∀ δ : ℝ, 0 < δ →
    ∃ (e : ι ≃ Bool × Bool) (W : ι → Set (Fin 5 → ℂ)),
      IsAtlasNbhd U O φ W {p | ∃ a b z, p = Q 0 a b z} ∧
      (∀ᶠ x in 𝓝 (0 : MPt), ∀ a b z, AtlasIn O φ W (Q x a b z)) ∧
      (∀ i, W i ⊆ canonChart R (e i) ∧ W i ⊆ canonChart δ (e i)) ∧
      (∀ i w, w ∈ W i →
        AtlasSame O φ (i,w) (Q (hitBase (e i) w) (e i).1 (e i).2 (hitDir w))) ∧
      ∀ i j w w', w ∈ W i → w' ∈ W j →
        (AtlasSame O φ (i,w) (j,w') ↔
          AtlasSame (fun a b => hitOverlap E η V R a b) ψ (e i,w) (e j,w'))

end ProjectiveTwistorEinsteinGerms.Cards

end
