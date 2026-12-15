module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_hit_atlas

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Metric Set Filter
open scoped Topology BigOperators Matrix Classical

/-- A regular hit chart of a metric germ compares directly to the
canonical chart of *any* equal metric germ. No small-time estimate is
required of the second presentation, only its actual canonical data. -/
def T_j_6_refine_onto_canonical_v6 : Prop :=
  ∀ (Λ : ℂ) (g : MetricField) (ι : Type) (U : ι → Set (Fin 5 → ℂ)) (O : ι → ι → Set (Fin 5 → ℂ))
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
    ∃ (e : ι ≃ Bool × Bool) (d : ℝ), 0 < d ∧ d ≤ R ∧
      (∀ i, canonChart d (e i) ⊆ U i) ∧
      (∀ i w, w ∈ canonChart d (e i) →
        AtlasSame O φ (i,w) (Q (hitBase (e i) w) (e i).1 (e i).2 (hitDir w))) ∧
      ∀ i j w w', w ∈ canonChart d (e i) → w' ∈ canonChart d (e j) →
        AtlasSame (fun a b => hitOverlap E η V R a b) ψ (e i,w) (e j,w') →
        AtlasSame O φ (i,w) (j,w')

end ProjectiveTwistorEinsteinGerms.Cards

end
