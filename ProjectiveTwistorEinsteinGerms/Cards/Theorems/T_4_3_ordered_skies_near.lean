module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_canonical_ray

@[expose] public section
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent Filter
open scoped Topology

/-- For the real projective sky maps obtained from the metric polar
directions, the central ordered marking fixes their order over one
base neighbourhood. The factorization covers every point of each
target sky as a projective point. -/
def T_4_3_ordered_skies_near : Prop :=
  ∀ (Λ : ℂ) (ι : Type) (U : ι → Set (Fin 5 → ℂ)) (O : ι → ι → Set (Fin 5 → ℂ))
    (φ : ι → ι → (Fin 5 → ℂ) → (Fin 5 → ℂ)) (α : ι → (Fin 5 → ℂ) → ((Fin 5 → ℂ) →L[ℂ] ℂ))
    (c : ι → ι → (Fin 5 → ℂ) → ℂ) (Q : MPt → Bool → Bool → ℂ × ℂ → ι × (Fin 5 → ℂ))
    (G : ι → ι → (Fin 5 → ℂ) → Matrix (Fin 6) (Fin 6) ℂ)
    (H : ι → (Fin 5 → ℂ) → Matrix (Fin 6) (Fin 6) ℂ) (I Y T : ι → (Fin 5 → ℂ) → (Fin 6 → ℂ)),
    IsRayObject Λ U O φ α c Q G H I Y T →
    ∀ (B : MPt → MPt ≃ₗ[ℂ] MPt) (i j : ι) (d e : Bool × Bool) (u v : MPt → ℂ × ℂ),
      let R := fun x (s : Bool × Bool) (z : ℂ × ℂ) (t : Bool × Bool) (w : ℂ × ℂ) =>
        ∃ k : ℂ, k ≠ 0 ∧ B x (nullDir s z) = k • nullDir t w
      AtlasInChart O (Q 0 false false (0,0)) i →
      AtlasInChart O (Q 0 false false (1,0)) j →
      ContinuousAt u 0 → ContinuousAt v 0 →
      (∃ a b μ ν : ℂ, a ≠ 0 ∧ b ≠ 0 ∧
        (∀ w, metricPair metric (a • nullDir d (u 0)) w = μ * skyKod φ α Q 0 w false false (0,0) i) ∧
        (∀ w, metricPair metric (b • nullDir e (v 0)) w = ν * skyKod φ α Q 0 w false false (1,0) j)) →
      (∀ᶠ x in 𝓝 (0 : MPt), ∀ s z, ∃ t w, R x s z t w) →
      (∀ᶠ x in 𝓝 (0 : MPt), R x (false,false) (0,0) d (u x) ∧ R x (false,false) (1,0) e (v x)) →
      ∀ᶠ x in 𝓝 (0 : MPt), ∃ r₁ r₂ : Bool → ℂ → Bool × ℂ,
        (∀ (a b : Bool) (z : ℂ × ℂ), R x (a,b) z ((r₁ a z.1).1,(r₂ b z.2).1) ((r₁ a z.1).2,(r₂ b z.2).2)) ∧
        ∀ (d : Bool × Bool) (w : ℂ × ℂ), ∃ (a b : Bool) (z : ℂ × ℂ),
          P1P1Same (r₁ a z.1).1 (r₂ b z.2).1 ((r₁ a z.1).2,(r₂ b z.2).2) d.1 d.2 w

end ProjectiveTwistorEinsteinGerms.Cards
