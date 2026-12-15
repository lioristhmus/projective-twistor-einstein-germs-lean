module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_canonical_ray

@[expose] public section
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent

/-- Two actual central source points with the same second marked ruling
have the same second target factor when the target directions are the
nonzero tangent directions of their metric polar covectors. -/
def T_4_3_marked_polar_second_ruling : Prop :=
  ∀ (Λ : ℂ) (ι : Type) (U : ι → Set (Fin 5 → ℂ)) (O : ι → ι → Set (Fin 5 → ℂ))
    (φ : ι → ι → (Fin 5 → ℂ) → (Fin 5 → ℂ)) (α : ι → (Fin 5 → ℂ) → ((Fin 5 → ℂ) →L[ℂ] ℂ))
    (c : ι → ι → (Fin 5 → ℂ) → ℂ) (Q : MPt → Bool → Bool → ℂ × ℂ → ι × (Fin 5 → ℂ))
    (G : ι → ι → (Fin 5 → ℂ) → Matrix (Fin 6) (Fin 6) ℂ)
    (H : ι → (Fin 5 → ℂ) → Matrix (Fin 6) (Fin 6) ℂ) (I Y T : ι → (Fin 5 → ℂ) → (Fin 6 → ℂ)),
    IsRayObject Λ U O φ α c Q G H I Y T →
    ∀ (a a' b : Bool) (z₁ z₁' z₂ : ℂ) (i i' : ι)
      (d d' : Bool × Bool) (w w' : ℂ × ℂ) (t t' ν ν' : ℂ),
      AtlasInChart O (Q 0 a b (z₁,z₂)) i →
      AtlasInChart O (Q 0 a' b (z₁',z₂)) i' →
      t ≠ 0 → t' ≠ 0 →
      (∀ v, metricPair metric (t • nullDir d w) v = ν * skyKod φ α Q 0 v a b (z₁,z₂) i) →
      (∀ v, metricPair metric (t' • nullDir d' w') v = ν' * skyKod φ α Q 0 v a' b (z₁',z₂) i') →
      P1Same d.2 w.2 d'.2 w'.2

end ProjectiveTwistorEinsteinGerms.Cards
