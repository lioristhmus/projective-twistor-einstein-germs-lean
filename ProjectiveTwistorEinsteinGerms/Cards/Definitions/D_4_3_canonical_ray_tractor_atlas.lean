module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_canonical_ray

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields

/-- The tractor part of `IsCanonicalRayOf` in specified canonical charts.
The given transition of the target tuple is the transport at its unique
hit for the particular frame and geodesic flow used by those charts. -/
def IsCanonicalRayTractorAtlas {κ : Type} (Λ : ℂ) (g : MetricField)
    (lab : κ → Bool × Bool) (F : Point → Matrix Index Index ℂ)
    (γ : Point → Point → ℂ → Point) (P : Point → Point → ℂ → Matrix (Fin 6) (Fin 6) ℂ)
    (r K Tm : ℝ)
    (U : κ → Set (Fin 5 → ℂ)) (O : κ → κ → Set (Fin 5 → ℂ))
    (φ : κ → κ → (Fin 5 → ℂ) → (Fin 5 → ℂ)) (c : κ → κ → (Fin 5 → ℂ) → ℂ)
    (G : κ → κ → (Fin 5 → ℂ) → Matrix (Fin 6) (Fin 6) ℂ)
    (H : κ → (Fin 5 → ℂ) → Matrix (Fin 6) (Fin 6) ℂ) (I Y T : κ → (Fin 5 → ℂ) → (Fin 6 → ℂ)) :
    Prop :=
  IsTractorTransportOn Λ g r K Tm γ P ∧
  (∀ i j, ∀ w ∈ O i j, φ i j w ∈ U j ∧ ∃ τ : ℂ,
    canonHitAt F γ Tm (hitBase (lab i) w) (canonDir F (lab i) w) (lab j) (φ i j w)
      (c i j w)⁻¹ τ ∧
    (∀ (w' : Fin 5 → ℂ) (s' τ' : ℂ), w' ∈ U j →
      canonHitAt F γ Tm (hitBase (lab i) w) (canonDir F (lab i) w) (lab j) w' s' τ' →
        w' = φ i j w ∧ τ' = τ) ∧
    ∀ u : Fin 6 → ℂ, trFrame (F (hitBase (lab j) (φ i j w))) ((G i j w).mulVec u) =
      (P (hitBase (lab i) w) (canonDir F (lab i) w) τ).mulVec
        (trFrame (F (hitBase (lab i) w)) u)) ∧
  (∀ i w (u u' : Fin 6 → ℂ), bundleForm (H i w) u u' = trForm u u') ∧
  (∀ i w, I i w = trVec 1 0 (-Λ / 6) ∧ Y i w = trVec 0 0 1 ∧
    T i w = trVec 0 (nullDir (lab i) (hitDir w)) 0)

end ProjectiveTwistorEinsteinGerms.Cards
