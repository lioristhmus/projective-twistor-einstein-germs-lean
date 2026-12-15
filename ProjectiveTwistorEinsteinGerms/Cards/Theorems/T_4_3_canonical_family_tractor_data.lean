module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_3_canonical_ray_tractor_atlas
public import Mathlib.Analysis.Calculus.ContDiff.Operations

@[expose] public section
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Filter
open scoped Topology

/-- The frame, geodesic flow and hit data of the canonical ray atlas,
together with the original target tractor atlas carried by the very
same witnesses of `IsCanonicalRayOf`. -/
def T_4_3_canonical_family_tractor_data : Prop :=
  ∀ (Λ : ℂ) (g : MetricField) (ι : Type) (U : ι → Set (Fin 5 → ℂ)) (O : ι → ι → Set (Fin 5 → ℂ))
    (φ : ι → ι → (Fin 5 → ℂ) → (Fin 5 → ℂ)) (α : ι → (Fin 5 → ℂ) → ((Fin 5 → ℂ) →L[ℂ] ℂ))
    (c : ι → ι → (Fin 5 → ℂ) → ℂ) (Q : MPt → Bool → Bool → ℂ × ℂ → ι × (Fin 5 → ℂ))
    (G : ι → ι → (Fin 5 → ℂ) → Matrix (Fin 6) (Fin 6) ℂ)
    (H : ι → (Fin 5 → ℂ) → Matrix (Fin 6) (Fin 6) ℂ) (I Y T : ι → (Fin 5 → ℂ) → (Fin 6 → ℂ)),
    IsCanonicalRayOf Λ g (U,O,φ,α,c,Q,G,H,I,Y,T) →
    ∃ (lab : ι ≃ Bool × Bool) (F : Point → Matrix Index Index ℂ) (γ : Point → Point → ℂ → Point)
      (transport : Point → Point → ℂ → Matrix (Fin 6) (Fin 6) ℂ) (ρ r r₁ K Tm : ℝ),
      0 < r₁ ∧ 5 * r₁ ≤ r ∧ 3 * r ≤ Tm ∧ r < ρ ∧ 0 < K ∧
      IsRadialFrameOn g r F ∧ IsGeodesicFlowOn g r K Tm γ ∧
      (∀ x : Point, ‖x‖ < ρ → (∀ i j, AnalyticAt ℂ (fun y => g y i j) x) ∧
        (∀ i j, g x i j = g x j i) ∧ (g x).det ≠ 0) ∧
      (∀ d x z, ‖x‖ < r → ‖z.1‖ < 2 → ‖z.2‖ < 2 →
        ‖(F x).mulVec (nullDir d z)‖ < K) ∧
      (∀ i, U i = canonChart r (lab i)) ∧
      (∀ i, ∀ w ∈ U i, ∀ δ, α i w δ =
        metricPair (g (hitBase (lab i) w)) (canonDir F (lab i) w) (hitBase (lab i) δ)) ∧
      (∀ (y k : Point) (t : ℂ), ‖y‖ < r → ‖k‖ < K → ‖t‖ < Tm → ‖γ y k t‖ < ρ) ∧
      (∀ x : Point, ‖x‖ < r₁ → ∀ (a b : Bool) (z : ℂ × ℂ),
        (Q x a b z).2 ∈ U (Q x a b z).1 ∧ ∃ s τ : ℂ, s ≠ 0 ∧
          canonHitAt F γ Tm x
            ((F x).mulVec (nullDir ((p1Normal a z.1).1,(p1Normal b z.2).1)
              ((p1Normal a z.1).2,(p1Normal b z.2).2)))
            (lab (Q x a b z).1) (Q x a b z).2 s τ) ∧
      (∀ i j w w', w ∈ U i → w' ∈ U j →
        (AtlasSame O φ (i,w) (j,w') ↔ ∃ b τ, canonHitAt F γ Tm
          (hitBase (lab i) w) (canonDir F (lab i) w) (lab j) w' b τ)) ∧
      IsCanonicalRayTractorAtlas Λ g lab F γ transport r K Tm U O φ c G H I Y T ∧
      ∀ i, ∀ w ∈ U i, ‖hitBase (lab i) w‖ < r₁ →
        AtlasSame O φ (i,w) (Q (hitBase (lab i) w) (lab i).1 (lab i).2 (hitDir w))

end ProjectiveTwistorEinsteinGerms.Cards
