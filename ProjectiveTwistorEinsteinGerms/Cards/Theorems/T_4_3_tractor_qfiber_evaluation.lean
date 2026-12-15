module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_3_tractor_split
public import Mathlib.Analysis.Convex.Basic

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Topology

/-- In an actual supplied ray chart, canonical tractor transport along a
geodesic which lifts to a fixed incidence fiber becomes the identity after
applying the split identification and evaluating in the supplied ray fiber.
The two endpoints need only lie in one open convex parameter domain for
the lifting. This compares the supplied and canonical transports on the
very same projected ray (manuscript 642). -/
def T_4_3_tractor_qfiber_evaluation : Prop :=
  ∀ (Λ : ℂ) (ι : Type) (U : ι → Set (Fin 5 → ℂ)) (O : ι → ι → Set (Fin 5 → ℂ))
    (φ : ι → ι → (Fin 5 → ℂ) → (Fin 5 → ℂ)) (α : ι → (Fin 5 → ℂ) → ((Fin 5 → ℂ) →L[ℂ] ℂ))
    (c : ι → ι → (Fin 5 → ℂ) → ℂ) (Q : MPt → Bool → Bool → ℂ × ℂ → ι × (Fin 5 → ℂ))
    (G : ι → ι → (Fin 5 → ℂ) → Matrix (Fin 6) (Fin 6) ℂ)
    (H : ι → (Fin 5 → ℂ) → Matrix (Fin 6) (Fin 6) ℂ) (I Y T : ι → (Fin 5 → ℂ) → (Fin 6 → ℂ)),
    IsRayData Λ U O φ α c Q G H I Y T →
    ∀ (E : MPt → Fin 6 → Bool → Bool → ℂ × ℂ → ι → (Fin 6 → ℂ))
      (A : MPt → Fin 6 → Fin 6 → (MPt →L[ℂ] ℂ)) (ιI ξ : MPt → (Fin 6 → ℂ))
      (Hm : MPt → Matrix (Fin 6) (Fin 6) ℂ),
      (∀ᶠ x in 𝓝 (0 : MPt), IsRayFrameAt O φ Q G H I Y T E A ιI ξ Hm x) →
      (∀ᶠ x in 𝓝 (0 : MPt), IsRegularNormalAt Λ A ιI ξ Hm x) →
      ∀ (g : MetricField), g =ᶠ[𝓝 (0 : MPt)] rayMetric A ξ Hm →
      ∃ W : Set MPt, W ∈ 𝓝 (0 : MPt) ∧
        ∀ (γ : Point → Point → ℂ → Point)
          (P : Point → Point → ℂ → Matrix (Fin 6) (Fin 6) ℂ) (R K Tm : ℝ),
          IsGeodesicFlowOn g R K Tm γ → IsTractorTransportOn Λ g R K Tm γ P →
          ∀ (x k : Point), ‖x‖ < R → ‖k‖ < K →
          ∀ (D : Set ℂ), IsOpen D → Convex ℝ D → (0 : ℂ) ∈ D →
          ∀ (a b : Bool) (i : ι) (y : Fin 5 → ℂ) (z : ℂ → ℂ × ℂ),
            (∀ t ∈ D, ‖t‖ < Tm ∧ γ x k t ∈ W ∧ DifferentiableAt ℂ z t ∧
              AtlasSame O φ (Q (γ x k t) a b (z t)) (i,y)) →
            let J := rayTractorSplit Λ A ιI ξ
            let M := fun t => Matrix.of fun l j => E (γ x k t) j a b (z t) i l
            ∀ t ∈ D, M t * J (γ x k t) * P x k t = M 0 * J x

end ProjectiveTwistorEinsteinGerms.Cards
