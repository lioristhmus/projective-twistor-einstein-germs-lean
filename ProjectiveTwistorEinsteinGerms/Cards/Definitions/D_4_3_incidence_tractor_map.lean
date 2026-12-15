module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_3_tractor_split
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_3_incidence_comparison_patch

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves

/-- Canonical-to-supplied bundle map along the actual cut `(y,0)`.
Its three factors are evaluation, the reconstructed scale and solder
identification, and the canonical frame at the same cut point. -/
def rayIncidenceTractorMap {ι κ : Type} (Λ : ℂ)
    (E : MPt → Fin 6 → Bool → Bool → ℂ × ℂ → ι → (Fin 6 → ℂ))
    (A : MPt → Fin 6 → Fin 6 → (MPt →L[ℂ] ℂ)) (ιI ξ : MPt → (Fin 6 → ℂ))
    (F : Point → Matrix Index Index ℂ) (P : RayIncidencePatch ι κ) (y : Fin 5 → ℂ) :
    Matrix (Fin 6) (Fin 6) ℂ :=
  let u := P.box.symm (y,0)
  (Matrix.of fun l k => E u.1 k P.sourceSpin.1 P.sourceSpin.2 u.2 P.sourceChart l) *
    rayTractorSplit Λ A ιI ξ u.1 * trFrameMat (F u.1)

end ProjectiveTwistorEinsteinGerms.Cards
