module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_3_incidence_tractor_map
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_3_canonical_ray_tractor_atlas

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Topology

/-- Two actual comparison cuts over the same central ray give one
bundle morphism on their nearby overlap. The stipulated canonical
atlas and its same transport are used. The matrices are those of
the actual cut evaluations and the supplied overlap transitions. -/
def T_4_3_two_cut_tractor_transition : Prop :=
  ∀ (Λ : ℂ) (ι : Type) (U : ι → Set (Fin 5 → ℂ)) (O : ι → ι → Set (Fin 5 → ℂ))
    (φ : ι → ι → (Fin 5 → ℂ) → (Fin 5 → ℂ)) (α : ι → (Fin 5 → ℂ) → ((Fin 5 → ℂ) →L[ℂ] ℂ))
    (c : ι → ι → (Fin 5 → ℂ) → ℂ) (Q : MPt → Bool → Bool → ℂ × ℂ → ι × (Fin 5 → ℂ))
    (G : ι → ι → (Fin 5 → ℂ) → Matrix (Fin 6) (Fin 6) ℂ)
    (H : ι → (Fin 5 → ℂ) → Matrix (Fin 6) (Fin 6) ℂ) (I Y T : ι → (Fin 5 → ℂ) → (Fin 6 → ℂ)),
    IsRayObject Λ U O φ α c Q G H I Y T →
    ∀ (E : MPt → Fin 6 → Bool → Bool → ℂ × ℂ → ι → (Fin 6 → ℂ))
      (A : MPt → Fin 6 → Fin 6 → (MPt →L[ℂ] ℂ)) (ιI ξ : MPt → (Fin 6 → ℂ))
      (Hm : MPt → Matrix (Fin 6) (Fin 6) ℂ),
      (∀ᶠ x in 𝓝 (0 : MPt), IsRayFrameAt O φ Q G H I Y T E A ιI ξ Hm x) →
      (∀ᶠ x in 𝓝 (0 : MPt), IsRegularNormalAt Λ A ιI ξ Hm x) →
      ∀ (g : MetricField), g =ᶠ[𝓝 (0 : MPt)] rayMetric A ξ Hm →
      ∀ (F : Point → Matrix Index Index ℂ) (γ : Point → Point → ℂ → Point)
        (transport : Point → Point → ℂ → Matrix (Fin 6) (Fin 6) ℂ) (ρ R K Tm : ℝ),
        0 < R → R < ρ → 0 < Tm → IsRadialFrameOn g R F → IsGeodesicFlowOn g R K Tm γ →
        (∀ x : Point, ‖x‖ < ρ → (∀ m n, AnalyticAt ℂ (fun y => g y m n) x) ∧ (g x).det ≠ 0) →
        (∀ d x z, ‖x‖ < R → ‖z.1‖ < 2 → ‖z.2‖ < 2 → ‖(F x).mulVec (nullDir d z)‖ < K) →
        ∀ (κ : Type) (U' : κ → Set (Fin 5 → ℂ)) (O' : κ → κ → Set (Fin 5 → ℂ))
          (φ' : κ → κ → (Fin 5 → ℂ) → (Fin 5 → ℂ))
          (α' : κ → (Fin 5 → ℂ) → ((Fin 5 → ℂ) →L[ℂ] ℂ))
          (c' : κ → κ → (Fin 5 → ℂ) → ℂ) (Q' : MPt → Bool → Bool → ℂ × ℂ → κ × (Fin 5 → ℂ))
          (G' : κ → κ → (Fin 5 → ℂ) → Matrix (Fin 6) (Fin 6) ℂ)
          (H' : κ → (Fin 5 → ℂ) → Matrix (Fin 6) (Fin 6) ℂ)
          (I' Y' T' : κ → (Fin 5 → ℂ) → (Fin 6 → ℂ)) (lab : κ → Bool × Bool),
          (∀ j, U' j = canonChart R (lab j)) →
          (∀ j j' w w', w ∈ U' j → w' ∈ U' j' →
            (∃ s τ, canonHitAt F γ Tm (hitBase (lab j) w) (canonDir F (lab j) w) (lab j') w' s τ) →
            AtlasSame O' φ' (j,w) (j',w')) →
          IsCanonicalRayTractorAtlas Λ g lab F γ transport R K Tm U' O' φ' c' G' H' I' Y' T' →
          ∀ (P P' : RayIncidencePatch ι κ) (z₀ z₀' : ℂ × ℂ),
            IsRayIncidencePatchAt g U O φ α Q U' O' φ' α' Q' F lab P z₀ →
            IsRayIncidencePatchAt g U O φ α Q U' O' φ' α' Q' F lab P' z₀' →
            let q := Q 0 P.sourceSpin.1 P.sourceSpin.2 z₀
            let q' := Q 0 P'.sourceSpin.1 P'.sourceSpin.2 z₀'
            let i := P.sourceChart
            let i' := P'.sourceChart
            let j := P.targetChart
            let j' := P'.targetChart
            let C := rayIncidenceTractorMap Λ E A ιI ξ F
            AtlasSame O φ q' q →
            ∀ᶠ u in 𝓝 (atlasCoord φ q i,atlasCoord φ q' i'),
              AtlasSame O φ (i,u.1) (i',u.2) →
              AtlasSame O' φ' (j,P.forward u.1) (j',P'.forward u.2) ∧
              C P' u.2 * G' j j' (P.forward u.1) = G i i' u.1 * C P u.1

end ProjectiveTwistorEinsteinGerms.Cards
