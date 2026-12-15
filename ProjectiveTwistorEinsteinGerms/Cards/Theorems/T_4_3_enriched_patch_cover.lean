module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_3_incidence_tractor_map
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_3_canonical_ray_tractor_atlas

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Topology

/-- The actual comparison cuts give a finite open cover of the whole
central sky. On those neighborhoods the same contact map is represented
by the cut maps, and the corresponding holomorphic tractor maps preserve
the actual tractor data and satisfy both atlases' transition law. -/
def T_4_3_enriched_patch_cover : Prop :=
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
          ∀ (V : ι → Set (Fin 5 → ℂ)) (f : ι × (Fin 5 → ℂ) → κ × (Fin 5 → ℂ)),
            (∀ (P : RayIncidencePatch ι κ) (z : ℂ × ℂ),
              IsRayIncidencePatchAt g U O φ α Q U' O' φ' α' Q' F lab P z →
              let y₀ := atlasCoord φ (Q 0 P.sourceSpin.1 P.sourceSpin.2 z) P.sourceChart
              ∀ᶠ y in 𝓝 y₀, AtlasMapsTo O φ O' φ' V f (P.sourceChart,y)
                (P.targetChart,P.forward y)) →
            (∀ (s : Bool × Bool) (z : ℂ × ℂ), ∃ P : RayIncidencePatch ι κ, P.sourceSpin = s ∧
              IsRayIncidencePatchAt g U O φ α Q U' O' φ' α' Q' F lab P z) →
            ∃ (A₀ : Type) (_ : Fintype A₀) (P : A₀ → RayIncidencePatch ι κ)
              (W : A₀ → Set (Fin 5 → ℂ)),
              let i := fun a => (P a).sourceChart
              let j := fun a => (P a).targetChart
              let w := fun a => (P a).forward
              let C := fun a => rayIncidenceTractorMap Λ E A ιI ξ F (P a)
              (∀ a, IsOpen (W a) ∧ W a ⊆ U (i a) ∧ ∀ y ∈ W a,
                w a y ∈ U' (j a) ∧ DifferentiableAt ℂ (w a) y ∧
                AtlasMapsTo O φ O' φ' V f (i a,y) (j a,w a y) ∧
                (∀ l k, DifferentiableAt ℂ (fun u => C a u l k) y) ∧
                (C a y).transpose * H (i a) y * C a y = H' (j a) (w a y) ∧
                (C a y).det ≠ 0 ∧ (C a y).mulVec (I' (j a) (w a y)) = I (i a) y ∧
                (∃ s : ℂ, s ≠ 0 ∧ (C a y).mulVec (T' (j a) (w a y)) = s • T (i a) y) ∧
                ∃ t : ℂ, (C a y).mulVec (Y' (j a) (w a y)) = Y (i a) y + t • T (i a) y) ∧
              (∀ a b y y', y ∈ W a → y' ∈ W b → AtlasSame O φ (i a,y) (i b,y') →
                AtlasSame O' φ' (j a,w a y) (j b,w b y') ∧
                C b y' * G' (j a) (j b) (w a y) = G (i a) (i b) y * C a y) ∧
              ∀ (a b : Bool) (z : ℂ × ℂ), ∃ k y, y ∈ W k ∧ AtlasSame O φ (Q 0 a b z) (i k,y)

end ProjectiveTwistorEinsteinGerms.Cards
