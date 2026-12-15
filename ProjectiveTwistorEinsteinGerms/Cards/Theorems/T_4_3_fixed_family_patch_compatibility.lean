module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_3_incidence_comparison_patch
public import Mathlib.Analysis.Calculus.ContDiff.Operations

@[expose] public section
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Filter
open scoped Topology

/-- Compatibility of all real comparison cuts, for the specified shared
frame and flow themselves. The chosen phase charts are retained when
assembling the neighbourhood map. -/
def T_4_3_fixed_family_patch_compatibility : Prop :=
  ∀ (Λ : ℂ) (ι : Type) (U : ι → Set (Fin 5 → ℂ)) (O : ι → ι → Set (Fin 5 → ℂ))
    (φ : ι → ι → (Fin 5 → ℂ) → (Fin 5 → ℂ)) (α : ι → (Fin 5 → ℂ) → ((Fin 5 → ℂ) →L[ℂ] ℂ))
    (c : ι → ι → (Fin 5 → ℂ) → ℂ) (Q : MPt → Bool → Bool → ℂ × ℂ → ι × (Fin 5 → ℂ))
    (G : ι → ι → (Fin 5 → ℂ) → Matrix (Fin 6) (Fin 6) ℂ)
    (H : ι → (Fin 5 → ℂ) → Matrix (Fin 6) (Fin 6) ℂ) (I Y T : ι → (Fin 5 → ℂ) → (Fin 6 → ℂ)),
    IsRayObject Λ U O φ α c Q G H I Y T →
    ∀ g, RayRecovers O φ Q G H I Y T g →
    ∀ (κ : Type) (U' : κ → Set (Fin 5 → ℂ)) (O' : κ → κ → Set (Fin 5 → ℂ))
    (φ' : κ → κ → (Fin 5 → ℂ) → (Fin 5 → ℂ)) (α' : κ → (Fin 5 → ℂ) → ((Fin 5 → ℂ) →L[ℂ] ℂ))
    (c' : κ → κ → (Fin 5 → ℂ) → ℂ) (Q' : MPt → Bool → Bool → ℂ × ℂ → κ × (Fin 5 → ℂ))
    (G' : κ → κ → (Fin 5 → ℂ) → Matrix (Fin 6) (Fin 6) ℂ)
    (H' : κ → (Fin 5 → ℂ) → Matrix (Fin 6) (Fin 6) ℂ) (I' Y' T' : κ → (Fin 5 → ℂ) → (Fin 6 → ℂ)),
      IsRayObject Λ U' O' φ' α' c' Q' G' H' I' Y' T' →
      ∀ (lab : κ → Bool × Bool) (F : Point → Matrix Index Index ℂ)
        (γ : Point → Point → ℂ → Point) (ρ r K Tm : ℝ),
        0 < r → r < ρ → 0 < Tm → IsRadialFrameOn g r F → IsGeodesicFlowOn g r K Tm γ →
        (∀ x : Point, ‖x‖ < ρ → (∀ i j, AnalyticAt ℂ (fun y => g y i j) x) ∧ (g x).det ≠ 0) →
        (∀ d x z, ‖x‖ < r → ‖z.1‖ < 2 → ‖z.2‖ < 2 →
          ‖(F x).mulVec (nullDir d z)‖ < K) →
        (∀ j, U' j = canonChart r (lab j)) →
        (∀ i j w w', w ∈ U' i → w' ∈ U' j →
          (AtlasSame O' φ' (i,w) (j,w') ↔ ∃ b τ, canonHitAt F γ Tm
            (hitBase (lab i) w) (canonDir F (lab i) w) (lab j) w' b τ)) →
        ∀ B : MPt ≃ₗ[ℂ] MPt,
          let Rel := fun (s : Bool × Bool) (z : ℂ × ℂ) (d : Bool × Bool) (w : ℂ × ℂ) =>
            ∃ t : ℂ, t ≠ 0 ∧ B (nullDir s z) = t • nullDir d w
          (∀ (a b : Bool) (z : ℂ × ℂ) (i : ι), AtlasInChart O (Q 0 a b z) i →
            ∀ (d : Bool × Bool) (w : ℂ × ℂ) (v : MPt),
              (∃ ν : ℂ, ν ≠ 0 ∧ ∀ u, metricPair (g 0) v u = ν * skyKod φ α Q 0 u a b z i) →
              (∃ t : ℂ, t ≠ 0 ∧ v = t • nullDir d w) → Rel (a,b) z d w) →
          (∀ s z d w s' z' d' w', Rel s z d w → Rel s' z' d' w' →
            (P1P1Same s.1 s.2 z s'.1 s'.2 z' ↔ P1P1Same d.1 d.2 w d'.1 d'.2 w')) →
        ∀ (P P' : RayIncidencePatch ι κ) (z z' : ℂ × ℂ),
          IsRayIncidencePatchAt g U O φ α Q U' O' φ' α' Q' F lab P z →
          IsRayIncidencePatchAt g U O φ α Q U' O' φ' α' Q' F lab P' z' →
          let q := Q 0 P.sourceSpin.1 P.sourceSpin.2 z
          let q' := Q 0 P'.sourceSpin.1 P'.sourceSpin.2 z'
          let y := atlasCoord φ q P.sourceChart
          let y' := atlasCoord φ q' P'.sourceChart
          ∀ᶠ u in 𝓝 (y,y'), AtlasSame O φ (P.sourceChart,u.1) (P'.sourceChart,u.2) ↔
            AtlasSame O' φ' (P.targetChart,P.forward u.1) (P'.targetChart,P'.forward u.2)

end ProjectiveTwistorEinsteinGerms.Cards
