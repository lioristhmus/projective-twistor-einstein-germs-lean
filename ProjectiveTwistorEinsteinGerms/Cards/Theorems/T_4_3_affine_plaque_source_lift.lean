module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_3_incidence_comparison_patch

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Topology

/-- The canonical flow launched from an actual comparison cut lifts on
one common affine-time disc into the actual source incidence chart.
The lift starts at the source cut and can be confined to any prescribed
base neighbourhood of the mark. This supplies the curve for comparing
the two transports along the same null ray. -/
def T_4_3_affine_plaque_source_lift : Prop :=
  ∀ (Λ : ℂ) (ι : Type) (U : ι → Set (Fin 5 → ℂ)) (O : ι → ι → Set (Fin 5 → ℂ))
    (φ : ι → ι → (Fin 5 → ℂ) → (Fin 5 → ℂ)) (α : ι → (Fin 5 → ℂ) → ((Fin 5 → ℂ) →L[ℂ] ℂ))
    (c : ι → ι → (Fin 5 → ℂ) → ℂ) (Q : MPt → Bool → Bool → ℂ × ℂ → ι × (Fin 5 → ℂ))
    (G : ι → ι → (Fin 5 → ℂ) → Matrix (Fin 6) (Fin 6) ℂ)
    (H : ι → (Fin 5 → ℂ) → Matrix (Fin 6) (Fin 6) ℂ) (I Y T : ι → (Fin 5 → ℂ) → (Fin 6 → ℂ)),
    IsRayObject Λ U O φ α c Q G H I Y T → ∀ g, RayRecovers O φ Q G H I Y T g →
    ∀ (F : Point → Matrix Index Index ℂ) (γ : Point → Point → ℂ → Point) (ρ R K Tm : ℝ),
      0 < R → R < ρ → 0 < Tm → IsRadialFrameOn g R F → IsGeodesicFlowOn g R K Tm γ →
      (∀ x : Point, ‖x‖ < ρ → (∀ m n, AnalyticAt ℂ (fun y => g y m n) x) ∧ (g x).det ≠ 0) →
      (∀ d x z, ‖x‖ < R → ‖z.1‖ < 2 → ‖z.2‖ < 2 → ‖(F x).mulVec (nullDir d z)‖ < K) →
      ∀ (κ : Type) (U' : κ → Set (Fin 5 → ℂ)) (O' : κ → κ → Set (Fin 5 → ℂ))
        (φ' : κ → κ → (Fin 5 → ℂ) → (Fin 5 → ℂ))
        (α' : κ → (Fin 5 → ℂ) → ((Fin 5 → ℂ) →L[ℂ] ℂ))
        (Q' : MPt → Bool → Bool → ℂ × ℂ → κ × (Fin 5 → ℂ)) (lab : κ → Bool × Bool),
        (∀ j, U' j = canonChart R (lab j)) →
        ∀ (W : Set MPt), W ∈ 𝓝 (0 : MPt) →
        ∀ (P : RayIncidencePatch ι κ) (z₀ : ℂ × ℂ),
          IsRayIncidencePatchAt g U O φ α Q U' O' φ' α' Q' F lab P z₀ →
          let a := P.sourceSpin.1
          let b := P.sourceSpin.2
          let i := P.sourceChart
          let d := lab P.targetChart
          let p := (p1Hat d.1,p1Hat d.2)
          let y₀ := atlasCoord φ (Q 0 a b z₀) i
          let f := fun y => γ (hitBase d (P.forward y)) (canonDir F d (P.forward y))
          let z := fun y t => (P.box.symm (y,f y t p)).2
          ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ y in 𝓝 y₀,
            z y 0 = (P.box.symm (y,0)).2 ∧ ∀ t ∈ Metric.ball (0 : ℂ) δ,
              ‖t‖ < Tm ∧ f y t ∈ W ∧ DifferentiableAt ℂ (z y) t ∧
              AtlasSame O φ (Q (f y t) a b (z y t)) (i,y)

end ProjectiveTwistorEinsteinGerms.Cards
