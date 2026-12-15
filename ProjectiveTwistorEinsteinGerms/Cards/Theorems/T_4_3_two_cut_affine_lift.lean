module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_3_incidence_comparison_patch

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Topology

/-- Two genuine comparison cuts with the same central ray are connected by
a holomorphic affine hit time with value zero at the center. On a common
neighborhood this time lies in an affine-time disc lifting entirely in
the first supplied incidence chart. Both endpoints are the original cut
points and the second endpoint retains its second source chart and spin
coordinates. -/
def T_4_3_two_cut_affine_lift : Prop :=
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
        (∀ j j' w w', w ∈ U' j → w' ∈ U' j' →
          (∃ s τ, canonHitAt F γ Tm (hitBase (lab j) w) (canonDir F (lab j) w) (lab j') w' s τ) →
          AtlasSame O' φ' (j,w) (j',w')) →
        ∀ (W : Set MPt), W ∈ 𝓝 (0 : MPt) →
        ∀ (P P' : RayIncidencePatch ι κ) (z₀ z₀' : ℂ × ℂ),
          IsRayIncidencePatchAt g U O φ α Q U' O' φ' α' Q' F lab P z₀ →
          IsRayIncidencePatchAt g U O φ α Q U' O' φ' α' Q' F lab P' z₀' →
          let a := P.sourceSpin.1
          let b := P.sourceSpin.2
          let a' := P'.sourceSpin.1
          let b' := P'.sourceSpin.2
          let i := P.sourceChart
          let i' := P'.sourceChart
          let j := P.targetChart
          let j' := P'.targetChart
          let d := lab j
          let p := (p1Hat d.1,p1Hat d.2)
          let y₀ := atlasCoord φ (Q 0 a b z₀) i
          AtlasSame O φ (Q 0 a' b' z₀') (Q 0 a b z₀) →
          let f := fun y => γ (hitBase d (P.forward y)) (canonDir F d (P.forward y))
          let z := fun y t => (P.box.symm (y,f y t p)).2
          ∃ (δ : ℝ) (τ : (Fin 5 → ℂ) → ℂ), 0 < δ ∧ DifferentiableAt ℂ τ y₀ ∧ τ y₀ = 0 ∧
            ∀ᶠ y in 𝓝 y₀,
              let y' := φ i i' y
              let w := P.forward y
              let w' := P'.forward y'
              AtlasSame O φ (i,y) (i',y') ∧
              AtlasSame O' φ' (j,w) (j',w') ∧
              hitBase d w = (P.box.symm (y,0)).1 ∧
              f y (τ y) = (P'.box.symm (y',0)).1 ∧
              AtlasSame O φ (Q (f y (τ y)) a' b' (P'.box.symm (y',0)).2) (i',y') ∧
              (∃ s, canonHitAt F γ Tm (hitBase d w) (canonDir F d w) (lab j') w' s (τ y)) ∧
              τ y ∈ Metric.ball (0 : ℂ) δ ∧ z y 0 = (P.box.symm (y,0)).2 ∧
              ∀ t ∈ Metric.ball (0 : ℂ) δ,
                ‖t‖ < Tm ∧ f y t ∈ W ∧ DifferentiableAt ℂ (z y) t ∧
                AtlasSame O φ (Q (f y t) a b (z y t)) (i,y)

end ProjectiveTwistorEinsteinGerms.Cards
