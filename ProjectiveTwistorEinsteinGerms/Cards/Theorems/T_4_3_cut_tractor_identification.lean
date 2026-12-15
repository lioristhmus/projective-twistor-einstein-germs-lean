module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_3_tractor_split
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_3_incidence_comparison_patch

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Topology

/-- On each actual comparison cut used in the nearby-sky contact comparison,
the canonical chart tractor is mapped to the supplied chart tractor by
evaluation at the shared hit point, after the explicit scale-plane and solder
identification. The resulting holomorphic matrix is invertible, identifies
the quadratic forms, and carries the actual selected section and affine line. -/
def T_4_3_cut_tractor_identification : Prop :=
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
      ∀ (F : Point → Matrix Index Index ℂ) (r : ℝ), IsRadialFrameOn g r F →
      ∀ (κ : Type) (U' : κ → Set (Fin 5 → ℂ)) (O' : κ → κ → Set (Fin 5 → ℂ))
        (φ' : κ → κ → (Fin 5 → ℂ) → (Fin 5 → ℂ))
        (α' : κ → (Fin 5 → ℂ) → ((Fin 5 → ℂ) →L[ℂ] ℂ))
        (Q' : MPt → Bool → Bool → ℂ × ℂ → κ × (Fin 5 → ℂ)) (lab : κ → Bool × Bool),
        (∀ j, U' j = canonChart r (lab j)) →
        ∀ (P : RayIncidencePatch ι κ) (z₀ : ℂ × ℂ),
          IsRayIncidencePatchAt g U O φ α Q U' O' φ' α' Q' F lab P z₀ →
          let a := P.sourceSpin.1
          let b := P.sourceSpin.2
          let i := P.sourceChart
          let j := P.targetChart
          let d := lab j
          let y₀ := atlasCoord φ (Q 0 a b z₀) i
          let cMap := fun y =>
            let u := P.box.symm (y,0)
            (Matrix.of fun l k => E u.1 k a b u.2 i l) *
              rayTractorSplit Λ A ιI ξ u.1 * trFrameMat (F u.1)
          ∀ᶠ y in 𝓝 y₀,
            y ∈ U i ∧ P.forward y ∈ U' j ∧
            (∀ l k, DifferentiableAt ℂ (fun u => cMap u l k) y) ∧
            (cMap y).transpose * H i y * cMap y = trFormMatAt metric ∧
            (cMap y).det ≠ 0 ∧ (cMap y).mulVec (trI Λ) = I i y ∧
            (∃ t : ℂ, t ≠ 0 ∧ (cMap y).mulVec (trTheta (nullDir d (hitDir (P.forward y)))) =
              t • T i y) ∧
            ∃ t : ℂ, (cMap y).mulVec trX = Y i y + t • T i y

end ProjectiveTwistorEinsteinGerms.Cards
