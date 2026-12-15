module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_3_incidence_comparison_patch

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Metric
open scoped Topology

/-- The affine coefficient read in the original translation frame on the
lift of the chosen canonical clock. -/
def SourceRecoveredAffineClockAt
    (Λ : ℂ) {ι κ : Type} (S : RayTuple ι) (g : MetricField)
    (F : Point → Matrix Index Index ℂ) (γ : Point → Point → ℂ → Point) (Tm : ℝ)
    (lab : κ → Bool × Bool) (W : Set MPt) (P : RayIncidencePatch ι κ) (z₀ : ℂ × ℂ) : Prop :=
    match S with
    | (U,O,φ,_,_,Q,G,H,I,Y,T) =>
      ∃ (E : MPt → Fin 6 → Bool → Bool → ℂ × ℂ → ι → (Fin 6 → ℂ))
        (A : MPt → Fin 6 → Fin 6 → (MPt →L[ℂ] ℂ)) (ιI ξ : MPt → (Fin 6 → ℂ))
        (Hm : MPt → Matrix (Fin 6) (Fin 6) ℂ),
        (∀ᶠ x in 𝓝 (0 : MPt), IsRayFrameAt O φ Q G H I Y T E A ιI ξ Hm x ∧
          IsRegularNormalAt Λ A ιI ξ Hm x) ∧
        g =ᶠ[𝓝 (0 : MPt)] rayMetric A ξ Hm ∧
        let a := P.sourceSpin.1
        let b := P.sourceSpin.2
        let i := P.sourceChart
        let d := lab P.targetChart
        let p := (p1Hat d.1,p1Hat d.2)
        let y₀ := atlasCoord φ (Q 0 a b z₀) i
        let f := fun y => γ (hitBase d (P.forward y)) (canonDir F d (P.forward y))
        let z := fun y t => (P.box.symm (y, f y t p)).2
        ∃ δ > (0 : ℝ), ∀ᶠ y in 𝓝 y₀, y ∈ U i ∧
          ∃ τ₀ s : ℂ, s ≠ 0 ∧
            ∀ t ∈ ball (0 : ℂ) δ, ‖t‖ < Tm ∧ f y t ∈ W ∧
              AtlasSame O φ (Q (f y t) a b (z y t)) (i,y) ∧
              (∑ l, ξ (f y t) l • E (f y t) l a b (z y t) i) =
                Y i y + (τ₀ + t * s) • T i y

end ProjectiveTwistorEinsteinGerms.Cards
