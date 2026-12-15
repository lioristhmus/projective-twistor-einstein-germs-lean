module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_3_incidence_comparison_patch

@[expose] public section
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Filter
open scoped Topology

/-- At an interior direction of the marked target square, the actual
real comparison cut agrees with the actual supplied canonical sky
over a joint base and angular neighbourhood. -/
def T_4_3_phase_patch_sky_seed : Prop :=
  ∀ (Λ : ℂ) (ι : Type) (U : ι → Set (Fin 5 → ℂ)) (O : ι → ι → Set (Fin 5 → ℂ))
    (φ : ι → ι → (Fin 5 → ℂ) → (Fin 5 → ℂ)) (α : ι → (Fin 5 → ℂ) → ((Fin 5 → ℂ) →L[ℂ] ℂ))
    (c : ι → ι → (Fin 5 → ℂ) → ℂ) (Q : MPt → Bool → Bool → ℂ × ℂ → ι × (Fin 5 → ℂ))
    (G : ι → ι → (Fin 5 → ℂ) → Matrix (Fin 6) (Fin 6) ℂ)
    (H : ι → (Fin 5 → ℂ) → Matrix (Fin 6) (Fin 6) ℂ) (I Y T : ι → (Fin 5 → ℂ) → (Fin 6 → ℂ)),
    IsRayObject Λ U O φ α c Q G H I Y T → ∀ g, RayRecovers O φ Q G H I Y T g →
    ∀ (κ : Type) (U' : κ → Set (Fin 5 → ℂ)) (O' : κ → κ → Set (Fin 5 → ℂ))
    (φ' : κ → κ → (Fin 5 → ℂ) → (Fin 5 → ℂ)) (α' : κ → (Fin 5 → ℂ) → ((Fin 5 → ℂ) →L[ℂ] ℂ))
    (Q' : MPt → Bool → Bool → ℂ × ℂ → κ × (Fin 5 → ℂ)) (lab : κ ≃ Bool × Bool)
    (F : Point → Matrix Index Index ℂ) (γ : Point → Point → ℂ → Point) (ρ r r₁ K Tm : ℝ),
      IsHoloAtlas 5 U' O' φ' → 0 < r₁ → r₁ ≤ r → r < ρ → 0 < Tm →
      IsRadialFrameOn g r F → IsGeodesicFlowOn g r K Tm γ →
      (∀ y : Point, ‖y‖ < ρ → (∀ a b, AnalyticAt ℂ (fun x => g x a b) y) ∧
        (∀ a b, g y a b = g y b a) ∧ (g y).det ≠ 0) →
      (∀ (x k : Point) (t : ℂ), ‖x‖ < r → ‖k‖ < K → ‖t‖ < Tm → ‖γ x k t‖ < ρ) →
      (∀ d x z, ‖x‖ < r → ‖z.1‖ < 2 → ‖z.2‖ < 2 →
        ‖(F x).mulVec (nullDir d z)‖ < K) →
      (∀ i, U' i = canonChart r (lab i)) →
      (∀ i j w v, w ∈ U' i → v ∈ U' j → (AtlasSame O' φ' (i,w) (j,v) ↔
        ∃ b t, canonHitAt F γ Tm (hitBase (lab i) w) (canonDir F (lab i) w) (lab j) v b t)) →
      (∀ x : MPt, ‖x‖ < r₁ → ∀ (a b : Bool) (z : ℂ × ℂ), (Q' x a b z).2 ∈ U' (Q' x a b z).1 ∧
        ∃ s τ : ℂ, s ≠ 0 ∧ canonHitAt F γ Tm x
          ((F x).mulVec (nullDir ((p1Normal a z.1).1,(p1Normal b z.2).1)
            ((p1Normal a z.1).2,(p1Normal b z.2).2)))
          (lab (Q' x a b z).1) (Q' x a b z).2 s τ) →
      ∀ (P : RayIncidencePatch ι κ) (z₀ : ℂ × ℂ)
        (D : MPt × (ℂ × ℂ) → ℂ × ℂ) (s : MPt × (ℂ × ℂ) → ℂ),
        let u₀ := ((0 : MPt),z₀)
        let d := lab P.targetChart
        let p := (p1Hat d.1,p1Hat d.2)
        let a := P.sourceSpin.1
        let b := P.sourceSpin.2
        let q := fun u : MPt × (ℂ × ℂ) => atlasCoord φ (Q u.1 a b u.2) P.sourceChart
        IsRayIncidencePatchAt g U O φ α Q U' O' φ' α' Q' F lab P z₀ →
        ContDiffAt ℂ 1 D u₀ → D u₀ = hitDir (P.forward (q u₀)) →
        ‖(D u₀).1‖ ≤ 1 → ‖(D u₀).2‖ ≤ 1 →
        P1P1Same d.1 d.2 (D u₀) false false (3/4,0) →
        (∀ᶠ u in 𝓝 u₀, deriv (fun t : ℂ => (P.box.symm (q u,t)).1) (u.1 p) =
          s u • (F u.1).mulVec (nullDir d (D u))) →
        ∀ᶠ u in 𝓝 u₀, AtlasSame O' φ' (P.targetChart,P.forward (q u)) (Q' u.1 d.1 d.2 (D u))

end ProjectiveTwistorEinsteinGerms.Cards
