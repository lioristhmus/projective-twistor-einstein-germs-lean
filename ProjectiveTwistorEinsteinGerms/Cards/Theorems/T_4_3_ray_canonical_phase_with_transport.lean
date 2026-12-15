module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_3_incidence_comparison_patch
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_3_canonical_ray_tractor_atlas
public import Mathlib.Analysis.Calculus.ContDiff.Operations

@[expose] public section
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Filter
open scoped Topology

/-- The phase cuts from the nearby-sky contact proof, retaining the
canonical transport and target tractor data carried by the very same
frame and flow. -/
def T_4_3_ray_canonical_phase_with_transport : Prop :=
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
      IsCanonicalRayOf Λ g (U',O',φ',α',c',Q',G',H',I',Y',T') →
      ∃ (lab : κ ≃ Bool × Bool) (F : Point → Matrix Index Index ℂ)
        (γ : Point → Point → ℂ → Point)
        (transport : Point → Point → ℂ → Matrix (Fin 6) (Fin 6) ℂ) (ρ r r₁ K Tm : ℝ),
        0 < r₁ ∧ 5 * r₁ ≤ r ∧ 3 * r ≤ Tm ∧ r < ρ ∧ 0 < K ∧
        IsRadialFrameOn g r F ∧ IsGeodesicFlowOn g r K Tm γ ∧
        (∀ x : Point, ‖x‖ < ρ → (∀ i j, AnalyticAt ℂ (fun y => g y i j) x) ∧
          (∀ i j, g x i j = g x j i) ∧ (g x).det ≠ 0) ∧
        (∀ d x z, ‖x‖ < r → ‖z.1‖ < 2 → ‖z.2‖ < 2 →
          ‖(F x).mulVec (nullDir d z)‖ < K) ∧
        (∀ j, U' j = canonChart r (lab j)) ∧
        (∀ (x k : Point) (t : ℂ), ‖x‖ < r → ‖k‖ < K → ‖t‖ < Tm → ‖γ x k t‖ < ρ) ∧
        (∀ x : Point, ‖x‖ < r₁ → ∀ (a b : Bool) (z : ℂ × ℂ),
          (Q' x a b z).2 ∈ U' (Q' x a b z).1 ∧ ∃ s τ : ℂ, s ≠ 0 ∧
            canonHitAt F γ Tm x
              ((F x).mulVec (nullDir ((p1Normal a z.1).1,(p1Normal b z.2).1)
                ((p1Normal a z.1).2,(p1Normal b z.2).2)))
              (lab (Q' x a b z).1) (Q' x a b z).2 s τ) ∧
        (∀ i j w w', w ∈ U' i → w' ∈ U' j →
          (AtlasSame O' φ' (i,w) (j,w') ↔ ∃ b τ, canonHitAt F γ Tm
            (hitBase (lab i) w) (canonDir F (lab i) w) (lab j) w' b τ)) ∧
        IsCanonicalRayTractorAtlas Λ g lab F γ transport r K Tm U' O' φ' c' G' H' I' Y' T' ∧
        ∀ (a b : Bool) (z₀ : ℂ × ℂ), ∃ (P : RayIncidencePatch ι κ)
          (D : MPt × (ℂ × ℂ) → ℂ × ℂ) (s : MPt × (ℂ × ℂ) → ℂ),
          let i := P.sourceChart
          let d := lab P.targetChart
          let p := (p1Hat d.1,p1Hat d.2)
          let q := fun u : MPt × (ℂ × ℂ) => atlasCoord φ (Q u.1 a b u.2) i
          let V := fun u : MPt × (ℂ × ℂ) => deriv (fun t : ℂ => (P.box.symm (q u,t)).1) (u.1 p)
          P.sourceSpin = (a,b) ∧ IsRayIncidencePatchAt g U O φ α Q U' O' φ' α' Q' F lab P z₀ ∧
          ContDiffAt ℂ 1 D (0,z₀) ∧ D (0,z₀) = hitDir (P.forward (q (0,z₀))) ∧
          ‖(D (0,z₀)).1‖ ≤ 1 ∧ ‖(D (0,z₀)).2‖ ≤ 1 ∧
          ∀ᶠ u in 𝓝 ((0 : MPt),z₀), DifferentiableAt ℂ V u ∧ V u p = 1 ∧ s u ≠ 0 ∧
            V u = s u • (F u.1).mulVec (nullDir d (D u)) ∧
            ∃ ν : ℂ, ν ≠ 0 ∧ ∀ v : MPt,
              metricPair (g u.1) (V u) v = ν * skyKod φ α Q u.1 v a b u.2 i

end ProjectiveTwistorEinsteinGerms.Cards
