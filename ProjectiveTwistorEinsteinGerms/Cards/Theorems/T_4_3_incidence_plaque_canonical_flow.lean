module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_canonical_ray
public import Mathlib.Analysis.Calculus.ContDiff.Operations

@[expose] public section
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Filter
open scoped Topology

/-- At the chosen source cut and for its very same canonical target
frame and metric flow, the affine geodesics lie in the original source
plaques on one common neighbourhood, with matching velocities. The
affine time is recovered holomorphically from the marked component. -/
def T_4_3_incidence_plaque_canonical_flow : Prop :=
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
    ∀ (a b : Bool) (z₀ : ℂ × ℂ) (i : ι) (d : Bool × Bool) (w : (Fin 5 → ℂ) → (Fin 5 → ℂ))
      (e : OpenPartialHomeomorph (MPt × (ℂ × ℂ)) ((Fin 5 → ℂ) × ℂ)),
      let p := (p1Hat d.1,p1Hat d.2)
      let q := fun u : MPt × (ℂ × ℂ) => atlasCoord φ (Q u.1 a b u.2) i
      let y₀ := q (0,z₀)
      let X := fun (y : Fin 5 → ℂ) (t : ℂ) => (e.symm (y,t)).1
      (0,z₀) ∈ e.source → (∀ u, e u = (q u,u.1 p)) →
      ContDiffAt ℂ 2 e.symm (y₀,0) →
      (∀ᶠ u in 𝓝 ((0 : MPt),z₀), AtlasInChart O (Q u.1 a b u.2) i) →
      (∀ᶠ y in 𝓝 y₀, DifferentiableAt ℂ w y ∧ w y ∈ canonChart R d ∧
        hitBase d (w y) = X y 0 ∧ ∃ b : ℂ, b ≠ 0 ∧ deriv (X y) 0 = b • canonDir F d (w y)) →
      let f := fun y => γ (hitBase d (w y)) (canonDir F d (w y))
      let h := fun u : (Fin 5 → ℂ) × ℂ => f u.1 u.2 p
      ContDiffAt ℂ 1 h (y₀,0) ∧ h (y₀,0) = 0 ∧ deriv (fun t : ℂ => h (y₀,t)) 0 ≠ 0 ∧
      ∀ᶠ u in 𝓝 (y₀,(0 : ℂ)), f u.1 u.2 = X u.1 (h u) ∧
        deriv (f u.1) u.2 = (deriv (f u.1) u.2 p) • deriv (X u.1) (h u)

end ProjectiveTwistorEinsteinGerms.Cards
