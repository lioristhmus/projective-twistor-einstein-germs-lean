module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_canonical_ray
public import Mathlib.Analysis.Calculus.ContDiff.Operations

@[expose] public section
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Filter
open scoped Topology

/-- The actual comparison functions on two independent incidence boxes
centered on one ray agree, in both directions, on all nearby pairs of
rays. The target overlap is derived from its own specified geodesic
flow for the same recovered metric. -/
def T_4_3_incidence_cut_overlap : Prop :=
  ∀ (Λ : ℂ) (ι : Type) (U : ι → Set (Fin 5 → ℂ)) (O : ι → ι → Set (Fin 5 → ℂ))
    (φ : ι → ι → (Fin 5 → ℂ) → (Fin 5 → ℂ)) (α : ι → (Fin 5 → ℂ) → ((Fin 5 → ℂ) →L[ℂ] ℂ))
    (c : ι → ι → (Fin 5 → ℂ) → ℂ) (Q : MPt → Bool → Bool → ℂ × ℂ → ι × (Fin 5 → ℂ))
    (G : ι → ι → (Fin 5 → ℂ) → Matrix (Fin 6) (Fin 6) ℂ)
    (H : ι → (Fin 5 → ℂ) → Matrix (Fin 6) (Fin 6) ℂ) (I Y T : ι → (Fin 5 → ℂ) → (Fin 6 → ℂ)),
    IsRayObject Λ U O φ α c Q G H I Y T → ∀ g, RayRecovers O φ Q G H I Y T g →
    ∀ (κ : Type) (U' : κ → Set (Fin 5 → ℂ)) (O' : κ → κ → Set (Fin 5 → ℂ))
      (φ' : κ → κ → (Fin 5 → ℂ) → (Fin 5 → ℂ)) (lab : κ → Bool × Bool)
      (F : Point → Matrix Index Index ℂ) (γ : Point → Point → ℂ → Point) (ρ R K Tm : ℝ),
      0 < R → R < ρ → 0 < Tm → IsRadialFrameOn g R F → IsGeodesicFlowOn g R K Tm γ →
      (∀ x : Point, ‖x‖ < ρ → (∀ m n, AnalyticAt ℂ (fun y => g y m n) x) ∧ (g x).det ≠ 0) →
      (∀ d x z, ‖x‖ < R → ‖z.1‖ < 2 → ‖z.2‖ < 2 → ‖(F x).mulVec (nullDir d z)‖ < K) →
      (∀ k, U' k = canonChart R (lab k)) →
      (∀ k l u v, u ∈ U' k → v ∈ U' l →
        (∃ m τ, canonHitAt F γ Tm (hitBase (lab k) u) (canonDir F (lab k) u) (lab l) v m τ) →
        AtlasSame O' φ' (k,u) (l,v)) →
    ∀ (a b a' b' : Bool) (z z' : ℂ × ℂ) (i j : ι) (k l : κ)
      (e e' : OpenPartialHomeomorph (MPt × (ℂ × ℂ)) ((Fin 5 → ℂ) × ℂ))
      (w w' bk' : (Fin 5 → ℂ) → (Fin 5 → ℂ)),
      let p := (p1Hat (lab k).1,p1Hat (lab k).2)
      let p' := (p1Hat (lab l).1,p1Hat (lab l).2)
      let q := fun u : MPt × (ℂ × ℂ) => atlasCoord φ (Q u.1 a b u.2) i
      let q' := fun u : MPt × (ℂ × ℂ) => atlasCoord φ (Q u.1 a' b' u.2) j
      let y₀ := q (0,z)
      let y₀' := q' (0,z')
      let X := fun y t => (e.symm (y,t)).1
      let X' := fun y t => (e'.symm (y,t)).1
      AtlasSame O φ (Q 0 a' b' z') (Q 0 a b z) →
      (∀ᶠ u in 𝓝 ((0 : MPt),z), AtlasInChart O (Q u.1 a b u.2) i) →
      (∀ᶠ u in 𝓝 ((0 : MPt),z'), AtlasInChart O (Q u.1 a' b' u.2) j) →
      (0,z) ∈ e.source → (0,z') ∈ e'.source →
      (∀ u, e u = (q u,u.1 p)) → (∀ u, e' u = (q' u,u.1 p')) →
      ContDiffAt ℂ 2 e.symm (y₀,0) → ContDiffAt ℂ 2 e'.symm (y₀',0) →
      (∀ᶠ y in 𝓝 y₀, DifferentiableAt ℂ w y ∧ w y ∈ U' k ∧
        hitBase (lab k) (w y) = X y 0 ∧ ∃ t : ℂ, t ≠ 0 ∧ deriv (X y) 0 = t • canonDir F (lab k) (w y)) →
      (∀ᶠ y in 𝓝 y₀', bk' (w' y) = y ∧ w' y ∈ U' l ∧ hitBase (lab l) (w' y) = X' y 0 ∧
        ∃ t : ℂ, t ≠ 0 ∧ deriv (X' y) 0 = t • canonDir F (lab l) (w' y)) →
      ∀ᶠ u in 𝓝 (y₀,y₀'), AtlasSame O φ (i,u.1) (j,u.2) ↔ AtlasSame O' φ' (k,w u.1) (l,w' u.2)

end ProjectiveTwistorEinsteinGerms.Cards
