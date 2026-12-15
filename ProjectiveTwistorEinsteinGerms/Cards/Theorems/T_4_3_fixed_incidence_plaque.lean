module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_canonical_ray
public import Mathlib.Analysis.Calculus.ContDiff.Operations

@[expose] public section
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Filter
open scoped Topology

/-- Every actually supplied normalized transverse incidence box, hence
in particular the same one used to construct a local inverse, has a
joint neighbourhood of regular null pregeodesics for the same recovered
metric. The marked coordinate, all complex times, and the actual atlas
ray are preserved on this neighbourhood. -/
def T_4_3_fixed_incidence_plaque : Prop :=
  ∀ (Λ : ℂ) (ι : Type) (U : ι → Set (Fin 5 → ℂ)) (O : ι → ι → Set (Fin 5 → ℂ))
    (φ : ι → ι → (Fin 5 → ℂ) → (Fin 5 → ℂ)) (α : ι → (Fin 5 → ℂ) → ((Fin 5 → ℂ) →L[ℂ] ℂ))
    (c : ι → ι → (Fin 5 → ℂ) → ℂ) (Q : MPt → Bool → Bool → ℂ × ℂ → ι × (Fin 5 → ℂ))
    (G : ι → ι → (Fin 5 → ℂ) → Matrix (Fin 6) (Fin 6) ℂ)
    (H : ι → (Fin 5 → ℂ) → Matrix (Fin 6) (Fin 6) ℂ) (I Y T : ι → (Fin 5 → ℂ) → (Fin 6 → ℂ)),
    IsRayObject Λ U O φ α c Q G H I Y T → ∀ g, RayRecovers O φ Q G H I Y T g →
    ∀ (a b : Bool) (z₀ : ℂ × ℂ) (i : ι) (p : Index)
      (e : OpenPartialHomeomorph (MPt × (ℂ × ℂ)) ((Fin 5 → ℂ) × ℂ)),
      let q := fun u : MPt × (ℂ × ℂ) => atlasCoord φ (Q u.1 a b u.2) i
      let y₀ := q (0,z₀)
      let X := fun (y : Fin 5 → ℂ) (t : ℂ) => (e.symm (y,t)).1
      let Z := fun (y : Fin 5 → ℂ) (t : ℂ) => (e.symm (y,t)).2
      (0,z₀) ∈ e.source → (∀ u, e u = (q u,u.1 p)) →
      ContDiffAt ℂ 2 e.symm (y₀,0) →
      (∀ᶠ u in 𝓝 ((0 : MPt),z₀), AtlasInChart O (Q u.1 a b u.2) i) →
      ∀ᶠ u in 𝓝 (y₀,(0 : ℂ)), AnalyticAt ℂ (X u.1) u.2 ∧
        X u.1 u.2 p = u.2 ∧ AtlasSame O φ (Q (X u.1 u.2) a b (Z u.1 u.2)) (i,u.1) ∧
        deriv (X u.1) u.2 p = 1 ∧
        metricPair (g (X u.1 u.2)) (deriv (X u.1) u.2) (deriv (X u.1) u.2) = 0 ∧
        ∃ β : ℂ, deriv (deriv (X u.1)) u.2 +
          christoffelAction g (X u.1 u.2) (deriv (X u.1) u.2) (deriv (X u.1) u.2) =
            β • deriv (X u.1) u.2

end ProjectiveTwistorEinsteinGerms.Cards

