module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_canonical_ray
public import Mathlib.Analysis.Calculus.ContDiff.Operations

@[expose] public section
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent Filter
open scoped Topology

/-- Every central sky point of the supplied independent object has a
chart identifying the correspondence, over the identity of the marked
base, with a chart of the projectivized null bundle of the same recovered
metric and radial frame. Both derivatives and a genuine two-sided local
inverse are included. The spin coordinates are bounded at the mark. -/
def T_4_3_recovered_phase_chart : Prop :=
  ∀ (Λ : ℂ) (ι : Type) (U : ι → Set (Fin 5 → ℂ)) (O : ι → ι → Set (Fin 5 → ℂ))
    (φ : ι → ι → (Fin 5 → ℂ) → (Fin 5 → ℂ)) (α : ι → (Fin 5 → ℂ) → ((Fin 5 → ℂ) →L[ℂ] ℂ))
    (c : ι → ι → (Fin 5 → ℂ) → ℂ) (Q : MPt → Bool → Bool → ℂ × ℂ → ι × (Fin 5 → ℂ))
    (G : ι → ι → (Fin 5 → ℂ) → Matrix (Fin 6) (Fin 6) ℂ)
    (H : ι → (Fin 5 → ℂ) → Matrix (Fin 6) (Fin 6) ℂ) (I Y T : ι → (Fin 5 → ℂ) → (Fin 6 → ℂ)),
    IsRayObject Λ U O φ α c Q G H I Y T →
    ∀ g, RayRecovers O φ Q G H I Y T g →
    ∀ (r : ℝ) (F : MPt → Matrix Index Index ℂ), 0 < r → IsRadialFrameOn g r F →
    ∀ (a b : Bool) (z₀ : ℂ × ℂ), ∃ (i : ι) (c₀ : Bool × Bool)
      (e : OpenPartialHomeomorph (MPt × (ℂ × ℂ)) ((Fin 5 → ℂ) × ℂ))
      (h : OpenPartialHomeomorph (MPt × (ℂ × ℂ)) (MPt × (ℂ × ℂ)))
      (D : MPt × (ℂ × ℂ) → ℂ × ℂ) (s : MPt × (ℂ × ℂ) → ℂ),
      let p := (p1Hat c₀.1,p1Hat c₀.2)
      let q := fun u : MPt × (ℂ × ℂ) => atlasCoord φ (Q u.1 a b u.2) i
      let V := fun u : MPt × (ℂ × ℂ) => deriv (fun t : ℂ => (e.symm (q u,t)).1) (u.1 p)
      (0,z₀) ∈ e.source ∧ (∀ u, e u = (q u,u.1 p)) ∧
      ContDiffAt ℂ 2 e (0,z₀) ∧ ContDiffAt ℂ 2 e.symm (q (0,z₀),0) ∧
      (0,z₀) ∈ h.source ∧ (∀ u, h u = (u.1,D u)) ∧
      ContDiffAt ℂ 1 h (0,z₀) ∧ ContDiffAt ℂ 1 h.symm (0,D (0,z₀)) ∧
      ‖(D (0,z₀)).1‖ ≤ 1 ∧ ‖(D (0,z₀)).2‖ ≤ 1 ∧
      ∀ᶠ u in 𝓝 ((0 : MPt),z₀), AtlasInChart O (Q u.1 a b u.2) i ∧
        s u ≠ 0 ∧ V u p = 1 ∧ V u = s u • (F u.1).mulVec (nullDir c₀ (D u)) ∧
        ContDiffAt ℂ 2 q u ∧ DifferentiableAt ℂ V u ∧ metricPair (g u.1) (V u) (V u) = 0 ∧
        ∃ w : ℂ × ℂ, fderiv ℂ q u (V u,w) = 0

end ProjectiveTwistorEinsteinGerms.Cards
