module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_canonical_ray

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards
open Filter
open scoped Topology

/-- Proposition 4.3, v1.1 line 615. On each nearby sky one linear
frame identifies all projected incidence kernels with the Segre lines.
The lift of the specified Segre vector has a holomorphic angular part
wherever the ray chart is visible. Every actual kernel direction,
including zero, is obtained using the same scalar on both parts. -/
def T_4_3_raw_ray_kernel_v6 : Prop :=
  ∀ (ι : Type) (U : ι → Set (Fin 5 → ℂ)) (O : ι → ι → Set (Fin 5 → ℂ))
    (φ : ι → ι → (Fin 5 → ℂ) → (Fin 5 → ℂ))
    (α : ι → (Fin 5 → ℂ) → ((Fin 5 → ℂ) →L[ℂ] ℂ))
    (c : ι → ι → (Fin 5 → ℂ) → ℂ) (Q : MPt → Bool → Bool → ℂ × ℂ → ι × (Fin 5 → ℂ)),
    IsSkyIncidence U O φ α c Q →
    ∀ᶠ x in 𝓝 (0 : MPt), ∃ B : MPt ≃ₗ[ℂ] MPt, ∀ a b i,
      ∃ W : ℂ × ℂ → ℂ × ℂ, ∀ z, AtlasInChart O (Q x a b z) i →
        DifferentiableAt ℂ W z ∧ ∀ (v : MPt) (w : ℂ × ℂ),
          fderiv ℂ (fun y : MPt × (ℂ × ℂ) => atlasCoord φ (Q y.1 a b y.2) i) (x,z) (v,w) = 0 ↔
          ∃ t : ℂ, v = t • B (nullDir (a,b) z) ∧ w = t • W z

end ProjectiveTwistorEinsteinGerms.Cards
