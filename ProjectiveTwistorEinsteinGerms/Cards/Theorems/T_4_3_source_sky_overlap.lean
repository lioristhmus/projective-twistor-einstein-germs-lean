module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_sky_incidence

@[expose] public section
namespace ProjectiveTwistorEinsteinGerms.Cards
open Filter
open scoped Topology

/-- If two supplied source sky coordinates represent the same central
ray, there is one holomorphic spin-coordinate change on a neighbourhood
in the entire correspondence which preserves the actual incident ray
for moving basepoints as well. -/
def T_4_3_source_sky_overlap : Prop :=
  ∀ (ι : Type) (U : ι → Set (Fin 5 → ℂ)) (O : ι → ι → Set (Fin 5 → ℂ))
    (φ : ι → ι → (Fin 5 → ℂ) → (Fin 5 → ℂ)) (α : ι → (Fin 5 → ℂ) → ((Fin 5 → ℂ) →L[ℂ] ℂ))
    (c : ι → ι → (Fin 5 → ℂ) → ℂ) (Q : MPt → Bool → Bool → ℂ × ℂ → ι × (Fin 5 → ℂ)),
    IsSkyIncidence U O φ α c Q →
    ∀ (a b a' b' : Bool) (z z' : ℂ × ℂ),
      AtlasSame O φ (Q 0 a b z) (Q 0 a' b' z') →
      ∃ H : (ℂ × ℂ) → ℂ × ℂ, H z = z' ∧ DifferentiableAt ℂ H z ∧
        ∀ᶠ u in 𝓝 ((0 : MPt),z), P1P1Same a b u.2 a' b' (H u.2) ∧
          AtlasSame O φ (Q u.1 a b u.2) (Q u.1 a' b' (H u.2))

end ProjectiveTwistorEinsteinGerms.Cards

