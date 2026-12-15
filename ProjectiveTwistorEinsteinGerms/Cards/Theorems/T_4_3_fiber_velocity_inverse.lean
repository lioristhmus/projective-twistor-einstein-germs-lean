module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_sky_incidence
public import Mathlib.Analysis.Calculus.ContDiff.Defs

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- The local inverse in each fixed source sky, computed directly from the
projected velocity of any actual curve in the incidence fibre. -/
def T_4_3_fiber_velocity_inverse : Prop :=
  ∀ (ι : Type) (U : ι → Set (Fin 5 → ℂ)) (O : ι → ι → Set (Fin 5 → ℂ))
    (φ : ι → ι → (Fin 5 → ℂ) → (Fin 5 → ℂ)) (α : ι → (Fin 5 → ℂ) → ((Fin 5 → ℂ) →L[ℂ] ℂ))
    (c : ι → ι → (Fin 5 → ℂ) → ℂ) (Q : MPt → Bool → Bool → ℂ × ℂ → ι × (Fin 5 → ℂ)),
    IsSkyIncidence U O φ α c Q →
    ∀ᶠ x in nhds (0 : MPt), ∀ a b : Bool, ∃ Φ : MPt →ₗ[ℂ] (Fin 4 → ℂ), Function.Injective Φ ∧
      ∀ (p : ℂ × ℂ) (j : ι),
        let q := fun u : MPt × (ℂ × ℂ) => atlasCoord φ (Q u.1 a b u.2) j
        (∀ᶠ u in nhds (x,p), AtlasInChart O (Q u.1 a b u.2) j) →
        ContDiffAt ℂ 2 q (x,p) →
        ∀ (v : MPt) (w : ℂ × ℂ), v ≠ 0 → fderiv ℂ q (x,p) (v,w) = 0 →
        Φ v 3 ≠ 0 ∧ p.1 = -(Φ v 2) / Φ v 3 ∧ p.2 = -(Φ v 1) / Φ v 3

end ProjectiveTwistorEinsteinGerms.Cards
