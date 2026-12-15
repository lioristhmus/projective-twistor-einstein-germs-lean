module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_canonical_ray
public import Mathlib.Analysis.Calculus.ContDiff.Defs

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- Intrinsic comparison of the contact form of the supplied incidence
with the Hilbert covector for the same null direction. The coordinate
kernel is tested on the given incidence, in all directions of its
six-dimensional correspondence. -/
def T_4_3_incidence_hilbert_polar : Prop :=
  ∀ (ι : Type) (U : ι → Set (Fin 5 → ℂ)) (O : ι → ι → Set (Fin 5 → ℂ))
    (φ : ι → ι → (Fin 5 → ℂ) → (Fin 5 → ℂ)) (α : ι → (Fin 5 → ℂ) → ((Fin 5 → ℂ) →L[ℂ] ℂ))
    (c : ι → ι → (Fin 5 → ℂ) → ℂ) (Q : MPt → Bool → Bool → ℂ × ℂ → ι × (Fin 5 → ℂ)),
    IsSkyIncidence U O φ α c Q →
    ∀ᶠ x in nhds (0 : MPt), ∀ (a b : Bool) (z : ℂ × ℂ) (i : ι),
      let q := fun u : MPt × (ℂ × ℂ) => atlasCoord φ (Q u.1 a b u.2) i
      (∀ᶠ u in nhds (x,z), AtlasInChart O (Q u.1 a b u.2) i) →
      ContDiffAt ℂ 2 q (x,z) →
      ∀ (m : Matrix FixedTangent.Index FixedTangent.Index ℂ) (V : (ℂ × ℂ) → MPt)
        (p : FixedTangent.Index),
        (∀ l j, m l j = m j l) → m.det ≠ 0 → DifferentiableAt ℂ V z →
        (∀ᶠ z' in nhds z, V z' p = 1 ∧ metricPair m (V z') (V z') = 0 ∧
          ∃ w : ℂ × ℂ, fderiv ℂ q (x,z') (V z',w) = 0) →
        ∃ μ : ℂ, μ ≠ 0 ∧ ∀ u : MPt × (ℂ × ℂ),
          metricPair m (V z) u.1 = μ * α i (q (x,z)) (fderiv ℂ q (x,z) u)

end ProjectiveTwistorEinsteinGerms.Cards
