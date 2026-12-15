module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_3_tractor_split

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Filter Topology

/-- The explicit scale-plane and solder identification carries the coordinate
canonical tractor connection of the recovered metric to the connection
reconstructed from the supplied ray data (manuscript 617–642).
The equality tests the connection on every constant coordinate section, with
the derivative of the identification included. -/
def T_4_3_tractor_split_connection : Prop :=
  ∀ (Λ : ℂ) (ι : Type) (U : ι → Set (Fin 5 → ℂ)) (O : ι → ι → Set (Fin 5 → ℂ))
    (φ : ι → ι → (Fin 5 → ℂ) → (Fin 5 → ℂ)) (α : ι → (Fin 5 → ℂ) → ((Fin 5 → ℂ) →L[ℂ] ℂ))
    (c : ι → ι → (Fin 5 → ℂ) → ℂ) (Q : MPt → Bool → Bool → ℂ × ℂ → ι × (Fin 5 → ℂ))
    (G : ι → ι → (Fin 5 → ℂ) → Matrix (Fin 6) (Fin 6) ℂ)
    (H : ι → (Fin 5 → ℂ) → Matrix (Fin 6) (Fin 6) ℂ) (I Y T : ι → (Fin 5 → ℂ) → (Fin 6 → ℂ)),
    IsRayData Λ U O φ α c Q G H I Y T →
    ∀ (E : MPt → Fin 6 → Bool → Bool → ℂ × ℂ → ι → (Fin 6 → ℂ))
      (A : MPt → Fin 6 → Fin 6 → (MPt →L[ℂ] ℂ)) (ιI ξ : MPt → (Fin 6 → ℂ))
      (Hm : MPt → Matrix (Fin 6) (Fin 6) ℂ),
      (∀ᶠ x in 𝓝 (0 : MPt), IsRayFrameAt O φ Q G H I Y T E A ιI ξ Hm x) →
      (∀ᶠ x in 𝓝 (0 : MPt), IsRegularNormalAt Λ A ιI ξ Hm x) →
      let J := rayTractorSplit Λ A ιI ξ
      let g := rayMetric A ξ Hm
      ∀ᶠ x in 𝓝 (0 : MPt), ∀ u : Fin 6 → ℂ,
        DifferentiableAt ℂ (fun y => (J y).mulVec u) x ∧
        ∀ v : MPt,
          fderiv ℂ (fun y => (J y).mulVec u) x v +
            (Matrix.of fun l k => A x l k v).mulVec ((J x).mulVec u) =
          (J x).mulVec (trConn Λ g x v u)

end ProjectiveTwistorEinsteinGerms.Cards
