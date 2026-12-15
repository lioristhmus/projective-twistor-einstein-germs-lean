module
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2d_fixed_fibre_actual_quad_from_same_triples_v1

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards
open Set

/-- The actual fourfold product equation at one fixed fibre, using
the exact four Euler words and the actual native right cancellation. -/
def T_h_4c2d_fixed_fibre_actual_quad_from_same_triples_v1 : Prop :=
  ∀ {N₀ N₁ N₂ N₃ : Set F1PhasePt}
    {H : Fin 4 → Fin 4 → F1ZSym → F1ZSym}
    {F : Fin 4 → Fin 4 → F1PhasePt → F1PhasePt}
    (_h : S3FibreQuadOnLiteralWindows N₀ N₁ N₂ N₃ H F),
    let P := s3LiteralQuadEulerAtFibre H
    f1ZEqOn N₀ (f1ZProd 0 0 (P 0 1 2) (P 0 2 3))
      (f1ZProd 0 0 (H 0 1 (P 1 2 3)) (P 0 1 3))

end ProjectiveTwistorEinsteinGerms.Cards
end
