module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_holo_contact_atlas
public import Mathlib.Analysis.Calculus.ContDiff.Defs

@[expose] public section
namespace ProjectiveTwistorEinsteinGerms.Cards

/-- Exterior differentiation of the actual contact one-form pulled back to
a sky chart or along a change of transverse charts. -/
def T_4_2_sky_levi_chain : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E]
    (q : E → (Fin 5 → ℂ)) (α : (Fin 5 → ℂ) → ((Fin 5 → ℂ) →L[ℂ] ℂ)) (z : E),
    ContDiffAt ℂ 2 q z → DifferentiableAt ℂ α (q z) →
    ∀ u v : E, formDeriv α (q z) (fderiv ℂ q z u) (fderiv ℂ q z v) =
      fderiv ℂ (fun t => α (q t) (fderiv ℂ q t v)) z u -
      fderiv ℂ (fun t => α (q t) (fderiv ℂ q t u)) z v
end ProjectiveTwistorEinsteinGerms.Cards
