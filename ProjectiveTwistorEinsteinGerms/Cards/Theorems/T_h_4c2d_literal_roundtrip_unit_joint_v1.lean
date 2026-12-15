module

public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_f_4_analytic_transport_v1

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- The sheaf-local normalized uniqueness theorem on the actual same-chart roundtrip on an already matched
open product. Here `Ctot` can be the literal product of the repeated
and diagonal associators, not a newly chosen replacement. Only its
pointwise normalization and exact fold on the three position symbols
are supplied. Neither joint analyticity of the old associators nor
existence of common or enlarged phase windows is assumed as a conclusion. -/
def T_h_4c2d_literal_roundtrip_unit_joint_v1 : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (Ω : Set E) (U : Set F1PhasePt) (ψ : E → F1ZSym → F1ZSym) (Ctot : E → F1ZSym),
    IsOpen Ω → IsOpen U → f1IsConic U → U ⊆ f1ConicSector →
    (∀ p ∈ Ω, ∀ V : Set F1PhasePt, V ⊆ U → IsOpen V → f1IsConic V →
      f1IsLocalOpMap V V (ψ p) id) →
    (∀ i : Fin 3, f4FamilyIsAnalytic 0 Ω U (fun p => ψ p (f1ZCoordY i))) →
    (∀ p ∈ Ω, f1ZIsAnalytic 0 U (Ctot p) ∧ f1FirstUnitClass U (Ctot p) ∧
      f1ZEqOn U (f1ZProd 0 0 (f1ZAdjoint 0 (Ctot p)) (Ctot p)) f1ZOne ∧
      ∀ i : Fin 3,
        f1ZEqOn U (ψ p (f1ZCoordY i))
          (f1ZProd 0 0 (f1ZProd 0 0 (Ctot p) (f1ZCoordY i)) (f1ZAdjoint 0 (Ctot p)))) →
    f4FamilyIsAnalytic 0 Ω U Ctot ∧ f4FamilyIsAnalytic 0 Ω U (fun p => f1ZAdjoint 0 (Ctot p))

end ProjectiveTwistorEinsteinGerms.Cards
end
