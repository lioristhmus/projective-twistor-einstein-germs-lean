module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_3_quantization_parents_v5
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_3_origin_algebra_v4
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ProjectiveTwistorEinsteinGerms.Cards
open Set

/-- H.1, H.3 and H.4. At each point of the open total triple overlap,
the original associator and its adjoint are jointly analytic on a common
product neighborhood. The inputs are the algebra at the marked point
in each fibre and local inverse edges with three position tests. -/
def T_h_4_origin_joint_associator_v6 : Prop :=
  ∀ {D ι : Type} [NormedAddCommGroup D] [NormedSpace ℂ D] [FiniteDimensional ℂ D]
    (O : D → IndependentOperatorTuple ι) (Λ : D → ℂ) (Ω : Set D)
    (back : D → ι → ι → F1ZSym → F1ZSym),
    IsOpen Ω →
    (∀ b ∈ Ω, H3OriginAlgebraV4 (Λ b) (O b)) →
    H3PassiveInvertibleEdgesV5 Ω O back →
    ∀ i j k, IsOpen {x : D × F1PhasePt | x.1 ∈ Ω ∧ x.2 ∈ (O x.1).O3Op i j k} →
    ∀ p ∈ Ω, ∀ z ∈ (O p).O3Op i j k,
      ∃ B P, p ∈ B ∧ z ∈ P ∧ B ⊆ Ω ∧ (∀ q ∈ B, P ⊆ (O q).O3Op i j k) ∧
        f4FamilyIsAnalytic 0 B P (fun q => (O q).COp i j k) ∧
        f4FamilyIsAnalytic 0 B P (fun q => f1ZAdjoint 0 ((O q).COp i j k))

end ProjectiveTwistorEinsteinGerms.Cards
end
