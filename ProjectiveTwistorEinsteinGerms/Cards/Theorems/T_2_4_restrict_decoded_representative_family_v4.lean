module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_7_1_ordinary_parameter_data_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_7_2_weyl_spinors
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_germ_records
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_einstein_germ
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_residue_family
public import ProjectiveTwistorEinsteinGerms.Analysis.AnalyticMatrixInverse
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Comp

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Filter Metric Set
open scoped Topology BigOperators Matrix

/-- Common radii for decoded representatives. Retain *the same* two
holomorphic functions, changing only their displayed standard domains. -/
def T_2_4_restrict_decoded_representative_family_v4 : Prop :=
  ∀ {k : ℕ} (U K : Set (GenerationParam k)) (l : GenerationParam k → ℂ)
    (d : GenerationParam k → OriginalInputRep), IsCompact K → K.Nonempty → K ⊆ U →
    DifferentiableOn ℂ l U → (∃ M, ∀ p ∈ U, ‖l p‖ ≤ M) →
    (∀ p ∈ U, IsOriginalInput (d p) ∧
      (d p).1.2.2 = residueEncoderPlus (generationPlus (d p)) ∧
      (d p).2.2.2 = residueEncoderMinus (generationMinus (d p))) →
    IsResidueHoloPlusFamily k U (fun p => generationPlus (d p)) →
    IsResidueHoloMinusFamily k U (fun p => generationMinus (d p)) →
    ∃ δ ρ : ℝ,
      let a : GenerationInput k := ⟨U,K,l,fun p => ((δ,ρ,(d p).1.2.2),
        (δ,ρ,(d p).2.2.2)),fun _ _ => 1,fun _ _ => 1⟩
      IsGenerationInput a ∧ IsBoundedGenerationInput a ∧
      ∀ p ∈ U, OriginalInputEquiv (a.input p) (d p) ∧ OriginalInputEquiv (d p) (a.input p)

end ProjectiveTwistorEinsteinGerms.Cards
end
