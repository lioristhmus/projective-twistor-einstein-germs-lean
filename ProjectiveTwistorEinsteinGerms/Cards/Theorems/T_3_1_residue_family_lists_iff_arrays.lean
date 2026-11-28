module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_residue_family

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- A family of complete lists is holomorphic with one common factorial bound exactly when
its family of encoder arrays is holomorphic with one common exponential bound
(both chiralities, open parameter set in `ℂ^k`). -/
def T_3_1_residue_family_lists_iff_arrays : Prop :=
  (∀ (k : ℕ) (T : Set (Fin k → ℂ)) (U : (Fin k → ℂ) → (r : ℕ) → Spinor.FreePlus ℂ r),
    IsResidueHoloPlusFamily k T U ↔
      IsCechHoloArrayFamily 2 k T (fun t => residuePlusArray (U t))) ∧
  (∀ (k : ℕ) (T : Set (Fin k → ℂ)) (U : (Fin k → ℂ) → (r : ℕ) → Spinor.FreeMinus ℂ r),
    IsResidueHoloMinusFamily k T U ↔
      IsCechHoloArrayFamily (-6) k T (fun t => residueMinusArray (U t)))

end ProjectiveTwistorEinsteinGerms.Cards
