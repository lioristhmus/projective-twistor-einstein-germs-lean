module

public import ProjectiveTwistorEinsteinGerms.Analysis.OriginalAnalyticFormalRealization
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_einstein_germ
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_germ_records
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_1_normal_frames

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter
open ActualGroupedAnalyticRecordSpace ActualRecordOriginalField
open scoped Topology BigOperators

/-- The original analytic records (manuscript 343): complete lists with the factorial bound of
Theorem 3.1 together with `Λ` are exactly the elements of the record spaces `Record R`,
`R > 0` (weights `R^j/j!`, full Hermitian norms). -/
def T_4_1_factorial_iff_record : Prop :=
  (∀ (Up : (r : ℕ) → Spinor.FreePlus ℂ r) (Um : (r : ℕ) → Spinor.FreeMinus ℂ r) (Λ : ℂ),
    ResidueFactorialPlus Up → ResidueFactorialMinus Um →
      ∃ R : ℝ, 0 < R ∧ ∃ X : Record R,
        (∀ r : ℕ, freeFields (toFamily R X) r = (Up r, Um r)) ∧
        scalarField (toFamily R X) = Λ) ∧
  (∀ R : ℝ, 0 < R → ∀ X : Record R,
    ResidueFactorialPlus (fun r => (freeFields (toFamily R X) r).1) ∧
    ResidueFactorialMinus (fun r => (freeFields (toFamily R X) r).2))

end ProjectiveTwistorEinsteinGerms.Cards
