module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_residue_records

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- The encoder arrays are supported on the surviving indices of their weights:
`F₂` uses only `n ≥ 4`, `a ≤ n`, `j ≤ n - 4` (that is `a ≤ r + 4`, `j ≤ r`), and `F₋₆` only
`a ≤ n`, `j ≤ n + 4` (that is `a ≤ r`, `j ≤ r + 4`). -/
def T_3_1_residue_encoder_supported : Prop :=
  (∀ U : (r : ℕ) → Spinor.FreePlus ℂ r, CechSupported 2 (residuePlusArray U)) ∧
  (∀ U : (r : ℕ) → Spinor.FreeMinus ℂ r, CechSupported (-6) (residueMinusArray U))

end ProjectiveTwistorEinsteinGerms.Cards
