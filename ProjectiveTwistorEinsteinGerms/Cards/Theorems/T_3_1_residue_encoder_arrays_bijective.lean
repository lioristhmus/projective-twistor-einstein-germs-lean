module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_residue_records

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- The encoders are bijections from complete lists onto supported arrays: a list is
determined by its encoder array, and every array supported on the surviving indices of
weight `2` (resp. `-6`) is the encoder array of a complete positive (resp. negative)
list. No growth condition is involved here. -/
def T_3_1_residue_encoder_arrays_bijective : Prop :=
  (∀ U U' : (r : ℕ) → Spinor.FreePlus ℂ r, residuePlusArray U = residuePlusArray U' → U = U') ∧
  (∀ c : ℕ → ℕ → ℕ → ℂ, CechSupported 2 c →
    ∃ U : (r : ℕ) → Spinor.FreePlus ℂ r, residuePlusArray U = c) ∧
  (∀ U U' : (r : ℕ) → Spinor.FreeMinus ℂ r,
    residueMinusArray U = residueMinusArray U' → U = U') ∧
  (∀ c : ℕ → ℕ → ℕ → ℂ, CechSupported (-6) c →
    ∃ U : (r : ℕ) → Spinor.FreeMinus ℂ r, residueMinusArray U = c)

end ProjectiveTwistorEinsteinGerms.Cards
