module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_2_nine_direction_grid
public import ProjectiveTwistorEinsteinGerms.Amplitude.LocalStructure
public import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic

@[expose] public section
noncomputable section
namespace ProjectiveTwistorEinsteinGerms.Cards
open Amplitude

/-- Internal auxiliary card (§5, nine-direction metric over `A_N`): if the residues of the nine
covectors are the flat grid covectors, the residue of their nine-direction system has
nonzero determinant. -/
def T_5_2_finite_nine_readout_regular_at_mark : Prop :=
  ∀ {N : ℕ} (v : Fin 9 → Fin 4 → JetAlgebra N),
    (∀ j k, residue N (v j k) = algebraMap ℚ ℂ (nineFlatCovectors j k)) →
    (nineDirectionSystem (fun j k => residue N (v j k))).det ≠ 0

end ProjectiveTwistorEinsteinGerms.Cards
