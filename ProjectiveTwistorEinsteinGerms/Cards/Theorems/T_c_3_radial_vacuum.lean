module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_symbol_maps

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- The radial vacuum metric (manuscript C.3, 2910–2924): for every `r` and
`U ∈ W⁺_r ⊕ W⁻_r`, `R⁽¹⁾(v(U)) = C_U(x)` (the flat Weyl polynomial of `ofInputs U`), `v(U)` is
Ricci-flat (`𝖱(v(U)) = 0`), and `tr v(U) = 0`. The trace clause is not stated in the manuscript
(stronger; true, it follows from Ricci-flatness of `C_U`). -/
def T_c_3_radial_vacuum : Prop :=
  ∀ (r : ℕ) (U : Spinor.FreePlus ℂ r × Spinor.FreeMinus ℂ r),
    (∀ a b c d, d5LinRiemann (d5RadialMetric r U) a b c d =
      d5CurvPoly r (HighestCurvature.ofInputs U.1 U.2) a b c d) ∧
    d5LinRicci (d5RadialMetric r U) = 0 ∧
    d5Trace (d5RadialMetric r U) = 0

end ProjectiveTwistorEinsteinGerms.Cards
