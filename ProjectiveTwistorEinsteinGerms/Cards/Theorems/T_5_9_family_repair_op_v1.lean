module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_9_family_uniform_defs_v1

/-!
# Family-Uniform Linear S-1 Repair Operator Presentation (Block I-A, Card A1)

Statement card asserting the existence of a generation presentation `P` satisfying
`IsP59RepairPresentation P`: a `ft13GermSection`-free globally `ℂ`-linear repair operator
satisfying `FT13RepairOpSpec` and agreeing pointwise with `ft13RepairRaw r s h` on a uniform
overlap tube `ft13OverlapTube δ'' r j i` with uniform geometric term bounds, cubic gauge,
analyticity, and K5 coboundary identity depending only on `(r, s, R₀, δ)`.
-/

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

def T_5_9_family_repair_op_v1 : Prop :=
  ∃ P : GenerationPresentation, IsP59RepairPresentation P

end ProjectiveTwistorEinsteinGerms.Cards
