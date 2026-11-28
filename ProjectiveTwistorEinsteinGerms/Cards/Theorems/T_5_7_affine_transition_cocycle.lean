module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_7_affine_cauchy

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- Appendix D.9, 3509–3515. The original optical product and section equations
give the adapted matrix product and both coefficient laws at their moving arguments. -/
def T_5_7_affine_transition_cocycle : Prop :=
  ∀ (R Zi Zj Zk : Type) [CommRing R] (φ : Zj → Zi) (ψ : Zk → Zj)
    (si : Zi → P57State R) (sj : Zj → P57State R) (sk : Zk → P57State R)
    (Bij : Zj → P57Matrix R) (Bjk Bik : Zk → P57Matrix R)
    (cij : Zj → Rˣ) (cjk : Zk → Rˣ) (z : Zk),
    let w := ψ z
    let U := p57Adapt φ si sj Bij w
    let V := p57Adapt ψ sj sk Bjk z
    let W := p57Adapt (φ ∘ ψ) si sk Bik z
    let c := cij w * cjk z
    Bik z = Bij w * Bjk z →
    (Bij w).mulVec (p57Column (sj w)) = p57Column (si (φ w)) →
    (Bjk z).mulVec (p57Column (sk z)) = p57Column (sj w) →
    (Bij w).det = (cij w : R) → (Bjk z).det = (cjk z : R) →
    W = U * V ∧ W = p57Triangle (W 0 1) c ∧
    W 0 1 = V 0 1 + U 0 1 * (cjk z : R) ∧
    p57Translation (W 0 1) c =
      p57Translation (U 0 1) (cij w) + (↑(cij w)⁻¹ : R) * p57Translation (V 0 1) (cjk z)

end ProjectiveTwistorEinsteinGerms.Cards
