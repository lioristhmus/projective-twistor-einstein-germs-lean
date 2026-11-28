module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_7_affine_cauchy

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- Appendix D.9, 3517. Both directions use the same section gauges. The inverse
optical matrix yields the inverse contact unit and the translated inverse affine map. -/
def T_5_7_affine_transition_inverse : Prop :=
  ∀ (R Zi Zj : Type) [CommRing R] (φ : Zj ≃ Zi)
    (si : Zi → P57State R) (sj : Zj → P57State R) (B : Zj → P57Matrix R) (c : Zj → Rˣ),
    (∀ z, (B z).mulVec (p57Column (sj z)) = p57Column (si (φ z))) →
    (∀ z, (B z).det = (c z : R)) →
    let T := p57Adapt φ si sj B
    let a := fun z => p57Translation (T z 0 1) (c z)
    let Bi := fun w => (B (φ.symm w))⁻¹
    let Ti := p57Adapt φ.symm sj si Bi
    let ci := fun w => (c (φ.symm w))⁻¹
    let ai := fun w => -((c (φ.symm w) : R) * a (φ.symm w))
    (∀ w, Ti w = (T (φ.symm w))⁻¹ ∧ Ti w = p57Triangle (a (φ.symm w)) (ci w) ∧
      p57Translation (Ti w 0 1) (ci w) = ai w ∧
      p57Frame (sj (φ.symm w)) * p57Triangle (-((ci w : R) * ai w)) (ci w) *
        (p57Frame (si w))⁻¹ = Bi w) ∧
    Function.LeftInverse (p57AffineMap φ.symm ci ai) (p57AffineMap φ c a) ∧
    Function.RightInverse (p57AffineMap φ.symm ci ai) (p57AffineMap φ c a)

end ProjectiveTwistorEinsteinGerms.Cards
