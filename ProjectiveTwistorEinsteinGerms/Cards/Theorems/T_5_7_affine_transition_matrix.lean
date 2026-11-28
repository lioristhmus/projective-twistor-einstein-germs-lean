module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_7_affine_cauchy

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- Appendix D.9, 3491–3508 and 3524–3530. Adaptation preserves the trial defect
with the target-minus-source sign, even off the section equation. On its zero set the
contact determinant determines the triangular form, optical recovery and affine law. -/
def T_5_7_affine_transition_matrix : Prop :=
  ∀ (R Zi Zj : Type) [CommRing R] (φ : Zj → Zi) (si : Zi → P57State R)
    (sj : Zj → P57State R) (B : Zj → P57Matrix R) (z : Zj),
    let Gi := p57Frame (si (φ z))
    let Gj := p57Frame (sj z)
    let T := p57Adapt φ si sj B z
    let e : Fin 2 → R := ![1, 0]
    let r := p57Column (si (φ z)) - (B z).mulVec (p57Column (sj z))
    Gi.det = 1 ∧ Gj.det = 1 ∧
    Gi * T * Gj⁻¹ = B z ∧
    (Gi⁻¹).mulVec r = e - T.mulVec e ∧
    (Gi⁻¹).mulVec r = ![1 - T 0 0, -T 1 0] ∧
    ∀ (c : Rˣ), (B z).mulVec (p57Column (sj z)) = p57Column (si (φ z)) →
      (B z).det = (c : R) →
      let b := T 0 1
      let a := p57Translation b c
      T = p57Triangle b c ∧
      Gi * p57Triangle (-((c : R) * a)) c * Gj⁻¹ = B z ∧
      ∀ τi τj : R, τj = b + (c : R) * τi ↔ τi = (↑c⁻¹ : R) * τj + a

end ProjectiveTwistorEinsteinGerms.Cards
