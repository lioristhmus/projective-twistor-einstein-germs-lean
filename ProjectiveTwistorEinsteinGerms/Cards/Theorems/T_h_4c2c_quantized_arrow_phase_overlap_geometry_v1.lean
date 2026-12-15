module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2c_quantized_operator_arrow_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Set
open scoped Topology Matrix

/-- The actual phase windows of a quantized physical arrow are open conic
on every ordered chart pair. On the entire comparison overlap the two
phase reads commute with the two original homogeneous chart transitions. -/
def T_h_4c2c_quantized_arrow_phase_overlap_geometry_v1 : Prop :=
  ∀ {Lam : ℂ} {ι κ : Type} {O : IndependentOperatorTuple ι} {I : IndependentOperatorTuple κ}
    {rho : ℝ} {E : Point → Matrix Index Index ℂ} {phi psi : Point → Point}
    {h : CalibratedAffineHom ι κ} {spin : FullSpinGroup.Spin}
    {k : ι → κ → F1ZSym → F1ZSym},
    IsIndependentOperatorObjectV2 Lam O → IsIndependentOperatorObjectV2 Lam I →
    h4c2cIsQuantizedOperatorArrow O I rho E phi psi h spin k →
    (∀ i j,
      let D := opCompDtgt O I h i j
      let Φ := opCompPhaseMap O h i j
      IsOpen D ∧ f1IsConic D ∧ ContinuousOn Φ D ∧
      (∀ q ∈ D, ∀ c : ℂ, c ≠ 0 → Φ (q.1, c • q.2) = ((Φ q).1, c • (Φ q).2)) ∧
      ∀ q ∈ D,
        let y := f1PhaseToContact q
        let x := atlasCoord O.phiY (h.fInv (j, y)) i
        AtlasSame I.OY I.phiY (h.f (i, x)) (j, y) ∧ h.unit i j x ≠ 0) ∧
    (∀ i i' j j',
      let D := opCompDov O I h i i' j j'
      let χ := f1ContactSymplect (O.phiY i i') (O.cY i i')
      let δ := f1ContactSymplect (I.phiY j j') (I.cY j j')
      let Φ := opCompPhaseMap O h i j
      let Φ' := opCompPhaseMap O h i' j'
      D = (I.OOp j j' ∩ opCompDtgt O I h i j) ∩
        (δ ⁻¹' opCompDtgt O I h i' j') ∩ (Φ ⁻¹' O.OOp i i') ∧
      IsOpen D ∧ f1IsConic D ∧ D ⊆ f1ConicSector ∧
      Set.EqOn (χ ∘ Φ) (Φ' ∘ δ) D)

end ProjectiveTwistorEinsteinGerms.Cards

end
