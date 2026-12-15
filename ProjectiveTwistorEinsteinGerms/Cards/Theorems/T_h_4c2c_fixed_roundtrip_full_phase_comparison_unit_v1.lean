module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2c_fixed_roundtrip_inner_units_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2c_operator_overlap_units_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2c_quantized_operator_arrow_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Set
open scoped Topology Matrix

/-- The originally prescribed normalized unit compares every cell of the
actual round-trip operator with the identity operator on the full refined
phase overlap. The same unit acts on all compatible smaller conic tests. -/
def T_h_4c2c_fixed_roundtrip_full_phase_comparison_unit_v1 : Prop :=
  ∀ {Lam : ℂ} {ι κ ν : Type} {O : IndependentOperatorTuple ι} {I : IndependentOperatorTuple κ}
    (R : IndependentOperatorTuple ν) (outer : ν → ι) (mid : ν → κ)
    {rho : ℝ} {E : Point → Matrix Index Index ℂ} {phi psi : Point → Point}
    {h : CalibratedAffineHom ι κ} {g : CalibratedAffineHom κ ι}
    {k : ι → κ → F1ZSym → F1ZSym} {l : κ → ι → F1ZSym → F1ZSym}
    (T : ι → ι → κ → κ → F1ZSym)
    (A : ι → κ → Set F1PhasePt) (B : ι → κ → Set F1PhasePt) (P : ι → κ → F1ZSym),
    IsIndependentOperatorObjectV2 Lam O → IsIndependentOperatorObjectV2 Lam I →
    IsIndependentOperatorObjectV2 Lam R →
    h4c2cIsQuantizedOperatorArrow O I rho E phi psi h 1 k →
    h4c2cIsQuantizedOperatorArrow I O rho E phi psi g 1 l →
    h4c2cHasOperatorOverlapUnits O I h k T →
    let Φ := opCompPhaseMap O h
    let Ψ := fun c b => opCompPhaseMap I g c b
    (∀ b c, IsOpen (A b c) ∧ f1IsConic (A b c) ∧ (A b c) ⊆ opCompDtgt I O g c b ∧
      IsOpen (B b c) ∧ f1IsConic (B b c) ∧ (B b c) ⊆ opCompDtgt O I h b c ∧
      MapsTo (Ψ c b) (A b c) (B b c) ∧ MapsTo (Φ b c) (B b c) (A b c) ∧
      (∀ q ∈ (A b c), Φ b c (Ψ c b q) = q) ∧ (∀ q ∈ (B b c), Ψ c b (Φ b c q) = q) ∧
      h4IsRoundtripUnitOnV1 (A b c) (l c b ∘ k b c) (P b c)) →
    (∀ a, R.UOp a ⊆ O.UOp (outer a)) →
    (∀ a b, R.phiY a b = O.phiY (outer a) (outer b) ∧ R.cY a b = O.cY (outer a) (outer b) ∧
      R.phiOp a b = O.phiOp (outer a) (outer b) ∧ R.OOp a b ⊆ O.OOp (outer a) (outer b)) →
    (∀ a b q, q ∈ R.OOp b a →
      q ∈ (A (outer b) (mid b)) ∧
      Ψ (mid b) (outer b) q ∈ I.O3Op (mid b) (mid b) (mid b) ∩
        opCompDov O I h (outer b) (outer a) (mid b) (mid b)) →
    let U := fun a b => f1ZProd 0 0
      (l (mid b) (outer b) (f1ZProd 0 0 (f1ZAdjoint 0 (I.COp (mid b) (mid b) (mid b)))
        (f1ZAdjoint 0 (T (outer b) (outer a) (mid b) (mid b)))))
      (P (outer b) (mid b))
    ∀ a b, g5IsNormalizedUnitary (R.OOp b a) (U a b) ∧
      ∀ D W, IsOpen D → f1IsConic D → D ⊆ R.UOp a →
        IsOpen W → f1IsConic W → W ⊆ R.OOp b a →
        MapsTo (f1ContactSymplect (R.phiY b a) (R.cY b a)) W D →
        ∀ m X, f1ZIsAnalytic m D X →
        f1ZEqOn W (l (mid b) (outer b) (k (outer a) (mid b) X)) (g5Ad (U a b) m (R.phiOp b a X))

end ProjectiveTwistorEinsteinGerms.Cards

end
