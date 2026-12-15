module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4_op_equivalence_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_slit_projective_calibration_atlas_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology BigOperators Matrix

/-- The metric-free direct quantization of the given calibrated affine object,
with its own fixed-sky projective root calibration and its original two affine
comparisons. The root atlas belongs to the same quantized object. -/
def T_h_4c1_direct_rooted_quantizer_v1 : Prop :=
  ∀ (Lam : ℂ) (ι : Type) (C : CalibratedAffineTuple ι),
      IsCalibratedAffineObject Lam C →
      ∃ (n : ℕ) (Q_C : IndependentOperatorTuple (Fin n))
        (h_to : CalibratedAffineHom ι (Fin n)) (h_from : CalibratedAffineHom (Fin n) ι),
        IsIndependentOperatorObjectV2 Lam Q_C ∧
        h4HasOrder0SymbolLaw Q_C ∧
        h4IsDarbouxCalibratedAffine (opToCalibratedAffine Q_C) ∧
        Q_C.e0 = C.e0 ∧ Q_C.beta0 = C.beta0 ∧
        (∀ a : Fin n,
          Q_C.UOp a = {q ∈ f1ConicSector | f1PhaseToContact q ∈ Q_C.UY a}) ∧
        (∀ a b : Fin n,
          Q_C.OOp a b = {q ∈ f1ConicSector | f1PhaseToContact q ∈ Q_C.OY a b}) ∧
        (∀ a b c : Fin n,
          Q_C.O3Op a b c =
            {q ∈ f1ConicSector | f1PhaseToContact q ∈ Q_C.OY a b ∧
              Q_C.phiY a b (f1PhaseToContact q) ∈ Q_C.OY b c ∧
              f1PhaseToContact q ∈ Q_C.OY a c}) ∧
        (∀ a b c d : Fin n,
          Q_C.O4Op a b c d =
            {q ∈ Q_C.O3Op a b c | q ∈ Q_C.O3Op a c d ∧ q ∈ Q_C.O3Op a b d ∧
              f1ContactSymplect (Q_C.phiY a b) (Q_C.cY a b) q ∈ Q_C.O3Op b c d}) ∧
        h_to.base = id ∧ h_from.base = id ∧
        IsCalibratedAffineComparison C (opToCalibratedAffine Q_C) h_to ∧
        IsCalibratedAffineComparison (opToCalibratedAffine Q_C) C h_from ∧
        CalibratedAffineComparisonGermEq C C
          (h4CompAffHom (opToCalibratedAffine Q_C) h_to h_from) (idCalibratedAffineHom C) ∧
        CalibratedAffineComparisonGermEq (opToCalibratedAffine Q_C) (opToCalibratedAffine Q_C)
          (h4CompAffHom C h_from h_to) (idCalibratedAffineHom (opToCalibratedAffine Q_C)) ∧
        (let keep : MPt → Fin n → H3ModQ → Prop :=
           fun _ i q => ((q 0,q 1),(1 : ℂ)) ∈ Q_C.modDom 0 i
         ∃ A : H1SlitProjectiveCalibrationAtlasV1 (α := Fin n) (fun _ : MPt => Q_C)
            (fun _ => (0 : MPt)) keep,
            (∀ i, A.index i = i ∧ A.X i = univ ∧ A.V i = {q | keep 0 i q}) ∧
            (∀ i s, A.standard i s = id) ∧
            (∀ i s q, (A.line i).frame.line (s,q) = LinearEquiv.refl ℂ ℂ) ∧
            ∀ s, A.flat s ((false,false),false) f1CalibratedConePt = Q_C.coneFrame 0)

end ProjectiveTwistorEinsteinGerms.Cards

end
