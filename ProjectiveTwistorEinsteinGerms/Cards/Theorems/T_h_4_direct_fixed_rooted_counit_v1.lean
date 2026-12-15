module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_chosen_straightening_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_local_slit_projective_calibration_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2c_fixed_root_chart_selected_physical_counit_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology Matrix

/-- First choose the direct metric-free quantization of a calibrated affine
object. Its same root and two affine comparisons give fixed-mark physical
counits for every independently admitted operator object above that object. -/
def T_h_4_direct_fixed_rooted_counit_v1 : Prop :=
  ∀ (Λ : ℂ) (ι : Type) (C : CalibratedAffineTuple ι),
    IsCalibratedAffineObject Λ C →
    ∃ (n : ℕ) (Q_C : IndependentOperatorTuple (Fin n))
      (h_to : CalibratedAffineHom ι (Fin n)) (h_from : CalibratedAffineHom (Fin n) ι),
      let C_Q := opToCalibratedAffine Q_C
      let keep : MPt → Fin n → H3ModQ → Prop :=
        fun _ i q => ((q 0,q 1),(1 : ℂ)) ∈ Q_C.modDom 0 i
      ∃ A_Q : H1SlitProjectiveCalibrationAtlasV1 (α := Fin n) (fun _ : MPt => Q_C)
          (fun _ => (0 : MPt)) keep,
        IsIndependentOperatorObjectV2 Λ Q_C ∧ h4HasOrder0SymbolLaw Q_C ∧
        h4IsDarbouxCalibratedAffine C_Q ∧ Q_C.e0 = C.e0 ∧ Q_C.beta0 = C.beta0 ∧
        (∀ i, A_Q.index i = i ∧ A_Q.X i = univ ∧ A_Q.V i = {q | keep 0 i q}) ∧
        (∀ i s, A_Q.standard i s = id) ∧
        (∀ i s q, (A_Q.line i).frame.line (s,q) = LinearEquiv.refl ℂ ℂ) ∧
        (∀ s, A_Q.flat s ((false,false),false) f1CalibratedConePt = Q_C.coneFrame 0) ∧
        (∀ a : Fin n, Q_C.UOp a = {q ∈ f1ConicSector | f1PhaseToContact q ∈ Q_C.UY a}) ∧
        (∀ a b : Fin n, Q_C.OOp a b = {q ∈ f1ConicSector | f1PhaseToContact q ∈ Q_C.OY a b}) ∧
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
        IsCalibratedAffineComparison C C_Q h_to ∧ IsCalibratedAffineComparison C_Q C h_from ∧
        CalibratedAffineComparisonGermEq C C (h4CompAffHom C_Q h_to h_from) (idCalibratedAffineHom C) ∧
        CalibratedAffineComparisonGermEq C_Q C_Q (h4CompAffHom C h_from h_to) (idCalibratedAffineHom C_Q) ∧
        ∀ (O : IndependentOperatorTuple ι) (α : Type) (x : MPt → MPt)
          (R_old : H1LocalSlitProjectiveCalibrationV1 (α := α) (fun _ : MPt => O) x),
          opToCalibratedAffine O = C → IsIndependentOperatorObjectV2 Λ O → x 0 = 0 →
          (∀ a, 0 ∈ R_old.X a →
            ∃ (q₀ : ℂ × ℂ) (V : Set H3ModQ) (rZ rTheta : ℝ) (phase : F1PhasePt → F1PhasePt)
              (straight : F1ZSym → F1ZSym) (inv : OpModSec → OpModSec),
              R_old.V a ⊆ V ∧
              H1ChosenStraighteningV1 O 0 (R_old.index a) q₀ V rZ rTheta phase straight
                (R_old.standard a 0) inv) →
          (∀ a b (q : ℂ × ℂ), ∃ c, 0 ∈ R_old.X c ∧
            let τ := O.modPatch (R_old.index c)
            (a ≠ τ.1 → q.1 ≠ 0) ∧ (b ≠ τ.2 → q.2 ≠ 0) ∧
            let w := p1p1Coord (a,b) τ q
            (![w.1,w.2] : H3ModQ) ∈ R_old.V c) →
          R_old.flat 0 ((false,false),false) f1CalibratedConePt = O.coneFrame 0 →
          ∃ Froot : Finset α,
            let A_old := h1LocalSlitFiniteRestrictionV1 R_old Froot
            h4FixedRootChartSelectedPhysicalCounitV1 Λ O Q_C 1 (fun _ => 1) id id h_to h_from
              x (fun _ => 0) A_old A_Q

end ProjectiveTwistorEinsteinGerms.Cards

end
