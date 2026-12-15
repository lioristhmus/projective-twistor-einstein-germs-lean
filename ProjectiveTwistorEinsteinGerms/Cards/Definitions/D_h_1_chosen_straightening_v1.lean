module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_operator_domain_v2

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology BigOperators Matrix Classical Nat

/-- The complete forward straightening of H.1 V2 with its maps held fixed. -/
def H1ChosenStraighteningV1 {ι : Type} (O : IndependentOperatorTuple ι)
    (x : MPt) (i : ι) (q0 : ℂ × ℂ) (V : Set H3ModQ) (rZ rTheta : ℝ)
    (phi_st : F1PhasePt → F1PhasePt) (straight : F1ZSym → F1ZSym)
    (iso isoInv : OpModSec → OpModSec) : Prop :=
  IsOpen V ∧ IsPreconnected V ∧ (![q0.1, q0.2] : H3ModQ) ∈ V ∧
  0 < rZ ∧ 0 < rTheta ∧
  (∀ q ∈ V, ∀ t : ℂ, t ≠ 0 → ((q 0, q 1), t) ∈ O.modDom x i) ∧
  AnalyticOnNhd ℂ phi_st (h3Tube V rZ rTheta) ∧
  Set.MapsTo phi_st (h3Tube V rZ rTheta) (O.UOp i) ∧
  (∀ q ∈ h3Tube V rZ rTheta, ∀ c : ℂ, c ≠ 0 →
    phi_st (q.1, c • q.2) = ((phi_st q).1, c • (phi_st q).2)) ∧
  (∀ q ∈ h3Tube V rZ rTheta, ∀ v : F1PhasePt,
    ∑ a : Fin 3, (phi_st q).2 a * (fderiv ℂ phi_st q v).1 a =
      ∑ a : Fin 3, q.2 a * v.1 a) ∧
  (∀ q ∈ h3Tube V rZ rTheta ∩ h3Lambda0Set,
    let q2 : ℂ × ℂ := (h3BaseQ q 0, h3BaseQ q 1)
    ∃ t' : ℂ, t' ≠ 0 ∧
      phi_st q = f1ContactToPhase
        (atlasCoord O.phiY (O.Q x (O.modPatch i).1 (O.modPatch i).2 q2) i) t') ∧
  f1IsSheafLocalOpMap (O.UOp i) (h3Tube V rZ rTheta) straight phi_st ∧
  (∀ (V' : Set H3ModQ), IsOpen V' → V' ⊆ V →
    let W' : Set ((ℂ × ℂ) × ℂ) := {pt ∈ O.modDom x i | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V'}
    (∀ d m1 m2, opModIsAnalytic d W' m1 → opModIsAnalytic d W' m2 →
      opModEqOn W' m1 m2 →
      opModEqOn W' (iso m1) (iso m2) ∧ opModEqOn W' (isoInv m1) (isoInv m2)) ∧
    (∀ d m1 m2, opModIsAnalytic d W' m1 → opModIsAnalytic d W' m2 →
      opModEqOn W' (iso (opModAdd m1 m2)) (opModAdd (iso m1) (iso m2)) ∧
      opModEqOn W' (isoInv (opModAdd m1 m2)) (opModAdd (isoInv m1) (isoInv m2))) ∧
    (∀ d (c : ℂ) v, opModIsAnalytic d W' v →
      opModEqOn W' (iso (opModSmul c v)) (opModSmul c (iso v)) ∧
      opModEqOn W' (isoInv (opModSmul c v)) (opModSmul c (isoInv v))) ∧
    (∀ d v, opModIsAnalytic d W' v →
      opModIsAnalytic d W' (iso v) ∧ opModIsAnalytic d W' (isoInv v)) ∧
    (∀ d v, opModIsAnalytic d W' v →
      opModEqOn W' (isoInv (iso v)) v ∧ opModEqOn W' (iso (isoInv v)) v) ∧
    (∀ (U' : Set F1PhasePt) (rZ' rTheta' : ℝ),
      0 < rZ' → rZ' ≤ rZ → 0 < rTheta' → rTheta' ≤ rTheta →
      IsOpen U' → f1IsConic U' → U' ⊆ O.UOp i →
      Set.MapsTo phi_st (h3Tube V' rZ' rTheta') U' →
      ∀ (m d : ℤ) P v, f1ZIsAnalytic m U' P → opModIsAnalytic d W' v →
        opModEqOn W' (iso (O.modAct x i P v))
          (opStdModAct m d (straight P) (iso v))))

end ProjectiveTwistorEinsteinGerms.Cards

end
