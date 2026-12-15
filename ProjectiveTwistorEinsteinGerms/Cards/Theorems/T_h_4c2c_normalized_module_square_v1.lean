module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4_op_equivalence_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields
open scoped Topology Matrix

/-- On a common standardized test pair, the same unit which conjugates the
operator square transports the module square with the specified framing at
its root. The four module maps are retained in the resulting comparison. -/
def T_h_4c2c_normalized_module_square_v1 : Prop :=
  ∀ (Vs Vt : Set H3ModQ) (rZ rTheta : ℝ) (Ut : Set F1PhasePt)
    (ψA ψB : F1ZSym → F1ZSym) (P : F1ZSym)
    (FA FB Ms Mt BInv : OpModSec → OpModSec) (root : (ℂ × ℂ) × ℂ),
    IsOpen Vs → IsPreconnected Vs → Vs.Nonempty → IsOpen Vt → 0 < rZ → 0 < rTheta →
    IsOpen Ut → f1IsConic Ut →
    let Us := h3Tube Vs rZ rTheta
    let Ws : Set ((ℂ × ℂ) × ℂ) := {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ Vs ∧ pt.2 ≠ 0}
    let Wt : Set ((ℂ × ℂ) × ℂ) := {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ Vt ∧ pt.2 ≠ 0}
    let A := fun v => Mt (FA v)
    let B := fun v => FB (Ms v)
    (∀ pt ∈ Wt, ((![0, pt.1.1, pt.1.2], ![pt.2, 0, 0]) : F1PhasePt) ∈ Ut) →
    f1ZIsAnalytic 0 Ut P → f1FirstUnitClass Ut P →
    f1ZEqOn Ut (f1ZProd 0 0 (f1ZAdjoint 0 P) P) f1ZOne →
    (∀ m Q, f1ZIsAnalytic m Us Q → f1ZIsAnalytic m Ut (ψA Q) ∧
      f1ZIsAnalytic m Ut (ψB Q) ∧ f1ZEqOn Ut (ψB Q)
        (f1ZProd m 0 (f1ZProd 0 m P (ψA Q)) (f1ZAdjoint 0 P))) →
    h4IsOpModSemiOn Us Ws Wt h4GermStdModAct h4GermStdModAct ψA A →
    h4IsOpModSemiOn Us Ws Wt h4GermStdModAct h4GermStdModAct ψB B →
    (∀ d v, opModIsAnalytic d Ws v → opModEqOn Ws (BInv (B v)) v) →
    (∀ d w, opModIsAnalytic d Wt w →
      opModIsAnalytic d Ws (BInv w) ∧ opModEqOn Wt (B (BInv w)) w) →
    (∀ d u v, opModIsAnalytic d Wt u → opModIsAnalytic d Wt v →
      opModEqOn Wt u v → opModEqOn Ws (BInv u) (BInv v)) →
    (∀ d (c : ℂ) v, opModIsAnalytic d Wt v →
      opModEqOn Ws (BInv (opModSmul c v)) (opModSmul c (BInv v))) →
    root ∈ Wt → opModPrincipal 0 (B opModGen0) root.1 root.2 ≠ 0 →
    opModPrincipal 0 (A opModGen0) root.1 root.2 = opModPrincipal 0 (B opModGen0) root.1 root.2 →
    ∀ d v, opModIsAnalytic d Ws v → opModEqOn Wt (B v) (h4GermStdModAct P (A v))

end ProjectiveTwistorEinsteinGerms.Cards

end
