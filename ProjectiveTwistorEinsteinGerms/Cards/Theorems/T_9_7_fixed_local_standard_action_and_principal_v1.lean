module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4_op_equivalence_v1

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

def T_9_7_fixed_local_standard_action_and_principal_v1 : Prop :=
  -- (1) h4GermStdModAct module-action laws
  (∀ (V : Set H3ModQ) (rZ rTh : ℝ) (W : Set ((ℂ × ℂ) × ℂ)),
    IsOpen V → 0 < rZ → 0 < rTh →
    IsOpen W → (∀ pt ∈ W, pt.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (pt.1, c * pt.2) ∈ W) →
    (∀ pt ∈ W, pt.2 ≠ 0 ∧ (![pt.1.1, pt.1.2] : H3ModQ) ∈ V) →
    let U := h3Tube V rZ rTh
    (∀ m d P1 P2 m1 m2, f1ZIsAnalytic m U P1 → f1ZIsAnalytic m U P2 →
      opModIsAnalytic d W m1 → opModIsAnalytic d W m2 → f1ZEqOn U P1 P2 → opModEqOn W m1 m2 →
      opModEqOn W (h4GermStdModAct P1 m1) (h4GermStdModAct P2 m2)) ∧
    (∀ m d P v, f1ZIsAnalytic m U P → opModIsAnalytic d W v →
      opModIsAnalytic (m + d) W (h4GermStdModAct P v)) ∧
    (∀ d v, opModIsAnalytic d W v → opModEqOn W (h4GermStdModAct f1ZOne v) v) ∧
    (∀ m1 m2 d P Q v, f1ZIsAnalytic m1 U P → f1ZIsAnalytic m2 U Q → opModIsAnalytic d W v →
      opModEqOn W (h4GermStdModAct (f1ZProd m1 m2 P Q) v)
        (h4GermStdModAct P (h4GermStdModAct Q v))) ∧
    (∀ m d P1 P2 v, f1ZIsAnalytic m U P1 → f1ZIsAnalytic m U P2 → opModIsAnalytic d W v →
      opModEqOn W (h4GermStdModAct (f1ZAdd P1 P2) v)
        (opModAdd (h4GermStdModAct P1 v) (h4GermStdModAct P2 v))) ∧
    (∀ m d (c : ℂ) P v, f1ZIsAnalytic m U P → opModIsAnalytic d W v →
      opModEqOn W (h4GermStdModAct (f1ZSmul c P) v) (opModSmul c (h4GermStdModAct P v))) ∧
    (∀ m d P m1 m2, f1ZIsAnalytic m U P → opModIsAnalytic d W m1 → opModIsAnalytic d W m2 →
      opModEqOn W (h4GermStdModAct P (opModAdd m1 m2))
        (opModAdd (h4GermStdModAct P m1) (h4GermStdModAct P m2))) ∧
    (∀ m d (c : ℂ) P v, f1ZIsAnalytic m U P → opModIsAnalytic d W v →
      opModEqOn W (h4GermStdModAct P (opModSmul c v)) (opModSmul c (h4GermStdModAct P v)))) ∧
  -- (2) Order-0 principal symbol of h4GermStdModAct
  (∀ (V : Set H3ModQ) (rZ rTh : ℝ) (W : Set ((ℂ × ℂ) × ℂ)) (P : F1ZSym) (v : OpModSec),
    IsOpen V → 0 < rZ → 0 < rTh →
    IsOpen W → (∀ pt ∈ W, pt.2 ≠ 0 ∧ (![pt.1.1, pt.1.2] : H3ModQ) ∈ V) →
    f1ZIsAnalytic 0 (h3Tube V rZ rTh) P → opModIsAnalytic 0 W v →
    ∀ pt ∈ W,
      opModPrincipal 0 (h4GermStdModAct P v) pt.1 pt.2 =
        f1Principal 0 P (![0, pt.1.1, pt.1.2], ![1, 0, 0]) * opModPrincipal 0 v pt.1 pt.2)

end ProjectiveTwistorEinsteinGerms.Cards

end
