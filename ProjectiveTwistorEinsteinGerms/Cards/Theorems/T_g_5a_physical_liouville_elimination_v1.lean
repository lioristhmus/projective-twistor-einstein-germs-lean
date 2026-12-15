module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_f_1_microdiff_algebra_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open scoped BigOperators

/-- If a negative-order difference commutes with the actual three order-zero
coordinate images of a Liouville-preserving phase map, it vanishes on the
same open cone. -/
def T_g_5a_physical_liouville_elimination_v1 : Prop :=
  ∀ (W : Set F1PhasePt) (Φ : F1PhasePt → F1PhasePt)
    (Q : Fin 3 → F1ZSym) (D : F1ZSym),
    IsOpen W → f1IsConic W → f1ZIsAnalytic (-1) W D →
    (∀ a, f1ZIsAnalytic 0 W (Q a)) →
    (∀ (a : Fin 3) q, q ∈ W → f1Principal 0 (Q a) q = (Φ q).1 a) →
    (∀ q ∈ W, ∀ v : F1PhasePt,
      ∑ a : Fin 3, (Φ q).2 a * fderiv ℂ (fun z => (Φ z).1 a) q v =
        ∑ i : Fin 3, q.2 i * v.1 i) →
    (∀ a, f1ZEqOn W (f1ZComm (-1) 0 D (Q a)) f1ZZero) →
    f1ZEqOn W D f1ZZero

end ProjectiveTwistorEinsteinGerms.Cards

end
