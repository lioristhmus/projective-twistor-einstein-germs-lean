module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4_op_equivalence_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_intrinsic_gr0_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_g_5_physical_op_lifts_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open Set
open scoped Matrix

/-- H.3 on a standard overlap at any parameter. The forward maps start on
the outer k window. The reverse map of the direct edge returns to a smaller
connected k window, and its right inverse identity holds on the inner i
window. Agreement at a single nonzero marked root fixes every analytic
section there. On three edges the algebra associator and the three separate
generator values suffice for the exact module descent identity. -/
def T_h_3_local_family_triple_v5 : Prop :=
  ∀ (Vi₀ Vi Vk₀ Vk : Set H3ModQ) (zi ti zk₀ tk₀ zk tk : ℝ)
    (Φik Φki : F1PhasePt → F1PhasePt) (ψik ψki : F1ZSym → F1ZSym)
    (τik τki : OpModSec → OpModSec) (q : H3ModQ) (Jik : H3ModQ → ℂ),
    let Ui := h3Tube Vi zi ti
    let Uk₀ := h3Tube Vk₀ zk₀ tk₀
    let Uk := h3Tube Vk zk tk
    let Wi₀ := h1SymbolCone Vi₀
    let Wi := h1SymbolCone Vi
    let Wk₀ := h1SymbolCone Vk₀
    let Wk := h1SymbolCone Vk
    IsOpen Vi₀ → Vi₀ ⊆ Vi → IsOpen Vi → IsOpen Vk₀ → IsPreconnected Vk₀ →
    Vk₀.Nonempty → Vk₀ ⊆ Vk → IsOpen Vk →
    0 < zi → 0 < ti → 0 < zk₀ → 0 < tk₀ → zk₀ ≤ zk → tk₀ ≤ tk →
    MapsTo Φik Ui Uk → MapsTo Φki Uk₀ Ui →
    f1IsSheafLocalOpMap Uk Ui ψik Φik → f1IsSheafLocalOpMap Ui Uk₀ ψki Φki →
    (∀ m P, f1ZIsAnalytic m Uk P → f1ZEqOn Uk₀ (ψki (ψik P)) P) →
    h4IsOpModSemiOn Uk Wk Wi h4GermStdModAct h4GermStdModAct ψik τik →
    h4IsOpModSemiOn Ui Wi Wk₀ h4GermStdModAct h4GermStdModAct ψki τki →
    (∀ d u v, opModIsAnalytic d Wk₀ u → opModIsAnalytic d Wk₀ v →
      opModEqOn Wk₀ u v → opModEqOn Wi₀ (τik u) (τik v)) →
    (∀ d w, opModIsAnalytic d Wi w → opModEqOn Wi₀ (τik (τki w)) w) →
    q ∈ Vi₀ → Jik q ≠ 0 → opModPrincipal 0 (τik opModGen0) (q 0, q 1) 1 = Jik q →
    (∀ F : OpModSec → OpModSec,
      h4IsOpModSemiOn Uk Wk Wi h4GermStdModAct h4GermStdModAct ψik F →
      opModPrincipal 0 (F opModGen0) (q 0, q 1) 1 = Jik q →
      ∀ d v, opModIsAnalytic d Wk v → opModEqOn Wi₀ (F v) (τik v)) ∧
    (∀ (Vj : Set H3ModQ) (zj tj : ℝ) (Φij Φjk : F1PhasePt → F1PhasePt)
      (ψij ψjk : F1ZSym → F1ZSym) (τij τjk : OpModSec → OpModSec)
      (C : F1ZSym) (χij : H3ModQ → H3ModQ) (lam : ℂ) (Jij Jjk : H3ModQ → ℂ),
      let Uj := h3Tube Vj zj tj
      let Wj := h1SymbolCone Vj
      IsOpen Vj → 0 < zj → 0 < tj →
      MapsTo Φij Ui Uj → MapsTo Φjk Uj Uk →
      f1IsSheafLocalOpMap Uj Ui ψij Φij → f1IsSheafLocalOpMap Uk Uj ψjk Φjk →
      g5IsNormalizedUnitary Ui C →
      (∀ m P, f1ZIsAnalytic m Uk P →
        f1ZEqOn Ui (ψij (ψjk P)) (g5Ad C m (ψik P))) →
      h4IsOpModSemiOn Uj Wj Wi h4GermStdModAct h4GermStdModAct ψij τij →
      h4IsOpModSemiOn Uk Wk Wj h4GermStdModAct h4GermStdModAct ψjk τjk →
      Φij (![0, q 0, q 1], ![1, 0, 0]) =
        (![0, χij q 0, χij q 1], ![lam, 0, 0]) →
      opModPrincipal 0 (τij opModGen0) (q 0, q 1) 1 = Jij q →
      opModPrincipal 0 (τjk opModGen0) (χij q 0, χij q 1) lam = Jjk (χij q) →
      Jik q = Jij q * Jjk (χij q) →
      opModPrincipal 0 (τij (τjk opModGen0)) (q 0, q 1) 1 = Jik q ∧
      ∀ d v, opModIsAnalytic d Wk v →
        opModEqOn Wi₀ (τij (τjk v)) (h4GermStdModAct C (τik v)))

end ProjectiveTwistorEinsteinGerms.Cards

end
