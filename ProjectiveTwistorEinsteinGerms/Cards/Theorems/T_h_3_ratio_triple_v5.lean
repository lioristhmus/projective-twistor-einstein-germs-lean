module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_chosen_straightening_phase_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_intrinsic_gr0_v1

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Set

/-- H.3, lines 4649 and 4678–4695. On a common initial-fibre triple, suppose
that each actual transition in the chosen standardizations is a scalar
multiple of the selected transition. If the selected composite and direct
transition have the same nonzero generator symbol at one point, the three
scalars satisfy ordinary multiplicative descent. -/
def T_h_3_ratio_triple_v5 : Prop :=
  ∀ {ι : Type} {O : IndependentOperatorTuple ι} {x : MPt} {i j k : ι}
    {pi pj pk : ℂ × ℂ} {Bi Bj Bk : Set H3ModQ} {zi ti zj tj zk tk : ℝ}
    {φi φj φk : F1PhasePt → F1PhasePt} {Li Lj Lk : F1ZSym → F1ZSym}
    {Fi Gi Fj Gj Fk Gk : OpModSec → OpModSec}
    (Vi Vj Vk : Set H3ModQ) (τij τjk τik : OpModSec → OpModSec)
    (cij cjk cik : ℂ) (q : H3ModQ),
    f1IsStructuredQuantization O.UOp O.OOp O.O3Op O.O4Op O.phiOp O.COp
      (opClassicalSymbolMap O.phiY O.cY) →
    OpIsLocallyStandardModuleAtV2 O x →
    H1ChosenStraighteningV1 O x i pi Bi zi ti φi Li Fi Gi →
    H1ChosenStraighteningV1 O x j pj Bj zj tj φj Lj Fj Gj →
    H1ChosenStraighteningV1 O x k pk Bk zk tk φk Lk Fk Gk →
    IsOpen Vi → Vi ⊆ Bi → IsOpen Vj → Vj ⊆ Bj → IsOpen Vk → Vk ⊆ Bk →
    let Wi := h1SymbolCone Vi
    let Wj := h1SymbolCone Vj
    let Wk := h1SymbolCone Vk
    OpModOvPair O x i j Wj Wi → OpModOvPair O x j k Wk Wj → OpModOvPair O x i k Wk Wi →
    Wi ⊆ opModDom3 O x i j k →
    (∀ d v, opModIsAnalytic d Wj v →
      opModEqOn Wi (Fi (O.tauMod x i j (Gj v))) (opModSmul cij (τij v))) →
    (∀ d v, opModIsAnalytic d Wk v →
      opModEqOn Wj (Fj (O.tauMod x j k (Gk v))) (opModSmul cjk (τjk v))) →
    (∀ d v, opModIsAnalytic d Wk v →
      opModEqOn Wi (Fi (O.tauMod x i k (Gk v))) (opModSmul cik (τik v))) →
    opModIsAnalytic 0 Wj (τjk opModGen0) →
    q ∈ Vi →
    opModPrincipal 0 (τij (τjk opModGen0)) (q 0, q 1) 1 =
      opModPrincipal 0 (τik opModGen0) (q 0, q 1) 1 →
    opModPrincipal 0 (τik opModGen0) (q 0, q 1) 1 ≠ 0 →
    cij * cjk = cik

end ProjectiveTwistorEinsteinGerms.Cards
end
