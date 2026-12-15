module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_3_origin_action_v6
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_3_physical_fibre_windows_v5

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Set

/-- Identification at the marked fibre. The scalar multiplies the
coordinate of the actual simple read by the chosen straightening.
The tests cover every smaller cone and every compatible physical symbol. -/
def H3OriginRecoveryV6 {D ι : Type}
    (O : D → IndependentOperatorTuple ι) (p : D × MPt) (i : ι)
    (a : H3JointVertexV5 (D × MPt)) (A : H3FibreWindowV5) (c : ℂ) : Prop :=
  let Y := O p.1
  let F := fun v => opModSmul c (A.read v)
  let G := fun v => opModSmul c⁻¹ (A.back v)
  (∀ pt ∈ h1SymbolCone A.V, ∃ e : H1RootGermV1 Y p.2 i pt ≃ ℂ,
    ∀ v : H1RootGermRepV1 Y p.2 i pt,
      e (Quot.mk _ v) = opModPrincipal 0 (F v.rep.val) pt.1 pt.2) ∧
  ∀ V : Set H3ModQ, IsOpen V → V ⊆ A.V →
    let W := h1SymbolCone V
    (∀ d v, opModIsAnalytic d W v →
      opModIsAnalytic d W (F v) ∧ opModIsAnalytic d W (G v) ∧
      opModEqOn W (G (F v)) v ∧ opModEqOn W (F (G v)) v) ∧
    ∀ (X : Set F1PhasePt) (z t : ℝ),
      IsOpen X → f1IsConic X → X ⊆ Y.UOp i →
      0 < z → z ≤ A.r → 0 < t → t ≤ A.r → MapsTo (a.f p) (h3Tube V z t) X →
      OpModDomLiftsInto Y p.2 i X W ∧
      h4IsOpModSemiOn X W W (Y.modAct p.2 i) (h3OriginActionV6 a p) id F ∧
      h4IsOpModSemiOn X W W (h3OriginActionV6 a p) (Y.modAct p.2 i) id G

/-- Two descent squares for the very same transition and the same
two scalars as on the marked fibre. Both sides act on sections of all orders. -/
def H3OriginDescentSquaresV6 {ι : Type}
    (Y : IndependentOperatorTuple ι) (x : MPt) (i j : ι) (A B : H3FibreWindowV5)
    (c b : ℂ) (Q : OpModSec → OpModSec) (X V : Set H3ModQ) : Prop :=
  ∀ d v, opModIsAnalytic d (h1SymbolCone V) v →
    opModEqOn (h1SymbolCone X)
      (opModSmul c (A.read (Y.tauMod x i j v))) (Q (opModSmul b (B.read v))) ∧
    opModEqOn (h1SymbolCone X)
      (opModSmul c⁻¹ (A.back (Q v))) (Y.tauMod x i j (opModSmul b⁻¹ (B.back v)))

end ProjectiveTwistorEinsteinGerms.Cards
end
