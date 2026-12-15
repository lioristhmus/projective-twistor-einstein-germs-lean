module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_chosen_straightening_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_intrinsic_gr0_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Set

/-- H.4, principal comparison on one sky. Suppose that the given module
admits identity module straightening on each relatively compact connected
angular window in chart i. Any one chosen straightening then acts on degree
zero by a single nonzero constant on its entire window, with the reciprocal
for its inverse. This holds for representatives on every open subwindow. -/
def T_h_4_chosen_principal_coefficient_v6 : Prop :=
  ∀ {ι : Type} {O : IndependentOperatorTuple ι} {x : MPt}
    (_hUOp : ∀ j, O.UOp j ⊆ f1ConicSector)
    (_hStd : OpIsLocallyStandardModuleAtV2 O x) (i : ι),
    (∀ (q : ℂ × ℂ) (V : Set H3ModQ),
      IsOpen V → IsPreconnected V → (![q.1, q.2] : H3ModQ) ∈ V →
      IsCompact (closure V) →
      (∀ z ∈ closure V, ((z 0, z 1), (1 : ℂ)) ∈ O.modDom x i) →
      ∃ r θ φ st, H1ChosenStraighteningV1 O x i q V r θ φ st id id) →
    ∀ (q₀ : ℂ × ℂ) (W : Set H3ModQ) (s t : ℝ)
      (Φ : F1PhasePt → F1PhasePt) (op : F1ZSym → F1ZSym)
      (D Dinv : OpModSec → OpModSec),
      H1ChosenStraighteningV1 O x i q₀ W s t Φ op D Dinv →
      ∃ d : ℂ, d ≠ 0 ∧ ∀ S : Set H3ModQ, IsOpen S → S ⊆ W →
        ∀ v, opModIsAnalytic 0 (h1SymbolCone S) v → ∀ p ∈ h1SymbolCone S,
          opModPrincipal 0 (D v) p.1 p.2 = d * opModPrincipal 0 v p.1 p.2 ∧
          opModPrincipal 0 (Dinv v) p.1 p.2 = d⁻¹ * opModPrincipal 0 v p.1 p.2

end ProjectiveTwistorEinsteinGerms.Cards

end
