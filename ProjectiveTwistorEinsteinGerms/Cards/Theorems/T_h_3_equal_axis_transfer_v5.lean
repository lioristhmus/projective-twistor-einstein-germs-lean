module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_chosen_straightening_operator_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_intrinsic_gr0_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4_op_equivalence_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Set
open scoped BigOperators

/-- Two actual operator coordinates on the same sky give an invertible
comparison on every smaller angular cone. The forward generator is normalized
to one. Neither a module map nor matching standardizations are inputs. -/
def T_h_3_equal_axis_transfer_v5 : Prop :=
  ∀ {Vs Vt : Set H3ModQ} {rs rθs rt rθt : ℝ}
    {phiS phiT : F1PhasePt → F1PhasePt} {stS stT : F1ZSym → F1ZSym}
    (S : H1ChosenStraighteningPhaseInverseV1 Vs rs rθs phiS)
    (T : H1ChosenStraighteningPhaseInverseV1 Vt rt rθt phiT)
    (s : H1ChosenStraighteningOperatorInverseV1 S stS)
    (t : H1ChosenStraighteningOperatorInverseV1 T stT)
    (q0 : H3ModQ),
    IsOpen Vs → IsOpen Vt → q0 ∈ Vt ∩ Vs →
    0 < rs → 0 < rθs → 0 < rt → 0 < rθt →
    AnalyticOnNhd ℂ phiS (h3Tube Vs rs rθs) →
    AnalyticOnNhd ℂ phiT (h3Tube Vt rt rθt) →
    h1ChosenStraighteningLiouvilleV1 phiS (h3Tube Vs rs rθs) →
    h1ChosenStraighteningLiouvilleV1 phiT (h3Tube Vt rt rθt) →
    (∀ p ∈ h3Tube Vs rs rθs, ∀ c : ℂ, c ≠ 0 →
      phiS (p.1,c • p.2) = ((phiS p).1,c • (phiS p).2)) →
    (∀ p ∈ h3Tube Vt rt rθt, ∀ c : ℂ, c ≠ 0 →
      phiT (p.1,c • p.2) = ((phiT p).1,c • (phiT p).2)) →
    (∀ q ∈ Vt ∩ Vs, ∃ (y : P9Pt) (u v : ℂ), u ≠ 0 ∧ v ≠ 0 ∧
      phiS (h1ChosenStraighteningAxisV1 q 1) = f1ContactToPhase y u ∧
      phiT (h1ChosenStraighteningAxisV1 q 1) = f1ContactToPhase y v) →
    let Φ := fun z => S.inv (phiT z)
    let ΦInv := fun z => T.inv (phiS z)
    let ψ := fun P => stT (s.inv P)
    let ψInv := fun P => stS (t.inv P)
    ∃ (V : Set H3ModQ) (e : ℝ) (τ σ : OpModSec → OpModSec),
      IsOpen V ∧ q0 ∈ V ∧ V ⊆ Vt ∩ Vs ∧ 0 < e ∧
      e ≤ rs ∧ e ≤ rθs ∧ e ≤ rt ∧ e ≤ rθt ∧
      (∀ pt ∈ h1SymbolCone V, opModPrincipal 0 (τ opModGen0) pt.1 pt.2 = 1) ∧
      ∀ W, IsOpen W → W ⊆ V →
        (∀ d v, opModIsAnalytic d (h1SymbolCone W) v →
          opModEqOn (h1SymbolCone W) (σ (τ v)) v ∧ opModEqOn (h1SymbolCone W) (τ (σ v)) v) ∧
        ∀ q ∈ W, ∀ r : ℝ, 0 < r → r ≤ e → ∃ δ > 0,
          let B := Metric.ball q δ
          δ ≤ r ∧ B ⊆ W ∧
          MapsTo Φ (h3Tube B δ δ) (h3Tube W r r) ∧
          MapsTo ΦInv (h3Tube B δ δ) (h3Tube W r r) ∧
          h4IsOpModSemiOn (h3Tube W r r) (h1SymbolCone W) (h1SymbolCone B)
            h4GermStdModAct h4GermStdModAct ψ τ ∧
          h4IsOpModSemiOn (h3Tube W r r) (h1SymbolCone W) (h1SymbolCone B)
            h4GermStdModAct h4GermStdModAct ψInv σ

end ProjectiveTwistorEinsteinGerms.Cards

end
