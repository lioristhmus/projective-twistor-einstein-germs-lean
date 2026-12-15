module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_old_module_overlap_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_chosen_straightening_operator_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4_op_equivalence_v1

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology Matrix

/-- H.1, H.4 and J.6. In two actual standardizations of one generated
object, read the old module transition in the signed frames. Keep an
arbitrarily small matched pair of open angular windows. For any source
radii every angle has a smaller target tube mapping into that source.
On all such tubes the actual map is semilinear for the actual composite
quantization. The inverse uses a local inverse of the old descent map.
All comparisons are in one fibre, on arbitrary analytic sections. -/
def T_9_12_generated_module_pair_v1 : Prop :=
  ∀ {ι : Type} {Λ : ℂ} (O : IndependentOperatorTuple ι) (i j : ι)
    (w z : ℂ × ℂ) (Vi Vj : Set H3ModQ) (ai bi aj bj : ℝ)
    (φi φj : F1PhasePt → F1PhasePt) (Ai Aj : F1ZSym → F1ZSym)
    (Fi Gi Fj Gj : OpModSec → OpModSec)
    (Ki : H1ChosenStraighteningPhaseInverseV1 Vi ai bi φi)
    (Kj : H1ChosenStraighteningPhaseInverseV1 Vj aj bj φj)
    (J : H1ChosenStraighteningOperatorInverseV1 Kj Aj) (hi hj : H3ModQ → ℂ),
    let σ := O.modPatch i
    let τ := O.modPatch j
    let q₀ : H3ModQ := ![w.1,w.2]
    let χ := h912OldAngleV1 σ τ
    let f := f1ContactSymplect (O.phiY i j) (O.cY i j)
    let Φ := fun x => Kj.inv (f (φi x))
    let ψ := fun P => Ai (O.phiOp i j (J.inv P))
    let B := fun v => Fi (O.tauMod 0 i j (Gj v))
    let m := fun q : H3ModQ => h4P1RootTrans σ τ (q 0,q 1) * hj (χ q) / hi q
    let coeff := fun (V : Set H3ModQ) (G : OpModSec → OpModSec) (h : H3ModQ → ℂ) =>
      (∀ q ∈ V, h q ≠ 0) ∧
      ∀ Z, IsOpen Z → Z ⊆ V → ∀ v, opModIsAnalytic 0 (h1SymbolCone Z) v →
        ∀ pt ∈ h1SymbolCone Z, opModPrincipal 0 (G v) pt.1 pt.2 =
          h ![pt.1.1,pt.1.2] * opModPrincipal 0 v pt.1 pt.2
    IsIndependentOperatorObjectV2 Λ O →
    P1P1Same σ.1 σ.2 w τ.1 τ.2 z →
    H1ChosenStraighteningV1 O 0 i w Vi ai bi φi Ai Fi Gi →
    H1ChosenStraighteningV1 O 0 j z Vj aj bj φj Aj Fj Gj →
    coeff Vi Gi hi → coeff Vj Gj hj →
    (∀ X Y, OpModOvPair O 0 i j X Y → ∀ v, opModIsAnalytic 0 X v → ∀ pt ∈ Y,
      opModPrincipal 0 (O.tauMod 0 i j v) pt.1 pt.2 =
        h4P1RootTrans σ τ pt.1 * opModPrincipal 0 v (p1p1Coord σ τ pt.1) pt.2) →
    χ q₀ = ![z.1,z.2] ∧
    ∃ R : OpModSec → OpModSec,
      let BInv := fun v => Fj (R (Gi v))
      ∀ Y₀ ∈ 𝓝 q₀, ∀ X₀ ∈ 𝓝 (χ q₀),
      ∃ (Y : Set H3ModQ) (u v : ℝ),
        let X := χ '' Y
        let WY := h1SymbolCone Y
        let WX := h1SymbolCone X
        IsOpen Y ∧ IsPreconnected Y ∧ q₀ ∈ Y ∧ Y ⊆ Y₀ ∧ Y ⊆ Vi ∧
        IsOpen X ∧ IsPreconnected X ∧ χ q₀ ∈ X ∧ X ⊆ X₀ ∧ X ⊆ Vj ∧
        OpModOvPair O 0 i j WX WY ∧ OpModOvPair O 0 j i WY WX ∧
        0 < u ∧ u ≤ ai ∧ 0 < v ∧ v ≤ bi ∧
        MapsTo φi (h3Tube Y u v) (O.OOp i j) ∧
        MapsTo (fun x => f (φi x)) (h3Tube Y u v) Kj.U ∧
        (∀ q ∈ Y, m q ≠ 0 ∧ ∀ t : ℂ, t ≠ 0 →
          opModPrincipal 0 (B opModGen0) (q 0,q 1) t = m q) ∧
        (∀ d w, opModIsAnalytic d WY w →
          opModIsAnalytic d WX (R w) ∧ opModEqOn WY (O.tauMod 0 i j (R w)) w ∧
          opModIsAnalytic d WX (BInv w) ∧ opModEqOn WY (B (BInv w)) w) ∧
        (∀ d w, opModIsAnalytic d WX w →
          opModIsAnalytic d WY (B w) ∧ opModEqOn WX (BInv (B w)) w) ∧
        ∀ s r : ℝ, 0 < s → s ≤ aj → 0 < r → r ≤ bj →
          (∀ q ∈ Y, ∃ (Z : Set H3ModQ) (a b : ℝ),
            IsOpen Z ∧ q ∈ Z ∧ Z ⊆ Y ∧ 0 < a ∧ a ≤ u ∧ 0 < b ∧ b ≤ v ∧
            MapsTo Φ (h3Tube Z a b) (h3Tube X s r)) ∧
          ∀ (Z : Set H3ModQ) (a b : ℝ), IsOpen Z → Z ⊆ Y →
            0 < a → a ≤ u → 0 < b → b ≤ v →
            MapsTo Φ (h3Tube Z a b) (h3Tube X s r) →
            h4IsOpModSemiOn (h3Tube X s r) WX (h1SymbolCone Z)
              h4GermStdModAct h4GermStdModAct ψ B ∧
            ∃ Uj Ui : Set F1PhasePt, OpModDomLiftsInto O 0 j Uj WX ∧
              OpModDomLiftsInto O 0 i Ui (h1SymbolCone Z) ∧
              Ui ⊆ O.OOp i j ∧ MapsTo f Ui Uj ∧ Ui ⊆ Ki.U ∧ Uj ⊆ Kj.U ∧
              Ui = φi '' h3Tube Z a b ∧ Uj = φj '' h3Tube X s r ∧
              f1IsSheafLocalOpMap (h3Tube X s r) (h3Tube Z a b) ψ Φ

end ProjectiveTwistorEinsteinGerms.Cards
end
