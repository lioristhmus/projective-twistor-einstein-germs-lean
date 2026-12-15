module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_old_module_overlap_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_chosen_straightening_operator_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4_op_equivalence_v1
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2b_hom_original_moving_presentations_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_5_finite_analytic_jets_v1

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology Matrix BigOperators

/-- H.4 and J.6. In the given frames of one actual generated overlap,
use its signed principal value at the marked angle as a constant
parameter mark for the moving standard quantizations. On a common
open neighbourhood, the resulting forward and reverse intertwiners
transport analytic families and cancel in all mixed jets. On arbitrarily
small matched cones the original transition and its local inverse agree
in the marked fibre on all analytic sections. In any fibre the same
normalization gives uniqueness, without regularity of the choices. -/
def T_9_12_generated_module_intertwiner_v1 : Prop :=
  ∀ {ι : Type} {Λ : ℂ} (O : IndependentOperatorTuple ι) (i j : ι)
    (w z : ℂ × ℂ) (Vi Vj : Set H3ModQ) (ai bi aj bj : ℝ)
    (φi φj : F1PhasePt → F1PhasePt) (Ai Aj : F1ZSym → F1ZSym)
    (Fi Gi Fj Gj : OpModSec → OpModSec)
    (Ki : H1ChosenStraighteningPhaseInverseV1 Vi ai bi φi)
    (Kj : H1ChosenStraighteningPhaseInverseV1 Vj aj bj φj)
    (J : H1ChosenStraighteningOperatorInverseV1 Kj Aj) (hi hj : H3ModQ → ℂ)
    (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (Ω : Set E) (μ₀ : E) (Vs Vt : Set H3ModQ) (zs hs zt ht : ℝ)
    (Φ ΦInv : E → F1PhasePt → F1PhasePt) (ψ ψInv : E → F1ZSym → F1ZSym),
    let σ := O.modPatch i
    let τ := O.modPatch j
    let q₀ : H3ModQ := ![w.1,w.2]
    let χ := h912OldAngleV1 σ τ
    let f := f1ContactSymplect (O.phiY i j) (O.cY i j)
    let η := h912OldAngleV1 τ σ
    let lam := fun (_ : E) (_ : H3ModQ) => (1 : ℂ)
    let root := fun (_ : E) (q : H3ModQ) => h4P1RootTrans σ τ (q 0,q 1)
    let B := fun v => Fi (O.tauMod 0 i j (Gj v))
    let m := fun q : H3ModQ => h4P1RootTrans σ τ (q 0,q 1) * hj (χ q) / hi q
    let mark := m q₀
    let jets := fun (Δ : Set E) (V : Set H3ModQ) (v w : E → OpModSec) =>
      ∀ (a : ℤ) (n : ℕ) (p : E × H3ModPt), p ∈ Δ ×ˢ h3ConeDom V →
        h5JetEq n p (fun x => v x.1 a (x.2.1 0,x.2.1 1) x.2.2)
          (fun x => w x.1 a (x.2.1 0,x.2.1 1) x.2.2)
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
    IsOpen Ω → μ₀ ∈ Ω →
    IsOpen Vs → IsPreconnected Vs →
    IsOpen Vt → IsPreconnected Vt → q₀ ∈ Vt →
    0 < zs → 0 < hs → 0 < zt → 0 < ht →
    AnalyticOnNhd ℂ (fun p : E × F1PhasePt => Φ p.1 p.2)
      (Ω ×ˢ h3Tube Vt zt ht) →
    AnalyticOnNhd ℂ (fun p : E × F1PhasePt => ΦInv p.1 p.2)
      (Ω ×ˢ h3Tube Vs zs hs) →
    AnalyticOnNhd ℂ (fun p : E × H3ModQ => χ p.2) (Ω ×ˢ Vt) →
    AnalyticOnNhd ℂ (fun p : E × H3ModQ => η p.2) (Ω ×ˢ Vs) →
    AnalyticOnNhd ℂ (fun p : E × H3ModQ => lam p.1 p.2) (Ω ×ˢ Vt) →
    AnalyticOnNhd ℂ (fun p : E × H3ModQ => root p.1 p.2) (Ω ×ˢ Vt) →
    (∀ μ ∈ Ω, ∀ q ∈ Vt,
      χ q ∈ Vs ∧ η (χ q) = q ∧ lam μ q ≠ 0 ∧ root μ q ≠ 0 ∧
      (root μ q) ^ 2 =
        (fderiv ℂ (fun w => χ w 0) q ![1, 0] * fderiv ℂ (fun w => χ w 1) q ![0, 1] -
         fderiv ℂ (fun w => χ w 0) q ![0, 1] * fderiv ℂ (fun w => χ w 1) q ![1, 0])) →
    (∀ μ ∈ Ω,
      Set.MapsTo (Φ μ) (h3Tube Vt zt ht) (h3Tube Vs zs hs) ∧
      (∀ pt ∈ h3Tube Vt zt ht, ΦInv μ (Φ μ pt) = pt) ∧
      (∀ pt ∈ h3Tube Vt zt ht, ∀ c : ℂ, c ≠ 0 →
        Φ μ (pt.1, c • pt.2) = ((Φ μ pt).1, c • (Φ μ pt).2)) ∧
      (∀ pt ∈ h3Tube Vt zt ht, ∀ v : F1PhasePt,
        ∑ a : Fin 3, (Φ μ pt).2 a * (fderiv ℂ (Φ μ) pt v).1 a =
          ∑ a : Fin 3, pt.2 a * v.1 a) ∧
      (∀ q ∈ Vt, ∀ t : ℂ, t ≠ 0 →
        Φ μ (![0, q 0, q 1], ![t, 0, 0]) = (![0, χ q 0, χ q 1], ![lam μ q * t, 0, 0]))) →
    (∀ μ ∈ Ω, f1IsSheafLocalOpMap (h3Tube Vs zs hs) (h3Tube Vt zt ht) (ψ μ) (Φ μ)) →
    (∀ μ ∈ Ω, f1IsSheafLocalOpMap (h3Tube Vt zt ht) (h3Tube Vs zs hs) (ψInv μ) (ΦInv μ)) →
    (∀ μ ∈ Ω, ∀ V1 V2, IsOpen V1 → f1IsConic V1 → V1 ⊆ h3Tube Vs zs hs →
      IsOpen V2 → f1IsConic V2 → V2 ⊆ h3Tube Vt zt ht →
      Set.MapsTo (Φ μ) V2 V1 → Set.MapsTo (ΦInv μ) V1 V2 →
      (∀ m P, f1ZIsAnalytic m V1 P → f1ZEqOn V1 (ψInv μ (ψ μ P)) P) ∧
      (∀ m Q, f1ZIsAnalytic m V2 Q → f1ZEqOn V2 (ψ μ (ψInv μ Q)) Q)) →
    (∀ (Δ : Set E) (V1 V2 : Set F1PhasePt) (m : ℤ) (P : E → F1ZSym),
      IsOpen Δ → Δ ⊆ Ω → IsOpen V1 → f1IsConic V1 → V1 ⊆ h3Tube Vs zs hs →
      IsOpen V2 → f1IsConic V2 → V2 ⊆ h3Tube Vt zt ht →
      (∀ μ ∈ Δ, Set.MapsTo (Φ μ) V2 V1) →
      h2FamilyIsAnalytic m Δ V1 P → h2FamilyIsAnalytic m Δ V2 (fun μ => ψ μ (P μ))) →
    (∀ (Δ : Set E) (V1 V2 : Set F1PhasePt) (m : ℤ) (Q : E → F1ZSym),
      IsOpen Δ → Δ ⊆ Ω → IsOpen V1 → f1IsConic V1 → V1 ⊆ h3Tube Vs zs hs →
      IsOpen V2 → f1IsConic V2 → V2 ⊆ h3Tube Vt zt ht →
      (∀ μ ∈ Δ, Set.MapsTo (ΦInv μ) V1 V2) →
      h2FamilyIsAnalytic m Δ V2 Q → h2FamilyIsAnalytic m Δ V1 (fun μ => ψInv μ (Q μ))) →
    (∀ P, ψ μ₀ P = Ai (O.phiOp i j (J.inv P))) →
    (∀ x, φi x ∈ O.OOp i j → Φ μ₀ x = Kj.inv (f (φi x))) →
    χ q₀ = ![z.1,z.2] ∧ mark ≠ 0 ∧
    ∃ (Ω' : Set E) (St Ss : Set H3ModQ) (z t : ℝ)
      (F G : E → OpModSec → OpModSec),
      IsOpen Ω' ∧ μ₀ ∈ Ω' ∧ Ω' ⊆ Ω ∧
      IsOpen St ∧ IsPreconnected St ∧ q₀ ∈ St ∧ St ⊆ Vt ∧
      IsOpen Ss ∧ IsPreconnected Ss ∧ χ q₀ ∈ Ss ∧ Ss ⊆ Vs ∧
      χ '' St = Ss ∧ MapsTo η Ss St ∧
      0 < z ∧ z ≤ zt ∧ 0 < t ∧ t ≤ ht ∧
      (∀ μ ∈ Ω',
        opModPrincipal 0 (F μ opModGen0) (q₀ 0,q₀ 1) 1 = mark ∧
        ∀ p ∈ h1SymbolCone St, opModPrincipal 0 (F μ opModGen0) p.1 p.2 =
          (mark / root μ q₀) * root μ ![p.1.1,p.1.2]) ∧
      h4JointModuleFamilyV1 Ω' St 0 (fun μ => F μ opModGen0) ∧
      h4JointModuleFamilyV1 Ω' Ss 0 (fun μ => G μ opModGen0) ∧
      (∀ (Δ : Set E) (X Y : Set H3ModQ), IsOpen Δ → Δ ⊆ Ω' →
        IsOpen X → X ⊆ Ss → IsOpen Y → Y ⊆ St →
        (MapsTo χ Y X → ∀ d v, h4JointModuleFamilyV1 Δ X d v →
          h4JointModuleFamilyV1 Δ Y d (fun μ => F μ (v μ))) ∧
        (MapsTo η X Y → ∀ d w, h4JointModuleFamilyV1 Δ Y d w →
          h4JointModuleFamilyV1 Δ X d (fun μ => G μ (w μ)))) ∧
      (∀ μ ∈ Ω', ∀ (X Y : Set H3ModQ), IsOpen X → X ⊆ Ss → IsOpen Y → Y ⊆ St →
        (MapsTo χ Y X → ∀ s r : ℝ, 0 < s → s ≤ zs → 0 < r → r ≤ hs →
          h4IsOpModSemiOn (h3Tube X s r) (h1SymbolCone X) (h1SymbolCone Y)
            h4GermStdModAct h4GermStdModAct (ψ μ) (F μ)) ∧
        (MapsTo η X Y → ∀ s r : ℝ, 0 < s → s ≤ z → 0 < r → r ≤ t →
          h4IsOpModSemiOn (h3Tube Y s r) (h1SymbolCone Y) (h1SymbolCone X)
            h4GermStdModAct h4GermStdModAct (ψInv μ) (G μ)) ∧
        (MapsTo χ Y X → MapsTo η X Y →
          (∀ d v, opModIsAnalytic d (h1SymbolCone X) v →
            opModEqOn (h1SymbolCone X) (G μ (F μ v)) v) ∧
          ∀ d w, opModIsAnalytic d (h1SymbolCone Y) w →
            opModEqOn (h1SymbolCone Y) (F μ (G μ w)) w)) ∧
      (∀ (Δ : Set E) (X Y : Set H3ModQ), IsOpen Δ → Δ ⊆ Ω' →
        IsOpen X → X ⊆ Ss → IsOpen Y → Y ⊆ St → MapsTo χ Y X → MapsTo η X Y →
        (∀ d v, h4JointModuleFamilyV1 Δ X d v →
          jets Δ X (fun μ => G μ (F μ (v μ))) v ∧
          ∀ w : E → OpModSec, (∀ μ ∈ Δ, opModEqOn (h1SymbolCone Y) (w μ) (F μ (v μ))) →
            h4JointModuleFamilyV1 Δ Y d w ∧ jets Δ Y w (fun μ => F μ (v μ))) ∧
        (∀ d w, h4JointModuleFamilyV1 Δ Y d w →
          jets Δ Y (fun μ => F μ (G μ (w μ))) w ∧
          ∀ v : E → OpModSec, (∀ μ ∈ Δ, opModEqOn (h1SymbolCone X) (v μ) (G μ (w μ))) →
            h4JointModuleFamilyV1 Δ X d v ∧ jets Δ X v (fun μ => G μ (w μ)))) ∧
      (∃ Rv : OpModSec → OpModSec,
        let BInv := fun v => Fj (Rv (Gi v))
        ∀ Y₀ ∈ 𝓝 q₀, ∀ X₀ ∈ 𝓝 (χ q₀),
        ∃ (Y : Set H3ModQ) (u v : ℝ),
          let X := χ '' Y
          let WY := h1SymbolCone Y
          let WX := h1SymbolCone X
          IsOpen Y ∧ IsPreconnected Y ∧ q₀ ∈ Y ∧ Y ⊆ Y₀ ∧ Y ⊆ Vi ∧ Y ⊆ St ∧
          IsOpen X ∧ IsPreconnected X ∧ χ q₀ ∈ X ∧ X ⊆ X₀ ∧ X ⊆ Vj ∧ X ⊆ Ss ∧
          MapsTo η X Y ∧ OpModOvPair O 0 i j WX WY ∧ OpModOvPair O 0 j i WY WX ∧
          0 < u ∧ u ≤ ai ∧ 0 < v ∧ v ≤ bi ∧
          MapsTo φi (h3Tube Y u v) Ki.U ∧ MapsTo φi (h3Tube Y u v) (O.OOp i j) ∧
          MapsTo (fun x => f (φi x)) (h3Tube Y u v) Kj.U ∧
          EqOn (Φ μ₀) (fun x => Kj.inv (f (φi x))) (h3Tube Y u v) ∧
          (∀ q ∈ Y, m q ≠ 0 ∧ ∀ t : ℂ, t ≠ 0 →
            opModPrincipal 0 (B opModGen0) (q 0,q 1) t = m q) ∧
          (∀ d w, opModIsAnalytic d WY w →
            opModIsAnalytic d WX (Rv w) ∧ opModEqOn WY (O.tauMod 0 i j (Rv w)) w ∧
            opModIsAnalytic d WX (BInv w) ∧ opModEqOn WY (B (BInv w)) w ∧
            opModEqOn WX (BInv w) (G μ₀ w)) ∧
          ∀ d w, opModIsAnalytic d WX w →
            opModIsAnalytic d WY (B w) ∧ opModEqOn WX (BInv (B w)) w ∧
            opModEqOn WY (B w) (F μ₀ w)) ∧
      ∀ μ ∈ Ω', ∀ Y : Set H3ModQ, IsOpen Y → Y ⊆ St → IsPreconnected Y → q₀ ∈ Y →
        let X := χ '' Y
        IsOpen X ∧ IsPreconnected X ∧ χ q₀ ∈ X ∧ X ⊆ Ss ∧ MapsTo η X Y ∧
        ∀ (B : OpModSec → OpModSec) (s r : ℝ),
          0 < s → s ≤ zs → 0 < r → r ≤ hs →
          opModPrincipal 0 (B opModGen0) (q₀ 0,q₀ 1) 1 = mark →
          (h4IsOpModSemiOn (h3Tube X s r) (h1SymbolCone X) (h1SymbolCone Y)
             h4GermStdModAct h4GermStdModAct (ψ μ) B ∨
           ∃ u v : ℝ, 0 < u ∧ 0 < v ∧
            ∀ (Z : Set H3ModQ) (a b : ℝ), IsOpen Z → Z ⊆ Y →
              0 < a → a ≤ u → 0 < b → b ≤ v →
              MapsTo (Φ μ) (h3Tube Z a b) (h3Tube X s r) →
              h4IsOpModSemiOn (h3Tube X s r) (h1SymbolCone X) (h1SymbolCone Z)
                h4GermStdModAct h4GermStdModAct (ψ μ) B) →
          (∀ d v, opModIsAnalytic d (h1SymbolCone X) v →
            opModEqOn (h1SymbolCone Y) (B v) (F μ v)) ∧
          ∀ (BInv : OpModSec → OpModSec) d w, opModIsAnalytic d (h1SymbolCone Y) w →
            opModIsAnalytic d (h1SymbolCone X) (BInv w) →
            opModEqOn (h1SymbolCone Y) (B (BInv w)) w →
            opModEqOn (h1SymbolCone X) (BInv w) (G μ w)

end ProjectiveTwistorEinsteinGerms.Cards
end
