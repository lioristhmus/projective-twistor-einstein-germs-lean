module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_g_5_physical_op_lifts_v1
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2b_hom_original_moving_presentations_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology BigOperators Matrix

/-- H.3, joint descent and framed comparison on the original algebroid.
The compact sets can range over all the old retained marks.  The selected
operator charts and all module maps are fixed before the choice of cone
charts or a second presentation on a common local standard.  Only on the
nonempty intersections is a tag required to be among those selected.
The comparison reads its source symbol from the old geometric root, with
no choice of a second system of source module maps. -/
def T_h_3_selected_cone_comparison_v5 : Prop :=
  ∀ (D ι α I : Type) [NormedAddCommGroup D] [NormedSpace ℂ D] [FiniteDimensional ℂ D]
    [Fintype I] (O : D → IndependentOperatorTuple ι) (ref : α → ι)
    (lift lower : α → (D × MPt) → F1ZSym → F1ZSym)
    (back : D → ι → ι → F1ZSym → F1ZSym)
    (g : α → (D × MPt) → H3ModQ → ℂ)
    (i k : I → α) (Ω : I → Set (D × MPt)) (Vs Vt : I → Set H3ModQ)
    (zs ts zt tt : I → ℝ)
    (Φ ΦInv : I → (D × MPt) → F1PhasePt → F1PhasePt)
    (χInv : I → (D × MPt) → H3ModQ → H3ModQ) (scale : I → (D × MPt) → H3ModQ → ℂ)
    (K : I → Set ((D × MPt) × H3ModQ)),
    let send := fun a b (μ : D × MPt) P =>
      lift a μ ((O μ.1).phiOp (ref a) (ref b) (lower b μ P))
    let rev := fun a b (μ : D × MPt) P =>
      lift b μ (back μ.1 (ref a) (ref b) (lower a μ P))
    let move := fun a b (μ : D × MPt) (q : H3ModQ) =>
      let s := (O μ.1).modPatch (ref a)
      let t := (O μ.1).modPatch (ref b)
      let u := p1p1Coord s t (q 0, q 1)
      (![u.1, u.2] : H3ModQ)
    let value := fun a b (μ : D × MPt) (q : H3ModQ) =>
      let A := O μ.1
      let s := A.modPatch (ref a)
      A.rootTrans (ref a) (ref b) μ.2 s.1 s.2 (q 0, q 1) *
        g a μ q / g b μ (move a b μ q)
    let regular := fun (B : Set (D × MPt)) (U V : Set F1PhasePt) (m : ℤ)
        (R φ L : (D × MPt) → F1ZSym → F1ZSym) =>
      ∀ μ ∈ B, ∀ q ∈ V,
      ∃ (A : Set (D × MPt)) (X Y W : Set F1PhasePt),
        IsOpen A ∧ μ ∈ A ∧ A ⊆ B ∧ q ∈ W ∧ W ⊆ V ∧
        (∀ Q, h2FamilyIsAnalytic m A U Q →
          h2FamilyIsAnalytic m A X (fun p => R p (Q p))) ∧
        (∀ Q, h2FamilyIsAnalytic m A X Q →
          h2FamilyIsAnalytic m A Y (fun p => φ p (Q p))) ∧
        (∀ Q, h2FamilyIsAnalytic m A Y Q →
          h2FamilyIsAnalytic m A W (fun p => L p (Q p)))
    let Old := fun (μ : D × MPt) =>
      let Y := O μ.1
      f1IsStructuredQuantization Y.UOp Y.OOp Y.O3Op Y.O4Op Y.phiOp Y.COp
        (opClassicalSymbolMap Y.phiY Y.cY) ∧
      (∀ i j, f1IsSheafLocalOpMap (Y.UOp j) (Y.OOp i j) (Y.phiOp i j)
        (f1ContactSymplect (Y.phiY i j) (Y.cY i j))) ∧
      (∀ i j k X Z,
        IsOpen X → f1IsConic X → X ⊆ Y.UOp k →
        IsOpen Z → f1IsConic Z → Z ⊆ Y.O3Op i j k →
        MapsTo (f1ContactSymplect (Y.phiY i k) (Y.cY i k)) Z X →
        ∀ m P, f1ZIsAnalytic m X P →
          f1ZEqOn Z (Y.phiOp i j (Y.phiOp j k P))
            (g5Ad (Y.COp i j k) m (Y.phiOp i k P))) ∧
      (∀ (a b c : ι) (σ : P1P1Chart) (w : ℂ × ℂ),
        AtlasInChart Y.OY (Y.Q μ.2 σ.1 σ.2 w) a →
        AtlasInChart Y.OY (Y.Q μ.2 σ.1 σ.2 w) b →
        AtlasInChart Y.OY (Y.Q μ.2 σ.1 σ.2 w) c →
        Y.rootTrans a b μ.2 σ.1 σ.2 w * Y.rootTrans b c μ.2 σ.1 σ.2 w =
          Y.rootTrans a c μ.2 σ.1 σ.2 w) ∧
      (∀ (a b : ι) (σ σ' : P1P1Chart) (w : ℂ × ℂ),
        (σ.1 ≠ σ'.1 → w.1 ≠ 0) → (σ.2 ≠ σ'.2 → w.2 ≠ 0) →
        AtlasInChart Y.OY (Y.Q μ.2 σ.1 σ.2 w) a →
        AtlasInChart Y.OY (Y.Q μ.2 σ.1 σ.2 w) b →
        Y.rootTrans a b μ.2 σ.1 σ.2 w =
          Y.rootTrans a b μ.2 σ'.1 σ'.2 (p1p1Coord σ σ' w))
    let Tile := Set (D × MPt) × Set H3ModQ × Set H3ModQ × Set H3ModQ ×
      ℝ × ℝ × ℝ × ℝ × ℝ × ((D × MPt) → OpModSec → OpModSec) ×
      ((D × MPt) → OpModSec → OpModSec)
    let Good := fun (e : I) (z : (D × MPt) × H3ModQ) (c : Tile) =>
      let Ω' := c.1
      let V_t' := c.2.1
      let V_s' := c.2.2.1
      let V₀ := c.2.2.2.1
      let rZ' := c.2.2.2.2.1
      let rTh' := c.2.2.2.2.2.1
      let sZ := c.2.2.2.2.2.2.1
      let sTh := c.2.2.2.2.2.2.2.1
      let ρ := c.2.2.2.2.2.2.2.2.1
      let τ := c.2.2.2.2.2.2.2.2.2.1
      let τInv := c.2.2.2.2.2.2.2.2.2.2
      IsOpen Ω' ∧ z.1 ∈ Ω' ∧ Ω' ⊆ (Ω e) ∧
      IsOpen V_t' ∧ IsPreconnected V_t' ∧ z.2 ∈ V_t' ∧ V_t' ⊆ (Vt e) ∧
      IsOpen V_s' ∧ IsPreconnected V_s' ∧ (move (i e) (k e)) z.1 z.2 ∈ V_s' ∧ V_s' ⊆ (Vs e) ∧
      0 < rZ' ∧ rZ' ≤ (zt e) ∧ 0 < rTh' ∧ rTh' ≤ (tt e) ∧
      0 < sZ ∧ sZ ≤ (zs e) ∧ 0 < sTh ∧ sTh ≤ (ts e) ∧
      IsOpen V₀ ∧ IsPreconnected V₀ ∧ z.2 ∈ V₀ ∧ V₀ ⊆ V_t' ∧
      0 < ρ ∧ ρ ≤ rZ' ∧ ρ ≤ rTh' ∧
      (∀ μ ∈ Ω',
        Set.MapsTo ((χInv e) μ) V_s' V_t' ∧
        (∀ q ∈ V_s', (move (i e) (k e)) μ ((χInv e) μ q) = q) ∧
        Set.MapsTo ((ΦInv e) μ) (h3Tube V_s' sZ sTh) (h3Tube V_t' rZ' rTh') ∧
        (∀ p ∈ h3Tube V_s' sZ sTh, (Φ e) μ ((ΦInv e) μ p) = p) ∧
        Set.MapsTo ((move (i e) (k e)) μ) V₀ V_s' ∧
        Set.MapsTo ((Φ e) μ) (h3Tube V₀ ρ ρ) (h3Tube V_s' sZ sTh) ∧
        (∀ pt ∈ h1SymbolCone V_t',
          opModPrincipal 0 (τ μ opModGen0) pt.1 pt.2 = (value (i e) (k e)) μ ![pt.1.1, pt.1.2]) ∧
        (∀ d v, opModIsAnalytic d (h1SymbolCone V_s') v →
          opModEqOn (h1SymbolCone V_s') (τInv μ (τ μ v)) v) ∧
        (∀ d w, opModIsAnalytic d (h1SymbolCone V_t') w →
          opModEqOn (h1SymbolCone V₀) (τ μ (τInv μ w)) w) ∧
        (∀ (V1 V2 : Set H3ModQ) (rZ1 rTh1 rZ2 rTh2 : ℝ),
          IsOpen V1 → V1 ⊆ (Vs e) → IsOpen V2 → V2 ⊆ V_t' →
          0 < rZ1 → rZ1 ≤ (zs e) → 0 < rTh1 → rTh1 ≤ (ts e) →
          0 < rZ2 → rZ2 ≤ rZ' → 0 < rTh2 → rTh2 ≤ rTh' →
          Set.MapsTo ((move (i e) (k e)) μ) V2 V1 →
          Set.MapsTo ((Φ e) μ) (h3Tube V2 rZ2 rTh2) (h3Tube V1 rZ1 rTh1) →
          let W1 : Set ((ℂ × ℂ) × ℂ) := {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V1 ∧ pt.2 ≠ 0}
          let W2 : Set ((ℂ × ℂ) × ℂ) := {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V2 ∧ pt.2 ≠ 0}
          h4IsOpModSemiOn (h3Tube V1 rZ1 rTh1) W1 W2
            h4GermStdModAct h4GermStdModAct ((send (i e) (k e)) μ) (τ μ)) ∧
        (∀ (V1 V2 : Set H3ModQ) (rZ1 rTh1 rZ2 rTh2 : ℝ),
          IsOpen V1 → V1 ⊆ V_s' → IsOpen V2 → V2 ⊆ V_t' →
          0 < rZ1 → rZ1 ≤ (zs e) → 0 < rTh1 → rTh1 ≤ (ts e) →
          0 < rZ2 → rZ2 ≤ rZ' → 0 < rTh2 → rTh2 ≤ rTh' →
          Set.MapsTo ((χInv e) μ) V1 V2 →
          Set.MapsTo ((ΦInv e) μ) (h3Tube V1 rZ1 rTh1) (h3Tube V2 rZ2 rTh2) →
          let W1 : Set ((ℂ × ℂ) × ℂ) := {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V1 ∧ pt.2 ≠ 0}
          let W2 : Set ((ℂ × ℂ) × ℂ) := {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V2 ∧ pt.2 ≠ 0}
          h4IsOpModSemiOn (h3Tube V2 rZ2 rTh2) W2 W1
            h4GermStdModAct h4GermStdModAct ((rev (i e) (k e)) μ) (τInv μ)) ∧
        (∀ (V1 V2 : Set H3ModQ),
          IsOpen V1 → V1 ⊆ V_s' → IsOpen V2 → V2 ⊆ V_t' →
          Set.MapsTo ((move (i e) (k e)) μ) V2 V1 → Set.MapsTo ((χInv e) μ) V1 V2 →
          let W1 : Set ((ℂ × ℂ) × ℂ) := {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V1 ∧ pt.2 ≠ 0}
          let W2 : Set ((ℂ × ℂ) × ℂ) := {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V2 ∧ pt.2 ≠ 0}
          (∀ d v, opModIsAnalytic d W1 v → opModEqOn W1 (τInv μ (τ μ v)) v) ∧
          (∀ d w, opModIsAnalytic d W2 w → opModEqOn W2 (τ μ (τInv μ w)) w)) ∧
        (∀ (Vk₀ Vi Vi₀ : Set H3ModQ),
          IsOpen Vk₀ → Vk₀ ⊆ V_s' → IsOpen Vi → Vi ⊆ V_t' → Vi₀ ⊆ V_t' →
          Set.MapsTo ((χInv e) μ) Vk₀ Vi → Set.MapsTo ((move (i e) (k e)) μ) Vi₀ Vk₀ →
          ∀ d w, opModIsAnalytic d (h1SymbolCone Vi) w →
            opModEqOn (h1SymbolCone Vi₀) (τ μ (τInv μ w)) w)) ∧
      (∀ B, IsOpen B → B ⊆ Ω' →
        ∀ (V1 V2 : Set H3ModQ) (rZ1 rTh1 rZ2 rTh2 : ℝ),
          IsOpen V1 → V1 ⊆ V_s' → IsOpen V2 → V2 ⊆ V_t' →
          0 < rZ1 → rZ1 ≤ (zs e) → 0 < rTh1 → rTh1 ≤ (ts e) →
          0 < rZ2 → rZ2 ≤ rZ' → 0 < rTh2 → rTh2 ≤ rTh' →
          ((∀ μ ∈ B, Set.MapsTo ((move (i e) (k e)) μ) V2 V1) →
            (∀ μ ∈ B, Set.MapsTo ((Φ e) μ) (h3Tube V2 rZ2 rTh2) (h3Tube V1 rZ1 rTh1)) →
            ∀ (d : ℤ) (v : (D × MPt) → OpModSec), h4JointModuleFamilyV1 B V1 d v →
              h4JointModuleFamilyV1 B V2 d (fun μ => τ μ (v μ))) ∧
          ((∀ μ ∈ B, Set.MapsTo ((χInv e) μ) V1 V2) →
            (∀ μ ∈ B, Set.MapsTo ((ΦInv e) μ) (h3Tube V1 rZ1 rTh1) (h3Tube V2 rZ2 rTh2)) →
            ∀ (d : ℤ) (w : (D × MPt) → OpModSec), h4JointModuleFamilyV1 B V2 d w →
              h4JointModuleFamilyV1 B V1 d (fun μ => τInv μ (w μ)))) ∧
      (∀ (d : ℤ) (v : (D × MPt) → OpModSec), h4JointModuleFamilyV1 Ω' V_s' d v →
        h4JointModuleFamilyV1 Ω' V₀ d (fun μ => τ μ (v μ))) ∧
      (∀ (d : ℤ) (w : (D × MPt) → OpModSec), h4JointModuleFamilyV1 Ω' V_t' d w →
        h4JointModuleFamilyV1 Ω' V_s' d (fun μ => τInv μ (w μ))) ∧
      (∀ μ ∈ Ω', ∀ (A X : Set F1PhasePt) (pa pk rk : F1PhasePt → F1PhasePt),
        let Y := O μ.1
        let ia := ref (i e)
        let kc := ref (k e)
        let Ui := h3Tube V₀ ρ ρ
        let Uk := h3Tube V_s' sZ sTh
        IsOpen A → f1IsConic A → A ⊆ Y.OOp ia kc →
        IsOpen X → f1IsConic X → X ⊆ Y.UOp kc →
        MapsTo (f1ContactSymplect (Y.phiY ia kc) (Y.cY ia kc)) A X →
        f1IsLocalOpMap A Ui (lift (i e) μ) (fun f q => f (pa q)) →
        f1IsLocalOpMap X Uk (lift (k e) μ) (fun f q => f (pk q)) →
        f1IsLocalOpMap Uk X (lower (k e) μ) (fun f q => f (rk q)) →
        (∀ m Q, f1ZIsAnalytic m X Q → f1ZEqOn X (lower (k e) μ (lift (k e) μ Q)) Q) →
        h4IsOpModSemiOn X (h1SymbolCone V_s') (h1SymbolCone V₀)
          (fun P => h4GermStdModAct (lift (k e) μ P))
          (fun P => h4GermStdModAct (lift (i e) μ P)) (Y.phiOp ia kc) (τ μ)) ∧
      (∀ μ ∈ Ω', ∀ (Vi₀ Vi Vk₀ Vk : Set H3ModQ) (zi₀ ti₀ zi ti zk₀ tk₀ zk tk : ℝ)
        (q : H3ModQ),
        let Ui := h3Tube Vi zi ti
        let Uk₀ := h3Tube Vk₀ zk₀ tk₀
        let Uk := h3Tube Vk zk tk
        let Wi₀ := h1SymbolCone Vi₀
        let Wi := h1SymbolCone Vi
        let Wk := h1SymbolCone Vk
        Vi ⊆ V_t' → Vk₀ ⊆ V_s' → Vk ⊆ (Vs e) → q ∈ Vi₀ →
        zi ≤ rZ' → ti ≤ rTh' → zk₀ ≤ sZ → tk₀ ≤ sTh →
        zk ≤ (zs e) → tk ≤ (ts e) →
        MapsTo ((move (i e) (k e)) μ) Vi Vk → MapsTo ((χInv e) μ) Vk₀ Vi → MapsTo ((move (i e) (k e)) μ) Vi₀ Vk₀ →
        MapsTo ((Φ e) μ) (h3Tube Vi₀ zi₀ ti₀) Uk₀ →
        0 < zi₀ → 0 < ti₀ → zi₀ ≤ rZ' → ti₀ ≤ rTh' →
        IsOpen Vi₀ → Vi₀ ⊆ Vi → IsOpen Vi → IsOpen Vk₀ → IsPreconnected Vk₀ →
        Vk₀.Nonempty → Vk₀ ⊆ Vk → IsOpen Vk →
        0 < zi → 0 < ti → 0 < zk₀ → 0 < tk₀ → zk₀ ≤ zk → tk₀ ≤ tk →
        MapsTo ((Φ e) μ) Ui Uk → MapsTo ((ΦInv e) μ) Uk₀ Ui →
        (∀ F : OpModSec → OpModSec,
          h4IsOpModSemiOn Uk Wk Wi h4GermStdModAct h4GermStdModAct ((send (i e) (k e)) μ) F →
          opModPrincipal 0 (F opModGen0) (q 0, q 1) 1 = ((value (i e) (k e)) μ) q →
          ∀ d v, opModIsAnalytic d Wk v → opModEqOn Wi₀ (F v) ((τ μ) v)) ∧
        (∀ (j : α) (Vj : Set H3ModQ) (zj tj : ℝ) (Φij Φjk : F1PhasePt → F1PhasePt)
          (τij τjk : OpModSec → OpModSec)
          (A B X : Set F1PhasePt) (pa rb pb rc : F1PhasePt → F1PhasePt) (lam : ℂ),
          let Y := O μ.1
          let ia := ref (i e)
          let jb := ref j
          let kc := ref (k e)
          let χij := move (i e) j μ
          let σ := Y.modPatch ia
          let π := Y.modPatch jb
          let sky := Y.Q μ.2 σ.1 σ.2 (q 0, q 1)
          let C := lift (i e) μ ((O μ.1).COp (ref (i e)) (ref j) (ref (k e)))
          let ψij := send (i e) j μ
          let ψjk := send j (k e) μ
          let Jij := value (i e) j μ
          let Jjk := value j (k e) μ
          let Uj := h3Tube Vj zj tj
          let Wj := h1SymbolCone Vj
          IsOpen Vj → 0 < zj → 0 < tj →
          MapsTo Φij Ui Uj → MapsTo Φjk Uj Uk →
          f1IsSheafLocalOpMap Uj Ui ψij Φij → f1IsSheafLocalOpMap Uk Uj ψjk Φjk →
          IsOpen A → f1IsConic A → A ⊆ Y.O3Op ia jb kc →
          IsOpen B → f1IsConic B → B ⊆ Y.OOp jb kc →
          IsOpen X → f1IsConic X → X ⊆ Y.UOp kc →
          MapsTo (f1ContactSymplect (Y.phiY ia jb) (Y.cY ia jb)) A B →
          MapsTo (f1ContactSymplect (Y.phiY jb kc) (Y.cY jb kc)) B X →
          MapsTo (f1ContactSymplect (Y.phiY ia kc) (Y.cY ia kc)) A X →
          MapsTo pa Ui A →
          f1IsLocalOpMap A Ui (lift (i e) μ) (fun f q => f (pa q)) →
          f1IsLocalOpMap Uj B (lower j μ) (fun f q => f (rb q)) →
          f1IsLocalOpMap B Uj (lift j μ) (fun f q => f (pb q)) →
          f1IsLocalOpMap Uk X (lower (k e) μ) (fun f q => f (rc q)) →
          (∀ m Q, f1ZIsAnalytic m B Q → f1ZEqOn B ((lower j μ) ((lift j μ) Q)) Q) →
          h4IsOpModSemiOn Uj Wj Wi h4GermStdModAct h4GermStdModAct ψij τij →
          h4IsOpModSemiOn Uk Wk Wj h4GermStdModAct h4GermStdModAct ψjk τjk →
          Φij (![0, q 0, q 1], ![1, 0, 0]) =
            (![0, χij q 0, χij q 1], ![lam, 0, 0]) →
          opModPrincipal 0 (τij opModGen0) (q 0, q 1) 1 = Jij q →
          opModPrincipal 0 (τjk opModGen0) (χij q 0, χij q 1) lam = Jjk (χij q) →
          AtlasInChart Y.OY sky ia → AtlasInChart Y.OY sky jb → AtlasInChart Y.OY sky kc →
          (σ.1 ≠ π.1 → q 0 ≠ 0) → (σ.2 ≠ π.2 → q 1 ≠ 0) →
          g j μ (χij q) ≠ 0 →
          g5IsNormalizedUnitary Ui C ∧
          opModPrincipal 0 (τij (τjk opModGen0)) (q 0, q 1) 1 = ((value (i e) (k e)) μ) q ∧
          ∀ d v, opModIsAnalytic d Wk v →
            opModEqOn Wi₀ (τij (τjk v)) (h4GermStdModAct C ((τ μ) v))))
    (∀ e, IsCompact (K e) ∧ K e ⊆ Ω e ×ˢ Vt e) →
    (∀ e, ∀ μ ∈ Ω e, Old μ) →
    (∀ e,
      IsOpen (Ω e) ∧
      IsOpen (Vs e) ∧ IsPreconnected (Vs e) ∧
      IsOpen (Vt e) ∧ IsPreconnected (Vt e) ∧
      0 < (zs e) ∧ 0 < (ts e) ∧ 0 < (zt e) ∧ 0 < (tt e) ∧
      AnalyticOnNhd ℂ (fun p : (D × MPt) × F1PhasePt => (Φ e) p.1 p.2)
        ((Ω e) ×ˢ h3Tube (Vt e) (zt e) (tt e)) ∧
      AnalyticOnNhd ℂ (fun p : (D × MPt) × F1PhasePt => (ΦInv e) p.1 p.2)
        ((Ω e) ×ˢ h3Tube (Vs e) (zs e) (ts e)) ∧
      AnalyticOnNhd ℂ (fun p : (D × MPt) × H3ModQ => (move (i e) (k e)) p.1 p.2) ((Ω e) ×ˢ (Vt e)) ∧
      AnalyticOnNhd ℂ (fun p : (D × MPt) × H3ModQ => (χInv e) p.1 p.2) ((Ω e) ×ˢ (Vs e)) ∧
      AnalyticOnNhd ℂ (fun p : (D × MPt) × H3ModQ => (scale e) p.1 p.2) ((Ω e) ×ˢ (Vt e)) ∧
      AnalyticOnNhd ℂ (fun p : (D × MPt) × H3ModQ => (value (i e) (k e)) p.1 p.2) ((Ω e) ×ˢ (Vt e)) ∧
      (∀ μ ∈ (Ω e), ∀ q ∈ (Vt e),
        (move (i e) (k e)) μ q ∈ (Vs e) ∧ (χInv e) μ ((move (i e) (k e)) μ q) = q ∧ (scale e) μ q ≠ 0 ∧ (value (i e) (k e)) μ q ≠ 0 ∧
        ((value (i e) (k e)) μ q) ^ 2 =
          (fderiv ℂ (fun w => (move (i e) (k e)) μ w 0) q ![1, 0] * fderiv ℂ (fun w => (move (i e) (k e)) μ w 1) q ![0, 1] -
           fderiv ℂ (fun w => (move (i e) (k e)) μ w 0) q ![0, 1] * fderiv ℂ (fun w => (move (i e) (k e)) μ w 1) q ![1, 0])) ∧
      (∀ μ ∈ (Ω e),
        Set.MapsTo ((Φ e) μ) (h3Tube (Vt e) (zt e) (tt e)) (h3Tube (Vs e) (zs e) (ts e)) ∧
        (∀ pt ∈ h3Tube (Vt e) (zt e) (tt e), (ΦInv e) μ ((Φ e) μ pt) = pt) ∧
        (∀ pt ∈ h3Tube (Vt e) (zt e) (tt e), ∀ c : ℂ, c ≠ 0 →
          (Φ e) μ (pt.1, c • pt.2) = (((Φ e) μ pt).1, c • ((Φ e) μ pt).2)) ∧
        (∀ pt ∈ h3Tube (Vt e) (zt e) (tt e), ∀ v : F1PhasePt,
          ∑ a : Fin 3, ((Φ e) μ pt).2 a * (fderiv ℂ ((Φ e) μ) pt v).1 a =
            ∑ a : Fin 3, pt.2 a * v.1 a) ∧
        (∀ q ∈ (Vt e), ∀ t : ℂ, t ≠ 0 →
          (Φ e) μ (![0, q 0, q 1], ![t, 0, 0]) = (![0, (move (i e) (k e)) μ q 0, (move (i e) (k e)) μ q 1], ![(scale e) μ q * t, 0, 0]))) ∧
      (∀ μ ∈ (Ω e), f1IsSheafLocalOpMap (h3Tube (Vs e) (zs e) (ts e)) (h3Tube (Vt e) (zt e) (tt e)) ((send (i e) (k e)) μ) ((Φ e) μ)) ∧
      (∀ μ ∈ (Ω e), f1IsSheafLocalOpMap (h3Tube (Vt e) (zt e) (tt e)) (h3Tube (Vs e) (zs e) (ts e)) ((rev (i e) (k e)) μ) ((ΦInv e) μ)) ∧
      (∀ μ ∈ (Ω e), ∀ V1 V2, IsOpen V1 → f1IsConic V1 → V1 ⊆ h3Tube (Vs e) (zs e) (ts e) →
        IsOpen V2 → f1IsConic V2 → V2 ⊆ h3Tube (Vt e) (zt e) (tt e) →
        Set.MapsTo ((Φ e) μ) V2 V1 → Set.MapsTo ((ΦInv e) μ) V1 V2 →
        (∀ m P, f1ZIsAnalytic m V1 P → f1ZEqOn V1 ((rev (i e) (k e)) μ ((send (i e) (k e)) μ P)) P) ∧
        (∀ m Q, f1ZIsAnalytic m V2 Q → f1ZEqOn V2 ((send (i e) (k e)) μ ((rev (i e) (k e)) μ Q)) Q)) ∧
      (∀ B, IsOpen B → B ⊆ (Ω e) → ∀ (V1 V2 : Set F1PhasePt) (m : ℤ),
        IsOpen V1 → f1IsConic V1 → V1 ⊆ h3Tube (Vs e) (zs e) (ts e) →
        IsOpen V2 → f1IsConic V2 → V2 ⊆ h3Tube (Vt e) (zt e) (tt e) →
        (∀ μ ∈ B, Set.MapsTo ((Φ e) μ) V2 V1) →
        regular B V1 V2 m (lower (k e))
          (fun μ => (O μ.1).phiOp (ref (i e)) (ref (k e))) (lift (i e))) ∧
      (∀ B, IsOpen B → B ⊆ (Ω e) → ∀ (V1 V2 : Set F1PhasePt) (m : ℤ),
        IsOpen V1 → f1IsConic V1 → V1 ⊆ h3Tube (Vs e) (zs e) (ts e) →
        IsOpen V2 → f1IsConic V2 → V2 ⊆ h3Tube (Vt e) (zt e) (tt e) →
        (∀ μ ∈ B, Set.MapsTo ((ΦInv e) μ) V1 V2) →
        regular B V2 V1 m (lower (i e))
          (fun μ => back μ.1 (ref (i e)) (ref (k e))) (lift (k e)))) →
    let left := i
    let right := k
    ∃ (δ : ℝ) (keep : ∀ e, Finset ↥(K e)) (atlas : ∀ e, ↥(K e) → Tile),
      0 < δ ∧
      (∀ e, (∀ a ∈ keep e, Good e a.1 (atlas e a)) ∧
        (∀ z ∈ K e, ∃ a ∈ keep e, Metric.closedBall z δ ⊆
          (atlas e a).1 ×ˢ (atlas e a).2.2.2.1)) ∧
    ∀ {β : Type} [Fintype β]
      (S : Set (D × MPt)) (lab : β → F1ConeCoverIdx) (Z : β → Set F1QuadricPt)
      (V : β → Set H3ModQ) (r t : β → ℝ) (anchor : β → F1QuadricPt)
      (g₁ g₂ : (D × MPt) → F1ConeCoverIdx → F1ConeCoverIdx → F1QuadricPt → ℂ)
      (u v : (D × MPt) → β → F1QuadricPt → ℂ)
      (ψ : (D × MPt) → β → F1ZSym → F1ZSym)
      (F G : (D × MPt) → β → OpModSec → OpModSec)
      (υ : (D × MPt) → β → β → OpModSec → OpModSec) (P : (D × MPt) → β → β → F1ZSym)
      (X Y : (D × MPt) → β → β → F1QuadricPt → Set H3ModQ)
      (σ : (D × MPt) → F1QuadricPt) (m : (D × MPt) → β) (x y : (D × MPt) → ℂ)
      (edge : β → β → I) (patch : β → β → Tile),
      let τ := fun s i j => (patch i j).2.2.2.2.2.2.2.2.2.1 s
      let U := fun i => f1SkyConeSet ∩ Z i
      let W := h1SymbolCone
      let p := fun i => h1RootOpMarkV1 (lab i)
      let read := fun i z (w : OpModSec) => opModPrincipal 0 w (p i z).1 (p i z).2
      let a := fun s i => read i (anchor i) (F s i opModGen0) * v s i (anchor i) / u s i (anchor i)
      let T := fun s i j w => h4GermStdModAct (P s i j) (υ s i j w)
      let semi := fun A B z l f H =>
        h4IsOpModSemiOn (h3Tube A z l) (W A) (W B) h4GermStdModAct h4GermStdModAct f H
      let inv := fun A B (H K : OpModSec → OpModSec) =>
        (∀ d w, opModIsAnalytic d (W A) w → opModEqOn (W A) (K (H w)) w) ∧
        (∀ d w, opModIsAnalytic d (W B) w →
          opModIsAnalytic d (W A) (K w) ∧ opModEqOn (W B) (H (K w)) w) ∧
        (∀ d w w', opModIsAnalytic d (W B) w → opModIsAnalytic d (W B) w' →
          opModEqOn (W B) w w' → opModEqOn (W A) (K w) (K w')) ∧
        (∀ d c w, opModIsAnalytic d (W B) w →
          opModEqOn (W A) (K (opModSmul c w)) (opModSmul c (K w)))
      let glue := fun s (testMod : β → OpModSec → OpModSec) =>
        ∀ i j, ∀ z ∈ U i ∩ U j, ∀ d w, opModIsAnalytic d (W (X s i j z)) w →
          opModEqOn (W (Y s i j z)) (testMod i (τ s i j w)) (T s i j (testMod j w))
      let localHom := fun s (testMod : β → OpModSec → OpModSec) =>
        (∀ i, semi (V i) (V i) (r i) (t i) (ψ s i) (testMod i)) ∧
        ∀ i j, ∀ z ∈ U i ∩ U j, read i z (testMod i (τ s i j opModGen0)) =
          read i z (testMod i opModGen0) * read i z (τ s i j opModGen0)
      let carries := fun s (testMod : β → OpModSec → OpModSec) =>
        let i := m s
        read i (σ s) (testMod i (opModSmul (x s / u s i (σ s)) opModGen0)) = y s / v s i (σ s)
      let J := fun s a b z =>
        let pt := p a z
        value (left (edge a b)) (right (edge a b)) s ![pt.1.1,pt.1.2]
      (∀ a b, ∀ z ∈ U a ∩ U b,
        (∃ r ∈ keep (edge a b), patch a b = atlas (edge a b) r) ∧
        S ⊆ (patch a b).1 ∧ p a z ∈ W (patch a b).2.1) →
      g4IsRelConeLocalSystem S g₁ → g4IsRelConeLocalSystem S g₂ →
      (∀ i, IsOpen (Z i) ∧ anchor i ∈ U i ∧ IsOpen (V i) ∧ IsPreconnected (V i) ∧
        0 < r i ∧ 0 < t i ∧ ∀ z ∈ U i, z ∈ f1SkyConeSlitDom (lab i) ∧ p i z ∈ W (V i)) →
      (∀ z ∈ f1SkyConeSet, ∃ i, z ∈ U i) →
      AnalyticOnNhd ℂ σ S → (∀ s ∈ S, σ s ∈ U (m s)) →
      (∀ s ∈ S, ∀ᶠ s' in 𝓝 s, lab (m s') = lab (m s)) →
      g4IsWholeParamFrame S (fun s => lab (m s)) σ x →
      g4IsWholeParamFrame S (fun s => lab (m s)) σ y →
      (∀ i, AnalyticOnNhd ℂ (fun s => u s i (anchor i)) S ∧
        AnalyticOnNhd ℂ (fun s => v s i (anchor i)) S ∧
        h4JointModuleFamilyV1 S (V i) 0 (fun s => F s i opModGen0) ∧
        (∀ d w, h4JointModuleFamilyV1 S (V i) d w →
          h4JointModuleFamilyV1 S (V i) d (fun s => F s i (w s)) ∧
          h4JointModuleFamilyV1 S (V i) d (fun s => G s i (w s)))) →
      (∀ s ∈ S, ∀ i,
        semi (V i) (V i) (r i) (t i) (ψ s i) (F s i) ∧ inv (V i) (V i) (F s i) (G s i) ∧
        (∀ l Q, f1ZIsAnalytic l (h3Tube (V i) (r i) (t i)) Q →
          f1ZIsAnalytic l (h3Tube (V i) (r i) (t i)) (ψ s i Q)) ∧
        (∀ z ∈ U i, u s i z ≠ 0 ∧ v s i z ≠ 0 ∧ read i z (F s i opModGen0) ≠ 0 ∧
          read i z (F s i opModGen0) * v s i z = a s i * u s i z)) →
      (∀ s ∈ S, ∀ i j, ∀ z ∈ U i ∩ U j,
        let A := X s i j z
        let B := Y s i j z
        let L := F s i ∘ τ s i j
        let R := T s i j ∘ F s j
        IsOpen A ∧ IsPreconnected A ∧ A ⊆ V j ∧ p j z ∈ W A ∧
        IsOpen B ∧ B ⊆ V i ∧ p i z ∈ W B ∧
        ∃ (b c e f : ℝ) (φ : F1ZSym → F1ZSym) (K : OpModSec → OpModSec),
          0 < b ∧ 0 < c ∧ 0 < e ∧ 0 < f ∧
          semi A B b c φ L ∧ semi A B b c φ R ∧ inv A B L K ∧
          f1ZIsAnalytic 0 (h3Tube B e f) (P s i j) ∧ f1FirstUnitClass (h3Tube B e f) (P s i j) ∧
          (∀ d w, opModIsAnalytic d (W A) w → opModIsAnalytic d (W A) (F s j w)) ∧
          (∀ d w, opModIsAnalytic d (W A) w → opModIsAnalytic d (W B) (υ s i j w)) ∧
          (∀ d w w', opModIsAnalytic d (W A) w → opModIsAnalytic d (W A) w' →
            opModEqOn (W A) w w' → opModEqOn (W B) (υ s i j w) (υ s i j w')) ∧
          (∀ d l w, opModIsAnalytic d (W A) w →
            opModEqOn (W B) (υ s i j (opModSmul l w)) (opModSmul l (υ s i j w))) ∧
          J s i j z * u s i z = g₁ s (lab i) (lab j) z * u s j z ∧
          read i z (L opModGen0) =
            read i z (F s i opModGen0) * read i z (τ s i j opModGen0) ∧
          ∀ w, opModIsAnalytic 0 (W (V j)) w → read i z (υ s i j w) * v s i z =
            g₂ s (lab i) (lab j) z * (read j z w * v s j z)) →
      (∀ s ∈ S, ∀ i j, ∀ z ∈ U i ∩ U j, read i z (τ s i j opModGen0) = J s i j z) ∧
      ∃ (b : (D × MPt) → F1ConeCoverIdx → ℂ) (k : (D × MPt) → ℂ),
        let scale := fun s i => k s * b s (lab i) / a s i
        let N := fun s i w => opModSmul (scale s i) (F s i w)
        let M := fun s i w => opModSmul (scale s i)⁻¹ (G s i w)
        g4IsRelConeLocalSystemIso S g₂ g₁ (fun s J _ => b s J) ∧
        AnalyticOnNhd ℂ k S ∧ (∀ s ∈ S, k s ≠ 0) ∧
        g4PreservesWholeFrame S (fun s => lab (m s)) σ y x (fun s J _ => k s * b s J) ∧
        (∀ i, AnalyticOnNhd ℂ (fun s => a s i) S ∧ AnalyticOnNhd ℂ (fun s => scale s i) S ∧
          (∀ d w, h4JointModuleFamilyV1 S (V i) d w →
            h4JointModuleFamilyV1 S (V i) d (fun s => N s i (w s)) ∧
            h4JointModuleFamilyV1 S (V i) d (fun s => M s i (w s)))) ∧
        (∀ s ∈ S, (∀ i, scale s i ≠ 0 ∧
          semi (V i) (V i) (r i) (t i) (ψ s i) (N s i) ∧
          inv (V i) (V i) (N s i) (M s i) ∧
          ∀ z ∈ U i, read i z (N s i opModGen0) * v s i z = k s * b s (lab i) * u s i z) ∧
          localHom s (N s) ∧ glue s (N s) ∧ carries s (N s)) ∧
        (∀ s ∈ S, ∀ testMod : β → OpModSec → OpModSec,
          localHom s testMod → glue s testMod →
          ∃! l : ℂ, ∀ i d w, opModIsAnalytic d (W (V i)) w →
            opModEqOn (W (V i)) (testMod i w) (opModSmul l (N s i w))) ∧
        (∀ s ∈ S, ∀ testMod : β → OpModSec → OpModSec,
          localHom s testMod → glue s testMod → carries s testMod →
          ∀ i d w, opModIsAnalytic d (W (V i)) w → opModEqOn (W (V i)) (testMod i w) (N s i w)) ∧
        (∀ testMod : (D × MPt) → β → OpModSec → OpModSec,
          (∀ s ∈ S, localHom s (testMod s) ∧ glue s (testMod s)) →
          (∀ i, AnalyticOnNhd ℂ (fun s => read i (anchor i) (testMod s i opModGen0)) S) →
          ∃ l : (D × MPt) → ℂ, AnalyticOnNhd ℂ l S ∧ ∀ s ∈ S, ∀ i d w,
            opModIsAnalytic d (W (V i)) w → opModEqOn (W (V i)) (testMod s i w) (opModSmul (l s) (N s i w))) ∧
        ∀ l : (D × MPt) → ℂ, (∀ s ∈ S, l s * b s (lab (m s)) * x s = y s) → EqOn l k S

end ProjectiveTwistorEinsteinGerms.Cards
end
