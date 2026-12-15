module
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_projective_charts_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_projective_family_v2

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_realized_leg_at_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_joined_standards_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_moving_module_chart_v1

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 7000
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Set Filter
open scoped Topology Matrix

/-- H.4 and J.6, the direct module arrow on a common product. For every
point, fix the actual reading of the prescribed leg before taking any
sections. The physical target coordinates are built from its own local
inverse. The two actual arrows in these coordinates glue coefficient by
coefficient to the two regular arrows, with joint estimates and mixed
jets in the chosen standard frames. The old open tests for the inverse
exist around every point when using the mixed angle and its inverse.
There is no regularity requirement on the selection of physical labels,
inverses, or rooted windows. -/
def T_9_12_module_direct_v1_projective_v1 : Prop :=
  ∀ {k : ℕ} {ι V E U C α γ : Type}
    [Fintype ι] [Fintype V] [Fintype E] [Fintype U] [Fintype C] [Fintype α] [Fintype γ]
    {a₁ : GenerationInput k} {Tin Rrad : ℝ} {D₀' : ConditionedDiagramData k V E U C}
    {Λ : GenerationParam k → ℂ → ℂ} {O : GenerationParam k → ℂ → IndependentOperatorTuple ι}
    {sites : Set (H1PassivePointV1 k)}
    (F : H1BoundedIndependentFamilyRelativeV2 (α := α) (β := γ) a₁ Tin Rrad D₀' Λ O sites)
    (B₀ : Set (H1PassiveParameterV1 k)),
    let P := H1PassiveParameterV1 k
    let Q := fun s : P => O s.1 s.2
    let z := fun s : P => (s,(0 : MPt))
    let Lam := fun p : P => Λ p.1 p.2
    ∀ {δ : ↥B₀ → Type} {Out : ∀ p, IndependentOperatorTuple (δ p)}
      (leg : ∀ p : ↥B₀, J6eFixedMarkLegData (Lam p) (Out p) (Q p))
      {label : α} {s : H1PassivePointV1 k} {r : H3ModQ}
      {B : Set (H1PassivePointV1 k)} {M₀ : Set F1PhasePt}
      (ch : Thm912MovingModuleChartV1Projective F label s r B M₀)
      {Ω : Set P} {St Ss : Set H3ModQ} {χ : P → H3ModQ → H3ModQ}
      {f g : P → OpModSec → OpModSec}
      (V₁ D : Set F1PhasePt) (G H : P → F1PhasePt → F1PhasePt)
      (A k₁ : P → F1ZSym → F1ZSym) (Δ' : Set P) (Z' : Set H3ModQ),
    let i := F.base.rootAtlas.index label
    let e := fun p => ch.iso (z p)
    let eInv := fun p => ch.isoInv (z p)
    let direct := fun p => f p ∘ e p
    let inverse := fun p => eInv p ∘ g p
    h912JoinedChartV1 Ω St Ss χ f g →
    IsOpen Δ' → (sub : Δ' ⊆ B₀) → Δ' ⊆ Ω → IsOpen Z' → Z' ⊆ St →
    (∀ p ∈ Δ', IsIndependentOperatorObjectV2 (Lam p) (Q p) ∧ z p ∈ ch.Ω) →
    let Pt := ↥(Δ' ×ˢ Z')
    let legAt := fun x : Pt => (leg ⟨x.val.1,sub x.property.1⟩).symm
    ∀ (ht : ∀ x, (legAt x).cTo.affHom.base 0 = 0) (n : Pt → ℕ)
      (R₁ R₂ : ∀ x, IndependentOperatorTuple (Fin (n x)))
      (outer : ∀ x, Fin (n x) → Fin (legAt x).m)
      (mid : ∀ x, Fin (n x) → Fin (legAt x).n)
      (W : ∀ x, Fin (legAt x).m → Set P9Pt) (Z : ∀ x, Fin (legAt x).n → Set P9Pt)
      (P₁ P₂ : Pt → F1ZSym) (UR US : ∀ x, Fin (n x) → Fin (n x) → F1ZSym)
      (TR TS : ∀ x, Fin (n x) → Fin (n x) → Fin (n x) → Fin (n x) → F1ZSym)
      (a₀ b₀ : ∀ x, Fin (n x)) (v u : Pt → ℂ × ℂ),
    let cR := fun x =>
      let L := legAt x
      (⟨idCalibratedAffineHom (opToCalibratedAffine (R₁ x)), 1,
        fun a b q => L.cFrom.kOp (mid x b) (outer x b) (L.cTo.kOp (outer x a) (mid x b) q), TR x,
        fun a b t => L.cFrom.FMod (mid x b) (outer x b) (L.cTo.FMod (outer x a) (mid x b) t)⟩ :
        OpPhysicalComparison (Fin (n x)) (Fin (n x)))
    let cS := fun x =>
      let L := legAt x
      (⟨idCalibratedAffineHom (opToCalibratedAffine (R₂ x)), 1,
        fun a b q => L.cTo.kOp (outer x b) (mid x b) (L.cFrom.kOp (mid x a) (outer x b) q), TS x,
        fun a b t => L.cTo.FMod (outer x b) (mid x b) (L.cFrom.FMod (mid x a) (outer x b) t)⟩ :
        OpPhysicalComparison (Fin (n x)) (Fin (n x)))
    (∀ x : Pt,
      let p := x.val.1
      let q := χ p x.val.2
      let L := legAt x
      h912LegReadingV1 (Q p) L.srcObj L.tgtObj L.srcRef L.cTo L.cFrom L.N1
        ((ht x).symm ▸ L.N2) (W x) (Z x) i (outer x (a₀ x)) (mid x (b₀ x)) (q 0,q 1)
        (v x) (u x) (R₁ x) (R₂ x) (cR x) (cS x) (UR x) (US x) (a₀ x) (b₀ x)
        (P₁ x) (P₂ x) V₁ D (G p) (H p) (A p) (k₁ p)) →
    ∀ (U₀ : Set H3ModQ), IsOpen U₀ → U₀ ⊆ Metric.ball r ch.rV → U₀ ⊆ Ss →
    (∀ p ∈ Δ', MapsTo (χ p) Z' U₀) →
    ∀ (X₀ L₀ K₀ : Pt → Set H3ModQ),
    (∀ x, X₀ x ∈ 𝓝 (χ x.val.1 x.val.2) ∧ L₀ x ∈ 𝓝 (![(v x).1,(v x).2] : H3ModQ) ∧
      K₀ x ∈ 𝓝 (![(u x).1,(u x).2] : H3ModQ)) →
    let record := fun (x : Pt) (pair : (OpModSec → OpModSec) × (OpModSec → OpModSec)) =>
      let p := x.val.1
      let w := x.val.2
      let q := χ p w
      let Lg := legAt x
      let J := Lg.srcObj
      let I := Lg.tgtObj
      let c := Lg.cTo
      let d := Lg.cFrom
      let a := outer x (a₀ x)
      let b := mid x (b₀ x)
      let l := Lg.srcRef a
      let φ := (Q p).phiOp l i
      let τ := (Q p).tauMod 0 l i
      let KOp := (c.kOp a b ∘ φ) ∘ A p
      let act := h912RechartActV1 (Q p) 0 i (A p)
      let M := c.FMod a b ∘ τ
      ∃ (Y N Hs T : Set F1PhasePt) (X L K : Set H3ModQ)
        (R : H4RootedPhysicalSliceWindowV1 (h := c.affHom) (k := c.kOp) Lg.N1 ((ht x).symm ▸ Lg.N2))
        (Fv Tv : OpModSec → OpModSec),
        let Xi := h1SymbolCone X
        let Xl := h1SymbolCone L
        let Xt := h1SymbolCone K
        let Rv := Tv ∘ Fv
        let Yt := h912JoinedDomainV1 St χ X p
        let Yc := h1SymbolCone Yt
        let toStd := direct p ∘ Rv
        let fromStd := M ∘ inverse p
        pair = (toStd ∘ M, Rv ∘ fromStd) ∧
        (IsOpen X ∧ IsOpen L ∧ IsOpen K ∧ X ⊆ X₀ x ∩ U₀ ∧ L ⊆ L₀ x ∧ K ⊆ K₀ x ∧
          q ∈ X ∧ (![(v x).1,(v x).2] : H3ModQ) ∈ L ∧ (![(u x).1,(u x).2] : H3ModQ) ∈ K ∧
          IsOpen Yt ∧ w ∈ Yt ∧ χ p '' Yt = X) ∧
        (∀ t : ℂ, t ≠ 0 →
          let h := f1ContactToPhase (h912LegCoordV1 (Q p) i (q 0,q 1)) t
          h ∈ Y ∧ G p h ∈ N ∧ f1ContactToPhase (h912LegCoordV1 J a (v x)) t ∈ Hs ∧
          f1ContactToPhase (h912LegCoordV1 I b (u x)) t ∈ T) ∧
        (Y ⊆ D ∧ IsOpen N ∧ f1IsConic N ∧ N ⊆ V₁ ∧
          OpModDomLiftsInto (Q p) 0 i Y Xi ∧ OpModDomLiftsInto (Q p) 0 l Hs Xl ∧
          OpModDomLiftsInto J 0 a Hs Xl ∧ OpModDomLiftsInto I 0 b T Xt ∧
          OpModOvPair (Q p) 0 l i Xi Xl ∧ OpModOvPair (Q p) 0 i l Xl Xi ∧
          OpCompModBiPair J I c.affHom a b Xl Xt) ∧
        (R.P.i = a ∧ R.P.j = b ∧ R.center = ![(u x).1,(u x).2] ∧
          R.P.angle R.center = ![(v x).1,(v x).2] ∧
          L ⊆ R.P.source ∩ Lg.N1.V R.s ∧ K ⊆ R.window ∧
          MapsTo R.P.angle K L ∧ MapsTo R.P.angleInv L K ∧
          h4GluedSliceWindowSlitMarkComparisonV1 R c.FMod) ∧
        (J.coneFrame = (Q p).coneFrame ∧ J.coneLocSys = (Q p).coneLocSys ∧
          (∃ hF : F1ConeCoverIdx → F1QuadricPt → ℂ,
            f1IsConeLocalSystemIso (I.coneLocSys 0) ((Q p).coneLocSys 0) hF ∧
            hF ((false,false),false) f1CalibratedConePt * (Q p).coneFrame 0 = I.coneFrame 0) ∧
          ∀ z' ∈ Xl, let σ := (Q p).modPatch l
            opModPrincipal 0 (τ opModGen0) z'.1 z'.2 = (Q p).rootTrans l i 0 σ.1 σ.2 z'.1 ∧
            (Q p).cY l i (h912LegCoordV1 (Q p) l z'.1) * J.skyFrame 0 a z'.1 =
              (Q p).rootTrans l i 0 σ.1 σ.2 z'.1 * (Q p).skyFrame 0 i (p1p1Coord σ ((Q p).modPatch i) z'.1)) ∧
        (g5IsNormalizedUnitary Hs (P₁ x) ∧ g5IsNormalizedUnitary T (P₂ x) ∧
          g5IsNormalizedUnitary Hs (UR x (a₀ x) (a₀ x)) ∧
          g5IsNormalizedUnitary T (US x (b₀ x) (b₀ x))) ∧
        (∀ m B', f1ZIsAnalytic m Y B' →
          f1ZIsAnalytic m N (k₁ p B') ∧ f1ZIsAnalytic m Hs (φ B') ∧
          f1ZIsAnalytic m T (KOp (k₁ p B')) ∧
          f1ZEqOn T (KOp (k₁ p B')) (c.kOp a b (φ B'))) ∧
        (∀ m B', f1ZIsAnalytic m N B' →
          let C' := φ (A p B')
          f1ZIsAnalytic m Hs C' ∧ f1ZIsAnalytic m T (KOp B') ∧
          f1ZEqOn Hs (d.kOp b a (KOp B')) (g5Ad (P₁ x) m C') ∧
          f1ZEqOn T (c.kOp a b (d.kOp b a (KOp B'))) (g5Ad (P₂ x) m (KOp B')) ∧
          f1ZEqOn Hs ((cR x).kOp (a₀ x) (a₀ x) C')
            (g5Ad (UR x (a₀ x) (a₀ x)) m ((R₁ x).phiOp (a₀ x) (a₀ x) C')) ∧
          f1ZEqOn T ((cS x).kOp (b₀ x) (b₀ x) (KOp B'))
            (g5Ad (US x (b₀ x) (b₀ x)) m ((R₂ x).phiOp (b₀ x) (b₀ x) (KOp B')))) ∧
        (∀ j h, opModIsAnalytic j Xi h →
          opModEqOn Xl ((cR x).FMod (a₀ x) (a₀ x) (τ h))
            ((R₁ x).modAct 0 (a₀ x) (UR x (a₀ x) (a₀ x)) ((R₁ x).tauMod 0 (a₀ x) (a₀ x) (τ h))) ∧
          opModEqOn Xt ((cS x).FMod (b₀ x) (b₀ x) (M h))
            ((R₂ x).modAct 0 (b₀ x) (US x (b₀ x) (b₀ x)) ((R₂ x).tauMod 0 (b₀ x) (b₀ x) (M h)))) ∧
        h912JoinedMapV1 K X M ∧ h912JoinedMapV1 X K Rv ∧
        h912JoinedInverseV1 X M Rv ∧ h912JoinedInverseV1 K Rv M ∧
        h912JoinedMapV1 Yt K toStd ∧ h912JoinedMapV1 K Yt fromStd ∧
        h912JoinedInverseV1 K toStd fromStd ∧ h912JoinedInverseV1 Yt fromStd toStd ∧
        h912JoinedInverseV1 X (direct p) (inverse p) ∧ h912JoinedInverseV1 Yt (inverse p) (direct p) ∧
        (∀ j h, opModIsAnalytic j Xi h →
          opModEqOn Yc (toStd (M h)) (direct p h) ∧
          opModEqOn Yc (toStd (M (eInv p h))) (f p h)) ∧
        (∀ j h, opModIsAnalytic j Yc h →
          opModEqOn Xi (Rv (fromStd h)) (inverse p h) ∧
          opModEqOn Xi (e p (Rv (fromStd h))) (g p h)) ∧
        (∀ h, opModIsAnalytic 0 Xi h → ∀ y ∈ Xi, opModPrincipal 0 (e p h) y.1 y.2 =
          opModPrincipal 0 (F.base.rootAtlas.standard label (z p) h) y.1 y.2) ∧
        opModEqOn Yc (toStd (M (eInv p opModGen0))) (f p opModGen0) ∧
        ∀ j m H', f1ZIsAnalytic m N H' →
          (∀ h, opModIsAnalytic j Xi h →
            opModEqOn Xt (M (act H' h)) (I.modAct 0 b (KOp H') (M h)) ∧
            opModEqOn Yc (toStd (I.modAct 0 b (KOp H') (M h))) (direct p (act H' h))) ∧
          ∀ h, opModIsAnalytic j Xt h →
            opModEqOn Xi (Rv (I.modAct 0 b (KOp H') h)) (act H' (Rv h)) ∧
            opModEqOn Yc (toStd (I.modAct 0 b (KOp H') h)) (direct p (act H' (Rv h)))
    let Y₀ := h912JoinedDomainV1 St χ U₀
    ∃ (pair : P → H3ModQ → (OpModSec → OpModSec) × (OpModSec → OpModSec))
      (lift : P → H3ModQ → H3ModQ),
      let read := fun p h (j : ℤ) (x : ℂ × ℂ) (t : ℂ) =>
        (pair p ![x.1,x.2]).1 h j x t
      let back := fun p h (j : ℤ) (x : ℂ × ℂ) (t : ℂ) =>
        (pair p (lift p ![x.1,x.2])).2 h j x t
      (∀ x : Pt, record x (pair x.val.1 x.val.2)) ∧
      (∀ p ∈ Δ', ∀ q ∈ χ p '' Z', lift p q ∈ Z' ∧ χ p (lift p q) = q) ∧
      (∀ p ∈ Δ',
        h912JoinedInverseV1 U₀ (direct p) (inverse p) ∧
        h912JoinedInverseV1 (Y₀ p) (inverse p) (direct p) ∧
        (∀ j h, opModIsAnalytic j (h1SymbolCone U₀) h →
          opModEqOn (h1SymbolCone Z') (read p h) (direct p h) ∧
          opModEqOn (h1SymbolCone (χ p '' Z')) (back p (direct p h)) h) ∧
        (∀ j h, opModIsAnalytic j (h1SymbolCone (Y₀ p)) h →
          opModEqOn (h1SymbolCone (χ p '' Z')) (back p h) (inverse p h) ∧
          opModEqOn (h1SymbolCone Z') (read p (inverse p h)) h) ∧
        ∀ w ∈ Z', ∃ X Y, IsOpen X ∧ χ p w ∈ X ∧ IsOpen Y ∧ w ∈ Y ∧
          (∀ j h, opModIsAnalytic j (h1SymbolCone U₀) h →
            opModEqOn (h1SymbolCone (Y ∩ Z')) (read p h) ((pair p w).1 h)) ∧
          ∀ j h, opModIsAnalytic j (h1SymbolCone (Y₀ p)) h →
            opModEqOn (h1SymbolCone (X ∩ χ p '' Z')) (back p h) ((pair p w).2 h)) ∧
      (∀ Δ, IsOpen Δ → Δ ⊆ Δ' →
        (∀ j (h : P → OpModSec), (∀ p ∈ Δ, opModIsAnalytic j (h1SymbolCone U₀) (h p)) →
          h4JointModuleFamilyV1 Δ U₀ j (fun p => e p (h p)) →
          h912JoinedEquationV1 Δ Z' j (fun p => read p (h p)) (fun p => direct p (h p))) ∧
        ∀ X, IsOpen X → X ⊆ U₀ → (∀ p ∈ Δ, X ⊆ χ p '' Z') →
        ∀ W', IsOpen W' → W' ⊆ St → (∀ p ∈ Δ, Y₀ p ⊆ W') →
        ∀ j h, h4JointModuleFamilyV1 Δ W' j h →
          (∀ p ∈ Δ, opModIsAnalytic j (h1SymbolCone X) (back p (h p)) ∧
            opModEqOn (h1SymbolCone X) (back p (h p)) (inverse p (h p))) ∧
          h912JoinedEquationV1 Δ X j (fun p => e p (back p (h p))) (fun p => g p (h p)) ∧
          h912JoinedEquationV1 Δ Z' j (fun p => read p (inverse p (h p))) h) ∧
      ∀ η : P → H3ModQ → H3ModQ,
        ContinuousOn (fun x : P × H3ModQ => η x.1 x.2) (Δ' ×ˢ U₀) →
        (∀ p ∈ Δ', LeftInvOn (η p) (χ p) St) →
        ∀ p ∈ Δ', ∀ w ∈ Z',
          lift p (χ p w) = w ∧
          ∃ Δ X, IsOpen Δ ∧ p ∈ Δ ∧ Δ ⊆ Δ' ∧ IsOpen X ∧ χ p w ∈ X ∧ X ⊆ U₀ ∧
            ∀ s' ∈ Δ, X ⊆ χ s' '' Z'

end ProjectiveTwistorEinsteinGerms.Cards
end
