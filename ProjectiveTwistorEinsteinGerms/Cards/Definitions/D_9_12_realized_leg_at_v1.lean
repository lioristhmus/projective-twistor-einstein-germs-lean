module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_actual_leg_windows_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_local_operator_edges_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_recharted_module_v1

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Set Filter
open scoped Topology Matrix

/-- Local equalities at a fixed parameter in the given quantization.
The old label i and the ancestor r a can differ. The roundtrip units P,Q
act at a,b, whereas cR and cS retain their own middle labels. The inverse
Rv comes from the actual module isomorphisms, independently of d.FMod.
This is the conclusion of the transfer lemma, evaluated in one fibre. -/
def h912LegReadingV1 {ι κ δ α β : Type} [Fintype α] [Fintype β]
    (O : IndependentOperatorTuple ι) (J : IndependentOperatorTuple κ)
    (I : IndependentOperatorTuple δ) (r : κ → ι)
    (c : OpPhysicalComparison κ δ) (d : OpPhysicalComparison δ κ)
    {rs : MPt → κ → H3ModQ → Prop} {rt : MPt → δ → H3ModQ → Prop}
    (Cs : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => J) (fun _ => (0 : MPt)) rs)
    (Ct : H1SlitProjectiveCalibrationAtlasV1 (α := β) (fun _ => I) (fun _ => c.affHom.base 0) rt)
    (W : κ → Set P9Pt) (Z : δ → Set P9Pt)
    (i : ι) (a : κ) (b : δ) (u v w : ℂ × ℂ)
    {n : ℕ} (R₁ R₂ : IndependentOperatorTuple (Fin n))
    (cR cS : OpPhysicalComparison (Fin n) (Fin n))
    (UR US : Fin n → Fin n → F1ZSym) (a₀ b₀ : Fin n) (P Q : F1ZSym)
    (V D : Set F1PhasePt) (G H : F1PhasePt → F1PhasePt)
    (A k : F1ZSym → F1ZSym) : Prop :=
    let l := r a
    let θ := f1ContactSymplect (O.phiY l i) (O.cY l i)
    let Φ := opCompPhaseMap J c.affHom a b
    let Ψ := opCompPhaseMap I d.affHom b a
    let Source := h4RoundtripPhaseSideV1 J I c.affHom d.affHom W a b
    let Target := h4RoundtripPhaseSideV1 I J d.affHom c.affHom Z b a
    ∀ X₀ ∈ 𝓝 (![u.1,u.2] : H3ModQ), ∀ L₀ ∈ 𝓝 (![v.1,v.2] : H3ModQ),
    ∀ K₀ ∈ 𝓝 (![w.1,w.2] : H3ModQ),
    let φ := O.phiOp l i
    let τ := O.tauMod 0 l i
    let f := c.kOp a b
    let g := d.kOp b a
    let F := c.FMod a b ∘ τ
    let KOp := (f ∘ φ) ∘ A
    let act := h912RechartActV1 O 0 i A
    ∃ (Y N M T : Set F1PhasePt) (X L K : Set H3ModQ)
      (R : H4RootedPhysicalSliceWindowV1 (h := c.affHom) (k := c.kOp) Cs Ct),
      let Xi := h1SymbolCone X
      let Xl := h1SymbolCone L
      let Xt := h1SymbolCone K
      (∀ t : ℂ, t ≠ 0 →
        let q := f1ContactToPhase (h912LegCoordV1 O i u) t
        q ∈ Y ∧ G q ∈ N ∧ f1ContactToPhase (h912LegCoordV1 J a v) t ∈ M ∧
        f1ContactToPhase (h912LegCoordV1 I b w) t ∈ T) ∧
      Y ⊆ D ∧ Y ⊆ O.OOp i l ∧ IsOpen N ∧ f1IsConic N ∧ N ⊆ V ∧
      MapsTo G Y N ∧ MapsTo H N Y ∧
      M ⊆ O.OOp l i ∧
      M ⊆ opCompDtgt I J d.affHom b a ∧ T ⊆ opCompDtgt J I c.affHom a b ∧
      M ⊆ Source ∩ Ψ ⁻¹' Target ∧ T ⊆ Target ∩ Φ ⁻¹' Source ∧
      MapsTo θ M Y ∧ MapsTo Φ T M ∧ MapsTo Ψ M T ∧
      LeftInvOn Φ Ψ M ∧ LeftInvOn Ψ Φ T ∧
      (![u.1,u.2] : H3ModQ) ∈ X ∧ (![v.1,v.2] : H3ModQ) ∈ L ∧
      (![w.1,w.2] : H3ModQ) ∈ K ∧ IsOpen X ∧ IsOpen L ∧ IsOpen K ∧
      X ⊆ X₀ ∧ L ⊆ L₀ ∧ K ⊆ K₀ ∧
      OpModDomLiftsInto O 0 i Y Xi ∧ OpModDomLiftsInto O 0 l M Xl ∧
      OpModDomLiftsInto J 0 a M Xl ∧ OpModDomLiftsInto I 0 b T Xt ∧
      OpModOvPair O 0 l i Xi Xl ∧ OpModOvPair O 0 i l Xl Xi ∧
      OpCompModBiPair J I c.affHom a b Xl Xt ∧
      R.P.i = a ∧ R.P.j = b ∧ R.center = ![w.1,w.2] ∧ R.P.angle R.center = ![v.1,v.2] ∧
      L ⊆ R.P.source ∩ Cs.V R.s ∧ K ⊆ R.window ∧
      MapsTo R.P.angle K L ∧ MapsTo R.P.angleInv L K ∧
      h4GluedSliceWindowSlitMarkComparisonV1 R c.FMod ∧
      f1IsSheafLocalOpMap Y T (f ∘ φ) (θ ∘ Φ) ∧
      f1IsSheafLocalOpMap N T KOp (G ∘ (θ ∘ Φ)) ∧
      f1IsSheafLocalOpMap T M g Ψ ∧
      (∀ m B', f1ZIsAnalytic m Y B' →
        f1ZIsAnalytic m N (k B') ∧ f1ZIsAnalytic m M (φ B') ∧
        f1ZIsAnalytic m T (KOp (k B')) ∧ f1ZEqOn T (KOp (k B')) (f (φ B'))) ∧
      g5IsNormalizedUnitary M P ∧ g5IsNormalizedUnitary T Q ∧
      g5IsNormalizedUnitary M (UR a₀ a₀) ∧ g5IsNormalizedUnitary T (US b₀ b₀) ∧
      (∀ m B', f1ZIsAnalytic m N B' →
        let C := φ (A B')
        f1ZIsAnalytic m M C ∧ f1ZIsAnalytic m T (KOp B') ∧
        f1ZEqOn M (g (KOp B')) (g5Ad P m C) ∧
        f1ZEqOn T (f (g (KOp B'))) (g5Ad Q m (KOp B')) ∧
        f1ZEqOn M (cR.kOp a₀ a₀ C) (g5Ad (UR a₀ a₀) m (R₁.phiOp a₀ a₀ C)) ∧
        f1ZEqOn T (cS.kOp b₀ b₀ (KOp B')) (g5Ad (US b₀ b₀) m (R₂.phiOp b₀ b₀ (KOp B')))) ∧
      h912RechartedModuleV1 O 0 i A Y N Xi ∧
      J.coneFrame = O.coneFrame ∧ J.coneLocSys = O.coneLocSys ∧
      (∃ hF : F1ConeCoverIdx → F1QuadricPt → ℂ,
        f1IsConeLocalSystemIso (I.coneLocSys 0) (O.coneLocSys 0) hF ∧
        hF ((false,false),false) f1CalibratedConePt * O.coneFrame 0 = I.coneFrame 0) ∧
      (∀ z ∈ Xl, let σ := O.modPatch l
        opModPrincipal 0 (τ opModGen0) z.1 z.2 = O.rootTrans l i 0 σ.1 σ.2 z.1 ∧
        O.cY l i (h912LegCoordV1 O l z.1) * J.skyFrame 0 a z.1 =
          O.rootTrans l i 0 σ.1 σ.2 z.1 * O.skyFrame 0 i (p1p1Coord σ (O.modPatch i) z.1)) ∧
      ∃ (Fv Tv : OpModSec → OpModSec),
        let Rv := Tv ∘ Fv
        opModIsAnalytic 0 Xi opModGen0 ∧ opModIsAnalytic 0 Xt (F opModGen0) ∧
        opModEqOn Xi (Rv (F opModGen0)) opModGen0 ∧
        (∀ j z, opModIsAnalytic j Xi z →
          opModIsAnalytic j Xl (τ z) ∧ opModIsAnalytic j Xt (F z) ∧
          opModEqOn Xl (Fv (F z)) (τ z) ∧ opModEqOn Xi (Rv (F z)) z ∧
          opModEqOn Xl (cR.FMod a₀ a₀ (τ z))
            (R₁.modAct 0 a₀ (UR a₀ a₀) (R₁.tauMod 0 a₀ a₀ (τ z))) ∧
          opModEqOn Xt (cS.FMod b₀ b₀ (F z))
            (R₂.modAct 0 b₀ (US b₀ b₀) (R₂.tauMod 0 b₀ b₀ (F z))) ∧
          (∀ m B', f1ZIsAnalytic m Y B' →
            opModEqOn Xi (O.modAct 0 i B' z) (act (k B') z) ∧
            opModEqOn Xt (F (O.modAct 0 i B' z)) (I.modAct 0 b (f (φ B')) (F z))) ∧
          ∀ m B', f1ZIsAnalytic m N B' →
            opModEqOn Xl (τ (act B' z)) (J.modAct 0 a (φ (A B')) (τ z)) ∧
            opModEqOn Xt (F (act B' z)) (I.modAct 0 b (KOp B') (F z))) ∧
        (∀ j z, opModIsAnalytic j Xt z →
          opModIsAnalytic j Xi (Rv z) ∧ opModEqOn Xt (F (Rv z)) z ∧
          ∀ m B', f1ZIsAnalytic m N B' →
            opModEqOn Xi (Rv (I.modAct 0 b (KOp B') z)) (act B' (Rv z))) ∧
        ∀ X' L' K', OpModOvPair O 0 l i X' L' → OpModOvPair O 0 i l L' X' →
          OpCompModBiPair J I c.affHom a b L' K' →
          (∀ j z z', opModIsAnalytic j X' z → opModIsAnalytic j X' z' → opModEqOn X' z z' →
            opModEqOn K' (F z) (F z')) ∧
          (∀ j z z', opModIsAnalytic j K' z → opModIsAnalytic j K' z' → opModEqOn K' z z' →
            opModEqOn X' (Rv z) (Rv z')) ∧
          (∀ j z, opModIsAnalytic j X' z →
            opModIsAnalytic j K' (F z) ∧ opModEqOn X' (Rv (F z)) z) ∧
          (∀ j z, opModIsAnalytic j K' z →
            opModIsAnalytic j X' (Rv z) ∧ opModEqOn K' (F (Rv z)) z)

/-- One orientation of the fixed leg. The same refinements and units work
for the whole sky. At each point all original source roots can be used,
both in the original presentation and with any prescribed inverse edge
whose inner domain contains the old phase at height one. The chosen
target and both normalized diagonals are fixed before these choices. -/
def h912DirectedLegAtV1 (Lam : ℂ) {ι κ α₀ β₀ : Type} [Fintype α₀] [Fintype β₀]
    (O1 : IndependentOperatorTuple ι) (O2 : IndependentOperatorTuple κ)
    (h : CalibratedAffineHom ι κ) (g : CalibratedAffineHom κ ι)
    (oldS : H4OriginalRootAtEndpointV1 (α := α₀) O1 0)
    (oldT : H4OriginalRootAtEndpointV1 (α := β₀) O2 0)
    (L : J6eFixedMarkLegData Lam O1 O2) : Prop :=
  let CO₁' := opToCalibratedAffine L.srcObj
  let CO₂' := opToCalibratedAffine L.tgtObj
  h.base 0 = 0 ∧ g.base 0 = 0 ∧
  j6eRefRootSliceAnchoredTo L.srcRef oldS L.N1 ∧
  j6eRefRootSliceAnchoredTo L.tgtRef oldT L.N2 ∧
  ∃ (hTo0 : L.cTo.affHom.base 0 = 0) (hFrom0 : L.cFrom.affHom.base 0 = 0),
    IsRootedOpPhysicalComparisonV1 L.srcObj L.tgtObj 1 (fun _ => 1) id id
      L.cTo L.N1 (hTo0.symm ▸ L.N2) ∧
    IsRootedOpPhysicalComparisonV1 L.tgtObj L.srcObj 1 (fun _ => 1) id id
      L.cFrom L.N2 (hFrom0.symm ▸ L.N1) ∧
    (∀ R : H4RootedPhysicalSliceWindowV1 (h := L.cTo.affHom) (k := L.cTo.kOp)
        L.N1 (hTo0.symm ▸ L.N2),
      h4GluedSliceWindowSlitMarkComparisonV1 R L.cTo.FMod) ∧
    (∀ R : H4RootedPhysicalSliceWindowV1 (h := L.cFrom.affHom) (k := L.cFrom.kOp)
        L.N2 (hFrom0.symm ▸ L.N1),
      h4GluedSliceWindowSlitMarkComparisonV1 R L.cFrom.FMod) ∧
    -- Explicit literal roundtrip normalized 2-isomorphisms on refined (R, S)
    ∃ (p : ℕ) (R S : IndependentOperatorTuple (Fin p))
      (outer : Fin p → Fin L.m) (mid : Fin p → Fin L.n)
      (W : Fin L.m → Set P9Pt) (Z : Fin L.n → Set P9Pt)
      (P Q : Fin L.m → Fin L.n → F1ZSym) (UR US : Fin p → Fin p → F1ZSym)
      (TR TS : Fin p → Fin p → Fin p → Fin p → F1ZSym),
      let cR : OpPhysicalComparison (Fin p) (Fin p) :=
        ⟨idCalibratedAffineHom (opToCalibratedAffine R), 1,
          fun a b q => L.cFrom.kOp (mid b) (outer b) (L.cTo.kOp (outer a) (mid b) q), TR,
          fun a b v => L.cFrom.FMod (mid b) (outer b) (L.cTo.FMod (outer a) (mid b) v)⟩
      let cS : OpPhysicalComparison (Fin p) (Fin p) :=
        ⟨idCalibratedAffineHom (opToCalibratedAffine S), 1,
          fun a b q => L.cTo.kOp (outer b) (mid b) (L.cFrom.kOp (mid a) (outer b) q), TS,
          fun a b v => L.cTo.FMod (outer b) (mid b) (L.cFrom.FMod (mid a) (outer b) v)⟩
      IsOpFiniteRefinementV2 L.srcObj R outer ∧ IsOpFiniteRefinementV2 L.tgtObj S mid ∧
      IsIndependentOperatorObjectV2 Lam R ∧ IsIndependentOperatorObjectV2 Lam S ∧
      IsAtlasNbhd CO₁'.U CO₁'.O CO₁'.phi W {q | ∃ a b z, q = CO₁'.Q 0 a b z} ∧
      IsAtlasNbhd CO₂'.U CO₂'.O CO₂'.phi Z {q | ∃ a b z, q = CO₂'.Q 0 a b z} ∧
      (∀ b c,
        h4IsRoundtripUnitOnV1
          (h4RoundtripPhaseSideV1 L.srcObj L.tgtObj L.cTo.affHom L.cFrom.affHom W b c ∩
            opCompPhaseMap L.tgtObj L.cFrom.affHom c b ⁻¹'
              h4RoundtripPhaseSideV1 L.tgtObj L.srcObj L.cFrom.affHom L.cTo.affHom Z c b)
          (L.cFrom.kOp c b ∘ L.cTo.kOp b c) (P b c) ∧
        h4IsRoundtripUnitOnV1
          (h4RoundtripPhaseSideV1 L.tgtObj L.srcObj L.cFrom.affHom L.cTo.affHom Z c b ∩
            opCompPhaseMap L.srcObj L.cTo.affHom b c ⁻¹'
              h4RoundtripPhaseSideV1 L.srcObj L.tgtObj L.cTo.affHom L.cFrom.affHom W b c)
          (L.cTo.kOp b c ∘ L.cFrom.kOp c b) (Q b c)) ∧
      OpNormalizedCompIsoV2 R R (h4IdOpComparison R 1) cR UR ∧
      OpNormalizedCompIsoV2 S S (h4IdOpComparison S 1) cS US ∧
      (∀ a b, UR a b = f1ZProd 0 0
        (L.cFrom.kOp (mid b) (outer b) (f1ZProd 0 0
          (f1ZAdjoint 0 (L.tgtObj.COp (mid b) (mid b) (mid b)))
          (f1ZAdjoint 0 (L.cTo.TOp (outer b) (outer a) (mid b) (mid b)))))
        (P (outer b) (mid b))) ∧
      (∀ a b, US a b = f1ZProd 0 0
        (L.cTo.kOp (outer b) (mid b) (f1ZProd 0 0
          (f1ZAdjoint 0 (L.srcObj.COp (outer b) (outer b) (outer b)))
          (f1ZAdjoint 0 (L.cFrom.TOp (mid b) (mid a) (outer b) (outer b)))))
        (Q (outer b) (mid b))) ∧
      j3RelativeLTMatrix (h4IdOpComparison R 1) cR = 1 ∧
      j3RelativeLTMatrix (h4IdOpComparison S 1) cS = 1 ∧
      ∀ (s t : Bool) (z : ℂ × ℂ), ∃ (a b : Fin p) (u v : ℂ × ℂ),
        let i := outer a
        let j := mid b
        P1P1Same s t z (L.srcObj.modPatch i).1 (L.srcObj.modPatch i).2 u ∧
        h912ActualLabelV1 L.srcObj R outer i a u u ∧
        h912ActualLabelV1 L.tgtObj S mid j b v v ∧
        h912ActualPhasePairV1 L.srcObj L.tgtObj L.cTo L.cFrom W Z i j u v ∧
        h912ActualModuleArrowV1 L.srcObj L.tgtObj L.cTo L.N1 (hTo0.symm ▸ L.N2) i j u v ∧
        h912ActualModuleArrowV1 L.tgtObj L.srcObj L.cFrom L.N2 (hFrom0.symm ▸ L.N1) j i v u ∧
        h912ActualIdentityV1 R cR UR a u ∧ h912ActualIdentityV1 S cS US b v ∧
        (∃ (c : α₀) (q : H3ModQ), 0 ∈ oldS.atlas.X c ∧ q ∈ oldS.atlas.V c ∧
          P1P1Same s t z (O1.modPatch (oldS.atlas.index c)).1
            (O1.modPatch (oldS.atlas.index c)).2 (q 0,q 1) ∧
          h912ActualLabelV1 O1 L.srcObj L.srcRef (oldS.atlas.index c) i (q 0,q 1) u) ∧
        (∀ (c : α₀) (q : H3ModQ), 0 ∈ oldS.atlas.X c → q ∈ oldS.atlas.V c →
          P1P1Same s t z (O1.modPatch (oldS.atlas.index c)).1
            (O1.modPatch (oldS.atlas.index c)).2 (q 0,q 1) →
          let i₀ := oldS.atlas.index c
          let x := (q 0,q 1)
          let Y₀ := O1.OOp i₀ (L.srcRef i)
          let read := h912LegReadingV1 O1 L.srcObj L.tgtObj L.srcRef L.cTo L.cFrom
            L.N1 (hTo0.symm ▸ L.N2) W Z i₀ i j x u v R S cR cS UR US a b (P i j) (Q i j)
          h912ActualLabelV1 O1 L.srcObj L.srcRef i₀ i x u ∧
          f1ContactToPhase (h912LegCoordV1 O1 i₀ x) 1 ∈ Y₀ ∧
          read Y₀ Y₀ id id id id ∧
          ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
            {B : Set E} {S₀ U V D : Set F1PhasePt}
            {G H : E → F1PhasePt → F1PhasePt} {A k : E → F1ZSym → F1ZSym},
            h912InverseEdgeV1 B S₀ U V D G H A k → ∀ μ ∈ B,
            f1ContactToPhase (h912LegCoordV1 O1 i₀ x) 1 ∈ D →
            read V D (G μ) (H μ) (A μ) (k μ)) ∧
        (∃ (d : β₀) (w : H3ModQ), 0 ∈ oldT.atlas.X d ∧ w ∈ oldT.atlas.V d ∧
          P1P1Same (L.tgtObj.modPatch j).1 (L.tgtObj.modPatch j).2 v (O2.modPatch (oldT.atlas.index d)).1
            (O2.modPatch (oldT.atlas.index d)).2 (w 0,w 1) ∧
          h912ActualLabelV1 O2 L.tgtObj L.tgtRef (oldT.atlas.index d) j (w 0,w 1) v) ∧
        (∀ (d : β₀) (w : H3ModQ), 0 ∈ oldT.atlas.X d → w ∈ oldT.atlas.V d →
          P1P1Same (L.tgtObj.modPatch j).1 (L.tgtObj.modPatch j).2 v (O2.modPatch (oldT.atlas.index d)).1
            (O2.modPatch (oldT.atlas.index d)).2 (w 0,w 1) →
          h912ActualLabelV1 O2 L.tgtObj L.tgtRef (oldT.atlas.index d) j (w 0,w 1) v)

/-- Both orientations use the literal fixed-mark leg, with its atlases
and maps interchanged for the second orientation. Witnesses for their
auxiliary refinements need not coincide. No regularity of a choice of
legs as a function of the passive parameters is asserted. -/
def Thm912RealizedLegAtV1 (Lam : ℂ) {ι κ α₀ β₀ : Type} [Fintype α₀] [Fintype β₀]
    (O1 : IndependentOperatorTuple ι) (O2 : IndependentOperatorTuple κ)
    (h : CalibratedAffineHom ι κ) (g : CalibratedAffineHom κ ι)
    (oldS : H4OriginalRootAtEndpointV1 (α := α₀) O1 0)
    (oldT : H4OriginalRootAtEndpointV1 (α := β₀) O2 0)
    (L : J6eFixedMarkLegData Lam O1 O2) : Prop :=
  h912DirectedLegAtV1 Lam O1 O2 h g oldS oldT L ∧
  h912DirectedLegAtV1 Lam O2 O1 g h oldT oldS L.symm

end ProjectiveTwistorEinsteinGerms.Cards
end
