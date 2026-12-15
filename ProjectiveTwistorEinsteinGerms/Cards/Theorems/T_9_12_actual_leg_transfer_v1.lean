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

/-- H.4 and J.6 on a selected fixed-mark leg. Its actual operator and
framed module maps factor through the transverse presentation after the
old change of label. The reverse of the module map is obtained from the
two genuine local inverses. The opposite leg acts on symbols by the
given roundtrip units. Its diagonal two-isomorphisms are read separately,
with exactly their own intermediate labels. -/
def T_9_12_actual_leg_transfer_v1 : Prop :=
  ∀ {E ι κ δ α β : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [Fintype κ] [Fintype α] [Fintype β] {Λ : ℂ}
    {O : IndependentOperatorTuple ι} {J : IndependentOperatorTuple κ}
    {I : IndependentOperatorTuple δ} {r : κ → ι}
    {c : OpPhysicalComparison κ δ} {d : OpPhysicalComparison δ κ}
    {rs : MPt → κ → H3ModQ → Prop} {rt : MPt → δ → H3ModQ → Prop}
    {Cs : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => J) (fun _ => (0 : MPt)) rs}
    {Ct : H1SlitProjectiveCalibrationAtlasV1 (α := β) (fun _ => I) (fun _ => c.affHom.base 0) rt}
    {W : κ → Set P9Pt} {Z : δ → Set P9Pt}
    {i : ι} {u v w : ℂ × ℂ}
    {B : Set E} {S U V D : Set F1PhasePt} {p : E}
    {G H : E → F1PhasePt → F1PhasePt} {A k : E → F1ZSym → F1ZSym}
    {n : ℕ} {R₁ R₂ : IndependentOperatorTuple (Fin n)}
    {outer : Fin n → κ} {mid : Fin n → δ}
    {UR US : Fin n → Fin n → F1ZSym} {TR TS : Fin n → Fin n → Fin n → Fin n → F1ZSym}
    (a₀ b₀ : Fin n) (P Q : F1ZSym),
    let a := outer a₀
    let b := mid b₀
    let cR : OpPhysicalComparison (Fin n) (Fin n) :=
      ⟨idCalibratedAffineHom (opToCalibratedAffine R₁), 1,
        fun s t q => d.kOp (mid t) (outer t) (c.kOp (outer s) (mid t) q), TR,
        fun s t z => d.FMod (mid t) (outer t) (c.FMod (outer s) (mid t) z)⟩
    let cS : OpPhysicalComparison (Fin n) (Fin n) :=
      ⟨idCalibratedAffineHom (opToCalibratedAffine R₂), 1,
        fun s t q => c.kOp (outer t) (mid t) (d.kOp (mid s) (outer t) q), TS,
        fun s t z => c.FMod (outer t) (mid t) (d.FMod (mid s) (outer t) z)⟩
    let l := r a
    let θ := f1ContactSymplect (O.phiY l i) (O.cY l i)
    let Φ := opCompPhaseMap J c.affHom a b
    let Ψ := opCompPhaseMap I d.affHom b a
    let Source := h4RoundtripPhaseSideV1 J I c.affHom d.affHom W a b
    let Target := h4RoundtripPhaseSideV1 I J d.affHom c.affHom Z b a
    IsIndependentOperatorObjectV2 Λ O → IsIndependentOperatorObjectV2 Λ J →
    IsIndependentOperatorObjectV2 Λ I → IsOpFiniteRefinementV2 O J r →
    c.affHom.base 0 = 0 →
    h912ActualLabelV1 O J r i a u v →
    h912ActualPhasePairV1 J I c d W Z a b v w →
    h912ActualModuleArrowV1 J I c Cs Ct a b v w →
    h912InverseEdgeV1 B S U V D G H A k → p ∈ B →
    f1ContactToPhase (h912LegCoordV1 O i u) 1 ∈ D →
    IsRootedOpPhysicalComparisonV1 J I 1 (fun _ => 1) id id c Cs Ct →
    f1IsSheafLocalOpMap (I.UOp b) (opCompDtgt I J d.affHom b a) (d.kOp b a) Ψ →
    h4IsRoundtripUnitOnV1 (Source ∩ Ψ ⁻¹' Target) (d.kOp b a ∘ c.kOp a b) P →
    h4IsRoundtripUnitOnV1 (Target ∩ Φ ⁻¹' Source) (c.kOp a b ∘ d.kOp b a) Q →
    IsIndependentOperatorObjectV2 Λ R₁ → IsIndependentOperatorObjectV2 Λ R₂ →
    h912ActualLabelV1 J R₁ outer a a₀ v v → h912ActualLabelV1 I R₂ mid b b₀ w w →
    h912ActualIdentityV1 R₁ cR UR a₀ v → h912ActualIdentityV1 R₂ cS US b₀ w →
    ∀ X₀ ∈ 𝓝 (![u.1,u.2] : H3ModQ), ∀ L₀ ∈ 𝓝 (![v.1,v.2] : H3ModQ),
    ∀ K₀ ∈ 𝓝 (![w.1,w.2] : H3ModQ),
    let φ := O.phiOp l i
    let τ := O.tauMod 0 l i
    let f := c.kOp a b
    let g := d.kOp b a
    let F := c.FMod a b ∘ τ
    let KOp := (f ∘ φ) ∘ A p
    let act := h912RechartActV1 O 0 i (A p)
    ∃ (Y N M T : Set F1PhasePt) (X L K : Set H3ModQ)
      (R : H4RootedPhysicalSliceWindowV1 (h := c.affHom) (k := c.kOp) Cs Ct),
      let Xi := h1SymbolCone X
      let Xl := h1SymbolCone L
      let Xt := h1SymbolCone K
      (∀ t : ℂ, t ≠ 0 →
        let q := f1ContactToPhase (h912LegCoordV1 O i u) t
        q ∈ Y ∧ G p q ∈ N ∧ f1ContactToPhase (h912LegCoordV1 J a v) t ∈ M ∧
        f1ContactToPhase (h912LegCoordV1 I b w) t ∈ T) ∧
      Y ⊆ D ∧ Y ⊆ O.OOp i l ∧ IsOpen N ∧ f1IsConic N ∧ N ⊆ V ∧
      MapsTo (G p) Y N ∧ MapsTo (H p) N Y ∧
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
      f1IsSheafLocalOpMap N T KOp (G p ∘ (θ ∘ Φ)) ∧
      f1IsSheafLocalOpMap T M g Ψ ∧
      (∀ m B', f1ZIsAnalytic m Y B' →
        f1ZIsAnalytic m N (k p B') ∧ f1ZIsAnalytic m M (φ B') ∧
        f1ZIsAnalytic m T (KOp (k p B')) ∧ f1ZEqOn T (KOp (k p B')) (f (φ B'))) ∧
      g5IsNormalizedUnitary M P ∧ g5IsNormalizedUnitary T Q ∧
      g5IsNormalizedUnitary M (UR a₀ a₀) ∧ g5IsNormalizedUnitary T (US b₀ b₀) ∧
      (∀ m B', f1ZIsAnalytic m N B' →
        let C := φ (A p B')
        f1ZIsAnalytic m M C ∧ f1ZIsAnalytic m T (KOp B') ∧
        f1ZEqOn M (g (KOp B')) (g5Ad P m C) ∧
        f1ZEqOn T (f (g (KOp B'))) (g5Ad Q m (KOp B')) ∧
        f1ZEqOn M (cR.kOp a₀ a₀ C) (g5Ad (UR a₀ a₀) m (R₁.phiOp a₀ a₀ C)) ∧
        f1ZEqOn T (cS.kOp b₀ b₀ (KOp B')) (g5Ad (US b₀ b₀) m (R₂.phiOp b₀ b₀ (KOp B')))) ∧
      h912RechartedModuleV1 O 0 i (A p) Y N Xi ∧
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
            opModEqOn Xi (O.modAct 0 i B' z) (act (k p B') z) ∧
            opModEqOn Xt (F (O.modAct 0 i B' z)) (I.modAct 0 b (f (φ B')) (F z))) ∧
          ∀ m B', f1ZIsAnalytic m N B' →
            opModEqOn Xl (τ (act B' z)) (J.modAct 0 a (φ (A p B')) (τ z)) ∧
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

end ProjectiveTwistorEinsteinGerms.Cards
end
