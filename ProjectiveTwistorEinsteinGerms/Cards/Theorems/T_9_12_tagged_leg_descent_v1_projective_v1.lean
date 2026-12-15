module
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_projective_charts_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_projective_family_v2

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_realized_leg_at_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_joined_standards_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_moving_module_chart_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_g_5_physical_op_lifts_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_sky_open_space
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2c_retained_endpoint_root_from_bounded_family_v1

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 7000
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Set Filter
open scoped Topology Matrix

/-- H.4 and J.6. Fix the realized reverse leg and its two roundtrips.
At each sky point one pair of physical labels works for every compatible
tag and every ordered triple of tags. On the open products of the tagged
edge the actual action reads as the same standard transition whose two
jointly analytic expressions have identical mixed jets. The chosen leg
itself is used only in its fibre. -/
def T_9_12_tagged_leg_descent_v1_projective_v1 : Prop :=
  ∀ {k : ℕ} {ι V E U C α γ δ β : Type}
    [Fintype ι] [Fintype V] [Fintype E] [Fintype U] [Fintype C] [Fintype α] [Fintype γ] [Fintype β]
    {a₁ : GenerationInput k} {Tin Rrad : ℝ} {D₀' : ConditionedDiagramData k V E U C}
    {Λ : GenerationParam k → ℂ → ℂ} {O : GenerationParam k → ℂ → IndependentOperatorTuple ι}
    {sites : Set (H1PassivePointV1 k)}
    (F : H1BoundedIndependentFamilyRelativeV2 (α := α) (β := γ) a₁ Tin Rrad D₀' Λ O sites)
    (p : H1PassiveParameterV1 k),
    let P := H1PassiveParameterV1 k
    let Q := fun s : P => O s.1 s.2
    let z := fun s : P => (s,(0 : MPt))
    let Lam := Λ p.1 p.2
    ∀ {Out : IndependentOperatorTuple δ} {h : CalibratedAffineHom δ ι} {g₀ : CalibratedAffineHom ι δ}
      {root : H4OriginalRootAtEndpointV1 (α := β) Out 0}
      {R₀ : H4OriginalRootAtEndpointV1 (α := α) (Q p) 0}
      (leg : J6eFixedMarkLegData Lam Out (Q p)),
    IsIndependentOperatorObjectV2 Lam (Q p) →
    h4EndpointKeepsRootAtlasV1 F.base.rootAtlas (z p) R₀ →
    IsValidJ6eFixedMarkLegData Lam (Q p) Out g₀ h R₀ root leg.symm →
    Thm912RealizedLegAtV1 Lam Out (Q p) h g₀ root R₀ leg →
    let L := leg.symm
    ∃ (ht : L.cTo.affHom.base 0 = 0) (hf : L.cFrom.affHom.base 0 = 0),
    ∃ (n : ℕ) (R S : IndependentOperatorTuple (Fin n))
      (outer : Fin n → Fin L.m) (mid : Fin n → Fin L.n)
      (W : Fin L.m → Set P9Pt) (Z : Fin L.n → Set P9Pt)
      (P₁ P₂ : Fin L.m → Fin L.n → F1ZSym) (UR US : Fin n → Fin n → F1ZSym)
      (TR TS : Fin n → Fin n → Fin n → Fin n → F1ZSym),
      let cR : OpPhysicalComparison (Fin n) (Fin n) :=
        ⟨idCalibratedAffineHom (opToCalibratedAffine R), 1,
          fun a b q => L.cFrom.kOp (mid b) (outer b) (L.cTo.kOp (outer a) (mid b) q), TR,
          fun a b v => L.cFrom.FMod (mid b) (outer b) (L.cTo.FMod (outer a) (mid b) v)⟩
      let cS : OpPhysicalComparison (Fin n) (Fin n) :=
        ⟨idCalibratedAffineHom (opToCalibratedAffine S), 1,
          fun a b q => L.cTo.kOp (outer b) (mid b) (L.cFrom.kOp (mid a) (outer b) q), TS,
          fun a b v => L.cTo.FMod (outer b) (mid b) (L.cFrom.FMod (mid a) (outer b) v)⟩
      IsOpFiniteRefinementV2 L.srcObj R outer ∧ IsOpFiniteRefinementV2 L.tgtObj S mid ∧
      IsIndependentOperatorObjectV2 Lam R ∧ IsIndependentOperatorObjectV2 Lam S ∧
      (∀ b c,
        h4IsRoundtripUnitOnV1
          (h4RoundtripPhaseSideV1 L.srcObj L.tgtObj L.cTo.affHom L.cFrom.affHom W b c ∩
            opCompPhaseMap L.tgtObj L.cFrom.affHom c b ⁻¹'
              h4RoundtripPhaseSideV1 L.tgtObj L.srcObj L.cFrom.affHom L.cTo.affHom Z c b)
          (L.cFrom.kOp c b ∘ L.cTo.kOp b c) (P₁ b c) ∧
        h4IsRoundtripUnitOnV1
          (h4RoundtripPhaseSideV1 L.tgtObj L.srcObj L.cFrom.affHom L.cTo.affHom Z c b ∩
            opCompPhaseMap L.srcObj L.cTo.affHom b c ⁻¹'
              h4RoundtripPhaseSideV1 L.srcObj L.tgtObj L.cTo.affHom L.cFrom.affHom W b c)
          (L.cTo.kOp b c ∘ L.cFrom.kOp c b) (P₂ b c)) ∧
      OpNormalizedCompIsoV2 R R (h4IdOpComparison R 1) cR UR ∧
      OpNormalizedCompIsoV2 S S (h4IdOpComparison S 1) cS US ∧
      ∀ θ : SkySpinPoint, ∃ (a₀ b₀ : Fin n) (x y : ℂ × ℂ),
        let a := outer a₀
        let l := mid b₀
        let J := L.srcObj
        let I := L.tgtObj
        let A₀ := L.srcRef a
        let C₀ := L.cTo
        let b := C₀.affHom.base 0
        skySpinChart (J.modPatch a).1 (J.modPatch a).2 x = θ ∧
        h912ActualPhasePairV1 J I C₀ L.cFrom W Z a l x y ∧
        h912ActualModuleArrowV1 J I C₀ L.N1 (ht.symm ▸ L.N2) a l x y ∧
        h912ActualModuleArrowV1 I J L.cFrom L.N2 (hf.symm ▸ L.N1) l a y x ∧
        h912ActualIdentityV1 R cR UR a₀ x ∧ h912ActualIdentityV1 S cS US b₀ y ∧
        ∀ {Tag : Type} (label : Tag → α)
          {s : Tag → H1PassivePointV1 k} {r : Tag → H3ModQ}
          {B : Tag → Set (H1PassivePointV1 k)} {M : Tag → Set F1PhasePt}
          (ch : ∀ t, Thm912MovingModuleChartV1Projective F (label t) (s t) (r t) (B t) (M t))
          (Ω : Tag → Set P) (Tg Sg : Tag → Set H3ModQ)
          (χ : Tag → P → H3ModQ → H3ModQ) (f g : Tag → P → OpModSec → OpModSec)
          (Δ : Tag → Set P) (D₀ D₁ D₂ D₃ : Tag → Set F1PhasePt)
          (G H₀ : Tag → P → F1PhasePt → F1PhasePt) (A K₀' : Tag → P → F1ZSym → F1ZSym),
        let idx := fun t => F.base.rootAtlas.index (label t)
        let old := fun t (q : H3ModQ) =>
          let σ := (Q p).modPatch (idx t)
          skySpinChart σ.1 σ.2 (q 0,q 1)
        let ray := fun t (q : H3ModQ) => f1ContactToPhase (h912LegCoordV1 (Q p) (idx t) (q 0,q 1))
        let valid := fun t (q : H3ModQ) =>
          old t q = θ ∧ z p ∈ (ch t).Ω ∧ q ∈ Metric.ball (r t) (ch t).rV ∧
          p ∈ Ω t ∧ q ∈ Sg t ∧ p ∈ Δ t ∧ ray t q 1 ∈ D₃ t
        (∀ t, h912JoinedChartV1 (Ω t) (Tg t) (Sg t) (χ t) (f t) (g t)) →
        (∀ t, h912InverseEdgeV1 (Δ t) (D₀ t) (D₁ t) (D₂ t) (D₃ t) (G t) (H₀ t) (A t) (K₀' t)) →
        let reading := fun t (q : H3ModQ) =>
          h912ActualLabelV1 (Q p) J L.srcRef (idx t) a (q 0,q 1) x ∧
          h912LegReadingV1 (Q p) J I L.srcRef C₀ L.cFrom L.N1 (ht.symm ▸ L.N2)
            W Z (idx t) a l (q 0,q 1) x y R S cR cS UR US a₀ b₀ (P₁ a l) (P₂ a l)
            (D₂ t) (D₃ t) (G t p) (H₀ t p) (A t p) (K₀' t p)
        let tr := fun i j s => (Q s).tauMod 0 (idx i) (idx j)
        let std := fun i j s v => (ch i).iso (z s) (tr i j s ((ch j).isoInv (z s) v))
        let word := fun i j => h912JoinedWordV1 (f i) (std i j) (g j)
        let dom := fun i => h912JoinedDomainV1 (Tg i) (χ i)
        let D := fun i j => f1ZProd 0 0
          (C₀.kOp a l (f1ZProd 0 0 ((Q p).COp A₀ (idx i) (idx j))
            (f1ZAdjoint 0 ((Q p).COp A₀ A₀ (idx j))))) (C₀.TOp a a l l)
        let KOp := fun i => (C₀.kOp a l ∘ (Q p).phiOp A₀ (idx i)) ∘ A i p
        let Fm := fun i => C₀.FMod a l ∘ (Q p).tauMod 0 A₀ (idx i)
        let fromStd := fun i => Fm i ∘ (ch i).isoInv (z p) ∘ g i p
        (∀ i q, valid i q → reading i q) ∧
        ∀ i j k' q r' u, valid i q → valid j r' → valid k' u →
        let φ' := K₀' i p ∘ (Q p).phiOp (idx i) (idx j) ∘ A j p
        let C' := K₀' i p ((Q p).COp (idx i) (idx j) (idx k'))
        let act := h912RechartActV1 (Q p) 0 (idx i) (A i p)
        ∀ X₀ ∈ 𝓝 q, ∀ Y₀ ∈ 𝓝 r', ∀ L₀ ∈ 𝓝 (![x.1,x.2] : H3ModQ),
        ∀ K₀ ∈ 𝓝 (![y.1,y.2] : H3ModQ),
        ∃ (T N : Set F1PhasePt) (X X' H K Xi Ki : Set H3ModQ) (Rv : OpModSec → OpModSec),
          let Yi := dom i Xi p
          let Yj := dom j X' p
          let toStd := f i p ∘ (ch i).iso (z p) ∘ Rv
          let actual := fun v => I.modAct b l (D i j) (I.tauMod b l l (fromStd j v))
          (IsOpen X ∧ X ⊆ X₀ ∧ IsOpen X' ∧ X' ⊆ Y₀ ∧
           IsOpen H ∧ H ⊆ L₀ ∧ IsOpen K ∧ K ⊆ K₀ ∧
           IsOpen Xi ∧ Xi ⊆ X ∧ IsOpen Ki ∧ Ki ⊆ K ∧ q ∈ Xi ∧ r' ∈ X' ∧
           (![x.1,x.2] : H3ModQ) ∈ H ∧ (![y.1,y.2] : H3ModQ) ∈ Ki ∧
           IsOpen Yi ∧ χ i p '' Yi = Xi ∧ IsOpen Yj ∧ χ j p '' Yj = X') ∧
          (∀ d : ℂ, d ≠ 0 → G i p (ray i q d) ∈ N ∧
            f1ContactToPhase (h912LegCoordV1 I l y) d ∈ T) ∧
          (IsOpen T ∧ f1IsConic T ∧ IsOpen N ∧ f1IsConic N ∧
           T ⊆ opCompD3 J I C₀.affHom a a a l l l ∧
           OpModDomLiftsInto I b l T (h1SymbolCone K) ∧
           OpModOvPair (Q p) 0 (idx i) (idx j) (h1SymbolCone X') (h1SymbolCone X)) ∧
          g5IsNormalizedUnitary T (D i j) ∧ g5IsNormalizedUnitary T (D j k') ∧
          g5IsNormalizedUnitary T (D i k') ∧ g5IsNormalizedUnitary N C' ∧
          (∀ d v, f1ZIsAnalytic d (D₂ j) v → f1ZIsAnalytic d N (φ' v) ∧
            f1ZEqOn T (KOp i (φ' v)) (g5Ad (D i j) d (I.phiOp l l (KOp j v)))) ∧
          g5SatisfiesBothAssocDescent T (KOp i) (I.phiOp l l) (D i j) (D j k') (D i k')
            (I.COp l l l) C' ∧
          h4IsOpModSemiOn N (h1SymbolCone X) (h1SymbolCone K) act (I.modAct b l) (KOp i) (Fm i) ∧
          (∀ d v, opModIsAnalytic d (h1SymbolCone X') v →
            opModEqOn (h1SymbolCone K) (Fm i (tr i j p v))
              (I.modAct b l (D i j) (I.tauMod b l l (Fm j v)))) ∧
          (∀ d v, opModIsAnalytic d (h1SymbolCone X) v →
            opModEqOn (h1SymbolCone X) (act C' v) ((Q p).modAct 0 (idx i)
              ((Q p).COp (idx i) (idx j) (idx k')) v)) ∧
          h912JoinedMapV1 Yi Ki toStd ∧ h912JoinedMapV1 Ki Yi (fromStd i) ∧
          h912JoinedInverseV1 Ki toStd (fromStd i) ∧ h912JoinedInverseV1 Yi (fromStd i) toStd ∧
          (∀ d v, opModIsAnalytic d (h1SymbolCone Xi) v →
            opModEqOn (h1SymbolCone Yi) (toStd (Fm i v)) (f i p ((ch i).iso (z p) v))) ∧
          (∀ d v, opModIsAnalytic d (h1SymbolCone Yj) v →
            opModIsAnalytic d (h1SymbolCone Ki) (actual v) ∧
            opModIsAnalytic d (h1SymbolCone Yi) (word i j p v) ∧
            opModEqOn (h1SymbolCone Yi) (toStd (actual v)) (word i j p v)) ∧
          ∀ Ω₀ : Set P, p ∈ Ω₀ → h912JoinedOpenV1 Ω₀ (Tg i) (χ i) X₀ →
          h912JoinedEdgeV1 Ω₀ X₀ Y₀ (Tg j) (dom i X₀) (dom j Y₀) (χ j)
            (f i) (f j) (g j) (std i j) →
          ∀ w ∈ Yi, ∃ Δ' Z', IsOpen Δ' ∧ p ∈ Δ' ∧ Δ' ⊆ Ω₀ ∧ IsOpen Z' ∧ w ∈ Z' ∧
            Z' ⊆ Yi ∧ (∀ s ∈ Δ', Z' ⊆ dom i X₀ s) ∧
            ∀ d v, h4JointModuleFamilyV1 Δ' Y₀ d v →
              let input := fun s => f j s (v s)
              let right := fun s => f i s (std i j s (v s))
              opModEqOn (h1SymbolCone Z') (toStd (actual (input p))) (word i j p (input p)) ∧
              opModEqOn (h1SymbolCone Z') (toStd (actual (input p))) (right p) ∧
              h912JoinedEquationV1 Δ' Z' d (fun s => word i j s (input s)) right

end ProjectiveTwistorEinsteinGerms.Cards
end
