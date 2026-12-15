module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_realized_leg_at_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_joined_standards_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_chosen_straightening_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_g_5_physical_op_lifts_v1

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 5000
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Set Filter
open scoped Topology Matrix

/-- H.4 and J.6. Read the same actual comparison, with its actual overlap
unit, in two of the transported standard charts. The old labels may all
differ. First take the descent tests, then the smaller output reading of
the chosen leg. Its inverse coordinates cancel on the latter tests. The
resulting word is the one used in the jointly analytic edge and triangle
laws. No regularity of a parameter-dependent choice of legs is assumed. -/
def T_9_12_leg_descent_v1 : Prop :=
  ∀ {E ι κ δ α β : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [Fintype κ] [Fintype α] [Fintype β] {Λ : ℂ}
    {O : IndependentOperatorTuple ι} {J : IndependentOperatorTuple κ}
    {I : IndependentOperatorTuple δ} {r : κ → ι}
    {L : OpPhysicalComparison κ δ} {B : OpPhysicalComparison δ κ}
    {rs : MPt → κ → H3ModQ → Prop} {rt : MPt → δ → H3ModQ → Prop}
    {Cs : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => J) (fun _ => (0 : MPt)) rs}
    {Ct : H1SlitProjectiveCalibrationAtlasV1 (α := β) (fun _ => I) (fun _ => L.affHom.base 0) rt}
    {ρ : ℝ} {e : Point → Matrix Index Index ℂ} {f g : Point → Point}
    {U₀ : κ → Set P9Pt} {V₀ : δ → Set P9Pt},
    IsIndependentOperatorObjectV2 Λ O → IsIndependentOperatorObjectV2 Λ J →
    IsIndependentOperatorObjectV2 Λ I → IsOpFiniteRefinementV2 O J r →
    IsRootedOpPhysicalComparisonV1 J I ρ e f g L Cs Ct → L.affHom.base 0 = 0 →
    ∀ (i j k : ι) (a : κ) (l : δ) (u v w x y : ℂ × ℂ),
    h912ActualLabelV1 O J r i a u x →
    h912ActualPhasePairV1 J I L B U₀ V₀ a l x y →
    h912ActualModuleArrowV1 J I L Cs Ct a l x y →
    P1P1Same (O.modPatch i).1 (O.modPatch i).2 u (O.modPatch j).1 (O.modPatch j).2 v →
    P1P1Same (O.modPatch i).1 (O.modPatch i).2 u (O.modPatch k).1 (O.modPatch k).2 w →
    (v,1) ∈ O.modDom 0 j → (w,1) ∈ O.modDom 0 k →
    ∀ {p : E} {Ω : Set E} {S U V W : Set F1PhasePt}
      {Gi Hi : E → F1PhasePt → F1PhasePt} {Ai ki : E → F1ZSym → F1ZSym}
      {Ω' : Set E} {S' U' P W' : Set F1PhasePt}
      {Gj Hj : E → F1PhasePt → F1PhasePt} {Aj kj : E → F1ZSym → F1ZSym},
    h912InverseEdgeV1 Ω S U V W Gi Hi Ai ki → p ∈ Ω →
    f1ContactToPhase (h912LegCoordV1 O i u) 1 ∈ W →
    h912InverseEdgeV1 Ω' S' U' P W' Gj Hj Aj kj → p ∈ Ω' →
    f1ContactToPhase (h912LegCoordV1 O j v) 1 ∈ W' →
    ∀ {n : ℕ} (R₁ R₂ : IndependentOperatorTuple (Fin n))
      (cR cS : OpPhysicalComparison (Fin n) (Fin n))
      (UR US : Fin n → Fin n → F1ZSym) (a₀ b₀ : Fin n) (P₁ P₂ : F1ZSym),
    h912LegReadingV1 O J I r L B Cs Ct U₀ V₀ i a l u x y R₁ R₂ cR cS UR US
      a₀ b₀ P₁ P₂ V W (Gi p) (Hi p) (Ai p) (ki p) →
    ∀ {ui uj : ℂ × ℂ} {Vi Vj : Set H3ModQ} {ri ti rj tj : ℝ}
      {Fi Fj : F1PhasePt → F1PhasePt} {si sj : F1ZSym → F1ZSym}
      {ei ei' ej ej' : OpModSec → OpModSec},
    H1ChosenStraighteningV1 O 0 i ui Vi ri ti Fi si ei ei' →
    H1ChosenStraighteningV1 O 0 j uj Vj rj tj Fj sj ej ej' →
    (![u.1,u.2] : H3ModQ) ∈ Vi → (![v.1,v.2] : H3ModQ) ∈ Vj →
    ∀ {Ωi Ωj : Set E} {Ti Tj Si Sj : Set H3ModQ} {χi χj : E → H3ModQ → H3ModQ}
      {Bi Ci Bj Cj : E → OpModSec → OpModSec},
    h912JoinedChartV1 Ωi Ti Si χi Bi Ci → h912JoinedChartV1 Ωj Tj Sj χj Bj Cj →
    p ∈ Ωi → p ∈ Ωj → (![u.1,u.2] : H3ModQ) ∈ Si → (![v.1,v.2] : H3ModQ) ∈ Sj →
    ∀ X₀ ∈ 𝓝 (![u.1,u.2] : H3ModQ), ∀ Y₀ ∈ 𝓝 (![v.1,v.2] : H3ModQ),
    ∀ L₀ ∈ 𝓝 (![x.1,x.2] : H3ModQ), ∀ K₀ ∈ 𝓝 (![y.1,y.2] : H3ModQ),
    let A := r a
    let b := L.affHom.base 0
    let R (s t : ι) := f1ZProd 0 0 (O.COp A s t) (f1ZAdjoint 0 (O.COp A A t))
    let D (s t : ι) := f1ZProd 0 0 (L.kOp a l (R s t)) (L.TOp a a l l)
    let K₁ := (L.kOp a l ∘ O.phiOp A i) ∘ Ai p
    let K₂ := (L.kOp a l ∘ O.phiOp A j) ∘ Aj p
    let G₁ := L.FMod a l ∘ O.tauMod 0 A i
    let G₂ := L.FMod a l ∘ O.tauMod 0 A j
    let φ' := ki p ∘ O.phiOp i j ∘ Aj p
    let C' := ki p (O.COp i j k)
    let τ' := O.tauMod 0 i j
    let act₁ := h912RechartActV1 O 0 i (Ai p)
    let old := ei ∘ τ' ∘ ej'
    let fromJ := G₂ ∘ ej' ∘ Cj p
    let word := Bi p ∘ old ∘ Cj p
    ∃ (T N : Set F1PhasePt) (X X' H K Xi Ki : Set H3ModQ) (Rv : OpModSec → OpModSec),
      let Yi := h912JoinedDomainV1 Ti χi Xi p
      let Yj := h912JoinedDomainV1 Tj χj X' p
      let toStd := Bi p ∘ ei ∘ Rv
      let fromStd := G₁ ∘ ei' ∘ Ci p
      let actual := fun z => I.modAct b l (D i j) (I.tauMod b l l (fromJ z))
      (IsOpen X ∧ X ⊆ X₀ ∧ IsOpen X' ∧ X' ⊆ Y₀ ∧
       IsOpen H ∧ H ⊆ L₀ ∧ IsOpen K ∧ K ⊆ K₀ ∧
       IsOpen Xi ∧ Xi ⊆ X ∧ IsOpen Ki ∧ Ki ⊆ K ∧
       (![u.1,u.2] : H3ModQ) ∈ Xi ∧ (![v.1,v.2] : H3ModQ) ∈ X' ∧
       (![x.1,x.2] : H3ModQ) ∈ H ∧ (![y.1,y.2] : H3ModQ) ∈ Ki ∧
       IsOpen Yi ∧ χi p '' Yi = Xi ∧ IsOpen Yj ∧ χj p '' Yj = X') ∧
      (∀ d : ℂ, d ≠ 0 →
        Gi p (f1ContactToPhase (h912LegCoordV1 O i u) d) ∈ N ∧
        f1ContactToPhase (h912LegCoordV1 I l y) d ∈ T) ∧
      (IsOpen T ∧ f1IsConic T ∧ IsOpen N ∧ f1IsConic N ∧
       T ⊆ opCompD3 J I L.affHom a a a l l l ∧
       OpModDomLiftsInto I b l T (h1SymbolCone K) ∧
       OpModOvPair O 0 i j (h1SymbolCone X') (h1SymbolCone X)) ∧
      g5IsNormalizedUnitary T (D i j) ∧ g5IsNormalizedUnitary T (D j k) ∧
      g5IsNormalizedUnitary T (D i k) ∧ g5IsNormalizedUnitary N C' ∧
      (∀ d z, f1ZIsAnalytic d P z →
        f1ZIsAnalytic d N (φ' z) ∧
        f1ZEqOn T (K₁ (φ' z)) (g5Ad (D i j) d (I.phiOp l l (K₂ z)))) ∧
      g5SatisfiesBothAssocDescent T K₁ (I.phiOp l l) (D i j) (D j k) (D i k) (I.COp l l l) C' ∧
      h4IsOpModSemiOn N (h1SymbolCone X) (h1SymbolCone K) act₁ (I.modAct b l) K₁ G₁ ∧
      (∀ d z, opModIsAnalytic d (h1SymbolCone X') z →
        opModEqOn (h1SymbolCone K) (G₁ (τ' z)) (I.modAct b l (D i j) (I.tauMod b l l (G₂ z)))) ∧
      (∀ d z, opModIsAnalytic d (h1SymbolCone X) z →
        opModEqOn (h1SymbolCone X) (act₁ C' z) (O.modAct 0 i (O.COp i j k) z)) ∧
      h912JoinedMapV1 Yi Ki toStd ∧ h912JoinedMapV1 Ki Yi fromStd ∧
      h912JoinedInverseV1 Ki toStd fromStd ∧ h912JoinedInverseV1 Yi fromStd toStd ∧
      (∀ d z, opModIsAnalytic d (h1SymbolCone Xi) z →
        opModEqOn (h1SymbolCone Yi) (toStd (G₁ z)) (Bi p (ei z))) ∧
      ∀ d z, opModIsAnalytic d (h1SymbolCone Yj) z →
        opModIsAnalytic d (h1SymbolCone Ki) (actual z) ∧
        opModIsAnalytic d (h1SymbolCone Yi) (word z) ∧
        opModEqOn (h1SymbolCone Yi) (toStd (actual z)) (word z)

end ProjectiveTwistorEinsteinGerms.Cards
end
