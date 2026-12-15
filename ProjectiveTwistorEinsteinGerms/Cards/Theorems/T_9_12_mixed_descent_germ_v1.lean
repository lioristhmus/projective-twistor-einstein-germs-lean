module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_actual_leg_windows_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_local_operator_edges_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_recharted_module_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4_rooted_physical_comparison_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4_op_equivalence_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_g_5_physical_op_lifts_v1

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Set Filter
open scoped Topology Matrix

/-- H.4, J.6. At one marked point of the actual comparison, read the
three old labels in their own charts. Use one pair of physical labels a,l
throughout. For two prescribed inverse edges at the old rays, produce open
phase and module tests containing the marked rays at every nonzero height.
The same units implement operator and module descent with both associators.
The claim is in each fibre, with arbitrarily small angular neighbourhoods. -/
def T_9_12_mixed_descent_germ_v1 : Prop :=
  ∀ {E E' ι κ δ α β : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup E'] [NormedSpace ℂ E']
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
      {p' : E'} {Ω' : Set E'} {S' U' P W' : Set F1PhasePt}
      {Gj Hj : E' → F1PhasePt → F1PhasePt} {Aj kj : E' → F1ZSym → F1ZSym},
    h912InverseEdgeV1 Ω S U V W Gi Hi Ai ki → p ∈ Ω →
    f1ContactToPhase (h912LegCoordV1 O i u) 1 ∈ W →
    h912InverseEdgeV1 Ω' S' U' P W' Gj Hj Aj kj → p' ∈ Ω' →
    f1ContactToPhase (h912LegCoordV1 O j v) 1 ∈ W' →
    ∀ X₀ ∈ 𝓝 (![u.1,u.2] : H3ModQ), ∀ Y₀ ∈ 𝓝 (![v.1,v.2] : H3ModQ),
    ∀ L₀ ∈ 𝓝 (![x.1,x.2] : H3ModQ), ∀ K₀ ∈ 𝓝 (![y.1,y.2] : H3ModQ),
    let A := r a
    let Θ (s t : ι) := f1ContactSymplect (O.phiY s t) (O.cY s t)
    let Φ := opCompPhaseMap J L.affHom a l
    let χ := f1ContactSymplect (I.phiY l l) (I.cY l l)
    let b := L.affHom.base 0
    let R (s t : ι) := f1ZProd 0 0 (O.COp A s t) (f1ZAdjoint 0 (O.COp A A t))
    let D (s t : ι) := f1ZProd 0 0 (L.kOp a l (R s t)) (L.TOp a a l l)
    let K₁ := (L.kOp a l ∘ O.phiOp A i) ∘ Ai p
    let K₂ := (L.kOp a l ∘ O.phiOp A j) ∘ Aj p'
    let G₁ := L.FMod a l ∘ O.tauMod 0 A i
    let G₂ := L.FMod a l ∘ O.tauMod 0 A j
    let φ' := ki p ∘ O.phiOp i j ∘ Aj p'
    let C' := ki p (O.COp i j k)
    let τ' := O.tauMod 0 i j
    let act₁ := h912RechartActV1 O 0 i (Ai p)
    let act₂ := h912RechartActV1 O 0 j (Aj p')
    ∃ (Y Z N M T : Set F1PhasePt) (X X' H K : Set H3ModQ),
      let X₁ := h1SymbolCone X
      let X₂ := h1SymbolCone X'
      let Z₁ := h1SymbolCone H
      let W₁ := h1SymbolCone K
      (∀ d : ℂ, d ≠ 0 →
        let q := f1ContactToPhase (h912LegCoordV1 O i u) d
        let q' := f1ContactToPhase (h912LegCoordV1 O j v) d
        q ∈ Y ∧ Gi p q ∈ N ∧ q' ∈ Z ∧ Gj p' q' ∈ P ∧
        f1ContactToPhase (h912LegCoordV1 J a x) d ∈ M ∧
        f1ContactToPhase (h912LegCoordV1 I l y) d ∈ T ∧
        (u,d) ∈ X₁ ∧ (v,d) ∈ X₂ ∧ (x,d) ∈ Z₁ ∧ (y,d) ∈ W₁) ∧
      (IsOpen X ∧ X ⊆ X₀ ∧ IsOpen X' ∧ X' ⊆ Y₀ ∧
       IsOpen H ∧ H ⊆ L₀ ∧ IsOpen K ∧ K ⊆ K₀) ∧
      (IsOpen Y ∧ f1IsConic Y ∧ Y ⊆ O.O3Op i j k ∧ Y ⊆ W ∧
       IsOpen Z ∧ f1IsConic Z ∧ Z ⊆ O.UOp j ∧ Z ⊆ W' ∧ MapsTo (Θ i j) Y Z ∧
       IsOpen N ∧ f1IsConic N ∧ N ⊆ V ∧ MapsTo (Gi p) Y N ∧ MapsTo (Hi p) N Y ∧
       IsOpen P ∧ f1IsConic P ∧ MapsTo (Gj p') Z P ∧ f1IsSheafLocalOpMap P Z (Aj p') (Gj p') ∧
       IsOpen M ∧ f1IsConic M ∧ M ⊆ J.O3Op a a a ∧ M ⊆ J.UOp a ∧
       M ⊆ O.O4Op A i j k ∩ O.O4Op A A j k ∩ O.O4Op A A A k ∧
       M ⊆ O.O3Op A j k ∩ O.O3Op A A k ∧
       MapsTo (Θ A i) M Y ∧ MapsTo (Θ A j) M Z ∧ MapsTo (Θ A A) M M ∧
       IsOpen T ∧ f1IsConic T ∧ T ⊆ opCompDtgt J I L.affHom a l ∧
       T ⊆ opCompDov J I L.affHom a a l l ∧ T ⊆ opCompD3 J I L.affHom a a a l l l ∧
       MapsTo Φ T M ∧ MapsTo χ T T ∧ ContinuousOn Φ T ∧
       (∀ q ∈ T, ∀ d : ℂ, d ≠ 0 → Φ (q.1,d • q.2) = ((Φ q).1,d • (Φ q).2)) ∧
       ∀ q ∈ T, Φ (χ q) = Θ A A (Φ q)) ∧
      (OpModDomLiftsInto O 0 i Y X₁ ∧ OpModDomLiftsInto O 0 j Z X₂ ∧
       OpModDomLiftsInto O 0 A M Z₁ ∧ OpModDomLiftsInto J 0 a M Z₁ ∧
       OpModDomLiftsInto I b l T W₁ ∧
       OpModOvPair O 0 i j X₂ X₁ ∧ OpModOvPair O 0 A i X₁ Z₁ ∧
       OpModOvPair O 0 A j X₂ Z₁ ∧ OpModOvPair O 0 A A Z₁ Z₁ ∧ OpModOvPair J 0 a a Z₁ Z₁ ∧
       Z₁ ⊆ opModDom3 O 0 A i j ∧ Z₁ ⊆ opModDom3 O 0 A A j ∧
       OpCompModBiPair J I L.affHom a l Z₁ W₁ ∧ OpModOvPair I b l l W₁ W₁ ∧
       W₁ ⊆ opCompModDovV2 J I L.affHom a a l l ∧
       ∀ pt ∈ W₁, ∀ q : ℂ × ℂ,
         AtlasMapsTo J.OY J.phiY I.OY I.phiY L.affHom.Vsrc L.affHom.f
           (J.Q 0 (J.modPatch a).1 (J.modPatch a).2 q)
           (I.Q b (I.modPatch l).1 (I.modPatch l).2 pt.1) →
         (p1p1Coord (J.modPatch a) (J.modPatch a) q,pt.2) ∈ Z₁) ∧
      g5IsNormalizedUnitary T (D i j) ∧ g5IsNormalizedUnitary T (D j k) ∧
      g5IsNormalizedUnitary T (D i k) ∧ g5IsNormalizedUnitary N C' ∧
      (∀ d z, f1ZIsAnalytic d Y z →
        f1ZEqOn T (K₁ (ki p z)) (L.kOp a l (O.phiOp A i z))) ∧
      (∀ d z, f1ZIsAnalytic d P z →
        f1ZIsAnalytic d N (φ' z) ∧
        f1ZEqOn T (K₁ (φ' z)) (g5Ad (D i j) d (I.phiOp l l (K₂ z)))) ∧
      g5SatisfiesBothAssocDescent T K₁ (I.phiOp l l) (D i j) (D j k) (D i k) (I.COp l l l) C' ∧
      h4IsOpModSemiOn N X₁ W₁ act₁ (I.modAct b l) K₁ G₁ ∧
      (∀ d z, opModIsAnalytic d X₂ z →
        opModEqOn W₁ (G₁ (τ' z)) (I.modAct b l (D i j) (I.tauMod b l l (G₂ z)))) ∧
      (∀ d w, opModIsAnalytic d X₁ w →
        opModEqOn X₁ (act₁ C' w) (O.modAct 0 i (O.COp i j k) w)) ∧
      ∀ h d z w, f1ZIsAnalytic h P z → opModIsAnalytic d X₂ w →
        opModEqOn X₁ (τ' (act₂ z w)) (act₁ (φ' z) (τ' w))

end ProjectiveTwistorEinsteinGerms.Cards
end
