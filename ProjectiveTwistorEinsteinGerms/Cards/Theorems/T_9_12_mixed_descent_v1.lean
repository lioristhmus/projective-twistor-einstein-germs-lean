module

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

/-- H.4 and J.6, fibrewise descent on every compatible conic restriction.
The old labels i,j,k need not be the ancestors of the actual source labels
a,b,c. Transport source symbols by ki, pull them back by Ai, and keep
the source module sections. The ordered product of the transported old
comparison unit with the actual leg unit implements all three equations.
No existence of the testing windows or regularity of the choice of leg
in a parameter is asserted here. -/
def T_9_12_mixed_descent_v1 : Prop :=
  ∀ {E ι κ δ α β : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [Fintype κ] [Fintype α] [Fintype β] {Λ : ℂ}
    {O : IndependentOperatorTuple ι} {J : IndependentOperatorTuple κ}
    {I : IndependentOperatorTuple δ} {r : κ → ι} {L : OpPhysicalComparison κ δ}
    {rs : MPt → κ → H3ModQ → Prop} {rt : MPt → δ → H3ModQ → Prop}
    {Cs : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => J) (fun _ => (0 : MPt)) rs}
    {Ct : H1SlitProjectiveCalibrationAtlasV1 (α := β) (fun _ => I) (fun _ => L.affHom.base 0) rt}
    {ρ : ℝ} {e : Point → Matrix Index Index ℂ} {u v : Point → Point},
    IsIndependentOperatorObjectV2 Λ O → IsIndependentOperatorObjectV2 Λ J →
    IsIndependentOperatorObjectV2 Λ I → IsOpFiniteRefinementV2 O J r →
    IsRootedOpPhysicalComparisonV1 J I ρ e u v L Cs Ct →
    ∀ (i j k : ι) (a b c : κ) (l m n : δ)
      {p : E} {Ω : Set E} {S U V W : Set F1PhasePt}
      {Gi Hi : E → F1PhasePt → F1PhasePt} {Ai ki : E → F1ZSym → F1ZSym}
      (Gj : F1PhasePt → F1PhasePt) (Aj : F1ZSym → F1ZSym),
    h912InverseEdgeV1 Ω S U V W Gi Hi Ai ki → p ∈ Ω →
    let A := r a
    let B := r b
    let C := r c
    let Θ (s t : ι) := f1ContactSymplect (O.phiY s t) (O.cY s t)
    let Φ := opCompPhaseMap J L.affHom a l
    let Ψ := opCompPhaseMap J L.affHom b m
    let χ := f1ContactSymplect (I.phiY l m) (I.cY l m)
    let x := L.affHom.base 0
    let R (s t d f : ι) := f1ZProd 0 0 (O.COp s d f) (f1ZAdjoint 0 (O.COp s t f))
    let D₁₂ := f1ZProd 0 0 (L.kOp a l (R A B i j)) (L.TOp a b l m)
    let D₂₃ := f1ZProd 0 0 (L.kOp b m (R B C j k)) (L.TOp b c m n)
    let D₁₃ := f1ZProd 0 0 (L.kOp a l (R A C i k)) (L.TOp a c l n)
    let K₁ := (L.kOp a l ∘ O.phiOp A i) ∘ Ai p
    let K₂ := (L.kOp b m ∘ O.phiOp B j) ∘ Aj
    let G₁ := L.FMod a l ∘ O.tauMod 0 A i
    let G₂ := L.FMod b m ∘ O.tauMod 0 B j
    let φ' := ki p ∘ O.phiOp i j ∘ Aj
    let C' := ki p (O.COp i j k)
    let τ' := O.tauMod 0 i j
    let act₁ := h912RechartActV1 O 0 i (Ai p)
    let act₂ := h912RechartActV1 O 0 j Aj
    ∀ (Y Z N P M H T F : Set F1PhasePt),
    IsOpen Y → f1IsConic Y → Y ⊆ O.O3Op i j k → Y ⊆ W →
    IsOpen Z → f1IsConic Z → Z ⊆ O.UOp j → MapsTo (Θ i j) Y Z →
    IsOpen N → f1IsConic N → N ⊆ V → MapsTo (Gi p) Y N → MapsTo (Hi p) N Y →
    IsOpen P → f1IsConic P → MapsTo Gj Z P → f1IsSheafLocalOpMap P Z Aj Gj →
    IsOpen M → f1IsConic M → M ⊆ J.O3Op a b c →
    M ⊆ O.O4Op A i j k ∩ O.O4Op A B j k ∩ O.O4Op A B C k →
    IsOpen H → f1IsConic H → H ⊆ J.UOp b → H ⊆ O.O3Op B j k ∩ O.O3Op B C k →
    MapsTo (Θ A i) M Y → MapsTo (Θ B j) H Z → MapsTo (Θ A B) M H →
    IsOpen T → f1IsConic T → T ⊆ opCompDtgt J I L.affHom a l →
    IsOpen F → f1IsConic F → F ⊆ opCompDtgt J I L.affHom b m →
    T ⊆ opCompDov J I L.affHom a b l m → F ⊆ opCompDov J I L.affHom b c m n →
    T ⊆ opCompDov J I L.affHom a c l n → T ⊆ opCompD3 J I L.affHom a b c l m n →
    MapsTo Φ T M → MapsTo Ψ F H → MapsTo χ T F →
    ContinuousOn Ψ F →
    (∀ q ∈ F, ∀ d : ℂ, d ≠ 0 → Ψ (q.1,d • q.2) = ((Ψ q).1,d • (Ψ q).2)) →
    (∀ q ∈ T, Ψ (χ q) = Θ A B (Φ q)) →
    g5IsNormalizedUnitary T D₁₂ ∧ g5IsNormalizedUnitary F D₂₃ ∧
    g5IsNormalizedUnitary T D₁₃ ∧ g5IsNormalizedUnitary N C' ∧
    (∀ d z, f1ZIsAnalytic d Y z →
      f1ZEqOn T (K₁ (ki p z)) (L.kOp a l (O.phiOp A i z))) ∧
    (∀ d z, f1ZIsAnalytic d P z →
      f1ZIsAnalytic d N (φ' z) ∧
      f1ZEqOn T (K₁ (φ' z)) (g5Ad D₁₂ d (I.phiOp l m (K₂ z)))) ∧
    g5SatisfiesBothAssocDescent T K₁ (I.phiOp l m) D₁₂ D₂₃ D₁₃ (I.COp l m n) C' ∧
    ∀ (X₁ X₂ Z₁ Z₂ W₁ W₂ : Set ((ℂ × ℂ) × ℂ)),
    OpModDomLiftsInto O 0 i Y X₁ → OpModDomLiftsInto O 0 j Z X₂ →
    OpModDomLiftsInto O 0 A M Z₁ → OpModDomLiftsInto J 0 a M Z₁ →
    OpModDomLiftsInto I x l T W₁ →
    OpModOvPair O 0 i j X₂ X₁ → OpModOvPair O 0 A i X₁ Z₁ →
    OpModOvPair O 0 B j X₂ Z₂ → OpModOvPair O 0 A j X₂ Z₁ →
    OpModOvPair O 0 A B Z₂ Z₁ → OpModOvPair J 0 a b Z₂ Z₁ →
    Z₁ ⊆ opModDom3 O 0 A i j → Z₁ ⊆ opModDom3 O 0 A B j →
    OpCompModPair J I L.affHom a l Z₁ W₁ → OpCompModPair J I L.affHom b m Z₂ W₂ →
    OpModOvPair I x l m W₂ W₁ → W₁ ⊆ opCompModDovV2 J I L.affHom a b l m →
    (∀ pt ∈ W₁, ∀ q : ℂ × ℂ,
      AtlasMapsTo J.OY J.phiY I.OY I.phiY L.affHom.Vsrc L.affHom.f
        (J.Q 0 (J.modPatch a).1 (J.modPatch a).2 q)
        (I.Q x (I.modPatch l).1 (I.modPatch l).2 pt.1) →
      (p1p1Coord (J.modPatch a) (J.modPatch b) q,pt.2) ∈ Z₂) →
    h4IsOpModSemiOn N X₁ W₁ act₁ (I.modAct x l) K₁ G₁ ∧
    (∀ d z, opModIsAnalytic d X₂ z →
      opModEqOn W₁ (G₁ (τ' z)) (I.modAct x l D₁₂ (I.tauMod x l m (G₂ z)))) ∧
    (∀ d w, opModIsAnalytic d X₁ w →
      opModEqOn X₁ (act₁ C' w) (O.modAct 0 i (O.COp i j k) w)) ∧
    ∀ h d z w, f1ZIsAnalytic h P z → opModIsAnalytic d X₂ w →
      opModEqOn X₁ (τ' (act₂ z w)) (act₁ (φ' z) (τ' w))

end ProjectiveTwistorEinsteinGerms.Cards
end
