module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_actual_leg_windows_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_local_operator_edges_v1

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Set Filter
open scoped Topology Matrix

/-- H.4 and J.6. Open the actual leg together with an old change of
label and the transverse quantization at the specified point. The
intermediate cone works for both the original action and its restriction.
Keep both unit domains and all nonzero scales. Prior open restrictions
can for instance come from the two separate diagonal refinements. -/
def T_9_12_actual_transfer_domains_v1 : Prop :=
  ∀ {E ι κ δ α β : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [Fintype κ] [Fintype α] [Fintype β] {Λ : ℂ}
    {O : IndependentOperatorTuple ι} {J : IndependentOperatorTuple κ}
    {I : IndependentOperatorTuple δ} {r : κ → ι}
    {c : OpPhysicalComparison κ δ} {d : OpPhysicalComparison δ κ}
    {rs : MPt → κ → H3ModQ → Prop} {rt : MPt → δ → H3ModQ → Prop}
    {Cs : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => J) (fun _ => (0 : MPt)) rs}
    {Ct : H1SlitProjectiveCalibrationAtlasV1 (α := β) (fun _ => I) (fun _ => c.affHom.base 0) rt}
    {W : κ → Set P9Pt} {Z : δ → Set P9Pt}
    {i : ι} {a : κ} {b : δ} {u v w : ℂ × ℂ}
    {B : Set E} {S U V D : Set F1PhasePt} {p : E}
    {G H : E → F1PhasePt → F1PhasePt} {A k : E → F1ZSym → F1ZSym},
    IsIndependentOperatorObjectV2 Λ O → IsIndependentOperatorObjectV2 Λ J →
    IsIndependentOperatorObjectV2 Λ I → IsOpFiniteRefinementV2 O J r →
    c.affHom.base 0 = 0 →
    h912ActualLabelV1 O J r i a u v →
    h912ActualPhasePairV1 J I c d W Z a b v w →
    h912ActualModuleArrowV1 J I c Cs Ct a b v w →
    h912InverseEdgeV1 B S U V D G H A k → p ∈ B →
    f1ContactToPhase (h912LegCoordV1 O i u) 1 ∈ D →
    ∀ (M₀ T₀ : Set F1PhasePt),
    IsOpen M₀ → f1IsConic M₀ → f1ContactToPhase (h912LegCoordV1 J a v) 1 ∈ M₀ →
    IsOpen T₀ → f1IsConic T₀ → f1ContactToPhase (h912LegCoordV1 I b w) 1 ∈ T₀ →
    ∀ X₀ ∈ 𝓝 (![u.1,u.2] : H3ModQ), ∀ L₀ ∈ 𝓝 (![v.1,v.2] : H3ModQ),
    ∀ K₀ ∈ 𝓝 (![w.1,w.2] : H3ModQ),
    let l := r a
    let θ := f1ContactSymplect (O.phiY l i) (O.cY l i)
    let Φ := opCompPhaseMap J c.affHom a b
    let Ψ := opCompPhaseMap I d.affHom b a
    let Source := h4RoundtripPhaseSideV1 J I c.affHom d.affHom W a b
    let Target := h4RoundtripPhaseSideV1 I J d.affHom c.affHom Z b a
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
      M ⊆ M₀ ∧ M ⊆ O.OOp l i ∧ T ⊆ T₀ ∧
      M ⊆ opCompDtgt I J d.affHom b a ∧ T ⊆ opCompDtgt J I c.affHom a b ∧
      M ⊆ Source ∩ Ψ ⁻¹' Target ∧ T ⊆ Target ∩ Φ ⁻¹' Source ∧
      MapsTo θ M Y ∧ MapsTo Φ T M ∧ MapsTo Ψ M T ∧
      LeftInvOn Φ Ψ M ∧ LeftInvOn Ψ Φ T ∧
      ContinuousOn θ M ∧
      (∀ q ∈ M, ∀ t : ℂ, t ≠ 0 → θ (q.1,t • q.2) = ((θ q).1,t • (θ q).2)) ∧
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
      h4GluedSliceWindowSlitMarkComparisonV1 R c.FMod

end ProjectiveTwistorEinsteinGerms.Cards
end
