module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_generated_alpha_reading_v1_projective_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_s4_source_inputs_on_same_pick_v2_projective_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_original_endpoint_root_same_keeper_atlas_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_generated_analytic_incidence_v1_projective_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_generated_local_transport_v1_projective_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_generated_module_charts_v1_projective_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_realized_beta_alpha_v1_projective_v1

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Filter Metric Set
open scoped BigOperators Topology Matrix

-- The shrinking argument from generated local transport uses the edge
-- on its whole parent. In particular it applies to any compatible pair
-- of ancestor labels, without choosing the output a second time.
private theorem aaWindow {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {M : Set E} {S U : Set F1PhasePt} {f : E → F1PhasePt → F1PhasePt}
    {op : E → F1ZSym → F1ZSym} (h : h912ForwardEdgeV1 M S U f op)
    {p : E} (hp : p ∈ M) {q : F1PhasePt} {X V : Set F1PhasePt}
    (hX : IsOpen X) (hXc : f1IsConic X) (hXS : X ⊆ S) (hqX : f p q ∈ X)
    (hV : IsOpen V) (hVc : f1IsConic V) (hVU : V ⊆ U) (hq : q ∈ V) :
    ∃ (Δ : Set E) (Y : Set F1PhasePt),
      IsOpen Δ ∧ p ∈ Δ ∧ Δ ⊆ M ∧ IsOpen Y ∧ f1IsConic Y ∧ q ∈ Y ∧ Y ⊆ V ∧
      (∀ ν ∈ Δ, MapsTo (f ν) Y X) ∧ h912ForwardEdgeV1 Δ X Y f op := by
  let A := fun x : E × F1PhasePt => f x.1 x.2
  have ho : IsOpen ((M ×ˢ V) ∩ A ⁻¹' X) :=
    (h.cont.mono (prod_mono Subset.rfl hVU)).isOpen_inter_preimage (h.paramOpen.prod hV) hX
  obtain ⟨Δ,T,hΔ,hT,hpΔ,hqT,hm⟩ := isOpen_prod_iff.mp ho p q ⟨⟨hp,hq⟩,hqX⟩
  have hΔM : Δ ⊆ M := fun μ hμ => (@hm (μ,q) ⟨hμ,hqT⟩).1.1
  let Y := {z : F1PhasePt | ∃ t : ℂ, t ≠ 0 ∧ (z.1,t • z.2) ∈ T}
  have hY : IsOpen Y := by
    refine isOpen_iff_mem_nhds.mpr ?_
    rintro z ⟨t,ht,hz⟩
    have hc : Continuous (fun x : F1PhasePt => (x.1,t • x.2)) :=
      by fun_prop
    exact mem_of_superset ((hT.preimage hc).mem_nhds (show z ∈ (fun x : F1PhasePt => (x.1,t • x.2)) ⁻¹' T from hz)) (fun _ hx => ⟨t,ht,hx⟩)
  have hYc : f1IsConic Y := by
    rintro z ⟨t,ht,hz⟩ b hb
    exact ⟨t / b,div_ne_zero ht hb,by simpa only [smul_smul, div_mul_cancel₀ _ hb] using hz⟩
  have hYV : Y ⊆ V := by
    rintro z ⟨t,ht,hz⟩
    have hv := (@hm (p,(z.1,t • z.2)) ⟨hpΔ,hz⟩).1.2
    simpa only [inv_smul_smul₀ ht] using hVc _ hv t⁻¹ (inv_ne_zero ht)
  have hYU := hYV.trans hVU
  have hMap (μ) (hμ : μ ∈ Δ) : MapsTo (f μ) Y X := by
    rintro z hz
    obtain ⟨t,ht,hzt⟩ := (show ∃ t : ℂ, t ≠ 0 ∧ (z.1,t • z.2) ∈ T from hz)
    have hx : f μ (z.1, t • z.2) ∈ X := (@hm (μ,(z.1,t • z.2)) ⟨hμ,hzt⟩).2
    rw [h.homog μ (hΔM hμ) z (hYU hz) t ht] at hx
    simpa only [inv_smul_smul₀ ht] using hXc _ hx t⁻¹ (inv_ne_zero ht)
  refine ⟨Δ,Y,hΔ,hpΔ,hΔM,hY,hYc,⟨1,one_ne_zero,by simpa using hqT⟩,hYV,hMap,
    hΔ,hX,hXc,hY,hYc,h.cont.mono (prod_mono hΔM hYU),
    fun μ hμ z hz => h.homog μ (hΔM hμ) z (hYU hz),hMap,?_,?_⟩
  · intro μ hμ X' Y' hX' hcX hsX hY' hcY hsY
    exact h.sheaf μ (hΔM hμ) X' Y' hX' hcX (hsX.trans hXS) hY' hcY (hsY.trans hYU)
  · intro Δ' X' Y' hΔ' hs hX' hcX hsX hY' hcY hsY
    exact h.transport Δ' X' Y' hΔ' (hs.trans hΔM) hX' hcX (hsX.trans hXS)
      hY' hcY (hsY.trans hYU)

private theorem aaPin {out : SameRootedGeneratedOperator}
    (root : H4OriginalRootAtEndpointV1 (α := Fin out.n) out.tuple 0)
    (hPin : ∃ hk : root.keep = sameSourceKeep out.tuple, hk ▸ root.atlas = out.root)
    (hX : ∀ i, out.root.index i = i ∧ out.root.X i = univ ∧
      out.root.V i = {q | sameSourceKeep out.tuple 0 i q}) :
    ∀ i, root.atlas.index i = i ∧ root.atlas.X i = univ ∧
      root.atlas.V i = {q | sameSourceKeep out.tuple 0 i q} := by
  obtain ⟨hk,ha⟩ := hPin
  cases root with
  | mk keep A _ _ _ _ _ _ =>
    change keep = sameSourceKeep out.tuple at hk
    subst keep
    change A = out.root at ha
    subst A
    exact hX

set_option maxHeartbeats 1000000 in
-- Keep the actual cones returned by the identity reading. The maps into
-- the old label and the original module test are taken from that same
-- reading. The parameter neighborhoods are shrunk only afterwards.
private theorem aaLeg {N d : ℕ} {Λ : ℂ}
    {O : IndependentOperatorTuple (Fin N)} {I : IndependentOperatorTuple (Fin d)}
    {h : CalibratedAffineHom (Fin N) (Fin d)} {g : CalibratedAffineHom (Fin d) (Fin N)}
    {root : H4OriginalRootAtEndpointV1 (α := Fin N) O 0}
    {other : H4OriginalRootAtEndpointV1 (α := Fin d) I 0}
    (op : Fin N → Fin N → F1ZSym → F1ZSym)
    (pair : Fin N → Fin N → F1PhasePt → Set F1PhasePt → Set F1PhasePt → Prop)
    (hX : ∀ i, root.atlas.index i = i ∧ root.atlas.X i = univ ∧
      root.atlas.V i = {q | sameSourceKeep O 0 i q})
    (hOp : ∀ i j, O.phiOp i j = op i j)
    (hPair : ∀ i j, ∀ q ∈ O.OOp i j, ∀ X V, IsOpen X → f1IsConic X → X ⊆ O.UOp j →
      f1ContactSymplect (O.phiY i j) (O.cY i j) q ∈ X →
      IsOpen V → f1IsConic V → V ⊆ O.OOp i j → q ∈ V → pair i j q X V)
    (hTau : ∀ i j X Y, OpModOvPair O 0 i j X Y →
      ∀ f, opModIsAnalytic 0 X f → ∀ pt ∈ Y,
        opModPrincipal 0 (O.tauMod 0 i j f) pt.1 pt.2 =
          h4P1RootTrans (O.modPatch i) (O.modPatch j) pt.1 *
            opModPrincipal 0 f (p1p1Coord (O.modPatch i) (O.modPatch j) pt.1) pt.2)
    {L : J6eFixedMarkLegData Λ O I}
    (hLeg : Thm912RealizedLegAtV1 Λ O I h g root other L) :
    ∃ (hTo0 : L.cTo.affHom.base 0 = 0),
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
      OpNormalizedCompIsoV2 R R (h4IdOpComparison R 1) cR UR ∧
      OpNormalizedCompIsoV2 S S (h4IdOpComparison S 1) cS US ∧
      ∀ (s t : Bool) (z : ℂ × ℂ), ∃ (a b : Fin p) (u v : ℂ × ℂ),
        let j := outer a
        let k := mid b
        let l := L.srcRef j
        P1P1Same s t z (L.srcObj.modPatch j).1 (L.srcObj.modPatch j).2 u ∧
        h912ActualPhasePairV1 L.srcObj L.tgtObj L.cTo L.cFrom W Z j k u v ∧
        h912ActualIdentityV1 R cR UR a u ∧ h912ActualIdentityV1 S cS US b v ∧
        ∀ i x, (x,(1 : ℂ)) ∈ O.modDom 0 i →
          P1P1Same s t z (O.modPatch i).1 (O.modPatch i).2 x →
          let Y₀ := O.OOp i l
          let τ := O.tauMod 0 l i
          let F := L.cTo.FMod j k ∘ τ
          h912ActualLabelV1 O L.srcObj L.srcRef i j x u ∧
          h912LegReadingV1 O L.srcObj L.tgtObj L.srcRef L.cTo L.cFrom
            L.N1 (hTo0.symm ▸ L.N2) W Z i j k x u v R S cR cS UR US a b (P j k) (Q j k)
            Y₀ Y₀ id id id id ∧
          ∀ X₀ ∈ 𝓝 (![x.1,x.2] : H3ModQ), ∀ Z₀ ∈ 𝓝 (![u.1,u.2] : H3ModQ),
          ∀ K₀ ∈ 𝓝 (![v.1,v.2] : H3ModQ),
          ∃ (Y V T : Set F1PhasePt) (X Z' K : Set H3ModQ) (Rv : OpModSec → OpModSec),
            let Xi := h1SymbolCone X
            let Xl := h1SymbolCone Z'
            let Xt := h1SymbolCone K
            (![x.1,x.2] : H3ModQ) ∈ X ∧ (![u.1,u.2] : H3ModQ) ∈ Z' ∧
            (![v.1,v.2] : H3ModQ) ∈ K ∧ IsOpen X ∧ IsOpen Z' ∧ IsOpen K ∧
            X ⊆ X₀ ∧ Z' ⊆ Z₀ ∧ K ⊆ K₀ ∧
            OpModDomLiftsInto O 0 i Y Xi ∧ OpModDomLiftsInto O 0 l V Xl ∧
            OpModDomLiftsInto L.srcObj 0 j V Xl ∧ OpModDomLiftsInto L.tgtObj 0 k T Xt ∧
            OpModOvPair O 0 l i Xi Xl ∧ OpModOvPair O 0 i l Xl Xi ∧
            OpCompModBiPair L.srcObj L.tgtObj L.cTo.affHom j k Xl Xt ∧
            Y ⊆ O.OOp i l ∧ V ⊆ O.OOp l i ∧
            MapsTo (f1ContactSymplect (O.phiY l i) (O.cY l i)) V Y ∧
            MapsTo (opCompPhaseMap L.srcObj L.cTo.affHom j k) T V ∧
            MapsTo (opCompPhaseMap L.tgtObj L.cFrom.affHom k j) V T ∧
            (∀ t : ℂ, t ≠ 0 →
              let q := f1ContactToPhase (h912LegCoordV1 L.srcObj j u) t
              f1ContactToPhase (h912LegCoordV1 O i x) t ∈ Y ∧ q ∈ V ∧
              f1ContactToPhase (h912LegCoordV1 L.tgtObj k v) t ∈ T ∧
              pair l i q Y V) ∧
            (∀ f, opModIsAnalytic 0 Xi f → ∀ z ∈ Xl,
              opModPrincipal 0 (τ f) z.1 z.2 =
                h4P1RootTrans (O.modPatch l) (O.modPatch i) z.1 *
                  opModPrincipal 0 f (p1p1Coord (O.modPatch l) (O.modPatch i) z.1) z.2) ∧
            (∀ m B', f1ZIsAnalytic m Y B' →
              f1ZIsAnalytic m V (op l i B') ∧
              f1ZIsAnalytic m T (L.cTo.kOp j k (op l i B'))) ∧
            opModIsAnalytic 0 Xi opModGen0 ∧ opModIsAnalytic 0 Xt (F opModGen0) ∧
            opModEqOn Xi (Rv (F opModGen0)) opModGen0 ∧
            (∀ d f, opModIsAnalytic d Xi f →
              opModIsAnalytic d Xl (τ f) ∧ opModIsAnalytic d Xt (F f) ∧
              opModEqOn Xi (Rv (F f)) f ∧
              ∀ m B', f1ZIsAnalytic m Y B' →
                opModEqOn Xt (F (O.modAct 0 i B' f))
                  (L.tgtObj.modAct 0 k (L.cTo.kOp j k (op l i B')) (F f))) ∧
            ∀ d f, opModIsAnalytic d Xt f →
              opModIsAnalytic d Xi (Rv f) ∧ opModEqOn Xt (F (Rv f)) f := by
  obtain ⟨_,_,_,_,hTo0,_,_,_,_,_,p,R,S,outer,mid,W,Z,P,Q,UR,US,TR,TS,
    refR,refS,_,_,_,_,_,isoR,isoS,_,_,_,_,angles⟩ := hLeg.1
  refine ⟨hTo0,p,R,S,outer,mid,W,Z,P,Q,UR,US,TR,TS,refR,refS,isoR,isoS,?_⟩
  intro s t z
  obtain ⟨a,b,u,v,hu,_,_,phase,_,_,diagR,diagS,_,allSrc,_⟩ := angles s t z
  refine ⟨a,b,u,v,hu,phase,diagR,diagS,?_⟩
  intro i x hx he
  let j := outer a
  let k := mid b
  let l := L.srcRef j
  obtain ⟨hi,hbase,hangle⟩ := hX i
  have h0 : (0 : MPt) ∈ root.atlas.X i := hbase.symm ▸ mem_univ _
  have hq : (![x.1,x.2] : H3ModQ) ∈ root.atlas.V i := by
    rw [hangle]
    exact hx
  have hs : P1P1Same s t z (O.modPatch (root.atlas.index i)).1
      (O.modPatch (root.atlas.index i)).2 x := by rw [hi]; exact he
  have hrr := allSrc i ![x.1,x.2] h0 hq hs
  rw [hi] at hrr
  obtain ⟨label,_,reading,_⟩ := hrr
  refine ⟨label,reading,?_⟩
  intro X₀ hx₀ Z₀ hu₀ K₀ hv₀
  obtain ⟨Y,_,V,T,X,Z',K,_,scales,_,subY,_,_,_,_,_,subV,_,_,_,_,hθ,hΦ,hΨ,_,_,
    hxX,huZ,hvK,oX,oZ,oK,sX,sZ,sK,hY,hV,hL,hT,ov,rev,bi,
    _,_,_,_,_,_,_,_,_,_,_,_,hop,_,_,_,_,_,_,_,_,_,_,Fv,Tv,
    hgen,hFgen,hRvgen,hfwd,hback,_⟩ := reading X₀ hx₀ Z₀ hu₀ K₀ hv₀
  refine ⟨Y,V,T,X,Z',K,Tv ∘ Fv,hxX,huZ,hvK,oX,oZ,oK,sX,sZ,sK,hY,hV,hL,hT,ov,rev,bi,
    subY,subV,hθ,hΦ,hΨ,?_,hTau l i _ _ ov,?_,hgen,hFgen,hRvgen,?_,?_⟩
  · intro c hc
    obtain ⟨hin,_,hqV,hout⟩ := scales c hc
    exact ⟨hin,hqV,hout,hPair l i _ (subV hqV) Y V hY.1 hY.2.1 hY.2.2.1
      (hθ hqV) hV.1 hV.2.1 subV hqV⟩
  · intro m B' hB
    rw [← hOp l i]
    exact ⟨(hop m B' hB).2.1,(hop m B' hB).2.2.1⟩
  · intro d' f hf
    obtain ⟨ht,ht',_,hinv,_,_,hact,_⟩ := hfwd d' f hf
    refine ⟨ht,ht',hinv,?_⟩
    intro m B' hB
    rw [← hOp l i]
    exact (hact m B' hB).2
  · intro d' f hf
    exact ⟨(hback d' f hf).1,(hback d' f hf).2.1⟩

-- Recover a marked representative from the very packet whose chosen
-- output defines pick.operator. Both original records are read here.
private theorem aaMetric {P : GenerationPresentation} (src : TracedRootedClockSkySource P)
    {k : ℕ} (a : GenerationInput k) (ha : IsGenerationInput a)
    (u : SameSourceAnalyticRequest P a) (v : SameSourceOverlapRequest u.Tc)
    (p : GenerationParam k) (hp : p ∈ (tracedRootedSourceSelection src).domain a ha u v) :
    let pick := tracedRootedSourceSelection src
    let out := pick.operator a ha u v p hp
    ∃ g : MetricField, IsMarkedEinsteinGerm (a.label p) g ∧
      RayRecoversT ((pick.analytic a ha u).ray p 1) g ∧
      CalibratedAffineRecovers (opToCalibratedAffine out.tuple) g ∧
      germPlusRecord (a.label p) g = generationPlus (a.input p) ∧
      germMinusRecord (a.label p) g = generationMinus (a.input p) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,hAt⟩ := tracedRootedSourceOverlapSpec src a ha u v
  obtain ⟨_,g,_,_,_,hray,hg,hplus,hminus,_,_,_,_,_,_,_,_,hFine⟩ :=
    (hAt p hp).choose_spec
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,
    _,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,
    _,_,_,_,_,_,_,_,hrec⟩ := hFine
  exact ⟨g,hg,hray,hrec,hplus,hminus⟩

set_option maxHeartbeats 1400000 in
/-- Fix the ancestor map by the incidence result. Local transport on
the full parent and the module conclusions independent of the map can
then be specialized to this realization. Uniqueness of the endpoint
root keeps the beta entry fixed as the marked representative varies. -/
theorem S_9_12_generated_alpha_reading_v1_projective_v1_v1
    (source : T_9_12_s4_source_inputs_on_same_pick_v2_projective_v1)
    (unique : T_9_12_original_endpoint_root_same_keeper_atlas_v1)
    (inc : T_9_12_generated_analytic_incidence_v1_projective_v1)
    (transport : T_9_12_generated_local_transport_v1_projective_v1)
    (charts : T_9_12_generated_module_charts_v1_projective_v1)
    (realize : T_9_12_realized_beta_alpha_v1_projective_v1) :
    T_9_12_generated_alpha_reading_v1_projective_v1 := by
  intro P src Can β hOld hShared k a ha u v pick B D Ω E M tube U A Φ Ψ H b φ G C f
  obtain ⟨hP,hRound,hUnits,hCounit⟩ := source P pick hOld
  have hWire := hShared.2.2.2.2.2 P pick hP hRound hUnits hCounit
  obtain ⟨hΩ,hRet,_,_,hμ,hCore,_,_,_,_,_,_,hTriple,hAt⟩ := inc src a ha u v
  obtain ⟨_,_,_,edges,_⟩ := transport src a ha u v
  obtain ⟨_,_,_,_,_,_,_,atMod⟩ := charts src a ha u v
  refine ⟨hΩ,hRet,hμ,hTriple,?_⟩
  intro p hp out O R S Y μ Λ
  have hG := aaMetric src a ha u v p hp
  refine ⟨hG,?_⟩
  obtain ⟨g₀,hg₀,_,_,hplus,hminus⟩ := hG
  obtain ⟨C₀,_,n,C₁,ref,ref',patch,frame,hC₀,hC₁,hSky,hRef,hRef',hInd,_,_,_,_,_,
    hIXV,hStd,hLine,hRoot,hPatch,hFrame,hUS,hOS,h3,h4,hTrans,hPhase,hOp,hC,_,hClock,
    hAll,hModel,_⟩ := hAt p hp
  obtain ⟨_,_,_,_,_,_,_,hRead,hCover,hPoint,hSigned,hTau⟩ := atMod p hp
  refine ⟨C₀,n,C₁,ref,ref',patch,frame,?_⟩
  intro r op pair leg
  have hPair : ∀ i j, ∀ q ∈ O.OOp i j, ∀ X V, IsOpen X → f1IsConic X → X ⊆ O.UOp j →
      f1ContactSymplect (O.phiY i j) (O.cY i j) q ∈ X →
      IsOpen V → f1IsConic V → V ⊆ O.OOp i j → q ∈ V → pair i j q X V := by
    intro i j q hq X V hX hXc hx hqX hV hVc hv hqV
    have hx' : X ⊆ U (r j) := hx.trans (hUS j)
    have hv' : V ⊆ D.O_par (r i) (r j) := hv.trans ((hOS i j).trans (hCore _ _).2)
    have he : f1ContactSymplect (O.phiY i j) (O.cY i j) q = f (r i) (r j) μ q :=
      hPhase i j hq
    rw [he] at hqX
    obtain ⟨_,_,edge,_,hLaw⟩ := edges (r i) (r j)
    obtain ⟨Δ,V',hΔ,hpΔ,hΔM,hV',hc',hq',hvV,hMap,subedge⟩ :=
      aaWindow edge (hμ p hp) hX hXc hx' hqX hV hVc hv' hqV
    refine ⟨hq,hOS i j hq,Δ,V',hΔ,hpΔ,hΔM,hV',hc',hq',hvV,hMap,subedge,?_⟩
    intro m F hF
    have hL := hLaw Δ X V' hΔ hΔM hX hXc hx' hV' hc' (hvV.trans hv') hMap m F hF
    refine ⟨hL,?_⟩
    have e : O.phiOp i j = D.op (r i) (r j) μ := hOp i j
    rw [e]
    exact hL.1 μ hpΔ
  refine ⟨hC₀,hC₁,hSky,hRef,hRef',hIXV,hStd,hLine,hRoot,hPatch,hFrame,hUS,hOS,h3,h4,
    hTrans,hPhase,hOp,hC,hClock,hAll,hModel,hRead,hCover,
    fun i w hw => (hPoint i w hw).2,hSigned,hPair,?_⟩
  obtain ⟨_,root,hPin,_⟩ := hWire.1 a ha u v p hp g₀ hg₀ hplus hminus
  have pin (root' : H4OriginalRootAtEndpointV1 (α := Fin out.n) O 0)
      (h : ∃ hk : root'.keep = sameSourceKeep O, hk ▸ root'.atlas = R) :
      root' = root := unique root' root R h hPin
  have hX := aaPin (out := out) root hPin hIXV
  have hall := realize Can β hShared
  obtain ⟨hValid,hFac,hRho,s,hNext⟩ := hall.1 Λ O root hInd
  obtain ⟨hTheta,hBeta,comp⟩ := hNext s
  refine ⟨hInd,root,hPin,pin,hValid,hFac,hRho,aaLeg op pair hX hOp hPair hTau hRho,
    aaLeg op pair hX hOp hPair hTau hBeta,s,hTheta,hBeta,comp,?_⟩
  intro g hg plus minus
  have hAlpha : thm912AlphaAtV2 Can β Λ out hInd root g hg := by
    obtain ⟨_,root',hPin',hA⟩ := hWire.1 a ha u v p hp g hg plus minus
    have he := pin root' hPin'
    subst root'
    exact hA
  obtain ⟨hp',hm',η,e,ei,α,αi,Eη,Lα,_,s',hη,hα,hcomp,hbase,hE,hL,
    ⟨_,hCan,hLeg,hLegComp⟩,hSource⟩ := (hall.2 Λ out hInd root g hg).2 hAlpha
  exact ⟨hAlpha,hp',hm',η,e,ei,α,αi,Eη,Lα,s',hη,hα,hcomp,hbase,hE,hL,hCan,hLeg,
    hLegComp,hSource,aaLeg op pair hX hOp hPair hTau hLeg⟩

end ProjectiveTwistorEinsteinGerms.Cards
end
