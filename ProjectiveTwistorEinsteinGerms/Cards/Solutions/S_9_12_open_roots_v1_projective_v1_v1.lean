module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_open_roots_v1_projective_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_1_slit_moving_point_pullback_v1

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology Matrix

private theorem flat_const_mul {g₁ g₂ : F1ConeCoverIdx → F1ConeCoverIdx → F1QuadricPt → ℂ}
    {f : F1ConeCoverIdx → F1QuadricPt → ℂ} (hf : f1IsConeLocalSystemIso g₁ g₂ f)
    {c : ℂ} (hc : c ≠ 0) :
    f1IsConeLocalSystemIso g₁ g₂ (fun I z => c * f I z) := by
  refine ⟨?_,fun I z hz => mul_ne_zero hc (hf.2.1 I z hz),?_⟩
  · intro I z hz
    obtain ⟨r,hr,he⟩ := hf.1 I z hz
    exact ⟨r,hr,fun w hw hd => congrArg (fun t => c*t) (he w hw hd)⟩
  · intro I J z hz
    change (c * f I z) * g₂ I J z = g₁ I J z * (c * f J z)
    rw [mul_assoc,hf.2.2 I J z hz]
    ring

private theorem chosen_cone_module_eq {ι : Type} {O : IndependentOperatorTuple ι} {x : MPt}
    {i : ι} {V : Set H3ModQ} (hStd : OpIsLocallyStandardModuleAtV2 O x)
    (hDom : ∀ q ∈ V, ∀ t : ℂ, t ≠ 0 → ((q 0, q 1), t) ∈ O.modDom x i) :
    h1SymbolCone V = {p ∈ O.modDom x i | (![p.1.1,p.1.2] : H3ModQ) ∈ V} := by
  ext p
  rcases p with ⟨⟨u,v⟩,t⟩
  constructor
  · intro h
    exact ⟨hDom _ h.1 t h.2,h.1⟩
  · rintro ⟨h,hq⟩
    exact ⟨hq,((hStd.1 i).2 _ h).1⟩

/-- All currently active root charts persist simultaneously, with their
same discrete patches, so the same coordinates still cover the whole sky.
Restrict the original atlas by the constant map at each central incidence.
Only the flat representative needs scaling to the physical cone vector. -/
theorem S_9_12_open_roots_v1_projective_v1_v1
    (hSlice : T_h_1_slit_moving_point_pullback_v1) : T_9_12_open_roots_v1_projective_v1 := by
  classical
  intro k ι V E U C α β _ _ _ _ _ _ _ a Tin R D L O sites F
  let B := F.base
  let inc : H1PassiveParameterV1 k → H1PassivePointV1 k := fun p => (p,0)
  let patch (p : H1PassiveParameterV1 k) (c : α) :=
    (O p.1 p.2).modPatch (B.rootAtlas.index c)
  let Δ : Set (H1PassiveParameterV1 k) := {p | p ∈ F.param ∧
    ∀ (l m : Bool) (z : ℂ × ℂ), ∃ (c : α) (q : H3ModQ),
      inc p ∈ B.rootAtlas.X c ∧ q ∈ B.rootAtlas.V c ∧
        P1P1Same l m z (patch p c).1 (patch p c).2 (q 0,q 1)}
  refine ⟨Δ, ?_, ?_, fun _ hp => hp.1, ?_⟩
  · refine isOpen_iff_mem_nhds.mpr ?_
    intro p hp
    let active : Set α := {c | inc p ∈ B.rootAtlas.X c}
    have hInc : Continuous inc := continuous_id.prodMk continuous_const
    have hAll : ∀ᶠ u in 𝓝 p, ∀ c : active,
        inc u ∈ B.rootAtlas.X c ∧ patch u c = patch p c := by
      apply Filter.eventually_all.mpr
      intro c
      have hTend : Tendsto inc (𝓝 p) (𝓝 (inc p)) := hInc.continuousAt
      have hX : ∀ᶠ s in 𝓝 (inc p), s ∈ B.rootAtlas.X c :=
        (B.rootAtlas.open_base c).mem_nhds c.property
      exact hTend.eventually (hX.and (F.modPatch_locally_constant c (inc p) c.property))
    filter_upwards [F.param_open.mem_nhds hp.1, hAll] with u hu hU
    refine ⟨hu, ?_⟩
    intro l m z
    obtain ⟨c,q,hX,hV,hSame⟩ := hp.2 l m z
    obtain ⟨hc,hPatch⟩ := hU ⟨c,hX⟩
    refine ⟨c,q,hc,hV,?_⟩
    change patch u c = patch p c at hPatch
    rw [hPatch]
    exact hSame
  · intro p hp
    refine ⟨F.param_retained hp, ?_⟩
    intro l m z
    obtain ⟨i,q,hP,hq⟩ := B.whole_sky (inc p) (B.pointCore_center p hp) l m z
    obtain ⟨c,hi,hX,hV⟩ := B.rootAtlas.cover (inc p) i q hq
    refine ⟨c,q,hX,hV,?_⟩
    unfold patch
    rw [hi]
    exact hP
  intro p hp
  let Q := O p.1 p.2
  let s : H1PassivePointV1 k := inc p
  have hCov := hp.2
  have hQ : IsIndependentOperatorObjectV2 (L p.1 p.2) Q := B.fibre p (F.param_subset hp.1)
  have hLM : OpIsLocallyStandardModuleV2 Q := hQ.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨W₀,hW₀,_,hLocal,_,hRt,_,_,_,hBase,_,hBaseCoc,_,_,_,hNonzero,_⟩ := hLM
  have hW0 : (0 : MPt) ∈ W₀ := mem_of_mem_nhds hW₀
  have hE := hNonzero 0 hW0
  let I₀ : F1ConeCoverIdx := ((false,false),false)
  have href : f1CalibratedConePt ∈ f1SkyConeSlitDom I₀ := by
    norm_num [I₀,f1SkyConeSlitDom,f1SkyConeSet,f1CalibratedConePt,f1SkyConeSlot,f1SlitPlane]
  have hAct : ∃ a, s ∈ B.rootAtlas.X a := by
    obtain ⟨a,_,h,_,_⟩ := hCov false false (0,0)
    exact ⟨a,h⟩
  have hFlat := B.rootAtlas.flat_iso s hAct
  have hRef := hFlat.2.1 I₀ f1CalibratedConePt href
  let c := Q.coneFrame 0 / B.rootAtlas.flat s I₀ f1CalibratedConePt
  have hc : c ≠ 0 := div_ne_zero hE hRef
  obtain ⟨C₀,hi,hX,hV,hStd,hf,hline,hSq,hBaseFrame,hModel⟩ :=
    hSlice B.rootAtlas (Set.univ : Set MPt) (fun _ => s) isOpen_univ analyticOnNhd_const
  let C₁ := { C₀ with
    flat := fun _ I z => c * B.rootAtlas.flat s I z
    flat_iso := fun _ _ => flat_const_mul hFlat hc }
  have hX' (a : α) (t : MPt) : t ∈ C₀.X a ↔ s ∈ B.rootAtlas.X a := by
    rw [hX]
    exact ⟨fun h => h.2,fun h => ⟨trivial,h⟩⟩
  let K : H4OriginalRootAtEndpointV1 (α := α) Q 0 :=
    { keep := fun t i q => t ∈ (Set.univ : Set MPt) ∧ (s,q) ∈ B.labelledCore i
      atlas := C₁
      cover := by
        intro l m z
        obtain ⟨a,q,ha,hq,he⟩ := hCov l m z
        refine ⟨a,q,(hX' a 0).mpr ha,(hV a).symm ▸ hq,?_⟩
        change P1P1Same l m z (Q.modPatch (C₀.index a)).1 (Q.modPatch (C₀.index a)).2 (q 0,q 1)
        rw [hi]
        exact he
      standard := by
        intro a ha W hWo hW
        obtain ⟨q,r,z,phase,st,inv,hChosen⟩ := B.atlas_standard a s ((hX' a 0).mp ha)
        have hW' : W ⊆ B.rootAtlas.V a := (hV a ▸ hW)
        have hCone := chosen_cone_module_eq (hLocal 0 hW0)
          (fun q hq => hChosen.2.2.2.2.2.1 q (hW' hq))
        have hLaws := hChosen.2.2.2.2.2.2.2.2.2.2.2.2 W hWo hW'
        dsimp only at hLaws
        rw [← hCone] at hLaws
        change (∀ v, _ → opModIsAnalytic 0 (h1SymbolCone W) (C₀.standard a 0 v)) ∧ _
        rw [hStd]
        exact ⟨fun v hv => (hLaws.2.2.2.1 0 v hv).1,
          fun c v hv => (hLaws.2.2.1 0 c v hv).1,
          fun v w hv hw he => (hLaws.1 0 v w hv hw he).1⟩
      rootAnalytic := fun i j q hq => by
        have hAn := (hRt i j (Q.modPatch i).1 (Q.modPatch i).2 0 hW0 (q 0,q 1)
          hq.2.2.2.1 hq.2.2.2.2.1).1
        have hEmb : AnalyticAt ℂ (fun u : H3ModQ => ((0 : MPt), (u 0, u 1))) q :=
          analyticAt_const.prod
            (((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) (0 : Fin 2)).analyticAt q).prod
              ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) (1 : Fin 2)).analyticAt q))
        exact AnalyticAt.comp
          (g := fun xp : MPt × (ℂ × ℂ) => Q.rootTrans i j xp.1 (Q.modPatch i).1 (Q.modPatch i).2 xp.2)
          (f := fun u : H3ModQ => ((0 : MPt), (u 0, u 1))) hAn hEmb
      canonical := fun i j q hq => by
        have hR := hRt i j (Q.modPatch i).1 (Q.modPatch i).2 0 hW0 (q 0,q 1)
          hq.2.2.2.1 hq.2.2.2.2.1
        exact ⟨hR.2.2.1, (hBase i j).2 0 hW0, hR.2.2.2⟩
      canonicalBase := fun i j k _ _ => hBaseCoc i j k 0 hW0
      reference := by
        change c * B.rootAtlas.flat s I₀ f1CalibratedConePt = Q.coneFrame 0
        exact div_mul_cancel₀ _ hRef }
  refine ⟨K,hi,hX',hV,fun a t => congrFun (congrFun hStd a) t,hline,hSq,hBaseFrame,?_,?_⟩
  · intro t I z
    unfold h1ProjectiveFlatReadV1
    change c * B.rootAtlas.flat s I z / (c * B.rootAtlas.flat s I₀ f1CalibratedConePt) =
      B.rootAtlas.flat s I z / B.rootAtlas.flat s I₀ f1CalibratedConePt
    field_simp [hc,hRef]
  · intro a t ht p hp
    exact hModel a t ht p hp

end ProjectiveTwistorEinsteinGerms.Cards

end
