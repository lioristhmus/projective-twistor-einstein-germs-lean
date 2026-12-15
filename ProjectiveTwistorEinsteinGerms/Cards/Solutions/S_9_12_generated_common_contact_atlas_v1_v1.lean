module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_10_traced_rooted_source_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4_op_equivalence_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_5_generated_clock_sky_retention_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_generated_common_contact_atlas_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_5_an49_open_calibrated_fibres_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_generated_same_packet_quantization_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_compact_model_chart_core_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_stored_central_sky_core_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_1_common_affine_torsor_from_fibre_germs_v1

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Filter Metric Set
open scoped BigOperators Topology Matrix


private abbrev njw_p5 (j : Fin 5) : P9Pt →L[ℂ] ℂ := ContinuousLinearMap.proj (R := ℂ) (ι := Fin 5) (φ := fun _ => ℂ) j
private lemma njw_contactToPhase_an (yt : P9Pt × ℂ) : AnalyticAt ℂ (fun x : P9Pt × ℂ => f1ContactToPhase x.1 x.2) yt := by
  have h1 : AnalyticAt ℂ (fun x : P9Pt × ℂ => fun j : Fin 3 => match j with | 0 => x.1 0 | 1 => x.1 1 | 2 => x.1 4) yt :=
    AnalyticAt.pi fun j => by fin_cases j <;> exact ((njw_p5 _).comp (ContinuousLinearMap.fst ℂ P9Pt ℂ)).analyticAt yt
  have h2 : AnalyticAt ℂ (fun x : P9Pt × ℂ => fun j : Fin 3 => match j with | 0 => x.2 | 1 => x.2 * x.1 2 | 2 => x.2 * x.1 3) yt :=
    AnalyticAt.pi fun j => by
      fin_cases j
      · exact (ContinuousLinearMap.snd ℂ P9Pt ℂ).analyticAt yt
      · exact ((ContinuousLinearMap.snd ℂ P9Pt ℂ).analyticAt yt).mul (((njw_p5 2).comp (ContinuousLinearMap.fst ℂ P9Pt ℂ)).analyticAt yt)
      · exact ((ContinuousLinearMap.snd ℂ P9Pt ℂ).analyticAt yt).mul (((njw_p5 3).comp (ContinuousLinearMap.fst ℂ P9Pt ℂ)).analyticAt yt)
  have hEq : (fun x : P9Pt × ℂ => f1ContactToPhase x.1 x.2) = fun x =>
      (fun j : Fin 3 => match j with | 0 => x.1 0 | 1 => x.1 1 | 2 => x.1 4,
       fun j : Fin 3 => match j with | 0 => x.2 | 1 => x.2 * x.1 2 | 2 => x.2 * x.1 3) := by ext x j <;> (fin_cases j <;> rfl)
  rw [hEq]; exact h1.prod h2
private lemma ac_unit (z : P9Pt) : f1PhaseToContact (f1ContactToPhase z 1) = z := by
  ext j; fin_cases j <;> simp [f1PhaseToContact,f1ContactToPhase]

private lemma ac_height {q : F1PhasePt} (hq : q ∈ f1ConicSector)
    {U : Set F1PhasePt} (hc : f1IsConic U) (h : f1ContactToPhase (f1PhaseToContact q) 1 ∈ U) :
    q ∈ U := by
  have hn : q.2 0 ≠ 0 := hq
  let w := f1ContactToPhase (f1PhaseToContact q) 1
  have e : q = (w.1,q.2 0 • w.2) := by
    ext j <;> fin_cases j <;> simp [w,f1PhaseToContact,f1ContactToPhase,mul_div_cancel₀ _ hn]
  exact e.symm ▸ (show (w.1,q.2 0 • w.2) ∈ U from hc _ h _ hn)

private lemma ac_comp {A X : Type} [NormedAddCommGroup A] [NormedSpace ℂ A]
    [NormedAddCommGroup X] [NormedSpace ℂ X]
    {p : (A × ℂ) × X} {F : A × ℂ × X → ℂ}
    (h : AnalyticAt ℂ F (p.1.1,p.1.2,p.2)) :
    AnalyticAt ℂ (fun t : (A × ℂ) × X => F (t.1.1,t.1.2,t.2)) p :=
  h.comp (f := fun t : (A × ℂ) × X => (t.1.1,t.1.2,t.2))
    ((analyticAt_fst.comp analyticAt_fst).prod
      ((analyticAt_snd.comp analyticAt_fst).prod analyticAt_snd))

set_option maxHeartbeats 1600000 in
theorem S_9_12_generated_common_contact_atlas_v1_v1
    (hClock : T_h_5_an49_open_calibrated_fibres_v1)
    (hPacket : T_9_12_generated_same_packet_quantization_v1)
    (hCompact : T_9_7_compact_model_chart_core_v1)
    (hCentral : T_9_7_stored_central_sky_core_v1)
    (hCommon : T_h_1_common_affine_torsor_from_fibre_germs_v1) :
    T_9_12_generated_common_contact_atlas_v1 := by
  intro P src k a ha u v B D Ω F N M X φ α c d
  obtain ⟨_,_,_,_,_,hW,_,hTc,hNorm,_⟩ := tracedRootedSourceNormalizationSpec src a ha u
  obtain ⟨ρX,ρ,cu,hTrace⟩ := tracedRootedSourceClock src a ha u
  have hSpec := tracedRootedSourceOverlapSpec src a ha u v
  obtain ⟨hAmp,hPar,_,_,hStructured⟩ := hPacket a u v B D ha hNorm.1 hTc hSpec
  obtain ⟨hΩ,hRet,hΩB,hO,h3,h4,_,hDes,hOn,_⟩ := hSpec
  obtain ⟨_,hBuffer,_,_,_,hStored,_,_,hNormalize⟩ := hNorm.1
  obtain ⟨_,_,hA,_,_,_,_,_,_,_,hCore⟩ := hBuffer
  have hN : IsOpen N := hΩ.prod isOpen_ball
  have hM : IsCompact M := ha.2.1.prod (isCompact_closedBall _ _)
  have hMN : M ⊆ N := fun _ h => ⟨hRet h.1,closedBall_subset_ball v.e_lt h.2⟩
  have hMne : M.Nonempty := ha.2.2.1.prod ⟨0,mem_closedBall_self zero_le_one⟩
  obtain ⟨s₀,hs₀⟩ := hMne
  have hsN := hMN hs₀
  let K := {z : P9Pt | CompactModelSky z}
  let edge := fun i j => {z : P9Pt | f1ContactToPhase z 1 ∈ D.O i j}
  let T := fun i j l m => {z : P9Pt |
    f1ContactToPhase z 1 ∈ D.O i j ∧ f1ContactToPhase z 1 ∈ D.O3 i j l ∧
    f1ContactToPhase z 1 ∈ D.O4 i j l m}
  let G := fun i j l m => {t : F × P9Pt | t.2 ∈ T i j l m}
  have hu : Continuous (fun z => f1ContactToPhase z 1) :=
    continuous_iff_continuousAt.mpr fun z =>
      (njw_contactToPhase_an (z,1)).continuousAt.comp (f := fun w => (w,1))
        (continuousAt_id.prodMk continuousAt_const)
  have hPhys := (hStructured (s₀.2,s₀.1) ⟨hsN.2,hsN.1⟩).1
  have hU (i j : K5Chart) : IsOpen (edge i j) := (hPhys.2.1 i j).1.preimage hu
  have he (i j : K5Chart) : {z | CompactModelSkyOverlap i j z} ⊆ edge i j := by
    intro z hz
    exact hO i j ⟨one_ne_zero,by rw [ac_unit];exact hz⟩
  choose L hLo hLJ hLe using fun i j =>
    normal_exists_closure_subset (hCompact.1 i j).isClosed (hU i j) (he i j)
  have hG (i j l m : K5Chart) : IsOpen (G i j l m) ∧
      ∀ s ∈ M, ∀ z, CompactModelSkyOverlap i j z →
      CompactModelSkyOverlap i l z → CompactModelSkyOverlap i m z → (s,z) ∈ G i j l m := by
    refine ⟨((hU i j).inter (((hPhys.2.2.1 i j l).1.preimage hu).inter
      ((hPhys.2.2.2.1 i j l m).1.preimage hu))).preimage continuous_snd,?_⟩
    intro s _ z hz hl hm
    exact ⟨he i j hz,h3 i j l ⟨one_ne_zero,by rw [ac_unit];exact ⟨hz,hl⟩⟩,
      h4 i j l m ⟨one_ne_zero,by rw [ac_unit];exact ⟨hz,hl,hm⟩⟩⟩
  have ht (s : F) (hs : s ∈ N) : s.2 ∈ closedBall 0 B.Tc := hAmp (s.2,s.1) ⟨hs.2,hs.1⟩
  have hOver (i j : K5Chart) (s : F) (hs : s ∈ N) : edge i j ⊆ (X s).2.1 i j := by
    intro z hz
    have h := (hOn i j 1 hDes.1 (s.2,s.1) ⟨hs.2,hs.1⟩ (f1ContactToPhase z 1) (hPar i j hz)).1
    simpa only [one_mul,ac_unit] using h
  have hfull (s : F) (hs : s ∈ N) :
      IsHoloAtlas 5 (X s).1 (X s).2.1 (φ s) ∧
      IsHoloContact (X s).1 (X s).2.1 (φ s) (α s) (c s) := by
    have hObj : IsRayObjectT (s.2 * a.label s.1) (X s) :=
      (hNormalize _ (hΩB hs.1) _ (ht s hs)).2.2.2.2.2.2.2.2.1
    exact ⟨hObj.1.1.1,hObj.1.1.2.1⟩

  have hLover (i j : K5Chart) (s : F) (hs : s ∈ N) :
      closure (L i j) ⊆ (X s).2.1 i j := (hLe i j).trans (hOver i j s hs)
  have hgeom (s : F) (hs : s ∈ N) :
      IsStoredRayGeometry B.D (B.Y s.1 s.2) (X s) :=
    (hNormalize _ (hΩB hs.1) _ (ht s hs)).2.2.2.2.1
  have han (i j : K5Chart) (t : F × P9Pt) (hh : t ∈ N ×ˢ closure (L i j)) :
      AnalyticAt ℂ (fun u : F × P9Pt => φ u.1 i j u.2) t ∧
      AnalyticAt ℂ (fun u : F × P9Pt => c u.1 i j u.2) t ∧
      AnalyticAt ℂ (fun u : F × P9Pt => d u.1 i j u.2) t := by
    have hOij : t.2 ∈ (X t.1).2.1 i j := hLover i j t.1 hh.1 hh.2
    have hNij : ∀ᶠ u in 𝓝 t, u ∈ N ×ˢ edge i j :=
      (hN.prod (hU i j)).eventually_mem ⟨hh.1,hLe i j hh.2⟩
    have htX := hgeom t.1 hh.1
    have hp := hΩB hh.1.1
    have he := ht t.1 hh.1
    have han1 (r : Fin 5) : AnalyticAt ℂ
        (fun u : F × P9Pt => B.Y u.1.1 u.1.2 (.contact i j r) u.2) t := by
      have h : componentAnalyticOn (E := P9Pt) B.nearby B.Tc (B.D.parent (.contact i j r))
          (fun p ε => B.Y p ε (.contact i j r)) := hStored (.contact i j r)
      exact ac_comp (A := GenerationParam k) (X := P9Pt) (p := t) (F := fun x => B.Y x.1 x.2.1 (.contact i j r) x.2.2)
        (h _ ⟨hp,he,(hCore (.contact i j r)).2.2.1 ((htX.2.1 i j r hOij).1)⟩)
    have han2 : AnalyticAt ℂ
        (fun u : F × P9Pt => B.Y u.1.1 u.1.2 (.multiplier i j false) u.2) t := by
      have h : componentAnalyticOn (E := P9Pt) B.nearby B.Tc (B.D.parent (.multiplier i j false))
          (fun p ε => B.Y p ε (.multiplier i j false)) := hStored (.multiplier i j false)
      exact ac_comp (A := GenerationParam k) (X := P9Pt) (p := t) (F := fun x => B.Y x.1 x.2.1 (.multiplier i j false) x.2.2)
        (h _ ⟨hp,he,(hCore (.multiplier i j false)).2.2.1 (htX.2.2.2.1 i j false hOij)⟩)
    have hpt : AnalyticAt ℂ
        (fun u : F × P9Pt => storedPoint (B.Y u.1.1 u.1.2) i j u.2) t :=
      AnalyticAt.pi han1
    refine ⟨hpt.congr ?_,han2.congr ?_,?_⟩
    · filter_upwards [hNij] with u h
      exact ((hgeom _ h.1).2.2.2.2.2.2.2.2.2 i j u.2 (hOver i j _ h.1 h.2)).1.symm
    · filter_upwards [hNij] with u h
      exact ((hgeom _ h.1).2.2.2.2.2.2.2.2.2 i j u.2 (hOver i j _ h.1 h.2)).2.1.symm
    · let r := Fin.last 5
      have h : componentAnalyticOn (E := (P9Pt × ℂ)) B.nearby B.Tc (B.D.parent (.affine i j r))
          (fun p ε => B.Y p ε (.affine i j r)) := hStored (.affine i j r)
      have hdc : AnalyticAt ℂ
          (fun u : F × (P9Pt × ℂ) => B.Y u.1.1 u.1.2 (.affine i j r) u.2)
          (t.1,(t.2,0)) :=
        ac_comp (A := GenerationParam k) (X := (P9Pt × ℂ)) (p := (t.1,(t.2,0))) (F := fun x => B.Y x.1 x.2.1 (.affine i j r) x.2.2)
          (h _ ⟨hp,he,(hCore (.affine i j r)).2.2.1 (htX.2.2.2.2.2.2.1 i j t.2 hOij 0 (mem_ball_self hA) r)⟩)
      exact hdc.comp (f := fun u : F × P9Pt => (u.1,(u.2,0))) (x := t)
        (analyticAt_fst.prod (analyticAt_snd.prod analyticAt_const))
  have hcal (s : F) (hs : s ∈ N) :
      ∃ (Λ : ℂ) (C : CalibratedAffineTuple K5Chart), IsCalibratedAffineObject Λ C ∧
        C.phi = φ s ∧ C.c = c s ∧
        C.O = (fun i j => (X s).2.1 i j ∩ C.U i ∩ (φ s i j) ⁻¹' C.U j) ∧
        (∀ i j, EqOn (d s i j) (C.a i j) (C.O i j)) ∧
        (∀ (i : K5Chart) (q : ℂ × ℂ), ‖q.1‖ ≤ 1 → ‖q.2‖ ≤ 1 →
          AtlasInChart C.O (C.Q 0 i.2 i.1 q) i ∧
          atlasCoord C.phi (C.Q 0 i.2 i.1 q) i = ![0,0,q.1,0,q.2]) := by
    have hp := hΩB hs.1
    have he := ht s hs
    obtain ⟨hComplete,hCmp,hRead⟩ := hTrace s.1 hp s.2 he
    obtain ⟨_,C,_,_,hC,_,_,_,_,_,_,_,hModel,hMatch,hExact⟩ :=
      hClock P a u.W B s.1 s.2 hW hNorm.1 hp he hComplete hCmp ρX ρ (cu s.1 s.2) hRead
    have hd : ∀ i j, EqOn (d s i j) (C.a i j) (C.O i j) := by
      intro i j z hz
      simpa only [mul_zero,zero_add] using
        congrArg Prod.snd (hExact i j z hz 0 (mem_ball_self hA))
    unfold φ c X
    rcases hRay : B.ray s.1 s.2 with ⟨U₀,O₀,φ₀,α₀,c₀,Q₀,G₀,H₀,I₀,Y₀,T₀⟩
    rw [hRay] at hMatch
    obtain ⟨_,_,hCO,hphi,_,hc,_⟩ := hMatch
    exact ⟨_,C,hC,hphi,hc,hCO,hd,hModel⟩

  let V₀ := ⋂ i, L i i
  have hLo' : IsOpen V₀ := isOpen_iInter_of_finite fun i => hLo i i
  have hKV : K ⊆ V₀ := by
    obtain ⟨Λ,C,hC,_,_,_,_,hm⟩ := hcal s₀ hsN
    obtain ⟨_,hU',_,hOv⟩ := hCentral Λ C hC hm
    intro z hz
    refine mem_iInter.mpr fun i => hLJ i i (hOv i i z hz ?_ ?_)
    · rw [(hC.1.1.2.2.1 i).1]
      exact hU' i z hz
    · rw [(hC.1.1.2.2.1 i).2 _ (hU' i z hz)]
      exact hz
  have hφ (i j : K5Chart) (p : F) (hp : p ∈ N) (z : P9Pt) (hz : z ∈ closure (L i j)) :
      ContinuousAt (fun s : F × P9Pt => φ s.1 i j s.2) (p,z) :=
    (han i j (p,z) ⟨hp,hz⟩).1.continuousAt
  have ha' (i j : K5Chart) (s : F) (hs : s ∈ N) : AnalyticOnNhd ℂ (φ s i j) (L i j) ∧
      AnalyticOnNhd ℂ (d s i j) (L i j) ∧ AnalyticOnNhd ℂ (c s i j) (L i j) := by
    refine ⟨?_,?_,?_⟩
    · intro z hz
      exact (han i j (s,z) ⟨hs,subset_closure hz⟩).1.comp
        (f := fun x => (s,x)) (analyticAt_const.prod analyticAt_id)
    · intro z hz
      exact (han i j (s,z) ⟨hs,subset_closure hz⟩).2.2.comp
        (f := fun x => (s,x)) (analyticAt_const.prod analyticAt_id)
    · intro z hz
      exact (han i j (s,z) ⟨hs,subset_closure hz⟩).2.1.comp
        (f := fun x => (s,x)) (analyticAt_const.prod analyticAt_id)
  obtain ⟨W,V,hWo,hMW,hWN,hVo,hK,hV,hR,hGeo⟩ :=
    hCommon M N V₀ L (fun p => (X p).1) (fun p => (X p).2.1) φ α c d G
      hM hN hMN ⟨s₀,hs₀⟩ hLo' hKV hLo (fun i => iInter_subset _ i) hfull hLover hφ
      (fun i j _ h => hLJ i j h) hG ha' hcal
  refine ⟨W,V,L,hWo,hMW,hWN,hVo,hK,?_,?_,?_⟩
  · intro i
    rw [← (hgeom s₀ hsN).1]
    exact (hGeo s₀ (hMW hs₀)).1 i
  · intro i j
    exact ⟨hLo i j,hLJ i j,hLover i j,hR i j,
      fun t hh => (han i j t hh).1,fun t hh => (han i j t hh).2.1,fun t hh => (han i j t hh).2.2⟩
  · intro s hs
    obtain ⟨_,ho,hat,hco,haff,hwin⟩ := hGeo s hs
    refine ⟨hat,hco,haff,ho,?_⟩
    intro i j l m q hq z hj hl hm
    have h : z ∈ T i j l m := hwin i j l m z hj hl hm
    exact ⟨ac_height hq (hPhys.2.1 i j).2.1 h.1,
      ac_height hq (hPhys.2.2.1 i j l).2.1 h.2.1,
      ac_height hq (hPhys.2.2.2.1 i j l m).2.1 h.2.2⟩

end ProjectiveTwistorEinsteinGerms.Cards
end
