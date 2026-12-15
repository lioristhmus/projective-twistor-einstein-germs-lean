module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_actual_module_pair_v1_projective_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_1_relative_sky_contact_readout_v1_projective_v1
public import Mathlib.Tactic.FinCases
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Analytic.Linear

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Set Filter
open scoped Topology Matrix

private theorem angle_eta (q : H3ModQ) : (![q 0,q 1] : H3ModQ) = q := by
  funext i
  fin_cases i <;> rfl

private def angleDomain (σ τ : P1P1Chart) : Set H3ModQ :=
  {q | (σ.1 ≠ τ.1 → q 0 ≠ 0) ∧ (σ.2 ≠ τ.2 → q 1 ≠ 0)}

private theorem angle_open (σ τ : P1P1Chart) : IsOpen (angleDomain σ τ) := by
  have h (a b : Bool) (i : Fin 2) : IsOpen {q : H3ModQ | a ≠ b → q i ≠ 0} := by
    by_cases he : a = b
    · simp [he]
    · simpa [he] using (isOpen_ne.preimage (continuous_apply i) :
        IsOpen {q : H3ModQ | q i ≠ 0})
  exact (h σ.1 τ.1 0).inter (h σ.2 τ.2 1)

private theorem angle_an (σ τ : P1P1Chart) :
    AnalyticOnNhd ℂ (h912OldAngleV1 σ τ) (angleDomain σ τ) := by
  intro q hq
  have h (a b : Bool) (i : Fin 2) (hi : a ≠ b → q i ≠ 0) :
      AnalyticAt ℂ (fun v : H3ModQ => p1FactorCoord a b (v i)) q := by
    have hp : AnalyticAt ℂ (fun v : H3ModQ => v i) q :=
      (ContinuousLinearMap.proj (R := ℂ) i).analyticAt q
    by_cases he : a = b
    · simp only [p1FactorCoord, ite_eq_left he]
      exact hp
    · simp only [p1FactorCoord, ite_eq_right he]
      exact hp.inv (hi he)
  apply analyticAt_pi_iff.mpr
  intro l
  fin_cases l
  · exact h _ _ 0 hq.1
  · exact h _ _ 1 hq.2

private theorem angle_maps (σ τ : P1P1Chart) :
    MapsTo (h912OldAngleV1 σ τ) (angleDomain σ τ) (angleDomain τ σ) := by
  intro q hq
  constructor
  · intro h
    change p1FactorCoord σ.1 τ.1 (q 0) ≠ 0
    simpa [p1FactorCoord, Ne.symm h] using hq.1 (Ne.symm h)
  · intro h
    change p1FactorCoord σ.2 τ.2 (q 1) ≠ 0
    simpa [p1FactorCoord, Ne.symm h] using hq.2 (Ne.symm h)

private theorem angle_cancel (σ τ : P1P1Chart) (q : H3ModQ) :
    h912OldAngleV1 τ σ (h912OldAngleV1 σ τ q) = q := by
  have e (a b : Bool) (z : ℂ) : p1FactorCoord b a (p1FactorCoord a b z) = z := by
    by_cases h : a = b
    · simp [p1FactorCoord, h]
    · simp [p1FactorCoord, h, Ne.symm h]
  funext i
  fin_cases i
  · exact e _ _ _
  · exact e _ _ _

private def pairSide (σ τ : P1P1Chart) (U V : Set H3ModQ) :=
  angleDomain σ τ ∩ U ∩ h912OldAngleV1 σ τ ⁻¹' V

private theorem side_open (σ τ : P1P1Chart) {U V : Set H3ModQ} (hU : IsOpen U)
    (hV : IsOpen V) : IsOpen (pairSide σ τ U V) :=
  ((angle_an σ τ).continuousOn.mono inter_subset_left).isOpen_inter_preimage
    ((angle_open σ τ).inter hU) hV

private theorem side_maps (σ τ : P1P1Chart) (U V : Set H3ModQ) :
    MapsTo (h912OldAngleV1 σ τ) (pairSide σ τ U V) (pairSide τ σ V U) := by
  intro q hq
  exact ⟨⟨angle_maps σ τ hq.1.1,hq.2⟩, show h912OldAngleV1 τ σ (h912OldAngleV1 σ τ q) ∈ U
    from (angle_cancel σ τ q).symm ▸ hq.1.2⟩

private theorem openCone {W : Set H3ModQ} (h : IsOpen W) : IsOpen (h1SymbolCone W) :=
  (h.preimage (continuous_pi fun j => by
    fin_cases j
    · exact continuous_fst.comp continuous_fst
    · exact continuous_snd.comp continuous_fst)).inter (isOpen_ne.preimage continuous_snd)

private theorem liftCone {ι : Type} {Q : IndependentOperatorTuple ι} {x : MPt} {i : ι}
    {U U₀ : Set F1PhasePt} {W W₀ : Set H3ModQ}
    (h : OpModDomLiftsInto Q x i U₀ (h1SymbolCone W₀))
    (hU : IsOpen U) (hc : f1IsConic U) (hin : U ⊆ Q.UOp i)
    (hw : IsOpen W) (hs : W ⊆ W₀)
    (hl : ∀ q ∈ W, h1SymbolSkyLift Q x i ((q 0,q 1),1) ∈ U) :
    OpModDomLiftsInto Q x i U (h1SymbolCone W) := by
  have hsub : h1SymbolCone W ⊆ h1SymbolCone W₀ := fun _ hp => ⟨hs hp.1,hp.2⟩
  refine ⟨hU,hc,hin,openCone hw,fun _ hp => ⟨hp.2,fun _ ht => ⟨hp.1,mul_ne_zero ht hp.2⟩⟩,
    fun _ hp => h.2.2.2.2.2.1 (hsub hp),?_⟩
  intro p hp
  refine ⟨(h.2.2.2.2.2.2 p (hsub hp)).1,?_⟩
  have he (y : P9Pt) (t : ℂ) :
      ((f1ContactToPhase y 1).1,t • (f1ContactToPhase y 1).2) = f1ContactToPhase y t := by
    refine Prod.ext rfl (funext ?_)
    intro l
    fin_cases l <;> simp [f1ContactToPhase]
  rw [← he]
  exact hc _ (hl ![p.1.1,p.1.2] hp.1) p.2 hp.2

private theorem coneOverlap {ι : Type} {Q : IndependentOperatorTuple ι} {x : MPt}
    {i j : ι} {σ τ : P1P1Chart} {U U' : Set F1PhasePt} {W Z : Set H3ModQ}
    (hAt : IsHoloAtlas 5 Q.UY Q.OY Q.phiY)
    (hSky : IsSkyAt Q.OY Q.phiY Q.alphaY Q.cY Q.Q x)
    (hi : Q.modPatch i = σ) (hj : Q.modPatch j = τ)
    (hL : OpModDomLiftsInto Q x i U (h1SymbolCone W))
    (hR : OpModDomLiftsInto Q x j U' (h1SymbolCone Z))
    (hU : U ⊆ Q.OOp i j)
    (hd : W ⊆ angleDomain σ τ) (hm : MapsTo (h912OldAngleV1 σ τ) W Z) :
    h1SymbolCone W ⊆ opModDomOv Q x i j ∧
    ∀ p ∈ h1SymbolCone W, (p1p1Coord (Q.modPatch i) (Q.modPatch j) p.1,p.2) ∈ h1SymbolCone Z := by
  subst σ τ
  have hmap : ∀ p ∈ h1SymbolCone W,
      (p1p1Coord (Q.modPatch i) (Q.modPatch j) p.1,p.2) ∈ h1SymbolCone Z :=
    fun p hp => ⟨hm hp.1,hp.2⟩
  refine ⟨?_,hmap⟩
  intro p hp
  let σ := Q.modPatch i
  let τ := Q.modPatch j
  let v := p1p1Coord σ τ p.1
  have hD := hd hp.1
  have hSame : P1P1Same σ.1 σ.2 p.1 τ.1 τ.2 v := by
    constructor
    · by_cases h : σ.1 = τ.1
      · exact Or.inl ⟨h, by simp [v, p1p1Coord, p1FactorCoord, h]⟩
      · exact Or.inr ⟨h, hD.1 h, by simp [v, p1p1Coord, p1FactorCoord, h]⟩
    · by_cases h : σ.2 = τ.2
      · exact Or.inl ⟨h, by simp [v, p1p1Coord, p1FactorCoord, h]⟩
      · exact Or.inr ⟨h, hD.2 h, by simp [v, p1p1Coord, p1FactorCoord, h]⟩
  have hEq := hSky.1 _ _ _ _ _ _ hSame
  have hj' := (hR.2.2.2.2.2.2 _ (hmap p hp)).1
  have hl := hL.2.2.2.2.2.2 p hp
  refine ⟨hL.2.2.2.2.2.1 hp,hD.1,hD.2,hl.1,?_,hU hl.2,hR.2.2.2.2.2.1 (hmap p hp)⟩
  exact (hAt.2.2.2.2.2.2.1 _ _ j _ hEq.1 (by rw [hEq.2]; exact hj')).1

private theorem chartOpen (hReadout : T_h_1_relative_sky_contact_readout_v1_projective_v1)
    {k : ℕ} {ι V E U C α β : Type}
    [Fintype ι] [Fintype V] [Fintype E] [Fintype U] [Fintype C] [Fintype α] [Fintype β]
    {a : GenerationInput k} {Tin R : ℝ} {D : ConditionedDiagramData k V E U C}
    {L : GenerationParam k → ℂ → ℂ} {O : GenerationParam k → ℂ → IndependentOperatorTuple ι}
    {sites : Set (H1PassivePointV1 k)}
    (F : H1BoundedIndependentFamilyRelativeV2 (α := α) (β := β) a Tin R D L O sites)
    (c : α) (s : H1PassivePointV1 k) (q : H3ModQ)
    (hs : s ∈ F.base.rootAtlas.X c) (hq : q ∈ F.base.rootAtlas.V c)
    (A : Set F1PhasePt) (ha : IsOpen A)
    (h₀ : h1SymbolSkyLift (O s.1.1 s.1.2) s.2 (F.base.rootAtlas.index c)
      ((q 0,q 1),1) ∈ A) :
    let i := F.base.rootAtlas.index c
    let Y := fun p : H1PassivePointV1 k × H3ModQ =>
      let o := O p.1.1.1 p.1.1.2
      atlasCoord o.phiY (o.Q p.1.2 (o.modPatch i).1 (o.modPatch i).2 (p.2 0,p.2 1)) i
    AnalyticOnNhd ℂ Y (F.base.rootAtlas.X c ×ˢ F.base.rootAtlas.V c) ∧
      ∃ (B : Set (H1PassivePointV1 k)) (J : Set H3ModQ),
        B ∈ 𝓝 s ∧ J ∈ 𝓝 q ∧
        ∀ s' ∈ B, ∀ q' ∈ J, h1SymbolSkyLift (O s'.1.1 s'.1.2) s'.2 i ((q' 0,q' 1),1) ∈ A := by
  intro i Y
  have hRead := hReadout a Tin R D L O sites F.base
  dsimp only at hRead
  have hY : AnalyticOnNhd ℂ Y (F.base.rootAtlas.X c ×ˢ F.base.rootAtlas.V c) := by
    have ho := (F.base.rootAtlas.open_base c).prod (F.base.rootAtlas.open_angle c)
    obtain ⟨_, ⟨hDen,hRatio⟩,_⟩ := hRead.2 c
    intro p hp
    apply analyticAt_pi_iff.mpr
    intro j
    have hDiv : AnalyticAt ℂ
        (fun v : H1PassivePointV1 k × H3ModQ =>
          h1CoordSymbolActionReadV2 F.base c j v /
            opModPrincipal 0 (F.base.rootAtlas.standard c v.1 (F.base.localGenerator c v.1))
              (v.2 0,v.2 1) 1) p :=
      (F.coord_action_an c j p hp).div (hDen p hp) (hRatio p hp).1
    refine hDiv.congr ?_
    filter_upwards [ho.mem_nhds hp] with v hv
    exact (hRatio v hv).2 j
  have hco : Continuous (fun y : P9Pt => f1ContactToPhase y 1) := by
    apply Continuous.prodMk
    · apply continuous_pi
      intro l
      fin_cases l <;> exact continuous_apply _
    · apply continuous_pi
      intro l
      fin_cases l
      · exact continuous_const
      · exact continuous_const.mul (continuous_apply _)
      · exact continuous_const.mul (continuous_apply _)
  have hc : ContinuousAt (fun p => f1ContactToPhase (Y p) 1) (s,q) :=
    hco.continuousAt.comp (hY _ ⟨hs,hq⟩).continuousAt
  have hp : (fun p => f1ContactToPhase (Y p) 1) ⁻¹' A ∈ 𝓝 (s,q) :=
    hc.preimage_mem_nhds (ha.mem_nhds h₀)
  obtain ⟨B,hB,J,hJ,hBJ⟩ := mem_nhds_prod_iff.mp hp
  exact ⟨hY,B,J,hB,hJ,fun s' hs' q' hq' => hBJ (show (s',q') ∈ B ×ˢ J from ⟨hs',hq'⟩)⟩

/-- Use the supplied coordinate readings only on their original root
charts, then freeze the two discrete patches and intersect the angular
neighborhoods with the opposite pullbacks. -/
theorem S_9_12_actual_module_pair_v1_projective_v1_v1 (hRead : T_h_1_relative_sky_contact_readout_v1_projective_v1) :
    T_9_12_actual_module_pair_v1_projective_v1 := by
  intro k ι V E U C α β _ _ _ _ _ _ _ a Tin R D L O sites F c d s₀ q₀ i j σ τ χ χ'
    hc hd h0 h1 Ω₀ hΩ₀ W₀ hW₀ Z₀ hZ₀
  obtain ⟨hCi,hXi,hVi⟩ := F.base.rootCore_actual c hc
  obtain ⟨hCj,hXj,hVj⟩ := F.base.rootCore_actual d hd
  have hs : s₀ ∈ F.skyParent := F.skyParent_core (F.base.labelledCore_actual i _ hCi).1
  obtain ⟨b,hi,hj,hp,hi₀,hj₀⟩ := F.base.overlap_cover i j s₀ q₀ hCi hCj h0 h1
  let P := F.base.opParent b
  obtain ⟨hYi,Bi,Ji,hBi,hJi,hLi⟩ := chartOpen hRead F c s₀ q₀ hXi hVi P.U_i P.U_i_open
    (P.buffers.choose_spec.2.1 _ hi₀ (Metric.mem_ball_self P.buffers.choose_spec.1))
  obtain ⟨hYj,Bj,Jj,hBj,hJj,hLj⟩ := chartOpen hRead F d s₀ (χ q₀) hXj hVj P.U_j P.U_j_open
    (P.buffers.choose_spec.2.2 _ hj₀ (Metric.mem_ball_self P.buffers.choose_spec.1))
  have hall : ∀ᶠ s : H1PassivePointV1 k in 𝓝 s₀,
      s ∈ Ω₀ ∧ s ∈ F.skyParent ∧ s ∈ F.base.rootAtlas.X c ∧ s ∈ F.base.rootAtlas.X d ∧
      s.1 ∈ P.param ∧ (O s.1.1 s.1.2).modPatch i = σ ∧ (O s.1.1 s.1.2).modPatch j = τ ∧
      s ∈ Bi ∧ s ∈ Bj := by
    filter_upwards [hΩ₀,F.skyParent_open.mem_nhds hs,(F.base.rootAtlas.open_base c).mem_nhds hXi,
      (F.base.rootAtlas.open_base d).mem_nhds hXj,(P.param_open.preimage continuous_fst).mem_nhds hp,
      F.modPatch_locally_constant c s₀ hXi,F.modPatch_locally_constant d s₀ hXj,hBi,hBj]
      with s h a b c d e f g j
    exact ⟨h,a,b,c,d,e,f,g,j⟩
  obtain ⟨Ω,hΩ,ho,hsΩ⟩ := mem_nhds_iff.mp hall
  obtain ⟨I,hI,hoi,hqi⟩ := mem_nhds_iff.mp (inter_mem hW₀
    (inter_mem ((F.base.rootAtlas.open_angle c).mem_nhds hVi) hJi))
  obtain ⟨J,hJ,hoj,hqj⟩ := mem_nhds_iff.mp (inter_mem hZ₀
    (inter_mem ((F.base.rootAtlas.open_angle d).mem_nhds hVj) hJj))
  let W := pairSide σ τ I J
  let Z := pairSide τ σ J I
  have hw : IsOpen W := side_open σ τ hoi hoj
  have hz : IsOpen Z := side_open τ σ hoj hoi
  have hq : q₀ ∈ W := ⟨⟨⟨h0,h1⟩,hqi⟩,hqj⟩
  have hfw : MapsTo χ W Z := side_maps σ τ I J
  have hbw : MapsTo χ' Z W := side_maps τ σ J I
  have hwi : W ⊆ F.base.rootAtlas.V c := fun _ h => (hI h.1.2).2.1
  have hzj : Z ⊆ F.base.rootAtlas.V d := fun _ h => (hJ h.1.2).2.1
  have hxi : Ω ⊆ F.base.rootAtlas.X c := fun _ h => (hΩ h).2.2.1
  have hxj : Ω ⊆ F.base.rootAtlas.X d := fun _ h => (hΩ h).2.2.2.1
  refine ⟨b,Ω,W,Z,?_,hsΩ,fun _ h => (hΩ h).1,hq,fun _ h => (hI h.1.2).1,hfw hq,
    fun _ h => (hJ h.1.2).1,(angle_an σ τ).mono (fun _ h => h.1.1),
    (angle_an τ σ).mono (fun _ h => h.1.1),hfw,hbw,
    fun q _ => angle_cancel σ τ q,fun q _ => angle_cancel τ σ q,
    hYi.mono (Set.prod_mono hxi hwi),hYj.mono (Set.prod_mono hxj hzj)⟩
  have hsky : Ω ⊆ F.skyParent := fun _ h => (hΩ h).2.1
  have hparam : ∀ s ∈ Ω, s.1 ∈ P.param := fun _ h => (hΩ h).2.2.2.2.1
  have hpi : ∀ s ∈ Ω, (O s.1.1 s.1.2).modPatch i = σ := fun _ h => (hΩ h).2.2.2.2.2.1
  have hpj : ∀ s ∈ Ω, (O s.1.1 s.1.2).modPatch j = τ := fun _ h => (hΩ h).2.2.2.2.2.2.1
  have hOp (s) (hs : s ∈ Ω) : P.U_i ⊆ (O s.1.1 s.1.2).OOp i j ∧
      P.U_j ⊆ (O s.1.1 s.1.2).OOp j i := by
    obtain ⟨hUi,_,_,hUj,_⟩ := P.actual s.1 (hparam s hs)
    change P.i = i at hi
    change P.j = j at hj
    rw [hi,hj] at hUi hUj
    exact ⟨hUi,hUj⟩
  have hobj (s) (hs : s ∈ Ω) := F.base.fibre s.1 (P.param_subset (hparam s hs))
  have hlt (s) (hs : s ∈ Ω) : OpModDomLiftsInto (O s.1.1 s.1.2) s.2 i P.U_i (h1SymbolCone W) := by
    obtain ⟨_,h⟩ := F.base.rootAtlas.lift c s (hxi hs)
    exact liftCone h P.U_i_open P.U_i_conic ((hOp s hs).1.trans ((hobj s hs).1.2.1 i j).2.2)
      hw hwi (fun _ hq' => hLi s (hΩ hs).2.2.2.2.2.2.2.1 _ (hI hq'.1.2).2.2)
  have hls (s) (hs : s ∈ Ω) : OpModDomLiftsInto (O s.1.1 s.1.2) s.2 j P.U_j (h1SymbolCone Z) := by
    obtain ⟨_,h⟩ := F.base.rootAtlas.lift d s (hxj hs)
    exact liftCone h P.U_j_open P.U_j_conic ((hOp s hs).2.trans ((hobj s hs).1.2.1 j i).2.2)
      hz hzj (fun _ hq' => hLj s (hΩ hs).2.2.2.2.2.2.2.2 _ (hJ hq'.1.2).2.2)
  have hov (s) (hs : s ∈ Ω) :
      OpModOvPair (O s.1.1 s.1.2) s.2 i j (h1SymbolCone Z) (h1SymbolCone W) ∧
      OpModOvPair (O s.1.1 s.1.2) s.2 j i (h1SymbolCone W) (h1SymbolCone Z) := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,hCal,_,_⟩ := hobj s hs
    have ht := hlt s hs
    have hr := hls s hs
    have hS := F.sky_at s (hsky hs)
    have hf := coneOverlap hCal.1.1 hS (hpi s hs) (hpj s hs) ht hr (hOp s hs).1
      (fun _ h => h.1.1) hfw
    have hb := coneOverlap hCal.1.1 hS (hpj s hs) (hpi s hs) hr ht (hOp s hs).2
      (fun _ h => h.1.1) hbw
    exact ⟨⟨openCone hz,hr.2.2.2.2.1,hb.1,openCone hw,ht.2.2.2.2.1,hf.1,hf.2⟩,
      ⟨openCone hw,ht.2.2.2.2.1,hf.1,openCone hz,hr.2.2.2.2.1,hb.1,hb.2⟩⟩
  exact ⟨hi,hj,ho,hw,hz,hsky,hxi,hxj,hwi,hzj,hparam,hpi,hpj,
    fun s hs => (hov s hs).1,fun s hs => (hov s hs).2,hlt,hls⟩

end ProjectiveTwistorEinsteinGerms.Cards
end

