module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_old_module_angles_v1_projective_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_original_module_symbol_v1_projective_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_1_relative_sky_contact_readout_v1_projective_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_relative_old_phase_analyticity_v1_projective_v1
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Normed.Module.Convex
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

private theorem openCone {W : Set H3ModQ} (h : IsOpen W) : IsOpen (h1SymbolCone W) :=
  (h.preimage (continuous_pi fun j => by
    fin_cases j
    · exact continuous_fst.comp continuous_fst
    · exact continuous_snd.comp continuous_fst)).inter (isOpen_ne.preimage continuous_snd)

private theorem inCone {q : H3ModQ} {W : Set H3ModQ} (hq : q ∈ W) {t : ℂ}
    (ht : t ≠ 0) : ((q 0,q 1),t) ∈ h1SymbolCone W :=
  ⟨by change (![q 0,q 1] : H3ModQ) ∈ W; rwa [angle_eta],ht⟩

private lemma readPair {ι : Type} {Q : IndependentOperatorTuple ι} {x : MPt}
    {i j : ι} {W Z : Set H3ModQ} {σ τ : P1P1Chart}
    (h : OpModOvPair Q x i j (h1SymbolCone Z) (h1SymbolCone W))
    (hi : Q.modPatch i = σ) (hj : Q.modPatch j = τ) :
    W ⊆ angleDomain σ τ ∧ MapsTo (h912OldAngleV1 σ τ) W Z := by
  subst σ τ
  constructor
  · intro q hq
    have hv := h.2.2.2.2.2.1 (inCone hq one_ne_zero)
    exact ⟨hv.2.1,hv.2.2.1⟩
  · intro q hq
    exact (h.2.2.2.2.2.2 _ (inCone hq one_ne_zero)).1

private lemma samePoint {σ τ : P1P1Chart} {q : H3ModQ} (hq : q ∈ angleDomain σ τ) :
    let z := h912OldAngleV1 σ τ q
    P1P1Same σ.1 σ.2 (q 0,q 1) τ.1 τ.2 (z 0,z 1) := by
  change P1P1Same σ.1 σ.2 (q 0,q 1) τ.1 τ.2 (p1p1Coord σ τ (q 0,q 1))
  constructor
  · by_cases h : σ.1 = τ.1
    · exact Or.inl ⟨h, by simp [p1p1Coord, p1FactorCoord, h]⟩
    · exact Or.inr ⟨h, hq.1 h, by simp [p1p1Coord, p1FactorCoord, h]⟩
  · by_cases h : σ.2 = τ.2
    · exact Or.inl ⟨h, by simp [p1p1Coord, p1FactorCoord, h]⟩
    · exact Or.inr ⟨h, hq.2 h, by simp [p1p1Coord, p1FactorCoord, h]⟩

private def halfFactor (a b : Bool) (z : ℂ) := if a = b then (1 : ℂ) else Complex.I * z⁻¹

private lemma oneFactor (a b : Bool) (i : Fin 2) (q : H3ModQ) (h : a ≠ b → q i ≠ 0) :
    AnalyticAt ℂ (fun w : H3ModQ => halfFactor a b (w i)) q ∧
    halfFactor a b (q i) ≠ 0 ∧
    ∀ v : H3ModQ, fderiv ℂ (fun w : H3ModQ => p1FactorCoord a b (w i)) q v =
      (halfFactor a b (q i)) ^ 2 * v i := by
  let L : H3ModQ →L[ℂ] ℂ := ContinuousLinearMap.proj i
  have ha : AnalyticAt ℂ (fun w : H3ModQ => w i) q := L.analyticAt q
  have hp : HasFDerivAt (fun w : H3ModQ => w i) L q := L.hasFDerivAt
  by_cases he : a = b
  · simp only [p1FactorCoord,halfFactor,ite_eq_left he,one_pow,one_mul]
    exact ⟨analyticAt_const,one_ne_zero,fun v => by rw [hp.fderiv]; rfl⟩
  · have hn := h he
    simp only [p1FactorCoord,halfFactor,ite_eq_right he]
    refine ⟨analyticAt_const.mul (ha.inv hn),mul_ne_zero Complex.I_ne_zero (inv_ne_zero hn),?_⟩
    intro v
    have hd : HasFDerivAt (fun w : H3ModQ => (w i)⁻¹) ((-(q i ^ 2)⁻¹) • L) q :=
      (hasDerivAt_inv hn).comp_hasFDerivAt q hp
    rw [hd.fderiv]
    change (-(q i ^ 2)⁻¹) * v i = _
    rw [mul_pow,Complex.I_sq,inv_pow,neg_one_mul]

private def jacRoot (σ τ : P1P1Chart) (q : H3ModQ) :=
  halfFactor σ.1 τ.1 (q 0) * halfFactor σ.2 τ.2 (q 1)

private lemma angularJacobian {σ τ : P1P1Chart} {q : H3ModQ} (hq : q ∈ angleDomain σ τ) :
    let χ := h912OldAngleV1 σ τ
    let J := jacRoot σ τ
    AnalyticAt ℂ J q ∧ J q ≠ 0 ∧
      J q ^ 2 =
        (fderiv ℂ (fun w => χ w 0) q ![1, 0] * fderiv ℂ (fun w => χ w 1) q ![0, 1] -
         fderiv ℂ (fun w => χ w 0) q ![0, 1] * fderiv ℂ (fun w => χ w 1) q ![1, 0]) := by
  intro χ J
  obtain ⟨ha,hne,hf⟩ := oneFactor σ.1 τ.1 0 q hq.1
  obtain ⟨hb,hn',hg⟩ := oneFactor σ.2 τ.2 1 q hq.2
  refine ⟨ha.mul hb,mul_ne_zero hne hn',?_⟩
  have e (v : H3ModQ) : fderiv ℂ (fun w => χ w 0) q v =
      (halfFactor σ.1 τ.1 (q 0)) ^ 2 * v 0 := hf v
  have d (v : H3ModQ) : fderiv ℂ (fun w => χ w 1) q v =
      (halfFactor σ.2 τ.2 (q 1)) ^ 2 * v 1 := hg v
  simp [e,d,J,jacRoot,mul_pow]

private lemma imageOpen {χ χ' : H3ModQ → H3ModQ} {W Z X : Set H3ModQ}
    (hZ : IsOpen Z) (hc : ContinuousOn χ' Z) (hm : MapsTo χ W Z)
    (hL : LeftInvOn χ' χ W) (hR : LeftInvOn χ χ' Z) (hx : X ⊆ W)
    (ho : IsOpen X) : IsOpen (χ '' X) := by
  have e : χ '' X = Z ∩ χ' ⁻¹' X := by
    ext z
    constructor
    · rintro ⟨q,hq,rfl⟩
      exact ⟨hm (hx hq),show χ' (χ q) ∈ X by rw [hL (hx hq)]; exact hq⟩
    · intro hz
      exact ⟨χ' z,hz.2,hR hz.1⟩
  rw [e]
  exact hc.isOpen_inter_preimage hZ ho

private lemma liftSmaller {ι : Type} {Q : IndependentOperatorTuple ι} {x : MPt} {i : ι}
    {U : Set F1PhasePt} {W X : Set H3ModQ}
    (h : OpModDomLiftsInto Q x i U (h1SymbolCone W))
    (hx : X ⊆ W) (ho : IsOpen X) : OpModDomLiftsInto Q x i U (h1SymbolCone X) := by
  have hs : h1SymbolCone X ⊆ h1SymbolCone W := fun _ hp => ⟨hx hp.1,hp.2⟩
  exact ⟨h.1,h.2.1,h.2.2.1,openCone ho,fun _ hp => ⟨hp.2,fun _ ht => ⟨hp.1,mul_ne_zero ht hp.2⟩⟩,
    hs.trans h.2.2.2.2.2.1,fun _ hp => h.2.2.2.2.2.2 _ (hs hp)⟩

private lemma pairSmaller {ι : Type} {Q : IndependentOperatorTuple ι} {x : MPt} {i j : ι}
    {σ τ : P1P1Chart} {W Z X Y : Set H3ModQ}
    (h : OpModOvPair Q x i j (h1SymbolCone Z) (h1SymbolCone W))
    (hi : Q.modPatch i = σ) (hj : Q.modPatch j = τ)
    (hx : X ⊆ W) (hy : Y ⊆ Z) (ox : IsOpen X) (oy : IsOpen Y)
    (hm : MapsTo (h912OldAngleV1 σ τ) X Y) :
    OpModOvPair Q x i j (h1SymbolCone Y) (h1SymbolCone X) := by
  subst σ τ
  have hs : h1SymbolCone X ⊆ h1SymbolCone W := fun _ hp => ⟨hx hp.1,hp.2⟩
  have ht : h1SymbolCone Y ⊆ h1SymbolCone Z := fun _ hp => ⟨hy hp.1,hp.2⟩
  exact ⟨openCone oy,fun _ hp => ⟨hp.2,fun _ he => ⟨hp.1,mul_ne_zero he hp.2⟩⟩,
    ht.trans h.2.2.1,openCone ox,fun _ hp => ⟨hp.2,fun _ he => ⟨hp.1,mul_ne_zero he hp.2⟩⟩,
    hs.trans h.2.2.2.2.2.1,fun _ hp => ⟨hm hp.1,hp.2⟩⟩

/-- Recover both changes directly from the actual overlap. Each reciprocal
ruling contributes the factor i/z. The old scale comes from the contact
readout and the old mark from the given projective calibration. -/
theorem S_9_12_old_module_angles_v1_projective_v1_v1
    (hReadout : T_h_1_relative_sky_contact_readout_v1_projective_v1)
    (hPhase : T_h_4c2d_relative_old_phase_analyticity_v1_projective_v1)
    (hSymbol : T_9_12_original_module_symbol_v1_projective_v1) : T_9_12_old_module_angles_v1_projective_v1 := by
  intro k ι V E U₀ C α β _ _ _ _ _ _ _ a Tin R D L O sites F c d b σ τ Ω W Z H
    s₀ hs₀ q₀ hq₀ B i j Q χ χ' Y f m
  obtain ⟨hw,hm⟩ := readPair (H.forward s₀ hs₀) (H.patch_i s₀ hs₀) (H.patch_j s₀ hs₀)
  obtain ⟨hz,hn⟩ := readPair (H.backward s₀ hs₀) (H.patch_j s₀ hs₀) (H.patch_i s₀ hs₀)
  have ha : AnalyticOnNhd ℂ χ W := (angle_an σ τ).mono hw
  have hb : AnalyticOnNhd ℂ χ' Z := (angle_an τ σ).mono hz
  have hl : LeftInvOn χ' χ W := fun q _ => angle_cancel σ τ q
  have hr : LeftInvOn χ χ' Z := fun q _ => angle_cancel τ σ q
  have hRead := hReadout a Tin R D L O sites F.base
  dsimp only at hRead
  have hY₀ : AnalyticOnNhd ℂ Y (F.base.rootAtlas.X c ×ˢ F.base.rootAtlas.V c) := by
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
  let U := Ω ×ˢ W
  have hY : AnalyticOnNhd ℂ Y U := hY₀.mono (Set.prod_mono H.root_i H.angles_i)
  have hP (p : B × H3ModQ) (hp : p ∈ U) :
      (p.1.1,Y p) ∈ h1RelativeContactOverlapV1 F.param
        (fun s => opToCalibratedAffine (O s.1 s.2)) i j := by
    have hO := F.base.fibre p.1.1 ((F.base.opParent b).param_subset (H.old_param _ hp.1))
    have hv := (H.forward p.1 hp.1).2.2.2.2.2.1 (inCone hp.2 one_ne_zero)
    have he : f1PhaseToContact (f1ContactToPhase (Y p) 1) = Y p := by
      funext l
      fin_cases l <;> simp [f1PhaseToContact,f1ContactToPhase]
    have hw : f1PhaseToContact (f1ContactToPhase (Y p) 1) ∈ (Q p.1).OY i j :=
      (hO.2.2.2.2.2.1 i j).1 hv.2.2.2.2.2.1
    rw [he] at hw
    exact ⟨(F.skyParent_subset (H.sky hp.1)).2.1,hw⟩
  have hφ : AnalyticOnNhd ℂ f U := by
    intro p hp
    have ht : AnalyticAt ℂ (fun v : B × H3ModQ => v.1.1) p :=
      analyticAt_fst.comp_of_eq analyticAt_fst rfl
    exact ((hPhase F).2.1 i j _ (hP p hp)).comp_of_eq (ht.prod (hY p hp)) rfl
  have hf (p : B × H3ModQ) (hp : p ∈ U) : f p ≠ 0 := ((hPhase F).1 i j _ (hP p hp)).2
  obtain ⟨_,hMark,_,hM,_⟩ := hSymbol F c d b σ τ Ω W Z H ha hb hm hn hr hY
  have hJ : AnalyticOnNhd ℂ (jacRoot σ τ) W := fun _ hq => (angularJacobian (hw hq)).1
  have hImage {X : Set H3ModQ} (hx : X ⊆ W) :
      χ '' X ⊆ Z ∧ MapsTo χ' (χ '' X) X ∧ χ' '' (χ '' X) = X ∧
      (IsOpen X ↔ IsOpen (χ '' X)) ∧ (IsPreconnected X ↔ IsPreconnected (χ '' X)) := by
    have hs : χ '' X ⊆ Z := by
      rintro _ ⟨q,hq,rfl⟩
      exact hm (hx hq)
    have ht : MapsTo χ' (χ '' X) X := by
      rintro _ ⟨q,hq,rfl⟩
      rw [hl (hx hq)]
      exact hq
    have he : χ' '' (χ '' X) = X := by
      refine Subset.antisymm ht.image_subset ?_
      exact fun q hq => ⟨χ q,⟨q,hq,rfl⟩,hl (hx hq)⟩
    refine ⟨hs,ht,he,⟨imageOpen H.open_source hb.continuousOn hm hl hr hx,?_⟩,
      ⟨fun h => h.image χ (ha.continuousOn.mono hx),?_⟩⟩
    · intro h
      exact he ▸ imageOpen H.open_target ha.continuousOn hn hr hl hs h
    · intro h
      exact he ▸ h.image χ' (hb.continuousOn.mono hs)
  have hSmall (X : Set H3ModQ) (hx : X ⊆ W) (Δ : Set B) (hΔ : Δ ⊆ Ω)
      (oΔ : IsOpen Δ) (ox : IsOpen X) :
      H912OldModuleOverlapV1Projective F c d b σ τ Δ X (χ '' X) := by
    obtain ⟨hs,ht,_,ho,_⟩ := hImage hx
    have oy := ho.mp ox
    exact ⟨H.label_i,H.label_j,oΔ,ox,oy,hΔ.trans H.sky,hΔ.trans H.root_i,hΔ.trans H.root_j,
      hx.trans H.angles_i,hs.trans H.angles_j,fun s h => H.old_param s (hΔ h),
      fun s h => H.patch_i s (hΔ h),fun s h => H.patch_j s (hΔ h),
      fun s h => pairSmaller (H.forward s (hΔ h)) (H.patch_i s (hΔ h)) (H.patch_j s (hΔ h))
        hx hs ox oy (fun q hq => ⟨q,hq,rfl⟩),
      fun s h => pairSmaller (H.backward s (hΔ h)) (H.patch_j s (hΔ h)) (H.patch_i s (hΔ h))
        hs hx oy ox ht,
      fun s h => liftSmaller (H.lift_i s (hΔ h)) hx ox,
      fun s h => liftSmaller (H.lift_j s (hΔ h)) hs oy⟩
  refine ⟨ha,hb,hm,hn,hl,hr,fun p hp => (ha p.2 hp.2).comp_of_eq analyticAt_snd rfl,
    fun p hp => (hb p.2 hp.2).comp_of_eq analyticAt_snd rfl,hY,hφ,
    fun p hp => (hφ p hp).inv (hf p hp),hMark,?_,fun s hs => (hM (s,q₀) ⟨hs,hq₀⟩).2.1,
    jacRoot σ τ,hJ,fun p hp => (hJ p.2 hp.2).comp_of_eq analyticAt_snd rfl,?_,?_,?_,?_⟩
  · intro s hs
    exact (hMark (s,q₀) ⟨hs,hq₀⟩).comp_of_eq (analyticAt_id.prod analyticAt_const) rfl
  · intro s hs q hq
    exact ⟨hm hq,hl hq,inv_ne_zero (hf (s,q) ⟨hs,hq⟩),(angularJacobian (hw hq)).2⟩
  · intro q hq
    refine ⟨(hw hq).1,(hw hq).2,samePoint (hw hq),?_⟩
    intro s hs
    have hne := hf (s,q) ⟨hs,hq⟩
    refine ⟨hne,(hM (s,q) ⟨hs,hq⟩).2.1,?_⟩
    intro t ht
    have hnz := mul_ne_zero (inv_ne_zero hne) ht
    exact ⟨hnz,(H.lift_i s hs).2.2.2.2.2.1 (inCone hq ht),
      (H.lift_j s hs).2.2.2.2.2.1 (inCone (hm hq) hnz)⟩
  · intro X hx
    obtain ⟨hs,ht,he,ho,hc⟩ := hImage hx
    refine ⟨hs,he,ht,ho,hc,⟨fun h => ⟨q₀,h,rfl⟩,?_⟩,hSmall X hx⟩
    intro h
    have h' := ht h
    rwa [hl hq₀] at h'
  · intro W₀ hW₀ Z₀ hZ₀
    obtain ⟨ε,hε,hsub⟩ := Metric.mem_nhds_iff.mp (inter_mem (H.open_target.mem_nhds hq₀)
      (inter_mem hW₀ ((ha q₀ hq₀).continuousAt.preimage_mem_nhds hZ₀)))
    let X := Metric.ball q₀ ε
    have hx : X ⊆ W := fun _ h => (hsub h).1
    have hq : q₀ ∈ X := Metric.mem_ball_self hε
    have ox : IsOpen X := Metric.isOpen_ball
    have cx : IsPreconnected X := (convex_ball q₀ ε).isPreconnected
    obtain ⟨hs,ht,_,ho,hc⟩ := hImage hx
    refine ⟨X,χ '' X,ox,cx,hq,hx,fun _ h => (hsub h).2.1,rfl,ho.mp ox,hc.mp cx,
      ⟨q₀,hq,rfl⟩,hs,?_,fun q h => ⟨q,h,rfl⟩,ht,hSmall X hx Ω Subset.rfl H.open_base ox⟩
    rintro _ ⟨q,h,rfl⟩
    exact (hsub h).2.2

end ProjectiveTwistorEinsteinGerms.Cards
end
