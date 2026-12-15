module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2d_lorentz_real_family_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_lorentz_family_subchart_quant_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_lorentz_family_schwarz_and_prod_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4a_sheaf_contact_quant_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_2_contact_factor_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4b2a_linear_and_sheaf_mod_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_f_1_local_model_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Metric Filter Set
open scoped Topology BigOperators Matrix Classical

/-! ### Part 1: Basic Phase/Contact Helpers & Translation Family Analyticity -/

private abbrev s33b2a1a_p2 (j : Fin 2) : H3ModQ →L[ℂ] ℂ :=
  ContinuousLinearMap.proj (R := ℂ) (ι := Fin 2) (φ := fun _ => ℂ) j
private abbrev s33b2a1a_p3 (j : Fin 3) : (Fin 3 → ℂ) →L[ℂ] ℂ :=
  ContinuousLinearMap.proj (R := ℂ) (ι := Fin 3) (φ := fun _ => ℂ) j
private abbrev s33b2a1a_p5 (j : Fin 5) : P9Pt →L[ℂ] ℂ :=
  ContinuousLinearMap.proj (R := ℂ) (ι := Fin 5) (φ := fun _ => ℂ) j
private def s33b2a1a_qCoord : H2ContactPt →L[ℂ] H3ModQ :=
  (ContinuousLinearMap.fst ℂ H3ModQ H3ModQ).comp (ContinuousLinearMap.snd ℂ ℂ (H3ModQ × H3ModQ))
private def s33b2a1a_pCoord : H2ContactPt →L[ℂ] H3ModQ :=
  (ContinuousLinearMap.snd ℂ H3ModQ H3ModQ).comp (ContinuousLinearMap.snd ℂ ℂ (H3ModQ × H3ModQ))

private def s33b2a1a_p9ToH2CLM : P9Pt →L[ℂ] H2ContactPt :=
  (s33b2a1a_p5 0).prod
    ((ContinuousLinearMap.pi fun j : Fin 2 => match j with | 0 => s33b2a1a_p5 1 | 1 => s33b2a1a_p5 4).prod
      (ContinuousLinearMap.pi fun j : Fin 2 => match j with | 0 => s33b2a1a_p5 2 | 1 => s33b2a1a_p5 3))

private def s33b2a1a_h2ToP9CLM : H2ContactPt →L[ℂ] P9Pt :=
  ContinuousLinearMap.pi fun j : Fin 5 =>
    match j with
    | 0 => ContinuousLinearMap.fst ℂ ℂ (H3ModQ × H3ModQ)
    | 1 => (s33b2a1a_p2 0).comp s33b2a1a_qCoord
    | 2 => (s33b2a1a_p2 0).comp s33b2a1a_pCoord
    | 3 => (s33b2a1a_p2 1).comp s33b2a1a_pCoord
    | 4 => (s33b2a1a_p2 1).comp s33b2a1a_qCoord

private lemma s33b2a1a_p9ToH2_eq : p9ToH2Pt = s33b2a1a_p9ToH2CLM := by
  funext x; exact Prod.ext rfl (Prod.ext (by ext j; fin_cases j <;> rfl) (by ext j; fin_cases j <;> rfl))
private lemma s33b2a1a_h2ToP9_eq : h2ToP9Pt = s33b2a1a_h2ToP9CLM := by ext x j; fin_cases j <;> rfl
private lemma s33b2a1a_p9ToH2_h2ToP9 (x : H2ContactPt) : p9ToH2Pt (h2ToP9Pt x) = x := by
  rcases x with ⟨z, q, p⟩
  exact Prod.ext rfl (Prod.ext (by ext j; fin_cases j <;> rfl) (by ext j; fin_cases j <;> rfl))
private lemma s33b2a1a_h2ToP9_p9ToH2 (y : P9Pt) : h2ToP9Pt (p9ToH2Pt y) = y := by ext j; fin_cases j <;> rfl

private lemma s33b2a1a_phaseToContact_an (z : F1PhasePt) (hz : z.2 0 ≠ 0) :
    AnalyticAt ℂ f1PhaseToContact z := by
  have hy (j : Fin 3) : AnalyticAt ℂ (fun q : F1PhasePt => q.1 j) z :=
    ((s33b2a1a_p3 j).comp (ContinuousLinearMap.fst ℂ (Fin 3 → ℂ) (Fin 3 → ℂ))).analyticAt z
  have hp (j : Fin 3) : AnalyticAt ℂ (fun q : F1PhasePt => q.2 j) z :=
    ((s33b2a1a_p3 j).comp (ContinuousLinearMap.snd ℂ (Fin 3 → ℂ) (Fin 3 → ℂ))).analyticAt z
  have hEq : f1PhaseToContact = fun q j =>
      match j with | 0 => q.1 0 | 1 => q.1 1 | 2 => q.2 1 / q.2 0 | 3 => q.2 2 / q.2 0 | 4 => q.1 2 := by
    ext q j; fin_cases j <;> rfl
  rw [hEq]; refine AnalyticAt.pi fun j => ?_
  fin_cases j
  · exact hy 0
  · exact hy 1
  · exact (hp 1).div (hp 0) hz
  · exact (hp 2).div (hp 0) hz
  · exact hy 2

private lemma s33b2a1a_contactToPhase1_an (x : H2ContactPt) :
    AnalyticAt ℂ (fun w : H2ContactPt => f1ContactToPhase (h2ToP9Pt w) 1) x := by
  have h1 : AnalyticAt ℂ (fun w : H2ContactPt => (f1ContactToPhase (h2ToP9Pt w) 1).1) x := by
    have hEq : (fun w : H2ContactPt => (f1ContactToPhase (h2ToP9Pt w) 1).1) = fun w j =>
        match j with | 0 => w.1 | 1 => w.2.1 0 | 2 => w.2.1 1 := by
      ext w j; fin_cases j <;> simp [f1ContactToPhase, h2ToP9Pt]
    rw [hEq]; refine AnalyticAt.pi fun j => ?_; fin_cases j
    · exact analyticAt_fst
    · exact ((s33b2a1a_p2 0).comp s33b2a1a_qCoord).analyticAt x
    · exact ((s33b2a1a_p2 1).comp s33b2a1a_qCoord).analyticAt x
  have h2 : AnalyticAt ℂ (fun w : H2ContactPt => (f1ContactToPhase (h2ToP9Pt w) 1).2) x := by
    have hEq : (fun w : H2ContactPt => (f1ContactToPhase (h2ToP9Pt w) 1).2) = fun w j =>
        match j with | 0 => 1 | 1 => w.2.2 0 | 2 => w.2.2 1 := by
      ext w j; fin_cases j <;> simp [f1ContactToPhase, h2ToP9Pt]
    rw [hEq]; refine AnalyticAt.pi fun j => ?_; fin_cases j
    · exact analyticAt_const
    · exact ((s33b2a1a_p2 0).comp s33b2a1a_pCoord).analyticAt x
    · exact ((s33b2a1a_p2 1).comp s33b2a1a_pCoord).analyticAt x
  exact h1.prod h2

private lemma s33b2a1a_conicTube_open (x0 : H2ContactPt) (r : ℝ) : IsOpen (h2ConicTube x0 r) := by
  refine isOpen_iff_mem_nhds.mpr fun q hq => ?_
  have hAn := (s33b2a1a_p9ToH2CLM.analyticAt _).comp (s33b2a1a_phaseToContact_an q hq.1)
  have hCont : ContinuousAt (fun z : F1PhasePt => p9ToH2Pt (f1PhaseToContact z)) q := by
    rw [s33b2a1a_p9ToH2_eq]; exact hAn.continuousAt
  filter_upwards [(isOpen_ne.preimage ((continuous_apply (0 : Fin 3)).comp continuous_snd)).mem_nhds hq.1,
    hCont.preimage_mem_nhds (Metric.isOpen_ball.mem_nhds (Metric.mem_ball.mpr (by rw [dist_eq_norm]; exact hq.2)))] with z hz1 hz2
  exact ⟨hz1, by rw [← dist_eq_norm]; exact Metric.mem_ball.mp hz2⟩

private lemma s33b2a1a_conicTube_conic (x0 : H2ContactPt) (r : ℝ) : f1IsConic (h2ConicTube x0 r) :=
  fun q hq c hc => ⟨mul_ne_zero hc hq.1, by
    have hEq : f1PhaseToContact (q.1, c • q.2) = f1PhaseToContact q := by
      ext j; fin_cases j <;> simp [f1PhaseToContact, Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ hc]
    simpa [h2ConicTube, hEq] using hq.2⟩

private lemma s33b2a1a_transPhase_an (a : H2ContactPt) (q : F1PhasePt) :
    AnalyticAt ℂ (h2ContactTransPhase a) q := by
  have hy (j : Fin 3) : AnalyticAt ℂ (fun z : F1PhasePt => z.1 j) q :=
    ((s33b2a1a_p3 j).comp (ContinuousLinearMap.fst ℂ (Fin 3 → ℂ) (Fin 3 → ℂ))).analyticAt q
  have hp (j : Fin 3) : AnalyticAt ℂ (fun z : F1PhasePt => z.2 j) q :=
    ((s33b2a1a_p3 j).comp (ContinuousLinearMap.snd ℂ (Fin 3 → ℂ) (Fin 3 → ℂ))).analyticAt q
  have h1 : AnalyticAt ℂ (fun z : F1PhasePt => (h2ContactTransPhase a z).1) q := by
    have hEq : (fun z : F1PhasePt => (h2ContactTransPhase a z).1) = fun z j =>
        match j with
        | 0 => z.1 0 + a.1 - (a.2.2 0 * z.1 1 + a.2.2 1 * z.1 2)
        | 1 => z.1 1 + a.2.1 0
        | 2 => z.1 2 + a.2.1 1 := by ext z j; fin_cases j <;> rfl
    rw [hEq]; refine AnalyticAt.pi fun j => ?_; fin_cases j
    · exact ((hy 0).add analyticAt_const).sub ((analyticAt_const.mul (hy 1)).add (analyticAt_const.mul (hy 2)))
    · exact (hy 1).add analyticAt_const
    · exact (hy 2).add analyticAt_const
  have h2 : AnalyticAt ℂ (fun z : F1PhasePt => (h2ContactTransPhase a z).2) q := by
    have hEq : (fun z : F1PhasePt => (h2ContactTransPhase a z).2) = fun z j =>
        match j with
        | 0 => z.2 0
        | 1 => z.2 1 + a.2.2 0 * z.2 0
        | 2 => z.2 2 + a.2.2 1 * z.2 0 := by ext z j; fin_cases j <;> rfl
    rw [hEq]; refine AnalyticAt.pi fun j => ?_; fin_cases j
    · exact hp 0
    · exact (hp 1).add (analyticAt_const.mul (hp 0))
    · exact (hp 2).add (analyticAt_const.mul (hp 0))
  exact h1.prod h2

private lemma s33b2a1a_transPhase_hom (a : H2ContactPt) (q : F1PhasePt) (c : ℂ) :
    h2ContactTransPhase a (q.1, c • q.2) = ((h2ContactTransPhase a q).1, c • (h2ContactTransPhase a q).2) :=
  Prod.ext rfl (by ext j; fin_cases j <;> simp [h2ContactTransPhase, Pi.smul_apply, smul_eq_mul] <;> ring)

private lemma s33b2a1a_transPhase_contact (a : H2ContactPt) (q : F1PhasePt) (hq : q.2 0 ≠ 0) :
    p9ToH2Pt (f1PhaseToContact (h2ContactTransPhase a q)) = h2ContactTrans a (p9ToH2Pt (f1PhaseToContact q)) := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp [p9ToH2Pt, f1PhaseToContact, h2ContactTransPhase, h2ContactTransBase, h2ContactTrans]
  · ext j; fin_cases j <;> simp [p9ToH2Pt, f1PhaseToContact, h2ContactTransPhase, h2ContactTransBase, h2ContactTrans]
  · ext j; fin_cases j <;>
      simp [p9ToH2Pt, f1PhaseToContact, h2ContactTransPhase, h2ContactTrans, add_div, mul_div_cancel_right₀ _ hq]

private lemma s33b2a1a_trans_sheaf (hH2f : T_h_2_contact_factor_v1) (a : H2ContactPt)
    {D_src D_tgt : Set F1PhasePt} (hSrc : D_src ⊆ f1ConicSector)
    (_hMap : Set.MapsTo (h2ContactTransPhase a) D_tgt D_src) :
    f1IsSheafLocalOpMap D_src D_tgt (h2ContactTransOpLift a) (h2ContactTransPhase a) := by
  intro V1 V2 h1o h1c h1s h2o h2c h2s hM
  have hLoc := (hH2f.1 a).2.2.2.2.2 V1 h1o h1c (h1s.trans hSrc)
  have hSub : V2 ⊆ h2ContactTransPhase a ⁻¹' V1 := fun q hq => hM hq
  have hL := hLoc.2.2.2.1
  refine ⟨fun P Q hEq d q hq => hL.1 P Q hEq d q (hSub hq),
    fun d q hq => hL.2.1 d q (hSub hq),
    fun P Q d q hq => hL.2.2.1 P Q d q (hSub hq),
    fun c P d q hq => hL.2.2.2.1 c P d q (hSub hq),
    fun m P hP => ⟨?_, fun q hq => (hL.2.2.2.2.1 m P hP).2 q (hSub hq)⟩,
    fun m n P Q hP hQ d q hq => hL.2.2.2.2.2.1 m n P Q hP hQ d q (hSub hq),
    fun m P hP d q hq => hL.2.2.2.2.2.2 m P hP d q (hSub hq)⟩
  have hAn := (hL.2.2.2.2.1 m P hP).1
  exact ⟨fun d hd q hq => hAn.1 d hd q (hSub hq), h2o, h2c,
    fun r => ⟨(hAn.2.2.2.1 r).1.mono hSub, fun q hq c hc => (hAn.2.2.2.1 r).2 q (hSub hq) c hc⟩,
    fun K hK hKV => hAn.2.2.2.2 K hK (hKV.trans hSub)⟩

private lemma s33b2a1a_trans_family {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (a : H2ContactPt) {m : ℤ} {Ω : Set E} {U V : Set F1PhasePt} {P : E → F1ZSym}
    (hVo : IsOpen V) (hVc : f1IsConic V) (hMap : Set.MapsTo (h2ContactTransPhase a) V U)
    (hP : f4FamilyIsAnalytic m Ω U P) :
    f4FamilyIsAnalytic m Ω V (fun μ => h2ContactTransOpLift a (P μ)) := by
  have hCont : Continuous (h2ContactTransPhase a) :=
    continuous_iff_continuousAt.mpr fun q => (s33b2a1a_transPhase_an a q).continuousAt
  refine ⟨⟨hP.1.1, hVo, hVc,
    fun μ hμ d hd q hq => hP.1.2.2.2.1 μ hμ d hd _ (hMap hq),
    fun r => ⟨fun x hx => AnalyticAt.comp (g := fun y : E × F1PhasePt => P y.1 (m - r) y.2.1 y.2.2)
        (f := fun z : E × F1PhasePt => (z.1, h2ContactTransPhase a z.2))
        ((hP.1.2.2.2.2 r).1 (x.1, h2ContactTransPhase a x.2) ⟨hx.1, hMap hx.2⟩)
        (analyticAt_fst.prod ((s33b2a1a_transPhase_an a x.2).comp (f := Prod.snd) analyticAt_snd)),
      fun μ hμ q hq c hc => by
        change P μ (m - r) (h2ContactTransPhase a (q.1, c • q.2)).1 (h2ContactTransPhase a (q.1, c • q.2)).2 = _
        rw [s33b2a1a_transPhase_hom]
        exact (hP.1.2.2.2.2 r).2 μ hμ _ (hMap hq) c hc⟩⟩, ?_⟩
  intro S K hS hSΩ hK hKV
  obtain ⟨M, A, hM, hA, hG⟩ := hP.2 S (h2ContactTransPhase a '' K) hS hSΩ (hK.image hCont)
    (Set.image_subset_iff.mpr fun q hq => hMap (hKV hq))
  exact ⟨M, A, hM, hA, fun μ hμ => ⟨hM, hA, fun r q hq =>
    (hG μ hμ).2.2 r (h2ContactTransPhase a q) ⟨q, hq, rfl⟩⟩⟩

private lemma s33b2a1a_f4_mono {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {m : ℤ} {Ω₁ Ω₂ : Set E} {U₁ U₂ : Set F1PhasePt} {P : E → F1ZSym}
    (hΩ : IsOpen Ω₁) (hSubΩ : Ω₁ ⊆ Ω₂) (hU : IsOpen U₁) (hUc : f1IsConic U₁) (hSubU : U₁ ⊆ U₂)
    (hP : f4FamilyIsAnalytic m Ω₂ U₂ P) : f4FamilyIsAnalytic m Ω₁ U₁ P :=
  ⟨⟨hΩ, hU, hUc, fun μ hμ d hd q hq => hP.1.2.2.2.1 μ (hSubΩ hμ) d hd q (hSubU hq),
    fun r => ⟨(hP.1.2.2.2.2 r).1.mono (Set.prod_mono hSubΩ hSubU),
      fun μ hμ q hq c hc => (hP.1.2.2.2.2 r).2 μ (hSubΩ hμ) q (hSubU hq) c hc⟩⟩,
   fun S K hS hSΩ hK hKU => hP.2 S K hS (hSΩ.trans hSubΩ) hK (hKU.trans hSubU)⟩

private lemma s33b2a1a_f4_congr {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {m : ℤ} {Ω : Set E} {U : Set F1PhasePt} {P Q : E → F1ZSym}
    (hP : f4FamilyIsAnalytic m Ω U P) (hEq : ∀ μ ∈ Ω, f1ZEqOn U (P μ) (Q μ)) :
    f4FamilyIsAnalytic m Ω U Q := by
  refine ⟨⟨hP.1.1, hP.1.2.1, hP.1.2.2.1,
    fun μ hμ d hd q hq => by rw [← hEq μ hμ d q hq]; exact hP.1.2.2.2.1 μ hμ d hd q hq,
    fun r => ⟨fun x hx => ((hP.1.2.2.2.2 r).1 x hx).congr
        (Filter.eventually_of_mem ((hP.1.1.prod hP.1.2.1).mem_nhds hx) fun y hy =>
          hEq y.1 hy.1 (m - r) y.2 hy.2),
      fun μ hμ q hq c hc => by
        change Q μ (m - r) q.1 (c • q.2) = c ^ (m - r) * Q μ (m - r) q.1 q.2
        rw [← hEq μ hμ (m - r) (q.1, c • q.2) (hP.1.2.2.1 q hq c hc), ← hEq μ hμ (m - r) q hq]
        exact (hP.1.2.2.2.2 r).2 μ hμ q hq c hc⟩⟩, ?_⟩
  intro S K hS hSΩ hK hKU
  obtain ⟨M, A, hM, hA, hG⟩ := hP.2 S K hS hSΩ hK hKU
  exact ⟨M, A, hM, hA, fun μ hμ => ⟨hM, hA, fun r q hq => by
    change ‖Q μ (m - r) q.1 q.2‖ ≤ _
    rw [← hEq μ (hSΩ hμ) (m - r) q (hKU hq)]
    exact (hG μ hμ).2.2 r q hq⟩⟩

private lemma s33b2a1a_sheaf_id {U : Set F1PhasePt} : f1IsSheafLocalOpMap U U id id :=
  fun _ _ _ _ _ h2o h2c _ hM =>
    ⟨fun _ _ hEq d q hq => hEq d q (hM hq),
     fun _ _ _ => rfl, fun _ _ _ _ _ => rfl, fun _ _ _ _ _ => rfl,
     fun _m _P hP => ⟨⟨fun d hd q hq => hP.1 d hd q (hM hq), h2o, h2c,
       fun r => ⟨(hP.2.2.2.1 r).1.mono hM, fun q hq c hc => (hP.2.2.2.1 r).2 q (hM hq) c hc⟩,
       fun K hK hKV => hP.2.2.2.2 K hK (hKV.trans hM)⟩, fun _ _ => rfl⟩,
     fun _ _ _ _ _ _ _ _ _ => rfl, fun _ _ _ _ _ _ => rfl⟩

private lemma s33b2a1a_sheaf_mono_map {D1 D2 D1' D2' : Set F1PhasePt} {ψ : F1ZSym → F1ZSym}
    {Φ Φ' : F1PhasePt → F1PhasePt}
    (hSub1 : D1' ⊆ D1) (hSub2 : D2' ⊆ D2) (hEq : Set.EqOn Φ Φ' D2')
    (hS : f1IsSheafLocalOpMap D1 D2 ψ Φ) : f1IsSheafLocalOpMap D1' D2' ψ Φ' := by
  intro V1 V2 h1o h1c h1s h2o h2c h2s hM
  have hM' : Set.MapsTo Φ V2 V1 := fun q hq => by rw [hEq (h2s hq)]; exact hM hq
  have hL := hS V1 V2 h1o h1c (h1s.trans hSub1) h2o h2c (h2s.trans hSub2) hM'
  refine ⟨hL.1, hL.2.1, hL.2.2.1, hL.2.2.2.1, fun m P hP => ⟨(hL.2.2.2.2.1 m P hP).1, fun q hq => ?_⟩,
    hL.2.2.2.2.2.1, hL.2.2.2.2.2.2⟩
  simpa [f4ClassicalPullback, hEq (h2s hq)] using (hL.2.2.2.2.1 m P hP).2 q hq

private lemma s33b2a1a_f1ZProd_assoc (hF1 : T_f_1_local_model_v1)
    {U : Set F1PhasePt} {m n l : ℤ} {P Q R : F1ZSym}
    (hP : f1ZIsAnalytic m U P) (hQ : f1ZIsAnalytic n U Q) (hR : f1ZIsAnalytic l U R) :
    f1ZEqOn U (f1ZProd (m + n) l (f1ZProd m n P Q) R) (f1ZProd m (n + l) P (f1ZProd n l Q R)) := by
  have hA := (hF1.1 U m n l _ _ _ hP.2 hQ.2 hR.2).2.2.1
  have hDropPQ : f1ToDrop (m + n) (f1ZProd m n P Q) = f1DropProd (f1ToDrop m P) (f1ToDrop n Q) := by
    funext k y p
    have hle : m + n - (k : ℤ) ≤ m + n := by omega
    simp [f1ToDrop, f1ZProd, f1OfDrop, hle]
  have hDropQR : f1ToDrop (n + l) (f1ZProd n l Q R) = f1DropProd (f1ToDrop n Q) (f1ToDrop l R) := by
    funext k y p
    have hle : n + l - (k : ℤ) ≤ n + l := by omega
    simp [f1ToDrop, f1ZProd, f1OfDrop, hle]
  intro d q hq
  change f1OfDrop (m + n + l) (f1DropProd (f1ToDrop (m + n) (f1ZProd m n P Q)) (f1ToDrop l R)) d q.1 q.2 =
    f1OfDrop (m + (n + l)) (f1DropProd (f1ToDrop m P) (f1ToDrop (n + l) (f1ZProd n l Q R))) d q.1 q.2
  rw [hDropPQ, hDropQR, add_assoc]
  unfold f1OfDrop
  split_ifs with h
  · exact hA ((m + (n + l) - d).toNat) q hq
  · rfl

private lemma s33b2a1a_conic_nbhd {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {Ω : Set E} {U V : Set F1PhasePt} {f : E → F1PhasePt → F1PhasePt}
    {μ₀ : E} {q₀ : F1PhasePt}
    (hΩo : IsOpen Ω) (hUo : IsOpen U) (hUc : f1IsConic U) (hUSec : U ⊆ f1ConicSector)
    (hVo : IsOpen V) (hVc : f1IsConic V)
    (hCont : ContinuousOn (fun x : E × F1PhasePt => f x.1 x.2) (Ω ×ˢ U))
    (hHom : ∀ μ ∈ Ω, ∀ q ∈ U, ∀ c : ℂ, c ≠ 0 → f μ (q.1, c • q.2) = ((f μ q).1, c • (f μ q).2))
    (hμ₀ : μ₀ ∈ Ω) (hq₀ : q₀ ∈ U) (hf₀ : f μ₀ q₀ ∈ V) :
    ∃ (Ω' : Set E) (W : Set F1PhasePt),
      IsOpen Ω' ∧ μ₀ ∈ Ω' ∧ Ω' ⊆ Ω ∧
      IsOpen W ∧ f1IsConic W ∧ q₀ ∈ W ∧ W ⊆ U ∧
      ∀ μ ∈ Ω', Set.MapsTo (f μ) W V := by
  have hq0ne : q₀.2 0 ≠ 0 := hUSec hq₀
  let q₁ : F1PhasePt := (q₀.1, (q₀.2 0)⁻¹ • q₀.2)
  have hq₁U : q₁ ∈ U := hUc q₀ hq₀ (q₀.2 0)⁻¹ (inv_ne_zero hq0ne)
  have hf₁V : f μ₀ q₁ ∈ V := by
    rw [hHom μ₀ hμ₀ q₀ hq₀ (q₀.2 0)⁻¹ (inv_ne_zero hq0ne)]
    exact hVc _ hf₀ (q₀.2 0)⁻¹ (inv_ne_zero hq0ne)
  have hPre : (Ω ×ˢ U) ∩ (fun x : E × F1PhasePt => f x.1 x.2) ⁻¹' V ∈ 𝓝 (μ₀, q₁) :=
    (hCont.isOpen_inter_preimage (hΩo.prod hUo) hVo).mem_nhds ⟨⟨hμ₀, hq₁U⟩, hf₁V⟩
  rw [nhds_prod_eq, Filter.mem_prod_iff] at hPre
  obtain ⟨S, hS, T, hT, hST⟩ := hPre
  obtain ⟨Ω', hΩ'S, hΩ'o, hμ₀'⟩ := _root_.mem_nhds_iff.mp hS
  obtain ⟨B, hBT, hBo, hq₁B⟩ := _root_.mem_nhds_iff.mp hT
  let W : Set F1PhasePt := {q : F1PhasePt | q.2 0 ≠ 0 ∧ (q.1, (q.2 0)⁻¹ • q.2) ∈ B}
  have hNormCont : ContinuousOn (fun q : F1PhasePt => (q.1, (q.2 0)⁻¹ • q.2)) {q : F1PhasePt | q.2 0 ≠ 0} := by
    refine continuousOn_fst.prodMk (continuousOn_pi.mpr fun j => ?_)
    have h0 : ContinuousOn (fun q : F1PhasePt => (q.2 0)⁻¹) {q : F1PhasePt | q.2 0 ≠ 0} :=
      ((continuous_apply (0 : Fin 3)).comp continuous_snd).continuousOn.inv₀ fun _ h => h
    exact h0.mul ((continuous_apply j).comp continuous_snd).continuousOn
  have hWo : IsOpen W := hNormCont.isOpen_inter_preimage
    (isOpen_ne.preimage ((continuous_apply (0 : Fin 3)).comp continuous_snd)) hBo
  have hWc : f1IsConic W := fun q ⟨hne, hB⟩ c hc => by
    have hEq : ((c • q.2) 0)⁻¹ • (c • q.2) = (q.2 0)⁻¹ • q.2 := by
      ext j; simp only [Pi.smul_apply, smul_eq_mul]; field_simp [hc, hne]
    exact ⟨mul_ne_zero hc hne, by simpa only [hEq] using hB⟩
  refine ⟨Ω', W, hΩ'o, hμ₀', fun μ hμ => (hST (Set.mk_mem_prod (hΩ'S hμ) (hBT hq₁B))).1.1,
    hWo, hWc, ⟨hq0ne, hq₁B⟩, fun q ⟨hne, hB⟩ => ?_, fun μ hμ q ⟨hne, hB⟩ => ?_⟩
  · have h1 : (q.1, (q.2 0)⁻¹ • q.2) ∈ U := (hST (Set.mk_mem_prod (hΩ'S hμ₀') (hBT hB))).1.2
    have h2 := hUc _ h1 (q.2 0) hne
    have hEq : q.2 0 • (q.2 0)⁻¹ • q.2 = q.2 := by
      ext j; simp [Pi.smul_apply, smul_eq_mul, mul_inv_cancel_left₀ hne]
    simpa [hEq] using h2
  · have hMem := hST (Set.mk_mem_prod (hΩ'S hμ) (hBT hB))
    have h2 := hVc _ hMem.2 (q.2 0) hne
    have hEq : q.2 0 • (q.2 0)⁻¹ • q.2 = q.2 := by
      ext j; simp [Pi.smul_apply, smul_eq_mul, mul_inv_cancel_left₀ hne]
    have hHom' := hHom μ hMem.1.1 (q.1, (q.2 0)⁻¹ • q.2) hMem.1.2 (q.2 0) hne
    rw [← hHom'] at h2
    simpa [hEq] using h2

/-! ### Part 2: Core Local Factorization Engine (`k = k₁' ∘ Ad(Q_unit)` and `kInv = Ad(Q_unit^*) ∘ kInv₁'`) -/

private lemma s33b2a1a_extract_contact {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {Ω : Set E} {U_src U_tgt : Set F1PhasePt} {phi : E → F1PhasePt → F1PhasePt}
    (hUTgtC : f1IsConic U_tgt) (hUSrcSec : U_src ⊆ f1ConicSector) (hUTgtSec : U_tgt ⊆ f1ConicSector)
    (hAn : AnalyticOnNhd ℂ (fun x : E × F1PhasePt => phi x.1 x.2) (Ω ×ˢ U_tgt))
    (hMap : ∀ μ ∈ Ω, Set.MapsTo (phi μ) U_tgt U_src)
    (hHom : ∀ μ ∈ Ω, ∀ q ∈ U_tgt, ∀ c : ℂ, c ≠ 0 → phi μ (q.1, c • q.2) = ((phi μ q).1, c • (phi μ q).2))
    (hSymp : ∀ μ ∈ Ω, ∀ q ∈ U_tgt, ∀ v : F1PhasePt,
      ∑ a : Fin 3, (phi μ q).2 a * (fderiv ℂ (phi μ) q v).1 a = ∑ a : Fin 3, q.2 a * v.1 a) :
    let Phi_raw : E → H2ContactPt → H2ContactPt :=
      fun μ x => p9ToH2Pt (f1PhaseToContact (phi μ (f1ContactToPhase (h2ToP9Pt x) 1)))
    let c_raw : E → H2ContactPt → ℂ :=
      fun μ x => ((phi μ (f1ContactToPhase (h2ToP9Pt x) 1)).2 0)⁻¹
    (∀ μ ∈ Ω, ∀ q ∈ U_tgt,
      f1ContactSymplect (fun y => h2ToP9Pt (Phi_raw μ (p9ToH2Pt y)))
        (fun y => c_raw μ (p9ToH2Pt y)) q = phi μ q) ∧
    (∀ μ ∈ Ω, ∀ x : H2ContactPt, f1ContactToPhase (h2ToP9Pt x) 1 ∈ U_tgt →
      c_raw μ x ≠ 0 ∧
      AnalyticAt ℂ (fun z : E × H2ContactPt => Phi_raw z.1 z.2) (μ, x) ∧
      AnalyticAt ℂ (fun z : E × H2ContactPt => c_raw z.1 z.2) (μ, x) ∧
      ∀ v : H2ContactPt, h2Alpha (Phi_raw μ x) (fderiv ℂ (Phi_raw μ) x v) = c_raw μ x * h2Alpha x v) := by
  intro Phi_raw c_raw
  refine ⟨fun μ hμ q hq => ?_, fun μ hμ x hx => ?_⟩
  · have hq0 : q.2 0 ≠ 0 := hUTgtSec hq
    let g1 : F1PhasePt := f1ContactToPhase (f1PhaseToContact q) 1
    have hg1Eq : g1 = (q.1, (q.2 0)⁻¹ • q.2) := by
      refine Prod.ext ?_ ?_
      · ext j; fin_cases j <;> simp [g1, f1ContactToPhase, f1PhaseToContact]
      · ext j; fin_cases j <;>
          simp [g1, f1ContactToPhase, f1PhaseToContact, Pi.smul_apply, smul_eq_mul, inv_mul_cancel₀ hq0, div_eq_inv_mul]
    have hg1U : g1 ∈ U_tgt := by rw [hg1Eq]; exact hUTgtC q hq (q.2 0)⁻¹ (inv_ne_zero hq0)
    have hqEq : q = (g1.1, q.2 0 • g1.2) := by
      rw [hg1Eq]; refine Prod.ext rfl (by ext j; simp [Pi.smul_apply, smul_eq_mul, mul_inv_cancel_left₀ hq0])
    have hw0 : (phi μ g1).2 0 ≠ 0 := hUSrcSec (hMap μ hμ hg1U)
    have hPhiQ : phi μ q = ((phi μ g1).1, q.2 0 • (phi μ g1).2) := by
      conv_lhs => rw [hqEq]
      exact hHom μ hμ g1 hg1U (q.2 0) hq0
    rw [hPhiQ]
    change f1ContactToPhase (h2ToP9Pt (Phi_raw μ (p9ToH2Pt (f1PhaseToContact q))))
        ((c_raw μ (p9ToH2Pt (f1PhaseToContact q)))⁻¹ * q.2 0) = _
    simp only [Phi_raw, c_raw, s33b2a1a_h2ToP9_p9ToH2, inv_inv]
    refine Prod.ext ?_ ?_
    · ext j; fin_cases j <;> simp [g1, f1ContactToPhase, f1PhaseToContact]
    · have hw0' : (phi μ (![q.1 0, q.1 1, q.1 2], ![1, q.2 1 / q.2 0, q.2 2 / q.2 0])).2 0 ≠ 0 := by
        simpa [g1, f1ContactToPhase, f1PhaseToContact] using hw0
      ext j; fin_cases j <;> (simp [g1, f1ContactToPhase, f1PhaseToContact]; field_simp [hw0'])
  · let g : H2ContactPt → F1PhasePt := fun w => f1ContactToPhase (h2ToP9Pt w) 1
    have hwU : phi μ (g x) ∈ U_src := hMap μ hμ hx
    have hw0 : (phi μ (g x)).2 0 ≠ 0 := hUSrcSec hwU
    have hCompAn : AnalyticAt ℂ (fun z : E × H2ContactPt => phi z.1 (g z.2)) (μ, x) :=
      AnalyticAt.comp (g := fun y : E × F1PhasePt => phi y.1 y.2)
        (f := fun z : E × H2ContactPt => (z.1, g z.2))
        (hAn (μ, g x) ⟨hμ, hx⟩)
        (analyticAt_fst.prod (AnalyticAt.comp (g := g) (f := Prod.snd) (s33b2a1a_contactToPhase1_an x) analyticAt_snd))
    have hPhiAn : AnalyticAt ℂ (fun z : E × H2ContactPt => Phi_raw z.1 z.2) (μ, x) := by
      show AnalyticAt ℂ (fun z : E × H2ContactPt => p9ToH2Pt (f1PhaseToContact (phi z.1 (g z.2)))) (μ, x)
      rw [s33b2a1a_p9ToH2_eq]
      exact (s33b2a1a_p9ToH2CLM.analyticAt _).comp
        (AnalyticAt.comp (g := f1PhaseToContact) (f := fun z : E × H2ContactPt => phi z.1 (g z.2))
          (s33b2a1a_phaseToContact_an _ hw0) hCompAn)
    have hcAn : AnalyticAt ℂ (fun z : E × H2ContactPt => c_raw z.1 z.2) (μ, x) :=
      (((s33b2a1a_p3 0).comp (ContinuousLinearMap.snd ℂ (Fin 3 → ℂ) (Fin 3 → ℂ))).analyticAt _ |>.comp
        (f := fun z : E × H2ContactPt => phi z.1 (g z.2)) hCompAn).inv hw0
    refine ⟨inv_ne_zero hw0, hPhiAn, hcAn, fun v => ?_⟩
    have hgAn : AnalyticAt ℂ g x := s33b2a1a_contactToPhase1_an x
    have hPhi_x : AnalyticAt ℂ (phi μ) (g x) :=
      (hAn (μ, g x) ⟨hμ, hx⟩).comp (analyticAt_const.prod analyticAt_id)
    have hW_fd : HasFDerivAt (fun w => phi μ (g w))
        ((fderiv ℂ (phi μ) (g x)).comp (fderiv ℂ g x)) x :=
      hPhi_x.differentiableAt.hasFDerivAt.comp x hgAn.differentiableAt.hasFDerivAt
    have hG_fd : (fderiv ℂ g x v).1 = ![v.1, v.2.1 0, v.2.1 1] := by
      let Lg : H2ContactPt →L[ℂ] (Fin 3 → ℂ) := ContinuousLinearMap.pi fun j : Fin 3 =>
        match j with
        | 0 => ContinuousLinearMap.fst ℂ ℂ (H3ModQ × H3ModQ)
        | 1 => (s33b2a1a_p2 0).comp s33b2a1a_qCoord
        | 2 => (s33b2a1a_p2 1).comp s33b2a1a_qCoord
      have h1 : (fun w : H2ContactPt => (g w).1) = Lg := by
        ext w j; fin_cases j <;> simp [g, Lg, f1ContactToPhase, h2ToP9Pt, s33b2a1a_qCoord]
      have hFst := (ContinuousLinearMap.fst ℂ (Fin 3 → ℂ) (Fin 3 → ℂ)).hasFDerivAt.comp x hgAn.differentiableAt.hasFDerivAt
      rw [show (⇑(ContinuousLinearMap.fst ℂ (Fin 3 → ℂ) (Fin 3 → ℂ)) ∘ g) = Lg from h1] at hFst
      have hU := hFst.unique Lg.hasFDerivAt
      have hApp := congrArg (fun L : H2ContactPt →L[ℂ] (Fin 3 → ℂ) => L v) hU
      funext j
      have hAj := congrFun hApp j
      fin_cases j <;> simpa [Lg, s33b2a1a_qCoord] using hAj
    have hSym := hSymp μ hμ (g x) hx (fderiv ℂ g x v)
    have hRHS : ∑ a : Fin 3, (g x).2 a * (fderiv ℂ g x v).1 a = h2Alpha x v := by
      rw [Fin.sum_univ_three, hG_fd]
      simp [g, f1ContactToPhase, h2ToP9Pt, h2Alpha]
    have hProj_fd : (fderiv ℂ (Phi_raw μ) x v).1 = (fderiv ℂ (phi μ) (g x) (fderiv ℂ g x v)).1 0 ∧
        (fderiv ℂ (Phi_raw μ) x v).2.1 0 = (fderiv ℂ (phi μ) (g x) (fderiv ℂ g x v)).1 1 ∧
        (fderiv ℂ (Phi_raw μ) x v).2.1 1 = (fderiv ℂ (phi μ) (g x) (fderiv ℂ g x v)).1 2 := by
      have hPh_an : AnalyticAt ℂ (Phi_raw μ) x := hPhiAn.comp (analyticAt_const.prod analyticAt_id)
      have hd0 : ((ContinuousLinearMap.fst ℂ ℂ (H3ModQ × H3ModQ)).comp (fderiv ℂ (Phi_raw μ) x)) =
          ((s33b2a1a_p3 0).comp (ContinuousLinearMap.fst ℂ (Fin 3 → ℂ) (Fin 3 → ℂ))).comp
            ((fderiv ℂ (phi μ) (g x)).comp (fderiv ℂ g x)) :=
        HasFDerivAt.unique (f := fun w => (phi μ (g w)).1 0)
          ((ContinuousLinearMap.fst ℂ ℂ (H3ModQ × H3ModQ)).hasFDerivAt.comp x hPh_an.differentiableAt.hasFDerivAt)
          (((s33b2a1a_p3 0).comp (ContinuousLinearMap.fst ℂ (Fin 3 → ℂ) (Fin 3 → ℂ))).hasFDerivAt.comp x hW_fd)
      have hd1 : (((s33b2a1a_p2 0).comp s33b2a1a_qCoord).comp (fderiv ℂ (Phi_raw μ) x)) =
          ((s33b2a1a_p3 1).comp (ContinuousLinearMap.fst ℂ (Fin 3 → ℂ) (Fin 3 → ℂ))).comp
            ((fderiv ℂ (phi μ) (g x)).comp (fderiv ℂ g x)) :=
        HasFDerivAt.unique (f := fun w => (phi μ (g w)).1 1)
          (((s33b2a1a_p2 0).comp s33b2a1a_qCoord).hasFDerivAt.comp x hPh_an.differentiableAt.hasFDerivAt)
          (((s33b2a1a_p3 1).comp (ContinuousLinearMap.fst ℂ (Fin 3 → ℂ) (Fin 3 → ℂ))).hasFDerivAt.comp x hW_fd)
      have hd2 : (((s33b2a1a_p2 1).comp s33b2a1a_qCoord).comp (fderiv ℂ (Phi_raw μ) x)) =
          ((s33b2a1a_p3 2).comp (ContinuousLinearMap.fst ℂ (Fin 3 → ℂ) (Fin 3 → ℂ))).comp
            ((fderiv ℂ (phi μ) (g x)).comp (fderiv ℂ g x)) :=
        HasFDerivAt.unique (f := fun w => (phi μ (g w)).1 2)
          (((s33b2a1a_p2 1).comp s33b2a1a_qCoord).hasFDerivAt.comp x hPh_an.differentiableAt.hasFDerivAt)
          (((s33b2a1a_p3 2).comp (ContinuousLinearMap.fst ℂ (Fin 3 → ℂ) (Fin 3 → ℂ))).hasFDerivAt.comp x hW_fd)
      exact ⟨congrArg (fun L : H2ContactPt →L[ℂ] ℂ => L v) hd0,
             congrArg (fun L : H2ContactPt →L[ℂ] ℂ => L v) hd1,
             congrArg (fun L : H2ContactPt →L[ℂ] ℂ => L v) hd2⟩
    have hLHS : ∑ a : Fin 3, (phi μ (g x)).2 a * (fderiv ℂ (phi μ) (g x) (fderiv ℂ g x v)).1 a =
        (phi μ (g x)).2 0 * h2Alpha (Phi_raw μ x) (fderiv ℂ (Phi_raw μ) x v) := by
      rw [Fin.sum_univ_three, ← hProj_fd.1, ← hProj_fd.2.1, ← hProj_fd.2.2]
      simp only [h2Alpha, Phi_raw, p9ToH2Pt, f1PhaseToContact,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
        Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons]
      dsimp only [g] at hw0 ⊢
      field_simp [hw0]
    rw [hLHS, hRHS] at hSym
    change h2Alpha (Phi_raw μ x) (fderiv ℂ (Phi_raw μ) x v) = ((phi μ (g x)).2 0)⁻¹ * h2Alpha x v
    rw [← hSym, inv_mul_cancel_left₀ hw0]

private lemma s33b2a1a_local_upgrade
    (hS0 : T_h_4c2d_lorentz_family_schwarz_and_prod_v1)
    (hH4a : T_h_4a_sheaf_contact_quant_v1)
    (hH2f : T_h_2_contact_factor_v1)
    (hB2a : T_h_4b2a_linear_and_sheaf_mod_v1)
    (hF1 : T_f_1_local_model_v1)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {Ω_big Ω'' : Set E} {U_src U_tgt V_s V_t : Set F1PhasePt}
    {phi phiInv : E → F1PhasePt → F1PhasePt} {k kInv : E → F1ZSym → F1ZSym}
    (hΩ''o : IsOpen Ω'') (hΩ''sub : Ω'' ⊆ Ω_big)
    (_hUSrco : IsOpen U_src) (_hUSrcc : f1IsConic U_src) (hUSrcSec : U_src ⊆ f1ConicSector)
    (hUTgto : IsOpen U_tgt) (hUTgtc : f1IsConic U_tgt) (hUTgtSec : U_tgt ⊆ f1ConicSector)
    (hVso : IsOpen V_s) (hVsc : f1IsConic V_s) (hVsSub : V_s ⊆ U_src)
    (hVto : IsOpen V_t) (hVtc : f1IsConic V_t) (hVtSub : V_t ⊆ U_tgt)
    (hPhiAn : AnalyticOnNhd ℂ (fun x : E × F1PhasePt => phi x.1 x.2) (Ω_big ×ˢ U_tgt))
    (hPhiInvAn : AnalyticOnNhd ℂ (fun x : E × F1PhasePt => phiInv x.1 x.2) (Ω_big ×ˢ U_src))
    (hProps : ∀ μ ∈ Ω_big,
      Set.MapsTo (phi μ) U_tgt U_src ∧
      (∀ q ∈ U_tgt, phiInv μ (phi μ q) = q) ∧
      (∀ z ∈ U_src, phi μ (phiInv μ z) = z) ∧
      (∀ q ∈ U_tgt, ∀ c : ℂ, c ≠ 0 → phi μ (q.1, c • q.2) = ((phi μ q).1, c • (phi μ q).2)) ∧
      (∀ z ∈ U_src, ∀ c : ℂ, c ≠ 0 → phiInv μ (z.1, c • z.2) = ((phiInv μ z).1, c • (phiInv μ z).2)) ∧
      (∀ q ∈ U_tgt, ∀ v : F1PhasePt,
        ∑ a : Fin 3, (phi μ q).2 a * (fderiv ℂ (phi μ) q v).1 a = ∑ a : Fin 3, q.2 a * v.1 a) ∧
      f1IsSheafLocalOpMap U_src U_tgt (k μ) (phi μ) ∧
      f1IsSheafLocalOpMap U_tgt (U_src ∩ phiInv μ ⁻¹' U_tgt) (kInv μ) (phiInv μ) ∧
      (∀ V1 : Set F1PhasePt, IsOpen V1 → f1IsConic V1 → V1 ⊆ U_src ∩ phiInv μ ⁻¹' U_tgt →
        ∀ m P, f1ZIsAnalytic m V1 P → f1ZEqOn V1 (kInv μ (k μ P)) P) ∧
      (∀ V2 : Set F1PhasePt, IsOpen V2 → f1IsConic V2 → V2 ⊆ U_tgt →
        ∀ m Q, f1ZIsAnalytic m V2 Q → f1ZEqOn V2 (k μ (kInv μ Q)) Q))
    (hCoordY : ∀ c : Fin 3, f4FamilyIsAnalytic 0 Ω_big U_tgt (fun μ => k μ (f1ZCoordY c)))
    (μ₁ : E) (hμ₁ : μ₁ ∈ Ω'') (q₁ : F1PhasePt) (hq₁ : q₁ ∈ V_t) (hz₁ : phi μ₁ q₁ ∈ V_s) :
    let z₁ := phi μ₁ q₁
    ∃ (Ω₁ Ω_d : Set E) (W_inv W_r : Set F1PhasePt),
      IsOpen Ω₁ ∧ μ₁ ∈ Ω₁ ∧ Ω₁ ⊆ Ω'' ∧
      IsOpen Ω_d ∧ μ₁ ∈ Ω_d ∧ Ω_d ⊆ Ω₁ ∧
      IsOpen W_inv ∧ f1IsConic W_inv ∧ q₁ ∈ W_inv ∧ W_inv ⊆ V_t ∧
      IsOpen W_r ∧ f1IsConic W_r ∧ z₁ ∈ W_r ∧ W_r ⊆ V_s ∧
      (∀ (m : ℤ) (P : E → F1ZSym), f4FamilyIsAnalytic m Ω'' V_s P →
        f4FamilyIsAnalytic m Ω₁ W_inv (fun μ => k μ (P μ))) ∧
      (∀ (m : ℤ) (Q : E → F1ZSym), f4FamilyIsAnalytic m Ω'' V_t Q →
        f4FamilyIsAnalytic m Ω_d W_r (fun μ => kInv μ (Q μ))) := by
  intro z₁
  have hq₁U : q₁ ∈ U_tgt := hVtSub hq₁
  have hz₁U : z₁ ∈ U_src := hVsSub hz₁
  have hEx := s33b2a1a_extract_contact hUTgtc hUSrcSec hUTgtSec hPhiAn
    (fun μ hμ => (hProps μ hμ).1) (fun μ hμ => (hProps μ hμ).2.2.2.1) (fun μ hμ => (hProps μ hμ).2.2.2.2.2.1)
  let Phi_raw : E → H2ContactPt → H2ContactPt :=
    fun μ x => p9ToH2Pt (f1PhaseToContact (phi μ (f1ContactToPhase (h2ToP9Pt x) 1)))
  let c_raw : E → H2ContactPt → ℂ :=
    fun μ x => ((phi μ (f1ContactToPhase (h2ToP9Pt x) 1)).2 0)⁻¹
  let PhiInv_raw : E → H2ContactPt → H2ContactPt :=
    fun μ w => p9ToH2Pt (f1PhaseToContact (phiInv μ (f1ContactToPhase (h2ToP9Pt w) 1)))
  let y₁ : H2ContactPt := p9ToH2Pt (f1PhaseToContact q₁)
  let y₁Inv : H2ContactPt :=
    (-y₁.1 - (y₁.2.2 0 * y₁.2.1 0 + y₁.2.2 1 * y₁.2.1 1), fun i => -y₁.2.1 i, fun i => -y₁.2.2 i)
  have hT := hH2f.1 y₁
  let Phi_sh : E → H2ContactPt → H2ContactPt := fun μ x => Phi_raw μ (h2ContactTrans y₁ x)
  let c_sh : E → H2ContactPt → ℂ := fun μ x => c_raw μ (h2ContactTrans y₁ x)
  let PhiInv_sh : E → H2ContactPt → H2ContactPt := fun μ w => h2ContactTrans y₁Inv (PhiInv_raw μ w)
  have hNorm1 : ∀ q : F1PhasePt, q.2 0 ≠ 0 →
      f1ContactToPhase (h2ToP9Pt (p9ToH2Pt (f1PhaseToContact q))) 1 = (q.1, (q.2 0)⁻¹ • q.2) := fun q hq0 => by
    simp only [s33b2a1a_h2ToP9_p9ToH2]
    refine Prod.ext (by ext j; fin_cases j <;> simp [f1ContactToPhase, f1PhaseToContact])
      (by ext j; fin_cases j <;>
        simp [f1ContactToPhase, f1PhaseToContact, Pi.smul_apply, smul_eq_mul, inv_mul_cancel₀ hq0, div_eq_inv_mul])
  have hg_y1V : f1ContactToPhase (h2ToP9Pt y₁) 1 ∈ V_t := by
    rw [hNorm1 q₁ (hUTgtSec hq₁U)]; exact hVtc q₁ hq₁ (q₁.2 0)⁻¹ (inv_ne_zero (hUTgtSec hq₁U))
  have hPhiSh0 : Phi_sh μ₁ 0 = p9ToH2Pt (f1PhaseToContact z₁) := by
    have hq0 : q₁.2 0 ≠ 0 := hUTgtSec hq₁U
    simp only [Phi_sh, Phi_raw, hT.1, y₁]
    rw [hNorm1 q₁ hq0, (hProps μ₁ (hΩ''sub hμ₁)).2.2.2.1 q₁ hq₁U (q₁.2 0)⁻¹ (inv_ne_zero hq0)]
    have hP : f1PhaseToContact (z₁.1, (q₁.2 0)⁻¹ • z₁.2) = f1PhaseToContact z₁ := by
      ext j; fin_cases j <;>
        simp [f1PhaseToContact, Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ (inv_ne_zero hq0)]
    rw [hP]
  have hw0V : f1ContactToPhase (h2ToP9Pt (Phi_sh μ₁ 0)) 1 ∈ V_s := by
    rw [hPhiSh0, hNorm1 z₁ (hUSrcSec hz₁U)]; exact hVsc z₁ hz₁ (z₁.2 0)⁻¹ (inv_ne_zero (hUSrcSec hz₁U))
  have hInv0V : phiInv μ₁ (f1ContactToPhase (h2ToP9Pt (Phi_sh μ₁ 0)) 1) ∈ V_t := by
    rw [hPhiSh0, hNorm1 z₁ (hUSrcSec hz₁U),
      (hProps μ₁ (hΩ''sub hμ₁)).2.2.2.2.1 z₁ hz₁U (z₁.2 0)⁻¹ (inv_ne_zero (hUSrcSec hz₁U)),
      (hProps μ₁ (hΩ''sub hμ₁)).2.1 q₁ hq₁U]
    exact hVtc q₁ hq₁ (z₁.2 0)⁻¹ (inv_ne_zero (hUSrcSec hz₁U))
  have hPreVt : IsOpen {x : H2ContactPt | f1ContactToPhase (h2ToP9Pt (h2ContactTrans y₁ x)) 1 ∈ V_t} :=
    hVto.preimage ((continuous_iff_continuousAt.mpr fun x => (s33b2a1a_contactToPhase1_an x).continuousAt).comp
      (continuous_iff_continuousAt.mpr fun x => (hT.2.2.1 x).continuousAt))
  have hPreVs : IsOpen {w : H2ContactPt | f1ContactToPhase (h2ToP9Pt w) 1 ∈ V_s} :=
    hVso.preimage (continuous_iff_continuousAt.mpr fun w => (s33b2a1a_contactToPhase1_an w).continuousAt)
  have hContInvG : ContinuousOn
      (fun p : E × H2ContactPt => phiInv p.1 (f1ContactToPhase (h2ToP9Pt p.2) 1))
      (Ω'' ×ˢ {w | f1ContactToPhase (h2ToP9Pt w) 1 ∈ V_s}) :=
    hPhiInvAn.continuousOn.comp
      (continuousOn_fst.prodMk ((continuous_iff_continuousAt.mpr fun w =>
        (s33b2a1a_contactToPhase1_an w).continuousAt).comp continuous_snd).continuousOn)
      (fun p hp => ⟨hΩ''sub hp.1, hVsSub hp.2⟩)
  have hInvOpen : IsOpen ((Ω'' ×ˢ {w | f1ContactToPhase (h2ToP9Pt w) 1 ∈ V_s}) ∩
      (fun p : E × H2ContactPt => phiInv p.1 (f1ContactToPhase (h2ToP9Pt p.2) 1)) ⁻¹' V_t) :=
    hContInvG.isOpen_inter_preimage (hΩ''o.prod hPreVs) hVto
  have hNhdsInv : ((Ω'' ×ˢ {w | f1ContactToPhase (h2ToP9Pt w) 1 ∈ V_s}) ∩
      (fun p : E × H2ContactPt => phiInv p.1 (f1ContactToPhase (h2ToP9Pt p.2) 1)) ⁻¹' V_t) ∈
      𝓝 (μ₁, Phi_sh μ₁ 0) :=
    hInvOpen.mem_nhds ⟨⟨hμ₁, hw0V⟩, hInv0V⟩
  rw [nhds_prod_eq, Filter.mem_prod_iff] at hNhdsInv
  obtain ⟨S_a, hSa, T_a, hTa, hSTa⟩ := hNhdsInv
  obtain ⟨Ω_a, hΩaS, hΩao, hμ1a⟩ := _root_.mem_nhds_iff.mp hSa
  obtain ⟨r1, hr1, hB1⟩ := Metric.isOpen_iff.mp hPreVt 0 (by simpa [hT.1] using hg_y1V)
  obtain ⟨r2, hr2, hB2⟩ := Metric.mem_nhds_iff.mp hTa
  let r_a : ℝ := min r1 r2
  have hra : 0 < r_a := lt_min hr1 hr2
  have hΩaSub : Ω_a ⊆ Ω'' := fun μ hμ => (hSTa (Set.mk_mem_prod (hΩaS hμ) (mem_of_mem_nhds hTa))).1.1
  have hPhiShAn : AnalyticOnNhd ℂ (fun p : E × H2ContactPt => Phi_sh p.1 p.2) (Ω_a ×ˢ Metric.ball 0 r_a) :=
    fun ⟨μ, x⟩ ⟨hμ, hx⟩ =>
      AnalyticAt.comp (g := fun y : E × H2ContactPt => Phi_raw y.1 y.2)
        (f := fun p : E × H2ContactPt => (p.1, h2ContactTrans y₁ p.2))
        (hEx.2 μ (hΩ''sub (hΩaSub hμ)) (h2ContactTrans y₁ x) (hVtSub (hB1 (Metric.ball_subset_ball (min_le_left _ _) hx)))).2.1
        (analyticAt_fst.prod (AnalyticAt.comp (g := h2ContactTrans y₁) (f := Prod.snd) (hT.2.2.1 x) analyticAt_snd))
  have hcShAn : AnalyticOnNhd ℂ (fun p : E × H2ContactPt => c_sh p.1 p.2) (Ω_a ×ˢ Metric.ball 0 r_a) :=
    fun ⟨μ, x⟩ ⟨hμ, hx⟩ =>
      AnalyticAt.comp (g := fun y : E × H2ContactPt => c_raw y.1 y.2)
        (f := fun p : E × H2ContactPt => (p.1, h2ContactTrans y₁ p.2))
        (hEx.2 μ (hΩ''sub (hΩaSub hμ)) (h2ContactTrans y₁ x) (hVtSub (hB1 (Metric.ball_subset_ball (min_le_left _ _) hx)))).2.2.1
        (analyticAt_fst.prod (AnalyticAt.comp (g := h2ContactTrans y₁) (f := Prod.snd) (hT.2.2.1 x) analyticAt_snd))
  have hPhiInvShAn : AnalyticOnNhd ℂ (fun p : E × H2ContactPt => PhiInv_sh p.1 p.2)
      (Ω_a ×ˢ Metric.ball (Phi_sh μ₁ 0) r_a) := by
    intro ⟨μ, w⟩ ⟨hμ, hw⟩
    have hMem := hSTa (Set.mk_mem_prod (hΩaS hμ) (hB2 (Metric.ball_subset_ball (min_le_right _ _) hw)))
    have hGAn : AnalyticAt ℂ (fun p : E × H2ContactPt => phiInv p.1 (f1ContactToPhase (h2ToP9Pt p.2) 1)) (μ, w) :=
      AnalyticAt.comp (g := fun y : E × F1PhasePt => phiInv y.1 y.2)
        (f := fun p : E × H2ContactPt => (p.1, f1ContactToPhase (h2ToP9Pt p.2) 1))
        (hPhiInvAn (μ, f1ContactToPhase (h2ToP9Pt w) 1) ⟨hΩ''sub (hΩaSub hμ), hVsSub hMem.1.2⟩)
        (analyticAt_fst.prod (AnalyticAt.comp (g := fun z : H2ContactPt => f1ContactToPhase (h2ToP9Pt z) 1)
          (f := Prod.snd) (s33b2a1a_contactToPhase1_an w) analyticAt_snd))
    have h0ne : (phiInv μ (f1ContactToPhase (h2ToP9Pt w) 1)).2 0 ≠ 0 := hUTgtSec (hVtSub hMem.2)
    have hRawAn : AnalyticAt ℂ (fun p : E × H2ContactPt => PhiInv_raw p.1 p.2) (μ, w) := by
      show AnalyticAt ℂ (fun p : E × H2ContactPt => p9ToH2Pt (f1PhaseToContact (phiInv p.1 (f1ContactToPhase (h2ToP9Pt p.2) 1)))) (μ, w)
      rw [s33b2a1a_p9ToH2_eq]
      exact (s33b2a1a_p9ToH2CLM.analyticAt _).comp
        (AnalyticAt.comp (g := f1PhaseToContact) (f := fun p : E × H2ContactPt => phiInv p.1 (f1ContactToPhase (h2ToP9Pt p.2) 1))
          (s33b2a1a_phaseToContact_an _ h0ne) hGAn)
    exact AnalyticAt.comp (g := h2ContactTrans y₁Inv) (f := fun p : E × H2ContactPt => PhiInv_raw p.1 p.2)
      ((hH2f.1 y₁Inv).2.2.1 _) hRawAn
  have hAlphaSh : ∀ μ ∈ Ω_a, ∀ x ∈ Metric.ball (0 : H2ContactPt) r_a, ∀ v : H2ContactPt,
      h2Alpha (Phi_sh μ x) (fderiv ℂ (Phi_sh μ) x v) = c_sh μ x * h2Alpha x v := by
    intro μ hμ x hx v
    have hR := hEx.2 μ (hΩ''sub (hΩaSub hμ)) (h2ContactTrans y₁ x) (hVtSub (hB1 (Metric.ball_subset_ball (min_le_left _ _) hx)))
    have hPh1 : DifferentiableAt ℂ (Phi_raw μ) (h2ContactTrans y₁ x) :=
      (hR.2.1.comp (analyticAt_const.prod analyticAt_id)).differentiableAt
    have hChain := hPh1.hasFDerivAt.comp x (hT.2.2.1 x).differentiableAt.hasFDerivAt
    have hFd : fderiv ℂ (Phi_sh μ) x v = fderiv ℂ (Phi_raw μ) (h2ContactTrans y₁ x) (fderiv ℂ (h2ContactTrans y₁) x v) :=
      congrArg (fun L : H2ContactPt →L[ℂ] H2ContactPt => L v) hChain.fderiv
    rw [hFd, hR.2.2.2, hT.2.2.2.1]
  have hLR : ∀ᶠ p : E × H2ContactPt in 𝓝 (μ₁, (0 : H2ContactPt)), PhiInv_sh p.1 (Phi_sh p.1 p.2) = p.2 := by
    filter_upwards [(hΩao.prod Metric.isOpen_ball).mem_nhds ⟨hμ1a, Metric.mem_ball_self hra⟩] with ⟨μ, x⟩ ⟨hμ, hx⟩
    let g := f1ContactToPhase (h2ToP9Pt (h2ContactTrans y₁ x)) 1
    have hxU : g ∈ U_tgt := hVtSub (hB1 (Metric.ball_subset_ball (min_le_left _ _) hx))
    have hwU : phi μ g ∈ U_src := (hProps μ (hΩ''sub (hΩaSub hμ))).1 hxU
    have hw0 : (phi μ g).2 0 ≠ 0 := hUSrcSec hwU
    have hRaw : PhiInv_raw μ (Phi_raw μ (h2ContactTrans y₁ x)) = h2ContactTrans y₁ x := by
      simp only [PhiInv_raw, Phi_raw]
      rw [show f1ContactToPhase (h2ToP9Pt (h2ContactTrans y₁ x)) 1 = g from rfl, hNorm1 (phi μ g) hw0,
        (hProps μ (hΩ''sub (hΩaSub hμ))).2.2.2.2.1 (phi μ g) hwU ((phi μ g).2 0)⁻¹ (inv_ne_zero hw0),
        (hProps μ (hΩ''sub (hΩaSub hμ))).2.1 g hxU]
      have hP : f1PhaseToContact (g.1, ((phi μ g).2 0)⁻¹ • g.2) = f1PhaseToContact g := by
        ext j; fin_cases j <;>
          simp [f1PhaseToContact, Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ (inv_ne_zero hw0)]
      have hP2 : f1PhaseToContact g = h2ToP9Pt (h2ContactTrans y₁ x) := by
        ext j; fin_cases j <;> simp [g, f1PhaseToContact, f1ContactToPhase, h2ToP9Pt]
      rw [hP, hP2, s33b2a1a_p9ToH2_h2ToP9]
    show h2ContactTrans y₁Inv (PhiInv_raw μ (Phi_raw μ (h2ContactTrans y₁ x))) = x
    rw [hRaw, (hT.2.1 x).1]
  have hRL : ∀ᶠ p : E × H2ContactPt in 𝓝 (μ₁, Phi_sh μ₁ 0), Phi_sh p.1 (PhiInv_sh p.1 p.2) = p.2 := by
    filter_upwards [(hΩao.prod Metric.isOpen_ball).mem_nhds ⟨hμ1a, Metric.mem_ball_self hra⟩] with ⟨μ, w⟩ ⟨hμ, hw⟩
    have hMem := hSTa ⟨hΩaS hμ, hB2 (Metric.ball_subset_ball (min_le_right _ _) hw)⟩
    let gw := f1ContactToPhase (h2ToP9Pt w) 1
    have hvU : phiInv μ gw ∈ U_tgt := hVtSub hMem.2
    have hv0 : (phiInv μ gw).2 0 ≠ 0 := hUTgtSec hvU
    show Phi_raw μ (h2ContactTrans y₁ (h2ContactTrans y₁Inv (PhiInv_raw μ w))) = w
    rw [(hT.2.1 _).2]
    simp only [Phi_raw, PhiInv_raw]
    rw [show f1ContactToPhase (h2ToP9Pt w) 1 = gw from rfl, hNorm1 (phiInv μ gw) hv0,
      (hProps μ (hΩ''sub (hΩaSub hμ))).2.2.2.1 (phiInv μ gw) hvU ((phiInv μ gw).2 0)⁻¹ (inv_ne_zero hv0),
      (hProps μ (hΩ''sub (hΩaSub hμ))).2.2.1 gw (hVsSub hMem.1.2)]
    have hP : f1PhaseToContact (gw.1, ((phiInv μ gw).2 0)⁻¹ • gw.2) = f1PhaseToContact gw := by
      ext j; fin_cases j <;>
        simp [f1PhaseToContact, Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ (inv_ne_zero hv0)]
    have hP2 : f1PhaseToContact gw = h2ToP9Pt w := by
      ext j; fin_cases j <;> simp [gw, f1PhaseToContact, f1ContactToPhase, h2ToP9Pt]
    rw [hP, hP2, s33b2a1a_p9ToH2_h2ToP9]
  obtain ⟨Ω₁, r_src1, r_tgt1, r_rev1, r_inv1, k₁, kInv₁,
    hΩ₁o, hμ₁1, hΩ₁sub, hr_rev1, hrev_le, hsrc_le, hr_inv1, hinv_le, htgt_le,
    hMap1, hMap2, hMap3, hSh1, hSh2, hInv1, hInv2, hFam1, hFam2⟩ :=
    hH4a.1 E Ω_a μ₁ r_a Phi_sh PhiInv_sh c_sh hΩao hμ1a hra hPhiShAn hPhiInvShAn hcShAn
      (show c_raw μ₁ (h2ContactTrans y₁ 0) ≠ 0 by rw [hT.1]; exact (hEx.2 μ₁ (hΩ''sub hμ₁) y₁ (hVtSub hg_y1V)).1)
      hAlphaSh hLR hRL
  let U_src1 := h2ConicTube (Phi_sh μ₁ 0) r_src1
  let U_tgt1 := h2ConicTube 0 r_tgt1
  let U_rev1 := h2ConicTube (Phi_sh μ₁ 0) r_rev1
  let U_inv1 := h2ConicTube 0 r_inv1
  let Φ_sym1 : E → F1PhasePt → F1PhasePt := fun μ =>
    f1ContactSymplect (fun y => h2ToP9Pt (Phi_sh μ (p9ToH2Pt y))) (fun y => c_sh μ (p9ToH2Pt y))
  let ΦInv_sym1 : E → F1PhasePt → F1PhasePt := fun μ =>
    f1ContactSymplect (fun y => h2ToP9Pt (PhiInv_sh μ (p9ToH2Pt y)))
      (fun y => (c_sh μ (PhiInv_sh μ (p9ToH2Pt y)))⁻¹)
  let k₁' : E → F1ZSym → F1ZSym := fun μ A => h2ContactTransOpLift y₁Inv (k₁ μ A)
  let kInv₁' : E → F1ZSym → F1ZSym := fun μ B => kInv₁ μ (h2ContactTransOpLift y₁ B)
  have hContTrPos : Continuous (h2ContactTransPhase y₁) :=
    continuous_iff_continuousAt.mpr fun q => (s33b2a1a_transPhase_an y₁ q).continuousAt
  have hContTrNeg : Continuous (h2ContactTransPhase y₁Inv) :=
    continuous_iff_continuousAt.mpr fun q => (s33b2a1a_transPhase_an y₁Inv q).continuousAt
  have hUtgt1_maps_Vt : Set.MapsTo (h2ContactTransPhase y₁) U_tgt1 V_t := fun q hq => by
    have h1 := hB1 (Metric.ball_subset_ball (htgt_le.trans (min_le_left _ _))
      (Metric.mem_ball.mpr (by rw [dist_eq_norm]; exact hq.2)))
    have hC := s33b2a1a_transPhase_contact y₁ q hq.1
    have hN := hNorm1 (h2ContactTransPhase y₁ q) (by rw [(hT.2.2.2.2.1 q).2.2]; exact hq.1)
    rw [hC] at hN
    have hEq : h2ContactTransPhase y₁ q =
        ((f1ContactToPhase (h2ToP9Pt (h2ContactTrans y₁ (p9ToH2Pt (f1PhaseToContact q)))) 1).1,
          q.2 0 • (f1ContactToPhase (h2ToP9Pt (h2ContactTrans y₁ (p9ToH2Pt (f1PhaseToContact q)))) 1).2) := by
      rw [hN]; refine Prod.ext rfl (by ext j; simp [hT.2.2.2.2.1 q, Pi.smul_apply, smul_eq_mul, mul_inv_cancel_left₀ hq.1])
    rw [hEq]; exact hVtc _ h1 (q.2 0) hq.1
  have hUrev1_sub_Vs : U_rev1 ⊆ V_s := fun z hz => by
    have hMem := hSTa (Set.mk_mem_prod (hΩaS (hΩ₁sub hμ₁1))
      (hB2 (Metric.ball_subset_ball ((hrev_le.trans hsrc_le).trans (min_le_right _ _))
        (Metric.mem_ball.mpr (by rw [dist_eq_norm]; exact hz.2)))))
    have hEq : z = ((f1ContactToPhase (h2ToP9Pt (p9ToH2Pt (f1PhaseToContact z))) 1).1,
        z.2 0 • (f1ContactToPhase (h2ToP9Pt (p9ToH2Pt (f1PhaseToContact z))) 1).2) := by
      rw [hNorm1 z hz.1]; refine Prod.ext rfl (by ext j; simp [Pi.smul_apply, smul_eq_mul, mul_inv_cancel_left₀ hz.1])
    rw [hEq]; exact hVsc _ hMem.1.2 (z.2 0) hz.1
  have hSym1Eq : ∀ μ ∈ Ω₁, ∀ q ∈ U_tgt1, Φ_sym1 μ q = phi μ (h2ContactTransPhase y₁ q) := fun μ hμ q hq => by
    have hEx1 := hEx.1 μ (hΩ''sub (hΩaSub (hΩ₁sub hμ))) (h2ContactTransPhase y₁ q) (hVtSub (hUtgt1_maps_Vt hq))
    rw [← hEx1]
    dsimp only [Φ_sym1, Phi_sh, c_sh, Phi_raw, c_raw, f1ContactSymplect]
    rw [s33b2a1a_transPhase_contact y₁ q hq.1, (hT.2.2.2.2.1 q).2.2]
  have hSymInv1Eq : ∀ μ ∈ Ω₁, ∀ z ∈ U_rev1, ΦInv_sym1 μ z = h2ContactTransPhase y₁Inv (phiInv μ z) := fun μ hμ z hz => by
    have hMem := hSTa (Set.mk_mem_prod (hΩaS (hΩ₁sub hμ))
      (hB2 (Metric.ball_subset_ball ((hrev_le.trans hsrc_le).trans (min_le_right _ _))
        (Metric.mem_ball.mpr (by rw [dist_eq_norm]; exact hz.2)))))
    let w := p9ToH2Pt (f1PhaseToContact z)
    let gw := f1ContactToPhase (h2ToP9Pt w) 1
    have hvU : phiInv μ gw ∈ U_tgt := hVtSub hMem.2
    have hv0 : (phiInv μ gw).2 0 ≠ 0 := hUTgtSec hvU
    have hInvZ : phiInv μ z = ((phiInv μ gw).1, z.2 0 • (phiInv μ gw).2) := by
      have hEq : z = (gw.1, z.2 0 • gw.2) := by
        simp only [gw, w, hNorm1 z hz.1]
        refine Prod.ext rfl (by ext j; simp [Pi.smul_apply, smul_eq_mul, mul_inv_cancel_left₀ hz.1])
      conv_lhs => rw [hEq]
      exact (hProps μ (hΩ''sub (hΩaSub (hΩ₁sub hμ)))).2.2.2.2.1 gw (hVsSub hMem.1.2) (z.2 0) hz.1
    have hcVal : (c_sh μ (PhiInv_sh μ w))⁻¹⁻¹ = (phiInv μ gw).2 0 := by
      dsimp only [c_sh, c_raw, PhiInv_sh, PhiInv_raw]
      rw [inv_inv, (hT.2.1 _).2, hNorm1 (phiInv μ gw) hv0]
      have hPhiV := (hProps μ (hΩ''sub (hΩaSub (hΩ₁sub hμ)))).2.2.2.1 (phiInv μ gw) hvU ((phiInv μ gw).2 0)⁻¹ (inv_ne_zero hv0)
      have hPhiEq := (hProps μ (hΩ''sub (hΩaSub (hΩ₁sub hμ)))).2.2.1 gw (hVsSub hMem.1.2)
      have h20 : (phi μ ((phiInv μ gw).1, ((phiInv μ gw).2 0)⁻¹ • (phiInv μ gw).2)).2 0 = ((phiInv μ gw).2 0)⁻¹ := by
        rw [hPhiV, hPhiEq]; simp [gw, f1ContactToPhase, Pi.smul_apply, smul_eq_mul]
      rw [h20, inv_inv]
    change f1ContactToPhase (h2ToP9Pt (PhiInv_sh μ w)) ((c_sh μ (PhiInv_sh μ w))⁻¹⁻¹ * z.2 0) = _
    rw [hcVal, hInvZ]
    simp only [PhiInv_sh, PhiInv_raw, gw]
    refine Prod.ext (by ext j; fin_cases j <;>
        simp [f1ContactToPhase, h2ToP9Pt, h2ContactTransPhase, h2ContactTransBase, h2ContactTrans,
          p9ToH2Pt, f1PhaseToContact])
      (by
        have hv0' : (phiInv μ (![w.1, w.2.1 0, w.2.1 1], ![1, w.2.2 0, w.2.2 1])).2 0 ≠ 0 := by
          simpa [gw, f1ContactToPhase, h2ToP9Pt] using hv0
        ext j; fin_cases j
        · simp [f1ContactToPhase, h2ToP9Pt, h2ContactTransPhase, h2ContactTrans, p9ToH2Pt, f1PhaseToContact,
            Pi.smul_apply, smul_eq_mul, mul_comm]
        · simp [f1ContactToPhase, h2ToP9Pt, h2ContactTransPhase, h2ContactTrans, p9ToH2Pt, f1PhaseToContact,
            Pi.smul_apply, smul_eq_mul]; field_simp [hv0']
        · simp [f1ContactToPhase, h2ToP9Pt, h2ContactTransPhase, h2ContactTrans, p9ToH2Pt, f1PhaseToContact,
            Pi.smul_apply, smul_eq_mul]; field_simp [hv0'])
  let W_inv : Set F1PhasePt := h2ContactTransPhase y₁Inv ⁻¹' U_inv1
  let W_tgt : Set F1PhasePt := h2ContactTransPhase y₁Inv ⁻¹' U_tgt1
  have hW_invo : IsOpen W_inv := (s33b2a1a_conicTube_open _ _).preimage hContTrNeg
  have hW_invc : f1IsConic W_inv := fun q hq c hc => by
    rw [Set.mem_preimage, s33b2a1a_transPhase_hom]; exact s33b2a1a_conicTube_conic _ _ _ hq c hc
  have hW_tgto : IsOpen W_tgt := (s33b2a1a_conicTube_open _ _).preimage hContTrNeg
  have hW_tgtc : f1IsConic W_tgt := fun q hq c hc => by
    rw [Set.mem_preimage, s33b2a1a_transPhase_hom]; exact s33b2a1a_conicTube_conic _ _ _ hq c hc
  have hW_inv_sub_tgt : W_inv ⊆ W_tgt := fun q hq => ⟨hq.1, hq.2.trans_le hinv_le⟩
  have hW_tgt_sub_Vt : W_tgt ⊆ V_t := fun q hq => by
    have h1 := hUtgt1_maps_Vt hq; rwa [(hT.2.2.2.2.1 q).2.1] at h1
  have hq1Winv : q₁ ∈ W_inv := ⟨by change (h2ContactTransPhase y₁Inv q₁).2 0 ≠ 0; simp [h2ContactTransPhase]; exact hUTgtSec hq₁U, by
    rw [s33b2a1a_transPhase_contact y₁Inv q₁ (hUTgtSec hq₁U)]
    have h0 : h2ContactTrans y₁Inv y₁ = 0 := by have := (hT.2.1 0).1; rwa [hT.1] at this
    change ‖h2ContactTrans y₁Inv y₁ - 0‖ < r_inv1; rw [h0, sub_self, norm_zero]; exact hr_inv1⟩
  have hz1Urev1 : z₁ ∈ U_rev1 := ⟨hUSrcSec hz₁U, by rw [hPhiSh0, sub_self, norm_zero]; exact hr_rev1⟩
  have hMap_Urev1_Wtgt : ∀ μ ∈ Ω₁, Set.MapsTo (phiInv μ) U_rev1 W_tgt := fun μ hμ z hz => by
    have h : ΦInv_sym1 μ z ∈ U_tgt1 := hMap2 μ hμ hz
    rwa [hSymInv1Eq μ hμ z hz] at h
  have hMap_Winv_Urev1 : ∀ μ ∈ Ω₁, Set.MapsTo (phi μ) W_inv U_rev1 := fun μ hμ q hq => by
    have h : Φ_sym1 μ (h2ContactTransPhase y₁Inv q) ∈ U_rev1 := hMap3 μ hμ hq
    rw [hSym1Eq μ hμ _ (hW_inv_sub_tgt hq), (hT.2.2.2.2.1 q).2.1] at h; exact h
  -- Sheaf-local `kInv₁'` (`W_tgt → U_rev1` over `phiInv`), `k₁'` (`U_rev1 → W_inv` over `phi`), and `kInv₁' ∘ k` (`U_rev1 → U_rev1` over `id`) on ALL of `Ω₁`!
  have hShKinv1' : ∀ μ ∈ Ω₁, f1IsSheafLocalOpMap U_tgt U_rev1 (kInv₁' μ) (phiInv μ) := fun μ hμ => by
    have h1 := s33b2a1a_trans_sheaf hH2f y₁ hUTgtSec (fun q hq => hVtSub (hUtgt1_maps_Vt hq))
    have hC := hB2a.2.2.2.2.1 U_tgt U_tgt1 U_rev1 (h2ContactTransOpLift y₁) (kInv₁ μ)
      (h2ContactTransPhase y₁) (ΦInv_sym1 μ) (s33b2a1a_conicTube_open _ _) (s33b2a1a_conicTube_conic _ _)
      hContTrPos.continuousOn (fun q _ c _ => s33b2a1a_transPhase_hom y₁ q c)
      (hMap2 μ hμ) h1 (hSh2 μ hμ)
    exact s33b2a1a_sheaf_mono_map Subset.rfl Subset.rfl
      (fun z hz => by rw [hSymInv1Eq μ hμ z hz, (hT.2.2.2.2.1 _).2.1]) hC
  have hShK1' : ∀ μ ∈ Ω₁, f1IsSheafLocalOpMap U_rev1 W_inv (k₁' μ) (phi μ) := fun μ hμ => by
    have h1 : f1IsSheafLocalOpMap U_rev1 U_inv1 (k₁ μ) (Φ_sym1 μ) :=
      s33b2a1a_sheaf_mono_map (D1' := U_rev1) (D2' := U_inv1)
        (fun z hz => show z ∈ h2ConicTube (Phi_sh μ₁ 0) r_src1 from ⟨hz.1, hz.2.trans_le hrev_le⟩)
        (fun q hq => show q ∈ U_tgt1 from ⟨hq.1, hq.2.trans_le hinv_le⟩) (fun _ _ => rfl) (hSh1 μ hμ)
    have h2 := s33b2a1a_trans_sheaf hH2f y₁Inv (fun q hq => hq.1) (D_src := U_inv1) (D_tgt := W_inv) (fun _ h => h)
    have hContSym1 : ContinuousOn (Φ_sym1 μ) U_inv1 :=
      (hPhiAn.continuousOn.comp (continuousOn_const.prodMk hContTrPos.continuousOn)
        (fun q hq => ⟨hΩ''sub (hΩaSub (hΩ₁sub hμ)), hVtSub (hUtgt1_maps_Vt ⟨hq.1, hq.2.trans_le hinv_le⟩)⟩)).congr
        fun q hq => hSym1Eq μ hμ q ⟨hq.1, hq.2.trans_le hinv_le⟩
    have hC := hB2a.2.2.2.2.1 U_rev1 U_inv1 W_inv (k₁ μ) (h2ContactTransOpLift y₁Inv)
      (Φ_sym1 μ) (h2ContactTransPhase y₁Inv) (s33b2a1a_conicTube_open _ _) (s33b2a1a_conicTube_conic _ _)
      hContSym1 (fun q hq c hc => by
        have hq' : q ∈ U_tgt1 := ⟨hq.1, hq.2.trans_le hinv_le⟩
        rw [hSym1Eq μ hμ _ (s33b2a1a_conicTube_conic _ _ q hq' c hc), hSym1Eq μ hμ q hq', s33b2a1a_transPhase_hom]
        exact (hProps μ (hΩ''sub (hΩaSub (hΩ₁sub hμ)))).2.2.2.1 _ (hVtSub (hUtgt1_maps_Vt hq')) c hc)
      (fun _ h => h) h1 h2
    exact s33b2a1a_sheaf_mono_map Subset.rfl Subset.rfl
      (fun q hq => by rw [hSym1Eq μ hμ _ (hW_inv_sub_tgt hq), (hT.2.2.2.2.1 q).2.1]) hC
  have hShAuto : ∀ μ ∈ Ω₁, f1IsSheafLocalOpMap U_rev1 U_rev1 (fun A => kInv₁' μ (k μ A)) id := fun μ hμ => by
    have h1 : f1IsSheafLocalOpMap U_rev1 U_tgt (k μ) (phi μ) :=
      s33b2a1a_sheaf_mono_map (hUrev1_sub_Vs.trans hVsSub) Subset.rfl (fun _ _ => rfl)
        (hProps μ (hΩ''sub (hΩaSub (hΩ₁sub hμ)))).2.2.2.2.2.2.1
    have hC := hB2a.2.2.2.2.1 U_rev1 U_tgt U_rev1 (k μ) (kInv₁' μ) (phi μ) (phiInv μ) hUTgto hUTgtc
      (hPhiAn.continuousOn.comp (continuousOn_const.prodMk continuousOn_id)
        (fun q hq => ⟨hΩ''sub (hΩaSub (hΩ₁sub hμ)), hq⟩))
      (fun q hq => (hProps μ (hΩ''sub (hΩaSub (hΩ₁sub hμ)))).2.2.2.1 q hq)
      (fun z hz => hVtSub (hW_tgt_sub_Vt (hMap_Urev1_Wtgt μ hμ hz))) h1 (hShKinv1' μ hμ)
    exact s33b2a1a_sheaf_mono_map Subset.rfl Subset.rfl
      (fun z hz => (hProps μ (hΩ''sub (hΩaSub (hΩ₁sub hμ)))).2.2.1 z (hVsSub (hUrev1_sub_Vs hz))) hC
  have hAutoY : ∀ i : Fin 3, h2FamilyIsAnalytic 0 Ω₁ U_rev1 (fun μ => kInv₁' μ (k μ (f1ZCoordY i))) := fun i =>
    hFam2 U_tgt1 U_rev1 0 _ (s33b2a1a_conicTube_open _ _) (s33b2a1a_conicTube_conic _ _) Subset.rfl
      (s33b2a1a_conicTube_open _ _) (s33b2a1a_conicTube_conic _ _) Subset.rfl hMap2
      (s33b2a1a_trans_family y₁ (s33b2a1a_conicTube_open _ _) (s33b2a1a_conicTube_conic _ _)
        (fun q hq => hVtSub (hUtgt1_maps_Vt hq))
        (s33b2a1a_f4_mono hΩ₁o (hΩ₁sub.trans (hΩaSub.trans hΩ''sub)) hUTgto hUTgtc Subset.rfl (hCoordY i)))
  obtain ⟨Q_unit, hQan, hQadjAn, hQprop⟩ :=
    hH4a.2 E Ω₁ U_rev1 U_rev1 (fun _ => id) (fun _ => id) (fun _ => id) (fun _ => id)
      (fun μ A => kInv₁' μ (k μ A)) hΩ₁o (s33b2a1a_conicTube_open _ _) (s33b2a1a_conicTube_conic _ _)
      (fun _ h => h.1) (s33b2a1a_conicTube_open _ _) (s33b2a1a_conicTube_conic _ _) (fun _ h => h.1)
      (fun _ _ => ⟨continuousOn_id, continuousOn_id, fun _ _ _ _ => rfl, fun _ _ _ _ => rfl,
        Set.mapsTo_id _, Set.mapsTo_id _, fun _ _ => rfl, fun _ _ => rfl⟩)
      (fun _ _ => s33b2a1a_sheaf_id) (fun _ _ => s33b2a1a_sheaf_id) hShAuto
      (fun _ _ _ _ _ _ _ _ _ => fun _ _ _ => rfl) (fun _ _ _ _ _ _ _ _ _ => fun _ _ _ => rfl) hAutoY
  -- One conic shrink for inverse `kInv`: `(Ω_d ⊆ Ω₁, W_r ⊆ U_rev1)` with `MapsTo (phiInv μ) W_r W_inv`!
  obtain ⟨Ω_d, W_r, hΩdo, hμ1d, hΩdSub, hWro, hWrc, hz1Wr, hWrSub, hMapInvW⟩ :=
    s33b2a1a_conic_nbhd hΩ₁o (s33b2a1a_conicTube_open _ _) (s33b2a1a_conicTube_conic _ _) (fun _ h => h.1)
      hW_invo hW_invc
      (hPhiInvAn.continuousOn.mono (Set.prod_mono (hΩ₁sub.trans (hΩaSub.trans hΩ''sub)) (hUrev1_sub_Vs.trans hVsSub)))
      (fun μ hμ z hz => (hProps μ (hΩ''sub (hΩaSub (hΩ₁sub hμ)))).2.2.2.2.1 z (hVsSub (hUrev1_sub_Vs hz)))
      hμ₁1 hz1Urev1 (by rw [(hProps μ₁ (hΩ''sub hμ₁)).2.1 q₁ hq₁U]; exact hq1Winv)
  have hK1'_cancel : ∀ μ ∈ Ω₁, ∀ (V1 V2 : Set F1PhasePt),
      IsOpen V1 → f1IsConic V1 → V1 ⊆ U_rev1 → IsOpen V2 → f1IsConic V2 → V2 ⊆ W_inv →
      Set.MapsTo (phi μ) V2 V1 → Set.MapsTo (phiInv μ) V1 V2 →
      ∀ m Q, f1ZIsAnalytic m V2 Q → f1ZEqOn V2 (k₁' μ (kInv₁' μ Q)) Q := by
    intro μ hμ V1 V2 h1o h1c h1s h2o h2c h2s hMf hMb m Q hQ
    let V2_sh := h2ContactTransPhase y₁ ⁻¹' V2
    have hV2sho : IsOpen V2_sh := h2o.preimage hContTrPos
    have hV2shc : f1IsConic V2_sh := fun q hq c hc => by
      rw [Set.mem_preimage, s33b2a1a_transPhase_hom]; exact h2c _ hq c hc
    have hV2shInv : V2_sh ⊆ U_inv1 := fun q hq => by
      have h := h2s hq; rwa [Set.mem_preimage, (hT.2.2.2.2.1 q).1] at h
    have hV2shTgt : V2_sh ⊆ U_tgt1 := fun q hq => ⟨(hV2shInv hq).1, (hV2shInv hq).2.trans_le hinv_le⟩
    have hTrQ : f1ZIsAnalytic m V2_sh (h2ContactTransOpLift y₁ Q) :=
      ((hT.2.2.2.2.2 V2 h2o h2c (h2s.trans (hW_inv_sub_tgt.trans (hW_tgt_sub_Vt.trans (hVtSub.trans hUTgtSec))))).2.2.2.1.2.2.2.2.1 m Q hQ).1
    have hKinv := hInv2 μ hμ V2_sh V1 V2_sh hV2sho hV2shc hV2shTgt h1o h1c h1s hV2sho hV2shc hV2shInv Subset.rfl
      (fun z hz => by
        change h2ContactTransPhase y₁ (ΦInv_sym1 μ z) ∈ V2
        rw [hSymInv1Eq μ hμ z (h1s hz), (hT.2.2.2.2.1 _).2.1]; exact hMb hz)
      (fun q hq => by
        change Φ_sym1 μ q ∈ V1
        rw [hSym1Eq μ hμ q (hV2shTgt hq)]; exact hMf hq) m _ hTrQ
    have hTrNeg := s33b2a1a_trans_sheaf hH2f y₁Inv (fun q hq => (hV2shInv hq).1) (D_src := V2_sh) (D_tgt := V2)
      (fun q hq => by rw [Set.mem_preimage, (hT.2.2.2.2.1 q).2.1]; exact hq)
      V2_sh V2 hV2sho hV2shc Subset.rfl h2o h2c Subset.rfl
      (fun q hq => by rw [Set.mem_preimage, (hT.2.2.2.2.1 q).2.1]; exact hq)
    exact fun d q hq => (hTrNeg.1 _ _ hKinv d q hq).trans
      ((hT.2.2.2.2.2 V2 h2o h2c (h2s.trans (hW_inv_sub_tgt.trans (hW_tgt_sub_Vt.trans (hVtSub.trans hUTgtSec))))).2.2.2.2.1 m Q hQ d q hq)
  have hF4Pt : ∀ {Ω0 : Set E} {U0 : Set F1PhasePt} {m0 : ℤ} {F0 : E → F1ZSym},
      f4FamilyIsAnalytic m0 Ω0 U0 F0 → ∀ μ ∈ Ω0, f1ZIsAnalytic m0 U0 (F0 μ) := fun hF μ hμ =>
    ⟨hF.1.2.2.2.1 μ hμ, hF.1.2.1, hF.1.2.2.1,
     fun r => ⟨fun q hq => ((hF.1.2.2.2.2 r).1 (μ, q) ⟨hμ, hq⟩).comp (analyticAt_const.prod analyticAt_id),
       (hF.1.2.2.2.2 r).2 μ hμ⟩,
     fun K hK hKU => let ⟨M, A, _, _, hG⟩ := hF.2 {μ} K isCompact_singleton (Set.singleton_subset_iff.mpr hμ) hK hKU
       ⟨M, A, hG μ rfl⟩⟩
  refine ⟨Ω₁, Ω_d, W_inv, W_r, hΩ₁o, hμ₁1, hΩ₁sub.trans hΩaSub, hΩdo, hμ1d, hΩdSub,
    hW_invo, hW_invc, hq1Winv, hW_inv_sub_tgt.trans hW_tgt_sub_Vt,
    hWro, hWrc, hz1Wr, hWrSub.trans hUrev1_sub_Vs, ?_, ?_⟩
  · -- Forward `k` on `Ω₁ × W_inv`
    intro m P hP
    have hP1 : f4FamilyIsAnalytic m Ω₁ U_rev1 P :=
      s33b2a1a_f4_mono hΩ₁o (hΩ₁sub.trans hΩaSub) (s33b2a1a_conicTube_open _ _)
        (s33b2a1a_conicTube_conic _ _) hUrev1_sub_Vs hP
    have hConjP : f4FamilyIsAnalytic m Ω₁ U_rev1
        (fun μ => f1ZProd m 0 (f1ZProd 0 m (Q_unit μ) (P μ)) (f1ZAdjoint 0 (Q_unit μ))) := by
      have h1 := hS0.2.2.2.1 0 m Ω₁ U_rev1 Q_unit P hQan hP1
      rw [zero_add] at h1
      have h2 := hS0.2.2.2.1 m 0 Ω₁ U_rev1 _ (fun μ => f1ZAdjoint 0 (Q_unit μ)) h1 hQadjAn
      rwa [add_zero] at h2
    have hK1_an : f4FamilyIsAnalytic m Ω₁ W_inv
        (fun μ => k₁' μ (f1ZProd m 0 (f1ZProd 0 m (Q_unit μ) (P μ)) (f1ZAdjoint 0 (Q_unit μ)))) :=
      s33b2a1a_trans_family y₁Inv hW_invo hW_invc (fun _ h => h)
        (hFam1 U_rev1 U_inv1 m _ (s33b2a1a_conicTube_open _ _) (s33b2a1a_conicTube_conic _ _)
          (fun z hz => ⟨hz.1, hz.2.trans_le hrev_le⟩)
          (s33b2a1a_conicTube_open _ _) (s33b2a1a_conicTube_conic _ _)
          (fun q hq => ⟨hq.1, hq.2.trans_le hinv_le⟩) hMap3 hConjP)
    refine s33b2a1a_f4_congr hK1_an fun μ hμ => ?_
    have hP_an : f1ZIsAnalytic m U_rev1 (P μ) := hF4Pt hP1 μ hμ
    let V1' := U_rev1 ∩ phiInv μ ⁻¹' W_inv
    have hV1'o : IsOpen V1' := (hPhiInvAn.continuousOn.comp (continuousOn_const.prodMk continuousOn_id)
      (fun z hz => ⟨hΩ''sub (hΩaSub (hΩ₁sub hμ)), hVsSub (hUrev1_sub_Vs hz)⟩)).isOpen_inter_preimage
      (s33b2a1a_conicTube_open _ _) hW_invo
    have hV1'c : f1IsConic V1' := fun z ⟨hz1, hz2⟩ c hc =>
      ⟨s33b2a1a_conicTube_conic _ _ z hz1 c hc, by
        rw [Set.mem_preimage, (hProps μ (hΩ''sub (hΩaSub (hΩ₁sub hμ)))).2.2.2.2.1 z (hVsSub (hUrev1_sub_Vs hz1)) c hc]
        exact hW_invc _ hz2 c hc⟩
    have hMapF : Set.MapsTo (phi μ) W_inv V1' := fun q hq =>
      ⟨hMap_Winv_Urev1 μ hμ hq, by
        rw [Set.mem_preimage, (hProps μ (hΩ''sub (hΩaSub (hΩ₁sub hμ)))).2.1 q (hVtSub (hW_tgt_sub_Vt (hW_inv_sub_tgt hq)))]
        exact hq⟩
    have hEqV1' := (hQprop μ hμ).2.2.2.1 V1' V1' hV1'o hV1'c Set.inter_subset_left hV1'o hV1'c
      Set.inter_subset_left (Set.mapsTo_id _) m (P μ)
      (hB2a.2.2.2.2.2.2.2.2.2.2.1 m U_rev1 V1' (P μ) hV1'o hV1'c Set.inter_subset_left hP_an)
    have hK1_eq := (hShK1' μ hμ V1' W_inv hV1'o hV1'c Set.inter_subset_left hW_invo hW_invc Subset.rfl hMapF).1
      _ _ hEqV1'
    have hK_an : f1ZIsAnalytic m W_inv (k μ (P μ)) :=
      (((hProps μ (hΩ''sub (hΩaSub (hΩ₁sub hμ)))).2.2.2.2.2.2.1 U_rev1 W_inv
        (s33b2a1a_conicTube_open _ _) (s33b2a1a_conicTube_conic _ _) (hUrev1_sub_Vs.trans hVsSub)
        hW_invo hW_invc (hW_inv_sub_tgt.trans (hW_tgt_sub_Vt.trans hVtSub)) (hMap_Winv_Urev1 μ hμ)).2.2.2.2.1 m (P μ) hP_an).1
    have hCancel := hK1'_cancel μ hμ V1' W_inv hV1'o hV1'c Set.inter_subset_left hW_invo hW_invc Subset.rfl
      hMapF (fun _ h => h.2) m (k μ (P μ)) hK_an
    exact fun d q hq => (hK1_eq d q hq).symm.trans (hCancel d q hq)
  · -- Inverse `kInv` on `Ω_d × W_r`
    intro m Q hQ
    have hQ1 : f4FamilyIsAnalytic m Ω₁ W_tgt Q :=
      s33b2a1a_f4_mono hΩ₁o (hΩ₁sub.trans hΩaSub) hW_tgto hW_tgtc hW_tgt_sub_Vt hQ
    have hKinv1_an : f4FamilyIsAnalytic m Ω₁ U_rev1 (fun μ => kInv₁' μ (Q μ)) :=
      hFam2 U_tgt1 U_rev1 m _ (s33b2a1a_conicTube_open _ _) (s33b2a1a_conicTube_conic _ _) Subset.rfl
        (s33b2a1a_conicTube_open _ _) (s33b2a1a_conicTube_conic _ _) Subset.rfl hMap2
        (s33b2a1a_trans_family y₁ (s33b2a1a_conicTube_open _ _) (s33b2a1a_conicTube_conic _ _)
          (fun q hq => by rw [Set.mem_preimage, (hT.2.2.2.2.1 q).1]; exact hq) hQ1)
    have hRHS_an : f4FamilyIsAnalytic m Ω_d W_r
        (fun μ => f1ZProd m 0 (f1ZProd 0 m (f1ZAdjoint 0 (Q_unit μ)) (kInv₁' μ (Q μ))) (Q_unit μ)) := by
      have h1 := hS0.2.2.2.1 0 m Ω₁ U_rev1 (fun μ => f1ZAdjoint 0 (Q_unit μ)) (fun μ => kInv₁' μ (Q μ)) hQadjAn hKinv1_an
      rw [zero_add] at h1
      have h2 := hS0.2.2.2.1 m 0 Ω₁ U_rev1 _ Q_unit h1 hQan
      rw [add_zero] at h2
      exact s33b2a1a_f4_mono hΩdo hΩdSub hWro hWrc hWrSub h2
    refine s33b2a1a_f4_congr hRHS_an fun μ hμ => ?_
    have hμ1 : μ ∈ Ω₁ := hΩdSub hμ
    have hQ_an : f1ZIsAnalytic m W_tgt (Q μ) := hF4Pt hQ1 μ hμ1
    have hQu : f1ZIsAnalytic 0 W_r (Q_unit μ) :=
      hB2a.2.2.2.2.2.2.2.2.2.2.1 0 U_rev1 W_r _ hWro hWrc hWrSub (hF4Pt hQan μ hμ1)
    have hQau : f1ZIsAnalytic 0 W_r (f1ZAdjoint 0 (Q_unit μ)) :=
      hB2a.2.2.2.2.2.2.2.2.2.2.1 0 U_rev1 W_r _ hWro hWrc hWrSub (hF4Pt hQadjAn μ hμ1)
    have hKi_an : f1ZIsAnalytic m W_r (kInv₁' μ (Q μ)) :=
      hB2a.2.2.2.2.2.2.2.2.2.2.1 m U_rev1 W_r _ hWro hWrc hWrSub (hF4Pt hKinv1_an μ hμ1)
    let A : F1ZSym := f1ZProd m 0 (f1ZProd 0 m (f1ZAdjoint 0 (Q_unit μ)) (kInv₁' μ (Q μ))) (Q_unit μ)
    have hA_an : f1ZIsAnalytic m W_r A := by
      have h1 := hB2a.2.2.2.2.2.2.2.2.2.2.2.2.2.1 0 m W_r _ _ hQau hKi_an; rw [zero_add] at h1
      have h2 := hB2a.2.2.2.2.2.2.2.2.2.2.2.2.2.1 m 0 W_r _ _ h1 hQu; rwa [add_zero] at h2
    -- Show `Q_unit * A * Q_unit^* = kInv₁' μ (Q μ)` on `W_r`!
    have hProdId : f1ZEqOn W_r (f1ZProd m 0 (f1ZProd 0 m (Q_unit μ) A) (f1ZAdjoint 0 (Q_unit μ))) (kInv₁' μ (Q μ)) := by
      have hQ10 := hB2a.2.2.2.2.2.2.2.2.2.2.2.2.2.1 0 m W_r _ _ hQau hKi_an; rw [zero_add] at hQ10
      have hL1 : f1ZEqOn W_r (f1ZProd 0 m (Q_unit μ) A) (f1ZProd m 0 (kInv₁' μ (Q μ)) (Q_unit μ)) := by
        have hAs1 := s33b2a1a_f1ZProd_assoc hF1 hQu hQ10 hQu
        rw [zero_add, add_zero] at hAs1
        have hAs2 := s33b2a1a_f1ZProd_assoc hF1 hQu hQau hKi_an
        rw [zero_add, zero_add] at hAs2
        have hQQ := fun d z hz => (hQprop μ hμ1).2.2.1 d z (hWrSub hz)
        have hOne := (hB2a.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 W_r m _ hKi_an.1).1
        have hIn : f1ZEqOn W_r (f1ZProd 0 m (Q_unit μ) (f1ZProd 0 m (f1ZAdjoint 0 (Q_unit μ)) (kInv₁' μ (Q μ)))) (kInv₁' μ (Q μ)) :=
          fun d z hz => ((hAs2 d z hz).symm.trans
            (hB2a.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 W_r 0 m _ _ _ _ hWro hQQ (fun _ _ _ => rfl) d z hz)).trans (hOne d z hz)
        exact fun d z hz => (hAs1 d z hz).symm.trans
          (hB2a.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 W_r m 0 _ _ _ _ hWro hIn (fun _ _ _ => rfl) d z hz)
      have hAs3 := s33b2a1a_f1ZProd_assoc hF1 hKi_an hQu hQau
      rw [add_zero, add_zero] at hAs3
      have hQQ := fun d z hz => (hQprop μ hμ1).2.2.1 d z (hWrSub hz)
      have hOneR := (hB2a.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 W_r m _ hKi_an.1).2
      exact fun d z hz =>
        ((hB2a.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 W_r m 0 _ _ _ _ hWro hL1 (fun _ _ _ => rfl) d z hz).trans
          (hAs3 d z hz)).trans
          ((hB2a.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 W_r m 0 _ _ _ _ hWro (fun _ _ _ => rfl) hQQ d z hz).trans
            (hOneR d z hz))
    -- Now `kInv₁' μ (k μ A) = Q_unit * A * Q_unit^* = kInv₁' μ (Q μ)` on `W_r`; apply `k₁'` on `V2' := W_inv ∩ phi μ ⁻¹' W_r` then `kInv` on `W_r`!
    have hAutoA := (hQprop μ hμ1).2.2.2.1 W_r W_r hWro hWrc hWrSub hWro hWrc hWrSub (Set.mapsTo_id _) m A hA_an
    have hKinvEq : f1ZEqOn W_r (kInv₁' μ (k μ A)) (kInv₁' μ (Q μ)) := fun d z hz => (hAutoA d z hz).trans (hProdId d z hz)
    let V2' := W_inv ∩ phi μ ⁻¹' W_r
    have hV2'o : IsOpen V2' := (hPhiAn.continuousOn.comp (continuousOn_const.prodMk continuousOn_id)
      (fun q hq => ⟨hΩ''sub (hΩaSub (hΩ₁sub hμ1)), hVtSub (hW_tgt_sub_Vt (hW_inv_sub_tgt hq))⟩)).isOpen_inter_preimage
      hW_invo hWro
    have hV2'c : f1IsConic V2' := fun q ⟨hq1, hq2⟩ c hc =>
      ⟨hW_invc q hq1 c hc, by
        rw [Set.mem_preimage, (hProps μ (hΩ''sub (hΩaSub (hΩ₁sub hμ1)))).2.2.2.1 q (hVtSub (hW_tgt_sub_Vt (hW_inv_sub_tgt hq1))) c hc]
        exact hWrc _ hq2 c hc⟩
    have hMapB : Set.MapsTo (phiInv μ) W_r V2' := fun z hz =>
      ⟨hMapInvW μ hμ hz, by
        rw [Set.mem_preimage, (hProps μ (hΩ''sub (hΩaSub (hΩ₁sub hμ1)))).2.2.1 z (hVsSub (hUrev1_sub_Vs (hWrSub hz)))]
        exact hz⟩
    have hK1_eq := (hShK1' μ hμ1 W_r V2' hWro hWrc hWrSub hV2'o hV2'c Set.inter_subset_left (fun _ h => h.2)).1
      _ _ hKinvEq
    have hKA_an : f1ZIsAnalytic m V2' (k μ A) :=
      (((hProps μ (hΩ''sub (hΩaSub (hΩ₁sub hμ1)))).2.2.2.2.2.2.1 W_r V2' hWro hWrc (hWrSub.trans (hUrev1_sub_Vs.trans hVsSub))
        hV2'o hV2'c (Set.inter_subset_left.trans (hW_inv_sub_tgt.trans (hW_tgt_sub_Vt.trans hVtSub))) (fun _ h => h.2)).2.2.2.2.1 m A hA_an).1
    have hQ_V2' : f1ZIsAnalytic m V2' (Q μ) :=
      hB2a.2.2.2.2.2.2.2.2.2.2.1 m W_tgt V2' (Q μ) hV2'o hV2'c (Set.inter_subset_left.trans hW_inv_sub_tgt) hQ_an
    have hEqV2' : f1ZEqOn V2' (k μ A) (Q μ) := fun d q hq =>
      ((hK1'_cancel μ hμ1 W_r V2' hWro hWrc hWrSub hV2'o hV2'c Set.inter_subset_left (fun _ h => h.2) hMapB m _ hKA_an d q hq).symm.trans
        (hK1_eq d q hq)).trans
        (hK1'_cancel μ hμ1 W_r V2' hWro hWrc hWrSub hV2'o hV2'c Set.inter_subset_left (fun _ h => h.2) hMapB m _ hQ_V2' d q hq)
    have hWr_sub_inv : W_r ⊆ U_src ∩ phiInv μ ⁻¹' U_tgt := fun z hz =>
      ⟨hVsSub (hUrev1_sub_Vs (hWrSub hz)), hVtSub (hW_tgt_sub_Vt (hMap_Urev1_Wtgt μ hμ1 (hWrSub hz)))⟩
    have hKinv_eq := ((hProps μ (hΩ''sub (hΩaSub (hΩ₁sub hμ1)))).2.2.2.2.2.2.2.1 V2' W_r
      hV2'o hV2'c (Set.inter_subset_left.trans (hW_inv_sub_tgt.trans (hW_tgt_sub_Vt.trans hVtSub)))
      hWro hWrc hWr_sub_inv hMapB).1 _ _ hEqV2'
    have hKinv_cancel := (hProps μ (hΩ''sub (hΩaSub (hΩ₁sub hμ1)))).2.2.2.2.2.2.2.2.1 W_r hWro hWrc hWr_sub_inv m A hA_an
    exact fun d z hz => (hKinv_cancel d z hz).symm.trans (hKinv_eq d z hz)

theorem S_h_4c2d_lorentz_family_subchart_quant_v1_v1
    (hS0 : T_h_4c2d_lorentz_family_schwarz_and_prod_v1)
    (hH4a : T_h_4a_sheaf_contact_quant_v1)
    (hH2f : T_h_2_contact_factor_v1)
    (hB2a : T_h_4b2a_linear_and_sheaf_mod_v1)
    (hF1 : T_f_1_local_model_v1) :
    T_h_4c2d_lorentz_family_subchart_quant_v1 := by
  intro E _ _ _ Ω_big U_src U_tgt phi phiInv k kInv
    hΩo hUSrco hUSrcc hUSrcSec hUTgto hUTgtc hUTgtSec hPhiAn hPhiInvAn hProps hCoordY
  refine ⟨?_, ?_⟩
  · -- Forward `k` on arbitrary open `Ω'' ⊆ Ω_big`
    intro Ω'' V_src V_tgt m P hΩ''o hΩ''sub hVso hVsc hVsSub hVto hVtc hVtSub hMap hP
    refine hS0.2.2.2.2 m Ω'' V_tgt (fun μ => k μ (P μ)) hΩ''o hVto hVtc (fun μ hμ => ?_) (fun μ₁ hμ₁ q₁ hq₁ => ?_)
    · have hPμ : f1ZIsAnalytic m V_src (P μ) :=
        ⟨hP.1.2.2.2.1 μ hμ, hP.1.2.1, hP.1.2.2.1,
         fun r => ⟨fun q hq => ((hP.1.2.2.2.2 r).1 (μ, q) ⟨hμ, hq⟩).comp (analyticAt_const.prod analyticAt_id),
           (hP.1.2.2.2.2 r).2 μ hμ⟩,
         fun K hK hKU => let ⟨M, A, _, _, hG⟩ := hP.2 {μ} K isCompact_singleton (Set.singleton_subset_iff.mpr hμ) hK hKU
           ⟨M, A, hG μ rfl⟩⟩
      exact (((hProps μ (hΩ''sub hμ)).2.2.2.2.2.2.1 V_src V_tgt hVso hVsc hVsSub hVto hVtc hVtSub
        (hMap μ hμ)).2.2.2.2.1 m (P μ) hPμ).1.1
    · obtain ⟨Ω₁, _, W_inv, _, hΩ₁o, hμ₁1, hΩ₁sub, _, _, _, hWinvo, hWinvc, hq1W, hWsub, _, _, _, _, hFwd, _⟩ :=
        s33b2a1a_local_upgrade hS0 hH4a hH2f hB2a hF1 hΩ''o hΩ''sub hUSrco hUSrcc hUSrcSec hUTgto hUTgtc hUTgtSec
          hVso hVsc hVsSub hVto hVtc hVtSub hPhiAn hPhiInvAn hProps hCoordY μ₁ hμ₁ q₁ hq₁ (hMap μ₁ hμ₁ hq₁)
      exact ⟨Ω₁, W_inv, hΩ₁o, hμ₁1, hΩ₁sub, hWinvo, hWinvc, hq1W, hWsub, hFwd m P hP⟩
  · -- Inverse `kInv` on arbitrary open `Ω'' ⊆ Ω_big`
    intro Ω'' V_tgt V_rev m Q hΩ''o hΩ''sub hVto hVtc hVtSub hVro hVrc hVrSub hMapInv hQ
    refine hS0.2.2.2.2 m Ω'' V_rev (fun μ => kInv μ (Q μ)) hΩ''o hVro hVrc (fun μ hμ => ?_) (fun μ₁ hμ₁ z₁ hz₁ => ?_)
    · have hQμ : f1ZIsAnalytic m V_tgt (Q μ) :=
        ⟨hQ.1.2.2.2.1 μ hμ, hQ.1.2.1, hQ.1.2.2.1,
         fun r => ⟨fun q hq => ((hQ.1.2.2.2.2 r).1 (μ, q) ⟨hμ, hq⟩).comp (analyticAt_const.prod analyticAt_id),
           (hQ.1.2.2.2.2 r).2 μ hμ⟩,
         fun K hK hKU => let ⟨M, A, _, _, hG⟩ := hQ.2 {μ} K isCompact_singleton (Set.singleton_subset_iff.mpr hμ) hK hKU
           ⟨M, A, hG μ rfl⟩⟩
      have hVr_sub_inv : V_rev ⊆ U_src ∩ phiInv μ ⁻¹' U_tgt := fun z hz => ⟨hVrSub hz, hVtSub (hMapInv μ hμ hz)⟩
      exact (((hProps μ (hΩ''sub hμ)).2.2.2.2.2.2.2.1 V_tgt V_rev hVto hVtc hVtSub hVro hVrc hVr_sub_inv
        (hMapInv μ hμ)).2.2.2.2.1 m (Q μ) hQμ).1.1
    · let q₁ := phiInv μ₁ z₁
      have hq₁Vt : q₁ ∈ V_tgt := hMapInv μ₁ hμ₁ hz₁
      have hphi_q₁ : phi μ₁ q₁ = z₁ := (hProps μ₁ (hΩ''sub hμ₁)).2.2.1 z₁ (hVrSub hz₁)
      obtain ⟨_, Ω_d, _, W_r, _, _, hΩ₁sub, hΩdo, hμ1d, hΩdSub, _, _, _, _, hWro, hWrc, hz1W, hWsub, _, hRev⟩ :=
        s33b2a1a_local_upgrade hS0 hH4a hH2f hB2a hF1 hΩ''o hΩ''sub hUSrco hUSrcc hUSrcSec hUTgto hUTgtc hUTgtSec
          hVro hVrc hVrSub hVto hVtc hVtSub hPhiAn hPhiInvAn hProps hCoordY μ₁ hμ₁ q₁ hq₁Vt (by rwa [hphi_q₁])
      rw [hphi_q₁] at hz1W
      exact ⟨Ω_d, W_r, hΩdo, hμ1d, hΩdSub.trans hΩ₁sub, hWro, hWrc, hz1W, hWsub, hRev m Q hQ⟩

end ProjectiveTwistorEinsteinGerms.Cards

end
