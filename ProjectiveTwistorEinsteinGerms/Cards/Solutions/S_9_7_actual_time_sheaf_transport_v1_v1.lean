module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_actual_time_sheaf_transport_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_actual_endpoint_sheaf_transport_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_f_4_oriented_operator_time_change_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_f_6_tube_transport_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_f_1_local_model_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open Set Filter
open scoped Topology BigOperators

private lemma h4s_family_congr {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {m : ℤ} {Ω : Set E} {U : Set F1PhasePt} {F G : E → F1ZSym}
    (hF : f4FamilyIsAnalytic m Ω U F) (hEq : ∀ μ ∈ Ω, f1ZEqOn U (F μ) (G μ)) :
    f4FamilyIsAnalytic m Ω U G :=
  ⟨⟨hF.1.1, hF.1.2.1, hF.1.2.2.1,
    fun μ hμ d hd q hq => (hEq μ hμ d q hq).symm.trans (hF.1.2.2.2.1 μ hμ d hd q hq),
    fun r => ⟨fun p hp => ((hF.1.2.2.2.2 r).1 p hp).congr
        (Filter.eventuallyEq_iff_exists_mem.mpr ⟨Ω ×ˢ U, (hF.1.1.prod hF.1.2.1).mem_nhds hp,
          fun z hz => hEq z.1 hz.1 (m - r) z.2 hz.2⟩),
      fun μ hμ q hq c hc => by
        simp only [f1ZPiece]
        rw [← hEq μ hμ (m - r) (q.1, c • q.2) (hF.1.2.2.1 q hq c hc), ← hEq μ hμ (m - r) q hq]
        exact (hF.1.2.2.2.2 r).2 μ hμ q hq c hc⟩⟩,
   fun S K hS hSsub hK hKsub => by
     obtain ⟨M, A, hM, hA, hG⟩ := hF.2 S K hS hSsub hK hKsub
     exact ⟨M, A, hM, hA, fun μ hμ => ⟨(hG μ hμ).1, (hG μ hμ).2.1, fun r q hq => by
       simpa only [f1ToDrop, ← hEq μ (hSsub hμ) (m - r) q (hKsub hq)] using (hG μ hμ).2.2 r q hq⟩⟩⟩

private lemma h4s_family_pointwise {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {m : ℤ} {Ω : Set E} {U : Set F1PhasePt} {P : E → F1ZSym}
    (hP : f4FamilyIsAnalytic m Ω U P) {μ : E} (hμ : μ ∈ Ω) : f1ZIsAnalytic m U (P μ) :=
  ⟨hP.1.2.2.2.1 μ hμ, hP.1.2.1, hP.1.2.2.1,
   fun r => ⟨fun q hq => AnalyticAt.comp (f := fun w : F1PhasePt => (μ, w))
       ((hP.1.2.2.2.2 r).1 (μ, q) ⟨hμ, hq⟩) (analyticAt_const.prod analyticAt_id),
     (hP.1.2.2.2.2 r).2 μ hμ⟩,
   fun K hK hKU => by
     obtain ⟨M, A, hM, hA, hG⟩ := hP.2 {μ} K isCompact_singleton (Set.singleton_subset_iff.mpr hμ) hK hKU
     exact ⟨M, A, hM, hA, (hG μ rfl).2.2⟩⟩

private theorem reindex_family {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] {Ω : Set E} {D : Set F} {U : Set F1PhasePt}
    {g : F → E} {P : E → F1ZSym} {m : ℤ}
    (hD : IsOpen D) (hMap : MapsTo g D Ω) (hg : AnalyticOnNhd ℂ g D)
    (hP : f4FamilyIsAnalytic m Ω U P) :
    f4FamilyIsAnalytic m D U (fun x => P (g x)) := by
  refine ⟨⟨hD, hP.1.2.1, hP.1.2.2.1, fun x hx => hP.1.2.2.2.1 _ (hMap hx), ?_⟩, ?_⟩
  · intro r
    refine ⟨?_, fun x hx => (hP.1.2.2.2.2 r).2 _ (hMap hx)⟩
    intro x hx
    exact AnalyticAt.comp (f := fun y : F × F1PhasePt => (g y.1, y.2))
      ((hP.1.2.2.2.2 r).1 (g x.1, x.2) ⟨hMap hx.1, hx.2⟩)
      ((AnalyticAt.comp (f := Prod.fst) (g := g) (hg _ hx.1) analyticAt_fst).prod analyticAt_snd)
  · intro S K hS hSD hK hKU
    obtain ⟨M,A,hM,hA,hG⟩ := hP.2 (g '' S) K (hS.image_of_continuousOn (hg.continuousOn.mono hSD))
      (fun _ ⟨x,hx,hxg⟩ => hxg ▸ hMap (hSD hx)) hK hKU
    exact ⟨M,A,hM,hA,fun x hx => hG _ (mem_image_of_mem g hx)⟩

private theorem smul_family {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {Ω : Set E} {U : Set F1PhasePt} {P : E → F1ZSym} {m : ℤ} (c : ℂ)
    (hP : f4FamilyIsAnalytic m Ω U P) :
    f4FamilyIsAnalytic m Ω U (fun x => f1ZSmul c (P x)) := by
  refine ⟨⟨hP.1.1,hP.1.2.1,hP.1.2.2.1,?_,?_⟩,?_⟩
  · intro x hx d hd q hq
    simp [f1ZSmul,hP.1.2.2.2.1 x hx d hd q hq]
  · intro r
    refine ⟨analyticOnNhd_const.mul (hP.1.2.2.2.2 r).1,?_⟩
    intro x hx q hq d hd
    have he := (hP.1.2.2.2.2 r).2 x hx q hq d hd
    simp only [f1ZPiece,f1ZSmul] at he ⊢
    rw [he]
    ring
  · intro S K hS hSD hK hKU
    obtain ⟨M,A,hM,hA,hG⟩ := hP.2 S K hS hSD hK hKU
    have hMc : 0 ≤ ‖c‖ * M := mul_nonneg (norm_nonneg _) hM
    refine ⟨‖c‖ * M,A,hMc,hA,fun x hx => ⟨hMc,hA,?_⟩⟩
    intro r q hq
    simp only [f1ToDrop,f1ZSmul,norm_mul]
    simpa only [f1ToDrop, mul_assoc] using
      (mul_le_mul_of_nonneg_left ((hG x hx).2.2 r q hq) (norm_nonneg c))

private theorem mul_time_analytic {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (a : ℂ) (x : ℂ × E × F1PhasePt) :
    AnalyticAt ℂ (fun y : ℂ × E × F1PhasePt => (y.1 * a, y.2)) x :=
  (analyticAt_fst.mul analyticAt_const).prod analyticAt_snd

private theorem poisson_smul {H F : F1PhasePt → ℂ} {q : F1PhasePt}
    (hH : AnalyticAt ℂ H q) (a : ℂ) :
    f1Poisson (fun w => a * H w) F q = f1Poisson H F q * a := by
  have hD : fderiv ℂ (fun w => a * H w) q = a • fderiv ℂ H q :=
    fderiv_const_mul hH.differentiableAt a
  simp only [f1Poisson, f1DY, f1DP, hD, _root_.smul_apply, smul_eq_mul,
    Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  ring

private theorem flow_time_mul {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {D : Set ℂ} {Ω : Set E} {U_src U_big : Set F1PhasePt}
    {H : ℂ → E → F1PhasePt → ℂ} {Φ Ψ : ℂ → E → F1PhasePt → F1PhasePt}
    (hFlow : f4IsClassicalTubeFlow D Ω U_src ∅ U_big H Φ Ψ) (a : ℂ) :
    f4IsClassicalTubeFlow {s : ℂ | s * a ∈ D} Ω U_src ∅ U_big
      (fun s μ q => a * H (s * a) μ q) (fun s => Φ (s * a)) (fun s => Ψ (s * a)) := by
  rcases hFlow with ⟨hTime,hΩ,hOs,hCs,hOt,hCt,hOb,hCb,hTb,hH,hHom,hΦ,hΨ,hLeft,hRight,hZero,hZeror,
    hScale,hScaler,hODE⟩
  have hTime' : f4IsStarTimeDom {s : ℂ | s * a ∈ D} := by
    refine ⟨hTime.1.preimage (continuous_id.mul continuous_const), ?_, ?_⟩
    · simpa using hTime.2.1
    · intro s hs σ hσ
      change ((σ : ℂ) * s) * a ∈ D
      rw [mul_assoc]
      exact hTime.2.2 _ hs σ hσ
  refine ⟨hTime',hΩ,hOs,hCs,hOt,hCt,hOb,hCb,hTb,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro x hx
    exact analyticAt_const.mul (AnalyticAt.comp (f := fun y : ℂ × E × F1PhasePt => (y.1 * a, y.2))
      (hH _ hx) (mul_time_analytic a x))
  · intro s hs μ hμ q hq c hc
    have he := hHom (s * a) hs μ hμ q hq c hc
    change a * H (s * a) μ (q.1, c • q.2) = c ^ (1 : ℤ) * (a * H (s * a) μ q)
    simp only [he, mul_left_comm]
  · intro x hx
    exact AnalyticAt.comp (f := fun y : ℂ × E × F1PhasePt => (y.1 * a, y.2))
      (hΦ _ hx) (mul_time_analytic a x)
  · intro x hx
    exact AnalyticAt.comp (f := fun y : ℂ × E × F1PhasePt => (y.1 * a, y.2))
      (hΨ _ hx) (mul_time_analytic a x)
  · exact fun s hs => hLeft (s * a) hs
  · exact fun s hs => hRight (s * a) hs
  · simpa only [zero_mul] using hZero
  · simpa only [zero_mul] using hZeror
  · exact fun s hs => hScale (s * a) hs
  · exact fun s hs => hScaler (s * a) hs
  · intro s hs μ hμ q hq i
    have hHa : AnalyticAt ℂ (H (s * a) μ) q :=
      AnalyticAt.comp (f := fun w : F1PhasePt => (s * a, μ, w)) (hH _ ⟨hs,hμ,hq⟩)
        (analyticAt_const.prod (analyticAt_const.prod analyticAt_id))
    have hs' : HasDerivAt (fun u : ℂ => u * a) a s := by
      simpa using (hasDerivAt_id s).mul_const a
    obtain ⟨hy,hp⟩ := hODE (s * a) hs μ hμ q hq i
    constructor
    · rw [poisson_smul hHa a]
      exact hy.comp s hs'
    · rw [poisson_smul hHa a]
      exact hp.comp s hs'

private theorem restrict_source {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {D : Set ℂ} {Ω : Set E} {U_src U_big V : Set F1PhasePt}
    {H : ℂ → E → F1PhasePt → ℂ} {Φ Ψ : ℂ → E → F1PhasePt → F1PhasePt}
    (hFlow : f4IsClassicalTubeFlow D Ω U_src ∅ U_big H Φ Ψ)
    (hV : IsOpen V) (hVc : f1IsConic V) (hVs : V ⊆ U_src) :
    f4IsClassicalTubeFlow D Ω V ∅ U_big H Φ Ψ := by
  rcases hFlow with ⟨h1,h2,_,_,h5,h6,h7,h8,h9,h10,h11,h12,h13,_,h15,h16,h17,h18,h19,h20⟩
  exact ⟨h1,h2,hV,hVc,h5,h6,h7,h8,h9,h10,h11,h12,h13.mono (prod_mono Subset.rfl
    (prod_mono Subset.rfl hVs)),fun _ _ _ _ _ h => h.elim,
    fun t ht μ hμ z hz => h15 t ht μ hμ z (hVs hz),h16,fun μ hμ z hz => h17 μ hμ z (hVs hz),
    h18,fun t ht μ hμ z hz => h19 t ht μ hμ z (hVs hz),h20⟩

private theorem endpoint_clock_identity (hClock : T_f_4_oriented_operator_time_change_v1)
    (B : ℂ → F1ZSym) (Φ Ψ : ℂ → F1PhasePt → F1PhasePt) (a : ℂ) (m : ℤ) (P : F1ZSym) :
    f4NormalTransportZ (fun s => f1ZSmul a (B (s * a))) (fun s => Φ (s * a))
      (fun s => Ψ (s * a)) m P 1 = f4NormalTransportZ B Φ Ψ m P a := by
  have h := (hClock.2 (Fin 2) (fun _ _ => true) (fun _ _ => id) (fun _ _ _ _ => rfl)
    (fun _ _ => B) (fun _ _ => Φ) (fun _ _ => Ψ) a).1 0 1 1 m P
  simpa [f4OrientedOverlapMap] using h

set_option maxHeartbeats 1000000 in
theorem S_9_7_actual_time_sheaf_transport_v1_v1
    (hEnd : T_9_7_actual_endpoint_sheaf_transport_v1)
    (hClock : T_f_4_oriented_operator_time_change_v1)
    (hF6 : T_f_6_tube_transport_v1)
    (hF1 : T_f_1_local_model_v1) :
    T_9_7_actual_time_sheaf_transport_v1 := by
  intro E _ _ _ D Ω Src Big H Φ Ψ B hFlow hLeft hB hBH hSkew
  have hCommF := hF1.2.1
  rcases hF1 with ⟨_,_,_,_,_,_,_,_,_,_,_,hAlg⟩
  rcases hAlg with ⟨hProd,_,_,_,_,_,_,_,_,_,_,_,_,hAdj⟩
  classical
  let Q : ℂ → E → ℤ → F1ZSym → F1ZSym := fun a μ m P =>
    f4NormalTransportZ (fun s => B s μ) (fun s => Φ s μ) (fun s => Ψ s μ) m P a
  have hExists : ∀ a ∈ D, ∃ k : E → F1ZSym → F1ZSym,
      (∀ μ ∈ Ω, f1IsSheafLocalOpMap Src Big (k μ) (Φ a μ)) ∧
      (∀ μ ∈ Ω, ∀ V W : Set F1PhasePt, ∀ m P,
        IsOpen V → f1IsConic V → V ⊆ Src → W ⊆ Big → MapsTo (Φ a μ) W V →
        f1ZIsAnalytic m V P → f1ZEqOn W (k μ P) (Q a μ m P)) := by
    intro a ha
    let Da := {s : ℂ | s * a ∈ D}
    let Bt := fun s μ => f1ZSmul a (B (s * a) μ)
    let Ht := fun s μ q => a * H (s * a) μ q
    let Φt := fun s => Φ (s * a)
    let Ψt := fun s => Ψ (s * a)
    have hT : f4IsClassicalTubeFlow Da Ω Src ∅ Big Ht Φt Ψt := flow_time_mul hFlow a
    have hOne : (1 : ℂ) ∈ Da := by simpa [Da] using ha
    let g := fun x : ℂ × E => (x.1 * a, x.2)
    have hg : AnalyticOnNhd ℂ g (Da ×ˢ Ω) := fun _ _ =>
      (analyticAt_fst.mul analyticAt_const).prod analyticAt_snd
    have hMapg : MapsTo g (Da ×ˢ Ω) (D ×ˢ Ω) := fun _ hx => ⟨hx.1,hx.2⟩
    have hBt : f4FamilyIsAnalytic 1 (Da ×ˢ Ω) Big (fun x : ℂ × E => Bt x.1 x.2) :=
      smul_family a (reindex_family (hT.1.1.prod hT.2.1) hMapg hg hB)
    have hHt : ∀ s ∈ Da, ∀ μ ∈ Ω, ∀ q ∈ Big, f1Principal 1 (Bt s μ) q = Ht s μ q := by
      intro s hs μ hμ q hq
      exact congrArg (fun x : ℂ => a * x) (hBH (s * a) hs μ hμ q hq)
    have hSkewt : ∀ s ∈ Da, ∀ μ ∈ Ω,
        f1ZEqOn Big (f1ZAdjoint 1 (Bt s μ)) (f1ZSmul (-1) (Bt s μ)) := by
      intro s hs μ hμ d q hq
      have hP := h4s_family_pointwise hB (show (s * a, μ) ∈ D ×ˢ Ω from ⟨hs,hμ⟩)
      have hEq := hAdj 1 Big hP.2.1 hP.2.2.1 a (B (s * a) μ) (fun r => (hP.2.2.2.1 r).1)
      unfold Bt
      rw [hEq d q hq]
      unfold f1ZSmul
      rw [hSkew (s * a) hs μ hμ d q hq]
      simp [f1ZSmul, mul_comm]
    obtain ⟨k,hk,hRep,_⟩ := hEnd E Da Ω Src Big Ht Φt Ψt Bt hOne hT
      (fun s hs => hLeft (s * a) hs) hBt hHt hSkewt
    refine ⟨k,fun μ hμ => by simpa [Φt] using hk μ hμ,?_⟩
    intro μ hμ V W m P hV hVc hVs hW hMap hP
    have hEq := hRep μ hμ V W m P hV hVc hVs hW (by simpa [Φt] using hMap) hP
    have hRaw := endpoint_clock_identity hClock (fun s => B s μ) (fun s => Φ s μ) (fun s => Ψ s μ) a m P
    change f4NormalTransportZ (fun τ => Bt τ μ) (fun τ => Φt τ μ) (fun τ => Ψt τ μ) m P 1 =
      Q a μ m P at hRaw
    exact fun d q hq => (hEq d q hq).trans (congrArg (fun S : F1ZSym => S d q.1 q.2) hRaw)
  let L := fun a => if ha : a ∈ D then Classical.choose (hExists a ha) else fun _ _ => f1ZZero
  have hL a (ha : a ∈ D) :
      (∀ μ ∈ Ω, f1IsSheafLocalOpMap Src Big (L a μ) (Φ a μ)) ∧
      (∀ μ ∈ Ω, ∀ V W : Set F1PhasePt, ∀ m P,
        IsOpen V → f1IsConic V → V ⊆ Src → W ⊆ Big → MapsTo (Φ a μ) W V →
        f1ZIsAnalytic m V P → f1ZEqOn W (L a μ P) (Q a μ m P)) := by
    simpa only [L, ha, dite_true] using Classical.choose_spec (hExists a ha)
  have hF6V (V : Set F1PhasePt) (hV : IsOpen V) (hVc : f1IsConic V) (hVs : V ⊆ Src) :=
    hF6.2.2.2.1 E D Ω V Big H Φ Ψ B (restrict_source hFlow hV hVc hVs)
      (fun t ht μ hμ q hq hqV => hLeft t ht μ hμ q hq (hVs hqV)) hB hBH
  refine ⟨L,fun a ha => (hL a ha).1,fun a ha => (hL a ha).2,?_,?_⟩
  · intro F _ _ Ω' t g V W m P hΩ' ht hg htg hV hVc hVs hW hWc hWb hMap hP
    have hFam := (hF6V V hV hVc hVs).1 F m Ω' t g W P hΩ' ht hg htg hW hWc hWb hMap hP
    exact h4s_family_congr hFam fun x hx d q hq =>
      ((hL (t x) (htg x hx).1).2 (g x) (htg x hx).2 V W m (P (g x))
        hV hVc hVs hWb (hMap x hx) (h4s_family_pointwise hP (htg x hx).2) d q hq).symm
  · intro a ha μ hμ V m P hV hVc hVs hP q hq hqV d
    have hflow' := hFlow
    rcases hflow' with ⟨_,_,_,_,_,_,_,_,_,_,_,hAn,_,_,_,_,_,hScale,_,_⟩
    have hCont : ContinuousOn (Φ a μ) Big := fun z hz =>
      (AnalyticAt.comp (f := fun z' : F1PhasePt => (a, μ, z')) (hAn (a, μ, z) ⟨ha,hμ,hz⟩)
        (analyticAt_const.prod (analyticAt_const.prod analyticAt_id))).continuousAt.continuousWithinAt
    let W := Big ∩ (Φ a μ) ⁻¹' V
    have hW : IsOpen W := hCont.isOpen_inter_preimage hB.1.2.1 hV
    have hWb : W ⊆ Big := inter_subset_left
    have hMaps : MapsTo (Φ a μ) W V := fun _ hw => hw.2
    have hWc : f1IsConic W := by
      intro z hz c hc
      refine ⟨hB.1.2.2.1 _ hz.1 c hc,?_⟩
      change Φ a μ (z.1, c • z.2) ∈ V
      have hS := hScale a ha μ hμ z hz.1 c hc
      rw [hS]
      exact hVc _ hz.2 c hc
    have hqW : q ∈ W := ⟨hq,hqV⟩
    have hEqW := (hL a ha).2 μ hμ V W m P hV hVc hVs hWb hMaps hP
    have hTime : AnalyticAt ℂ (fun s : ℂ => Φ s μ q) a :=
      AnalyticAt.comp (f := fun s : ℂ => (s, μ, q)) (hAn (a, μ, q) ⟨ha,hμ,hq⟩)
        (analyticAt_id.prod analyticAt_const)
    have hNearD : ∀ᶠ s in 𝓝 a, s ∈ D := hFlow.1.1.mem_nhds ha
    have hNearV : ∀ᶠ s in 𝓝 a, Φ s μ q ∈ V :=
      hTime.continuousAt.eventually (hV.mem_nhds hqV)
    have hNear := hNearD.and hNearV
    have hLocal : (fun τ => L τ μ P d q.1 q.2) =ᶠ[𝓝 a] fun τ => Q τ μ m P d q.1 q.2 :=
      hNear.mono fun τ hτ => ((hL τ hτ.1).2 μ hμ V {q} m P hV hVc hVs
        (Set.singleton_subset_iff.mpr hq) (fun w hw => (Set.mem_singleton_iff.mp hw).symm ▸ hτ.2)
        hP d q rfl)
    by_cases hd : d ≤ m
    · have hDer := (hF6V V hV hVc hVs).2.2 a μ q ha hμ hq hqV
      have hqDer := hDer.2.2.2.2.2.2 m P hP d hd
      have hC : f1ZEqOn W (f1ZComm 1 m (B a μ) (L a μ P))
          (f1ZComm 1 m (B a μ) (Q a μ m P)) := by
        have h₁ := hProd W hW 1 m (B a μ) (B a μ) (L a μ P) (Q a μ m P) (fun _ _ _ => rfl) hEqW
        have h₂ := hProd W hW m 1 (L a μ P) (Q a μ m P) (B a μ) (B a μ) hEqW (fun _ _ _ => rfl)
        intro e z hz
        simp only [f1ZComm, f1ZSub, h₁ e z hz, h₂ e z hz]
      rw [hC d q hqW]
      exact hqDer.congr_of_eventuallyEq hLocal
    · have hB₀ := h4s_family_pointwise hB (show (a, μ) ∈ D ×ˢ Ω from ⟨ha,hμ⟩)
      have hB₁ : f1ZIsAnalytic 1 W (B a μ) := by
        refine ⟨fun k hk z hz => hB₀.1 k hk z hz.1, hW,hWc,?_ ,?_⟩
        · intro r
          exact ⟨(hB₀.2.2.2.1 r).1.mono hWb,fun x hx c hc => (hB₀.2.2.2.1 r).2 x hx.1 c hc⟩
        · exact fun K hK hKW => hB₀.2.2.2.2 K hK (hKW.trans hWb)
      have hLM := ((hL a ha).1 μ hμ V W hV hVc hVs hW hWc hWb hMaps).2.2.2.2.1 m P hP
      have hZero := (hCommF W 1 1 m m (B a μ) (L a μ P) le_rfl le_rfl hB₁ hLM.1).2.2.1
        d (by omega) q hqW
      rw [hZero]
      refine (hasDerivAt_const a (0 : ℂ)).congr_of_eventuallyEq ?_
      apply hLocal.mono
      intro τ hτ
      rw [hτ]
      simp [Q,f4NormalTransportZ,f1OfDrop,hd]

end ProjectiveTwistorEinsteinGerms.Cards

end
