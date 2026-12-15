module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_3_actual_clock_inverse_v1_point_v4
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_3_given_quantized_edge_family_marked_ray_v1_point_v4
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_3_given_actual_central_operator_inverse_v1_point_v4

import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import ProjectiveTwistorEinsteinGerms.Analysis.DirectionalDerivatives

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

section TransportCentralInverse
open Set
private def T_h_3_transport_given_central_operator_inverse_v1 : Prop :=
  ∀ {ι : Type} {O : IndependentOperatorTuple ι} {x : MPt} {β : P1P1Chart} {u : H3ModQ} {i j : ι}
    (G : H4CentralLabelledSkyGraphV1 O x β.1 β.2 u i)
    (H : H4CentralLabelledSkyGraphV1 O x β.1 β.2 u j)
    (R r : ℝ) (U V : Set F1PhasePt)
    (F : H3ActualChartClockV1 G R U) (J : H3ActualChartClockV1 H R V)
    (S T N E : Set F1PhasePt) (φ φInv : F1ZSym → F1ZSym) (P Q : F1PhasePt → F1PhasePt),
    let p₀ := h4ReferenceSkyPhaseV1 0 1
    let Φi := h4ContractionPhaseV1 G.contracted 1
    let Ψi := h4ContractionPhaseV1 G.contracted (-1)
    let Φj := h4ContractionPhaseV1 H.contracted 1
    let Ψj := h4ContractionPhaseV1 H.contracted (-1)
    let ψ := fun t μ => F.L t μ ∘ φ ∘ J.K t μ
    let ψInv := fun t μ => J.L t μ ∘ φInv ∘ F.K t μ
    0 < r → r < R →
    IsOpen S → f1IsConic S → p₀ ∈ S → IsOpen T → f1IsConic T → p₀ ∈ T →
    ContinuousOn P T → ContinuousOn Q S →
    (∀ p ∈ T, ∀ c : ℂ, c ≠ 0 → P (p.1,c • p.2) = ((P p).1,c • (P p).2)) →
    (∀ p ∈ S, ∀ c : ℂ, c ≠ 0 → Q (p.1,c • p.2) = ((Q p).1,c • (Q p).2)) →
    (∃ t ≠ 0, P p₀ = h4ReferenceSkyPhaseV1 0 t) →
    (∃ t ≠ 0, Q p₀ = h4ReferenceSkyPhaseV1 0 t) →
    f1IsSheafLocalOpMap S T φ P → f1IsSheafLocalOpMap T S φInv Q →
    (∀ A, IsOpen A → f1IsConic A → A ⊆ S → ∀ m Aop, f1ZIsAnalytic m A Aop →
      f1ZEqOn A (φInv (φ Aop)) Aop) →
    IsOpen N → f1IsConic N → p₀ ∈ N → N ⊆ J.Inv → N ⊆ S →
    IsOpen E → f1IsConic E → p₀ ∈ E →
    ∃ (Ω : Set MPt) (W N₀ : Set F1PhasePt),
      IsOpen Ω ∧ (0 : MPt) ∈ Ω ∧
      IsOpen W ∧ f1IsConic W ∧ p₀ ∈ W ∧ W ⊆ E ∧ W ⊆ F.Inv ∧
      IsOpen N₀ ∧ f1IsConic N₀ ∧ p₀ ∈ N₀ ∧ N₀ ⊆ N ∧
      ∀ t ∈ Metric.ball (0 : ℂ) r, ∀ μ ∈ Ω,
        f1IsLocalOpMap N W (ψ t μ) (fun f p => f (Ψj t μ (P (Φi t μ p)))) ∧
        f1IsLocalOpMap W N₀ (ψInv t μ) (fun f p => f (Ψi t μ (Q (Φj t μ p)))) ∧
        ∀ m Aop, f1ZIsAnalytic m N Aop → f1ZEqOn N₀ (ψInv t μ (ψ t μ Aop)) Aop
open Set Filter Metric ProjectiveTwistorEinsteinGerms.DirectionalDerivatives
open scoped Topology Matrix

private theorem local_compose {S M T : Set F1PhasePt} {Φ Ψ : F1PhasePt → F1PhasePt}
    {f g : F1ZSym → F1ZSym} (hMap : MapsTo Ψ T M)
    (hf : f1IsLocalOpMap S M f (fun a q => a (Φ q)))
    (hg : f1IsLocalOpMap M T g (fun a q => a (Ψ q))) :
    f1IsLocalOpMap S T (g ∘ f) (fun a q => a (Φ (Ψ q))) := by
  refine ⟨fun P Q hPQ => hg.1 _ _ (hf.1 P Q hPQ),
    fun d q hq => (hg.1 _ _ hf.2.1 d q hq).trans (hg.2.1 d q hq),
    fun P Q d q hq => (hg.1 _ _ (hf.2.2.1 P Q) d q hq).trans (hg.2.2.1 _ _ d q hq),
    fun c P d q hq => (hg.1 _ _ (hf.2.2.2.1 c P) d q hq).trans (hg.2.2.2.1 c _ d q hq),
    fun m P hP => ⟨(hg.2.2.2.2.1 m _ (hf.2.2.2.2.1 m P hP).1).1, fun q hq =>
      ((hg.2.2.2.2.1 m _ (hf.2.2.2.2.1 m P hP).1).2 q hq).trans
        ((hf.2.2.2.2.1 m P hP).2 (Ψ q) (hMap hq))⟩,
    fun m n P Q hP hQ d q hq =>
      (hg.1 _ _ (hf.2.2.2.2.2.1 m n P Q hP hQ) d q hq).trans
        (hg.2.2.2.2.2.1 m n _ _ (hf.2.2.2.2.1 m P hP).1 (hf.2.2.2.2.1 n Q hQ).1 d q hq),
    fun m P hP d q hq =>
      (hg.1 _ _ (hf.2.2.2.2.2.2 m P hP) d q hq).trans
        (hg.2.2.2.2.2.2 m _ (hf.2.2.2.2.1 m P hP).1 d q hq)⟩

private theorem restrict_analytic_symbol {m : ℤ} {X Y : Set F1PhasePt} {P : F1ZSym}
    (hY : IsOpen Y) (hYc : f1IsConic Y) (hYX : Y ⊆ X)
    (hP : f1ZIsAnalytic m X P) : f1ZIsAnalytic m Y P := by
  refine ⟨fun d hd p hp => hP.1 d hd p (hYX hp),hY,hYc,?_,?_⟩
  · intro r
    exact ⟨(hP.2.2.2.1 r).1.mono hYX,fun p hp c hc => (hP.2.2.2.1 r).2 p (hYX hp) c hc⟩
  · exact fun K hK hKY => hP.2.2.2.2 K hK (hKY.trans hYX)

section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

private theorem phase_scale (f : ℂ × E × H3ModQ → ℂ) (s a : ℂ) (μ : E)
    (pt : F1PhasePt) (c : ℂ) :
    h4ContractionPhaseV1 f s a μ (pt.1, c • pt.2) =
      ((h4ContractionPhaseV1 f s a μ pt).1, c • (h4ContractionPhaseV1 f s a μ pt).2) := by
  apply Prod.ext
  · rfl
  · ext i
    fin_cases i <;> simp [h4ContractionPhaseV1, h3BaseQ, Pi.smul_apply, smul_eq_mul] <;> ring

private theorem graph_axis_line {F : ℂ × E × H3ModQ → ℂ} {x : ℂ × E × H3ModQ}
    (h : AnalyticAt ℂ F x) (i : Fin 2) :
    HasDerivAt (fun t : ℂ => F (x.1, x.2.1, x.2.2 + t • Pi.single i 1))
      (h4ContractionAngularV1 F i x) 0 := by
  have hline : HasDerivAt (fun t : ℂ => (x.1, x.2.1, x.2.2 + t • Pi.single i 1))
      (0, 0, Pi.single i 1) 0 := by
    have hd := (hasDerivAt_affine_line x.2.2 (Pi.single i (1 : ℂ))).hasFDerivAt
    have he := (hasFDerivAt_const x.1 (0 : ℂ)).prodMk
      ((hasFDerivAt_const x.2.1 (0 : ℂ)).prodMk hd)
    simpa only [ContinuousLinearMap.prod_apply, zero_apply,
      ContinuousLinearMap.toSpanSingleton_apply, one_smul] using he.hasDerivAt
  exact h.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 hline (by simp)

private theorem phase_fixed_core {f : ℂ × E × H3ModQ → ℂ} {a : ℂ} {μ : E}
    {V : Set H3ModQ} {pt : F1PhasePt} (s : ℂ)
    (hV : IsOpen V) (hq : h3BaseQ pt ∈ V)
    (h : AnalyticAt ℂ f (a, μ, h3BaseQ pt)) (h0 : AnalyticAt ℂ f (0, μ, h3BaseQ pt))
    (hf : ∀ q ∈ V, f (a, μ, q) = f (0, μ, q)) :
    h4ContractionPhaseV1 f s a μ pt = pt := by
  have hd (i : Fin 2) : h4ContractionAngularV1 f i (a, μ, h3BaseQ pt) =
      h4ContractionAngularV1 f i (0, μ, h3BaseQ pt) := by
    have hNear : ∀ᶠ t : ℂ in 𝓝 0, h3BaseQ pt + t • Pi.single i 1 ∈ V := by
      have hc := (hasDerivAt_affine_line (h3BaseQ pt) (Pi.single i 1)).continuousAt
      exact hc.eventually (by simpa using hV.mem_nhds hq)
    exact (graph_axis_line h i).unique
      ((graph_axis_line h0 i).congr_of_eventuallyEq (hNear.mono fun _ ht => hf _ ht))
  apply Prod.ext <;> ext i <;> fin_cases i <;> simp [h4ContractionPhaseV1,
    h4ContractionDisplacementV1, hf _ hq, hd]

private def rayShift (c : ℂ) (pt : F1PhasePt) : F1PhasePt := (pt.1, c • pt.2)

private def raySat (W : Set F1PhasePt) : Set F1PhasePt :=
  ⋃ c : {a : ℂ // a ≠ 0}, rayShift c.val ⁻¹' W

private theorem raySat_open {W : Set F1PhasePt} (hW : IsOpen W) : IsOpen (raySat W) := by
  apply isOpen_iUnion
  intro c
  have h : Continuous (rayShift c.val) :=
    continuous_fst.prodMk ((continuous_const (y := c.val)).smul continuous_snd)
  exact hW.preimage h

private theorem raySat_contains {W : Set F1PhasePt} : W ⊆ raySat W := by
  intro pt hpt
  refine mem_iUnion.mpr ⟨⟨1, one_ne_zero⟩, ?_⟩
  simpa [rayShift] using hpt

private theorem raySat_conic (W : Set F1PhasePt) : f1IsConic (raySat W) := by
  intro pt hpt b hb
  obtain ⟨c, hc⟩ := mem_iUnion.mp hpt
  refine mem_iUnion.mpr ⟨⟨c.val * b⁻¹, mul_ne_zero c.property (inv_ne_zero hb)⟩, ?_⟩
  change rayShift (c.val * b⁻¹) (pt.1, b • pt.2) ∈ W
  simpa [rayShift, smul_smul, mul_assoc, hb] using hc

private theorem raySat_sub {W U : Set F1PhasePt} (hW : W ⊆ U) (hU : f1IsConic U) :
    raySat W ⊆ U := by
  intro pt hpt
  obtain ⟨c, hc⟩ := mem_iUnion.mp hpt
  have hh := hU _ (hW hc) c.val⁻¹ (inv_ne_zero c.property)
  simpa [rayShift, smul_smul, c.property] using hh

omit [NormedSpace ℂ E] in
private theorem phase_shrink
    {D C : Set ℂ} {Ω : Set E} {U W : Set F1PhasePt} {μ₀ : E} {pt₀ : F1PhasePt}
    {F : ℂ → E → F1PhasePt → F1PhasePt}
    (hD : IsOpen D) (hC : IsCompact C) (hCD : C ⊆ D) (hΩ : IsOpen Ω) (hμ : μ₀ ∈ Ω)
    (hU : IsOpen U) (hUc : f1IsConic U) (hp : pt₀ ∈ U) (hW : IsOpen W) (hWc : f1IsConic W)
    (hCont : ContinuousOn (fun x : ℂ × E × F1PhasePt => F x.1 x.2.1 x.2.2) (D ×ˢ Ω ×ˢ U))
    (hScale : ∀ a μ pt c, F a μ (rayShift c pt) = rayShift c (F a μ pt))
    (hSeed : ∀ a ∈ C, F a μ₀ pt₀ ∈ W) :
    ∃ Ω' U', IsOpen Ω' ∧ μ₀ ∈ Ω' ∧ Ω' ⊆ Ω ∧ IsOpen U' ∧ f1IsConic U' ∧ pt₀ ∈ U' ∧ U' ⊆ U ∧
      ∀ a ∈ C, ∀ μ ∈ Ω', Set.MapsTo (F a μ) U' W := by
  let G := (D ×ˢ Ω ×ˢ U) ∩ (fun x : ℂ × E × F1PhasePt => F x.1 x.2.1 x.2.2) ⁻¹' W
  have hG : IsOpen G := hCont.isOpen_inter_preimage (hD.prod (hΩ.prod hU)) hW
  have hCG : C ×ˢ ({(μ₀, pt₀)} : Set (E × F1PhasePt)) ⊆ G := by
    rintro ⟨a, μ, pt⟩ ⟨ha, hmp⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Set.mem_singleton_iff.mp hmp)
    exact ⟨⟨hCD ha, hμ, hp⟩, hSeed a ha⟩
  obtain ⟨Dc, N, _, hN, hDc, hN₀, hProd⟩ :=
    generalized_tube_lemma hC isCompact_singleton hG hCG
  obtain ⟨Ns, W', hNs, hW', hNs₀, hW₀, hNW⟩ := generalized_tube_lemma
    (isCompact_singleton (x := μ₀)) (isCompact_singleton (x := pt₀)) hN
    (by
      rintro ⟨a, pt⟩ ⟨ha, hpt⟩
      have ha' : a = μ₀ := Set.mem_singleton_iff.mp ha
      have hp' : pt = pt₀ := Set.mem_singleton_iff.mp hpt
      subst a
      subst pt
      exact hN₀ (Set.mem_singleton (μ₀, pt₀)))
  refine ⟨Ns ∩ Ω, raySat (W' ∩ U), hNs.inter hΩ, ⟨hNs₀ (by simp), hμ⟩, inter_subset_right,
    raySat_open (hW'.inter hU), raySat_conic _, raySat_contains ⟨hW₀ (by simp), hp⟩,
    raySat_sub inter_subset_right hUc, ?_⟩
  intro a ha μ hm pt hpt
  obtain ⟨c, hc⟩ := mem_iUnion.mp hpt
  have hpair : (μ, rayShift c.val pt) ∈ Ns ×ˢ W' :=
    ⟨hm.1, (show rayShift c.val pt ∈ W' ∩ U from hc).1⟩
  have hmapped : (a, μ, rayShift c.val pt) ∈ G :=
    hProd (show (a, μ, rayShift c.val pt) ∈ Dc ×ˢ N from ⟨hDc ha, hNW hpair⟩)
  have hout : F a μ (rayShift c.val pt) ∈ W := hmapped.2
  rw [hScale] at hout
  have hw := hWc _ hout c.val⁻¹ (inv_ne_zero c.property)
  simpa [rayShift, smul_smul, c.property] using hw


end

private theorem reference_form (t : ℂ) :
    h4ReferenceSkyPhaseV1 0 t = ((0 : F1Coord),![t,0,0]) := by
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
  · fin_cases i <;> rfl
  · fin_cases i <;> simp [h4ReferenceSkyPhaseV1,f1ContactToPhase,h2ToP9Pt]

private theorem ray_member {S : Set F1PhasePt} (hSc : f1IsConic S)
    (hp : h4ReferenceSkyPhaseV1 0 1 ∈ S) {t : ℂ} (ht : t ≠ 0) :
    h4ReferenceSkyPhaseV1 0 t ∈ S := by
  have h := hSc _ hp t ht
  have he : ((h4ReferenceSkyPhaseV1 0 1).1,t • (h4ReferenceSkyPhaseV1 0 1).2) =
      h4ReferenceSkyPhaseV1 0 t := by
    rw [reference_form 1,reference_form t]
    refine Prod.ext rfl (funext fun i => ?_)
    fin_cases i <;> simp [Pi.smul_apply,smul_eq_mul]
  rwa [he] at h

private theorem preimage_cone {A B : Set F1PhasePt} {P : F1PhasePt → F1PhasePt}
    (hAo : IsOpen A) (hAc : f1IsConic A) (hBo : IsOpen B) (hBc : f1IsConic B)
    (hP : ContinuousOn P A)
    (hSc : ∀ p ∈ A, ∀ c : ℂ, c ≠ 0 → P (p.1,c • p.2) = ((P p).1,c • (P p).2)) :
    IsOpen (A ∩ P ⁻¹' B) ∧ f1IsConic (A ∩ P ⁻¹' B) := by
  refine ⟨hP.isOpen_inter_preimage hAo hBo,?_⟩
  intro p hp c hc
  refine ⟨hAc p hp.1 c hc,?_⟩
  change P (p.1,c • p.2) ∈ B
  rw [hSc p hp.1 c hc]
  exact hBc _ hp.2 c hc

private theorem forward_window
    {ι : Type} {O : IndependentOperatorTuple ι} {x : MPt} {β : P1P1Chart} {u : H3ModQ} {i : ι}
    (G : H4CentralLabelledSkyGraphV1 O x β.1 β.2 u i) (R r : ℝ) (U : Set F1PhasePt)
    (F : H3ActualChartClockV1 G R U) (D E : Set F1PhasePt) (Ω : Set MPt)
    (hr : 0 < r) (hR : r < R) (hD : IsOpen D) (hDc : f1IsConic D)
    (hpD : h4ReferenceSkyPhaseV1 0 1 ∈ D) (hDB : D ⊆ F.Big)
    (hE : IsOpen E) (hEc : f1IsConic E) (hpE : h4ReferenceSkyPhaseV1 0 1 ∈ E)
    (hΩ : IsOpen Ω) (hΩ₀ : (0 : MPt) ∈ Ω) (hΩF : Ω ⊆ F.Ω) :
    ∃ Ω' W, IsOpen Ω' ∧ 0 ∈ Ω' ∧ Ω' ⊆ Ω ∧ IsOpen W ∧ f1IsConic W ∧
      h4ReferenceSkyPhaseV1 0 1 ∈ W ∧ W ⊆ D ∧
      ∀ t ∈ ball (0 : ℂ) r, ∀ μ ∈ Ω', MapsTo (h4ContractionPhaseV1 G.contracted 1 t μ) W E := by
  let p₀ := h4ReferenceSkyPhaseV1 0 1
  let A := ball (0 : ℂ) R
  have hA : closedBall (0 : ℂ) r ⊆ A := closedBall_subset_ball hR
  obtain ⟨_,_,hPath,_,_,_,_,_,_,_,hFlow,_,_,_,_,_,_,_,_,_,_,_,_⟩ := F.cert
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,hAna,_,_,_,_,_,_,_,_⟩ := hFlow
  have hCont : ContinuousOn (fun w : ℂ × MPt × F1PhasePt =>
      h4ContractionPhaseV1 G.contracted 1 w.1 w.2.1 w.2.2) (A ×ˢ Ω ×ˢ D) :=
    hAna.continuousOn.mono (prod_mono Subset.rfl (prod_mono hΩF hDB))
  have h (q : ℂ) (hq : q ∈ A) : AnalyticAt ℂ G.contracted (q,0,h3BaseQ p₀) := by
    have hAffine : AnalyticAt ℂ (fun z : ℂ × MPt × H3ModQ => (x + z.1 • z.2.1,z.2.2))
        (q,0,h3BaseQ p₀) :=
      (analyticAt_const.add (analyticAt_fst.smul (analyticAt_fst.comp analyticAt_snd))).prod
        (analyticAt_snd.comp analyticAt_snd)
    have hq₀ : h3BaseQ p₀ = 0 := by funext i; fin_cases i <;> rfl
    exact (G.f_analytic _ ⟨hPath q hq 0 (hΩF hΩ₀),hq₀.symm ▸ G.center_new⟩).comp hAffine
  have h₀ : (0 : ℂ) ∈ A := mem_ball_self (hr.trans hR)
  have hSeed (a : ℂ) (ha : a ∈ closedBall (0 : ℂ) r) :
      h4ContractionPhaseV1 G.contracted 1 a 0 p₀ ∈ E := by
    have hq₀ : h3BaseQ p₀ = 0 := by funext i; fin_cases i <;> rfl
    rw [phase_fixed_core 1 G.open_new (hq₀.symm ▸ G.center_new) (h a (hA ha)) (h 0 h₀)
      (fun q _ => by simp [H4CentralLabelledSkyGraphV1.contracted])]
    exact hpE
  obtain ⟨Ω',W,ho,h₀',hΩ',hWo,hWc,hWp,hWD,hM⟩ :=
    phase_shrink isOpen_ball (isCompact_closedBall _ _) hA hΩ hΩ₀ hD hDc hpD hE hEc
      hCont (phase_scale G.contracted 1) hSeed
  exact ⟨Ω',W,ho,h₀',hΩ',hWo,hWc,hWp,hWD,fun t ht => hM t (ball_subset_closedBall ht)⟩

private theorem transport_given_central_operator_inverse_v1 : T_h_3_transport_given_central_operator_inverse_v1 := by
  intro ι O x β u i j G H R r U V F J S T N E φ φInv P Q p₀ Φi Ψi Φj Ψj ψ ψInv
    hr hrR hSo hSc hpS hTo hTc hpT hPa hQa hPh hQh hPr hQr hφ hφi hLR hNo hNc hpN hNI hNS hEo hEc hpE
  obtain ⟨hΩi,hΩi₀,_,hFi,hInvRev,hRevTgt,hTgtSrc,hSrcBig,_,_,_,_,_,_,hOi,_,_⟩ := F.cert
  obtain ⟨_,_,_,_,hJInvRev,hJRevTgt,hJTgtSrc,hJSrcBig,_,_,_,_,_,_,hOj,_,_⟩ := J.cert
  have hIB := hInvRev.trans (hRevTgt.trans (hTgtSrc.trans hSrcBig))
  obtain ⟨hIo,hIc,hIp⟩ := hFi F.Inv (by simp)
  obtain ⟨Ωj,Mj,Testj,Evalj,hΩj,hΩj₀,hΩJ,_,_,_,hMjR,hMjN,hTestjo,hTestjc,hTestjp,hTestjN,
    hEvaljo,hEvaljc,hEvaljp,hEvaljM,hJmaps,hJinv,_⟩ := J.local_cert N hNo hNc hpN hNI
  have hEvaljN := hEvaljM.trans hMjN
  have hEvaljS := hEvaljN.trans hNS
  let T₀ := T ∩ F.Src
  obtain ⟨hSrcO,hSrcC,hSrcP⟩ := hFi F.Src (by simp)
  have hT₀o := hTo.inter hSrcO
  have hT₀c : f1IsConic T₀ := fun p hp c hc => ⟨hTc p hp.1 c hc,hSrcC p hp.2 c hc⟩
  let A := T₀ ∩ P ⁻¹' Evalj
  have hA := preimage_cone hT₀o hT₀c hEvaljo hEvaljc (hPa.mono inter_subset_left)
    (fun p hp => hPh p hp.1)
  have hpA : p₀ ∈ A := by
    obtain ⟨t,ht,he⟩ := hPr
    refine ⟨⟨hpT,hSrcP⟩,?_⟩
    change P p₀ ∈ Evalj
    rw [he]
    exact ray_member hEvaljc hEvaljp ht
  let Ei := (E ∩ F.Inv) ∩ A
  have hEio : IsOpen Ei := (hEo.inter hIo).inter hA.1
  have hEic : f1IsConic Ei := fun p hp c hc => ⟨⟨hEc p hp.1.1 c hc,hIc p hp.1.2 c hc⟩,hA.2 p hp.2 c hc⟩
  have hpEi : p₀ ∈ Ei := ⟨⟨hpE,hIp⟩,hpA⟩
  obtain ⟨Ωi,W,hΩi',hΩi'₀,hΩiS,hWo,hWc,hWp,hWEi,hPhi⟩ :=
    forward_window G R r U F Ei A (F.Ω ∩ Ωj) hr hrR hEio hEic hpEi
      (inter_subset_left.trans (inter_subset_right.trans hIB)) hA.1 hA.2 hpA
      (hΩi.inter hΩj) ⟨hΩi₀,hΩj₀⟩ inter_subset_left
  have hWI : W ⊆ F.Inv := hWEi.trans (inter_subset_left.trans inter_subset_right)
  have hWA : W ⊆ A := hWEi.trans inter_subset_right
  obtain ⟨Θi,_,_,Evali,hΘi,hΘi₀,hΘF,_,_,_,hMiR,hMiW,_,_,_,hTestiW,
    hEvalio,hEvalic,hEvalip,hEvaliM,hImaps,hIinv,_⟩ := F.local_cert W hWo hWc hWp hWI
  have hEvaliW := hEvaliM.trans hMiW
  have hEvaliA := hEvaliW.trans hWA
  have hEvaliT := hEvaliA.trans (inter_subset_left.trans inter_subset_left)
  let B := Evalj ∩ Q ⁻¹' Evali
  have hB := preimage_cone hEvaljo hEvaljc hEvalio hEvalic (hQa.mono hEvaljS)
    (fun p hp => hQh p (hEvaljS hp))
  have hpB : p₀ ∈ B := by
    obtain ⟨t,ht,he⟩ := hQr
    refine ⟨hEvaljp,?_⟩
    change Q p₀ ∈ Evali
    rw [he]
    exact ray_member hEvalic hEvalip ht
  have hJIB : J.Inv ⊆ J.Big := hJInvRev.trans (hJRevTgt.trans (hJTgtSrc.trans hJSrcBig))
  have hBsrc : B ⊆ J.Src := inter_subset_left.trans (hEvaljM.trans (hMjR.trans (hJRevTgt.trans hJTgtSrc)))
  obtain ⟨Ω,N₀,hΩo,hΩ₀,hΩS,hN₀o,hN₀c,hN₀p,hN₀Test,hPhj⟩ :=
    forward_window H R r V J Testj B (Ωi ∩ Θi) hr hrR hTestjo hTestjc hTestjp
      (hTestjN.trans (hNI.trans hJIB))
      hB.1 hB.2 hpB (hΩi'.inter hΘi) ⟨hΩi'₀,hΘi₀⟩
      (fun _ h => hΩJ (hΩiS h.1).2)
  refine ⟨Ω,W,N₀,hΩo,hΩ₀,hWo,hWc,hWp,(hWEi.trans (inter_subset_left.trans inter_subset_left)),hWI,
    hN₀o,hN₀c,hN₀p,hN₀Test.trans hTestjN,?_⟩
  intro t ht μ hμ
  have htR : t ∈ ball (0 : ℂ) R := ball_subset_ball hrR.le ht
  have hμi := (hΩS hμ).1
  have hμΘi := (hΩS hμ).2
  have hμj := (hΩiS hμi).2
  have hΨj : MapsTo (Ψj t μ) Evalj N := fun p hp => hTestjN ((hJmaps t htR μ hμj).2.2 hp)
  have hΨi : MapsTo (Ψi t μ) Evali W := fun p hp => hTestiW ((hImaps t htR μ hμΘi).2.2 hp)
  have hP : MapsTo P A Evalj := fun _ h => h.2
  have hQ : MapsTo Q B Evali := fun _ h => h.2
  have hφ₀ := hφ Evalj A hEvaljo hEvaljc hEvaljS hA.1 hA.2 (inter_subset_left.trans inter_subset_left) hP
  have hφ₁ := hφi Evali B hEvalio hEvalic hEvaliT hB.1 hB.2 (inter_subset_left.trans hEvaljS) hQ
  have hKj := (hOj t htR μ (hΩJ hμj)).2 N Evalj hNo hNc hNI hEvaljo hEvaljc
    (hEvaljM.trans (hMjR.trans hJRevTgt)) hΨj
  have hKi := (hOi t htR μ (hΘF hμΘi)).2 W Evali hWo hWc hWI hEvalio hEvalic
    (hEvaliM.trans (hMiR.trans hRevTgt)) hΨi
  have hLi := (hOi t htR μ (hΘF hμΘi)).1 A W hA.1 hA.2
    (inter_subset_left.trans inter_subset_right) hWo hWc (hWI.trans hIB) (hPhi t ht μ hμi)
  have hN₀B : N₀ ⊆ J.Big := hN₀Test.trans (hTestjN.trans (hNI.trans hJIB))
  have hLj := (hOj t htR μ (hΩJ hμj)).1 B N₀ hB.1 hB.2 hBsrc hN₀o hN₀c hN₀B (hPhj t ht μ hμ)
  have hForward := local_compose (hPhi t ht μ hμi) (local_compose hP hKj hφ₀) hLi
  have hReverse := local_compose (hPhj t ht μ hμ) (local_compose hQ hKi hφ₁) hLj
  refine ⟨hForward,hReverse,?_⟩
  intro m Y hY
  have hK := (hKj.2.2.2.2.1 m Y hY).1
  have hφA := (hφ₀.2.2.2.2.1 m _ hK).1
  have hCancel := (hIinv t htR μ hμΘi m (φ (J.K t μ Y))
    (restrict_analytic_symbol hWo hWc hWA hφA)).1
  have hφInvEq := hφ₁.1 _ _ hCancel
  have hTrueInv := hLR Evalj hEvaljo hEvaljc hEvaljS m (J.K t μ Y) hK
  have hCentral : f1ZEqOn B (φInv (F.K t μ (ψ t μ Y))) (J.K t μ Y) :=
    fun d p hp => (hφInvEq d p hp).trans (hTrueInv d p hp.1)
  have hOuter := hLj.1 _ _ hCentral
  exact fun d p hp => (hOuter d p hp).trans ((hJinv t htR μ hμj m Y hY).2 d p (hN₀Test hp))
end TransportCentralInverse

section ActualInverseFamilies
open Set
open scoped Matrix

private theorem sheaf_phase_congr {S T : Set F1PhasePt} {φ : F1ZSym → F1ZSym}
    {P Q : F1PhasePt → F1PhasePt} (hφ : f1IsSheafLocalOpMap S T φ P) (hPQ : EqOn P Q T) :
    f1IsSheafLocalOpMap S T φ Q := by
  intro V W hVo hVc hVS hWo hWc hWT hQ
  have hP : MapsTo P W V := fun p hp => (hPQ (hWT hp)).symm ▸ hQ hp
  obtain ⟨hA,hB,hC,hD,hRead,hE,hF⟩ := hφ V W hVo hVc hVS hWo hWc hWT hP
  exact ⟨hA,hB,hC,hD,fun m X hX =>
    ⟨(hRead m X hX).1,fun p hp => by
      change f1Principal m (φ X) p = f1Principal m X (Q p)
      rw [← hPQ (hWT hp)]
      exact (hRead m X hX).2 p hp⟩,hE,hF⟩

private theorem ray_scale (t : ℂ) :
    h4ReferenceSkyPhaseV1 0 t =
      ((h4ReferenceSkyPhaseV1 0 1).1,t • (h4ReferenceSkyPhaseV1 0 1).2) := by
  refine Prod.ext rfl (funext fun i => ?_)
  fin_cases i <;> simp [h4ReferenceSkyPhaseV1,f1ContactToPhase,h2ToP9Pt,Pi.smul_apply,smul_eq_mul]

/-- Supply a true inverse for the fixed comparison of two given charts
and quantizations. The forward phase is the actual composed atlas lift. -/
private theorem actual_inverse_for_given_quantized_edge_with_families
    (hGiven : T_h_3_given_quantized_edge_family_marked_ray_v1_point_v4)
    (hTrue : T_h_3_given_actual_central_operator_inverse_v1_point_v4)
    {ι : Type} {Lam : ℂ} {O : IndependentOperatorTuple ι} {x : MPt} {β : P1P1Chart} {u : H3ModQ} {i j : ι}
    (G : H4CentralLabelledSkyGraphV1 O x β.1 β.2 u i)
    (K : H4CentralLabelledSkyGraphV1 O x β.1 β.2 u j)
    (U V X Y T S : Set F1PhasePt)
    (Qi : H4CentralChartQuantizationV1 G.J G.JInv G.d U X)
    (Qj : H4CentralChartQuantizationV1 K.J K.JInv K.d V Y) :
    let p₀ := h4ReferenceSkyPhaseV1 0 1
    let ai := h4CentralContactLiftV1 G.J G.d
    let aiInv := h4CentralContactLiftV1 G.JInv (fun y => (G.d (G.JInv y))⁻¹)
    let ajInv := h4CentralContactLiftV1 K.JInv (fun y => (K.d (K.JInv y))⁻¹)
    let P := ajInv ∘ f1ContactSymplect (O.phiY i j) (O.cY i j) ∘ ai
    let φ := Qi.k ∘ O.phiOp i j ∘ Qj.kInv
    let g := K.JInv ∘ (fun y => p9ToH2Pt (O.phiY i j (h2ToP9Pt y))) ∘ G.J
    let gi := G.JInv ∘ (fun y => p9ToH2Pt (O.phiY j i (h2ToP9Pt y))) ∘ K.J
    let c := fun y => O.cY i j (h2ToP9Pt (G.J y)) * G.d y / K.d (g y)
    let Q := h4CentralContactLiftV1 gi (fun y => (c (gi y))⁻¹)
    IsH3PointAlgebroidV4 Lam O → h3PointSkyDataV4 O x →
    IsOpen X → f1IsConic X → IsOpen Y → f1IsConic Y → Y ⊆ O.UOp j →
    ContinuousOn aiInv X → ContinuousOn ajInv Y →
    IsOpen T → f1IsConic T → T ⊆ U → p₀ ∈ T → ContinuousOn ai T →
    IsOpen S → f1IsConic S → S ⊆ V → p₀ ∈ S →
    ∃ (S₀ T₀ : Set F1PhasePt) (φInv : F1ZSym → F1ZSym),
      IsOpen S₀ ∧ f1IsConic S₀ ∧ p₀ ∈ S₀ ∧ S₀ ⊆ S ∧
      IsOpen T₀ ∧ f1IsConic T₀ ∧ p₀ ∈ T₀ ∧ T₀ ⊆ T ∧
      ContinuousOn P T₀ ∧ ContinuousOn Q S₀ ∧
      (∀ p ∈ T₀, ∀ z : ℂ, z ≠ 0 → P (p.1,z • p.2) = ((P p).1,z • (P p).2)) ∧
      (∀ p ∈ S₀, ∀ z : ℂ, z ≠ 0 → Q (p.1,z • p.2) = ((Q p).1,z • (Q p).2)) ∧
      (∃ z ≠ 0, P p₀ = h4ReferenceSkyPhaseV1 0 z) ∧
      (∃ z ≠ 0, Q p₀ = h4ReferenceSkyPhaseV1 0 z) ∧
      let P' := h4CentralContactLiftV1 g c
      EqOn P' P T₀ ∧ MapsTo P T₀ S₀ ∧ MapsTo Q S₀ T₀ ∧
      LeftInvOn Q P T₀ ∧ LeftInvOn P Q S₀ ∧
      AnalyticOnNhd ℂ P' T₀ ∧ AnalyticOnNhd ℂ Q S₀ ∧ h1ChosenStraighteningLiouvilleV1 P' T₀ ∧
      f1IsSheafLocalOpMap S₀ T₀ φ P ∧ f1IsSheafLocalOpMap T₀ S₀ φInv Q ∧
      (∀ A, IsOpen A → f1IsConic A → A ⊆ S₀ → ∀ m Aop, f1ZIsAnalytic m A Aop →
        f1ZEqOn A (φInv (φ Aop)) Aop) ∧
      (∀ B, IsOpen B → f1IsConic B → B ⊆ T₀ → ∀ m Bop, f1ZIsAnalytic m B Bop →
        f1ZEqOn B (φ (φInv Bop)) Bop) ∧
      (∀ A B, IsOpen A → f1IsConic A → A ⊆ S₀ →
        IsOpen B → f1IsConic B → B ⊆ T₀ → MapsTo P' B A →
        ∀ D : Set ℂ, ∀ m R, h2FamilyIsAnalytic m D A R → h2FamilyIsAnalytic m D B (fun a => φ (R a))) ∧
      (∀ A B, IsOpen A → f1IsConic A → A ⊆ S₀ →
        IsOpen B → f1IsConic B → B ⊆ T₀ → MapsTo Q A B →
        ∀ D : Set ℂ, ∀ m R, h2FamilyIsAnalytic m D B R → h2FamilyIsAnalytic m D A (fun a => φInv (R a))) := by
  intro p₀ ai aiInv ajInv P φ g gi c Q hO hModule hXo hXc hYo hYc hY
    haiInv hajInv hTo hTc hTU hpT hai hSo hSc hSV _hpS
  obtain ⟨T',S',hT'o,hT'c,hT'T,hpT',hS'o,hS'c,hS'S,hP0,hEq,hRay,hP,hφ,_⟩ :=
    hGiven G K U V X Y T S Qi Qj hO hModule hXo hXc hYo hYc hY haiInv hajInv
      hTo hTc hTU hpT hai hSo hSc hSV _hpS
  let Φ := h4CentralContactLiftV1 g c
  have hEqΦ : EqOn Φ P T' := hEq
  have hΦ0 : Φ p₀ ∈ S' := (hEqΦ hpT').symm ▸ hP0
  have hAtlasG := (G.visible x G.center_W u G.center_old).1
  have hAtlasK := (K.visible x K.center_W u K.center_old).1
  obtain ⟨S₀,T₀,φInv,hS₀o,hS₀c,hT₀o,hT₀c,hS₀S',hT₀T',_,_,hΦp,hpT₀,
    hΦS,hQT,hLeft,hRight,hΦa,hQa,hΦc,hQc,hLio,hφ₀,hInv,hL,hR,hFamF,hFamI⟩ :=
    hTrue G K U V X Y S' T' Qi Qj hO hAtlasG hAtlasK hS'o hS'c hT'o hT'c hpT' hΦ0
      (sheaf_phase_congr hφ (fun _ hp => (hEqΦ hp).symm))
  obtain ⟨z,hz,hzEq⟩ := hRay
  have hΦEq : Φ p₀ = h4ReferenceSkyPhaseV1 0 z := (hEqΦ hpT').trans hzEq
  have hcRay : h4ReferenceSkyPhaseV1 0 z ∈ S₀ := hΦEq ▸ hΦp
  have hpS₀ : p₀ ∈ S₀ := by
    have h := hS₀c _ hcRay z⁻¹ (inv_ne_zero hz)
    rw [ray_scale z] at h
    simpa [p₀,smul_smul,inv_mul_cancel₀ hz] using h
  have hQEq : Q p₀ = h4ReferenceSkyPhaseV1 0 z⁻¹ := by
    have h : Q (Φ p₀) = p₀ := hLeft hpT₀
    have hScale : Q (p₀.1,z • p₀.2) = ((Q p₀).1,z • (Q p₀).2) :=
      hQc p₀ hpS₀ z hz
    rw [hΦEq, ray_scale z] at h
    change Q (p₀.1,z • p₀.2) = p₀ at h
    rw [hScale] at h
    have e := congrArg (fun pt : F1PhasePt => (pt.1,z⁻¹ • pt.2)) h
    rw [ray_scale z⁻¹]
    simpa [p₀,smul_smul,inv_mul_cancel₀ hz] using e
  have hPScale (p : F1PhasePt) (hp : p ∈ T₀) (s : ℂ) (hs : s ≠ 0) :
      P (p.1,s • p.2) = ((P p).1,s • (P p).2) := by
    rw [← hEqΦ (hT₀T' (hT₀c p hp s hs)), ← hEqΦ (hT₀T' hp)]
    exact hΦc p hp s hs
  refine ⟨S₀,T₀,φInv,hS₀o,hS₀c,hpS₀,hS₀S'.trans hS'S,hT₀o,hT₀c,hpT₀,hT₀T'.trans hT'T,
    hP.mono hT₀T',hQa.continuousOn,hPScale,hQc,⟨z,hz,hzEq⟩,⟨z⁻¹,inv_ne_zero hz,hQEq⟩,
    hEqΦ.mono hT₀T', ?_, hQT, ?_, ?_, hΦa, hQa, hLio,
    sheaf_phase_congr hφ₀ (hEqΦ.mono hT₀T'),hInv,hL,hR,hFamF,hFamI⟩
  · intro pt hpt
    rw [← hEqΦ (hT₀T' hpt)]
    exact hΦS hpt
  · intro pt hpt
    rw [← hEqΦ (hT₀T' hpt)]
    exact hLeft hpt
  · intro pt hpt
    rw [← hEqΦ (hT₀T' (hQT hpt))]
    exact hRight hpt
end ActualInverseFamilies

section TransportRoundtrips
open Set

/-- Both directions use the given central inverse and the same chart
clocks. The round trips return on separate inner windows. -/
private theorem transport_given_actual_operator_roundtrips
    (hOne : T_h_3_transport_given_central_operator_inverse_v1)
    {ι : Type} {O : IndependentOperatorTuple ι} {x : MPt} {β : P1P1Chart} {u : H3ModQ} {i j : ι}
    (G : H4CentralLabelledSkyGraphV1 O x β.1 β.2 u i)
    (H : H4CentralLabelledSkyGraphV1 O x β.1 β.2 u j)
    (R r : ℝ) (U V : Set F1PhasePt)
    (F : H3ActualChartClockV1 G R U) (J : H3ActualChartClockV1 H R V)
    (S T N E : Set F1PhasePt) (φ φInv : F1ZSym → F1ZSym) (P Q : F1PhasePt → F1PhasePt) :
    let p₀ := h4ReferenceSkyPhaseV1 0 1
    let Φi := h4ContractionPhaseV1 G.contracted 1
    let Ψi := h4ContractionPhaseV1 G.contracted (-1)
    let Φj := h4ContractionPhaseV1 H.contracted 1
    let Ψj := h4ContractionPhaseV1 H.contracted (-1)
    let ψ := fun t μ => F.L t μ ∘ φ ∘ J.K t μ
    let ψInv := fun t μ => J.L t μ ∘ φInv ∘ F.K t μ
    0 < r → r < R →
    IsOpen S → f1IsConic S → p₀ ∈ S → IsOpen T → f1IsConic T → p₀ ∈ T →
    ContinuousOn P T → ContinuousOn Q S →
    (∀ p ∈ T, ∀ c : ℂ, c ≠ 0 → P (p.1,c • p.2) = ((P p).1,c • (P p).2)) →
    (∀ p ∈ S, ∀ c : ℂ, c ≠ 0 → Q (p.1,c • p.2) = ((Q p).1,c • (Q p).2)) →
    (∃ t ≠ 0, P p₀ = h4ReferenceSkyPhaseV1 0 t) →
    (∃ t ≠ 0, Q p₀ = h4ReferenceSkyPhaseV1 0 t) →
    f1IsSheafLocalOpMap S T φ P → f1IsSheafLocalOpMap T S φInv Q →
    (∀ A, IsOpen A → f1IsConic A → A ⊆ S → ∀ m Aop, f1ZIsAnalytic m A Aop →
      f1ZEqOn A (φInv (φ Aop)) Aop) →
    (∀ B, IsOpen B → f1IsConic B → B ⊆ T → ∀ m Bop, f1ZIsAnalytic m B Bop →
      f1ZEqOn B (φ (φInv Bop)) Bop) →
    IsOpen N → f1IsConic N → p₀ ∈ N → N ⊆ J.Inv → N ⊆ S →
    IsOpen E → f1IsConic E → p₀ ∈ E →
    ∃ (Ω : Set MPt) (W N₀ W₀ : Set F1PhasePt),
      IsOpen Ω ∧ (0 : MPt) ∈ Ω ∧
      IsOpen W ∧ f1IsConic W ∧ p₀ ∈ W ∧ W ⊆ E ∧ W ⊆ F.Inv ∧
      IsOpen N₀ ∧ f1IsConic N₀ ∧ p₀ ∈ N₀ ∧ N₀ ⊆ N ∧
      IsOpen W₀ ∧ f1IsConic W₀ ∧ p₀ ∈ W₀ ∧ W₀ ⊆ W ∧
      ∀ t ∈ Metric.ball (0 : ℂ) r, ∀ μ ∈ Ω,
        f1IsLocalOpMap N W (ψ t μ) (fun f p => f (Ψj t μ (P (Φi t μ p)))) ∧
        f1IsLocalOpMap W N₀ (ψInv t μ) (fun f p => f (Ψi t μ (Q (Φj t μ p)))) ∧
        f1IsLocalOpMap N₀ W₀ (ψ t μ) (fun f p => f (Ψj t μ (P (Φi t μ p)))) ∧
        (∀ m Aop, f1ZIsAnalytic m N Aop → f1ZEqOn N₀ (ψInv t μ (ψ t μ Aop)) Aop) ∧
        ∀ m Bop, f1ZIsAnalytic m W Bop → f1ZEqOn W₀ (ψ t μ (ψInv t μ Bop)) Bop := by
  intro p₀ Φi Ψi Φj Ψj ψ ψInv hr hrR hSo hSc hpS hTo hTc hpT hPa hQa hPh hQh hPr hQr hφ hφi
    hLR hRL hNo hNc hpN hNI hNS hEo hEc hpE
  let E' := E ∩ T
  have hE'c : f1IsConic E' := fun pt hp c hc => ⟨hEc pt hp.1 c hc,hTc pt hp.2 c hc⟩
  obtain ⟨Ω₁,W,N₁,hΩ₁,hΩ₁0,hWo,hWc,hW0,hWE,hWI,hN₁o,hN₁c,hN₁0,hN₁N,hForward⟩ :=
    hOne G H R r U V F J S T N E' φ φInv P Q hr hrR hSo hSc hpS hTo hTc hpT hPa hQa hPh hQh
      hPr hQr hφ hφi hLR hNo hNc hpN hNI hNS (hEo.inter hTo) hE'c ⟨hpE,hpT⟩
  obtain ⟨Ω₂,N₀,W₀,hΩ₂,hΩ₂0,hN₀o,hN₀c,hN₀0,hN₀N₁,_,hW₀o,hW₀c,hW₀0,hW₀W,hBack⟩ :=
    hOne H G R r V U J F T S W N₁ φInv φ Q P hr hrR hTo hTc hpT hSo hSc hpS hQa hPa hQh hPh
      hQr hPr hφi hφ hRL hWo hWc hW0 hWI (hWE.trans inter_subset_right) hN₁o hN₁c hN₁0
  refine ⟨Ω₁ ∩ Ω₂,W,N₀,W₀,hΩ₁.inter hΩ₂,⟨hΩ₁0,hΩ₂0⟩,
    hWo,hWc,hW0,hWE.trans inter_subset_left,hWI,hN₀o,hN₀c,hN₀0,hN₀N₁.trans hN₁N,
    hW₀o,hW₀c,hW₀0,hW₀W,?_⟩
  intro t ht μ hμ
  obtain ⟨hFw,_,hLeft⟩ := hForward t ht μ hμ.1
  obtain ⟨hRv,hFwSmall,hRight⟩ := hBack t ht μ hμ.2
  exact ⟨hFw,hRv,hFwSmall,fun m Aop hA d pt hp => hLeft m Aop hA d pt (hN₀N₁ hp),hRight⟩
end TransportRoundtrips

section ClockInverseMain
open Set

theorem S_h_3_actual_clock_inverse_v1_point_v4_v1
    (hGiven : T_h_3_given_quantized_edge_family_marked_ray_v1_point_v4)
    (hTrue : T_h_3_given_actual_central_operator_inverse_v1_point_v4) :
    T_h_3_actual_clock_inverse_v1_point_v4 := by
  have hOne : T_h_3_transport_given_central_operator_inverse_v1 :=
    transport_given_central_operator_inverse_v1
  intro ι Lam O x β u i j G H R U V X Y Uc Vc Qi Qj F J
    _p₀ _ai _aiInv _ajInv
    hO hLocal hXo hXc hYo hYc hYj hAiInv hAjInv hUo hUc hpU hAi hVo hVc hpV
  let ai := h4CentralContactLiftV1 G.J G.d
  let ajInv := h4CentralContactLiftV1 H.JInv (fun y => (H.d (H.JInv y))⁻¹)
  let P := ajInv ∘ f1ContactSymplect (O.phiY i j) (O.cY i j) ∘ ai
  let φ := Qi.k ∘ O.phiOp i j ∘ Qj.kInv
  let g := H.JInv ∘ (fun y => p9ToH2Pt (O.phiY i j (h2ToP9Pt y))) ∘ G.J
  let gi := G.JInv ∘ (fun y => p9ToH2Pt (O.phiY j i (h2ToP9Pt y))) ∘ H.J
  let c := fun y => O.cY i j (h2ToP9Pt (G.J y)) * G.d y / H.d (g y)
  let Q := h4CentralContactLiftV1 gi (fun y => (c (gi y))⁻¹)
  obtain ⟨S,T,φInv,hSo,hSc,hSp,hSV,hTo,hTc,hTp,hTU,hP,hQ,hPscale,hQscale,hPray,hQray,
    hEqP,hPS,hQT,hRL,hLR,hPA,hQA,hLio,hφ,hφInv,hFL,hRF,hFamF,hFamI⟩ :=
    actual_inverse_for_given_quantized_edge_with_families hGiven hTrue G H U V X Y U V Qi Qj
      hO hLocal hXo hXc hYo hYc hYj hAiInv hAjInv hUo hUc Subset.rfl hpU hAi hVo hVc Subset.rfl hpV
  refine ⟨S,T,φInv,hSo,hSc,hSp,hSV,hTo,hTc,hTp,hTU,hP,hQ,hPscale,hQscale,hPray,hQray,hRL,hLR,hφ,hφInv,hFL,hRF,hEqP,hPS,hQT,hPA,hQA,hLio,hFamF,hFamI,?_⟩
  intro N E hNo hNc hpN hNI hNS hEo hEc hpE r hr hrR
  exact transport_given_actual_operator_roundtrips hOne G H R r Uc Vc F J S T N E
    φ φInv P Q hr hrR hSo hSc hSp hTo hTc hTp hP hQ hPscale hQscale hPray hQray
    hφ hφInv hFL hRF hNo hNc hpN hNI hNS hEo hEc hpE

end ClockInverseMain

end ProjectiveTwistorEinsteinGerms.Cards
