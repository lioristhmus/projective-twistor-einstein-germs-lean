module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_stored_oriented_sheaf_edges_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_f_6_tube_transport_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_flat_phase_good_sector_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_h5_fixed_reference_phase_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_5_k5_reference_family_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_actual_endpoint_sheaf_transport_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_stored_reverse_flow_sheaf_v1
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open Set

private lemma h4s_f1ZIsAnalytic_zero {U : Set F1PhasePt} (hOU : IsOpen U) (hCU : f1IsConic U) (m : ℤ) :
    f1ZIsAnalytic m U f1ZZero :=
  ⟨fun _ _ _ _ => rfl, hOU, hCU,
   fun _ => ⟨analyticOnNhd_const, fun _ _ _ _ => by simp [f1Piece, f1ToDrop, f1ZZero]⟩,
   fun _ _ _ => ⟨0, 1, le_refl _, zero_lt_one, fun _ _ _ => by simp [f1ToDrop, f1ZZero]⟩⟩

private lemma h4s_f1ZIsAnalytic_congr {m : ℤ} {U : Set F1PhasePt} {P Q : F1ZSym}
    (hP : f1ZIsAnalytic m U P) (hEq : f1ZEqOn U P Q) : f1ZIsAnalytic m U Q :=
  ⟨fun d hd q hq => (hEq d q hq).symm.trans (hP.1 d hd q hq), hP.2.1, hP.2.2.1,
   fun r => ⟨fun q hq => ((hP.2.2.2.1 r).1 q hq).congr
       (Filter.eventuallyEq_iff_exists_mem.mpr ⟨U, hP.2.1.mem_nhds hq, fun w hw => hEq (m - r) w hw⟩),
     fun q hq c hc => by
       have h1 := (hP.2.2.2.1 r).2 q hq c hc
       simp only [f1Piece, f1ToDrop] at h1 ⊢
       rw [← hEq (m - r) (q.1, c • q.2) (hP.2.2.1 q hq c hc), ← hEq (m - r) q hq]; exact h1⟩,
   fun K hK hKU => by
     obtain ⟨M, A, hM, hA, hG⟩ := hP.2.2.2.2 K hK hKU
     exact ⟨M, A, hM, hA, fun r q hq => by
       simpa only [f1ToDrop, ← hEq (m - r) q (hKU hq)] using hG r q hq⟩⟩

private lemma h4s_sheaf_comp {U1 U2 U3 : Set F1PhasePt}
    {Φ1 Φ2 Φ3 : F1PhasePt → F1PhasePt} {g1 g2 : F1ZSym → F1ZSym}
    (hO2 : IsOpen U2) (hC2 : f1IsConic U2)
    (hMaps2 : Set.MapsTo Φ2 U3 U2)
    (hΦ1_cont : ContinuousOn Φ1 U2)
    (hΦ1_scale : ∀ q ∈ U2, ∀ c : ℂ, c ≠ 0 → Φ1 (q.1, c • q.2) = ((Φ1 q).1, c • (Φ1 q).2))
    (hEqΦ : ∀ q ∈ U3, Φ1 (Φ2 q) = Φ3 q)
    (hg1 : f1IsSheafLocalOpMap U1 U2 g1 Φ1)
    (hg2 : f1IsSheafLocalOpMap U2 U3 g2 Φ2) :
    f1IsSheafLocalOpMap U1 U3 (fun P => g2 (g1 P)) Φ3 := by
  intro V1 V3 hO1 hC1 hS1 hO3 hC3 hS3 hMaps13
  let V2 : Set F1PhasePt := U2 ∩ Φ1 ⁻¹' V1
  have hO2' : IsOpen V2 := hΦ1_cont.isOpen_inter_preimage hO2 hO1
  have hC2' : f1IsConic V2 := fun q hq c hc =>
    ⟨hC2 q hq.1 c hc, by show Φ1 (q.1, c • q.2) ∈ V1; rw [hΦ1_scale q hq.1 c hc]; exact hC1 (Φ1 q) hq.2 c hc⟩
  have hMaps23 : Set.MapsTo Φ2 V3 V2 := fun q hq =>
    ⟨hMaps2 (hS3 hq), by show Φ1 (Φ2 q) ∈ V1; rw [hEqΦ q (hS3 hq)]; exact hMaps13 hq⟩
  have h1 := hg1 V1 V2 hO1 hC1 hS1 hO2' hC2' Set.inter_subset_left (fun _ h => h.2)
  have h2 := hg2 V2 V3 hO2' hC2' Set.inter_subset_left hO3 hC3 hS3 hMaps23
  refine ⟨fun P Q hPQ => h2.1 _ _ (h1.1 P Q hPQ),
    fun d q hq => (h2.1 _ _ h1.2.1 d q hq).trans (h2.2.1 d q hq),
    fun P Q d q hq => (h2.1 _ _ (h1.2.2.1 P Q) d q hq).trans (h2.2.2.1 _ _ d q hq),
    fun c P d q hq => (h2.1 _ _ (h1.2.2.2.1 c P) d q hq).trans (h2.2.2.2.1 c _ d q hq),
    fun m P hP => ⟨(h2.2.2.2.2.1 m _ (h1.2.2.2.2.1 m P hP).1).1, fun q hq =>
      ((h2.2.2.2.2.1 m _ (h1.2.2.2.2.1 m P hP).1).2 q hq).trans
        (((h1.2.2.2.2.1 m P hP).2 (Φ2 q) (hMaps23 hq)).trans (by dsimp only; rw [hEqΦ q (hS3 hq)]))⟩,
    fun m n P Q hP hQ d q hq =>
      (h2.1 _ _ (h1.2.2.2.2.2.1 m n P Q hP hQ) d q hq).trans
        (h2.2.2.2.2.2.1 m n _ _ (h1.2.2.2.2.1 m P hP).1 (h1.2.2.2.2.1 n Q hQ).1 d q hq),
    fun m P hP d q hq =>
      (h2.1 _ _ (h1.2.2.2.2.2.2 m P hP) d q hq).trans
        (h2.2.2.2.2.2.2 m _ (h1.2.2.2.2.1 m P hP).1 d q hq)⟩

/-- Helper: restrict a `f4FamilyIsAnalytic` family to an open parameter subset and conic open spatial subset. -/
private theorem s6Family_restrict {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {m : ℤ} {Ω Ω' : Set E} {U U' : Set F1PhasePt} {F : E → F1ZSym}
    (hF : f4FamilyIsAnalytic m Ω U F) (hΩ' : IsOpen Ω') (hΩsub : Ω' ⊆ Ω)
    (hU' : IsOpen U') (hUc' : f1IsConic U') (hUsub : U' ⊆ U) :
    f4FamilyIsAnalytic m Ω' U' F :=
  ⟨⟨hΩ', hU', hUc', fun x hx d hd q hq => hF.1.2.2.2.1 x (hΩsub hx) d hd q (hUsub hq),
    fun r => ⟨fun x hx => (hF.1.2.2.2.2 r).1 x ⟨hΩsub hx.1, hUsub hx.2⟩,
      fun x hx q hq c hc => (hF.1.2.2.2.2 r).2 x (hΩsub hx) q (hUsub hq) c hc⟩⟩,
   fun S K hS hSsub hK hKsub => hF.2 S K hS (hSsub.trans hΩsub) hK (hKsub.trans hUsub)⟩

private lemma phase_maps_to_of_local_op {X Y : Set F1PhasePt}
    (hXo : IsOpen X) (hXc : f1IsConic X)
    {r : F1ZSym → F1ZSym} {A : F1PhasePt → F1PhasePt}
    (h : f1IsLocalOpMap X Y r (fun f q => f (A q))) : MapsTo A Y X := by
  classical
  intro q hq
  by_contra hn
  let P : F1ZSym := fun _ y p => if (y, p) = A q then 1 else 0
  have hEq : f1ZEqOn X P f1ZZero := by
    intro d w hw
    have hne : w ≠ A q := fun he => hn (he ▸ hw)
    simp [P, f1ZZero, hne]
  have hZero := h4s_f1ZIsAnalytic_zero hXo hXc 0
  have hP := h4s_f1ZIsAnalytic_congr hZero (fun d w hw => (hEq d w hw).symm)
  have h1 := (h.2.2.2.2.1 0 P hP).2 q hq
  have h0 := (h.2.2.2.2.1 0 f1ZZero hZero).2 q hq
  simp [P, f1Principal] at h1
  change r f1ZZero 0 q.1 q.2 = 0 at h0
  have he := h.1 P f1ZZero hEq 0 q hq
  rw [h1, h0] at he
  exact one_ne_zero he

private lemma reference_in_good_sectors
    (hSector : T_9_7_flat_phase_good_sector_v1)
    (hPhase : T_9_7_h5_fixed_reference_phase_v1) (hRef : T_h_5_k5_reference_family_v1)
    (i j : K5Chart) {X Y : Set F1PhasePt} (hX : X ⊆ f1ConicSector) (hY : Y ⊆ f1ConicSector)
    (hMaps : MapsTo (f1ContactSymplect (k5Transition i j) (k5Multiplier i j)) Y X) :
    f1IsSheafLocalOpMap X Y (h5K5RefOp i j)
      (f1ContactSymplect (k5Transition i j) (k5Multiplier i j)) := by
  intro V W hVo hVc hVs hWo hWc hWs hM
  let A0 := f1ContactSymplect (k5Transition i j) (k5Multiplier i j)
  have hGood (q : F1PhasePt) (hq : q ∈ W) := hSector.2.2 i j q (hY (hWs hq)) (hX (hMaps (hWs hq)))
  have hEq : EqOn (h5TrialRefPhase i j) A0 W :=
    fun q hq => hPhase i j q (hY (hWs hq)) (hGood q hq).1
  have hRefMaps : MapsTo (h5TrialRefPhase i j) W V :=
    fun q hq => (hEq hq).symm ▸ hM hq
  obtain ⟨⟨hCongr, hOne, hAdd, hSmul, hSym, hProd, hAdj⟩, _⟩ :=
    hRef.2.1 i j V W hVo hWo hVc hWc (hVs.trans hX) hRefMaps (fun q hq => (hGood q hq).1.1)
  refine ⟨hCongr, hOne, hAdd, hSmul, ?_, hProd, hAdj⟩
  intro m P hP
  exact ⟨(hSym m P hP).1, fun q hq => ((hSym m P hP).2 q hq).trans
    (congrArg (f1Principal m P) (hEq hq))⟩

private lemma local_analytic_restrict {m : ℤ} {U V : Set F1PhasePt} {P : F1ZSym}
    (hOV : IsOpen V) (hCV : f1IsConic V) (hsub : V ⊆ U) (hP : f1ZIsAnalytic m U P) :
    f1ZIsAnalytic m V P :=
  ⟨fun d hd q hq => hP.1 d hd q (hsub hq), hOV, hCV,
   fun r => ⟨(hP.2.2.2.1 r).1.mono hsub, fun q hq c hc => (hP.2.2.2.1 r).2 q (hsub hq) c hc⟩,
   fun K hK hKV => hP.2.2.2.2 K hK (hKV.trans hsub)⟩

private theorem local_map_enlarge_source {V V' W : Set F1PhasePt}
    {φ0 : F1ZSym → F1ZSym} {E0 : (F1PhasePt → ℂ) → (F1PhasePt → ℂ)}
    (h : f1IsLocalOpMap V W φ0 E0) (hVo : IsOpen V) (hVc : f1IsConic V) (hsub : V ⊆ V') :
    f1IsLocalOpMap V' W φ0 E0 :=
  ⟨fun P Q hPQ => h.1 P Q (fun d q hq => hPQ d q (hsub hq)),
   h.2.1, h.2.2.1, h.2.2.2.1,
   fun m P hP => h.2.2.2.2.1 m P (local_analytic_restrict hVo hVc hsub hP),
   fun m n P Q hP hQ => h.2.2.2.2.2.1 m n P Q
     (local_analytic_restrict hVo hVc hsub hP) (local_analytic_restrict hVo hVc hsub hQ),
   fun m P hP => h.2.2.2.2.2.2 m P (local_analytic_restrict hVo hVc hsub hP)⟩

private lemma compose_exact_on_subpairs {X Y Z : Set F1PhasePt}
    {A B C : F1PhasePt → F1PhasePt} {f g : F1ZSym → F1ZSym} {fm gm : ℤ → F1ZSym → F1ZSym}
    (hYo : IsOpen Y) (hYc : f1IsConic Y)
    (hAcont : ContinuousOn A Y)
    (hAscale : ∀ q ∈ Y, ∀ c : ℂ, c ≠ 0 → A (q.1, c • q.2) = ((A q).1, c • (A q).2))
    (hBmaps : MapsTo B Z Y) (hC : ∀ q ∈ Z, A (B q) = C q)
    (hf : f1IsSheafLocalOpMap X Y f A) (hg : f1IsSheafLocalOpMap Y Z g B)
    (hfe : ∀ (V W : Set F1PhasePt),
      IsOpen V → f1IsConic V → V ⊆ X → IsOpen W → f1IsConic W → W ⊆ Y → MapsTo A W V →
      ∀ m P, f1ZIsAnalytic m V P → f1ZEqOn W (f P) (fm m P))
    (hge : ∀ (V W : Set F1PhasePt),
      IsOpen V → f1IsConic V → V ⊆ Y → IsOpen W → f1IsConic W → W ⊆ Z → MapsTo B W V →
      ∀ m P, f1ZIsAnalytic m V P → f1ZEqOn W (g P) (gm m P)) :
    ∀ (V W : Set F1PhasePt),
      IsOpen V → f1IsConic V → V ⊆ X → IsOpen W → f1IsConic W → W ⊆ Z → MapsTo C W V →
      ∀ m P, f1ZIsAnalytic m V P → f1ZEqOn W (g (f P)) (gm m (fm m P)) := by
  intro V W hVo hVc hVs hWo hWc hWs hM m P hP
  let Y' := Y ∩ A ⁻¹' V
  have hYo' : IsOpen Y' := hAcont.isOpen_inter_preimage hYo hVo
  have hYc' : f1IsConic Y' := fun q hq c hc => ⟨hYc q hq.1 c hc, by
    show A (q.1, c • q.2) ∈ V
    rw [hAscale q hq.1 c hc]
    exact hVc (A q) hq.2 c hc⟩
  have hMY : MapsTo A Y' V := fun _ h => h.2
  have hMW : MapsTo B W Y' := fun q hq => ⟨hBmaps (hWs hq), by
    show A (B q) ∈ V
    rw [hC q (hWs hq)]
    exact hM hq⟩
  have hLocF := hf V Y' hVo hVc hVs hYo' hYc' Set.inter_subset_left hMY
  have hLocG := hg Y' W hYo' hYc' Set.inter_subset_left hWo hWc hWs hMW
  have hAgreeF := hfe V Y' hVo hVc hVs hYo' hYc' Set.inter_subset_left hMY m P hP
  have hFana := h4s_f1ZIsAnalytic_congr (hLocF.2.2.2.2.1 m P hP).1 hAgreeF
  have hAgreeG := hge Y' W hYo' hYc' Set.inter_subset_left hWo hWc hWs hMW m (fm m P) hFana
  intro d q hq
  exact (hLocG.1 _ _ hAgreeF d q hq).trans (hAgreeG d q hq)

private lemma phase_eq_of_readouts {q w : F1PhasePt}
    (h : ∀ f : F1PhasePt → ℂ, f q = f w) : q = w :=
  Prod.ext (funext fun a => h (fun v => v.1 a)) (funext fun a => h (fun v => v.2 a))

private lemma flow_on_mid_parent
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {D : Set ℂ} {Ω : Set E} {O_src_big O_src O_tgt O_mid O_big : Set F1PhasePt}
    {H : ℂ → E → F1PhasePt → ℂ} {Φ Ψ : ℂ → E → F1PhasePt → F1PhasePt}
    (hBig : f4IsClassicalTubeFlow D Ω O_src_big O_mid O_big H Φ Ψ)
    (hSmall : f4IsClassicalTubeFlow D Ω O_src O_tgt O_big H Φ Ψ)
    (hSrcMid : ∀ t ∈ D, ∀ μ ∈ Ω, ∀ z ∈ O_src, Ψ t μ z ∈ O_mid) :
    f4IsClassicalTubeFlow D Ω O_src ∅ O_mid H Φ Ψ ∧
    ∀ t ∈ D, ∀ μ ∈ Ω, ∀ q ∈ O_mid, Φ t μ q ∈ O_src → Ψ t μ (Φ t μ q) = q := by
  obtain ⟨_, _, _, _, hMo, hMc, _, _, hMid, _, _, _, _, hLeft, _⟩ := hBig
  obtain ⟨hD, hΩ, hSo, hSc, _, _, _, _, _, hH, hHom, hPhi, hPsi, _, hRight, hPhi0, hPsi0,
    hPhiScale, hPsiScale, hODE⟩ := hSmall
  refine ⟨⟨hD, hΩ, hSo, hSc, isOpen_empty, fun _ h => h.elim, hMo, hMc, empty_subset _,
    hH.mono (fun _ h => ⟨h.1, h.2.1, hMid h.2.2⟩), fun t ht μ hμ q hq => hHom t ht μ hμ q (hMid hq),
    hPhi.mono (fun _ h => ⟨h.1, h.2.1, hMid h.2.2⟩), hPsi, fun _ _ _ _ _ h => h.elim,
    fun t ht μ hμ z hz => ⟨hSrcMid t ht μ hμ z hz, (hRight t ht μ hμ z hz).2⟩,
    fun μ hμ q hq => hPhi0 μ hμ q (hMid hq), hPsi0,
    fun t ht μ hμ q hq => hPhiScale t ht μ hμ q (hMid hq), hPsiScale,
    fun t ht μ hμ q hq => hODE t ht μ hμ q (hMid hq)⟩,
    fun t ht μ hμ q hq _ => (hLeft t ht μ hμ q hq).2⟩

theorem S_9_7_stored_oriented_sheaf_edges_v1_v1
    (hF6 : T_f_6_tube_transport_v1)
    (hSector : T_9_7_flat_phase_good_sector_v1)
    (hPhase : T_9_7_h5_fixed_reference_phase_v1) (hRef : T_h_5_k5_reference_family_v1)
    (hEndpoint : T_9_7_actual_endpoint_sheaf_transport_v1)
    (hReverse : T_9_7_stored_reverse_flow_sheaf_v1) :
    T_9_7_stored_oriented_sheaf_edges_v1 := by
  classical
  intro E _ _ _ R Ω isFwd U O_big O_src_big O_src O_mid O_tgt O_par O O3_par O3 O4 H Φ Ψ A
    A0 phi0 E0 B phi hFam hAct
  have hR := hFam.1
  have hΩ := hFam.2.1
  have hAnti := hFam.2.2.1
  have hAtlas := hFam.2.2.2.2.1
  have hSec := hFam.2.2.2.2.2.1
  have hOpen := hFam.2.2.2.2.2.2.1
  have hFlows := hFam.2.2.2.2.2.2.2.2.1
  have hComp := hFam.2.2.2.2.2.2.2.2.2.1
  have h1 : (1 : ℂ) ∈ Metric.ball (0 : ℂ) R := by simpa [Metric.mem_ball] using hR
  have hBigSec (i j : K5Chart) : O_big i j ⊆ f1ConicSector := (hOpen i j).2.2.1.trans (hSec i)
  have hProps (i j : K5Chart) : O_mid i j ⊆ O_big i j ∧ O_tgt i j ⊆ O_mid i j ∧
      O_par i j ⊆ O_tgt i j := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, hMid, _, _, hTgt, _, _, hPar, _⟩ := hOpen i j
    exact ⟨hMid, hTgt, hPar⟩
  have hParMid (i j : K5Chart) : O_par i j ⊆ O_mid i j := (hProps i j).2.2.trans (hProps i j).2.1
  have hParSec (i j : K5Chart) : O_par i j ⊆ f1ConicSector :=
    (hParMid i j).trans ((hProps i j).1.trans (hBigSec i j))
  have hSrcSec (i j : K5Chart) (hf : isFwd i j = true) {μ : E} (hμ : μ ∈ Ω) :
      O_src i j ⊆ f1ConicSector := by
    obtain ⟨_, hFlow, _, _⟩ := hFlows i j hf
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hRight, _, hZero, _⟩ := hFlow
    intro z hz
    have hzBig := (hRight 0 (Metric.mem_ball_self (zero_lt_one.trans hR)) μ hμ z hz).1
    rw [hZero μ hμ z hz] at hzBig
    exact hBigSec i j hzBig
  have hLift (i j : K5Chart) (hf : isFwd i j = true) :
      f4FamilyIsAnalytic 1 (Metric.ball (0 : ℂ) R ×ˢ Ω) (O_big i j) (fun x => B i j x.1 x.2) ∧
      (∀ s ∈ Metric.ball (0 : ℂ) R, ∀ μ ∈ Ω, ∀ q ∈ O_big i j, f1Principal 1 (B i j s μ) q = H i j s μ q) ∧
      (∀ s ∈ Metric.ball (0 : ℂ) R, ∀ μ ∈ Ω,
        f1ZEqOn (O_big i j) (f1ZAdjoint 1 (B i j s μ)) (f1ZSmul (-1) (B i j s μ))) := by
    obtain ⟨_, hFlow, _, _⟩ := hFlows i j hf
    obtain ⟨_, _, _, _, _, _, hBo, hBc, _, hH, hHom, _⟩ := hFlow
    have hFamily := hF6.2.2.1 (ℂ × E) (Metric.ball (0 : ℂ) R ×ˢ Ω) (O_big i j)
      (fun x => H i j x.1 x.2) (Metric.isOpen_ball.prod hΩ) hBo hBc
      (fun x hx => (hH (x.1.1, x.1.2, x.2) ⟨hx.1.1, hx.1.2, hx.2⟩).comp
        (f := fun y : (ℂ × E) × F1PhasePt => (y.1.1, y.1.2, y.2))
        ((analyticAt_fst.comp analyticAt_fst).prod ((analyticAt_snd.comp analyticAt_fst).prod analyticAt_snd)))
      (fun x hx => hHom x.1 hx.1 x.2 hx.2)
    exact ⟨hFamily.1, fun s hs μ hμ => hFamily.2.1 (s, μ) ⟨hs, hμ⟩,
      fun s hs μ hμ => hFamily.2.2 (s, μ) ⟨hs, hμ⟩⟩
  have hCases : ∀ i j, ∀ μ ∈ Ω, ∃ k : F1ZSym → F1ZSym,
      (i = j → k = id) ∧ f1IsSheafLocalOpMap (U j) (O_par i j) k (A i j μ) ∧
      ∀ (Vs Vt : Set F1PhasePt),
        IsOpen Vs → f1IsConic Vs → Vs ⊆ U j →
        IsOpen Vt → f1IsConic Vt → Vt ⊆ O_par i j → MapsTo (A i j μ) Vt Vs →
        ∀ m P, f1ZIsAnalytic m Vs P → f1ZEqOn Vt (k P) (phi i j μ m P) := by
    intro i j μ hμ
    have hC := hComp i j
    by_cases hij : i = j
    · subst j
      simp only [f4EdgeDomainCompat, ↓reduceIte] at hC
      have hMap : MapsTo (A0 i i) (O_par i i) (U i) := phase_maps_to_of_local_op
        (hAtlas.1 i).1 (hAtlas.1 i).2 hC.1
      have hAeq : ∀ q ∈ O_par i i, A0 i i q = A i i μ q := by
        intro q hq
        apply phase_eq_of_readouts
        intro f
        simpa only [f4OrientedClassicalAction, ↓reduceIte, E0] using hAct i i μ hμ q hq f
      have hL := reference_in_good_sectors hSector hPhase hRef i i (hSec i) (hParSec i i) hMap
      refine ⟨phi0 i i, fun _ => hRef.1 i, ?_, ?_⟩
      · intro Vs Vt hVsO hVsC hVs hVtO hVtC hVt hMapA
        have hMap0 : MapsTo (A0 i i) Vt Vs := fun q hq => (hAeq q (hVt hq)).symm ▸ hMapA hq
        obtain ⟨he, ho, ha, hs, hp, hm, hj⟩ := hL Vs Vt hVsO hVsC hVs hVtO hVtC hVt hMap0
        refine ⟨he, ho, ha, hs, ?_, hm, hj⟩
        intro m P hP
        exact ⟨(hp m P hP).1, fun q hq => ((hp m P hP).2 q hq).trans
          (congrArg (f1Principal m P) (hAeq q (hVt hq)))⟩
      · intro Vs Vt _ _ _ _ _ _ _ m P _ d q hq
        simp only [phi, f4OrientedOverlapMap, ↓reduceIte]
    · by_cases hf : isFwd i j = true
      · simp only [f4EdgeDomainCompat, hij, hf, ↓reduceIte] at hC
        obtain ⟨Y, hYo, hYc, hYSrc, _, hr, hPhi⟩ := hC
        have hYsec := hYSrc.trans (hSrcSec i j hf hμ)
        have h0Maps : MapsTo (A0 i j) Y (U j) := phase_maps_to_of_local_op
          (hAtlas.1 j).1 (hAtlas.1 j).2 hr.1
        have h0Loc := reference_in_good_sectors hSector hPhase hRef i j (hSec j) hYsec h0Maps
        have h0Cont : ContinuousOn (A0 i j) Y := fun q hq =>
          ((hSector.2.2 i j q (hYsec hq) (hSec j (h0Maps hq))).2).continuousWithinAt
        obtain ⟨hBig, hSmall, hSrcMid, _⟩ := hFlows i j hf
        obtain ⟨hMid, hInv⟩ := flow_on_mid_parent hBig hSmall hSrcMid
        obtain ⟨hB, hBpr, hBsk⟩ := hLift i j hf
        have hBmid := s6Family_restrict hB (Metric.isOpen_ball.prod hΩ) Subset.rfl
          hMid.2.2.2.2.2.2.1 hMid.2.2.2.2.2.2.2.1 (hProps i j).1
        obtain ⟨k, hk, hkEq, _⟩ := hEndpoint E (Metric.ball 0 R) Ω (O_src i j) (O_mid i j)
          (H i j) (Φ i j) (Ψ i j) (B i j) h1 hMid hInv hBmid
          (fun s hs ν hν q hq => hBpr s hs ν hν q ((hProps i j).1 hq))
          (fun s hs ν hν d q hq => hBsk s hs ν hν d q ((hProps i j).1 hq))
        have hMove : MapsTo (Φ i j 1 μ) (O_par i j) Y := hPhi 1 h1 μ hμ
        have hASame : ∀ q ∈ O_par i j, A0 i j (Φ i j 1 μ q) = A i j μ q := by
          intro q hq
          apply phase_eq_of_readouts
          intro f
          simpa only [f4OrientedClassicalAction, hij, hf, Bool.false_eq_true, ↓reduceIte, f4ClassicalPullback, E0] using
            hAct i j μ hμ q hq f
        have hkLoc : f1IsSheafLocalOpMap Y (O_par i j) (k μ) (Φ i j 1 μ) :=
          fun Vs Vt hVso hVsc hVs hVto hVtc hVt hmap =>
            hk μ hμ Vs Vt hVso hVsc (hVs.trans hYSrc) hVto hVtc (hVt.trans (hParMid i j)) hmap
        refine ⟨fun P => k μ (phi0 i j P), fun he => (hij he).elim,
          h4s_sheaf_comp hYo hYc hMove h0Cont (fun q _ c hc => hSector.2.1 i j q c hc) hASame h0Loc hkLoc, ?_⟩
        have hEq := compose_exact_on_subpairs (fm := fun _ => phi0 i j) (gm := fun m P =>
          f4NormalTransportZ (fun s => B i j s μ) (fun s => Φ i j s μ) (fun s => Ψ i j s μ) m P 1)
          hYo hYc h0Cont (fun q _ c hc => hSector.2.1 i j q c hc) hMove hASame h0Loc hkLoc
          (fun _ _ _ _ _ _ _ _ _ _ _ _ d q hq => rfl)
          (fun Vs Vt hVso hVsc hVs _ _ hVt hmap m P hP =>
            hkEq μ hμ Vs Vt m P hVso hVsc (hVs.trans hYSrc) (hVt.trans (hParMid i j)) hmap hP)
        simpa only [phi, f4OrientedOverlapMap, hij, hf, Bool.false_eq_true, ↓reduceIte] using hEq
      · simp only [f4EdgeDomainCompat, hij, hf, ↓reduceIte] at hC
        have hrF : isFwd j i = true := by
          have h0 := hAnti i j hij
          cases he : isFwd j i <;> simp [he, hf] at h0 ⊢
        obtain ⟨Y, hYo, hYc, hYTgt, hr, hPsi⟩ := hC
        have hYMid := hYTgt.trans (hProps j i).2.1
        have hYsec := hYMid.trans ((hProps j i).1.trans (hBigSec j i))
        have h0Maps : MapsTo (A0 i j) (O_par i j) Y := phase_maps_to_of_local_op hYo hYc hr.1
        have h0Loc := reference_in_good_sectors hSector hPhase hRef i j hYsec (hParSec i j) h0Maps
        obtain ⟨hBig, hSmall, hSrcMid, _⟩ := hFlows j i hrF
        obtain ⟨hB, hBpr, hBsk⟩ := hLift j i hrF
        obtain ⟨k, hk, hkEq, _⟩ := hReverse E R Ω (O_big j i) (O_src_big j i) (O_src j i) (O_mid j i)
          (O_tgt j i) (H j i) (Φ j i) (Ψ j i) (B j i) hR hBig hSmall hSrcMid (hProps j i).2.1 hB hBpr hBsk
        obtain ⟨_, _, _, _, _, _, _, _, hMidBig, _, _, _, hPsiAnalytic, hPhiBig, _, hPhi0, _, _, hScale, _⟩ := hBig
        have hYsrc : Y ⊆ O_src_big j i := by
          intro q hq
          have hmem := (hPhiBig 0 (Metric.mem_ball_self (zero_lt_one.trans hR)) μ hμ q (hYMid hq)).1
          rwa [hPhi0 μ hμ q (hMidBig (hYMid hq))] at hmem
        have hPsiCont : ContinuousOn (Ψ j i 1 μ) Y := fun q hq =>
          ((hPsiAnalytic (1, μ, q) ⟨h1, hμ, hYsrc hq⟩).comp
            (f := fun u : F1PhasePt => ((1 : ℂ), μ, u))
            (analyticAt_const.prod (analyticAt_const.prod analyticAt_id))).continuousAt.continuousWithinAt
        have hPsiScale : ∀ q ∈ Y, ∀ c : ℂ, c ≠ 0 →
            Ψ j i 1 μ (q.1, c • q.2) = ((Ψ j i 1 μ q).1, c • (Ψ j i 1 μ q).2) :=
          fun q hq c hc => hScale 1 h1 μ hμ q (hYsrc hq) c hc
        have hASame : ∀ q ∈ O_par i j, Ψ j i 1 μ (A0 i j q) = A i j μ q := by
          intro q hq
          apply phase_eq_of_readouts
          intro f
          simpa only [f4OrientedClassicalAction, hij, hf, Bool.false_eq_true, ↓reduceIte, f4ClassicalPullback, E0] using
            hAct i j μ hμ q hq f
        have hkLoc : f1IsSheafLocalOpMap (U j) Y (k (1, μ)) (Ψ j i 1 μ) := by
          intro Vs Vt hVso hVsc hVs hVto hVtc hVt hmap
          let V := Vs ∩ O_tgt j i
          have hVo : IsOpen V := hVso.inter hSmall.2.2.2.2.1
          have hVc : f1IsConic V := fun q hq c hc => ⟨hVsc q hq.1 c hc, hSmall.2.2.2.2.2.1 q hq.2 c hc⟩
          have hmap' : MapsTo (Ψ j i 1 μ) Vt V := fun q hq => ⟨hmap hq, (hPsi 1 h1 μ hμ q (hVt hq)).2⟩
          have hLoc := hk μ hμ V Vt hVo hVc Set.inter_subset_right hVto hVtc (hVt.trans hYMid) hmap'
          exact local_map_enlarge_source hLoc hVo hVc Set.inter_subset_left
        refine ⟨fun P => phi0 i j (k (1, μ) P), fun he => (hij he).elim,
          h4s_sheaf_comp hYo hYc h0Maps hPsiCont hPsiScale hASame hkLoc h0Loc, ?_⟩
        have hEq := compose_exact_on_subpairs (fm := fun m P =>
          f4NormalTransportZ (fun s => f1ZSmul (-1) (B j i (1 - s) μ))
            (f4RevPhi (fun s => Φ j i s μ) (fun s => Ψ j i s μ) 1)
            (f4RevPsi (fun s => Φ j i s μ) (fun s => Ψ j i s μ) 1) m P 1)
          (gm := fun _ => phi0 i j) hYo hYc hPsiCont hPsiScale h0Maps hASame hkLoc h0Loc
          (fun Vs Vt hVso hVsc hVs _ _ hVt hmap m P hP => by
            let V := Vs ∩ O_tgt j i
            have hVo : IsOpen V := hVso.inter hSmall.2.2.2.2.1
            have hVc : f1IsConic V := fun q hq c hc =>
              ⟨hVsc q hq.1 c hc, hSmall.2.2.2.2.2.1 q hq.2 c hc⟩
            have hmap' : MapsTo (Ψ j i 1 μ) Vt V :=
              fun q hq => ⟨hmap hq, (hPsi 1 h1 μ hμ q (hVt hq)).2⟩
            exact hkEq μ hμ V Vt m P hVo hVc Set.inter_subset_right (hVt.trans hYMid) hmap'
              (local_analytic_restrict hVo hVc Set.inter_subset_left hP))
          (fun _ _ _ _ _ _ _ _ _ _ _ _ d q hq => rfl)
        simpa only [phi, f4OrientedOverlapMap, hij, hf, Bool.false_eq_true, ↓reduceIte] using hEq
  choose k hk using hCases
  let op := fun i j μ => if h : μ ∈ Ω then k i j μ h else id
  refine ⟨op, ?_, ?_, ?_⟩
  · intro i μ
    by_cases hμ : μ ∈ Ω
    · simpa only [op, hμ, ↓reduceDIte] using (hk i i μ hμ).1 rfl
    · simp only [op, hμ, ↓reduceDIte]
  · intro i j μ hμ
    simpa only [op, hμ, ↓reduceDIte] using (hk i j μ hμ).2.1
  · intro i j μ hμ
    simpa only [op, hμ, ↓reduceDIte] using (hk i j μ hμ).2.2

end ProjectiveTwistorEinsteinGerms.Cards

end
