module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_stored_sheaf_inverses_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_sheaf_comparison_by_parent_v1
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.FDeriv.Congr

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open Set
open scoped Topology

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

private lemma local_analytic_restrict {m : ℤ} {U V : Set F1PhasePt} {P : F1ZSym}
    (hOV : IsOpen V) (hCV : f1IsConic V) (hsub : V ⊆ U) (hP : f1ZIsAnalytic m U P) :
    f1ZIsAnalytic m V P :=
  ⟨fun d hd q hq => hP.1 d hd q (hsub hq), hOV, hCV,
   fun r => ⟨(hP.2.2.2.1 r).1.mono hsub, fun q hq c hc => (hP.2.2.2.1 r).2 q (hsub hq) c hc⟩,
   fun K hK hKV => hP.2.2.2.2 K hK (hKV.trans hsub)⟩

theorem S_9_7_stored_sheaf_inverses_v1_v1 (hCompare : T_9_7_sheaf_comparison_by_parent_v1) :
    T_9_7_stored_sheaf_inverses_v1 := by
  intro U D V F G A AInv Fm Gm hUo hUc hUs hDo hDc hVo hVc hVU
    hCont hScale hMap hMapInv hInv hF hG hFe hGe hRaw X Y hXo hXc hX hYo hYc hY hYX m P hP
  have hComp := h4s_sheaf_comp hDo hDc hMapInv hCont hScale hInv hF hG
  have hId : f1IsSheafLocalOpMap U V id id := by
    intro Vs Vt hVsO hVsC hVs hVtO hVtC hVt hM
    refine ⟨fun P Q h d q hq => h d q (hM hq), fun _ _ _ => rfl,
      fun _ _ _ _ _ => rfl, fun _ _ _ _ _ => rfl, ?_, fun _ _ _ _ _ _ _ _ _ => rfl,
      fun _ _ _ _ _ _ => rfl⟩
    intro n Q hQ
    exact ⟨local_analytic_restrict hVtO hVtC hM hQ, fun _ _ => rfl⟩
  have hGlob : ∀ n Q, f1ZIsAnalytic n U Q → f1ZEqOn V (G (F Q)) Q := by
    intro n Q hQ
    have hLeft := hF U D hUo hUc Subset.rfl hDo hDc Subset.rfl hMap
    have hRight := hG D V hDo hDc Subset.rfl hVo hVc Subset.rfl hMapInv
    have hFq := hFe n Q hQ
    have hFana := h4s_f1ZIsAnalytic_congr (hLeft.2.2.2.2.1 n Q hQ).1 hFq
    intro d q hq
    exact (hRight.1 _ _ hFq d q hq).trans ((hGe n (Fm n Q) hFana d q hq).trans (hRaw n Q hQ d q hq))
  exact hCompare U V id _ id hUo hUc hUs continuous_id.continuousOn
    (fun _ _ _ _ => rfl) hComp hId hGlob X Y hXo hXc hX hYo hYc hY hYX m P hP

end ProjectiveTwistorEinsteinGerms.Cards

end
