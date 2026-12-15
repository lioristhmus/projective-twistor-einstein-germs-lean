module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_stored_reverse_flow_sheaf_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_f_1_local_model_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_f_6_tube_transport_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_actual_endpoint_sheaf_transport_v1
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open Set
open scoped Topology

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

/-- Helper: pullback a `f4FamilyIsAnalytic` family along an analytic parameter map `g : Ω' → Ω`. -/
private theorem s6Family_comp {E E' : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup E'] [NormedSpace ℂ E']
    {m : ℤ} {Ω : Set E} {Ω' : Set E'} {U : Set F1PhasePt} {F : E → F1ZSym} {g : E' → E}
    (hF : f4FamilyIsAnalytic m Ω U F) (hΩ' : IsOpen Ω')
    (hg_ana : AnalyticOnNhd ℂ g Ω') (hg_map : ∀ x ∈ Ω', g x ∈ Ω) :
    f4FamilyIsAnalytic m Ω' U (fun x => F (g x)) := by
  refine ⟨⟨hΩ', hF.1.2.1, hF.1.2.2.1, fun x hx d hd q hq => hF.1.2.2.2.1 (g x) (hg_map x hx) d hd q hq,
    fun r => ⟨fun x hx => ((hF.1.2.2.2.2 r).1 (g x.1, x.2) ⟨hg_map x.1 hx.1, hx.2⟩).comp
        (f := fun y : E' × F1PhasePt => (g y.1, y.2))
        (((hg_ana x.1 hx.1).comp ((ContinuousLinearMap.fst ℂ E' F1PhasePt).analyticAt x)).prod
          ((ContinuousLinearMap.snd ℂ E' F1PhasePt).analyticAt x)),
      fun x hx => (hF.1.2.2.2.2 r).2 (g x) (hg_map x hx)⟩⟩,
    fun S K hS hSsub hK hKsub => ?_⟩
  have hcont : ContinuousOn g S := fun x hx => (hg_ana x (hSsub hx)).continuousAt.continuousWithinAt
  obtain ⟨M, A, hG⟩ := hF.2 (g '' S) K (hS.image_of_continuousOn hcont)
    (Set.image_subset_iff.mpr fun x hx => hg_map x (hSsub hx)) hK hKsub
  exact ⟨M, A, hG.1, hG.2.1, fun x hx => hG.2.2 (g x) ⟨x, hx, rfl⟩⟩

/-- Helper: pointwise `f1ZIsAnalytic` from `f4FamilyIsAnalytic`. -/
private theorem s6Family_eval {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {m : ℤ} {Ω : Set E} {U : Set F1PhasePt} {F : E → F1ZSym}
    (hF : f4FamilyIsAnalytic m Ω U F) {x : E} (hx : x ∈ Ω) :
    f1ZIsAnalytic m U (F x) := by
  refine ⟨hF.1.2.2.2.1 x hx, hF.1.2.1, hF.1.2.2.1,
    fun r => ⟨fun q hq => ((hF.1.2.2.2.2 r).1 (x, q) ⟨hx, hq⟩).comp
        (f := fun z : F1PhasePt => (x, z)) (analyticAt_const.prod analyticAt_id),
      (hF.1.2.2.2.2 r).2 x hx⟩,
    fun K hK hKU => ?_⟩
  obtain ⟨M, A, hG⟩ := hF.2 {x} K isCompact_singleton (Set.singleton_subset_iff.mpr hx) hK hKU
  exact ⟨M, A, hG.2.2 x rfl⟩

private theorem s6Family_smul {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {m : ℤ} {Ω : Set E} {U : Set F1PhasePt} (c : ℂ) {F : E → F1ZSym}
    (hF : f4FamilyIsAnalytic m Ω U F) :
    f4FamilyIsAnalytic m Ω U (fun x => f1ZSmul c (F x)) := by
  refine ⟨⟨hF.1.1, hF.1.2.1, hF.1.2.2.1,
    fun x hx d hd q hq => by
      dsimp only; unfold f1ZSmul
      rw [hF.1.2.2.2.1 x hx d hd q hq, mul_zero],
    fun r => ⟨fun x hx => analyticAt_const.mul ((hF.1.2.2.2.2 r).1 x hx),
      fun x hx q hq lam hlam => by
        dsimp only [f1ZPiece, f1ZSmul]
        have h1 := (hF.1.2.2.2.2 r).2 x hx q hq lam hlam
        dsimp only [f1ZPiece] at h1
        rw [h1]; ring⟩⟩,
    fun S K hS hSsub hK hKsub => ?_⟩
  obtain ⟨M, A, h1⟩ := hF.2 S K hS hSsub hK hKsub
  refine ⟨‖c‖ * M, A, mul_nonneg (norm_nonneg c) h1.1, h1.2.1, fun x hx =>
    ⟨mul_nonneg (norm_nonneg c) h1.1, h1.2.1, fun r q hq => ?_⟩⟩
  change ‖c * F x (m - r) q.1 q.2‖ ≤ _
  rw [norm_mul, mul_assoc, mul_assoc]
  have hb : ‖F x (m - r) q.1 q.2‖ ≤ M * (A ^ r * (r.factorial : ℝ)) := by
    have h0 := (h1.2.2 x hx).2.2 r q hq
    dsimp only [f1ToDrop] at h0
    linarith
  exact mul_le_mul_of_nonneg_left hb (norm_nonneg c)

private def s6RevTimeDom (R_a : ℝ) (a0 : ℂ) : Set ℂ :=
  {s : ℂ | ∃ σ ∈ Set.Icc (0 : ℝ) 1, ‖s - (σ : ℂ) * a0‖ < (R_a - ‖a0‖) / 2}

private theorem s6RevTimeDom_props {R_a : ℝ} {a0 : ℂ} (ha0 : a0 ∈ Metric.ball (0 : ℂ) R_a) :
    let δ_a : ℝ := (R_a - ‖a0‖) / 4
    let D_s : Set ℂ := s6RevTimeDom R_a a0
    0 < δ_a ∧ f4IsStarTimeDom D_s ∧ Metric.ball a0 δ_a ⊆ Metric.ball (0 : ℂ) R_a ∧
    Metric.ball a0 δ_a ⊆ D_s ∧
    ∀ a ∈ Metric.ball a0 δ_a, ∀ s ∈ D_s, a - s ∈ Metric.ball (0 : ℂ) R_a := by
  intro δ_a D_s
  have hlt : ‖a0‖ < R_a := by simpa [Metric.mem_ball, dist_zero_right] using ha0
  have hδ : 0 < δ_a := by dsimp only [δ_a]; linarith
  have hEq : D_s = ⋃ σ : {σ : ℝ // σ ∈ Set.Icc (0 : ℝ) 1}, Metric.ball ((σ.1 : ℂ) * a0) ((R_a - ‖a0‖) / 2) := by
    ext s; simp [D_s, s6RevTimeDom, Metric.mem_ball, dist_eq_norm]
  refine ⟨hδ, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · rw [hEq]; exact isOpen_iUnion fun _ => Metric.isOpen_ball
  · exact ⟨0, ⟨le_rfl, zero_le_one⟩, by simp; linarith⟩
  · rintro s ⟨σ, hσ, hs⟩ lam hlam
    refine ⟨lam * σ, ⟨mul_nonneg hlam.1 hσ.1, by nlinarith [hlam.1, hlam.2, hσ.1, hσ.2]⟩, ?_⟩
    have hEq1 : (lam : ℂ) * s - ((lam * σ : ℝ) : ℂ) * a0 = (lam : ℂ) * (s - (σ : ℂ) * a0) := by push_cast; ring
    rw [hEq1, norm_mul, Complex.norm_real, Real.norm_of_nonneg hlam.1]
    calc lam * ‖s - (σ : ℂ) * a0‖ ≤ 1 * ‖s - (σ : ℂ) * a0‖ := mul_le_mul_of_nonneg_right hlam.2 (norm_nonneg _)
      _ = ‖s - (σ : ℂ) * a0‖ := one_mul _
      _ < (R_a - ‖a0‖) / 2 := hs
  · intro a ha
    rw [Metric.mem_ball, dist_eq_norm] at ha ⊢
    rw [sub_zero]
    calc ‖a‖ = ‖a0 + (a - a0)‖ := by ring_nf
      _ ≤ ‖a0‖ + ‖a - a0‖ := norm_add_le _ _
      _ < ‖a0‖ + δ_a := by linarith
      _ < R_a := by dsimp only [δ_a]; linarith
  · intro a ha
    refine ⟨1, ⟨zero_le_one, le_rfl⟩, ?_⟩
    rw [Metric.mem_ball, dist_eq_norm] at ha
    simp only [Complex.ofReal_one, one_mul]; dsimp only [δ_a] at ha; linarith
  · rintro a ha s ⟨σ, hσ, hs⟩
    rw [Metric.mem_ball, dist_eq_norm] at ha ⊢
    rw [sub_zero]
    have hEq1 : a - s = (((1 - σ : ℝ) : ℂ) * a0 + (a - a0)) - (s - (σ : ℂ) * a0) := by push_cast; ring
    rw [hEq1]
    have h1 : ‖((1 - σ : ℝ) : ℂ) * a0‖ ≤ ‖a0‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith [hσ.2])]
      calc (1 - σ) * ‖a0‖ ≤ 1 * ‖a0‖ := mul_le_mul_of_nonneg_right (by linarith [hσ.1]) (norm_nonneg _)
        _ = ‖a0‖ := one_mul _
    calc ‖(((1 - σ : ℝ) : ℂ) * a0 + (a - a0)) - (s - (σ : ℂ) * a0)‖
        ≤ ‖((1 - σ : ℝ) : ℂ) * a0 + (a - a0)‖ + ‖s - (σ : ℂ) * a0‖ := norm_sub_le _ _
      _ ≤ (‖((1 - σ : ℝ) : ℂ) * a0‖ + ‖a - a0‖) + ‖s - (σ : ℂ) * a0‖ := by linarith [norm_add_le (((1 - σ : ℝ) : ℂ) * a0) (a - a0)]
      _ < (‖a0‖ + δ_a) + (R_a - ‖a0‖) / 2 := by linarith
      _ < R_a := by dsimp only [δ_a]; linarith

theorem S_9_7_stored_reverse_flow_sheaf_v1_v1
    (hF1 : T_f_1_local_model_v1) (hF6 : T_f_6_tube_transport_v1)
    (hSheaf : T_9_7_actual_endpoint_sheaf_transport_v1) :
    T_9_7_stored_reverse_flow_sheaf_v1 := by
  intro E _ _ _ R Ω O_big O_src_big O_src O_mid O_tgt H Φ Ψ B
    hR hBig hSmall hSrcMid hTgtMid hB hBpr hBsk M PhiRev PsiRev Brev
  have h1 : (1 : ℂ) ∈ Metric.ball (0 : ℂ) R := by simpa [Metric.mem_ball] using hR
  obtain ⟨hδ, hTime, _, hTimeMem, hDiffMem⟩ := s6RevTimeDom_props h1
  have ha : (1 : ℂ) ∈ Metric.ball (1 : ℂ) ((R - ‖(1 : ℂ)‖) / 4) := Metric.mem_ball_self hδ
  let D_s := s6RevTimeDom R 1
  have hDS : (1 : ℂ) ∈ D_s := hTimeMem ha
  let Hrev := fun (s : ℂ) (x : ℂ × E) q => -(H (x.1 - s) x.2 q)
  have hSmallFields := hSmall
  have hBigFields := hBig
  obtain ⟨_, hΩ, _, _, hTgtOpen, hTgtConic, _, _, _, _, _, _, _, hFwd, _⟩ := hSmallFields
  obtain ⟨_, _, _, _, hMidOpen, hMidConic, _, _, hMidBig, _, _, _, _, _, _, hZero, _⟩ := hBigFields
  have hTgtMap : ∀ a ∈ Metric.ball (0 : ℂ) R, ∀ μ ∈ Ω, MapsTo (Φ a μ) O_tgt O_src :=
    fun a ha' μ hμ q hq => (hFwd a ha' μ hμ q hq).1
  have hRevPair := hF6.2.2.2.2.1 E R Ω O_big O_src_big O_src O_mid O_tgt O_tgt H Φ Ψ 1
    hBig hSmall hSrcMid hTgtOpen hTgtConic hTgtMid hTgtMap h1
  have hFlow : f4IsClassicalTubeFlow D_s M O_tgt ∅ O_mid Hrev PhiRev PsiRev := by
    simpa only [M, Hrev, D_s, s6RevTimeDom, PhiRev, PsiRev, norm_one] using hRevPair.1
  have hLeft : ∀ s ∈ D_s, ∀ x ∈ M, ∀ q ∈ O_mid,
      PhiRev s x q ∈ O_tgt → PsiRev s x (PhiRev s x q) = q := by
    simpa only [M, D_s, s6RevTimeDom, PhiRev, PsiRev, norm_one] using hRevPair.2
  have hDiff : ∀ s ∈ D_s, ∀ x ∈ M, x.1 - s ∈ Metric.ball (0 : ℂ) R := by
    intro s hs x hx
    exact hDiffMem x.1 (by simpa only [norm_one] using hx.1) s hs
  have hB_mid := s6Family_restrict hB (Metric.isOpen_ball.prod hΩ) Subset.rfl
    hMidOpen hMidConic hMidBig
  have hBrev : f4FamilyIsAnalytic 1 (D_s ×ˢ M) O_mid (fun x => Brev x.1 x.2) :=
    s6Family_smul (-1) (s6Family_comp hB_mid
      (hTime.1.prod (Metric.isOpen_ball.prod hΩ))
      (fun y _ => ((analyticAt_fst.comp analyticAt_snd).sub analyticAt_fst).prod
        (analyticAt_snd.comp analyticAt_snd))
      (fun y hy => ⟨hDiff y.1 hy.1 y.2 hy.2, hy.2.2⟩))
  have hPr : ∀ s ∈ D_s, ∀ x ∈ M, ∀ q ∈ O_mid,
      f1Principal 1 (Brev s x) q = Hrev s x q := by
    intro s hs x hx q hq
    have hp := hBpr (x.1 - s) (hDiff s hs x hx) x.2 hx.2 q (hMidBig hq)
    unfold f1Principal at hp
    unfold f1Principal Brev Hrev f1ZSmul
    rw [hp]; ring
  have hSk : ∀ s ∈ D_s, ∀ x ∈ M,
      f1ZEqOn O_mid (f1ZAdjoint 1 (Brev s x)) (f1ZSmul (-1) (Brev s x)) := by
    intro s hs x hx
    have ht := hDiff s hs x hx
    have hAna := s6Family_eval hB_mid (x := (x.1 - s, x.2)) ⟨ht, hx.2⟩
    have hAdj := hF1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 1 O_mid
      hMidOpen hMidConic (-1) (B (x.1 - s) x.2) (fun r => (hAna.2.2.2.1 r).1)
    intro d q hq
    dsimp only [Brev]
    rw [hAdj d q hq]
    unfold f1ZSmul
    rw [show f1ZAdjoint 1 (B (x.1 - s) x.2) d q.1 q.2 =
      (-1 : ℂ) * B (x.1 - s) x.2 d q.1 q.2 from hBsk (x.1 - s) ht x.2 hx.2 d q (hMidBig hq)]
  obtain ⟨k, hkLoc, hkEq, hkFam⟩ := hSheaf (ℂ × E) D_s M O_tgt O_mid Hrev PhiRev PsiRev Brev
    hDS hFlow hLeft hBrev hPr hSk
  have hmem : ∀ μ ∈ Ω, ((1 : ℂ), μ) ∈ M := fun μ hμ => ⟨by simpa using ha, hμ⟩
  have hEnd : ∀ μ ∈ Ω, EqOn (PhiRev 1 (1, μ)) (Ψ 1 μ) O_mid := by
    intro μ hμ q hq
    change Ψ 1 μ (Φ (1 - 1) μ q) = Ψ 1 μ q
    rw [sub_self, hZero μ hμ q (hMidBig hq)]
  refine ⟨k, ?_, ?_, hkFam⟩
  · intro μ hμ V_src V_tgt hOs hCs hVs hOt hCt hVt hMaps
    have hMaps' : MapsTo (PhiRev 1 (1, μ)) V_tgt V_src :=
      fun q hq => (hEnd μ hμ (hVt hq)).symm ▸ hMaps hq
    obtain ⟨hCongr, hOne, hAdd, hSmul, hSym, hProd, hAdj⟩ :=
      hkLoc (1, μ) (hmem μ hμ) V_src V_tgt hOs hCs hVs hOt hCt hVt hMaps'
    refine ⟨hCongr, hOne, hAdd, hSmul, ?_, hProd, hAdj⟩
    intro m P hP
    exact ⟨(hSym m P hP).1, fun q hq => ((hSym m P hP).2 q hq).trans
      (congrArg (f1Principal m P) (hEnd μ hμ (hVt hq)))⟩
  · intro μ hμ V_src V_tgt m P hOs hCs hVs hVt hMaps hP
    exact hkEq (1, μ) (hmem μ hμ) V_src V_tgt m P hOs hCs hVs hVt
      (fun q hq => (hEnd μ hμ (hVt hq)).symm ▸ hMaps hq) hP

end ProjectiveTwistorEinsteinGerms.Cards

end
