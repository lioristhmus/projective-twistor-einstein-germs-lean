module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_actual_f4_moving_input_family_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_f_4_analytic_transport_and_unit_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_f_6_tube_transport_v1
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace ProjectiveTwistorEinsteinGerms.Cards

open Set Filter Metric
open scoped Topology BigOperators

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


private theorem s6Family_of_local_cover {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {m : ℤ} {Ω : Set E} {U : Set F1PhasePt} {F : E → F1ZSym}
    (hΩ : IsOpen Ω) (hU : IsOpen U) (hUc : f1IsConic U)
    (hLoc : ∀ x0 ∈ Ω, ∃ V : Set E, IsOpen V ∧ x0 ∈ V ∧ V ⊆ Ω ∧ f4FamilyIsAnalytic m V U F) :
    f4FamilyIsAnalytic m Ω U F := by
  refine ⟨⟨hΩ, hU, hUc, fun x hx => ?_, fun r => ⟨fun x hx => ?_, fun x hx => ?_⟩⟩,
    fun S K hS hSsub hK hKsub => ?_⟩
  · obtain ⟨V, _, hxV, _, hFV⟩ := hLoc x hx
    exact hFV.1.2.2.2.1 x hxV
  · obtain ⟨V, _, hxV, _, hFV⟩ := hLoc x.1 hx.1
    exact (hFV.1.2.2.2.2 r).1 x ⟨hxV, hx.2⟩
  · obtain ⟨V, _, hxV, _, hFV⟩ := hLoc x hx
    exact (hFV.1.2.2.2.2 r).2 x hxV
  · classical
    have hdis : ∀ x ∈ S, ∃ r > 0, ∃ V : Set E,
        IsOpen V ∧ Metric.closedBall x r ⊆ V ∧ V ⊆ Ω ∧ f4FamilyIsAnalytic m V U F := by
      intro x hx
      obtain ⟨V, hV, hxV, hVΩ, hFV⟩ := hLoc x (hSsub hx)
      obtain ⟨r0, hr0, hball⟩ := Metric.isOpen_iff.mp hV x hxV
      exact ⟨r0 / 2, half_pos hr0, V, hV,
        fun y hy => hball (Metric.mem_ball.mpr (lt_of_le_of_lt (Metric.mem_closedBall.mp hy) (half_lt_self hr0))),
        hVΩ, hFV⟩
    choose r_of hr_pos V_of _ hcb_sub _ hFV_of using hdis
    have hcov : S ⊆ ⋃ x : S, Metric.ball x.1 (r_of x.1 x.2) := fun x hx =>
      Set.mem_iUnion.mpr ⟨⟨x, hx⟩, Metric.mem_ball_self (hr_pos x hx)⟩
    obtain ⟨t, htcov⟩ := hS.elim_finite_subcover (fun x : S => Metric.ball x.1 (r_of x.1 x.2))
      (fun _ => Metric.isOpen_ball) hcov
    have hPiece : ∀ x : S, ∃ M A : ℝ,
        f1DropHasUniformGevrey (S ∩ Metric.closedBall x.1 (r_of x.1 x.2)) K (fun μ => f1ToDrop m (F μ)) M A :=
      fun x => (hFV_of x.1 x.2).2 (S ∩ Metric.closedBall x.1 (r_of x.1 x.2)) K
        (hS.inter_right Metric.isClosed_closedBall)
        (fun y hy => hcb_sub x.1 x.2 hy.2) hK hKsub
    choose M_of A_of hG_of using hPiece
    set M : ℝ := ∑ x ∈ t, M_of x
    set A : ℝ := 1 + ∑ x ∈ t, A_of x
    have hM_nn : 0 ≤ M := Finset.sum_nonneg fun x _ => (hG_of x).1
    have hA_pos : 0 < A := by
      have hsum_nn : 0 ≤ ∑ x ∈ t, A_of x := Finset.sum_nonneg fun x _ => (hG_of x).2.1.le
      linarith
    refine ⟨M, A, hM_nn, hA_pos, fun s hs => ⟨hM_nn, hA_pos, fun r q hq => ?_⟩⟩
    have hmem := htcov hs; simp only [Set.mem_iUnion, exists_prop] at hmem
    rcases hmem with ⟨x, hxt, hs_ball⟩
    have hs_cb : s ∈ S ∩ Metric.closedBall x.1 (r_of x.1 x.2) := ⟨hs, Metric.ball_subset_closedBall hs_ball⟩
    have hMx : M_of x ≤ M := Finset.single_le_sum (fun y _ => (hG_of y).1) hxt
    have hAx : A_of x ≤ A := by
      have h2 : A_of x ≤ ∑ y ∈ t, A_of y := Finset.single_le_sum (fun y _ => (hG_of y).2.1.le) hxt
      linarith
    have hb := ((hG_of x).2.2 s hs_cb).2.2 r q hq
    have hApow : (A_of x) ^ r ≤ A ^ r := pow_le_pow_left₀ (hG_of x).2.1.le hAx r
    calc ‖f1ToDrop m (F s) r q.1 q.2‖
        ≤ M_of x * (A_of x) ^ r * (r.factorial : ℝ) := hb
      _ ≤ M * A ^ r * (r.factorial : ℝ) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul hMx hApow (pow_nonneg (hG_of x).2.1.le r) hM_nn) (by positivity)

private theorem s6Family_restrict {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {m : ℤ} {Ω Ω' : Set E} {U U' : Set F1PhasePt} {F : E → F1ZSym}
    (hF : f4FamilyIsAnalytic m Ω U F) (hΩ' : IsOpen Ω') (hΩsub : Ω' ⊆ Ω)
    (hU' : IsOpen U') (hUc' : f1IsConic U') (hUsub : U' ⊆ U) :
    f4FamilyIsAnalytic m Ω' U' F :=
  ⟨⟨hΩ', hU', hUc', fun x hx d hd q hq => hF.1.2.2.2.1 x (hΩsub hx) d hd q (hUsub hq),
    fun r => ⟨fun x hx => (hF.1.2.2.2.2 r).1 x ⟨hΩsub hx.1, hUsub hx.2⟩,
      fun x hx q hq c hc => (hF.1.2.2.2.2 r).2 x (hΩsub hx) q (hUsub hq) c hc⟩⟩,
   fun S K hS hSsub hK hKsub => hF.2 S K hS (hSsub.trans hΩsub) hK (hKsub.trans hUsub)⟩


private theorem restrict_flow_parameters {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {D : Set ℂ} {Ω Ω' : Set E} {S T Big : Set F1PhasePt}
    {H : ℂ → E → F1PhasePt → ℂ} {Φ Ψ : ℂ → E → F1PhasePt → F1PhasePt}
    (hFlow : f4IsClassicalTubeFlow D Ω S T Big H Φ Ψ)
    (hΩ' : IsOpen Ω') (hsub : Ω' ⊆ Ω) :
    f4IsClassicalTubeFlow D Ω' S T Big H Φ Ψ := by
  rcases hFlow with ⟨hD,_,hS,hSc,hT,hTc,hB,hBc,hTB,hH,hHom,hΦ,hΨ,hLeft,hRight,hΦ0,hΨ0,hΦc,hΨc,hODE⟩
  refine ⟨hD,hΩ',hS,hSc,hT,hTc,hB,hBc,hTB,hH.mono (prod_mono Subset.rfl (prod_mono hsub Subset.rfl)),
    fun a ha μ hμ => hHom a ha μ (hsub hμ),
    hΦ.mono (prod_mono Subset.rfl (prod_mono hsub Subset.rfl)),
    hΨ.mono (prod_mono Subset.rfl (prod_mono hsub Subset.rfl)),
    fun a ha μ hμ => hLeft a ha μ (hsub hμ),fun a ha μ hμ => hRight a ha μ (hsub hμ),
    fun μ hμ => hΦ0 μ (hsub hμ),fun μ hμ => hΨ0 μ (hsub hμ),
    fun a ha μ hμ => hΦc a ha μ (hsub hμ),fun a ha μ hμ => hΨc a ha μ (hsub hμ),
    fun a ha μ hμ => hODE a ha μ (hsub hμ)⟩

set_option maxHeartbeats 900000 in
theorem S_9_7_actual_f4_moving_input_family_v1_v1
    (hF4 : T_f_4_analytic_transport_and_unit_v1) (hF6 : T_f_6_tube_transport_v1) :
    T_9_7_actual_f4_moving_input_family_v1 := by
  constructor
  · intro E _ _ _ D Ω Θ Src Big X W H Φ Ψ B hFlow hInv hB hBH hΘ hΘΩ hX hXc hXS
      hW hWc hWB hMap m P hP
    obtain ⟨hDT,_hΩ,_hS,_hSc,_hTo,_hTc,hBig,hBigc,_hSub,hH,hHom,hΦ,hΨ,_hLP,hRP,
      hΦ0,hΨ0,hΦs,hΨs,hODE⟩ := hFlow
    let Ωext := D ×ˢ Θ
    let Hr := fun s (x : ℂ × E) q => H s x.2 q
    let Φr := fun s (x : ℂ × E) q => Φ s x.2 q
    let Ψr := fun s (x : ℂ × E) q => Ψ s x.2 q
    let Br := fun s (x : ℂ × E) => B s x.2
    have hΩext : IsOpen Ωext := hDT.1.prod hΘ
    let p := fun x : ℂ × (ℂ × E) × F1PhasePt => (x.1,x.2.1.2,x.2.2)
    have hp (x : ℂ × (ℂ × E) × F1PhasePt) : AnalyticAt ℂ p x :=
      analyticAt_fst.prod (((analyticAt_snd.comp analyticAt_fst).comp analyticAt_snd).prod
        (analyticAt_snd.comp analyticAt_snd))
    have hReindex {F : (ℂ × E × F1PhasePt) → F1PhasePt} {U : Set F1PhasePt}
        (hF : AnalyticOnNhd ℂ F (D ×ˢ Ω ×ˢ U)) :
        AnalyticOnNhd ℂ (F ∘ p) (D ×ˢ Ωext ×ˢ U) := fun x hx =>
      (hF (p x) ⟨hx.1,hΘΩ hx.2.1.2,hx.2.2⟩).comp (hp x)
    have hHr : AnalyticOnNhd ℂ (fun x : ℂ × (ℂ × E) × F1PhasePt => Hr x.1 x.2.1 x.2.2)
        (D ×ˢ Ωext ×ˢ Big) :=
      fun x hx => (hH (p x) ⟨hx.1,hΘΩ hx.2.1.2,hx.2.2⟩).comp (hp x)
    have hΩmem {y : ℂ × E} (hy : y ∈ Ωext) : y.2 ∈ Ω := hΘΩ hy.2
    have hExt : f4IsClassicalTubeFlow D Ωext X ∅ Big Hr Φr Ψr := by
      refine ⟨hDT,hΩext,hX,hXc,isOpen_empty,fun _ h => h.elim,hBig,hBigc,empty_subset _,
        hHr,(fun s hs y hy => hHom s hs y.2 (hΩmem hy)),hReindex hΦ,
        (hReindex hΨ).mono (prod_mono Subset.rfl (prod_mono Subset.rfl hXS)),
        (fun _ _ _ _ _ h => h.elim),
        (fun a ha y hy q hq => hRP a ha y.2 (hΩmem hy) q (hXS hq)),
        (fun y hy => hΦ0 y.2 (hΩmem hy)),(fun y hy q hq => hΨ0 y.2 (hΩmem hy) q (hXS hq)),
        (fun a ha y hy => hΦs a ha y.2 (hΩmem hy)),
        (fun a ha y hy q hq => hΨs a ha y.2 (hΩmem hy) q (hXS hq)),
        (fun a ha y hy => hODE a ha y.2 (hΩmem hy))⟩
    let project := fun x : ℂ × (ℂ × E) => (x.1,x.2.2)
    have hProject : MapsTo project (D ×ˢ Ωext) (D ×ˢ Ω) :=
      fun _ hx => ⟨hx.1,hΘΩ hx.2.2⟩
    have hBr : f4FamilyIsAnalytic 1 (D ×ˢ Ωext) Big (fun x : ℂ × (ℂ × E) => Br x.1 x.2) :=
      reindex_family (g := project) (P := fun x : ℂ × E => B x.1 x.2) (hDT.1.prod hΩext)
        hProject (fun _ _ => analyticAt_fst.prod (analyticAt_snd.comp analyticAt_snd)) hB
    have hF := hF4.2.2.2.2.2.2.2.2 (ℂ × E) D Ωext X Big Hr Φr Ψr Br hExt
      (fun a ha y hy q hq hmap => hInv a ha y.2 (hΩmem hy) q hq (hXS hmap))
      hBr (fun a ha y hy => hBH a ha y.2 (hΩmem hy))
    exact hF.1 (ℂ × E) m Ωext Prod.fst id W P hΩext (fun _ _ => analyticAt_fst)
      analyticOnNhd_id (fun _ hy => ⟨hy.1,hy⟩) hW hWc hWB
      (fun y hy q hq => hMap y.1 hy.1 y.2 hy.2 hq) hP
  · intro E _ _ _ R Ω Θ Big Src Rev Tgt Inv W H Φ Ψ B D hFlow hFlowRI hGuard hIT
      hB hBH hΘ hΘΩ hW hWc hWT hMap m P hP
    have hFlowΘ := restrict_flow_parameters hFlow hΘ hΘΩ
    obtain ⟨hDT,_hΩ,_hS,_hSc,hTo,hTc,_hBig,_hBigc,hTB,_hH,_hHom,_hΦ,_hΨ,_hLP,_hRP,
      hΦ0,_hΨ0,_hΦs,_hΨs,_hODE⟩ := hFlow
    have hInvO : IsOpen Inv := hFlowRI.2.2.2.2.1
    have hInvC : f1IsConic Inv := hFlowRI.2.2.2.2.2.1
    have hFlowRIΘ := restrict_flow_parameters hFlowRI hΘ hΘΩ
    have hBT := s6Family_restrict hB (hDT.1.prod hΘ) (fun _ hx => ⟨hx.1,hΘΩ hx.2⟩) hTo hTc hTB
    apply s6Family_of_local_cover (hDT.1.prod hΘ) hW hWc
    intro x hx
    let a₀ := x.1
    let δ := (R - ‖a₀‖) / 4
    let N := ball a₀ δ
    let Ds := s6RevTimeDom R a₀
    obtain ⟨hδ,hDs,hNA,hNT,hSub⟩ := s6RevTimeDom_props hx.1
    let Hr := fun s (z : ℂ × E) q => -H (z.1-s) z.2 q
    let Φr := fun s (z : ℂ × E) => f4RevPhi (fun t => Φ t z.2) (fun t => Ψ t z.2) z.1 s
    let Ψr := fun s (z : ℂ × E) => f4RevPsi (fun t => Φ t z.2) (fun t => Ψ t z.2) z.1 s
    let Br := fun s (z : ℂ × E) => f1ZSmul (-1) (B (z.1-s) z.2)
    have hFr : f4IsClassicalTubeFlow Ds (N ×ˢ Θ) Inv ∅ Tgt Hr Φr Ψr ∧
        (∀ s ∈ Ds, ∀ z ∈ N ×ˢ Θ, ∀ q ∈ Tgt, Φr s z q ∈ Inv → Ψr s z (Φr s z q) = q) :=
      hF6.2.2.2.2.1 E R Θ Big Src Rev Tgt Inv Inv H Φ Ψ a₀ hFlowΘ hFlowRIΘ
        (fun a ha μ hμ _ hq => (hGuard a ha μ (hΘΩ hμ)).1 hq) hInvO hInvC hIT
        (fun a ha μ hμ _ hq => (hGuard a ha μ (hΘΩ hμ)).2 hq) hx.1
    let g := fun y : ℂ × (ℂ × E) => (y.2.1-y.1,y.2.2)
    have hg : AnalyticOnNhd ℂ g (Ds ×ˢ (N ×ˢ Θ)) := fun _ _ =>
      ((analyticAt_fst.comp analyticAt_snd).sub analyticAt_fst).prod (analyticAt_snd.comp analyticAt_snd)
    have hMapg : MapsTo g (Ds ×ˢ (N ×ˢ Θ)) (D ×ˢ Θ) := fun _ h =>
      ⟨hSub _ h.2.1 _ h.1,h.2.2⟩
    have hBg : f4FamilyIsAnalytic 1 (Ds ×ˢ (N ×ˢ Θ)) Tgt
        (fun y : ℂ × (ℂ × E) => B (g y).1 (g y).2) :=
      reindex_family (g := g) (P := fun x : ℂ × E => B x.1 x.2)
        (hDs.1.prod (isOpen_ball.prod hΘ)) hMapg hg hBT
    have hBr : f4FamilyIsAnalytic 1 (Ds ×ˢ (N ×ˢ Θ)) Tgt (fun y : ℂ × (ℂ × E) => Br y.1 y.2) :=
      smul_family (-1) hBg
    have hBH' : ∀ s ∈ Ds, ∀ z ∈ N ×ˢ Θ, ∀ q ∈ Tgt, f1Principal 1 (Br s z) q = Hr s z q := by
      intro s hs z hz q hq
      simp only [Br,Hr,f1Principal,f1ZSmul,neg_one_mul]
      exact congrArg Neg.neg (hBH (z.1-s) (hSub _ hz.1 _ hs) _ (hΘΩ hz.2) q (hTB hq))
    have hAt (a : ℂ) {μ : E} (hμ : μ ∈ Θ) {q : F1PhasePt} (hq : q ∈ Tgt) :
        Φr a (a,μ) q = Ψ a μ q := by
      change Ψ a μ (Φ (a-a) μ q) = Ψ a μ q
      rw [sub_self,hΦ0 μ (hΘΩ hμ) q (hTB hq)]
    have hNΘ : IsOpen (N ×ˢ Θ) := isOpen_ball.prod hΘ
    have hP' : f4FamilyIsAnalytic m (N ×ˢ Θ) Inv P :=
      s6Family_restrict hP hNΘ (fun _ h => ⟨hNA h.1,h.2⟩) hInvO hInvC Subset.rfl
    have hF := hF4.2.2.2.2.2.2.2.2 (ℂ × E) Ds (N ×ˢ Θ) Inv Tgt Hr Φr Ψr Br
      hFr.1 hFr.2 hBr hBH'
    refine ⟨N ×ˢ Θ,hNΘ,⟨mem_ball_self hδ,hx.2⟩,fun _ h => ⟨hNA h.1,h.2⟩,?_⟩
    exact hF.1 (ℂ × E) m (N ×ˢ Θ) Prod.fst id W P hNΘ
      (fun _ _ => analyticAt_fst) analyticOnNhd_id (fun _ h => ⟨hNT h.1,h⟩)
      hW hWc hWT
      (fun z hz q hq => (hAt z.1 hz.2 (hWT hq)).symm ▸ hMap z.1 (hNA hz.1) z.2 hz.2 hq) hP'

end ProjectiveTwistorEinsteinGerms.Cards
