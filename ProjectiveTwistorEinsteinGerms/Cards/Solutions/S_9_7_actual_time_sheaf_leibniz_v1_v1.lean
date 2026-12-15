module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_actual_time_sheaf_leibniz_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_f_6_tube_transport_v1
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Complex.Liouville

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open Set Filter Metric
open scoped Topology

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

private theorem s6Family_congr {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {m : ℤ} {Ω : Set E} {U : Set F1PhasePt} {F G : E → F1ZSym}
    (hF : f4FamilyIsAnalytic m Ω U F) (hFG : ∀ x ∈ Ω, f1ZEqOn U (F x) (G x)) :
    f4FamilyIsAnalytic m Ω U G := by
  refine ⟨⟨hF.1.1, hF.1.2.1, hF.1.2.2.1,
    fun x hx d hd q hq => by rw [← hFG x hx d q hq]; exact hF.1.2.2.2.1 x hx d hd q hq,
    fun r => ⟨fun x hx => ((hF.1.2.2.2.2 r).1 x hx).congr
        (Filter.eventually_of_mem ((hF.1.1.prod hF.1.2.1).mem_nhds hx) fun y hy => hFG y.1 hy.1 (m - r) y.2 hy.2),
      fun x hx q hq c hc => by
        unfold f1ZPiece
        rw [← hFG x hx (m - r) (q.1, c • q.2) (hF.1.2.2.1 q hq c hc), ← hFG x hx (m - r) q hq]
        exact (hF.1.2.2.2.2 r).2 x hx q hq c hc⟩⟩,
    fun S K hS hSsub hK hKsub => ?_⟩
  obtain ⟨M, A, hG⟩ := hF.2 S K hS hSsub hK hKsub
  refine ⟨M, A, hG.1, hG.2.1, fun x hx => ⟨hG.1, hG.2.1, fun r q hq => ?_⟩⟩
  change ‖G x (m - r) q.1 q.2‖ ≤ _
  rw [← hFG x (hSsub hx) (m - r) q (hKsub hq)]
  exact (hG.2.2 x hx).2.2 r q hq


private theorem s6JointDeriv_analyticOnNhd {D : Set ℂ} {U : Set F1PhasePt}
    (hD : IsOpen D) (hU : IsOpen U) {F : ℂ × F1PhasePt → ℂ} (hF : AnalyticOnNhd ℂ F (D ×ˢ U)) :
    AnalyticOnNhd ℂ (fun x : ℂ × F1PhasePt => deriv (fun τ => F (τ, x.2)) x.1) (D ×ˢ U) := by
  have hEq : Set.EqOn (fun x : ℂ × F1PhasePt => deriv (fun τ => F (τ, x.2)) x.1)
      (fun x : ℂ × F1PhasePt => fderiv ℂ F x (1, 0)) (D ×ˢ U) := by
    intro x hx
    have hι : HasDerivAt (fun τ : ℂ => (τ, x.2)) (1, 0) x.1 :=
      ((hasFDerivAt_id x.1).prodMk (hasFDerivAt_const x.2 x.1)).hasDerivAt
    exact ((hF x hx).differentiableAt.hasFDerivAt.comp_hasDerivAt x.1 hι).deriv
  have hAna : AnalyticOnNhd ℂ (fun x : ℂ × F1PhasePt => fderiv ℂ F x (1, 0)) (D ×ˢ U) :=
    fun x hx => ((ContinuousLinearMap.apply ℂ ℂ ((1 : ℂ), (0 : F1PhasePt))).analyticAt _).comp (hF x hx).fderiv
  exact fun x hx => (hAna x hx).congr (Filter.eventually_of_mem ((hD.prod hU).mem_nhds hx) fun y hy => (hEq hy).symm)


private theorem s6Family_deriv {D : Set ℂ} {U : Set F1PhasePt} {m : ℤ} {P : ℂ → F1ZSym}
    (hP : f4FamilyIsAnalytic m D U P) :
    f4FamilyIsAnalytic m D U (fun a d y p => deriv (fun τ => P τ d y p) a) := by
  have hD := hP.1.1; have hU := hP.1.2.1; have hUc := hP.1.2.2.1
  refine ⟨⟨hD, hU, hUc, fun a ha d hd q hq => ?_, fun r => ⟨?_, fun a ha q hq c hc => ?_⟩⟩,
    fun S K hS hSsub hK hKsub => ?_⟩
  · dsimp only
    have hev : (fun τ => P τ d q.1 q.2) =ᶠ[𝓝 a] fun _ => (0 : ℂ) :=
      Filter.eventually_of_mem (hD.mem_nhds ha) fun τ hτ => hP.1.2.2.2.1 τ hτ d hd q hq
    rw [hev.deriv_eq]; simp
  · exact s6JointDeriv_analyticOnNhd hD hU (hP.1.2.2.2.2 r).1
  · dsimp only [f1ZPiece]
    have hev : (fun τ => P τ (m - (r : ℤ)) q.1 (c • q.2)) =ᶠ[𝓝 a]
        fun τ => c ^ (m - (r : ℤ)) * P τ (m - (r : ℤ)) q.1 q.2 :=
      Filter.eventually_of_mem (hD.mem_nhds ha) fun τ hτ => (hP.1.2.2.2.2 r).2 τ hτ q hq c hc
    have hdiff : DifferentiableAt ℂ (fun τ => P τ (m - (r : ℤ)) q.1 q.2) a :=
      (((hP.1.2.2.2.2 r).1 (a, q) ⟨ha, hq⟩).comp (f := fun τ : ℂ => (τ, q))
        (analyticAt_id.prod analyticAt_const)).differentiableAt
    rw [hev.deriv_eq, (hdiff.hasDerivAt.const_mul (c ^ (m - (r : ℤ)))).deriv]
  · by_cases hSne : S.Nonempty
    · have hdis : ∀ s ∈ S, ∃ ρ > 0, Metric.closedBall s ρ ⊆ D := fun s hs => by
        obtain ⟨r0, hr0, hb⟩ := Metric.isOpen_iff.mp hD s (hSsub hs)
        exact ⟨r0 / 2, half_pos hr0, fun z hz =>
          hb (Metric.mem_ball.mpr (lt_of_le_of_lt (Metric.mem_closedBall.mp hz) (half_lt_self hr0)))⟩
      choose r_of hr_pos hr_sub using hdis
      have hcov : S ⊆ ⋃ s : S, Metric.ball s.1 (r_of s.1 s.2 / 2) := fun s hs =>
        Set.mem_iUnion.mpr ⟨⟨s, hs⟩, Metric.mem_ball_self (half_pos (hr_pos s hs))⟩
      obtain ⟨t, htcov⟩ := hS.elim_finite_subcover (fun s : S => Metric.ball s.1 (r_of s.1 s.2 / 2))
        (fun _ => Metric.isOpen_ball) hcov
      have htne : t.Nonempty := by
        obtain ⟨s0, hs0⟩ := hSne
        have hmem := htcov hs0; simp only [Set.mem_iUnion, exists_prop] at hmem
        rcases hmem with ⟨s1, hs1t, _⟩; exact ⟨s1, hs1t⟩
      let ρ : ℝ := (t.image fun s : S => r_of s.1 s.2 / 2).min' (htne.image _)
      have hρ_pos : 0 < ρ := by
        rcases Finset.mem_image.mp (Finset.min'_mem (t.image fun s : S => r_of s.1 s.2 / 2) (htne.image _)) with ⟨s1, _, hs1⟩
        dsimp only [ρ]; rw [← hs1]; exact half_pos (hr_pos s1.1 s1.2)
      set S_th : Set ℂ := (fun p : ℂ × ℂ => p.1 + p.2) '' (S ×ˢ Metric.closedBall (0 : ℂ) ρ)
      have hSth_comp : IsCompact S_th := (hS.prod (isCompact_closedBall 0 ρ)).image continuous_add
      have hSth_sub : S_th ⊆ D := by
        rintro _ ⟨⟨s, u⟩, ⟨hs, hu⟩, rfl⟩
        have hmem := htcov hs; simp only [Set.mem_iUnion, exists_prop] at hmem
        rcases hmem with ⟨s1, hs1t, hs_ball⟩
        have hρ_le : ρ ≤ r_of s1.1 s1.2 / 2 := Finset.min'_le _ _ (Finset.mem_image.mpr ⟨s1, hs1t, rfl⟩)
        have h1 : dist (s + u) s ≤ ρ := by simpa [dist_eq_norm, add_sub_cancel_left] using Metric.mem_closedBall.mp hu
        have h2 : dist s s1.1 < r_of s1.1 s1.2 / 2 := Metric.mem_ball.mp hs_ball
        exact hr_sub s1.1 s1.2 (Metric.mem_closedBall.mpr (by linarith [dist_triangle (s + u) s s1.1]))
      obtain ⟨M, A, hG⟩ := hP.2 S_th K hSth_comp hSth_sub hK hKsub
      refine ⟨M / ρ, A, div_nonneg hG.1 hρ_pos.le, hG.2.1, fun s hs =>
        ⟨div_nonneg hG.1 hρ_pos.le, hG.2.1, fun r q hq => ?_⟩⟩
      let f : ℂ → ℂ := fun τ => P τ (m - (r : ℤ)) q.1 q.2
      have hcb_Sth : Metric.closedBall s ρ ⊆ S_th := fun z hz =>
        ⟨(s, z - s), ⟨hs, by simpa [Metric.mem_closedBall, dist_eq_norm] using hz⟩, by ring⟩
      have hdiff : DiffContOnCl ℂ f (Metric.ball s ρ) := by
        refine ⟨fun z hz => ?_, fun z hz => ?_⟩
        · have hzD : z ∈ D := hSth_sub (hcb_Sth (Metric.ball_subset_closedBall hz))
          exact (((hP.1.2.2.2.2 r).1 (z, q) ⟨hzD, hKsub hq⟩).comp (f := fun τ : ℂ => (τ, q))
            (analyticAt_id.prod analyticAt_const)).differentiableAt.differentiableWithinAt
        · rw [closure_ball s hρ_pos.ne'] at hz
          have hzD : z ∈ D := hSth_sub (hcb_Sth hz)
          exact (((hP.1.2.2.2.2 r).1 (z, q) ⟨hzD, hKsub hq⟩).comp (f := fun τ : ℂ => (τ, q))
            (analyticAt_id.prod analyticAt_const)).continuousAt.continuousWithinAt
      have hnorm := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le 1 hρ_pos hdiff
        (C := M * A ^ r * (r.factorial : ℝ)) fun z hz =>
          (hG.2.2 z (hcb_Sth (Metric.sphere_subset_closedBall hz))).2.2 r q hq
      change ‖deriv f s‖ ≤ (M / ρ) * A ^ r * (r.factorial : ℝ)
      rw [← iteratedDeriv_one]
      calc ‖iteratedDeriv 1 f s‖
          ≤ (1 : ℕ).factorial * (M * A ^ r * (r.factorial : ℝ)) / ρ ^ 1 := hnorm
        _ = (M / ρ) * A ^ r * (r.factorial : ℝ) := by simp [div_eq_mul_inv]; ring
    · refine ⟨0, 1, le_rfl, one_pos, fun s hs => absurd ⟨s, hs⟩ hSne⟩


private theorem analytic_coefficient {A : Set ℂ} {U : Set F1PhasePt} {m : ℤ} {P : ℂ → F1ZSym}
    (hP : f4FamilyIsAnalytic m A U P) {a : ℂ} (ha : a ∈ A) {q : F1PhasePt} (hq : q ∈ U)
    (d : ℤ) : AnalyticAt ℂ (fun t : ℂ => P t d q.1 q.2) a := by
  by_cases hd : d ≤ m
  · let r : ℕ := (m-d).toNat
    have he : m - (r : ℤ) = d := by dsimp [r]; omega
    have h := (hP.1.2.2.2.2 r).1 (a,q) ⟨ha,hq⟩
    rw [he] at h
    exact AnalyticAt.comp (f := fun t : ℂ => (t,q)) h (analyticAt_id.prod analyticAt_const)
  · have h : (fun _ : ℂ => (0 : ℂ)) =ᶠ[𝓝 a] (fun t : ℂ => P t d q.1 q.2) :=
      Filter.eventually_of_mem (hP.1.1.mem_nhds ha) fun t ht =>
        (hP.1.2.2.2.1 t ht d (lt_of_not_ge hd) q hq).symm
    exact analyticAt_const.congr h

set_option maxHeartbeats 900000 in
theorem S_9_7_actual_time_sheaf_leibniz_v1_v1
    (hF6 : T_f_6_tube_transport_v1) : T_9_7_actual_time_sheaf_leibniz_v1 := by
  intro E _ _ _ D Ω Src Big H Φ Ψ B hFlow hΦleft hB hBH μ hμ A V W L
    hA hAD hV hVc hVS hW hWc hWB hMap hL hLQ hLder m P hP P'
  have hFlow' := hFlow
  rcases hFlow' with ⟨hD,_,_,_,_,_,hBig,hBigc,_,hH,hHom,hΦ,hΨ,_,hRight,hΦ0,hΨ0,hΦc,hΨc,hODE⟩
  have hMoving (A' : Set ℂ) (hA' : IsOpen A') (hA'A : A' ⊆ A)
      (F : ℂ → F1ZSym) (hF : f4FamilyIsAnalytic m A' V F) :
      f4FamilyIsAnalytic m A' W (fun s => L s (F s)) := by
    let H₀ := fun s (_ : ℂ) => H s μ
    let Φ₀ := fun s (_ : ℂ) => Φ s μ
    let Ψ₀ := fun s (_ : ℂ) => Ψ s μ
    let B₀ := fun s (_ : ℂ) => B s μ
    let u := fun x : ℂ × ℂ × F1PhasePt => (x.1, μ, x.2.2)
    have hu (x : ℂ × ℂ × F1PhasePt) : AnalyticAt ℂ u x :=
      analyticAt_fst.prod
        (analyticAt_const.prod (AnalyticAt.comp (f := Prod.snd) (g := Prod.snd) analyticAt_snd analyticAt_snd))
    have hAug : f4IsClassicalTubeFlow D A' V ∅ Big H₀ Φ₀ Ψ₀ := by
      refine ⟨hD,hA',hV,hVc,isOpen_empty,fun _ h => h.elim,hBig,hBigc,empty_subset _,?_ ,
        fun s hs _ _ => hHom s hs μ hμ,?_ ,?_ ,fun _ _ _ _ _ h => h.elim,?_ ,
        fun _ _ => hΦ0 μ hμ,fun _ _ q hq => hΨ0 μ hμ q (hVS hq),
        fun s hs _ _ => hΦc s hs μ hμ,fun s hs _ _ q hq => hΨc s hs μ hμ q (hVS hq),
        fun s hs _ _ => hODE s hs μ hμ⟩
      · exact fun x hx => AnalyticAt.comp (f := u)
          (hH (u x) ⟨hx.1,hμ,hx.2.2⟩) (hu x)
      · exact fun x hx => AnalyticAt.comp (f := u)
          (hΦ (u x) ⟨hx.1,hμ,hx.2.2⟩) (hu x)
      · exact fun x hx => AnalyticAt.comp (f := u)
          (hΨ (u x) ⟨hx.1,hμ,hVS hx.2.2⟩) (hu x)
      · exact fun s hs _ _ q hq => hRight s hs μ hμ q (hVS hq)
    have hG : f4FamilyIsAnalytic 1 (D ×ˢ A') Big (fun x : ℂ × ℂ => B₀ x.1 x.2) :=
      s6Family_comp (F := fun x : ℂ × E => B x.1 x.2) (g := fun x : ℂ × ℂ => (x.1, μ))
        hB (hD.1.prod hA') (fun _ _ => analyticAt_fst.prod analyticAt_const) (fun _ hx => ⟨hx.1,hμ⟩)
    have hEngine := (hF6.2.2.2.1 ℂ D A' V Big H₀ Φ₀ Ψ₀ B₀ hAug
      (fun s hs _ _ q hq hv => hΦleft s hs μ hμ q hq (hVS hv)) hG
      (fun s hs _ _ => hBH s hs μ hμ)).1 ℂ m A' id id W F hA'
      (fun _ _ => analyticAt_id) (fun _ _ => analyticAt_id) (fun s hs => ⟨hAD (hA'A hs),hs⟩)
      hW hWc hWB (fun s hs => hMap s (hA'A hs)) hF
    exact s6Family_congr hEngine fun s hs d q hq =>
      (hLQ s (hA'A hs) m (F s) (s6Family_eval hF hs) d q hq).symm
  have hP' : f4FamilyIsAnalytic m A V P' := s6Family_deriv hP
  refine ⟨hMoving A hA Subset.rfl P hP,hP',?_⟩
  intro a ha q hq d
  obtain ⟨r,hr,hBall⟩ := Metric.isOpen_iff.mp hA a ha
  let A₂ := ball a (r / 2)
  have h₂ : A₂ ⊆ A := (ball_subset_ball (half_le_self hr.le)).trans hBall
  have ha₂ : a ∈ A₂ := mem_ball_self (half_pos hr)
  have hP₁ := s6Family_restrict hP Metric.isOpen_ball hBall hV hVc Subset.rfl
  have hP₁' := s6Family_restrict hP' Metric.isOpen_ball hBall hV hVc Subset.rfl
  let S : ℂ → F1ZSym := fun b e y p =>
    if b = a then P' a e y p else (b-a)⁻¹ * (P b e y p - P a e y p)
  obtain ⟨hS,hQuot⟩ := hF6.2.2.2.2.2.1 a r V m P P' hr hP₁ hP₁'
    (fun t ht e _ z hz =>
      (analytic_coefficient hP (hBall ht) hz e).differentiableAt.hasDerivAt)
  have hLS := hMoving A₂ Metric.isOpen_ball h₂ S hS
  have hSPA : f1ZIsAnalytic m V (P a) := s6Family_eval hP ha
  have hDer0 := hLder a ha m (P a) hSPA q hq d
  have hDerS := (analytic_coefficient hLS ha₂ hq d).differentiableAt.hasDerivAt
  have hDerMul := ((hasDerivAt_id a).sub_const a).mul hDerS
  have hDer1 : HasDerivAt (fun b : ℂ => (b - a) * L b (S b) d q.1 q.2)
      (L a (P' a) d q.1 q.2) a := by
    have he : S a = P' a := by funext e y p; simp [S]
    simpa only [Pi.mul_def, id_eq, sub_self, zero_mul, add_zero, one_mul, he] using hDerMul
  have hEq : (fun b => L b (P b) d q.1 q.2) =ᶠ[𝓝 a]
      (fun b => L b (P a) d q.1 q.2 + (b - a) * L b (S b) d q.1 q.2) := by
    filter_upwards [Metric.isOpen_ball.mem_nhds ha₂] with b hb
    have hR : f1ZEqOn V (P b) (f1ZAdd (P a) (f1ZSmul (b-a) (S b))) := by
      intro e z hz
      have h := hQuot b hb e z hz
      simp only [f1ZSub,f1ZSmul] at h
      simp only [f1ZAdd,f1ZSmul]
      linear_combination h
    have hop := hL b (h₂ hb)
    rw [hop.1 _ _ hR d q hq, hop.2.2.1 (P a) (f1ZSmul (b-a) (S b)) d q hq]
    rw [show f1ZAdd (L b (P a)) (L b (f1ZSmul (b-a) (S b))) d q.1 q.2 =
      L b (P a) d q.1 q.2 + L b (f1ZSmul (b-a) (S b)) d q.1 q.2 from rfl]
    rw [hop.2.2.2.1 (b-a) (S b) d q hq]
    rfl
  exact (hDer0.add hDer1).congr_of_eventuallyEq hEq

end ProjectiveTwistorEinsteinGerms.Cards

end
