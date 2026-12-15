module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_3_given_chart_clock_edge_derivative_v2
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_actual_time_sheaf_leibniz_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_f_6_tube_transport_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_f_1_local_model_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_actual_f4_moving_input_family_v1
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Positivity
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Ring

import ProjectiveTwistorEinsteinGerms.Analysis.DirectionalDerivatives

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace ProjectiveTwistorEinsteinGerms.Cards

open Set Filter Metric ProjectiveTwistorEinsteinGerms.DirectionalDerivatives
open scoped Topology Matrix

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

private theorem s6Family_const {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {m : ℤ} {Ω : Set E} (hΩ : IsOpen Ω) {U : Set F1PhasePt} {P : F1ZSym}
    (hP : f1ZIsAnalytic m U P) :
    f4FamilyIsAnalytic m Ω U (fun _ => P) := by
  refine ⟨⟨hΩ, hP.2.1, hP.2.2.1, fun _ _ => hP.1,
    fun r => ⟨fun x hx => ((hP.2.2.2.1 r).1 x.2 hx.2).comp ((ContinuousLinearMap.snd ℂ E F1PhasePt).analyticAt x),
      fun _ _ => (hP.2.2.2.1 r).2⟩⟩,
    fun S K _ _ hK hKU => ?_⟩
  obtain ⟨M, A, hG⟩ := hP.2.2.2.2 K hK hKU
  exact ⟨M, A, hG.1, hG.2.1, fun _ _ => hG⟩

private theorem restrict_flow {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {D : Set ℂ} {Ω : Set E} {S T Big X Y : Set F1PhasePt}
    {H : ℂ → E → F1PhasePt → ℂ} {Φ Ψ : ℂ → E → F1PhasePt → F1PhasePt}
    (hFlow : f4IsClassicalTubeFlow D Ω S T Big H Φ Ψ)
    (hX : IsOpen X) (hXc : f1IsConic X) (hXS : X ⊆ S)
    (hY : IsOpen Y) (hYc : f1IsConic Y) (hYT : Y ⊆ T)
    (hMap : ∀ a ∈ D, ∀ μ ∈ Ω, MapsTo (Φ a μ) Y X) :
    f4IsClassicalTubeFlow D Ω X Y Big H Φ Ψ := by
  rcases hFlow with ⟨hD,hΩ,_,_,_,_,hBig,hBigc,hTB,hH,hHom,hΦ,hΨ,hInv,hRight,hΦ0,hΨ0,hΦc,hΨc,hODE⟩
  exact ⟨hD,hΩ,hX,hXc,hY,hYc,hBig,hBigc,hYT.trans hTB,hH,hHom,hΦ,
    hΨ.mono (prod_mono Subset.rfl (prod_mono Subset.rfl hXS)),
    fun a ha μ hμ q hq => ⟨hMap a ha μ hμ hq,(hInv a ha μ hμ q (hYT hq)).2⟩,
    fun a ha μ hμ q hq => hRight a ha μ hμ q (hXS hq),hΦ0,
    fun μ hμ q hq => hΨ0 μ hμ q (hXS hq),hΦc,
    fun a ha μ hμ q hq => hΨc a ha μ hμ q (hXS hq),hODE⟩

private theorem map_sub {U W : Set F1PhasePt} {T : F1ZSym → F1ZSym}
    {E : (F1PhasePt → ℂ) → F1PhasePt → ℂ} (h : f1IsLocalOpMap U W T E) (P Q : F1ZSym) :
    f1ZEqOn W (T (f1ZSub P Q)) (f1ZSub (T P) (T Q)) := by
  have he : f1ZSub P Q = f1ZAdd P (f1ZSmul (-1) Q) := by
    funext d y p
    simp [f1ZSub,f1ZAdd,f1ZSmul,sub_eq_add_neg]
  intro d q hq
  rw [he,h.2.2.1 P _ d q hq]
  simp only [f1ZSub,f1ZAdd,h.2.2.2.1 (-1) Q d q hq,f1ZSmul,neg_one_mul,sub_eq_add_neg]

private theorem map_comm {U W : Set F1PhasePt} {T : F1ZSym → F1ZSym}
    {E : (F1PhasePt → ℂ) → F1PhasePt → ℂ} (h : f1IsLocalOpMap U W T E)
    {m n : ℤ} {P Q : F1ZSym} (hP : f1ZIsAnalytic m U P) (hQ : f1ZIsAnalytic n U Q) :
    f1ZEqOn W (T (f1ZComm m n P Q)) (f1ZComm m n (T P) (T Q)) := by
  intro d q hq
  unfold f1ZComm
  rw [map_sub h _ _ d q hq]
  simp only [f1ZSub,h.2.2.2.2.2.1 m n P Q hP hQ d q hq,h.2.2.2.2.2.1 n m Q P hQ hP d q hq]

private theorem comm_sub_left (hF1 : T_f_1_local_model_v1) {W : Set F1PhasePt}
    {m n : ℤ} {P Q T : F1ZSym}
    (hP : f1ZIsAnalytic m W P) (hQ : f1ZIsAnalytic m W Q) :
    f1ZEqOn W (f1ZComm m n (f1ZSub P Q) T)
      (f1ZSub (f1ZComm m n P T) (f1ZComm m n Q T)) := by
  rcases hF1 with ⟨_,_,_,_,_,_,_,_,_,_,hAna,hAlg⟩
  rcases hAlg with ⟨_,_,_,_,_,hPlusL,hPlusR,hMultL,hMultR,_⟩
  have hQ' := hAna.2.2.2.2.1 W m (-1) Q hQ
  have he : f1ZSub P Q = f1ZAdd P (f1ZSmul (-1) Q) := by
    funext d y p
    simp [f1ZSub,f1ZAdd,f1ZSmul,sub_eq_add_neg]
  have hL := hPlusL m n W hP.2.1 P _ T (fun r => (hP.2.2.2.1 r).1) fun r => (hQ'.2.2.2.1 r).1
  have hR := hPlusR n m W hP.2.1 T P _ (fun r => (hP.2.2.2.1 r).1) fun r => (hQ'.2.2.2.1 r).1
  have hL₁ := hMultL m n W hP.2.1 (-1) Q T fun r => (hQ.2.2.2.1 r).1
  have hR₁ := hMultR n m W hP.2.1 (-1) T Q fun r => (hQ.2.2.2.1 r).1
  intro d q hq
  simp only [he,f1ZComm,f1ZSub,hL d q hq,hR d q hq,f1ZAdd,hL₁ d q hq,hR₁ d q hq,f1ZSmul]
  ring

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

private theorem fixed_edge_hasDerivAt (hF6 : T_f_6_tube_transport_v1)
    {D_src D_tgt : Set F1PhasePt} {φ0 : F1ZSym → F1ZSym} {E0 : (F1PhasePt → ℂ) → (F1PhasePt → ℂ)}
    (hMap : f1IsLocalOpMap D_src D_tgt φ0 E0)
    (hFamily : ∀ (A : Set ℂ) (m : ℤ) (P : ℂ → F1ZSym),
      f4FamilyIsAnalytic m A D_src P → f4FamilyIsAnalytic m A D_tgt (fun a => φ0 (P a)))
    {D : Set ℂ} {m : ℤ} {P P' : ℂ → F1ZSym}
    (hP : f4FamilyIsAnalytic m D D_src P) (hP' : f4FamilyIsAnalytic m D D_src P')
    (hd : ∀ a ∈ D, ∀ d : ℤ, d ≤ m → ∀ q ∈ D_src, HasDerivAt (fun τ => P τ d q.1 q.2) (P' a d q.1 q.2) a) :
    ∀ a ∈ D, ∀ d : ℤ, d ≤ m → ∀ q ∈ D_tgt,
      HasDerivAt (fun τ => φ0 (P τ) d q.1 q.2) (φ0 (P' a) d q.1 q.2) a := by
  intro a0 ha0 d hdq q hq
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hP.1.1 a0 ha0
  have hP_b := s6Family_restrict hP Metric.isOpen_ball hball hP.1.2.1 hP.1.2.2.1 Set.Subset.rfl
  have hP'_b := s6Family_restrict hP' Metric.isOpen_ball hball hP.1.2.1 hP.1.2.2.1 Set.Subset.rfl
  obtain ⟨hG_fam, hG_eq⟩ := (hF6.2.2.2.2.2.1) a0 r D_src m P P' hr hP_b hP'_b (fun a ha => hd a (hball ha))
  set G : ℂ → F1ZSym := fun a d y p =>
    if a = a0 then P' a0 d y p else (a - a0)⁻¹ * (P a d y p - P a0 d y p)
  have hφG_fam : f4FamilyIsAnalytic m (Metric.ball a0 (r / 2)) D_tgt (fun a => φ0 (G a)) :=
    hFamily (Metric.ball a0 (r / 2)) m G hG_fam
  set k := (m - d).toNat
  have hdk : d = m - (k : ℤ) := by omega
  have hcont : ContinuousAt (fun a : ℂ => φ0 (G a) d q.1 q.2) a0 := by
    rw [hdk]
    exact ((hφG_fam.1.2.2.2.2 k).1 (a0, q) ⟨Metric.mem_ball_self (half_pos hr), hq⟩).comp
      (f := fun a : ℂ => (a, q)) (analyticAt_id.prod analyticAt_const) |>.continuousAt
  have hGa0 : G a0 = P' a0 := by ext e y p; simp [G]
  have hlim : Filter.Tendsto (fun a : ℂ => (a - a0)⁻¹ * (φ0 (P a) d q.1 q.2 - φ0 (P a0) d q.1 q.2))
      (𝓝[≠] a0) (𝓝 (φ0 (P' a0) d q.1 q.2)) := by
    have h1 : Filter.Tendsto (fun a : ℂ => φ0 (G a) d q.1 q.2) (𝓝[≠] a0) (𝓝 (φ0 (P' a0) d q.1 q.2)) := by
      rw [← hGa0]; exact hcont.tendsto.mono_left nhdsWithin_le_nhds
    refine h1.congr' ?_
    filter_upwards [nhdsWithin_le_nhds (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (half_pos hr))),
      self_mem_nhdsWithin] with a ha hne
    have hlin : φ0 (P a) d q.1 q.2 - φ0 (P a0) d q.1 q.2 = (a - a0) * φ0 (G a) d q.1 q.2 := by
      have hSub : f1ZEqOn D_src (f1ZAdd (P a) (f1ZSmul (-1) (P a0))) (f1ZSmul (a - a0) (G a)) := fun e z hz => by
        have h0 := hG_eq a ha e z hz
        unfold f1ZSub f1ZSmul at h0; unfold f1ZAdd f1ZSmul; linear_combination h0
      have hφ1 := hMap.1 _ _ hSub d q hq
      rw [hMap.2.2.1 (P a) (f1ZSmul (-1) (P a0)) d q hq] at hφ1
      dsimp only [f1ZAdd] at hφ1
      rw [hMap.2.2.2.1 (-1) (P a0) d q hq,
          hMap.2.2.2.1 (a - a0) (G a) d q hq] at hφ1
      unfold f1ZSmul at hφ1; linear_combination hφ1
    rw [hlin, ← mul_assoc, inv_mul_cancel₀ (sub_ne_zero.mpr hne), one_mul]
  rw [hasDerivAt_iff_tendsto_slope_zero]
  have hcomp : Filter.Tendsto (fun t : ℂ => t⁻¹ * (φ0 (P (a0 + t)) d q.1 q.2 - φ0 (P a0) d q.1 q.2))
      (𝓝[≠] 0) (𝓝 (φ0 (P' a0) d q.1 q.2)) := by
    have hmap_t : Filter.Tendsto (fun t : ℂ => a0 + t) (𝓝[≠] (0 : ℂ)) (𝓝[≠] a0) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, Filter.eventually_of_mem self_mem_nhdsWithin fun t ht => ?_⟩
      · have hc : ContinuousAt (fun t : ℂ => a0 + t) 0 := continuousAt_const.add continuousAt_id
        have ht0 : Filter.Tendsto (fun t : ℂ => a0 + t) (𝓝 (0 : ℂ)) (𝓝 a0) := by simpa using hc.tendsto
        exact ht0.mono_left nhdsWithin_le_nhds
      · intro heq; exact ht (by simpa using heq)
    exact (hlim.comp hmap_t).congr fun t => by simp [Function.comp, add_sub_cancel_left]
  simpa [smul_eq_mul] using hcomp

/-- Compose the derivative of the fixed edge with the moving-input rule of the same
forward transport. The reverse endpoint derivative is used on its actual source. -/
private theorem compose_fixed_edge_derivative
    (hF1 : T_f_1_local_model_v1) (hF6 : T_f_6_tube_transport_v1)
    {A : Set ℂ} {Y X_j X_i W : Set F1PhasePt}
    {Eφ : (F1PhasePt → ℂ) → F1PhasePt → ℂ}
    {L K : ℂ → F1ZSym → F1ZSym} {φ : F1ZSym → F1ZSym}
    {Bi Bj : ℂ → F1ZSym} {Gi Gj : ℂ → F1PhasePt → F1PhasePt}
    (hL : ∀ a ∈ A, f1IsLocalOpMap X_i W (L a) (fun f q => f (Gi a q)))
    (hK : ∀ a ∈ A, f1IsLocalOpMap Y X_j (K a) (fun f q => f (Gj a q)))
    (hφ : f1IsLocalOpMap X_j X_i φ Eφ)
    (hφFam : ∀ (D : Set ℂ) (m : ℤ) (F : ℂ → F1ZSym), f4FamilyIsAnalytic m D X_j F →
      f4FamilyIsAnalytic m D X_i (fun a => φ (F a)))
    (hBi : ∀ a ∈ A, f1ZIsAnalytic 1 W (Bi a))
    (hBj : ∀ a ∈ A, f1ZIsAnalytic 1 Y (Bj a))
    (hLeibniz : ∀ m F, f4FamilyIsAnalytic m A X_i F →
      f4FamilyIsAnalytic m A W (fun a => L a (F a)) ∧
      ∀ a ∈ A, ∀ q ∈ W, ∀ d : ℤ,
        HasDerivAt (fun s => L s (F s) d q.1 q.2)
          (f1ZComm 1 m (Bi a) (L a (F a)) d q.1 q.2 +
           L a (fun e y p => deriv (fun s => F s e y p) a) d q.1 q.2) a)
    {m : ℤ} {P : F1ZSym} (hP : f1ZIsAnalytic m Y P)
    (hKFam : f4FamilyIsAnalytic m A X_j (fun a => K a P))
    (hKDer : ∀ a ∈ A, ∀ q ∈ X_j, ∀ d : ℤ,
      HasDerivAt (fun s => K s P d q.1 q.2)
        (-(K a (f1ZComm 1 m (Bj a) P) d q.1 q.2)) a) :
    let ψ := fun a P => L a (φ (K a P))
    f4FamilyIsAnalytic m A W (fun a => ψ a P) ∧
    ∀ a ∈ A, ∀ q ∈ W, ∀ d : ℤ,
      HasDerivAt (fun s => ψ s P d q.1 q.2)
        (f1ZComm 1 m (f1ZSub (Bi a) (ψ a (Bj a))) (ψ a P) d q.1 q.2) a := by
  let R := fun a => K a P
  let Rp := fun a d y p => deriv (fun s => R s d y p) a
  let F := fun a => φ (R a)
  let Fp := fun a => φ (Rp a)
  let Cj := fun a => f1ZComm 1 m (Bj a) P
  let ψ := fun a P => L a (φ (K a P))
  have hRF : f4FamilyIsAnalytic m A X_j R := hKFam
  have hRp : f4FamilyIsAnalytic m A X_j Rp := s6Family_deriv hRF
  have hFam : f4FamilyIsAnalytic m A X_i F := hφFam A m R hRF
  have hFamD : f4FamilyIsAnalytic m A X_i Fp := hφFam A m Rp hRp
  have hDiff (a : ℂ) (ha : a ∈ A) (q : F1PhasePt) (hq : q ∈ X_i) (d : ℤ) :
      HasDerivAt (fun s => F s d q.1 q.2) (Fp a d q.1 q.2) a := by
    by_cases hd : d ≤ m
    · exact fixed_edge_hasDerivAt hF6 hφ hφFam hRF hRp
        (fun t ht e _ z hz => (analytic_coefficient hRF ht hz e).differentiableAt.hasDerivAt)
        a ha d hd q hq
    · rw [hFamD.1.2.2.2.1 a ha d (lt_of_not_ge hd) q hq]
      exact (hasDerivAt_const a (0 : ℂ)).congr_of_eventuallyEq
        (Filter.eventually_of_mem (hFam.1.1.mem_nhds ha) fun t ht =>
          hFam.1.2.2.2.1 t ht d (lt_of_not_ge hd) q hq)
  obtain ⟨hPsiFam,hPsiDer⟩ := hLeibniz m F hFam
  refine ⟨hPsiFam,?_⟩
  intro a ha q hq d
  have hKp : f1ZEqOn X_j (Rp a) (f1ZSmul (-1) (K a (Cj a))) := by
    intro e z hz
    simpa only [Rp,R,Cj,f1ZSmul,neg_one_mul] using (hKDer a ha z hz e).deriv
  have hFpEq : f1ZEqOn X_i (Fp a) (f1ZSmul (-1) (φ (K a (Cj a)))) := by
    have hh := hφ.1 _ _ hKp
    exact fun e z hz => (hh e z hz).trans (hφ.2.2.2.1 (-1) (K a (Cj a)) e z hz)
  have hDerEq : f1ZEqOn W (L a (fun e y p => deriv (fun s => F s e y p) a))
      (f1ZSmul (-1) (ψ a (Cj a))) := by
    have h₁ : f1ZEqOn X_i (fun e y p => deriv (fun s => F s e y p) a) (Fp a) :=
      fun e z hz => (hDiff a ha z hz e).deriv
    have hBoth : f1ZEqOn X_i (fun e y p => deriv (fun s => F s e y p) a)
        (f1ZSmul (-1) (φ (K a (Cj a)))) :=
      fun e z hz => (h₁ e z hz).trans (hFpEq e z hz)
    have h₂ := (hL a ha).1 _ _ hBoth
    exact fun e z hz => (h₂ e z hz).trans ((hL a ha).2.2.2.1 (-1) _ e z hz)
  have hK_B := ((hK a ha).2.2.2.2.1 1 (Bj a) (hBj a ha)).1
  have hK_P := ((hK a ha).2.2.2.2.1 m P hP).1
  have hφ_B := (hφ.2.2.2.2.1 1 _ hK_B).1
  have hφ_P := (hφ.2.2.2.2.1 m _ hK_P).1
  have hψ_B := ((hL a ha).2.2.2.2.1 1 _ hφ_B).1
  have hEqK := map_comm (hK a ha) (hBj a ha) hP
  have hφTerm := hφ.1 _ _ hEqK
  have hEqΦ := map_comm hφ hK_B hK_P
  have hLTerm := (hL a ha).1 _ _ (fun e z hz => (hφTerm e z hz).trans (hEqΦ e z hz))
  have hEqL := map_comm (hL a ha) hφ_B hφ_P
  have hEqΨ : f1ZEqOn W (ψ a (Cj a)) (f1ZComm 1 m (ψ a (Bj a)) (ψ a P)) :=
    fun e z hz => (hLTerm e z hz).trans (hEqL e z hz)
  have h := hPsiDer a ha q hq d
  rw [hDerEq d q hq] at h
  simp only [f1ZSmul,neg_one_mul,hEqΨ d q hq,← sub_eq_add_neg] at h
  rw [comm_sub_left hF1 (T := ψ a P) (n := m) (hBi a ha) hψ_B d q hq]
  exact h

private theorem change_target {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {D : Set ℂ} {Ω : Set E} {S T T' Big : Set F1PhasePt}
    {H : ℂ → E → F1PhasePt → ℂ} {Φ Ψ : ℂ → E → F1PhasePt → F1PhasePt}
    (hFlow : f4IsClassicalTubeFlow D Ω S T Big H Φ Ψ)
    (hT : IsOpen T') (hTc : f1IsConic T') (hTB : T' ⊆ Big)
    (hM : ∀ a ∈ D, ∀ μ ∈ Ω, ∀ q ∈ T', Φ a μ q ∈ S ∧ Ψ a μ (Φ a μ q) = q) :
    f4IsClassicalTubeFlow D Ω S T' Big H Φ Ψ := by
  obtain ⟨hDO,hΩ,hSO,hSC,_,_,hBO,hBC,_,hH,hHom,hΦ,hΨ,_,hRight,hΦ0,hΨ0,hΦs,hΨs,hODE⟩ := hFlow
  exact ⟨hDO,hΩ,hSO,hSC,hT,hTc,hBO,hBC,hTB,hH,hHom,hΦ,hΨ,hM,hRight,hΦ0,hΨ0,hΦs,hΨs,hODE⟩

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

private theorem s6Family_add {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {m : ℤ} {Ω : Set E} {U : Set F1PhasePt} {F G : E → F1ZSym}
    (hF : f4FamilyIsAnalytic m Ω U F) (hG : f4FamilyIsAnalytic m Ω U G) :
    f4FamilyIsAnalytic m Ω U (fun x => f1ZAdd (F x) (G x)) := by
  refine ⟨⟨hF.1.1, hF.1.2.1, hF.1.2.2.1,
    fun x hx d hd q hq => by
      dsimp only; unfold f1ZAdd
      rw [hF.1.2.2.2.1 x hx d hd q hq, hG.1.2.2.2.1 x hx d hd q hq, add_zero],
    fun r => ⟨fun x hx => ((hF.1.2.2.2.2 r).1 x hx).add ((hG.1.2.2.2.2 r).1 x hx),
      fun x hx q hq c hc => by
        dsimp only [f1ZPiece, f1ZAdd]
        have h1 := (hF.1.2.2.2.2 r).2 x hx q hq c hc
        have h2 := (hG.1.2.2.2.2 r).2 x hx q hq c hc
        dsimp only [f1ZPiece] at h1 h2
        rw [h1, h2]; ring⟩⟩,
    fun S K hS hSsub hK hKsub => ?_⟩
  obtain ⟨M1, A1, h1⟩ := hF.2 S K hS hSsub hK hKsub
  obtain ⟨M2, A2, h2⟩ := hG.2 S K hS hSsub hK hKsub
  refine ⟨M1 + M2, max A1 A2, add_nonneg h1.1 h2.1, lt_max_of_lt_left h1.2.1, fun x hx =>
    ⟨add_nonneg h1.1 h2.1, lt_max_of_lt_left h1.2.1, fun r q hq => ?_⟩⟩
  have hb1 := (h1.2.2 x hx).2.2 r q hq
  have hb2 := (h2.2.2 x hx).2.2 r q hq
  have ha1 : A1 ^ r ≤ (max A1 A2) ^ r := pow_le_pow_left₀ h1.2.1.le (le_max_left _ _) r
  have ha2 : A2 ^ r ≤ (max A1 A2) ^ r := pow_le_pow_left₀ h2.2.1.le (le_max_right _ _) r
  calc ‖f1ToDrop m (f1ZAdd (F x) (G x)) r q.1 q.2‖
      ≤ ‖F x (m - r) q.1 q.2‖ + ‖G x (m - r) q.1 q.2‖ := norm_add_le _ _
    _ ≤ M1 * A1 ^ r * (r.factorial : ℝ) + M2 * A2 ^ r * (r.factorial : ℝ) := add_le_add hb1 hb2
    _ ≤ M1 * (max A1 A2) ^ r * (r.factorial : ℝ) + M2 * (max A1 A2) ^ r * (r.factorial : ℝ) :=
        add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha1 h1.1) (by positivity))
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha2 h2.1) (by positivity))
    _ = (M1 + M2) * (max A1 A2) ^ r * (r.factorial : ℝ) := by ring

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

private theorem s6Family_sub {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {m : ℤ} {Ω : Set E} {U : Set F1PhasePt} {F G : E → F1ZSym}
    (hF : f4FamilyIsAnalytic m Ω U F) (hG : f4FamilyIsAnalytic m Ω U G) :
    f4FamilyIsAnalytic m Ω U (fun x => f1ZSub (F x) (G x)) :=
  s6Family_congr (s6Family_add hF (s6Family_smul (-1) hG)) fun _ _ _ _ _ => by
    unfold f1ZAdd f1ZSmul f1ZSub; ring

theorem S_h_3_given_chart_clock_edge_derivative_v2_v1
    (hF1 : T_f_1_local_model_v1) (hF6 : T_f_6_tube_transport_v1)
    (hMoving : T_9_7_actual_f4_moving_input_family_v1)
    (hLeibniz : T_9_7_actual_time_sheaf_leibniz_v1) :
    T_h_3_given_chart_clock_edge_derivative_v2 := by
  intro ι O x β u i j G K R U V F J Θ Xi Xj W Y P₀ φ A Φi Ψj Bi Bj ψ
    hΘ hΘi hΘj hXi hXic hXiS hXj hXjc hXjT hY hYc hYI hW hWc hWBig hMap_i hMap_j hJDer hLocalφ hFamφ_joint
  let Ψi := h4ContractionPhaseV1 G.contracted (-1)
  let Φj := h4ContractionPhaseV1 K.contracted 1
  let H_i := fun a μ p => h4ContractionSpeedV1 G.contracted (a,μ,h3BaseQ p) * p.2 0
  let H_j := fun a μ p => h4ContractionSpeedV1 K.contracted (a,μ,h3BaseQ p) * p.2 0
  let Li := F.L
  let Kj := J.K
  obtain ⟨hΩi,_,_,hIOpen,_,_,_,_,_,_,hFlow_i,hInv_i,hB_i,hBH_i,hOp_i,hRaw_i,_,_,_,hDer_i,_,_⟩ := F.cert
  obtain ⟨hΩj,_,_,hJOpen,hIR,hRT,hTS,hSB,_,hGuard_j,hFlow_j,hInv_j,hB_j,hBH_j,hOp_j,_,hRaw_j,
    _,hFamily_j,_,_⟩ := J.cert
  have hIT : J.Inv ⊆ J.Tgt := hIR.trans hRT
  obtain ⟨hSi,hSic,_⟩ := hIOpen F.Src (by simp)
  obtain ⟨hTj,hTjc,_⟩ := hJOpen J.Tgt (by simp)
  obtain ⟨hRj,hRjc,_⟩ := hJOpen J.Rev (by simp)
  have hYT : Y ⊆ J.Tgt := hYI.trans hIT
  have hLo_i (a : ℂ) (ha : a ∈ A) (μ : MPt) (hμ : μ ∈ Θ) :=
    (hOp_i a ha μ (hΘi hμ)).1 Xi W hXi hXic hXiS hW hWc hWBig (hMap_i a ha μ hμ)
  have hLo_j (a : ℂ) (ha : a ∈ A) (μ : MPt) (hμ : μ ∈ Θ) :=
    (hOp_j a ha μ (hΘj hμ)).2 Y Xj hY hYc hYI hXj hXjc hXjT (hMap_j a ha μ hμ)
  have hFamφ (D : Set ℂ) (m : ℤ) (P : ℂ → F1ZSym) (hP : f4FamilyIsAnalytic m D Xj P) :
      f4FamilyIsAnalytic m D Xi (fun a => φ (P a)) := by
    have hP' : f4FamilyIsAnalytic m (D ×ˢ (univ : Set MPt)) Xj (fun p => P p.1) :=
      s6Family_comp (g := Prod.fst) hP (hP.1.1.prod isOpen_univ)
        (fun _ _ => analyticAt_fst) (fun _ h => h.1)
    exact s6Family_comp (g := fun a : ℂ => (a,(0 : MPt))) (hFamφ_joint _ m _ hP') hP.1.1
      (fun _ _ => analyticAt_id.prod analyticAt_const) (fun _ h => ⟨h,mem_univ _⟩)
  have hA : IsOpen A := isOpen_ball
  have hBiFam : f4FamilyIsAnalytic 1 (A ×ˢ Θ) W (fun p : ℂ × MPt => Bi p.1 p.2) :=
    s6Family_restrict hB_i (hA.prod hΘ) (fun _ h => ⟨h.1,hΘi h.2⟩) hW hWc hWBig
  have hBjFam : f4FamilyIsAnalytic 1 (A ×ˢ Θ) Y (fun p : ℂ × MPt => Bj p.1 p.2) :=
    s6Family_restrict hB_j (hA.prod hΘ) (fun _ h => ⟨h.1,hΘj h.2⟩) hY hYc
      (hYT.trans (hTS.trans hSB))
  have hTube_i : f4IsClassicalTubeFlow A F.Ω F.Src ∅ F.Big H_i Φi Ψi :=
    restrict_flow hFlow_i hSi hSic Subset.rfl isOpen_empty
      (fun _ h => h.elim) (empty_subset _) (fun _ _ _ _ _ h => h.elim)
  have hTjBig : J.Tgt ⊆ J.Big := hTS.trans hSB
  have hTube_j : f4IsClassicalTubeFlow A J.Ω J.Src J.Tgt J.Big H_j Φj Ψj :=
    change_target hFlow_j hTj hTjc hTjBig
      (fun a ha μ hμ q hq => ⟨(hGuard_j a ha μ hμ).1 hq,hInv_j a μ q⟩)
  have hTube_jRI : f4IsClassicalTubeFlow A J.Ω J.Rev Y J.Big H_j Φj Ψj :=
    restrict_flow hFlow_j hRj hRjc (hRT.trans hTS) hY hYc hYI
      (fun a ha μ hμ _ hq => (hGuard_j a ha μ hμ).2.2 (hYI hq))
  have hPsiFamily (m : ℤ) (P : ℂ × MPt → F1ZSym)
      (hP : f4FamilyIsAnalytic m (A ×ˢ Θ) Y P) :
      f4FamilyIsAnalytic m (A ×ˢ Θ) W (fun p => ψ p.1 p.2 (P p)) := by
    have hReverse := hMoving.2 MPt R J.Ω Θ J.Big J.Src J.Rev J.Tgt Y Xj H_j Φj Ψj Bj
      hTube_j hTube_jRI
      (fun a ha μ hμ => ⟨(hGuard_j a ha μ hμ).2.1,fun z hz => (hGuard_j a ha μ hμ).2.2 (hYI hz)⟩)
      hYT hB_j hBH_j
      hΘ hΘj hXj hXjc hXjT hMap_j m P hP
    have hKjP : f4FamilyIsAnalytic m (A ×ˢ Θ) Xj (fun p => Kj p.1 p.2 (P p)) := by
      refine s6Family_congr hReverse ?_
      intro p hp d q hq
      have he := hRaw_j p.1 hp.1 p.2 (hΘj hp.2) Y Xj m (P p)
        hY hYc hYI hXjT (hMap_j p.1 hp.1 p.2 hp.2) (s6Family_eval hP hp)
      exact (he d q hq).symm
    let Pφ := fun p : ℂ × MPt => φ (Kj p.1 p.2 (P p))
    have hPφ := hFamφ_joint _ m _ hKjP
    have hForward := hMoving.1 MPt A F.Ω Θ F.Src F.Big Xi W H_i Φi Ψi Bi hTube_i
      (fun a _ μ _ q _ _ => hInv_i a μ q) hB_i hBH_i hΘ hΘi hXi hXic hXiS hW hWc hWBig hMap_i
      m Pφ hPφ
    refine s6Family_congr hForward ?_
    intro p hp d q hq
    have he := hRaw_i p.1 hp.1 p.2 (hΘi hp.2) Xi W m (Pφ p)
      hXi hXic hXiS hWBig (hMap_i p.1 hp.1 p.2 hp.2) (s6Family_eval hPφ hp)
    exact (he d q hq).symm
  refine ⟨hPsiFamily,s6Family_sub hBiFam (hPsiFamily 1 (fun p : ℂ × MPt => Bj p.1 p.2) hBjFam),?_⟩
  intro μ hμ m P hP
  have hKFam : f4FamilyIsAnalytic m A Xj (fun a => Kj a μ P) := by
    apply s6Family_of_local_cover hA hXj hXjc
    intro a ha
    obtain ⟨N,hN,haN,hNA,hNF⟩ := hFamily_j a ha
    have hConst : f4FamilyIsAnalytic m J.Ω Y (fun _ => P) := s6Family_const hΩj hP
    have hF := hNF Θ Y Xj m (fun _ => P) hΘ hΘj hY hYc hYI hXj hXjc hXjT
      (fun s hs ν hn => hMap_j s (hNA hs) ν hn) hConst
    exact ⟨N,hN,haN,hNA,s6Family_comp (g := fun s : ℂ => (s,μ)) hF hN
      (fun _ _ => analyticAt_id.prod analyticAt_const) (fun _ hs => ⟨hs,hμ⟩)⟩
  have hB_i' a (ha : a ∈ A) : f1ZIsAnalytic 1 W (Bi a μ) :=
    s6Family_eval hBiFam (show (a,μ) ∈ A ×ˢ Θ from ⟨ha,hμ⟩)
  have hB_j' a (ha : a ∈ A) : f1ZIsAnalytic 1 Y (Bj a μ) :=
    s6Family_eval hBjFam (show (a,μ) ∈ A ×ˢ Θ from ⟨ha,hμ⟩)
  have hLeib := hLeibniz MPt A F.Ω F.Src F.Big H_i Φi Ψi Bi hTube_i
    (fun s _ ν _ z _ _ => hInv_i s ν z) hB_i hBH_i μ (hΘi hμ)
    A Xi W (fun a => Li a μ) hA Subset.rfl hXi hXic hXiS hW hWc hWBig
    (fun a ha => hMap_i a ha μ hμ) (fun a ha => hLo_i a ha μ hμ)
    (fun a ha n P hP => hRaw_i a ha μ (hΘi hμ) Xi W n P hXi hXic hXiS hWBig (hMap_i a ha μ hμ) hP)
    (fun a ha n P hP p hp d => hDer_i a ha μ (hΘi hμ) Xi n P hXi hXic hXiS hP
      p (hWBig hp) (hMap_i a ha μ hμ hp) d)
  exact compose_fixed_edge_derivative hF1 hF6
    (fun a ha => hLo_i a ha μ hμ) (fun a ha => hLo_j a ha μ hμ)
    hLocalφ hFamφ hB_i' hB_j'
    (fun n P hP => ⟨(hLeib n P hP).1,(hLeib n P hP).2.2⟩) hP hKFam
    (fun a ha p hp d => hJDer a ha μ hμ m P hP p hp d)

end ProjectiveTwistorEinsteinGerms.Cards
