module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_1_uniform_complex_flow_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_1_uniform_analytic_flow
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.TangentCone.Real
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Filter Set Topology

private theorem ucf_mem_prod_ball {S : Type*} [NormedAddCommGroup S] {r : ℝ} {p : S × ℂ}
    (hp : p ∈ Metric.ball ((0 : S), (0 : ℂ)) r) : ‖p‖ < r := by
  simpa only [Metric.mem_ball, dist_eq_norm, Prod.mk_zero_zero, sub_zero] using hp

private theorem ucf_mk_mem_prod_ball {S : Type*} [NormedAddCommGroup S] {r : ℝ} {x : S} {z : ℂ}
    (hx : x ∈ Metric.ball (0 : S) r) (hz : z ∈ Metric.ball (0 : ℂ) r) :
    (x, z) ∈ Metric.ball ((0 : S), (0 : ℂ)) r := by
  rw [Metric.mem_ball, dist_eq_norm, Prod.mk_zero_zero, sub_zero, Prod.norm_def]
  exact max_lt (by simpa only [Metric.mem_ball, dist_zero_right] using hx)
    (by simpa only [Metric.mem_ball, dist_zero_right] using hz)

theorem S_6_1_uniform_complex_flow_v1_v1 (hFlow : T_4_1_uniform_analytic_flow) :
    T_6_1_uniform_complex_flow_v1 := by
  intro R M hR hM
  obtain ⟨T, hT, hReal⟩ := hFlow R M hR
  let rFlow : ℝ := min (R / 2) (T / 2)
  have hrFlow : 0 < rFlow := lt_min (by positivity) (by positivity)
  have hrR : rFlow ≤ R / 2 := min_le_left _ _
  have hrT : rFlow ≤ T / 2 := min_le_right _ _
  refine ⟨rFlow, hrFlow, hrR, ?_⟩
  intro Q S _ _ _ _ _ _ U F hU hF hFM
  let U' : Set (Q × ℂ) := U ×ˢ Metric.ball (0 : ℂ) 1
  have hU' : IsOpen U' := hU.prod Metric.isOpen_ball
  let Fs : (Q × ℂ) × S → S := fun p => p.1.2 • F (p.1.1, p.2)
  have hFsAn : AnalyticOnNhd ℂ Fs (U' ×ˢ Metric.ball (0 : S) R) := by
    intro p hp
    have hq : AnalyticAt ℂ (fun z : (Q × ℂ) × S => (z.1.1, z.2)) p :=
      (analyticAt_fst.comp analyticAt_fst).prod analyticAt_snd
    have hw : AnalyticAt ℂ (fun z : (Q × ℂ) × S => z.1.2) p :=
      analyticAt_snd.comp analyticAt_fst
    exact hw.smul (AnalyticAt.comp (g := F) (f := fun z : (Q × ℂ) × S => (z.1.1, z.2))
      (hF (p.1.1, p.2) ⟨hp.1.1, hp.2⟩) hq)
  have hFsBound : ∀ p ∈ U' ×ˢ Metric.ball (0 : S) R, ‖Fs p‖ ≤ M := by
    intro p hp
    have hw : ‖p.1.2‖ < 1 := by simpa only [Metric.mem_ball, dist_zero_right] using hp.1.2
    have hfp : ‖F (p.1.1, p.2)‖ ≤ M := hFM (p.1.1, p.2) ⟨hp.1.1, hp.2⟩
    dsimp [Fs]
    rw [norm_smul]
    calc ‖p.1.2‖ * ‖F (p.1.1, p.2)‖ ≤ 1 * M :=
          mul_le_mul hw.le hfp (norm_nonneg _) zero_le_one
      _ = M := one_mul M
  obtain ⟨Ψ, hΨAn, hΨData⟩ := hReal (Q × ℂ) S U' Fs hU' hFsAn hFsBound
  have hT2 : T / 2 ∈ Set.Icc (0 : ℝ) T := ⟨by positivity, by linarith⟩
  let cScale : ℂ := ((2 / T : ℝ) : ℂ)
  let Φ : Q × (S × ℂ) → S := fun p => Ψ (((p.1, cScale * p.2.2), p.2.1), T / 2)
  have hMemBall {p : S × ℂ} (hp : p ∈ Metric.ball ((0 : S), (0 : ℂ)) rFlow) :
      p.1 ∈ Metric.ball (0 : S) (R / 2) ∧ ‖p.2‖ < T / 2 ∧
        cScale * p.2 ∈ Metric.ball (0 : ℂ) 1 := by
    have hpn : ‖p‖ < rFlow := ucf_mem_prod_ball hp
    have hx : ‖p.1‖ < R / 2 := (norm_fst_le p).trans_lt (hpn.trans_le hrR)
    have hz : ‖p.2‖ < T / 2 := (norm_snd_le p).trans_lt (hpn.trans_le hrT)
    refine ⟨by rwa [Metric.mem_ball, dist_zero_right], hz, ?_⟩
    rw [Metric.mem_ball, dist_zero_right, norm_mul]
    have hcNorm : ‖cScale‖ = 2 / T := by
      dsimp [cScale]
      rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    rw [hcNorm]
    calc (2 / T) * ‖p.2‖ < (2 / T) * (T / 2) := mul_lt_mul_of_pos_left hz (by positivity)
      _ = 1 := by field_simp
  have hΦAn : AnalyticOnNhd ℂ Φ (U ×ˢ Metric.ball ((0 : S), (0 : ℂ)) rFlow) := by
    intro p hp
    obtain ⟨hx, _, hcz⟩ := hMemBall hp.2
    have hMap : AnalyticAt ℂ (fun v : Q × (S × ℂ) => ((v.1, cScale * v.2.2), v.2.1)) p :=
      (analyticAt_fst.prod (analyticAt_const.mul (analyticAt_snd.comp analyticAt_snd))).prod
        (analyticAt_fst.comp analyticAt_snd)
    exact (hΨAn (T / 2) hT2 _ ⟨⟨hp.1, hcz⟩, hx⟩).comp hMap
  refine ⟨Φ, hΦAn, ?_⟩
  intro q hq
  have hInit : ∀ x ∈ Metric.ball (0 : S) rFlow, Φ (q, (x, 0)) = x := by
    intro x hx
    have hxR : x ∈ Metric.ball (0 : S) (R / 2) := Metric.ball_subset_ball hrR hx
    have h0U' : (q, (0 : ℂ)) ∈ U' := ⟨hq, Metric.mem_ball_self zero_lt_one⟩
    have hConst := (hΨData (q, 0) h0U' x hxR).2.2 T (fun _ => x) le_rfl rfl (fun t _ => by
      refine ⟨?_, ?_⟩
      · simpa only [Fs, zero_smul] using hasDerivWithinAt_const t (Set.Icc (0 : ℝ) T) x
      · have hxNorm : ‖x‖ < R / 2 := by simpa only [Metric.mem_ball, dist_zero_right] using hxR
        linarith) (T / 2) hT2
    simpa only [Φ, mul_zero] using hConst.symm
  have hScale (x : S) (hx : x ∈ Metric.ball (0 : S) (R / 2)) (c : ℝ) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
      Ψ (((q, ((c / 2 : ℝ) : ℂ)), x), T / 2) = Ψ (((q, (1 / 2 : ℂ)), x), c * (T / 2)) := by
    have hHalf : (q, (1 / 2 : ℂ)) ∈ U' := by
      refine ⟨hq, ?_⟩
      rw [Metric.mem_ball, dist_zero_right]
      norm_num
    have hcHalf : (q, ((c / 2 : ℝ) : ℂ)) ∈ U' := by
      refine ⟨hq, ?_⟩
      rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      linarith
    let γ : ℝ → S := fun s => Ψ (((q, (1 / 2 : ℂ)), x), c * s)
    have hmaps : MapsTo (fun s : ℝ => c * s) (Set.Icc (0 : ℝ) T) (Set.Icc (0 : ℝ) T) :=
      fun s hs => ⟨mul_nonneg hc0 hs.1, (mul_le_of_le_one_left hs.1 hc1).trans hs.2⟩
    have hγ0 : γ 0 = x := by
      dsimp [γ]
      rw [mul_zero]
      exact (hΨData (q, 1 / 2) hHalf x hx).1
    have hγODE : ∀ t ∈ Set.Icc (0 : ℝ) T,
        HasDerivWithinAt γ (Fs ((q, ((c / 2 : ℝ) : ℂ)), γ t)) (Set.Icc (0 : ℝ) T) t ∧
          ‖γ t‖ ≤ 3 * R / 4 := by
      intro t ht
      have hψ := (hΨData (q, 1 / 2) hHalf x hx).2.1 (c * t) (hmaps ht)
      have hlin : HasDerivWithinAt (fun s : ℝ => c * s) c (Set.Icc (0 : ℝ) T) t := by
        simpa using (hasDerivWithinAt_id t (Set.Icc (0 : ℝ) T)).const_mul c
      have hcomp := hψ.1.scomp t hlin hmaps
      refine ⟨hcomp.congr_deriv ?_, hψ.2⟩
      change c • ((1 / 2 : ℂ) • F (q, γ t)) = ((c / 2 : ℝ) : ℂ) • F (q, γ t)
      rw [← Complex.coe_smul (x := c), smul_smul]
      congr 1
      push_cast
      ring
    exact ((hΨData (q, ((c / 2 : ℝ) : ℂ)) hcHalf x hx).2.2 T γ le_rfl hγ0 hγODE (T / 2) hT2).symm
  have hODE_all (x : S) (hx : x ∈ Metric.ball (0 : S) rFlow) :
      ∀ z ∈ Metric.ball (0 : ℂ) rFlow,
        HasDerivAt (fun t : ℂ => Φ (q, (x, t))) (F (q, Φ (q, (x, z)))) z := by
    have hxR : x ∈ Metric.ball (0 : S) (R / 2) := Metric.ball_subset_ball hrR hx
    let g : ℂ → S := fun t => Φ (q, (x, t))
    have hgAn : AnalyticOnNhd ℂ g (Metric.ball (0 : ℂ) rFlow) := fun z hz =>
      AnalyticAt.comp (g := Φ) (f := fun t : ℂ => (q, (x, t)))
        (hΦAn (q, (x, z)) ⟨hq, ucf_mk_mem_prod_ball hx hz⟩)
        (analyticAt_const.prod (analyticAt_const.prod analyticAt_id))
    have hgStay : ∀ z ∈ Metric.ball (0 : ℂ) rFlow, g z ∈ Metric.ball (0 : S) R := by
      intro z hz
      obtain ⟨hx', _, hcz⟩ := hMemBall (ucf_mk_mem_prod_ball hx hz)
      have hnb := ((hΨData (q, cScale * z) ⟨hq, hcz⟩ x hx').2.1 (T / 2) hT2).2
      rw [Metric.mem_ball, dist_zero_right]
      linarith
    let h : ℂ → S := fun z => deriv g z - F (q, g z)
    have hhAn : AnalyticOnNhd ℂ h (Metric.ball (0 : ℂ) rFlow) := by
      intro z hz
      have hdAn : AnalyticAt ℂ (deriv g) z := by
        have hfd := hgAn.fderiv z hz
        have hApply : AnalyticAt ℂ (fun L : ℂ →L[ℂ] S => L 1) (fderiv ℂ g z) :=
          (ContinuousLinearMap.apply ℂ S (1 : ℂ)).analyticAt _
        refine (hApply.comp hfd).congr ?_
        filter_upwards [Metric.isOpen_ball.mem_nhds hz] with w hw
        have hdw := ((hgAn w hw).differentiableAt.hasDerivAt.hasFDerivAt).fderiv
        change fderiv ℂ g w 1 = deriv g w
        rw [hdw]
        simp
      have hFAn : AnalyticAt ℂ (fun w => F (q, g w)) z :=
        AnalyticAt.comp (g := F) (f := fun w : ℂ => (q, g w))
          (hF (q, g z) ⟨hq, hgStay z hz⟩) (analyticAt_const.prod (hgAn z hz))
      exact hdAn.sub hFAn
    have hHalf : (q, (1 / 2 : ℂ)) ∈ U' := by
      refine ⟨hq, ?_⟩; rw [Metric.mem_ball, dist_zero_right]; norm_num
    have hRealEq : ∀ r : ℝ, r ∈ Set.Ioo (0 : ℝ) (rFlow / 2) → h (r : ℂ) = 0 := by
      intro r hrIoo
      have hrPos : 0 < r := hrIoo.1
      have hrSmall : r < rFlow / 2 := hrIoo.2
      have hrT4 : r < T / 4 := by linarith
      have hrBall : (r : ℂ) ∈ Metric.ball (0 : ℂ) rFlow := by
        rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg hrPos.le]
        linarith
      have hEqEv : (fun u : ℝ => g (u : ℂ)) =ᶠ[𝓝 r]
          fun u : ℝ => Ψ (((q, (1 / 2 : ℂ)), x), 2 * u) := by
        filter_upwards [Ioo_mem_nhds hrPos hrSmall] with u hu
        have hc0 : 0 ≤ (4 / T) * u := by have := hu.1; positivity
        have hc1 : (4 / T) * u ≤ 1 := by
          have : u < T / 4 := by linarith [hu.2]
          rw [div_mul_eq_mul_div, div_le_one hT]
          linarith
        have hsc := hScale x hxR ((4 / T) * u) hc0 hc1
        have h1 : (((4 / T) * u / 2 : ℝ) : ℂ) = cScale * (u : ℂ) := by
          dsimp [cScale]; push_cast; ring
        have h2 : (4 / T) * u * (T / 2) = 2 * u := by field_simp; ring
        rw [h1, h2] at hsc
        exact hsc
      have hLHS : HasDerivAt (fun u : ℝ => g (u : ℂ)) (deriv g (r : ℂ)) r := by
        have hG := ((hgAn (r : ℂ) hrBall).differentiableAt.hasDerivAt.hasFDerivAt.restrictScalars ℝ)
        have hC := (Complex.ofRealCLM.hasFDerivAt (x := r)).hasDerivAt
        exact (hG.comp_hasDerivAt r hC).congr_deriv (by simp)
      have h2rPos : 0 < 2 * r := by linarith
      have h2rLtT : 2 * r < T := by linarith
      have hΨDeriv : HasDerivAt (fun s : ℝ => Ψ (((q, (1 / 2 : ℂ)), x), s))
          ((1 / 2 : ℂ) • F (q, Ψ (((q, (1 / 2 : ℂ)), x), 2 * r))) (2 * r) :=
        ((hΨData (q, 1 / 2) hHalf x hxR).2.1 (2 * r) ⟨h2rPos.le, h2rLtT.le⟩).1.hasDerivAt
          (Icc_mem_nhds h2rPos h2rLtT)
      have h2Lin : HasDerivAt (fun u : ℝ => 2 * u) 2 r := by
        simpa using (hasDerivAt_id r).const_mul (2 : ℝ)
      have hRHS : HasDerivAt (fun u : ℝ => Ψ (((q, (1 / 2 : ℂ)), x), 2 * u))
          (F (q, Ψ (((q, (1 / 2 : ℂ)), x), 2 * r))) r := by
        refine (hΨDeriv.scomp r h2Lin).congr_deriv ?_
        rw [← Complex.coe_smul (x := (2 : ℝ)), smul_smul]
        norm_num
      have hEqAt : g (r : ℂ) = Ψ (((q, (1 / 2 : ℂ)), x), 2 * r) := hEqEv.self_of_nhds
      have hSame := hLHS.unique (hRHS.congr_of_eventuallyEq hEqEv)
      rw [← hEqAt] at hSame
      exact sub_eq_zero.mpr hSame
    let z₀ : ℂ := ((rFlow / 4 : ℝ) : ℂ)
    have hz₀ : z₀ ∈ Metric.ball (0 : ℂ) rFlow := by
      rw [Metric.mem_ball, dist_zero_right]
      dsimp [z₀]
      rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      linarith
    have hFreq : ∃ᶠ z in 𝓝[≠] z₀, h z = 0 := by
      rw [Filter.frequently_iff]
      intro s hs
      rw [mem_nhdsWithin] at hs
      obtain ⟨V, hVopen, hz₀V, hVs⟩ := hs
      obtain ⟨ε, hε, hεV⟩ := Metric.isOpen_iff.mp hVopen z₀ hz₀V
      let δ : ℝ := min (ε / 2) (rFlow / 8)
      have hδ : 0 < δ := lt_min (by positivity) (by positivity)
      let z : ℂ := ((rFlow / 4 + δ : ℝ) : ℂ)
      refine ⟨z, hVs ⟨hεV ?_, ?_⟩, hRealEq (rFlow / 4 + δ) ⟨by linarith, by
        have : δ ≤ rFlow / 8 := min_le_right _ _
        linarith⟩⟩
      · rw [Metric.mem_ball, dist_eq_norm]
        dsimp [z, z₀]
        rw [← Complex.ofReal_sub, Complex.norm_real, add_sub_cancel_left,
          Real.norm_of_nonneg hδ.le]
        have : δ ≤ ε / 2 := min_le_left _ _
        linarith
      · intro hEq
        dsimp [z, z₀] at hEq
        have hR' : rFlow / 4 + δ = rFlow / 4 := Complex.ofReal_injective hEq
        linarith
    have hZeroAll := AnalyticOnNhd.eqOn_zero_of_preconnected_of_frequently_eq_zero hhAn
      (convex_ball (0 : ℂ) rFlow).isPreconnected hz₀ hFreq
    intro z hz
    have hhz : deriv g z = F (q, g z) := sub_eq_zero.mp (hZeroAll hz)
    rw [← hhz]
    exact (hgAn z hz).differentiableAt.hasDerivAt
  refine ⟨hInit, ?_⟩
  intro p hp
  have hpn : ‖p‖ < rFlow := ucf_mem_prod_ball hp
  have hxFlow : p.1 ∈ Metric.ball (0 : S) rFlow := by
    rw [Metric.mem_ball, dist_zero_right]
    exact (norm_fst_le p).trans_lt hpn
  have hzFlow : p.2 ∈ Metric.ball (0 : ℂ) rFlow := by
    rw [Metric.mem_ball, dist_zero_right]
    exact (norm_snd_le p).trans_lt hpn
  obtain ⟨hxR, _, hcz⟩ := hMemBall hp
  have hStay : ‖Φ (q, p)‖ ≤ 3 * R / 4 :=
    ((hΨData (q, cScale * p.2) ⟨hq, hcz⟩ p.1 hxR).2.1 (T / 2) hT2).2
  have hODE : HasDerivAt (fun t : ℂ => Φ (q, (p.1, t))) (F (q, Φ (q, p))) p.2 :=
    hODE_all p.1 hxFlow p.2 hzFlow
  have hDisp : ‖Φ (q, p) - p.1‖ ≤ M * ‖p.2‖ := by
    let γ : ℝ → S := fun u => Φ (q, (p.1, (u : ℂ) * p.2))
    have hSeg (u : ℝ) (hu : u ∈ Set.Icc (0 : ℝ) 1) :
        (u : ℂ) * p.2 ∈ Metric.ball (0 : ℂ) rFlow := by
      rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg hu.1]
      calc u * ‖p.2‖ ≤ 1 * ‖p.2‖ := mul_le_mul_of_nonneg_right hu.2 (norm_nonneg _)
        _ < rFlow := by rw [one_mul]; exact (norm_snd_le p).trans_lt hpn
    have hSegStay (u : ℝ) (hu : u ∈ Set.Icc (0 : ℝ) 1) :
        γ u ∈ Metric.ball (0 : S) R := by
      have hpair := ucf_mk_mem_prod_ball hxFlow (hSeg u hu)
      obtain ⟨hx', _, hcz'⟩ := hMemBall hpair
      have hnb := ((hΨData (q, cScale * ((u : ℂ) * p.2)) ⟨hq, hcz'⟩ p.1 hx').2.1 (T / 2) hT2).2
      rw [Metric.mem_ball, dist_zero_right]
      linarith
    have hγD (u : ℝ) (hu : u ∈ Set.Icc (0 : ℝ) 1) :
        HasDerivWithinAt γ (p.2 • F (q, γ u)) (Set.Icc (0 : ℝ) 1) u := by
      have hC := hODE_all p.1 hxFlow ((u : ℂ) * p.2) (hSeg u hu)
      have hLine : HasDerivAt (fun s : ℝ => (s : ℂ) * p.2) p.2 u := by
        simpa only [Complex.ofRealCLM_apply, Complex.ofReal_one, one_mul] using
          ((Complex.ofRealCLM.hasFDerivAt (x := u)).hasDerivAt).mul_const p.2
      have hComp := (hC.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt u hLine
      exact hComp.hasDerivWithinAt.congr_deriv (by simp [γ])
    have hγNorm (u : ℝ) (hu : u ∈ Set.Icc (0 : ℝ) 1) :
        ‖p.2 • F (q, γ u)‖ ≤ M * ‖p.2‖ := by
      rw [norm_smul, mul_comm]
      exact mul_le_mul_of_nonneg_right (hFM (q, γ u) ⟨hq, hSegStay u hu⟩) (norm_nonneg _)
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hγD hγNorm
      (convex_Icc (0 : ℝ) 1) (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one)
    have hγ0 : γ 0 = p.1 := by
      simpa only [γ, Complex.ofReal_zero, zero_mul] using hInit p.1 hxFlow
    have hγ1 : γ 1 = Φ (q, p) := by simp [γ]
    rw [hγ1, hγ0] at hmvt
    simpa only [sub_zero, norm_one, mul_one] using hmvt
  exact ⟨hStay, hDisp, hODE⟩

end ProjectiveTwistorEinsteinGerms.Cards
