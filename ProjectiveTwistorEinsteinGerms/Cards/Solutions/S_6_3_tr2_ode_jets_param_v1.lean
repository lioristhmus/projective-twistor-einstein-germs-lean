module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_tr2_ode_jets_param
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_tr2_uniform_remainder
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_ode_congruent
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_taylor_coeff_bound
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_taylor_hasSum
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_geometric_tail
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Filter Set

open scoped Topology

private theorem tr2_ode_jets_param (tr2_uniform_remainder : T_6_3_taylor_coeff_bound → T_6_3_taylor_hasSum → T_6_3_geometric_tail → T_6_3_tr2_uniform_remainder)
    (ode : T_6_jet_ode_congruent) (coeff : T_6_3_taylor_coeff_bound)
    (series : T_6_3_taylor_hasSum) (tail : T_6_3_geometric_tail)
    {Z S : Type} [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    [NormedAddCommGroup S] [NormedSpace ℂ S] [CompleteSpace S]
    (N : ℕ) (V W : ℂ × S → S) (f g : ℂ × Z × ℂ → S) (z₀ : Z) (u₀ : S)
    (hV : AnalyticAt ℂ V (0, u₀)) (hW : AnalyticAt ℂ W (0, u₀))
    (hf : AnalyticAt ℂ f (0, z₀, 0)) (hg : AnalyticAt ℂ g (0, z₀, 0))
    (centers : f (0, z₀, 0) = u₀ ∧ g (0, z₀, 0) = u₀)
    (initial : ∀ᶠ z in 𝓝 z₀, ∀ k ≤ N,
      ampTaylorCoeff (fun ε => f (ε, z, 0) - g (ε, z, 0)) k = 0)
    (laws : ∀ᶠ p : ℂ × Z × ℂ in 𝓝 (0, z₀, 0),
      HasDerivAt (fun t => f (p.1, p.2.1, t)) (V (p.1, f p)) p.2.2 ∧
      HasDerivAt (fun t => g (p.1, p.2.1, t)) (W (p.1, g p)) p.2.2)
    (fieldJet : ∀ᶠ u in 𝓝 u₀, ∀ k ≤ N,
      ampTaylorCoeff (fun ε => V (ε, u) - W (ε, u)) k = 0) :
    ∃ b : ℝ, 0 < b ∧ ∀ z ∈ Metric.ball z₀ b, ∀ t ∈ Metric.ball (0 : ℂ) b, ∀ k ≤ N,
      ampTaylorCoeff (fun ε => f (ε, z, t) - g (ε, z, t)) k = 0 := by
  obtain ⟨r, C, hr, hC, remainder⟩ :=
    tr2_uniform_remainder coeff series tail N (fun p => V p - W p) u₀ (hV.sub hW) fieldJet
  have startA : AnalyticAt ℂ (fun p : ℂ × Z => (p.1, p.2, (0 : ℂ))) ((0 : ℂ), z₀) :=
    analyticAt_fst.prod (analyticAt_snd.prod analyticAt_const)
  have startDiff : AnalyticAt ℂ (fun p : ℂ × Z => f (p.1, p.2, 0) - g (p.1, p.2, 0))
      ((0 : ℂ), z₀) :=
    AnalyticAt.comp_of_eq (hf.sub hg) startA rfl
  obtain ⟨a, C₀, ha, _, initialBound⟩ :=
    tr2_uniform_remainder coeff series tail N _ z₀ startDiff initial
  obtain ⟨K, U, hU, lip⟩ := hW.hasStrictFDerivAt.exists_lipschitzOnWith
  obtain ⟨l, hl, lU⟩ := Metric.mem_nhds_iff.mp hU
  let m := min r l
  have hm : 0 < m := lt_min hr hl
  let D := Metric.ball u₀ m
  have floc : ∀ᶠ p : ℂ × Z × ℂ in 𝓝 (0, z₀, 0), f p ∈ D := by
    apply hf.continuousAt.tendsto.eventually
    rw [centers.1]
    exact Metric.ball_mem_nhds u₀ hm
  have gloc : ∀ᶠ p : ℂ × Z × ℂ in 𝓝 (0, z₀, 0), g p ∈ D := by
    apply hg.continuousAt.tendsto.eventually
    rw [centers.2]
    exact Metric.ball_mem_nhds u₀ hm
  obtain ⟨δ, hδ, box⟩ := Metric.eventually_nhds_iff.mp
    (hf.eventually_analyticAt.and (hg.eventually_analyticAt.and (floc.and (gloc.and laws))))
  let b := min m (min δ a)
  have hb : 0 < b := lt_min hm (lt_min hδ ha)
  have bm : b ≤ m := min_le_left _ _
  have bδ : b ≤ δ := (min_le_right _ _).trans (min_le_left _ _)
  have ba : b ≤ a := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨b, hb, fun z hz t ht => ?_⟩
  let scale := fun s : ℝ => (s : ℂ) * t
  have scaled (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : ‖scale s‖ < b := by
    change ‖(s : ℂ) * t‖ < b
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) hs.2).trans_lt (mem_ball_zero_iff.mp ht)
  have launch (ε : ℂ) (hε : ε ∈ Metric.ball 0 b) (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :=
    box (y := (ε, z, scale s)) (by
      rw [Prod.dist_eq, max_lt_iff, Prod.dist_eq, max_lt_iff, dist_zero_right, dist_zero_right]
      exact ⟨(mem_ball_zero_iff.mp hε).trans_le bδ, (Metric.mem_ball.mp hz).trans_le bδ,
        (scaled s hs).trans_le bδ⟩)
  let Vt : ℂ → ℝ → S → S := fun ε _ u => t • V (ε, u)
  let Wt : ℂ → ℝ → S → S := fun ε _ u => t • W (ε, u)
  let ft : ℂ → ℝ → S := fun ε s => f (ε, z, scale s)
  let gt : ℂ → ℝ → S := fun ε s => g (ε, z, scale s)
  have db (ε : ℂ) (hε : ε ∈ Metric.ball 0 b) (u : S) (hu : u ∈ D) :
      ‖V (ε, u) - W (ε, u)‖ ≤ C * ‖ε‖ ^ (N + 1) :=
    remainder ε (Metric.ball_subset_ball (bm.trans (min_le_left _ _)) hε)
      u (Metric.ball_subset_ball (min_le_left _ _) hu)
  have compare (ε : ℂ) (hε : ε ∈ Metric.ball 0 b) (s : ℝ) (_hs : s ∈ Icc (0 : ℝ) 1)
      (u : S) (hu : u ∈ D) : ‖Vt ε s u - Wt ε s u‖ ≤ (‖t‖ * C) * ‖ε‖ ^ (N + 1) := by
    change ‖t • V (ε, u) - t • W (ε, u)‖ ≤ _
    rw [← smul_sub, norm_smul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (db ε hε u hu) (norm_nonneg _)
  have lips (ε : ℂ) (hε : ε ∈ Metric.ball 0 b) (s : ℝ) (_hs : s ∈ Icc (0 : ℝ) 1) :
      LipschitzOnWith (‖t‖₊ * K) (Wt ε s) D := by
    have pU (u : S) (hu : u ∈ D) : (ε, u) ∈ U := by
      apply lU
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
      exact ⟨(Metric.mem_ball.mp hε).trans_le (bm.trans (min_le_right _ _)),
        (Metric.mem_ball.mp hu).trans_le (min_le_right _ _)⟩
    apply LipschitzOnWith.of_dist_le_mul
    intro u hu v hv
    have hs := lip.dist_le_mul (ε, u) (pU u hu) (ε, v) (pU v hv)
    rw [Prod.dist_eq, dist_self, max_eq_right (dist_nonneg (x := u) (y := v))] at hs
    change dist (t • W (ε, u)) (t • W (ε, v)) ≤ _
    rw [dist_eq_norm, ← smul_sub, norm_smul, NNReal.coe_mul, coe_nnnorm, mul_assoc]
    exact mul_le_mul_of_nonneg_left (by simpa only [dist_eq_norm] using hs) (norm_nonneg _)
  have sol (ε : ℂ) (hε : ε ∈ Metric.ball 0 b) :
      ‖ft ε 0 - gt ε 0‖ ≤ C₀ * ‖ε‖ ^ (N + 1) ∧
      ∀ s ∈ Icc (0 : ℝ) 1,
        HasDerivWithinAt (ft ε) (Vt ε s (ft ε s)) (Icc 0 1) s ∧
        HasDerivWithinAt (gt ε) (Wt ε s (gt ε s)) (Icc 0 1) s ∧
        ft ε s ∈ D ∧ gt ε s ∈ D := by
    refine ⟨?_, fun s hs => ?_⟩
    · simpa only [ft, gt, scale, Complex.ofReal_zero, zero_mul] using
        initialBound ε (Metric.ball_subset_ball ba hε) z (Metric.ball_subset_ball ba hz)
    · obtain ⟨_, _, fD, gD, fL, gL⟩ := launch ε hε s hs
      let L : ℝ →L[ℝ] ℂ := ((ContinuousLinearMap.toSpanSingleton ℂ t).restrictScalars ℝ).comp
        Complex.ofRealCLM
      have hL (y : ℝ) : L y = scale y := by
        simp only [L, scale, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.coe_restrictScalars', Complex.ofRealCLM_apply,
          ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]
      have fLc : HasFDerivAt (fun w => f (ε, z, w))
          ((ContinuousLinearMap.toSpanSingleton ℂ (V (ε, f (ε, z, scale s)))).restrictScalars ℝ)
          (L s) := by rw [hL]; exact fL.hasFDerivAt.restrictScalars ℝ
      have gLc : HasFDerivAt (fun w => g (ε, z, w))
          ((ContinuousLinearMap.toSpanSingleton ℂ (W (ε, g (ε, z, scale s)))).restrictScalars ℝ)
          (L s) := by rw [hL]; exact gL.hasFDerivAt.restrictScalars ℝ
      refine ⟨?_, ?_, fD, gD⟩
      · simpa only [Function.comp_def, ft, Vt, hL, scale, Complex.ofReal_one, one_mul,
          ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars',
          ContinuousLinearMap.toSpanSingleton_apply] using!
          (fLc.comp s L.hasFDerivAt).hasDerivAt.hasDerivWithinAt (s := Icc 0 1)
      · simpa only [Function.comp_def, gt, Wt, hL, scale, Complex.ofReal_one, one_mul,
          ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars',
          ContinuousLinearMap.toSpanSingleton_apply] using!
          (gLc.comp s L.hasFDerivAt).hasDerivAt.hasDerivWithinAt (s := Icc 0 1)
  have analytic (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
      DifferentiableOn ℂ (fun ε => ft ε s) (Metric.ball 0 b) ∧
      DifferentiableOn ℂ (fun ε => gt ε s) (Metric.ball 0 b) := by
    have line (ε : ℂ) : AnalyticAt ℂ (fun w => (w, z, scale s)) ε :=
      analyticAt_id.prod analyticAt_const
    exact ⟨fun ε hε => ((launch ε hε s hs).1.comp
      (f := fun w => (w, z, scale s)) (line ε)).differentiableAt.differentiableWithinAt,
      fun ε hε => ((launch ε hε s hs).2.1.comp
        (f := fun w => (w, z, scale s)) (line ε)).differentiableAt.differentiableWithinAt⟩
  have result := (ode S N Vt Wt ft gt D b 1 (‖t‖ * C) C₀ (‖t‖₊ * K)
    hb compare lips sol analytic).2 1 ⟨zero_le_one, le_rfl⟩
  simpa only [ft, gt, scale, Complex.ofReal_one, one_mul] using result

/-- The card `T_6_3_tr2_ode_jets_param`. -/
theorem S_6_3_tr2_ode_jets_param_v1
    (h1 : T_6_3_tr2_uniform_remainder)
    (h2 : T_6_jet_ode_congruent)
    (h3 : T_6_3_taylor_coeff_bound)
    (h4 : T_6_3_taylor_hasSum)
    (h5 : T_6_3_geometric_tail) :
    T_6_3_tr2_ode_jets_param := by
  unfold T_6_3_tr2_ode_jets_param
  intro Z S x_7 x_8 x_9 x_10 x_11 N V W f g z₀ u₀ hV hW hf hg centers initial laws fieldJet
  exact @tr2_ode_jets_param (fun _ _ _ => h1) h2 h3 h4 h5 Z S x_7 x_8 x_9 x_10 x_11 N V W f g z₀ u₀ hV hW hf hg centers initial laws fieldJet

end ProjectiveTwistorEinsteinGerms.Cards
