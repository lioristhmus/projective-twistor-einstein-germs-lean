module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_transverse_jet_cauchy_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_taylor_coeff_bound
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_taylor_hasSum
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_cauchy_tail
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_amp_coeff_spatial_deriv
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_trunc_value_at_one
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Linear
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Topology.Compactness.Compact

/-!
# Proof of `T_6_3_transverse_jet_cauchy_v1`

Proves `HasTransverseJetCauchyBounds a B X` across all fourteen stored component families
(manuscript L1307), covering both:
1. all finite-order pure spatial derivatives `iteratedFDeriv ℂ m` uniformly over
   `a.retained × closedBall 0 B.Tc × B.D.core s` (using the maximum modulus principle on
   `closedBall 0 B.Tc` and an `m`-fold dimension-free Cauchy derivative bound on `ball x margin`),
2. all finite-order joint parameter-and-space derivatives `iteratedFDeriv ℂ m` on
   `GenerationParam k × E` uniformly over `a.retained × closedBall 0 B.Tc × K` for every compact
   `K ⊆ B.D.core s` (using compact finite-subcover thickening inside open `B.nearby` and
   `B.D.parent s` + the same `m`-fold Cauchy bound + `T_6_amp_coeff_spatial_deriv` +
   `T_6_3_cauchy_tail`).
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Set Filter
open scoped Topology BigOperators

section TransverseJetCauchy

private def cauchyBound : ℕ → ℝ → ℝ → ℝ
  | 0, _, M => M
  | m + 1, r, M => cauchyBound m (r / 2) M / (r / 4)

private theorem cauchyBound_nonneg (m : ℕ) :
    ∀ {r M : ℝ}, 0 < r → 0 ≤ M → 0 ≤ cauchyBound m r M := by
  induction m with
  | zero =>
    intro _ _ _ hM
    exact hM
  | succ m ih =>
    intro r M hr hM
    exact div_nonneg (ih (half_pos hr) hM) (by positivity)

private theorem analyticAt_iteratedFDeriv {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : E → ℂ} {x : E} (hf : AnalyticAt ℂ f x) (m : ℕ) :
    AnalyticAt ℂ (iteratedFDeriv ℂ m f) x := by
  obtain ⟨r, hr, hBall⟩ := Metric.eventually_nhds_iff.mp hf.eventually_analyticAt
  have hOn : AnalyticOnNhd ℂ f (Metric.ball x r) := fun y hy => hBall hy
  exact (hOn.iteratedFDeriv m) x (Metric.mem_ball_self hr)

private theorem hasDerivAt_iteratedFDeriv_line {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {f : E → ℂ} {x : E} (hf : AnalyticAt ℂ f x) (m : ℕ)
    (v : Fin (m + 1) → E) :
    HasDerivAt (fun t : ℂ => iteratedFDeriv ℂ m f (x + t • v 0) (Fin.tail v))
      (iteratedFDeriv ℂ (m + 1) f x v) 0 := by
  have hDiff : DifferentiableAt ℂ (iteratedFDeriv ℂ m f) x :=
    (analyticAt_iteratedFDeriv hf m).differentiableAt
  have hLine : HasDerivAt (fun t : ℂ => x + t • v 0) (v 0) 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).smul_const (v 0)).const_add x
  have hComp : HasDerivAt (fun t : ℂ => iteratedFDeriv ℂ m f (x + t • v 0))
      (fderiv ℂ (iteratedFDeriv ℂ m f) x (v 0)) 0 := by
    have h0 : x + (0 : ℂ) • v 0 = x := by simp
    have hFD : HasFDerivAt (iteratedFDeriv ℂ m f) (fderiv ℂ (iteratedFDeriv ℂ m f) x)
        (x + (0 : ℂ) • v 0) := by
      rw [h0]
      exact hDiff.hasFDerivAt
    exact hFD.comp_hasDerivAt 0 hLine
  let ev : ContinuousMultilinearMap ℂ (fun _ : Fin m => E) ℂ →L[ℂ] ℂ :=
    ContinuousMultilinearMap.apply ℂ (fun _ : Fin m => E) ℂ (Fin.tail v)
  have hEv : HasDerivAt (fun t : ℂ => ev (iteratedFDeriv ℂ m f (x + t • v 0)))
      (ev (fderiv ℂ (iteratedFDeriv ℂ m f) x (v 0))) 0 :=
    ev.hasFDerivAt.comp_hasDerivAt 0 hComp
  rw [iteratedFDeriv_succ_apply_left]
  exact hEv

private theorem analytic_iteratedFDeriv_bound (hCoeffBound : T_6_3_taylor_coeff_bound)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (m : ℕ) :
    ∀ {f : E → ℂ} {x : E} {r M : ℝ},
      0 < r → 0 ≤ M → AnalyticOnNhd ℂ f (Metric.ball x r) →
      (∀ y ∈ Metric.ball x r, ‖f y‖ ≤ M) →
      ∀ v : Fin m → E, (∀ j, ‖v j‖ ≤ 1) →
        ‖iteratedFDeriv ℂ m f x v‖ ≤ cauchyBound m r M := by
  induction m with
  | zero =>
    intro f x r M hr _ _ hM v _
    simpa [cauchyBound, iteratedFDeriv_zero_apply] using hM x (Metric.mem_ball_self hr)
  | succ m ih =>
    intro f x r M hr hM hf hBound v hv
    let h : ℂ → ℂ := fun t => iteratedFDeriv ℂ m f (x + t • v 0) (Fin.tail v)
    have hLineIn : ∀ t ∈ Metric.ball (0 : ℂ) (r / 2), x + t • v 0 ∈ Metric.ball x r := by
      intro t ht
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul]
      rw [Metric.mem_ball, dist_zero_right] at ht
      have h1 : ‖t‖ * ‖v 0‖ ≤ ‖t‖ := by
        simpa [mul_one] using mul_le_mul_of_nonneg_left (hv 0) (norm_nonneg t)
      linarith
    have hAnaH : AnalyticOnNhd ℂ h (Metric.ball (0 : ℂ) (r / 2)) := by
      intro t ht
      have hLineAna : AnalyticAt ℂ (fun s : ℂ => x + s • v 0) t :=
        analyticAt_const.add (analyticAt_id.smul analyticAt_const)
      have hIterAna : AnalyticAt ℂ (iteratedFDeriv ℂ m f) (x + t • v 0) :=
        analyticAt_iteratedFDeriv (hf (x + t • v 0) (hLineIn t ht)) m
      let ev : ContinuousMultilinearMap ℂ (fun _ : Fin m => E) ℂ →L[ℂ] ℂ :=
        ContinuousMultilinearMap.apply ℂ (fun _ : Fin m => E) ℂ (Fin.tail v)
      exact (ev.analyticAt _).comp (f := fun s : ℂ => iteratedFDeriv ℂ m f (x + s • v 0))
        (hIterAna.comp (f := fun s : ℂ => x + s • v 0) hLineAna)
    have hSub : Metric.closedBall (0 : ℂ) (r / 4) ⊆ Metric.ball (0 : ℂ) (r / 2) :=
      Metric.closedBall_subset_ball (by linarith)
    have hDiffH : DifferentiableOn ℂ h (Metric.ball (0 : ℂ) (r / 4)) :=
      (hAnaH.mono (Metric.ball_subset_closedBall.trans hSub)).differentiableOn
    have hContH : ContinuousOn h (Metric.closedBall (0 : ℂ) (r / 4)) :=
      (hAnaH.mono hSub).continuousOn
    have hCircle : ∀ t : ℂ, ‖t‖ = r / 4 → ‖h t‖ ≤ cauchyBound m (r / 2) M := by
      intro t ht
      have hBallSub : Metric.ball (x + t • v 0) (r / 2) ⊆ Metric.ball x r := by
        intro y hy
        rw [Metric.mem_ball] at hy ⊢
        calc
          dist y x ≤ dist y (x + t • v 0) + dist (x + t • v 0) x := dist_triangle _ _ _
          _ = dist y (x + t • v 0) + ‖t • v 0‖ := by
            rw [dist_eq_norm (x + t • v 0) x, add_sub_cancel_left]
          _ = dist y (x + t • v 0) + ‖t‖ * ‖v 0‖ := by rw [norm_smul]
          _ ≤ dist y (x + t • v 0) + ‖t‖ := by
            gcongr
            simpa [mul_one] using mul_le_mul_of_nonneg_left (hv 0) (norm_nonneg t)
          _ < r / 2 + r / 4 := by linarith
          _ < r := by linarith
      exact ih (half_pos hr) hM (hf.mono hBallSub) (fun y hy => hBound y (hBallSub hy))
        (Fin.tail v) (fun j => hv j.succ)
    have hC1 := hCoeffBound ℂ h (r / 4) (cauchyBound m (r / 2) M) (by linarith)
      hDiffH hContH hCircle 1
    have hDeriv0 : ampTaylorCoeff h 1 = iteratedFDeriv ℂ (m + 1) f x v := by
      have hD : deriv h 0 = iteratedFDeriv ℂ (m + 1) f x v :=
        (hasDerivAt_iteratedFDeriv_line (hf x (Metric.mem_ball_self hr)) m v).deriv
      simp [ampTaylorCoeff, iteratedDeriv_one, hD]
    rw [hDeriv0, pow_one] at hC1
    exact hC1

private theorem iteratedFDeriv_second_var {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (m : ℕ) : ∀ {F : ℂ × E → ℂ} {ε : ℂ} {x : E}, AnalyticAt ℂ F (ε, x) →
      ∀ v : Fin m → E,
        iteratedFDeriv ℂ m (fun y : E => F (ε, y)) x v =
          iteratedFDeriv ℂ m F (ε, x) (fun j => (0, v j)) := by
  induction m with
  | zero =>
    intro F ε x _ v
    simp [iteratedFDeriv_zero_apply]
  | succ m ih =>
    intro F ε x hF v
    have hSliceAna : AnalyticAt ℂ (fun y : E => F (ε, y)) x :=
      hF.comp (f := fun y : E => (ε, y)) (analyticAt_const.prod analyticAt_id)
    have hD1 : HasDerivAt (fun t : ℂ => iteratedFDeriv ℂ m (fun y => F (ε, y))
        (x + t • v 0) (Fin.tail v))
        (iteratedFDeriv ℂ (m + 1) (fun y => F (ε, y)) x v) 0 :=
      hasDerivAt_iteratedFDeriv_line hSliceAna m v
    have hD2 : HasDerivAt (fun t : ℂ => iteratedFDeriv ℂ m F (ε, x + t • v 0)
        (fun j => (0, Fin.tail v j)))
        (iteratedFDeriv ℂ (m + 1) F (ε, x) (fun j => (0, v j))) 0 := by
      have hDiff : DifferentiableAt ℂ (iteratedFDeriv ℂ m F) (ε, x) :=
        (analyticAt_iteratedFDeriv hF m).differentiableAt
      have hLine : HasDerivAt (fun t : ℂ => (ε, x + t • v 0)) ((0 : ℂ), v 0) 0 := by
        have h1 : HasDerivAt (fun _ : ℂ => ε) 0 0 := hasDerivAt_const (0 : ℂ) ε
        have h2 : HasDerivAt (fun t : ℂ => x + t • v 0) (v 0) 0 := by
          simpa using ((hasDerivAt_id (0 : ℂ)).smul_const (v 0)).const_add x
        exact h1.prodMk h2
      have hComp : HasDerivAt (fun t : ℂ => iteratedFDeriv ℂ m F (ε, x + t • v 0))
          (fderiv ℂ (iteratedFDeriv ℂ m F) (ε, x) (0, v 0)) 0 := by
        have h0 : (ε, x + (0 : ℂ) • v 0) = (ε, x) := by simp
        have hFD : HasFDerivAt (iteratedFDeriv ℂ m F) (fderiv ℂ (iteratedFDeriv ℂ m F) (ε, x))
            (ε, x + (0 : ℂ) • v 0) := by
          rw [h0]
          exact hDiff.hasFDerivAt
        exact hFD.comp_hasDerivAt 0 hLine
      let ev : ContinuousMultilinearMap ℂ (fun _ : Fin m => ℂ × E) ℂ →L[ℂ] ℂ :=
        ContinuousMultilinearMap.apply ℂ (fun _ : Fin m => ℂ × E) ℂ (fun j => (0, Fin.tail v j))
      have hEv : HasDerivAt (fun t : ℂ => ev (iteratedFDeriv ℂ m F (ε, x + t • v 0)))
          (ev (fderiv ℂ (iteratedFDeriv ℂ m F) (ε, x) (0, v 0))) 0 :=
        ev.hasFDerivAt.comp_hasDerivAt 0 hComp
      have hTailEq : Fin.tail (fun j : Fin (m + 1) => ((0 : ℂ), v j)) =
          (fun j : Fin m => ((0 : ℂ), Fin.tail v j)) := rfl
      rw [iteratedFDeriv_succ_apply_left, hTailEq]
      exact hEv
    have hEqEv : (fun t : ℂ => iteratedFDeriv ℂ m (fun y => F (ε, y)) (x + t • v 0) (Fin.tail v))
        =ᶠ[𝓝 (0 : ℂ)]
        (fun t : ℂ => iteratedFDeriv ℂ m F (ε, x + t • v 0) (fun j => (0, Fin.tail v j))) := by
      have hLineCont : ContinuousAt (fun t : ℂ => (ε, x + t • v 0)) 0 :=
        continuousAt_const.prodMk (continuousAt_const.add (continuousAt_id.smul continuousAt_const))
      have hEvAna : ∀ᶠ t in 𝓝 (0 : ℂ), AnalyticAt ℂ F (ε, x + t • v 0) :=
        hLineCont.eventually (by simpa using hF.eventually_analyticAt)
      filter_upwards [hEvAna] with t ht
      exact ih ht (Fin.tail v)
    exact (hD1.congr_of_eventuallyEq hEqEv.symm).unique hD2

private theorem analyticAt_amp_iteratedFDeriv {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {F : ℂ × E → ℂ} {ε₀ : ℂ} {x : E} (hF : AnalyticAt ℂ F (ε₀, x)) (m : ℕ) (v : Fin m → E) :
    AnalyticAt ℂ (fun ε : ℂ => iteratedFDeriv ℂ m (fun y => F (ε, y)) x v) ε₀ := by
  have hG : AnalyticAt ℂ (fun ε : ℂ => iteratedFDeriv ℂ m F (ε, x) (fun j => (0, v j))) ε₀ := by
    let ev : ContinuousMultilinearMap ℂ (fun _ : Fin m => ℂ × E) ℂ →L[ℂ] ℂ :=
      ContinuousMultilinearMap.apply ℂ (fun _ : Fin m => ℂ × E) ℂ (fun j => (0, v j))
    exact (ev.analyticAt _).comp (f := fun ε : ℂ => iteratedFDeriv ℂ m F (ε, x))
      ((analyticAt_iteratedFDeriv hF m).comp (f := fun ε : ℂ => (ε, x))
        (analyticAt_id.prod analyticAt_const))
  refine hG.congr ?_
  have hCont : ContinuousAt (fun ε : ℂ => (ε, x)) ε₀ := continuousAt_id.prodMk continuousAt_const
  filter_upwards [hCont.eventually hF.eventually_analyticAt] with ε hε
  exact (iteratedFDeriv_second_var m hε v).symm

private theorem iteratedFDeriv_add_analytic {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (m : ℕ) : ∀ {f g : E → ℂ} {x : E}, AnalyticAt ℂ f x → AnalyticAt ℂ g x →
      ∀ v : Fin m → E,
        iteratedFDeriv ℂ m (fun y => f y + g y) x v =
          iteratedFDeriv ℂ m f x v + iteratedFDeriv ℂ m g x v := by
  induction m with
  | zero =>
    intro f g x _ _ v
    simp [iteratedFDeriv_zero_apply]
  | succ m ih =>
    intro f g x hf hg v
    have hD1 : HasDerivAt (fun t : ℂ => iteratedFDeriv ℂ m (fun y => f y + g y)
        (x + t • v 0) (Fin.tail v))
        (iteratedFDeriv ℂ (m + 1) (fun y => f y + g y) x v) 0 :=
      hasDerivAt_iteratedFDeriv_line (hf.add hg) m v
    have hD2 : HasDerivAt (fun t : ℂ =>
        iteratedFDeriv ℂ m f (x + t • v 0) (Fin.tail v) +
        iteratedFDeriv ℂ m g (x + t • v 0) (Fin.tail v))
        (iteratedFDeriv ℂ (m + 1) f x v + iteratedFDeriv ℂ (m + 1) g x v) 0 :=
      (hasDerivAt_iteratedFDeriv_line hf m v).add (hasDerivAt_iteratedFDeriv_line hg m v)
    have hEqEv : (fun t : ℂ => iteratedFDeriv ℂ m (fun y => f y + g y)
        (x + t • v 0) (Fin.tail v)) =ᶠ[𝓝 (0 : ℂ)]
        (fun t : ℂ => iteratedFDeriv ℂ m f (x + t • v 0) (Fin.tail v) +
          iteratedFDeriv ℂ m g (x + t • v 0) (Fin.tail v)) := by
      have hLineCont : ContinuousAt (fun t : ℂ => x + t • v 0) 0 :=
        continuousAt_const.add (continuousAt_id.smul continuousAt_const)
      have hEvF : ∀ᶠ t in 𝓝 (0 : ℂ), AnalyticAt ℂ f (x + t • v 0) :=
        hLineCont.eventually (by simpa using hf.eventually_analyticAt)
      have hEvG : ∀ᶠ t in 𝓝 (0 : ℂ), AnalyticAt ℂ g (x + t • v 0) :=
        hLineCont.eventually (by simpa using hg.eventually_analyticAt)
      filter_upwards [hEvF, hEvG] with t hft hgt
      exact ih hft hgt (Fin.tail v)
    exact (hD1.congr_of_eventuallyEq hEqEv.symm).unique hD2

private theorem iteratedFDeriv_finset_sum_apply {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {ι : Type} (s : Finset ι) (g : ι → E → ℂ) (m : ℕ) (x : E) (v : Fin m → E)
    (hg : ∀ n ∈ s, AnalyticAt ℂ (g n) x) :
    iteratedFDeriv ℂ m (fun y => ∑ n ∈ s, g n y) x v =
      ∑ n ∈ s, iteratedFDeriv ℂ m (g n) x v := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp
  | @insert a s ha ih =>
    have haAna : AnalyticAt ℂ (g a) x := hg a (Finset.mem_insert_self a s)
    have hsAna : AnalyticAt ℂ (fun y => ∑ n ∈ s, g n y) x :=
      Finset.analyticAt_fun_sum s fun n hn => hg n (Finset.mem_insert_of_mem hn)
    have hSumEq : (fun y => ∑ n ∈ insert a s, g n y) =
        fun y => g a y + ∑ n ∈ s, g n y := by
      funext y
      exact Finset.sum_insert ha
    rw [hSumEq, iteratedFDeriv_add_analytic m haAna hsAna v,
      ih (fun n hn => hg n (Finset.mem_insert_of_mem hn)), Finset.sum_insert ha]

private theorem max_modulus_closedBall (hCoeffBound : T_6_3_taylor_coeff_bound)
    (hTaylorHasSum : T_6_3_taylor_hasSum)
    {f : ℂ → ℂ} {T M : ℝ} (hT : 0 < T) (hM : 0 ≤ M)
    (hd : DifferentiableOn ℂ f (Metric.ball 0 T))
    (hc : ContinuousOn f (Metric.closedBall 0 T))
    (hb : ∀ ε : ℂ, ‖ε‖ = T → ‖f ε‖ ≤ M) :
    ∀ ε ∈ Metric.closedBall (0 : ℂ) T, ‖f ε‖ ≤ M := by
  intro ε hε
  rw [Metric.mem_closedBall, dist_zero_right] at hε
  rcases eq_or_lt_of_le hε with hEq | hLt
  · exact hb ε hEq
  · let r : ℝ := ‖ε‖ / T
    have hr0 : 0 ≤ r := div_nonneg (norm_nonneg ε) hT.le
    have hr1 : r < 1 := (div_lt_one hT).mpr hLt
    let C : ℝ := (1 - r)⁻¹
    have hPowLe : ∀ N : ℕ, ‖f ε‖ ^ N ≤ C * M ^ N := by
      intro N
      let g : ℂ → ℂ := fun z => f z ^ N
      have hdg : DifferentiableOn ℂ g (Metric.ball 0 T) := hd.pow N
      have hcg : ContinuousOn g (Metric.closedBall 0 T) := hc.pow N
      have hbg : ∀ z : ℂ, ‖z‖ = T → ‖g z‖ ≤ M ^ N := by
        intro z hz
        simpa [g, norm_pow] using pow_le_pow_left₀ (norm_nonneg _) (hb z hz) N
      have hSum : HasSum (fun n => ε ^ n • ampTaylorCoeff g n) (g ε) :=
        hTaylorHasSum ℂ g T ε hdg hLt
      have hTerm : ∀ n : ℕ, ‖ε ^ n • ampTaylorCoeff g n‖ ≤ M ^ N * r ^ n := by
        intro n
        rw [norm_smul, norm_pow]
        have hCn := hCoeffBound ℂ g T (M ^ N) hT hdg hcg hbg n
        calc
          ‖ε‖ ^ n * ‖ampTaylorCoeff g n‖ ≤ ‖ε‖ ^ n * (M ^ N / T ^ n) :=
            mul_le_mul_of_nonneg_left hCn (pow_nonneg (norm_nonneg _) n)
          _ = M ^ N * (‖ε‖ / T) ^ n := by rw [div_pow]; ring
      have hGeom : HasSum (fun n : ℕ => M ^ N * r ^ n) (M ^ N * C) :=
        (hasSum_geometric_of_lt_one hr0 hr1).mul_left (M ^ N)
      have hNormSum : ‖g ε‖ ≤ M ^ N * C := by
        have hS1 : Summable (fun n => ‖ε ^ n • ampTaylorCoeff g n‖) :=
          Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hTerm hGeom.summable
        have hLe1 : ‖∑' n, ε ^ n • ampTaylorCoeff g n‖ ≤ ∑' n, ‖ε ^ n • ampTaylorCoeff g n‖ :=
          norm_tsum_le_tsum_norm hS1
        have hLe2 : ∑' n, ‖ε ^ n • ampTaylorCoeff g n‖ ≤ ∑' n, M ^ N * r ^ n :=
          hS1.tsum_le_tsum hTerm hGeom.summable
        rw [hSum.tsum_eq] at hLe1
        rw [hGeom.tsum_eq] at hLe2
        exact hLe1.trans hLe2
      simpa [g, norm_pow, mul_comm] using hNormSum
    by_contra hNot
    have hLtM : M < ‖f ε‖ := lt_of_not_ge hNot
    rcases eq_or_lt_of_le hM with rfl | hMpos
    · have h1 := hPowLe 1
      simp at h1
      simp [h1] at hLtM
    · have hGt1 : 1 < ‖f ε‖ / M := (one_lt_div hMpos).mpr hLtM
      obtain ⟨N, hN⟩ :=
        ((tendsto_pow_atTop_atTop_of_one_lt hGt1).eventually_gt_atTop C).exists
      have hLeN : (‖f ε‖ / M) ^ N ≤ C := by
        rw [div_pow, div_le_iff₀ (pow_pos hMpos N)]
        simpa [mul_comm] using hPowLe N
      linarith

private theorem compact_thickening {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [ProperSpace F] {K W : Set F} (hK : IsCompact K) (hW : IsOpen W) (hSub : K ⊆ W) :
    ∃ (δ : ℝ) (K' : Set F), 0 < δ ∧ IsCompact K' ∧ K' ⊆ W ∧
      ∀ x ∈ K, Metric.ball x δ ⊆ K' := by
  have hBall : ∀ x : K, ∃ r : ℝ, 0 < r ∧ Metric.closedBall x.1 (2 * r) ⊆ W := by
    intro x
    obtain ⟨ε, hε, hSubε⟩ := Metric.isOpen_iff.mp hW x.1 (hSub x.2)
    exact ⟨ε / 3, by linarith, (Metric.closedBall_subset_ball (by linarith)).trans hSubε⟩
  choose r hrPos hrSub using hBall
  obtain ⟨t, htCov⟩ := hK.elim_finite_subcover (fun x : K => Metric.ball x.1 (r x))
    (fun _ => Metric.isOpen_ball)
    (fun x hx => Set.mem_iUnion.mpr ⟨⟨x, hx⟩, Metric.mem_ball_self (hrPos ⟨x, hx⟩)⟩)
  by_cases ht : t.Nonempty
  · let δ := t.inf' ht r
    have hδ : 0 < δ := (Finset.lt_inf'_iff ht).mpr fun x _ => hrPos x
    let K' := ⋃ x ∈ t, Metric.closedBall x.1 (2 * r x)
    refine ⟨δ, K', hδ, t.isCompact_biUnion (fun x _ => isCompact_closedBall x.1 (2 * r x)), ?_, ?_⟩
    · intro y hy
      rcases Set.mem_iUnion₂.mp hy with ⟨x, _, hyx⟩
      exact hrSub x hyx
    · intro x hx y hy
      rcases Set.mem_iUnion₂.mp (htCov hx) with ⟨q, hqt, hxq⟩
      apply Set.mem_iUnion₂.mpr
      refine ⟨q, hqt, ?_⟩
      rw [Metric.mem_closedBall]
      rw [Metric.mem_ball] at hy hxq
      have hδq : δ ≤ r q := Finset.inf'_le r hqt
      linarith [dist_triangle y x q.1]
  · rw [Finset.not_nonempty_iff_eq_empty] at ht
    subst ht
    refine ⟨1, ∅, one_pos, isCompact_empty, Set.empty_subset _, fun x hx => ?_⟩
    have := htCov hx
    simp at this

private theorem component_transverse_jet_bounds
    (hCoeffBound : T_6_3_taylor_coeff_bound)
    (hTaylorHasSum : T_6_3_taylor_hasSum)
    (hTail : T_6_3_cauchy_tail)
    (hSpatial : T_6_amp_coeff_spatial_deriv)
    (hValue : T_6_jet_trunc_value_at_one)
    {k : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] [ProperSpace E]
    {retained nearby U : Set (GenerationParam k)} {Tc bound margin : ℝ}
    {parent core : Set E}
    {Y : GenerationParam k → ℂ → E → ℂ}
    {X : (N : ℕ) → GenerationParam k → E → JetAlgebra N}
    (hRetCompact : IsCompact retained) (hNearOpen : IsOpen nearby)
    (hUOpen : IsOpen U) (hRetU : retained ⊆ U) (hUNear : U ⊆ nearby)
    (hTc1 : 1 < Tc) (hMarginPos : 0 < margin)
    (hParentOpen : IsOpen parent) (hCoreOpen : IsOpen core)
    (hCoreParent : core ⊆ parent) (hMargin : ∀ x ∈ core, Metric.ball x margin ⊆ parent)
    (hAna : componentAnalyticOn nearby Tc parent Y)
    (hAmp : ∀ p ∈ nearby, ∀ x ∈ parent,
      DifferentiableOn ℂ (fun ε => Y p ε x) (Metric.ball 0 Tc) ∧
      ContinuousOn (fun ε => Y p ε x) (Metric.closedBall 0 Tc))
    (hBound : ∀ p ∈ retained, ∀ x ∈ parent, ∀ ε : ℂ, ‖ε‖ = Tc → ‖Y p ε x‖ ≤ bound)
    (hXeq : ∀ N p, p ∈ U → ∀ x ∈ core, X N p x = jetTrunc N (fun ε => Y p ε x)) :
    componentTransverseJetBounds retained Tc core Y X := by
  have hTcPos : 0 < Tc := zero_lt_one.trans hTc1
  have hRetNear : retained ⊆ nearby := hRetU.trans hUNear
  -- Part (1): Pure spatial transverse jets uniformly on all of `core`
  have hPart1 : ∀ m : ℕ, ∃ Cm : ℝ, 0 ≤ Cm ∧
      (∀ p ∈ retained, ∀ ε ∈ Metric.closedBall (0 : ℂ) Tc, ∀ x ∈ core,
        ∀ v : Fin m → E, (∀ j, ‖v j‖ ≤ 1) →
          ‖iteratedFDeriv ℂ m (fun y => Y p ε y) x v‖ ≤ Cm) ∧
      ∀ Tstar : ℝ, 1 < Tstar → Tstar < Tc →
        ∀ p ∈ retained, ∀ x ∈ core,
          ∀ v : Fin m → E, (∀ j, ‖v j‖ ≤ 1) →
            HasSum
              (ampTaylorCoeff (fun ε => iteratedFDeriv ℂ m (fun y => Y p ε y) x v))
              (iteratedFDeriv ℂ m (fun y => Y p 1 y) x v) ∧
            ∀ N : ℕ,
              ‖iteratedFDeriv ℂ m (fun y => Y p 1 y) x v -
                iteratedFDeriv ℂ m (fun y => polynomialValueAtOne N (X N p y)) x v‖ ≤
                Cm * (Tstar ^ (N + 1))⁻¹ / (1 - Tstar⁻¹) := by
    intro m
    let M0 := max bound 0
    have hM0 : 0 ≤ M0 := le_max_right _ _
    let Cm := cauchyBound m margin M0
    have hCmNonneg : 0 ≤ Cm := cauchyBound_nonneg m hMarginPos hM0
    have hDerivBound : ∀ p ∈ retained, ∀ ε ∈ Metric.closedBall (0 : ℂ) Tc, ∀ x ∈ core,
        ∀ v : Fin m → E, (∀ j, ‖v j‖ ≤ 1) →
          ‖iteratedFDeriv ℂ m (fun y => Y p ε y) x v‖ ≤ Cm := by
      intro p hp ε hε x hx v hv
      have hBallParent : Metric.ball x margin ⊆ parent := hMargin x hx
      have hAnaSlice : AnalyticOnNhd ℂ (fun y => Y p ε y) (Metric.ball x margin) := by
        intro y hy
        have hAt := hAna (p, ε, y) ⟨hRetNear hp, hε, hBallParent hy⟩
        exact hAt.comp (f := fun y' : E => (p, ε, y'))
          (analyticAt_const.prod (analyticAt_const.prod analyticAt_id))
      have hM : ∀ y ∈ Metric.ball x margin, ‖Y p ε y‖ ≤ M0 := by
        intro y hy
        have hyP := hBallParent hy
        obtain ⟨hd, hc⟩ := hAmp p (hRetNear hp) y hyP
        exact max_modulus_closedBall hCoeffBound hTaylorHasSum hTcPos hM0 hd hc
          (fun w hw => (hBound p hp y hyP w hw).trans (le_max_left _ _)) ε hε
      exact analytic_iteratedFDeriv_bound hCoeffBound m hMarginPos hM0 hAnaSlice hM v hv
    refine ⟨Cm, hCmNonneg, hDerivBound, ?_⟩
    intro Tstar hTstar hTstarTc p hp x hx v hv
    let Fp : ℂ × E → ℂ := fun w => Y p w.1 w.2
    have hFpAna : AnalyticOnNhd ℂ Fp (Metric.closedBall (0 : ℂ) Tc ×ˢ parent) := by
      rintro ⟨ε, y⟩ ⟨hε, hy⟩
      exact (hAna (p, ε, y) ⟨hRetNear hp, hε, hy⟩).comp (f := fun w : ℂ × E => (p, w))
        (analyticAt_const.prod analyticAt_id)
    have hAmpAna : AnalyticOnNhd ℂ (fun ε => iteratedFDeriv ℂ m (fun y => Fp (ε, y)) x v)
        (Metric.closedBall (0 : ℂ) Tc) := by
      intro ε hε
      exact analyticAt_amp_iteratedFDeriv (hFpAna (ε, x) ⟨hε, hCoreParent hx⟩) m v
    have hDiffAmp : DifferentiableOn ℂ (fun ε => iteratedFDeriv ℂ m (fun y => Y p ε y) x v)
        (Metric.ball 0 Tc) :=
      (hAmpAna.mono Metric.ball_subset_closedBall).differentiableOn
    have hContAmp : ContinuousOn (fun ε => iteratedFDeriv ℂ m (fun y => Y p ε y) x v)
        (Metric.closedBall 0 Tc) := hAmpAna.continuousOn
    have hCircle : ∀ ε : ℂ, ‖ε‖ = Tc →
        ‖iteratedFDeriv ℂ m (fun y => Y p ε y) x v‖ ≤ Cm := fun ε hε =>
      hDerivBound p hp ε (by simp [Metric.mem_closedBall, hε]) x hx v hv
    obtain ⟨hSum, hTailEst⟩ := hTail ℂ (fun ε => iteratedFDeriv ℂ m (fun y => Y p ε y) x v)
      Tc Tstar Cm hTstar hTstarTc hDiffAmp hContAmp hCircle
    refine ⟨hSum, fun N => ?_⟩
    have hSp := hSpatial E core Tc Fp hCoreOpen hTcPos
      (hFpAna.mono (Set.prod_mono Metric.ball_subset_closedBall hCoreParent))
    have hPolyEq : iteratedFDeriv ℂ m (fun y => polynomialValueAtOne N (X N p y)) x v =
        ampTaylorPoly (fun ε => iteratedFDeriv ℂ m (fun y => Y p ε y) x v) N 1 := by
      have hEv : (fun y => polynomialValueAtOne N (X N p y)) =ᶠ[𝓝 x]
          (fun y => ∑ n ∈ Finset.range (N + 1), ampTaylorCoeff (fun ε => Fp (ε, y)) n) := by
        filter_upwards [hCoreOpen.mem_nhds hx] with y hy
        rw [hXeq N p (hRetU hp) y hy, hValue N (fun ε => Y p ε y)]
        simp [ampTaylorPoly, Fp]
      rw [(hEv.iteratedFDeriv ℂ m).eq_of_nhds]
      rw [iteratedFDeriv_finset_sum_apply _ _ m x v (fun n _ => hSp.1 n x hx)]
      simp only [ampTaylorPoly, one_pow, one_smul]
      refine Finset.sum_congr rfl fun n _ => ?_
      exact hSp.2 n m x hx v
    rw [hPolyEq]
    exact hTailEst N
  -- Part (2): Joint parameter-and-space transverse jets uniformly on every compact `K ⊆ core`
  have hPart2 : ∀ K : Set E, IsCompact K → K ⊆ core →
      ∀ m : ℕ, ∃ CKm : ℝ, 0 ≤ CKm ∧
        (∀ p ∈ retained, ∀ ε ∈ Metric.closedBall (0 : ℂ) Tc, ∀ x ∈ K,
          ∀ v : Fin m → GenerationParam k × E, (∀ j, ‖v j‖ ≤ 1) →
            ‖iteratedFDeriv ℂ m (fun u : GenerationParam k × E => Y u.1 ε u.2) (p, x) v‖ ≤ CKm) ∧
        ∀ Tstar : ℝ, 1 < Tstar → Tstar < Tc →
          ∀ p ∈ retained, ∀ x ∈ K,
            ∀ v : Fin m → GenerationParam k × E, (∀ j, ‖v j‖ ≤ 1) →
              HasSum
                (ampTaylorCoeff (fun ε =>
                  iteratedFDeriv ℂ m (fun u : GenerationParam k × E => Y u.1 ε u.2) (p, x) v))
                (iteratedFDeriv ℂ m (fun u : GenerationParam k × E => Y u.1 1 u.2) (p, x) v) ∧
              ∀ N : ℕ,
                ‖iteratedFDeriv ℂ m (fun u : GenerationParam k × E => Y u.1 1 u.2) (p, x) v -
                  iteratedFDeriv ℂ m
                    (fun u : GenerationParam k × E => polynomialValueAtOne N (X N u.1 u.2))
                    (p, x) v‖ ≤
                  CKm * (Tstar ^ (N + 1))⁻¹ / (1 - Tstar⁻¹) := by
    intro K hK hKcore m
    obtain ⟨δp, Kp', hδpPos, hKpCompact, hKpSub, hKpBall⟩ :=
      compact_thickening hRetCompact hNearOpen hRetNear
    obtain ⟨δx, Kx', hδxPos, hKxCompact, hKxSub, hKxBall⟩ :=
      compact_thickening hK hParentOpen (hKcore.trans hCoreParent)
    let δ := min δp δx
    have hδPos : 0 < δ := lt_min hδpPos hδxPos
    let Kbig : Set (GenerationParam k × ℂ × E) := Kp' ×ˢ (Metric.closedBall (0 : ℂ) Tc ×ˢ Kx')
    have hKbigCompact : IsCompact Kbig :=
      hKpCompact.prod ((isCompact_closedBall 0 Tc).prod hKxCompact)
    have hKbigSub : Kbig ⊆ nearby ×ˢ (Metric.closedBall (0 : ℂ) Tc ×ˢ parent) :=
      Set.prod_mono hKpSub (Set.prod_mono subset_rfl hKxSub)
    have hYCont : ContinuousOn (fun w : GenerationParam k × ℂ × E => Y w.1 w.2.1 w.2.2) Kbig :=
      (hAna.mono hKbigSub).continuousOn
    obtain ⟨MK0, hMK0⟩ := hKbigCompact.exists_bound_of_continuousOn hYCont
    let MK := max MK0 0
    have hMKNonneg : 0 ≤ MK := le_max_right _ _
    let CKm := cauchyBound m δ MK
    have hCKmNonneg : 0 ≤ CKm := cauchyBound_nonneg m hδPos hMKNonneg
    have hJointBound : ∀ p ∈ retained, ∀ ε ∈ Metric.closedBall (0 : ℂ) Tc, ∀ x ∈ K,
        ∀ v : Fin m → GenerationParam k × E, (∀ j, ‖v j‖ ≤ 1) →
          ‖iteratedFDeriv ℂ m (fun u : GenerationParam k × E => Y u.1 ε u.2) (p, x) v‖ ≤ CKm := by
      intro p hp ε hε x hx v hv
      have hBallSub : ∀ u ∈ Metric.ball (p, x) δ, u.1 ∈ Kp' ∧ u.2 ∈ Kx' := by
        intro u hu
        rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff] at hu
        exact ⟨hKpBall p hp (lt_of_lt_of_le hu.1 (min_le_left _ _)),
          hKxBall x hx (lt_of_lt_of_le hu.2 (min_le_right _ _))⟩
      have hAnaJoint : AnalyticOnNhd ℂ (fun u : GenerationParam k × E => Y u.1 ε u.2)
          (Metric.ball (p, x) δ) := by
        intro u hu
        have hmem := hBallSub u hu
        have hAt := hAna (u.1, ε, u.2) ⟨hKpSub hmem.1, hε, hKxSub hmem.2⟩
        exact hAt.comp (f := fun u' : GenerationParam k × E => (u'.1, ε, u'.2))
          (analyticAt_fst.prod (analyticAt_const.prod analyticAt_snd))
      have hM : ∀ u ∈ Metric.ball (p, x) δ, ‖Y u.1 ε u.2‖ ≤ MK := by
        intro u hu
        have hmem := hBallSub u hu
        exact (hMK0 (u.1, ε, u.2) ⟨hmem.1, hε, hmem.2⟩).trans (le_max_left _ _)
      exact analytic_iteratedFDeriv_bound hCoeffBound m hδPos hMKNonneg hAnaJoint hM v hv
    refine ⟨CKm, hCKmNonneg, hJointBound, ?_⟩
    intro Tstar hTstar hTstarTc p hp x hx v hv
    let Fjoint : ℂ × (GenerationParam k × E) → ℂ := fun w => Y w.2.1 w.1 w.2.2
    have hFjointAna : AnalyticOnNhd ℂ Fjoint
        (Metric.closedBall (0 : ℂ) Tc ×ˢ (U ×ˢ core)) := by
      rintro ⟨ε, ⟨q, y⟩⟩ ⟨hε, ⟨hq, hy⟩⟩
      have hAt := hAna (q, ε, y) ⟨hUNear hq, hε, hCoreParent hy⟩
      have hPerm : AnalyticAt ℂ (fun w : ℂ × (GenerationParam k × E) => (w.2.1, w.1, w.2.2))
          (ε, (q, y)) :=
        (analyticAt_fst.comp analyticAt_snd).prod
          (analyticAt_fst.prod (analyticAt_snd.comp analyticAt_snd))
      exact AnalyticAt.comp_of_eq hAt hPerm rfl
    have hAmpAna : AnalyticOnNhd ℂ
        (fun ε => iteratedFDeriv ℂ m (fun u : GenerationParam k × E => Fjoint (ε, u)) (p, x) v)
        (Metric.closedBall (0 : ℂ) Tc) := by
      intro ε hε
      exact analyticAt_amp_iteratedFDeriv
        (hFjointAna (ε, (p, x)) ⟨hε, ⟨hRetU hp, hKcore hx⟩⟩) m v
    have hDiffAmp : DifferentiableOn ℂ
        (fun ε => iteratedFDeriv ℂ m (fun u : GenerationParam k × E => Y u.1 ε u.2) (p, x) v)
        (Metric.ball 0 Tc) :=
      (hAmpAna.mono Metric.ball_subset_closedBall).differentiableOn
    have hContAmp : ContinuousOn
        (fun ε => iteratedFDeriv ℂ m (fun u : GenerationParam k × E => Y u.1 ε u.2) (p, x) v)
        (Metric.closedBall 0 Tc) := hAmpAna.continuousOn
    have hCircle : ∀ ε : ℂ, ‖ε‖ = Tc →
        ‖iteratedFDeriv ℂ m (fun u : GenerationParam k × E => Y u.1 ε u.2) (p, x) v‖ ≤ CKm :=
      fun ε hε => hJointBound p hp ε (by simp [Metric.mem_closedBall, hε]) x hx v hv
    obtain ⟨hSum, hTailEst⟩ := hTail ℂ
      (fun ε => iteratedFDeriv ℂ m (fun u : GenerationParam k × E => Y u.1 ε u.2) (p, x) v)
      Tc Tstar CKm hTstar hTstarTc hDiffAmp hContAmp hCircle
    refine ⟨hSum, fun N => ?_⟩
    have hSp := hSpatial (GenerationParam k × E) (U ×ˢ core) Tc Fjoint
      (hUOpen.prod hCoreOpen) hTcPos
      (hFjointAna.mono (Set.prod_mono Metric.ball_subset_closedBall subset_rfl))
    have hPolyEq : iteratedFDeriv ℂ m
        (fun u : GenerationParam k × E => polynomialValueAtOne N (X N u.1 u.2)) (p, x) v =
        ampTaylorPoly (fun ε =>
          iteratedFDeriv ℂ m (fun u : GenerationParam k × E => Y u.1 ε u.2) (p, x) v) N 1 := by
      have hEv : (fun u : GenerationParam k × E => polynomialValueAtOne N (X N u.1 u.2))
          =ᶠ[𝓝 (p, x)]
          (fun u => ∑ n ∈ Finset.range (N + 1), ampTaylorCoeff (fun ε => Fjoint (ε, u)) n) := by
        filter_upwards [(hUOpen.prod hCoreOpen).mem_nhds ⟨hRetU hp, hKcore hx⟩] with u hu
        rw [hXeq N u.1 hu.1 u.2 hu.2, hValue N (fun ε => Y u.1 ε u.2)]
        simp [ampTaylorPoly, Fjoint]
      rw [(hEv.iteratedFDeriv ℂ m).eq_of_nhds]
      rw [iteratedFDeriv_finset_sum_apply _ _ m (p, x) v
        (fun n _ => hSp.1 n (p, x) ⟨hRetU hp, hKcore hx⟩)]
      simp only [ampTaylorPoly, one_pow, one_smul]
      refine Finset.sum_congr rfl fun n _ => ?_
      exact hSp.2 n m (p, x) ⟨hRetU hp, hKcore hx⟩ v
    rw [hPolyEq]
    exact hTailEst N
  exact ⟨hPart1, hPart2⟩

end TransverseJetCauchy

theorem S_6_3_transverse_jet_cauchy_v1_v1
    (hCoeffBound : T_6_3_taylor_coeff_bound)
    (hTaylorHasSum : T_6_3_taylor_hasSum)
    (hTail : T_6_3_cauchy_tail)
    (hSpatial : T_6_amp_coeff_spatial_deriv)
    (hValue : T_6_jet_trunc_value_at_one) :
    T_6_3_transverse_jet_cauchy_v1 := by
  intro k P a W B U X ha hB hUOpen hRetU hUNear hXeq
  obtain ⟨_, hRetCompact, _, _, _, _⟩ := ha
  obtain ⟨hNear, hBuf, hTc1, _, _, hAna, hAmp, hBound, _⟩ := hB
  obtain ⟨_, _, _, _, _, _, _, _, ⟨margin, hMarginPos, hRanges⟩⟩ := hBuf
  intro s
  cases s with
  | moser i inv q =>
    exact component_transverse_jet_bounds (E := P9Pt) hCoeffBound hTaylorHasSum hTail hSpatial hValue
      hRetCompact hNear.1 hUOpen hRetU hUNear hTc1 hMarginPos
      (hRanges (.moser i inv q)).1 (hRanges (.moser i inv q)).2.1
      (hRanges (.moser i inv q)).2.2.1 (hRanges (.moser i inv q)).2.2.2
      (hAna (.moser i inv q)) (fun p hp x hx => hAmp p hp (.moser i inv q) x hx)
      (fun p hp x hx => hBound p hp (.moser i inv q) x hx)
      (fun N p hp x hx => hXeq N p hp (.moser i inv q) x hx)
  | moserMultiplier i inv =>
    exact component_transverse_jet_bounds (E := P9Pt) hCoeffBound hTaylorHasSum hTail hSpatial hValue
      hRetCompact hNear.1 hUOpen hRetU hUNear hTc1 hMarginPos
      (hRanges (.moserMultiplier i inv)).1 (hRanges (.moserMultiplier i inv)).2.1
      (hRanges (.moserMultiplier i inv)).2.2.1 (hRanges (.moserMultiplier i inv)).2.2.2
      (hAna (.moserMultiplier i inv)) (fun p hp x hx => hAmp p hp (.moserMultiplier i inv) x hx)
      (fun p hp x hx => hBound p hp (.moserMultiplier i inv) x hx)
      (fun N p hp x hx => hXeq N p hp (.moserMultiplier i inv) x hx)
  | contact i j q =>
    exact component_transverse_jet_bounds (E := P9Pt) hCoeffBound hTaylorHasSum hTail hSpatial hValue
      hRetCompact hNear.1 hUOpen hRetU hUNear hTc1 hMarginPos
      (hRanges (.contact i j q)).1 (hRanges (.contact i j q)).2.1
      (hRanges (.contact i j q)).2.2.1 (hRanges (.contact i j q)).2.2.2
      (hAna (.contact i j q)) (fun p hp x hx => hAmp p hp (.contact i j q) x hx)
      (fun p hp x hx => hBound p hp (.contact i j q) x hx)
      (fun N p hp x hx => hXeq N p hp (.contact i j q) x hx)
  | multiplier i j inv =>
    exact component_transverse_jet_bounds (E := P9Pt) hCoeffBound hTaylorHasSum hTail hSpatial hValue
      hRetCompact hNear.1 hUOpen hRetU hUNear hTc1 hMarginPos
      (hRanges (.multiplier i j inv)).1 (hRanges (.multiplier i j inv)).2.1
      (hRanges (.multiplier i j inv)).2.2.1 (hRanges (.multiplier i j inv)).2.2.2
      (hAna (.multiplier i j inv)) (fun p hp x hx => hAmp p hp (.multiplier i j inv) x hx)
      (fun p hp x hx => hBound p hp (.multiplier i j inv) x hx)
      (fun N p hp x hx => hXeq N p hp (.multiplier i j inv) x hx)
  | graph i =>
    exact component_transverse_jet_bounds (E := MPt × K5Dir) hCoeffBound hTaylorHasSum hTail hSpatial hValue
      hRetCompact hNear.1 hUOpen hRetU hUNear hTc1 hMarginPos
      (hRanges (.graph i)).1 (hRanges (.graph i)).2.1
      (hRanges (.graph i)).2.2.1 (hRanges (.graph i)).2.2.2
      (hAna (.graph i)) (fun p hp x hx => hAmp p hp (.graph i) x hx)
      (fun p hp x hx => hBound p hp (.graph i) x hx)
      (fun N p hp x hx => hXeq N p hp (.graph i) x hx)
  | graphBeforeEvaluation i =>
    exact component_transverse_jet_bounds (E := MPt × K5Dir) hCoeffBound hTaylorHasSum hTail hSpatial hValue
      hRetCompact hNear.1 hUOpen hRetU hUNear hTc1 hMarginPos
      (hRanges (.graphBeforeEvaluation i)).1 (hRanges (.graphBeforeEvaluation i)).2.1
      (hRanges (.graphBeforeEvaluation i)).2.2.1 (hRanges (.graphBeforeEvaluation i)).2.2.2
      (hAna (.graphBeforeEvaluation i)) (fun p hp x hx => hAmp p hp (.graphBeforeEvaluation i) x hx)
      (fun p hp x hx => hBound p hp (.graphBeforeEvaluation i) x hx)
      (fun N p hp x hx => hXeq N p hp (.graphBeforeEvaluation i) x hx)
  | graphDirectionInverse i q =>
    exact component_transverse_jet_bounds (E := MPt × K5Dir) hCoeffBound hTaylorHasSum hTail hSpatial hValue
      hRetCompact hNear.1 hUOpen hRetU hUNear hTc1 hMarginPos
      (hRanges (.graphDirectionInverse i q)).1 (hRanges (.graphDirectionInverse i q)).2.1
      (hRanges (.graphDirectionInverse i q)).2.2.1 (hRanges (.graphDirectionInverse i q)).2.2.2
      (hAna (.graphDirectionInverse i q)) (fun p hp x hx => hAmp p hp (.graphDirectionInverse i q) x hx)
      (fun p hp x hx => hBound p hp (.graphDirectionInverse i q) x hx)
      (fun N p hp x hx => hXeq N p hp (.graphDirectionInverse i q) x hx)
  | evaluation inv q =>
    exact component_transverse_jet_bounds (E := MPt) hCoeffBound hTaylorHasSum hTail hSpatial hValue
      hRetCompact hNear.1 hUOpen hRetU hUNear hTc1 hMarginPos
      (hRanges (.evaluation inv q)).1 (hRanges (.evaluation inv q)).2.1
      (hRanges (.evaluation inv q)).2.2.1 (hRanges (.evaluation inv q)).2.2.2
      (hAna (.evaluation inv q)) (fun p hp x hx => hAmp p hp (.evaluation inv q) x hx)
      (fun p hp x hx => hBound p hp (.evaluation inv q) x hx)
      (fun N p hp x hx => hXeq N p hp (.evaluation inv q) x hx)
  | density inv =>
    exact component_transverse_jet_bounds (E := MPt) hCoeffBound hTaylorHasSum hTail hSpatial hValue
      hRetCompact hNear.1 hUOpen hRetU hUNear hTc1 hMarginPos
      (hRanges (.density inv)).1 (hRanges (.density inv)).2.1
      (hRanges (.density inv)).2.2.1 (hRanges (.density inv)).2.2.2
      (hAna (.density inv)) (fun p hp x hx => hAmp p hp (.density inv) x hx)
      (fun p hp x hx => hBound p hp (.density inv) x hx)
      (fun N p hp x hx => hXeq N p hp (.density inv) x hx)
  | cauchy i q =>
    exact component_transverse_jet_bounds (E := P9Pt) hCoeffBound hTaylorHasSum hTail hSpatial hValue
      hRetCompact hNear.1 hUOpen hRetU hUNear hTc1 hMarginPos
      (hRanges (.cauchy i q)).1 (hRanges (.cauchy i q)).2.1
      (hRanges (.cauchy i q)).2.2.1 (hRanges (.cauchy i q)).2.2.2
      (hAna (.cauchy i q)) (fun p hp x hx => hAmp p hp (.cauchy i q) x hx)
      (fun p hp x hx => hBound p hp (.cauchy i q) x hx)
      (fun N p hp x hx => hXeq N p hp (.cauchy i q) x hx)
  | hit i j q =>
    exact component_transverse_jet_bounds (E := P9Pt) hCoeffBound hTaylorHasSum hTail hSpatial hValue
      hRetCompact hNear.1 hUOpen hRetU hUNear hTc1 hMarginPos
      (hRanges (.hit i j q)).1 (hRanges (.hit i j q)).2.1
      (hRanges (.hit i j q)).2.2.1 (hRanges (.hit i j q)).2.2.2
      (hAna (.hit i j q)) (fun p hp x hx => hAmp p hp (.hit i j q) x hx)
      (fun p hp x hx => hBound p hp (.hit i j q) x hx)
      (fun N p hp x hx => hXeq N p hp (.hit i j q) x hx)
  | hitTime i j =>
    exact component_transverse_jet_bounds (E := P9Pt) hCoeffBound hTaylorHasSum hTail hSpatial hValue
      hRetCompact hNear.1 hUOpen hRetU hUNear hTc1 hMarginPos
      (hRanges (.hitTime i j)).1 (hRanges (.hitTime i j)).2.1
      (hRanges (.hitTime i j)).2.2.1 (hRanges (.hitTime i j)).2.2.2
      (hAna (.hitTime i j)) (fun p hp x hx => hAmp p hp (.hitTime i j) x hx)
      (fun p hp x hx => hBound p hp (.hitTime i j) x hx)
      (fun N p hp x hx => hXeq N p hp (.hitTime i j) x hx)
  | optical i j inv b c =>
    exact component_transverse_jet_bounds (E := P9Pt) hCoeffBound hTaylorHasSum hTail hSpatial hValue
      hRetCompact hNear.1 hUOpen hRetU hUNear hTc1 hMarginPos
      (hRanges (.optical i j inv b c)).1 (hRanges (.optical i j inv b c)).2.1
      (hRanges (.optical i j inv b c)).2.2.1 (hRanges (.optical i j inv b c)).2.2.2
      (hAna (.optical i j inv b c)) (fun p hp x hx => hAmp p hp (.optical i j inv b c) x hx)
      (fun p hp x hx => hBound p hp (.optical i j inv b c) x hx)
      (fun N p hp x hx => hXeq N p hp (.optical i j inv b c) x hx)
  | affine i j q =>
    exact component_transverse_jet_bounds (E := P9Pt × ℂ) hCoeffBound hTaylorHasSum hTail hSpatial hValue
      hRetCompact hNear.1 hUOpen hRetU hUNear hTc1 hMarginPos
      (hRanges (.affine i j q)).1 (hRanges (.affine i j q)).2.1
      (hRanges (.affine i j q)).2.2.1 (hRanges (.affine i j q)).2.2.2
      (hAna (.affine i j q)) (fun p hp x hx => hAmp p hp (.affine i j q) x hx)
      (fun p hp x hx => hBound p hp (.affine i j q) x hx)
      (fun N p hp x hx => hXeq N p hp (.affine i j q) x hx)

end ProjectiveTwistorEinsteinGerms.Cards

end
