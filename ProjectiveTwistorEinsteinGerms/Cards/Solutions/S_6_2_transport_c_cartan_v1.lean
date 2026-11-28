module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_2_transport_c_cartan
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_2_transcript_readout_formal_metric
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_2_finite_generation_metric_coeff_eq
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_2_joint_evaluation_pullback
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_pullback_metric_jets
public import ProjectiveTwistorEinsteinGerms.Analysis.DirectionalDerivatives
public import ProjectiveTwistorEinsteinGerms.Analysis.ActualSpinTaylor
public import ProjectiveTwistorEinsteinGerms.Curvature.MultiParameterNativeJets
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import ProjectiveTwistorEinsteinGerms.Analysis.ActualNonlinearMetricPullback
public import ProjectiveTwistorEinsteinGerms.Formal.OriginalCoefficientAlgebra

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

section JetTruncHelpers

open FixedTangent PlaneWaves CoordinateFields Amplitude Filter
open scoped Topology

theorem S_6_2_transport_c_cartan_v1.amplitudeCoeff_congr_germ (k : ℕ) {f g : ℂ → ℂ}
    (h : f =ᶠ[𝓝 (0 : ℂ)] g) : ampTaylorCoeff f k = ampTaylorCoeff g k := by
  unfold ampTaylorCoeff
  rw [h.iteratedDeriv_eq k]

theorem S_6_2_transport_c_cartan_v1.jetTrunc_congr_germ (N : ℕ) {f g : ℂ → ℂ}
    (h : f =ᶠ[𝓝 (0 : ℂ)] g) : jetTrunc N f = jetTrunc N g := by
  unfold jetTrunc jetTruncPoly
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  rw [amplitudeCoeff_congr_germ k h]

end JetTruncHelpers

section TMJointJetIdentity

open FixedTangent Filter Metric
open scoped Topology


/-- The `ε`-direction in `ℂ × Point`. -/
private def S_6_2_transport_c_cartan_v1.tmE0 : ℂ × PlaneWaves.Point := ((1 : ℂ), 0)

/-- The spatial coordinate direction `i` in `ℂ × Point`. -/
private def S_6_2_transport_c_cartan_v1.tmEi (i : Index) : ℂ × PlaneWaves.Point := ((0 : ℂ), Pi.single i (1 : ℂ))

open Classical in
/-- The spatial Taylor series at `0`, and `0` when the function is not analytic there. -/
private def S_6_2_transport_c_cartan_v1.tmTc (h : PlaneWaves.Point → ℂ) : ActualSpinTaylor.Series :=
  if hh : AnalyticAt ℂ h 0 then ActualSpinTaylor.taylor h hh else 0

private theorem S_6_2_transport_c_cartan_v1.tmTc_eq {h : PlaneWaves.Point → ℂ} (hh : AnalyticAt ℂ h 0) :
    tmTc h = ActualSpinTaylor.taylor h hh := by
  simp only [tmTc, hh, ↓reduceDIte]

private theorem S_6_2_transport_c_cartan_v1.tmTc_congr {h₁ h₂ : PlaneWaves.Point → ℂ} (hh₁ : AnalyticAt ℂ h₁ 0)
    (hh₂ : AnalyticAt ℂ h₂ 0) (h : h₁ =ᶠ[𝓝 (0 : PlaneWaves.Point)] h₂) : tmTc h₁ = tmTc h₂ := by
  rw [tmTc_eq hh₁, tmTc_eq hh₂]
  exact ActualSpinTaylor.taylor_germ_eq h₁ h₂ hh₁ hh₂ h

/-- Identity theorem: equal spatial Taylor series give equal germs. -/
private theorem S_6_2_transport_c_cartan_v1.tm_eventually_eq {h₁ h₂ : PlaneWaves.Point → ℂ} (hh₁ : AnalyticAt ℂ h₁ 0)
    (hh₂ : AnalyticAt ℂ h₂ 0) (h : tmTc h₁ = tmTc h₂) :
    h₁ =ᶠ[𝓝 (0 : PlaneWaves.Point)] h₂ := by
  rw [tmTc_eq hh₁, tmTc_eq hh₂] at h
  have hflat : ActualFiniteTaylor.taylor (ActualSpinTaylor.flatten h₁)
        (ActualSpinTaylor.analytic_flatten h₁ hh₁) =
      ActualFiniteTaylor.taylor (ActualSpinTaylor.flatten h₂)
        (ActualSpinTaylor.analytic_flatten h₂ hh₂) :=
    (MvPowerSeries.renameEquiv ℂ ActualSpinTaylor.indexEquiv.symm).injective h
  have hev := FiniteCoordinateTaylorGermExtensionality.eventuallyEq_of_canonical_eq
    (ActualSpinTaylor.analytic_flatten h₁ hh₁) (ActualSpinTaylor.analytic_flatten h₂ hh₂)
    (ActualFiniteTaylor.taylor_canonical _ _) (ActualFiniteTaylor.taylor_canonical _ _) hflat
  have ht : Tendsto ActualSpinTaylor.coordinates (𝓝 (0 : PlaneWaves.Point)) (𝓝 0) := by
    simpa only [map_zero] using
      ActualSpinTaylor.coordinates.continuous.continuousAt.tendsto (x := (0 : PlaneWaves.Point))
  filter_upwards [ht.eventually hev] with y hy
  have e₁ : ActualSpinTaylor.flatten h₁ (ActualSpinTaylor.coordinates y) = h₁ y :=
    congrArg h₁ (ActualSpinTaylor.coordinates.symm_apply_apply y)
  have e₂ : ActualSpinTaylor.flatten h₂ (ActualSpinTaylor.coordinates y) = h₂ y :=
    congrArg h₂ (ActualSpinTaylor.coordinates.symm_apply_apply y)
  exact e₁.symm.trans (hy.trans e₂)

private theorem S_6_2_transport_c_cartan_v1.tm_mem {R : ℝ} {e : ℂ} {y : PlaneWaves.Point} (he : e ∈ ball (0 : ℂ) R)
    (hy : y ∈ ball (0 : PlaneWaves.Point) R) :
    ((e, y) : ℂ × PlaneWaves.Point) ∈ ball ((0 : ℂ), (0 : PlaneWaves.Point)) R := by
  rw [← ball_prod_same]
  exact Set.mk_mem_prod he hy

private theorem S_6_2_transport_c_cartan_v1.tm_slice_analytic {G : ℂ × PlaneWaves.Point → ℂ} {e : ℂ} {x : PlaneWaves.Point}
    (hG : AnalyticAt ℂ G (e, x)) : AnalyticAt ℂ (fun y : PlaneWaves.Point => G (e, y)) x := by
  have hm : AnalyticAt ℂ (fun y : PlaneWaves.Point => ((e, y) : ℂ × PlaneWaves.Point)) x :=
    analyticAt_const.prod analyticAt_id
  exact AnalyticAt.comp (g := G) (f := fun y : PlaneWaves.Point => ((e, y) : ℂ × PlaneWaves.Point))
    hG hm

private theorem S_6_2_transport_c_cartan_v1.tm_slice0 {G : ℂ × PlaneWaves.Point → ℂ} {R : ℝ}
    (hG : AnalyticOnNhd ℂ G (ball ((0 : ℂ), (0 : PlaneWaves.Point)) R)) {e : ℂ}
    (he : e ∈ ball (0 : ℂ) R) : AnalyticAt ℂ (fun y : PlaneWaves.Point => G (e, y)) 0 :=
  tm_slice_analytic (hG _ (tm_mem he (mem_ball_self (pos_of_mem_ball he))))

private theorem S_6_2_transport_c_cartan_v1.tm_dir_on {G : ℂ × PlaneWaves.Point → ℂ} {R : ℝ}
    (hG : AnalyticOnNhd ℂ G (ball ((0 : ℂ), (0 : PlaneWaves.Point)) R)) (v : ℂ × PlaneWaves.Point) :
    AnalyticOnNhd ℂ (DirectionalDerivatives.directional v G)
      (ball ((0 : ℂ), (0 : PlaneWaves.Point)) R) :=
  fun u hu => DirectionalDerivatives.analyticAt_directional (hG u hu) v

/-- The spatial derivative of a slice is the partial derivative in direction `(0, v)`. -/
private theorem S_6_2_transport_c_cartan_v1.tm_slice_fderiv {G : ℂ × PlaneWaves.Point → ℂ} {e : ℂ} {x : PlaneWaves.Point}
    (hG : AnalyticAt ℂ G (e, x)) (v : PlaneWaves.Point) :
    fderiv ℂ (fun y : PlaneWaves.Point => G (e, y)) x v = fderiv ℂ G (e, x) ((0 : ℂ), v) := by
  have h1 : HasFDerivAt (fun y : PlaneWaves.Point => ((e, y) : ℂ × PlaneWaves.Point))
      (ContinuousLinearMap.inr ℂ ℂ PlaneWaves.Point) x := hasFDerivAt_prodMk_right e x
  have h2 : HasFDerivAt (fun y : PlaneWaves.Point => G (e, y))
      ((fderiv ℂ G (e, x)).comp (ContinuousLinearMap.inr ℂ ℂ PlaneWaves.Point)) x :=
    hG.differentiableAt.hasFDerivAt.comp x h1
  exact congrArg (fun T : PlaneWaves.Point →L[ℂ] ℂ => T v) h2.fderiv

/-- The `ε`-derivative of a slice is the partial derivative in direction `(1, 0)`. -/
private theorem S_6_2_transport_c_cartan_v1.tm_eps_hasDerivAt {G : ℂ × PlaneWaves.Point → ℂ} {e : ℂ} {x : PlaneWaves.Point}
    (hG : AnalyticAt ℂ G (e, x)) :
    HasDerivAt (fun e' : ℂ => G (e', x)) (DirectionalDerivatives.directional tmE0 G (e, x)) e := by
  have h1 : HasFDerivAt (fun e' : ℂ => ((e', x) : ℂ × PlaneWaves.Point))
      (ContinuousLinearMap.inl ℂ ℂ PlaneWaves.Point) e := hasFDerivAt_prodMk_left e x
  exact hG.differentiableAt.hasFDerivAt.comp_hasDerivAt e h1.hasDerivAt

private theorem S_6_2_transport_c_cartan_v1.tm_taylor_partial {G : ℂ × PlaneWaves.Point → ℂ} {R : ℝ}
    (hG : AnalyticOnNhd ℂ G (ball ((0 : ℂ), (0 : PlaneWaves.Point)) R)) {e : ℂ}
    (he : e ∈ ball (0 : ℂ) R) (i : Index) :
    tmTc (fun y => DirectionalDerivatives.directional (tmEi i) G (e, y)) =
      MvPowerSeries.pderiv i (tmTc (fun y => G (e, y))) := by
  have hR : 0 < R := pos_of_mem_ball he
  have hA : AnalyticAt ℂ (fun y : PlaneWaves.Point => G (e, y)) 0 := tm_slice0 hG he
  have hB : AnalyticAt ℂ (fun y : PlaneWaves.Point =>
      DirectionalDerivatives.directional (tmEi i) G (e, y)) 0 := tm_slice0 (tm_dir_on hG (tmEi i)) he
  rw [tmTc_eq hA, tmTc_eq hB, ← ActualSpinTaylor.taylor_direction _ hA i]
  apply ActualSpinTaylor.taylor_germ_eq
  filter_upwards [ball_mem_nhds (0 : PlaneWaves.Point) hR] with y hy
  exact (tm_slice_fderiv (hG _ (tm_mem he hy)) (Pi.single i (1 : ℂ))).symm

private theorem S_6_2_transport_c_cartan_v1.tm_coeff_zero {G : ℂ × PlaneWaves.Point → ℂ} {R : ℝ}
    (hG : AnalyticOnNhd ℂ G (ball ((0 : ℂ), (0 : PlaneWaves.Point)) R)) {e : ℂ}
    (he : e ∈ ball (0 : ℂ) R) :
    MvPowerSeries.coeff (0 : Index →₀ ℕ) (tmTc (fun y => G (e, y))) = G (e, 0) := by
  rw [tmTc_eq (tm_slice0 hG he), MvPowerSeries.coeff_zero_eq_constantCoeff_apply,
    ActualSpinTaylor.taylor_value]

private theorem S_6_2_transport_c_cartan_v1.tm_coeff_succ {G : ℂ × PlaneWaves.Point → ℂ} {R : ℝ}
    (hG : AnalyticOnNhd ℂ G (ball ((0 : ℂ), (0 : PlaneWaves.Point)) R)) {e : ℂ}
    (he : e ∈ ball (0 : ℂ) R) (d : Index →₀ ℕ) (i : Index) :
    MvPowerSeries.coeff (d + Finsupp.single i 1) (tmTc (fun y => G (e, y))) =
      ((d i : ℂ) + 1)⁻¹ *
        MvPowerSeries.coeff d (tmTc (fun y => DirectionalDerivatives.directional (tmEi i) G (e, y))) := by
  rw [tm_taylor_partial hG he i, MvPowerSeries.coeff_pderiv,
    mul_comm (MvPowerSeries.coeff (d + Finsupp.single i 1) (tmTc (fun y => G (e, y)))),
    inv_mul_cancel_left₀ (Nat.cast_add_one_ne_zero (d i))]

/-- The `ε`-derivative of a spatial Taylor coefficient is the spatial Taylor coefficient of the
`ε`-derivative. -/
private theorem S_6_2_transport_c_cartan_v1.tm_coeff_hasDerivAt (n : ℕ) : ∀ (G : ℂ × PlaneWaves.Point → ℂ) {R : ℝ},
    AnalyticOnNhd ℂ G (ball ((0 : ℂ), (0 : PlaneWaves.Point)) R) →
    ∀ d : Index →₀ ℕ, d.degree = n → ∀ e ∈ ball (0 : ℂ) R,
    HasDerivAt (fun e' => MvPowerSeries.coeff d (tmTc (fun y => G (e', y))))
      (MvPowerSeries.coeff d (tmTc (fun y => DirectionalDerivatives.directional tmE0 G (e, y)))) e := by
  induction n with
  | zero =>
    intro G R hG d hd e he
    obtain rfl : d = 0 := (Finsupp.degree_eq_zero_iff d).mp hd
    have hev : (fun e' => MvPowerSeries.coeff (0 : Index →₀ ℕ) (tmTc (fun y => G (e', y)))) =ᶠ[𝓝 e]
        (fun e' => G (e', 0)) := by
      filter_upwards [isOpen_ball.mem_nhds he] with e' he'
      exact tm_coeff_zero hG he'
    rw [tm_coeff_zero (tm_dir_on hG tmE0) he]
    exact (tm_eps_hasDerivAt (hG _ (tm_mem he (mem_ball_self (pos_of_mem_ball he))))).congr_of_eventuallyEq
      hev
  | succ n ih =>
    intro G R hG d hd e he
    have hd0 : d ≠ 0 := by
      intro h0
      rw [h0, map_zero] at hd
      omega
    obtain ⟨i, hi⟩ : ∃ i, d i ≠ 0 := by
      by_contra hcon
      apply hd0
      ext a
      by_contra ha
      exact hcon ⟨a, ha⟩
    obtain ⟨d', rfl⟩ : ∃ d', d = d' + Finsupp.single i 1 :=
      ⟨d - Finsupp.single i 1,
        (tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr hi))).symm⟩
    have hd' : d'.degree = n := by
      rw [map_add, Finsupp.degree_single] at hd
      omega
    have hGi := tm_dir_on hG (tmEi i)
    have hG0 := tm_dir_on hG tmE0
    have hIH := (ih (DirectionalDerivatives.directional (tmEi i) G) hGi d' hd' e he).const_mul
      (((d' i : ℂ) + 1)⁻¹)
    have hev : (fun e' => MvPowerSeries.coeff (d' + Finsupp.single i 1) (tmTc (fun y => G (e', y))))
        =ᶠ[𝓝 e] (fun e' => ((d' i : ℂ) + 1)⁻¹ * MvPowerSeries.coeff d'
          (tmTc (fun y => DirectionalDerivatives.directional (tmEi i) G (e', y)))) := by
      filter_upwards [isOpen_ball.mem_nhds he] with e' he'
      exact tm_coeff_succ hG he' d' i
    refine HasDerivAt.congr_of_eventuallyEq ?_ hev
    rw [tm_coeff_succ hG0 he d' i]
    have hcomm : tmTc (fun y => DirectionalDerivatives.directional (tmEi i)
          (DirectionalDerivatives.directional tmE0 G) (e, y)) =
        tmTc (fun y => DirectionalDerivatives.directional tmE0
          (DirectionalDerivatives.directional (tmEi i) G) (e, y)) := by
      apply tmTc_congr (tm_slice0 (tm_dir_on hG0 (tmEi i)) he) (tm_slice0 (tm_dir_on hGi tmE0) he)
      filter_upwards [ball_mem_nhds (0 : PlaneWaves.Point) (pos_of_mem_ball he)] with y hy
      exact (DirectionalDerivatives.directional_commute (hG _ (tm_mem he hy)) tmE0 (tmEi i)).symm
    rw [hcomm]
    exact hIH

private theorem S_6_2_transport_c_cartan_v1.tm_iteratedDeriv_congr (n : ℕ) :
    ∀ {a b : ℂ → ℂ}, a =ᶠ[𝓝 (0 : ℂ)] b → iteratedDeriv n a 0 = iteratedDeriv n b 0 := by
  induction n with
  | zero =>
    intro a b h
    exact (congrFun iteratedDeriv_zero 0).trans (h.eq_of_nhds.trans (congrFun iteratedDeriv_zero 0).symm)
  | succ n ih =>
    intro a b h
    rw [iteratedDeriv_succ', iteratedDeriv_succ']
    exact ih h.deriv

private theorem S_6_2_transport_c_cartan_v1.tm_iter_on {R : ℝ} (n : ℕ) : ∀ (G : ℂ × PlaneWaves.Point → ℂ),
    AnalyticOnNhd ℂ G (ball ((0 : ℂ), (0 : PlaneWaves.Point)) R) →
    AnalyticOnNhd ℂ ((DirectionalDerivatives.directional tmE0)^[n] G)
      (ball ((0 : ℂ), (0 : PlaneWaves.Point)) R) := by
  induction n with
  | zero => intro G hG; exact hG
  | succ n ih => intro G hG; exact ih _ (tm_dir_on hG tmE0)

/-- The `n`-th `ε`-derivative at `0` of a spatial Taylor coefficient. -/
private theorem S_6_2_transport_c_cartan_v1.tm_iter_coeff (n : ℕ) : ∀ (G : ℂ × PlaneWaves.Point → ℂ) {R : ℝ},
    AnalyticOnNhd ℂ G (ball ((0 : ℂ), (0 : PlaneWaves.Point)) R) → 0 < R → ∀ d : Index →₀ ℕ,
    iteratedDeriv n (fun e => MvPowerSeries.coeff d (tmTc (fun y => G (e, y)))) 0 =
      MvPowerSeries.coeff d
        (tmTc (fun y => (DirectionalDerivatives.directional tmE0)^[n] G ((0 : ℂ), y))) := by
  induction n with
  | zero =>
    intro G R _ _ d
    exact congrFun iteratedDeriv_zero 0
  | succ n ih =>
    intro G R hG hR d
    rw [iteratedDeriv_succ']
    have hev : deriv (fun e => MvPowerSeries.coeff d (tmTc (fun y => G (e, y)))) =ᶠ[𝓝 (0 : ℂ)]
        (fun e => MvPowerSeries.coeff d
          (tmTc (fun y => DirectionalDerivatives.directional tmE0 G (e, y)))) := by
      filter_upwards [ball_mem_nhds (0 : ℂ) hR] with e he
      exact (tm_coeff_hasDerivAt d.degree G hG d rfl e he).deriv
    rw [tm_iteratedDeriv_congr n hev]
    exact ih _ (tm_dir_on hG tmE0) hR d

/-- The `n`-th `ε`-derivative at `0` of the slice at `x`. -/
private theorem S_6_2_transport_c_cartan_v1.tm_iter_value {R : ℝ} (n : ℕ) : ∀ (G : ℂ × PlaneWaves.Point → ℂ),
    AnalyticOnNhd ℂ G (ball ((0 : ℂ), (0 : PlaneWaves.Point)) R) →
    ∀ x ∈ ball (0 : PlaneWaves.Point) R,
    iteratedDeriv n (fun e => G (e, x)) 0 = (DirectionalDerivatives.directional tmE0)^[n] G ((0 : ℂ), x) := by
  induction n with
  | zero =>
    intro G _ x _
    exact congrFun iteratedDeriv_zero 0
  | succ n ih =>
    intro G hG x hx
    have hR : 0 < R := pos_of_mem_ball hx
    rw [iteratedDeriv_succ']
    have hev : deriv (fun e => G (e, x)) =ᶠ[𝓝 (0 : ℂ)]
        (fun e => DirectionalDerivatives.directional tmE0 G (e, x)) := by
      filter_upwards [ball_mem_nhds (0 : ℂ) hR] with e he
      exact (tm_eps_hasDerivAt (hG _ (tm_mem he hx))).deriv
    rw [tm_iteratedDeriv_congr n hev]
    exact ih _ (tm_dir_on hG tmE0) x hx

private theorem S_6_2_transport_c_cartan_v1.tm_core (N : ℕ) (F G : ℂ × PlaneWaves.Point → ℂ) {R : ℝ} (hR : 0 < R)
    (hF : AnalyticOnNhd ℂ F (ball ((0 : ℂ), (0 : PlaneWaves.Point)) R))
    (hG : AnalyticOnNhd ℂ G (ball ((0 : ℂ), (0 : PlaneWaves.Point)) R))
    (hc : ∀ d : Index →₀ ℕ, ∀ n ≤ N,
      iteratedDeriv n (fun e => MvPowerSeries.coeff d (tmTc (fun y => F (e, y)))) 0 =
        iteratedDeriv n (fun e => MvPowerSeries.coeff d (tmTc (fun y => G (e, y)))) 0) :
    ∀ᶠ x in 𝓝 (0 : PlaneWaves.Point), ∀ n ∈ Finset.range (N + 1),
      iteratedDeriv n (fun e => F (e, x)) 0 = iteratedDeriv n (fun e => G (e, x)) 0 := by
  refine (Filter.eventually_all_finset (Finset.range (N + 1))).mpr (fun n hn => ?_)
  have hnN : n ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
  have hT : tmTc (fun y => (DirectionalDerivatives.directional tmE0)^[n] F ((0 : ℂ), y)) =
      tmTc (fun y => (DirectionalDerivatives.directional tmE0)^[n] G ((0 : ℂ), y)) := by
    refine MvPowerSeries.ext (fun d => ?_)
    rw [← tm_iter_coeff n F hF hR d, ← tm_iter_coeff n G hG hR d]
    exact hc d n hnN
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) R := mem_ball_self hR
  have hev := tm_eventually_eq (tm_slice0 (tm_iter_on n F hF) h0)
    (tm_slice0 (tm_iter_on n G hG) h0) hT
  filter_upwards [hev, ball_mem_nhds (0 : PlaneWaves.Point) hR] with x hx hxR
  rw [tm_iter_value n F hF x hxR, tm_iter_value n G hG x hxR]
  exact hx

/-! ### Reading `jetTrunc` as the list of the first `N + 1` Taylor coefficients -/

private theorem S_6_2_transport_c_cartan_v1.tm_poly_coeff_le (N : ℕ) (a : ℂ → ℂ) {m : ℕ} (hm : m < N + 1) :
    (jetTruncPoly N a).coeff m = ampTaylorCoeff a m := by
  simp [jetTruncPoly, hm]

private theorem S_6_2_transport_c_cartan_v1.tm_poly_coeff_gt (N : ℕ) (a : ℂ → ℂ) {m : ℕ} (hm : ¬ m < N + 1) :
    (jetTruncPoly N a).coeff m = 0 := by
  simp [jetTruncPoly, hm]

private theorem S_6_2_transport_c_cartan_v1.tm_poly_degree (N : ℕ) (a : ℂ → ℂ) :
    (jetTruncPoly N a).degree < (Amplitude.vanishingPolynomial N).degree := by
  rw [Amplitude.vanishingPolynomial, Polynomial.degree_X_pow, Polynomial.degree_lt_iff_coeff_zero]
  intro m hm
  exact tm_poly_coeff_gt N a (by omega)

private theorem S_6_2_transport_c_cartan_v1.tm_iteratedDeriv_of_jetTrunc {N : ℕ} {a b : ℂ → ℂ}
    (h : jetTrunc N a = jetTrunc N b) {n : ℕ} (hn : n ≤ N) :
    iteratedDeriv n a 0 = iteratedDeriv n b 0 := by
  have hp : jetTruncPoly N a = jetTruncPoly N b := by
    have h1 := congrArg (Amplitude.coefficientPolynomial N) h
    simp only [jetTrunc, Amplitude.coefficientPolynomial, AdjoinRoot.modByMonicHom_mk] at h1
    rwa [(Polynomial.modByMonic_eq_self_iff (Amplitude.vanishingPolynomial_monic N)).mpr
        (tm_poly_degree N a),
      (Polynomial.modByMonic_eq_self_iff (Amplitude.vanishingPolynomial_monic N)).mpr
        (tm_poly_degree N b)] at h1
  have hc := congrArg (fun q : Polynomial ℂ => q.coeff n) hp
  have hlt : n < N + 1 := Nat.lt_succ_of_le hn
  simp only [tm_poly_coeff_le N a hlt, tm_poly_coeff_le N b hlt, ampTaylorCoeff, smul_eq_mul] at hc
  exact mul_left_cancel₀ (inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))) hc

private theorem S_6_2_transport_c_cartan_v1.tm_jetTrunc_of_iteratedDeriv {N : ℕ} {a b : ℂ → ℂ}
    (h : ∀ n ∈ Finset.range (N + 1), iteratedDeriv n a 0 = iteratedDeriv n b 0) :
    jetTrunc N a = jetTrunc N b := by
  have hp : jetTruncPoly N a = jetTruncPoly N b := by
    unfold jetTruncPoly
    refine Finset.sum_congr rfl (fun n hn => ?_)
    unfold ampTaylorCoeff
    rw [h n hn]
  unfold jetTrunc
  rw [hp]

/-- **Abstract form.** Two families jointly analytic at `(0, 0)` whose spatial Taylor
coefficients (at `x = 0`) have the same `N`-jets in `ε` have the same `N`-jets in `ε` at every
point near `x = 0`. The Taylor series are taken through any functions `Hf`, `Hg` that agree with
the spatial Taylor series for `ε` near `0` (the form of `IsCartanMetricJets`). -/
theorem S_6_2_transport_c_cartan_v1.tm_jetTrunc_eventually_of_taylor_jets (N : ℕ) (f g : ℂ → PlaneWaves.Point → ℂ)
    (hf : AnalyticAt ℂ (fun u : ℂ × PlaneWaves.Point => f u.1 u.2) (0, 0))
    (hg : AnalyticAt ℂ (fun u : ℂ × PlaneWaves.Point => g u.1 u.2) (0, 0))
    (hcoeff : ∀ d : Index →₀ ℕ, ∃ Hf Hg : ℂ → ActualSpinTaylor.Series,
      (∀ᶠ ε in 𝓝 (0 : ℂ), ∃ h, Hf ε = ActualSpinTaylor.taylor (f ε) h) ∧
      (∀ᶠ ε in 𝓝 (0 : ℂ), ∃ h, Hg ε = ActualSpinTaylor.taylor (g ε) h) ∧
      jetTrunc N (fun ε => MvPowerSeries.coeff d (Hf ε)) =
        jetTrunc N (fun ε => MvPowerSeries.coeff d (Hg ε))) :
    ∀ᶠ x in 𝓝 (0 : PlaneWaves.Point),
      jetTrunc N (fun ε => f ε x) = jetTrunc N (fun ε => g ε x) := by
  obtain ⟨R, hR, hball⟩ :=
    Metric.eventually_nhds_iff_ball.mp (hf.eventually_analyticAt.and hg.eventually_analyticAt)
  have hF : AnalyticOnNhd ℂ (fun u : ℂ × PlaneWaves.Point => f u.1 u.2)
      (ball ((0 : ℂ), (0 : PlaneWaves.Point)) R) := fun u hu => (hball u hu).1
  have hG : AnalyticOnNhd ℂ (fun u : ℂ × PlaneWaves.Point => g u.1 u.2)
      (ball ((0 : ℂ), (0 : PlaneWaves.Point)) R) := fun u hu => (hball u hu).2
  have hc : ∀ d : Index →₀ ℕ, ∀ n ≤ N,
      iteratedDeriv n (fun e => MvPowerSeries.coeff d (tmTc (f e))) 0 =
        iteratedDeriv n (fun e => MvPowerSeries.coeff d (tmTc (g e))) 0 := by
    intro d n hn
    obtain ⟨Hf, Hg, hHf, hHg, hJ⟩ := hcoeff d
    have ef : (fun e => MvPowerSeries.coeff d (Hf e)) =ᶠ[𝓝 (0 : ℂ)]
        (fun e => MvPowerSeries.coeff d (tmTc (f e))) := by
      filter_upwards [hHf] with e he
      obtain ⟨h, hh⟩ := he
      exact congrArg (MvPowerSeries.coeff d) (hh.trans (tmTc_eq h).symm)
    have eg : (fun e => MvPowerSeries.coeff d (Hg e)) =ᶠ[𝓝 (0 : ℂ)]
        (fun e => MvPowerSeries.coeff d (tmTc (g e))) := by
      filter_upwards [hHg] with e he
      obtain ⟨h, hh⟩ := he
      exact congrArg (MvPowerSeries.coeff d) (hh.trans (tmTc_eq h).symm)
    exact (tm_iteratedDeriv_congr n ef).symm.trans
      ((tm_iteratedDeriv_of_jetTrunc hJ hn).trans (tm_iteratedDeriv_congr n eg))
  have hcore := tm_core N (fun u : ℂ × PlaneWaves.Point => f u.1 u.2)
    (fun u : ℂ × PlaneWaves.Point => g u.1 u.2) hR hF hG hc
  filter_upwards [hcore] with x hx
  exact tm_jetTrunc_of_iteratedDeriv hx


end TMJointJetIdentity

section FNCTransportC

open FixedTangent PlaneWaves CoordinateFields Filter Metric Amplitude
open ActualNonlinearMetricPullback (jacobian pullback)
open scoped Topology

/-- Pulling back `χ^* g` by a local right inverse `ψ` of `χ` gives `g` back
(copy of FN v009 `fn_pullback_inverse`). -/
theorem S_6_2_transport_c_cartan_v1.fnc_pullback_inverse (χ ψ : Point → Point) (g : MetricField) (x : Point)
    (hψ : DifferentiableAt ℂ ψ x) (hχ : DifferentiableAt ℂ χ (ψ x))
    (inv : (fun y => χ (ψ y)) =ᶠ[𝓝 x] id) :
    pullback ψ (pullback χ g) x = g x := by
  have d1 : HasFDerivAt (χ ∘ ψ) ((fderiv ℂ χ (ψ x)).comp (fderiv ℂ ψ x)) x :=
    hχ.hasFDerivAt.comp x hψ.hasFDerivAt
  have d2 : HasFDerivAt (χ ∘ ψ) (ContinuousLinearMap.id ℂ Point) x :=
    (hasFDerivAt_id (𝕜 := ℂ) x).congr_of_eventuallyEq inv
  have e := d1.unique d2
  have hc : jacobian χ (ψ x) * jacobian ψ x = 1 := by
    calc jacobian χ (ψ x) * jacobian ψ x =
        LinearMap.toMatrix' ((fderiv ℂ χ (ψ x)).comp (fderiv ℂ ψ x)).toLinearMap := by
          unfold jacobian
          rw [← LinearMap.toMatrix'_comp]
          rfl
      _ = 1 := by
          rw [e]
          exact LinearMap.toMatrix'_id
  have hx : χ (ψ x) = x := inv.self_of_nhds
  have expand : pullback ψ (pullback χ g) x =
      (jacobian χ (ψ x) * jacobian ψ x).transpose * g x * (jacobian χ (ψ x) * jacobian ψ x) := by
    simp only [pullback, hx, Matrix.transpose_mul, Matrix.mul_assoc]
  rw [expand, hc, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]

/-- Step 1: near the mark, the raw metric is the `ψ`-pullback of its normal development. -/
theorem S_6_2_transport_c_cartan_v1.fnc_raw_eq_pullback (N : ℕ) (g : ℂ → MetricField) (χ ψ : ℂ × Point → Point)
    (aχ : AnalyticAt ℂ χ (0, 0)) (aψ : AnalyticAt ℂ ψ (0, 0)) (c0 : ψ (0, 0) = 0)
    (inv : ∀ᶠ z in 𝓝 ((0 : ℂ), (0 : Point)), χ (z.1, ψ z) = z.2) :
    ∀ᶠ x in 𝓝 (0 : Point), ∀ a b : Index,
      jetTrunc N (fun ε => g ε x a b) =
        jetTrunc N (fun ε => pullback (fun y => ψ (ε, y))
          (fun y => pullback (fun x' => χ (ε, x')) (g ε) y) x a b) := by
  have toTarget : Tendsto (fun z : ℂ × Point => ((z.1, ψ z) : ℂ × Point))
      (𝓝 ((0 : ℂ), (0 : Point))) (𝓝 ((0 : ℂ), (0 : Point))) := by
    simpa only [c0] using (analyticAt_fst.prod aψ).continuousAt.tendsto
  obtain ⟨r, hr, box⟩ := Metric.eventually_nhds_iff.mp
    (aψ.eventually_analyticAt.and (inv.eventually_nhds.and
      (toTarget.eventually aχ.eventually_analyticAt)))
  filter_upwards [Metric.ball_mem_nhds (0 : Point) hr] with x hx a b
  have inBox {e : ℂ} (he : e ∈ Metric.ball (0 : ℂ) r) :
      dist ((e, x) : ℂ × Point) ((0 : ℂ), (0 : Point)) < r := by
    rw [Prod.dist_eq]
    exact max_lt he hx
  apply jetTrunc_congr_germ
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hr] with ε he
  obtain ⟨hψa, hinv, hχa⟩ := box (inBox he)
  have sl : Tendsto (fun y : Point => ((ε, y) : ℂ × Point)) (𝓝 x) (𝓝 (ε, x)) :=
    (continuous_const.prodMk continuous_id).tendsto x
  have hψ : DifferentiableAt ℂ (fun y => ψ (ε, y)) x :=
    hψa.differentiableAt.comp x ((differentiableAt_const ε).prodMk differentiableAt_id)
  have hχa' : AnalyticAt ℂ χ (ε, ψ (ε, x)) := hχa
  have hχ : DifferentiableAt ℂ (fun y => χ (ε, y)) (ψ (ε, x)) :=
    hχa'.differentiableAt.comp (ψ (ε, x)) ((differentiableAt_const ε).prodMk differentiableAt_id)
  have hinv' : (fun y => (fun y => χ (ε, y)) ((fun y => ψ (ε, y)) y)) =ᶠ[𝓝 x] id :=
    sl.eventually hinv
  have hA := fnc_pullback_inverse (fun y => χ (ε, y)) (fun y => ψ (ε, y)) (g ε) x hψ hχ hinv'
  exact (congrArg (fun M : Matrix Index Index ℂ => M a b) hA).symm

/-- **Conjunct (c) with the Cartan metric.** -/
theorem S_6_2_transport_c_cartan_v1.fnc_transport_c_cartan
    (transcriptReadoutFormalMetric : T_6_2_transcript_readout_formal_metric)
    (finiteGenerationMetric_coeff_eq : T_6_2_finite_generation_metric_coeff_eq)
    (jointEvaluationPullback : T_6_2_joint_evaluation_pullback)
    (pullbackMetricJets : T_6_3_pullback_metric_jets) {k : ℕ} {P : GenerationPresentation} {a : GenerationInput k}
    {E : Sec5ExecutionTranscript k} {W : CartanGenerationWitness k} {J : CartanMetricJets k}
    (hE : HasSec5ExecutionTranscript P a E) (hM : HasMarkedReadoutMetrics a E)
    (hW : IsCartanGenerationWitness P a W) (hJ : IsCartanMetricJets a W J)
    (p : GenerationParam k) (hp : p ∈ a.base) (N : ℕ) :
    ∃ χ ψ : ℂ × Point → Point,
      AnalyticAt ℂ χ (0, 0) ∧ AnalyticAt ℂ ψ (0, 0) ∧
      (∀ᶠ e in 𝓝 (0 : ℂ), χ (e, 0) = 0 ∧ ψ (e, 0) = 0 ∧
        HasFDerivAt (fun x => χ (e, x)) (ContinuousLinearMap.id ℂ Point) 0 ∧
        HasFDerivAt (fun x => ψ (e, x)) (ContinuousLinearMap.id ℂ Point) 0) ∧
      (∀ᶠ z in 𝓝 ((0 : ℂ), (0 : Point)), ψ (z.1, χ z) = z.2 ∧ χ (z.1, ψ z) = z.2) ∧
      (∀ᶠ z in 𝓝 ((0 : ℂ), (0 : Point)),
        let γ := fun t : ℂ => χ (z.1, t • z.2)
        HasDerivAt (deriv γ) (fun m => -(∑ a : Index, ∑ b : Index,
          connection ((E.readout N p).lift.rawMetric z.1)
            (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse
              ((E.readout N p).lift.rawMetric z.1)) (χ z) a b m *
            deriv γ 1 a * deriv γ 1 b)) 1) ∧
      ∃ r : ℝ, 0 < r ∧ ∀ x ∈ Metric.ball (0 : Point) r, ∀ a b : Index,
        jetTrunc N (fun ε => (E.readout N p).lift.rawMetric ε x a b) =
          jetTrunc N (fun ε => pullback (fun y => ψ (ε, y)) (W.metric p ε) x a b) := by
  obtain ⟨χ, ψ, aχ, aψ, init, inv, radial, hfin, htay⟩ := transcriptReadoutFormalMetric hE hM p hp N
  have hR : IsSourceStageReadout (E.stage N p) (E.readout N p) := (hE.2 p hp N).1.1
  have hol : ∀ i j, AnalyticAt ℂ
      (fun z : ℂ × Point => (E.readout N p).lift.rawMetric z.1 z.2 i j) (0, 0) :=
    (hR.2.2.2.1 0 (Metric.mem_ball_self hR.1)).2
  have c0χ : χ ((0 : ℂ), (0 : Point)) = 0 := init.self_of_nhds.1
  have c0ψ : ψ ((0 : ℂ), (0 : Point)) = 0 := init.self_of_nhds.2.1
  -- the normal development of the readout metric and its joint analyticity
  let G : ℂ → MetricField := fun e => pullback (fun x => χ (e, x)) ((E.readout N p).lift.rawMetric e)
  have holG : ∀ i j, AnalyticAt ℂ (fun z : ℂ × Point => G z.1 z.2 i j) (0, 0) := by
    have mg : ∀ i j, AnalyticAt ℂ (fun v : ℂ × Point =>
        (E.readout N p).lift.rawMetric v.1 v.2 i j) ((0 : ℂ), χ ((0 : ℂ), (0 : Point))) := by
      rw [c0χ]
      exact hol
    exact jointEvaluationPullback χ (fun e => (E.readout N p).lift.rawMetric e) 0 0 aχ mg
  -- analyticity of the Cartan metric
  obtain ⟨_, HW, hHW, hJW⟩ := hJ N p hp
  obtain ⟨hTb, hTin, hrad, hWm, _⟩ := hW
  have hTin0 : 0 < W.Tin := by linarith
  have hWat : ∀ (i j : Index) (u : ℂ × Point), u.1 ∈ ball (0 : ℂ) W.Tin →
      u.2 ∈ ball (0 : Point) W.radius →
      AnalyticAt ℂ (fun v : ℂ × Point => W.metric p v.1 v.2 i j) u := by
    intro i j u h1 h2
    have hm : AnalyticAt ℂ (fun v : ℂ × Point => ((p, v) : GenerationParam k × ℂ × Point)) u :=
      analyticAt_const.prod analyticAt_id
    exact AnalyticAt.comp
      (g := fun w : GenerationParam k × ℂ × Point => W.metric w.1 w.2.1 w.2.2 i j)
      (f := fun v : ℂ × Point => ((p, v) : GenerationParam k × ℂ × Point))
      (hWm i j (p, u) (Set.mk_mem_prod hp (Set.mem_prod.mpr ⟨h1, h2⟩))) hm
  -- step 2: amplitude jets of `G` and of the Cartan metric agree near the mark
  have hjet : ∀ i j : Index, ∀ᶠ x in 𝓝 (0 : Point),
      jetTrunc N (fun ε => G ε x i j) = jetTrunc N (fun ε => W.metric p ε x i j) := by
    intro i j
    refine tm_jetTrunc_eventually_of_taylor_jets N (fun ε x => G ε x i j)
      (fun ε x => W.metric p ε x i j) (holG i j)
      (hWat i j ((0 : ℂ), (0 : Point)) (mem_ball_self hTin0) (mem_ball_self hrad))
      (fun d => ?_)
    obtain ⟨H, hHev, hHc⟩ := htay i j d
    refine ⟨fun ε => H ε i j, fun ε => HW ε i j, ?_, ?_, ?_⟩
    · filter_upwards [hHev] with ε hε
      obtain ⟨h, hh⟩ := hε
      exact ⟨h i j, congrFun (congrFun hh i) j⟩
    · filter_upwards [hHW] with ε hε
      obtain ⟨h, hh⟩ := hε
      exact ⟨h i j, congrFun (congrFun hh i) j⟩
    · exact hHc.symm.trans ((finiteGenerationMetric_coeff_eq hfin (hJ N p hp).1 i j d).trans
        (hJW i j d))
  have hjetAll : ∀ᶠ x in 𝓝 (0 : Point), ∀ i j : Index,
      jetTrunc N (fun ε => G ε x i j) = jetTrunc N (fun ε => W.metric p ε x i j) :=
    Filter.eventually_all.mpr (fun i => Filter.eventually_all.mpr (fun j => hjet i j))
  have hbox : ∀ᶠ u in 𝓝 ((0 : ℂ), (0 : Point)),
      u ∈ ball (0 : ℂ) W.Tin ×ˢ ball (0 : Point) W.radius :=
    (isOpen_ball.prod isOpen_ball).mem_nhds
      (Set.mk_mem_prod (mem_ball_self hTin0) (mem_ball_self hrad))
  have hGall : ∀ᶠ u in 𝓝 ((0 : ℂ), (0 : Point)), ∀ i j : Index,
      AnalyticAt ℂ (fun v : ℂ × Point => G v.1 v.2 i j) u :=
    Filter.eventually_all.mpr (fun i => Filter.eventually_all.mpr
      (fun j => (holG i j).eventually_analyticAt))
  have hanAll : ∀ᶠ u in 𝓝 ((0 : ℂ), (0 : Point)), ∀ i j : Index,
      AnalyticAt ℂ (fun v : ℂ × Point => G v.1 v.2 i j) u ∧
      AnalyticAt ℂ (fun v : ℂ × Point => W.metric p v.1 v.2 i j) u := by
    filter_upwards [hbox, hGall] with u hu hGu i j
    exact ⟨hGu i j, hWat i j u (Set.mem_prod.mp hu).1 (Set.mem_prod.mp hu).2⟩
  obtain ⟨r₁, hr₁, hR₁⟩ := Metric.eventually_nhds_iff_ball.mp hanAll
  obtain ⟨r₂, hr₂, hR₂⟩ := Metric.eventually_nhds_iff_ball.mp hjetAll
  have hr : 0 < min r₁ r₂ := lt_min hr₁ hr₂
  have agf : ∀ a b, AnalyticOnNhd ℂ (fun u : ℂ × Point => G u.1 u.2 a b)
      (ball 0 (min r₁ r₂) ×ˢ ball 0 (min r₁ r₂)) := by
    intro a b u hu
    rw [ball_prod_same] at hu
    exact (hR₁ u (ball_subset_ball (min_le_left _ _) hu) a b).1
  have agc : ∀ a b, AnalyticOnNhd ℂ (fun u : ℂ × Point => W.metric p u.1 u.2 a b)
      (ball 0 (min r₁ r₂) ×ˢ ball 0 (min r₁ r₂)) := by
    intro a b u hu
    rw [ball_prod_same] at hu
    exact (hR₁ u (ball_subset_ball (min_le_left _ _) hu) a b).2
  have gj : ∀ y ∈ ball (0 : Point) (min r₁ r₂), ∀ a b,
      jetTrunc N (fun ε => G ε y a b) = jetTrunc N (fun ε => W.metric p ε y a b) :=
    fun y hy a b => hR₂ y (ball_subset_ball (min_le_right _ _) hy) a b
  -- step 3: pull back both by the same `ψ`
  have step3 := pullbackMetricJets N ψ ψ aψ aψ c0ψ c0ψ
    (Filter.Eventually.of_forall fun _ => rfl) G (W.metric p) (min r₁ r₂) hr agf agc gj
  -- step 1
  have step1 := fnc_raw_eq_pullback N (fun e => (E.readout N p).lift.rawMetric e) χ ψ aχ aψ c0ψ
    (inv.mono fun _ h => h.2)
  obtain ⟨r, hr0, hball⟩ := Metric.eventually_nhds_iff_ball.mp (step1.and step3)
  refine ⟨χ, ψ, aχ, aψ, init, inv, radial, r, hr0, fun x hx a b => ?_⟩
  obtain ⟨e1, e3⟩ := hball x hx
  exact (e1 a b).trans (e3 a b).2.2


end FNCTransportC

/-- Conjunct (c) of the metric transport with the Cartan metric (`fnc_transport_c_cartan`). -/
theorem S_6_2_transport_c_cartan_v1
    (transcriptReadoutFormalMetric : T_6_2_transcript_readout_formal_metric)
    (finiteGenerationMetric_coeff_eq : T_6_2_finite_generation_metric_coeff_eq)
    (jointEvaluationPullback : T_6_2_joint_evaluation_pullback)
    (pullbackMetricJets : T_6_3_pullback_metric_jets) :
    T_6_2_transport_c_cartan :=
  S_6_2_transport_c_cartan_v1.fnc_transport_c_cartan transcriptReadoutFormalMetric finiteGenerationMetric_coeff_eq jointEvaluationPullback pullbackMetricJets

end ProjectiveTwistorEinsteinGerms.Cards
