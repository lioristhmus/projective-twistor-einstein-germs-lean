module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_launch_normalized_jet_comparison
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_launch_joint_finite_metric_from_storage
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_launch_material_position
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_launch_ray_jet_slices
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_launch_cauchy_slope
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_launch_moser_group
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_launch_contact_group
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_launch_pre_evaluation_group
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_launch_graph_density_group
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_launch_hit_group
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_launch_cauchy_value_group
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_launch_hit_time_group
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_launch_optical_group
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_launch_affine_group
public import ProjectiveTwistorEinsteinGerms.Analysis.DirectionalDerivatives
public import ProjectiveTwistorEinsteinGerms.Analysis.ActualSpinTaylor

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

section TMJointJetIdentity

/-!
# Block TM: amplitude jets of a jointly analytic family from the jets of its spatial Taylor
coefficients (Theorem 6.3, first paragraph of the proof: "Spatial analyticity of each finite
coefficient promotes that formal spatial identity to equality of actual coefficient germs")

Abstract statement `tm_jetTrunc_eventually_of_taylor_jets`. Let `f g : ℂ → Point → ℂ` be jointly
analytic at `(ε, x) = (0, 0)`. Suppose that for every multi-index `d` the `N`-jets in `ε` of the
`d`-th spatial Taylor coefficients of `f ε` and `g ε` (at `x = 0`) agree. Then near `x = 0` the
`N`-jets in `ε` of `f · x` and `g · x` agree.

Proof. Write `∂₀` for the `ε`-partial derivative of a function on `ℂ × Point` and `∂ᵢ` for the
partial derivative in the spatial coordinate `i`. On a ball where the function is analytic:
* the `ε`-derivative of the `d`-th spatial Taylor coefficient of `G(ε, ·)` is the `d`-th spatial
  Taylor coefficient of `∂₀G(ε, ·)` (induction on `|d|`, using `taylor_direction`, the formula
  for the coefficients of a formal partial derivative and `∂₀∂ᵢ = ∂ᵢ∂₀`);
* hence the `n`-th `ε`-derivative at `0` of that coefficient is the `d`-th Taylor coefficient of
  `∂₀ⁿG(0, ·)`, and the `n`-th `ε`-derivative at `0` of `G(·, x)` is `∂₀ⁿG(0, x)`;
* if all Taylor coefficients of `∂₀ⁿF(0, ·)` and `∂₀ⁿG(0, ·)` agree, the two functions agree
  near `0` (`eventuallyEq_of_canonical_eq`).
-/
open FixedTangent Filter Metric
open scoped Topology

/-- The `ε`-direction in `ℂ × Point`. -/
private def tmE0 : ℂ × PlaneWaves.Point := ((1 : ℂ), 0)

/-- The spatial coordinate direction `i` in `ℂ × Point`. -/
private def tmEi (i : Index) : ℂ × PlaneWaves.Point := ((0 : ℂ), Pi.single i (1 : ℂ))

open Classical in
/-- The spatial Taylor series at `0`, and `0` when the function is not analytic there. -/
private def tmTc (h : PlaneWaves.Point → ℂ) : ActualSpinTaylor.Series :=
  if hh : AnalyticAt ℂ h 0 then ActualSpinTaylor.taylor h hh else 0

private theorem tmTc_eq {h : PlaneWaves.Point → ℂ} (hh : AnalyticAt ℂ h 0) :
    tmTc h = ActualSpinTaylor.taylor h hh := by
  simp only [tmTc, hh, ↓reduceDIte]

private theorem tmTc_congr {h₁ h₂ : PlaneWaves.Point → ℂ} (hh₁ : AnalyticAt ℂ h₁ 0)
    (hh₂ : AnalyticAt ℂ h₂ 0) (h : h₁ =ᶠ[𝓝 (0 : PlaneWaves.Point)] h₂) : tmTc h₁ = tmTc h₂ := by
  rw [tmTc_eq hh₁, tmTc_eq hh₂]
  exact ActualSpinTaylor.taylor_germ_eq h₁ h₂ hh₁ hh₂ h

/-- Identity theorem: equal spatial Taylor series give equal germs. -/
private theorem tm_eventually_eq {h₁ h₂ : PlaneWaves.Point → ℂ} (hh₁ : AnalyticAt ℂ h₁ 0)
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

private theorem tm_mem {R : ℝ} {e : ℂ} {y : PlaneWaves.Point} (he : e ∈ ball (0 : ℂ) R)
    (hy : y ∈ ball (0 : PlaneWaves.Point) R) :
    ((e, y) : ℂ × PlaneWaves.Point) ∈ ball ((0 : ℂ), (0 : PlaneWaves.Point)) R := by
  rw [← ball_prod_same]
  exact Set.mk_mem_prod he hy

private theorem tm_slice_analytic {G : ℂ × PlaneWaves.Point → ℂ} {e : ℂ} {x : PlaneWaves.Point}
    (hG : AnalyticAt ℂ G (e, x)) : AnalyticAt ℂ (fun y : PlaneWaves.Point => G (e, y)) x := by
  have hm : AnalyticAt ℂ (fun y : PlaneWaves.Point => ((e, y) : ℂ × PlaneWaves.Point)) x :=
    analyticAt_const.prod analyticAt_id
  exact AnalyticAt.comp (g := G) (f := fun y : PlaneWaves.Point => ((e, y) : ℂ × PlaneWaves.Point))
    hG hm

private theorem tm_slice0 {G : ℂ × PlaneWaves.Point → ℂ} {R : ℝ}
    (hG : AnalyticOnNhd ℂ G (ball ((0 : ℂ), (0 : PlaneWaves.Point)) R)) {e : ℂ}
    (he : e ∈ ball (0 : ℂ) R) : AnalyticAt ℂ (fun y : PlaneWaves.Point => G (e, y)) 0 :=
  tm_slice_analytic (hG _ (tm_mem he (mem_ball_self (pos_of_mem_ball he))))

private theorem tm_dir_on {G : ℂ × PlaneWaves.Point → ℂ} {R : ℝ}
    (hG : AnalyticOnNhd ℂ G (ball ((0 : ℂ), (0 : PlaneWaves.Point)) R)) (v : ℂ × PlaneWaves.Point) :
    AnalyticOnNhd ℂ (DirectionalDerivatives.directional v G)
      (ball ((0 : ℂ), (0 : PlaneWaves.Point)) R) :=
  fun u hu => DirectionalDerivatives.analyticAt_directional (hG u hu) v

/-- The spatial derivative of a slice is the partial derivative in direction `(0, v)`. -/
private theorem tm_slice_fderiv {G : ℂ × PlaneWaves.Point → ℂ} {e : ℂ} {x : PlaneWaves.Point}
    (hG : AnalyticAt ℂ G (e, x)) (v : PlaneWaves.Point) :
    fderiv ℂ (fun y : PlaneWaves.Point => G (e, y)) x v = fderiv ℂ G (e, x) ((0 : ℂ), v) := by
  have h1 : HasFDerivAt (fun y : PlaneWaves.Point => ((e, y) : ℂ × PlaneWaves.Point))
      (ContinuousLinearMap.inr ℂ ℂ PlaneWaves.Point) x := hasFDerivAt_prodMk_right e x
  have h2 : HasFDerivAt (fun y : PlaneWaves.Point => G (e, y))
      ((fderiv ℂ G (e, x)).comp (ContinuousLinearMap.inr ℂ ℂ PlaneWaves.Point)) x :=
    hG.differentiableAt.hasFDerivAt.comp x h1
  exact congrArg (fun T : PlaneWaves.Point →L[ℂ] ℂ => T v) h2.fderiv

/-- The `ε`-derivative of a slice is the partial derivative in direction `(1, 0)`. -/
private theorem tm_eps_hasDerivAt {G : ℂ × PlaneWaves.Point → ℂ} {e : ℂ} {x : PlaneWaves.Point}
    (hG : AnalyticAt ℂ G (e, x)) :
    HasDerivAt (fun e' : ℂ => G (e', x)) (DirectionalDerivatives.directional tmE0 G (e, x)) e := by
  have h1 : HasFDerivAt (fun e' : ℂ => ((e', x) : ℂ × PlaneWaves.Point))
      (ContinuousLinearMap.inl ℂ ℂ PlaneWaves.Point) e := hasFDerivAt_prodMk_left e x
  exact hG.differentiableAt.hasFDerivAt.comp_hasDerivAt e h1.hasDerivAt

private theorem tm_taylor_partial {G : ℂ × PlaneWaves.Point → ℂ} {R : ℝ}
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

private theorem tm_coeff_zero {G : ℂ × PlaneWaves.Point → ℂ} {R : ℝ}
    (hG : AnalyticOnNhd ℂ G (ball ((0 : ℂ), (0 : PlaneWaves.Point)) R)) {e : ℂ}
    (he : e ∈ ball (0 : ℂ) R) :
    MvPowerSeries.coeff (0 : Index →₀ ℕ) (tmTc (fun y => G (e, y))) = G (e, 0) := by
  rw [tmTc_eq (tm_slice0 hG he), MvPowerSeries.coeff_zero_eq_constantCoeff_apply,
    ActualSpinTaylor.taylor_value]

private theorem tm_coeff_succ {G : ℂ × PlaneWaves.Point → ℂ} {R : ℝ}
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
private theorem tm_coeff_hasDerivAt (n : ℕ) : ∀ (G : ℂ × PlaneWaves.Point → ℂ) {R : ℝ},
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

private theorem tm_iteratedDeriv_congr (n : ℕ) :
    ∀ {a b : ℂ → ℂ}, a =ᶠ[𝓝 (0 : ℂ)] b → iteratedDeriv n a 0 = iteratedDeriv n b 0 := by
  induction n with
  | zero =>
    intro a b h
    exact (congrFun iteratedDeriv_zero 0).trans (h.eq_of_nhds.trans (congrFun iteratedDeriv_zero 0).symm)
  | succ n ih =>
    intro a b h
    rw [iteratedDeriv_succ', iteratedDeriv_succ']
    exact ih h.deriv

private theorem tm_iter_on {R : ℝ} (n : ℕ) : ∀ (G : ℂ × PlaneWaves.Point → ℂ),
    AnalyticOnNhd ℂ G (ball ((0 : ℂ), (0 : PlaneWaves.Point)) R) →
    AnalyticOnNhd ℂ ((DirectionalDerivatives.directional tmE0)^[n] G)
      (ball ((0 : ℂ), (0 : PlaneWaves.Point)) R) := by
  induction n with
  | zero => intro G hG; exact hG
  | succ n ih => intro G hG; exact ih _ (tm_dir_on hG tmE0)

/-- The `n`-th `ε`-derivative at `0` of a spatial Taylor coefficient. -/
private theorem tm_iter_coeff (n : ℕ) : ∀ (G : ℂ × PlaneWaves.Point → ℂ) {R : ℝ},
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
private theorem tm_iter_value {R : ℝ} (n : ℕ) : ∀ (G : ℂ × PlaneWaves.Point → ℂ),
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

private theorem tm_core (N : ℕ) (F G : ℂ × PlaneWaves.Point → ℂ) {R : ℝ} (hR : 0 < R)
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

private theorem tm_poly_coeff_le (N : ℕ) (a : ℂ → ℂ) {m : ℕ} (hm : m < N + 1) :
    (jetTruncPoly N a).coeff m = ampTaylorCoeff a m := by
  simp [jetTruncPoly, hm]

private theorem tm_poly_coeff_gt (N : ℕ) (a : ℂ → ℂ) {m : ℕ} (hm : ¬ m < N + 1) :
    (jetTruncPoly N a).coeff m = 0 := by
  simp [jetTruncPoly, hm]

private theorem tm_poly_degree (N : ℕ) (a : ℂ → ℂ) :
    (jetTruncPoly N a).degree < (Amplitude.vanishingPolynomial N).degree := by
  rw [Amplitude.vanishingPolynomial, Polynomial.degree_X_pow, Polynomial.degree_lt_iff_coeff_zero]
  intro m hm
  exact tm_poly_coeff_gt N a (by omega)

private theorem tm_iteratedDeriv_of_jetTrunc {N : ℕ} {a b : ℂ → ℂ}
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

private theorem tm_jetTrunc_of_iteratedDeriv {N : ℕ} {a b : ℂ → ℂ}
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
theorem S_6_3_launch_normalized_jet_comparison_v1.tm_jetTrunc_eventually_of_taylor_jets (N : ℕ) (f g : ℂ → PlaneWaves.Point → ℂ)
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

section TMMetricComparison

/-!
# Block TM: the metric comparison `TZMetricComparison` from the predicates
(Theorem 6.3, first paragraph of the proof; Proposition A.4)

`tm_metricComparison` has the form of the argument `metricOf` of
`tz_launchNormalizedJetComparison_metric`. For every order `N` and every parameter `p` of the
common base, every finite metric lift `L` whose spatial Taylor series has the finite formal
metric as its `N`-jet, and which is jointly analytic at `(0, 0)`, agrees with the Cartan metric
`W.metric p` to order `N` in the amplitude on a ball, and both are jointly analytic on that ball.

Inputs: the coefficientwise identity of the two formal metrics (the hypothesis of
`LaunchNormalizedJetComparison`), the Cartan metric jets `IsCartanMetricJets` (the Taylor series
of `W.metric p ε` at the mark), joint analyticity of `W.metric` (`IsCartanGenerationWitness`)
and `F.nearby ⊆ a.base` (`IsLaunchFiniteSourceNormalization`). The analytic step is
`tm_jetTrunc_eventually_of_taylor_jets`.
-/
open FixedTangent Filter Metric
open scoped Topology

theorem S_6_3_launch_normalized_jet_comparison_v1.tm_metricComparison {k : ℕ} (P : GenerationPresentation) (a : GenerationInput k)
    (E : Sec5ExecutionTranscript k) (W : CartanGenerationWitness k)
    (F : FiniteGenerationNormalization k) (B : AnalyticGenerationNormalization k)
    (J : CartanMetricJets k)
    (_present : IsGenerationPresentation P) (_hE : HasSec5ExecutionTranscript P a E)
    (hW : IsCartanGenerationWitness P a W) (hF : IsLaunchFiniteSourceNormalization P a E F)
    (_hB : IsLaunchAnalyticNormalization P a W B) (hJ : IsCartanMetricJets a W J)
    (hcoeff : ∀ N p, p ∈ storedJetComparisonBase F B → ∀ i j d,
      MvPowerSeries.coeff d (F.formalMetric N p i j) = MvPowerSeries.coeff d (J N p i j)) :
    ∀ N p, p ∈ storedJetComparisonBase F B → TZMetricComparison P a E F W N p := by
  intro N p hp
  unfold TZMetricComparison
  intro L _A _transport hH hL
  have hpF : p ∈ F.nearby := hp.1
  have hpa : p ∈ a.base := hF.1.2.2 hpF
  obtain ⟨_, HW, hHW, hJW⟩ := hJ N p hpa
  obtain ⟨hTb, hTin, hrad, hWm, _⟩ := hW
  have hTin0 : 0 < W.Tin := by linarith
  have hWat : ∀ (i j : Index) (u : ℂ × PlaneWaves.Point), u.1 ∈ ball (0 : ℂ) W.Tin →
      u.2 ∈ ball (0 : PlaneWaves.Point) W.radius →
      AnalyticAt ℂ (fun v : ℂ × PlaneWaves.Point => W.metric p v.1 v.2 i j) u := by
    intro i j u h1 h2
    have hm : AnalyticAt ℂ (fun v : ℂ × PlaneWaves.Point =>
        ((p, v) : GenerationParam k × ℂ × PlaneWaves.Point)) u :=
      analyticAt_const.prod analyticAt_id
    exact AnalyticAt.comp
      (g := fun w : GenerationParam k × ℂ × PlaneWaves.Point => W.metric w.1 w.2.1 w.2.2 i j)
      (f := fun v : ℂ × PlaneWaves.Point => ((p, v) : GenerationParam k × ℂ × PlaneWaves.Point))
      (hWm i j (p, u) (Set.mk_mem_prod hpa (Set.mem_prod.mpr ⟨h1, h2⟩))) hm
  have hjet : ∀ i j : Index, ∀ᶠ x in 𝓝 (0 : PlaneWaves.Point),
      jetTrunc N (fun ε => L.metric ε x i j) = jetTrunc N (fun ε => W.metric p ε x i j) := by
    intro i j
    refine tm_jetTrunc_eventually_of_taylor_jets N (fun ε x => L.metric ε x i j)
      (fun ε x => W.metric p ε x i j) (hL i j)
      (hWat i j ((0 : ℂ), (0 : PlaneWaves.Point)) (mem_ball_self hTin0) (mem_ball_self hrad))
      (fun d => ?_)
    obtain ⟨H, hHev, hHc⟩ := hH i j d
    refine ⟨fun ε => H ε i j, fun ε => HW ε i j, ?_, ?_, ?_⟩
    · filter_upwards [hHev] with ε hε
      obtain ⟨h, hh⟩ := hε
      exact ⟨h i j, congrFun (congrFun hh i) j⟩
    · filter_upwards [hHW] with ε hε
      obtain ⟨h, hh⟩ := hε
      exact ⟨h i j, congrFun (congrFun hh i) j⟩
    · exact hHc.symm.trans ((hcoeff N p hp i j d).trans (hJW i j d))
  have hjetAll : ∀ᶠ x in 𝓝 (0 : PlaneWaves.Point), ∀ i j : Index,
      jetTrunc N (fun ε => L.metric ε x i j) = jetTrunc N (fun ε => W.metric p ε x i j) :=
    Filter.eventually_all.mpr (fun i => Filter.eventually_all.mpr (fun j => hjet i j))
  have hbox : ∀ᶠ u in 𝓝 ((0 : ℂ), (0 : PlaneWaves.Point)),
      u ∈ ball (0 : ℂ) W.Tin ×ˢ ball (0 : PlaneWaves.Point) W.radius :=
    (isOpen_ball.prod isOpen_ball).mem_nhds (Set.mk_mem_prod (mem_ball_self hTin0) (mem_ball_self hrad))
  have hLall : ∀ᶠ u in 𝓝 ((0 : ℂ), (0 : PlaneWaves.Point)), ∀ i j : Index,
      AnalyticAt ℂ (fun v : ℂ × PlaneWaves.Point => L.metric v.1 v.2 i j) u :=
    Filter.eventually_all.mpr (fun i => Filter.eventually_all.mpr
      (fun j => (hL i j).eventually_analyticAt))
  have hanAll : ∀ᶠ u in 𝓝 ((0 : ℂ), (0 : PlaneWaves.Point)), ∀ i j : Index,
      AnalyticAt ℂ (fun v : ℂ × PlaneWaves.Point => L.metric v.1 v.2 i j) u ∧
      AnalyticAt ℂ (fun v : ℂ × PlaneWaves.Point => W.metric p v.1 v.2 i j) u := by
    filter_upwards [hbox, hLall] with u hu hLu i j
    exact ⟨hLu i j, hWat i j u (Set.mem_prod.mp hu).1 (Set.mem_prod.mp hu).2⟩
  obtain ⟨r₁, hr₁, hR₁⟩ := Metric.eventually_nhds_iff_ball.mp hanAll
  obtain ⟨r₂, hr₂, hR₂⟩ := Metric.eventually_nhds_iff_ball.mp hjetAll
  refine ⟨min r₁ r₂, lt_min hr₁ hr₂, fun i j => ⟨?_, ?_⟩,
    fun x hx i j => hR₂ x (ball_subset_ball (min_le_right _ _) hx) i j⟩
  · intro u hu
    rw [ball_prod_same] at hu
    exact (hR₁ u (ball_subset_ball (min_le_left _ _) hu) i j).1
  · intro u hu
    rw [ball_prod_same] at hu
    exact (hR₁ u (ball_subset_ball (min_le_left _ _) hu) i j).2

end TMMetricComparison

section TZTheorem63Slices

/-!
# Block TZ: the contents of Theorem 6.3 as one statement (`hSlices` for all 14 components)

On the successor definition v009. Only interface modules (definitions) are imported; the group
theorems enter as propositions.

* `tz_launchStoredSlices_of_groups`: from the group propositions (groups 1–4 and the six group-5
  propositions), the slice statement `hSlices` of `finishLaunchChosenNormalization` for every
  stored component. The case split is `cases` on `StoredRayComponent` with all 14 constructors
  listed (no wildcard).
* `tz_launchStoredSlices`: the same from the statements of the group proofs (each one is the
  conclusion of a checked theorem, with its registered cards as arguments), the metric interface,
  the material comparison, the ray statement and the slope statement.
* `tz_launchNormalizedJetComparison`: the successor comparison `LaunchNormalizedJetComparison P`
  (the third premise of `T_2_4_line223_launch_assembly`), when the metric comparison and the
  optical premise are supplied from its hypotheses.

The shape of `opticalOf` is that of `tz_opticalGroupSlices_rays` (block TZ v013, from block TP4
v026), whose premise is `native := tzTP4Heavy`.

Residual premises (not consequences of the predicates in these checks): the metric comparison
`TZMetricComparison` (for every `N` and `p` of the comparison base) and the optical premise
`native` (at every core point of every chart overlap).
-/
open FixedTangent PlaneWaves CoordinateFields Amplitude Filter Metric
open scoped Topology

/-- The slope of the Cauchy state as the group-5 proposition, from the slope statement. -/
theorem S_6_3_launch_normalized_jet_comparison_v1.tz_cauchySlopeGroupSlices (slopeStmt : TZCauchySlopeStatement)
    (joint : LaunchJointFiniteMetricFromItsStorage) (moserG : LaunchMoserGroupSlices)
    (graphG : LaunchGraphDensityGroupSlices) : TZCauchySlopeGroupSlices := by
  intro k P a E F W B J present hF hW hB hJ N p hp metric i x hx
  obtain ⟨hM, -⟩ := moserG P a E F W B J present hF hW hB hJ N p hp
  obtain ⟨-, -, hGraph, hEval, hDens⟩ := graphG P a E F W B J present hF hW hB hJ N p hp
  exact slopeStmt present joint hF hW hB N p hp (fun i' j' x' hx' => hM i' false j' x' hx')
    hGraph hEval hDens metric i x hx

/-- `hSlices` for all 14 stored components from the group propositions. -/
theorem S_6_3_launch_normalized_jet_comparison_v1.tz_launchStoredSlices_of_groups (native : TZNativePremise)
    (moserG : LaunchMoserGroupSlices) (contactG : LaunchContactGroupSlices)
    (graphG : LaunchGraphDensityGroupSlices) (hitG : TZHitGroupSlices)
    (valueG : TZCauchyValueGroupSlices) (slopeG : TZCauchySlopeGroupSlices)
    (timeG : TZHitTimeGroupSlices) (opticalG : TZOpticalGroupSlices native)
    (affineG : TZAffineGroupSlices native)
    {k : ℕ} {P : GenerationPresentation} {a : GenerationInput k}
    {E : Sec5ExecutionTranscript k} {F : FiniteGenerationNormalization k}
    {W : CartanGenerationWitness k} {B : AnalyticGenerationNormalization k}
    {J : CartanMetricJets k}
    (present : IsGenerationPresentation P) (hF : IsLaunchFiniteSourceNormalization P a E F)
    (hW : IsCartanGenerationWitness P a W) (hB : IsLaunchAnalyticNormalization P a W B)
    (hJ : IsCartanMetricJets a W J)
    (metric : ∀ N p, p ∈ storedJetComparisonBase F B → TZMetricComparison P a E F W N p)
    (hNative : ∀ N p, p ∈ storedJetComparisonBase F B → ∀ (i j : K5Chart) (x : P9Pt),
      CompactModelSkyOverlap i j x → native k P a E F W B N p i x) :
    ∀ N p, p ∈ storedJetComparisonBase F B → ∀ s x, x ∈ StoredSkyCore s →
      F.X N p s =ᶠ[𝓝 x] fun y => jetTrunc N (fun ε => B.Y p ε s y) := by
  intro N p hp s
  have hm := moserG P a E F W B J present hF hW hB hJ N p hp
  have hc := contactG P a E F W B J present hF hW hB hJ N p hp
  have hd := graphG P a E F W B J present hF hW hB hJ N p hp
  have hmet := metric N p hp
  have hnat := hNative N p hp
  cases s with
  | moser i inv j => exact hm.1 i inv j
  | moserMultiplier i inv => exact hm.2 i inv
  | contact i j q => exact hc.1 i j q
  | multiplier i j inv => exact hc.2 i j inv
  | graph i => exact hd.2.2.1 i
  | graphBeforeEvaluation i => exact hd.1 i
  | graphDirectionInverse i q => exact hd.2.1 i q
  | evaluation inv q => exact hd.2.2.2.1 inv q
  | density inv => exact hd.2.2.2.2 inv
  | cauchy i q =>
    match q with
    | ⟨0, _⟩ => exact valueG P a E F W B J present hF hW hB hJ N p hp i
    | ⟨1, _⟩ => exact slopeG P a E F W B J present hF hW hB hJ N p hp hmet i
    | ⟨_ + 2, hq⟩ => exact absurd hq (by omega)
  | hit i j q => exact hitG P a E F W B J present hF hW hB hJ N p hp i j q
  | hitTime i j => exact timeG P a E F W B J present hF hW hB hJ N p hp hmet i j
  | optical i j inv m n =>
    exact opticalG P a E F W B J present hF hW hB hJ N p hp hmet hnat i j inv m n
  | affine i j q => exact affineG P a E F W B J present hF hW hB hJ N p hp hmet hnat i j q

/-- `hSlices` for all 14 stored components from the statements of the group proofs. Each
hypothesis `group…`/`…Of` is the conclusion of a checked theorem once its registered cards are
supplied (see the notes of block TZ). -/
theorem S_6_3_launch_normalized_jet_comparison_v1.tz_launchStoredSlices (native : TZNativePremise)
    (joint : LaunchJointFiniteMetricFromItsStorage)
    (material : MaterialPositionFromSelectedMetric)
    (rayStmt : TVRayJetSlicesStatement) (slopeStmt : TZCauchySlopeStatement)
    (group1 : LaunchJointFiniteMetricFromItsStorage → LaunchMoserGroupSlices)
    (group2 : LaunchJointFiniteMetricFromItsStorage → MaterialPositionFromSelectedMetric →
      LaunchMoserGroupSlices → LaunchContactGroupSlices)
    (group3 : MaterialPositionFromSelectedMetric → LaunchMoserGroupSlices →
      LaunchJointFiniteMetricFromItsStorage → LaunchPreEvaluationGroupSlices)
    (group34 : LaunchJointFiniteMetricFromItsStorage → LaunchPreEvaluationGroupSlices →
      LaunchGraphDensityGroupSlices)
    (hitOf : LaunchContactGroupSlices → TZHitGroupSlices)
    (valueOf : LaunchMoserGroupSlices → LaunchGraphDensityGroupSlices → TZCauchyValueGroupSlices)
    (timeOf : TVRayJetSlicesStatement → LaunchJointFiniteMetricFromItsStorage →
      LaunchMoserGroupSlices → LaunchContactGroupSlices → LaunchGraphDensityGroupSlices →
      TZHitTimeGroupSlices)
    (opticalOf : TVRayJetSlicesStatement → LaunchJointFiniteMetricFromItsStorage →
      LaunchMoserGroupSlices → LaunchContactGroupSlices → LaunchGraphDensityGroupSlices →
      TZHitTimeGroupSlices → TZOpticalGroupSlices native)
    (affineOf : LaunchContactGroupSlices → TZCauchyValueGroupSlices →
      TZOpticalGroupSlices native → TZAffineGroupSlices native)
    {k : ℕ} {P : GenerationPresentation} {a : GenerationInput k}
    {E : Sec5ExecutionTranscript k} {F : FiniteGenerationNormalization k}
    {W : CartanGenerationWitness k} {B : AnalyticGenerationNormalization k}
    {J : CartanMetricJets k}
    (present : IsGenerationPresentation P) (hF : IsLaunchFiniteSourceNormalization P a E F)
    (hW : IsCartanGenerationWitness P a W) (hB : IsLaunchAnalyticNormalization P a W B)
    (hJ : IsCartanMetricJets a W J)
    (metric : ∀ N p, p ∈ storedJetComparisonBase F B → TZMetricComparison P a E F W N p)
    (hNative : ∀ N p, p ∈ storedJetComparisonBase F B → ∀ (i j : K5Chart) (x : P9Pt),
      CompactModelSkyOverlap i j x → native k P a E F W B N p i x) :
    ∀ N p, p ∈ storedJetComparisonBase F B → ∀ s x, x ∈ StoredSkyCore s →
      F.X N p s =ᶠ[𝓝 x] fun y => jetTrunc N (fun ε => B.Y p ε s y) := by
  have m : LaunchMoserGroupSlices := group1 joint
  have c : LaunchContactGroupSlices := group2 joint material m
  have g : LaunchGraphDensityGroupSlices := group34 joint (group3 material m joint)
  have v : TZCauchyValueGroupSlices := valueOf m g
  have t : TZHitTimeGroupSlices := timeOf rayStmt joint m c g
  have o : TZOpticalGroupSlices native := opticalOf rayStmt joint m c g t
  exact tz_launchStoredSlices_of_groups native m c g (hitOf c) v
    (tz_cauchySlopeGroupSlices slopeStmt joint m g) t o (affineOf c v o)
    present hF hW hB hJ metric hNative

/-- The successor comparison `LaunchNormalizedJetComparison P` (Theorem 6.3; the third premise
of `T_2_4_line223_launch_assembly`), when the metric comparison and the optical premise are
supplied from its hypotheses (`metricOf`, `nativeOf`). -/
theorem S_6_3_launch_normalized_jet_comparison_v1.tz_launchNormalizedJetComparison (native : TZNativePremise)
    (joint : LaunchJointFiniteMetricFromItsStorage)
    (material : MaterialPositionFromSelectedMetric)
    (rayStmt : TVRayJetSlicesStatement) (slopeStmt : TZCauchySlopeStatement)
    (group1 : LaunchJointFiniteMetricFromItsStorage → LaunchMoserGroupSlices)
    (group2 : LaunchJointFiniteMetricFromItsStorage → MaterialPositionFromSelectedMetric →
      LaunchMoserGroupSlices → LaunchContactGroupSlices)
    (group3 : MaterialPositionFromSelectedMetric → LaunchMoserGroupSlices →
      LaunchJointFiniteMetricFromItsStorage → LaunchPreEvaluationGroupSlices)
    (group34 : LaunchJointFiniteMetricFromItsStorage → LaunchPreEvaluationGroupSlices →
      LaunchGraphDensityGroupSlices)
    (hitOf : LaunchContactGroupSlices → TZHitGroupSlices)
    (valueOf : LaunchMoserGroupSlices → LaunchGraphDensityGroupSlices → TZCauchyValueGroupSlices)
    (timeOf : TVRayJetSlicesStatement → LaunchJointFiniteMetricFromItsStorage →
      LaunchMoserGroupSlices → LaunchContactGroupSlices → LaunchGraphDensityGroupSlices →
      TZHitTimeGroupSlices)
    (opticalOf : TVRayJetSlicesStatement → LaunchJointFiniteMetricFromItsStorage →
      LaunchMoserGroupSlices → LaunchContactGroupSlices → LaunchGraphDensityGroupSlices →
      TZHitTimeGroupSlices → TZOpticalGroupSlices native)
    (affineOf : LaunchContactGroupSlices → TZCauchyValueGroupSlices →
      TZOpticalGroupSlices native → TZAffineGroupSlices native)
    (metricOf : ∀ {k : ℕ} (P : GenerationPresentation) (a : GenerationInput k)
      (E : Sec5ExecutionTranscript k) (W : CartanGenerationWitness k)
      (F : FiniteGenerationNormalization k) (B : AnalyticGenerationNormalization k)
      (J : CartanMetricJets k),
      IsGenerationPresentation P → HasSec5ExecutionTranscript P a E →
      IsCartanGenerationWitness P a W → IsLaunchFiniteSourceNormalization P a E F →
      IsLaunchAnalyticNormalization P a W B → IsCartanMetricJets a W J →
      (∀ N p, p ∈ storedJetComparisonBase F B → ∀ i j d,
        MvPowerSeries.coeff d (F.formalMetric N p i j) = MvPowerSeries.coeff d (J N p i j)) →
      ∀ N p, p ∈ storedJetComparisonBase F B → TZMetricComparison P a E F W N p)
    (nativeOf : ∀ {k : ℕ} (P : GenerationPresentation) (a : GenerationInput k)
      (E : Sec5ExecutionTranscript k) (W : CartanGenerationWitness k)
      (F : FiniteGenerationNormalization k) (B : AnalyticGenerationNormalization k)
      (J : CartanMetricJets k),
      IsGenerationPresentation P → HasSec5ExecutionTranscript P a E →
      IsCartanGenerationWitness P a W → IsLaunchFiniteSourceNormalization P a E F →
      IsLaunchAnalyticNormalization P a W B → IsCartanMetricJets a W J →
      (∀ N p, p ∈ storedJetComparisonBase F B → ∀ i j d,
        MvPowerSeries.coeff d (F.formalMetric N p i j) = MvPowerSeries.coeff d (J N p i j)) →
      ∀ N p, p ∈ storedJetComparisonBase F B → ∀ (i j : K5Chart) (x : P9Pt),
        CompactModelSkyOverlap i j x → native k P a E F W B N p i x)
    (P : GenerationPresentation) (present : IsGenerationPresentation P) :
    LaunchNormalizedJetComparison P := by
  intro k a E W F B J hE hW hF hB hJ hCoeff
  exact tz_launchStoredSlices native joint material rayStmt slopeStmt group1 group2 group3 group34
    hitOf valueOf timeOf opticalOf affineOf present hF hW hB hJ
    (metricOf P a E W F B J present hE hW hF hB hJ hCoeff)
    (nativeOf P a E W F B J present hE hW hF hB hJ hCoeff)

/-- `LaunchNormalizedJetComparison P` with the trivial optical premise: the optical matrices take
no residual hypothesis once the side inputs are derived (`tz_opticalGroupSlices_full`, block TZ
v016, with `tz_heavyStatement`, v015). The only residual premise is the metric comparison. -/
theorem S_6_3_launch_normalized_jet_comparison_v1.tz_launchNormalizedJetComparison_metric
    (joint : LaunchJointFiniteMetricFromItsStorage)
    (material : MaterialPositionFromSelectedMetric)
    (rayStmt : TVRayJetSlicesStatement) (slopeStmt : TZCauchySlopeStatement)
    (group1 : LaunchJointFiniteMetricFromItsStorage → LaunchMoserGroupSlices)
    (group2 : LaunchJointFiniteMetricFromItsStorage → MaterialPositionFromSelectedMetric →
      LaunchMoserGroupSlices → LaunchContactGroupSlices)
    (group3 : MaterialPositionFromSelectedMetric → LaunchMoserGroupSlices →
      LaunchJointFiniteMetricFromItsStorage → LaunchPreEvaluationGroupSlices)
    (group34 : LaunchJointFiniteMetricFromItsStorage → LaunchPreEvaluationGroupSlices →
      LaunchGraphDensityGroupSlices)
    (hitOf : LaunchContactGroupSlices → TZHitGroupSlices)
    (valueOf : LaunchMoserGroupSlices → LaunchGraphDensityGroupSlices → TZCauchyValueGroupSlices)
    (timeOf : TVRayJetSlicesStatement → LaunchJointFiniteMetricFromItsStorage →
      LaunchMoserGroupSlices → LaunchContactGroupSlices → LaunchGraphDensityGroupSlices →
      TZHitTimeGroupSlices)
    (opticalOf : TVRayJetSlicesStatement → LaunchJointFiniteMetricFromItsStorage →
      LaunchMoserGroupSlices → LaunchContactGroupSlices → LaunchGraphDensityGroupSlices →
      TZHitTimeGroupSlices → TZOpticalGroupSlices (fun _ _ _ _ _ _ _ _ _ _ _ => True))
    (affineOf : LaunchContactGroupSlices → TZCauchyValueGroupSlices →
      TZOpticalGroupSlices (fun _ _ _ _ _ _ _ _ _ _ _ => True) →
      TZAffineGroupSlices (fun _ _ _ _ _ _ _ _ _ _ _ => True))
    (metricOf : ∀ {k : ℕ} (P : GenerationPresentation) (a : GenerationInput k)
      (E : Sec5ExecutionTranscript k) (W : CartanGenerationWitness k)
      (F : FiniteGenerationNormalization k) (B : AnalyticGenerationNormalization k)
      (J : CartanMetricJets k),
      IsGenerationPresentation P → HasSec5ExecutionTranscript P a E →
      IsCartanGenerationWitness P a W → IsLaunchFiniteSourceNormalization P a E F →
      IsLaunchAnalyticNormalization P a W B → IsCartanMetricJets a W J →
      (∀ N p, p ∈ storedJetComparisonBase F B → ∀ i j d,
        MvPowerSeries.coeff d (F.formalMetric N p i j) = MvPowerSeries.coeff d (J N p i j)) →
      ∀ N p, p ∈ storedJetComparisonBase F B → TZMetricComparison P a E F W N p)
    (P : GenerationPresentation) (present : IsGenerationPresentation P) :
    LaunchNormalizedJetComparison P :=
  tz_launchNormalizedJetComparison (fun _ _ _ _ _ _ _ _ _ _ _ => True) joint material rayStmt
    slopeStmt group1 group2 group3 group34 hitOf valueOf timeOf opticalOf affineOf metricOf
    (by intros; trivial) P present

end TZTheorem63Slices

section TMTheorem63Metric

/-!
# Block TM: the contents of Theorem 6.3 without the metric premise

`tz_launchNormalizedJetComparison_metric` (block TZ, v017) with its last premise `metricOf`
supplied by `tm_metricComparison`. The remaining arguments are the statements of the group
proofs (each checked separately, see the notes of block TZ §5.1); the interfaces enter as
propositions.
-/
theorem S_6_3_launch_normalized_jet_comparison_v1.tm_launchNormalizedJetComparison
    (joint : LaunchJointFiniteMetricFromItsStorage)
    (material : MaterialPositionFromSelectedMetric)
    (rayStmt : TVRayJetSlicesStatement) (slopeStmt : TZCauchySlopeStatement)
    (group1 : LaunchJointFiniteMetricFromItsStorage → LaunchMoserGroupSlices)
    (group2 : LaunchJointFiniteMetricFromItsStorage → MaterialPositionFromSelectedMetric →
      LaunchMoserGroupSlices → LaunchContactGroupSlices)
    (group3 : MaterialPositionFromSelectedMetric → LaunchMoserGroupSlices →
      LaunchJointFiniteMetricFromItsStorage → LaunchPreEvaluationGroupSlices)
    (group34 : LaunchJointFiniteMetricFromItsStorage → LaunchPreEvaluationGroupSlices →
      LaunchGraphDensityGroupSlices)
    (hitOf : LaunchContactGroupSlices → TZHitGroupSlices)
    (valueOf : LaunchMoserGroupSlices → LaunchGraphDensityGroupSlices → TZCauchyValueGroupSlices)
    (timeOf : TVRayJetSlicesStatement → LaunchJointFiniteMetricFromItsStorage →
      LaunchMoserGroupSlices → LaunchContactGroupSlices → LaunchGraphDensityGroupSlices →
      TZHitTimeGroupSlices)
    (opticalOf : TVRayJetSlicesStatement → LaunchJointFiniteMetricFromItsStorage →
      LaunchMoserGroupSlices → LaunchContactGroupSlices → LaunchGraphDensityGroupSlices →
      TZHitTimeGroupSlices → TZOpticalGroupSlices (fun _ _ _ _ _ _ _ _ _ _ _ => True))
    (affineOf : LaunchContactGroupSlices → TZCauchyValueGroupSlices →
      TZOpticalGroupSlices (fun _ _ _ _ _ _ _ _ _ _ _ => True) →
      TZAffineGroupSlices (fun _ _ _ _ _ _ _ _ _ _ _ => True))
    (P : GenerationPresentation) (present : IsGenerationPresentation P) :
    LaunchNormalizedJetComparison P :=
  tz_launchNormalizedJetComparison_metric joint material rayStmt slopeStmt group1 group2 group3
    group34 hitOf valueOf timeOf opticalOf affineOf tm_metricComparison P present

end TMTheorem63Metric

/-- Theorem 6.3 from the thirteen group statements: `tm_launchNormalizedJetComparison` with every
group implication supplied by the corresponding card. -/
theorem S_6_3_launch_normalized_jet_comparison_v1
    (joint : T_6_3_launch_joint_finite_metric_from_storage)
    (material : T_6_3_launch_material_position)
    (rayStmt : T_6_3_launch_ray_jet_slices)
    (slopeStmt : T_6_3_launch_cauchy_slope)
    (moser : T_6_3_launch_moser_group)
    (contact : T_6_3_launch_contact_group)
    (preEvaluation : T_6_3_launch_pre_evaluation_group)
    (graphDensity : T_6_3_launch_graph_density_group)
    (hit : T_6_3_launch_hit_group)
    (value : T_6_3_launch_cauchy_value_group)
    (time : T_6_3_launch_hit_time_group)
    (optical : T_6_3_launch_optical_group)
    (affine : T_6_3_launch_affine_group) :
    T_6_3_launch_normalized_jet_comparison := by
  unfold T_6_3_launch_normalized_jet_comparison
  exact S_6_3_launch_normalized_jet_comparison_v1.tm_launchNormalizedJetComparison joint material rayStmt slopeStmt
    (fun _ => moser) (fun _ _ _ => contact) (fun _ _ _ => preEvaluation) (fun _ _ => graphDensity)
    (fun _ => hit) (fun _ _ => value) (fun _ _ _ _ _ => time) (fun _ _ _ _ _ _ => optical)
    (fun _ _ _ => affine)

end ProjectiveTwistorEinsteinGerms.Cards
