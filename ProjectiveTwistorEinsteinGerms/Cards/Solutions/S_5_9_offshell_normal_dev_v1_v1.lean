module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_9_offshell_normal_dev_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_9_offshell_metric_sqrt_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_family_geodesic_flow
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_geodesic_unique
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_ft14_step_jet_calculus_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_2_compact_parameter_inverse
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_2_transcript_readout_formal_metric
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_amp_coeff_spatial_taylor_slice
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_pullback_metric_jets
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_spatial_taylor_slice_at_analytic
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_amp_coeff_spatial_deriv
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_multivariate_comp_congruent
public import ProjectiveTwistorEinsteinGerms.Analysis.ActualGeodesicNormality
public import ProjectiveTwistorEinsteinGerms.Analysis.ActualRicciCoordinateNaturality
public import ProjectiveTwistorEinsteinGerms.Analysis.ActualLCTransformation
public import ProjectiveTwistorEinsteinGerms.Analysis.ActualGeodesicAcceleration
public import ProjectiveTwistorEinsteinGerms.Analysis.AnalyticMatrixInverse
public import ProjectiveTwistorEinsteinGerms.Curvature.GenericAnalyticGeodesic
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Topology.MetricSpace.Thickening

/-!
# Solution card `S_5_9_offshell_normal_dev_v1_v1`

Proves `T_5_9_offshell_normal_dev_v1` (Block I-B Card B1): family-uniform off-shell exact-marked
radial-geodesic-normal development `g_off`, `fromNormal`, `toNormal`, `rawGeodesic`, and
`formalMetric` (`IsFiniteGenerationMetric N`) without Cartan witness `W` or nonlinear Einstein
solvers.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Set Filter
open ActualNonlinearMetricPullback (jacobian pullback)
open ActualMetricCovariantSlotCommutator (ordinaryMetricInverse)
open scoped Topology BigOperators Matrix

private theorem b1_continuousAt_sum {α β ι : Type*} [TopologicalSpace α]
    [AddCommMonoid β] [TopologicalSpace β] [ContinuousAdd β]
    {s : Finset ι} {f : ι → α → β} {a : α}
    (hf : ∀ i ∈ s, ContinuousAt (f i) a) :
    ContinuousAt (fun x => ∑ i ∈ s, f i x) a := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousAt_const
  | insert i t hi ih =>
      simp_rw [Finset.sum_insert hi]
      exact (hf i (Finset.mem_insert_self i t)).add
        (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

private theorem b1_const_on_complex_ball {r : ℝ} {φ : ℂ → ℂ} (hr : 0 < r)
    (hd : ∀ t ∈ ball (0 : ℂ) r, HasDerivAt φ 0 t)
    {t : ℂ} (ht : t ∈ ball (0 : ℂ) r) : φ t = φ 0 := by
  apply (convex_ball (0 : ℂ) r).is_const_of_fderivWithin_eq_zero (𝕜 := ℝ)
  · exact fun u hu => ((hd u hu).hasFDerivAt.restrictScalars ℝ).differentiableAt.differentiableWithinAt
  · intro u hu
    rw [fderivWithin_of_isOpen isOpen_ball hu, ((hd u hu).hasFDerivAt.restrictScalars ℝ).fderiv]
    ext v
    simp
  · exact ht
  · exact mem_ball_self hr

private theorem b1_christoffelAction_smul (g : MetricField) (y u : Point) (c : ℂ) :
    christoffelAction g y (c • u) (c • u) = (c * c) • christoffelAction g y u u := by
  funext m
  change (∑ a : Index, ∑ b : Index,
    connection g (ordinaryMetricInverse g) y a b m * (c * u a) * (c * u b)) =
    (c * c) * (∑ a : Index, ∑ b : Index,
      connection g (ordinaryMetricInverse g) y a b m * u a * u b)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  ring

private theorem b1_hasDerivAt_pi {f : ℂ → Point} {f' : Point} {t : ℂ}
    (h : ∀ m : Index, HasDerivAt (fun s => f s m) (f' m) t) :
    HasDerivAt f f' t := by
  rw [hasDerivAt_iff_hasFDerivAt]
  have hpi : HasFDerivAt f
      (ContinuousLinearMap.pi fun m => ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (f' m)) t :=
    hasFDerivAt_pi.mpr fun m => (h m).hasFDerivAt
  convert hpi using 1
  apply ContinuousLinearMap.ext
  intro s
  funext m
  simp

private theorem b1_hasDerivAt_proj {f : ℂ → Point} {f' : Point} {t : ℂ}
    (h : HasDerivAt f f' t) (m : Index) :
    HasDerivAt (fun s => f s m) (f' m) t := by
  simpa only [Function.comp_def, ContinuousLinearMap.proj_apply] using
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Index => ℂ) m).hasFDerivAt.comp_hasDerivAt t h

private theorem b1_deriv_comp_mul_const {f : ℂ → Point} {c t : ℂ}
    (hf : DifferentiableAt ℂ f (c * t)) :
    HasDerivAt (fun s : ℂ => f (c * s)) (c • deriv f (c * t)) t := by
  apply b1_hasDerivAt_pi
  intro m
  have h1 : HasDerivAt (fun u : ℂ => f u m) (deriv f (c * t) m) (c * t) :=
    b1_hasDerivAt_proj hf.hasDerivAt m
  have h2 : HasDerivAt (fun s : ℂ => c * s) c t := by
    simpa only [mul_one] using (hasDerivAt_id' t).const_mul c
  have h3 := h1.comp t h2
  simpa only [Function.comp_def, Pi.smul_apply, smul_eq_mul, mul_comm] using h3

private theorem b1_connection_congr_nhds {g₁ g₂ : MetricField} {x : Point}
    (h : g₁ =ᶠ[𝓝 x] g₂) (a b m : Index) :
    connection g₁ (ordinaryMetricInverse g₁) x a b m =
      connection g₂ (ordinaryMetricInverse g₂) x a b m := by
  have hx : g₁ x = g₂ x := h.self_of_nhds
  have hinv : ordinaryMetricInverse g₁ x = ordinaryMetricInverse g₂ x := by
    unfold ordinaryMetricInverse; rw [hx]
  have hmf : metricFirst g₁ x = metricFirst g₂ x := by
    funext i p q
    have ht : Tendsto (shift x i) (𝓝 (0 : ℂ)) (𝓝 x) := by
      simpa only [shift_zero] using (continuous_shift x i).continuousAt (x := (0 : ℂ)).tendsto
    have hev : (fun t : ℂ => g₁ (shift x i t) p q) =ᶠ[𝓝 (0 : ℂ)]
        (fun t : ℂ => g₂ (shift x i t) p q) :=
      (ht.eventually h).mono fun _ hy => congrArg (fun M : Matrix Index Index ℂ => M p q) hy
    exact hev.deriv_eq
  unfold connection
  rw [hinv, hmf]

private theorem b1_rescaled_geodesic_flow {g : MetricField} {R T₀ lam : ℝ}
    {γ₀ : Point → Point → ℂ → Point}
    (hlam : 0 < lam) (h2lam : 2 * lam ≤ T₀)
    (hgeo : IsGeodesicFlowOn g R 1 T₀ γ₀) :
    let γ : Point → Point → ℂ → Point :=
      fun x v t => γ₀ x (((lam⁻¹ : ℝ) : ℂ) • v) (((lam : ℝ) : ℂ) * t)
    IsGeodesicFlowOn g R lam 2 γ := by
  let c : ℂ := ((lam : ℝ) : ℂ)
  let ci : ℂ := ((lam⁻¹ : ℝ) : ℂ)
  have hci : c * ci = 1 := by
    dsimp only [c, ci]
    exact_mod_cast mul_inv_cancel₀ hlam.ne'
  have hopen₀ : IsOpen (flowDom R 1 T₀) :=
    (isOpen_lt continuous_fst.norm continuous_const).inter
      ((isOpen_lt (continuous_fst.comp continuous_snd).norm continuous_const).inter
        (isOpen_lt (continuous_snd.comp continuous_snd).norm continuous_const))
  have hmap : MapsTo (fun q : Point × Point × ℂ => (q.1, ci • q.2.1, c * q.2.2))
      (flowDom R lam 2) (flowDom R 1 T₀) := by
    rintro ⟨x, v, t⟩ ⟨hx, hv, ht⟩
    refine ⟨hx, ?_, ?_⟩
    · rw [norm_smul]
      have hcn : ‖ci‖ = lam⁻¹ := by
        dsimp only [ci]
        rw [Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hlam.le)]
      rw [hcn]
      calc lam⁻¹ * ‖v‖ < lam⁻¹ * lam := mul_lt_mul_of_pos_left hv (inv_pos.mpr hlam)
        _ = 1 := inv_mul_cancel₀ hlam.ne'
    · rw [norm_mul]
      have hcn : ‖c‖ = lam := by
        dsimp only [c]
        rw [Complex.norm_real, Real.norm_of_nonneg hlam.le]
      rw [hcn]
      calc lam * ‖t‖ < lam * 2 := mul_lt_mul_of_pos_left ht hlam
        _ = 2 * lam := by ring
        _ ≤ T₀ := h2lam
  refine ⟨?_, ?_⟩
  · have hscale : DifferentiableOn ℂ (fun q : Point × Point × ℂ => (q.1, ci • q.2.1, c * q.2.2))
        (flowDom R lam 2) :=
      (differentiable_fst.prodMk
        (((differentiable_fst.comp differentiable_snd).const_smul ci).prodMk
          ((differentiable_snd.comp differentiable_snd).const_mul c))).differentiableOn
    exact hgeo.1.comp hscale hmap
  · intro x v hx hv
    have hv' : ‖ci • v‖ < 1 := (hmap (x := (x, v, 0)) ⟨hx, hv, by norm_num⟩).2.1
    obtain ⟨h0, h'0, hode⟩ := hgeo.2 x (ci • v) hx hv'
    have hdiff₀ : ∀ t : ℂ, ‖t‖ < 2 → DifferentiableAt ℂ (γ₀ x (ci • v)) (c * t) := by
      intro t ht
      have hmem : (x, ci • v, c * t) ∈ flowDom R 1 T₀ := hmap (x := (x, v, t)) ⟨hx, hv, ht⟩
      have hd : DifferentiableAt ℂ (fun q : Point × Point × ℂ => γ₀ q.1 q.2.1 q.2.2)
          (x, ci • v, c * t) := (hgeo.1 _ hmem).differentiableAt (hopen₀.mem_nhds hmem)
      exact DifferentiableAt.comp (f := fun u : ℂ => (x, ci • v, u))
        (g := fun q : Point × Point × ℂ => γ₀ q.1 q.2.1 q.2.2) (c * t) hd
        ((differentiableAt_const x).prodMk ((differentiableAt_const (ci • v)).prodMk differentiableAt_id))
    have hderivEq : ∀ t : ℂ, ‖t‖ < 2 →
        deriv (fun s => γ₀ x (ci • v) (c * s)) t = c • deriv (γ₀ x (ci • v)) (c * t) := fun t ht =>
      (b1_deriv_comp_mul_const (hdiff₀ t ht)).deriv
    refine ⟨by simpa only [mul_zero] using h0, ?_, ?_⟩
    · rw [hderivEq 0 (by norm_num), mul_zero, h'0, smul_smul, hci, one_smul]
    · intro t ht
      have hct : ‖c * t‖ < T₀ := (hmap (x := (x, v, t)) ⟨hx, hv, ht⟩).2.2
      have hode1 := hode (c * t) hct
      have hev : deriv (fun s => γ₀ x (ci • v) (c * s)) =ᶠ[𝓝 t]
          fun s => c • deriv (γ₀ x (ci • v)) (c * s) := by
        filter_upwards [isOpen_ball.mem_nhds (show t ∈ ball (0 : ℂ) 2 by simpa [mem_ball] using ht)] with s hs
        exact hderivEq s (by simpa [mem_ball] using hs)
      have hd2 : HasDerivAt (fun s => c • deriv (γ₀ x (ci • v)) (c * s))
          ((c * c) • (-christoffelAction g (γ₀ x (ci • v) (c * t))
            (deriv (γ₀ x (ci • v)) (c * t)) (deriv (γ₀ x (ci • v)) (c * t)))) t := by
        apply b1_hasDerivAt_pi
        intro m
        have h1 : HasDerivAt (fun u : ℂ => deriv (γ₀ x (ci • v)) u m)
            ((-christoffelAction g (γ₀ x (ci • v) (c * t))
              (deriv (γ₀ x (ci • v)) (c * t)) (deriv (γ₀ x (ci • v)) (c * t))) m) (c * t) :=
          b1_hasDerivAt_proj hode1 m
        have h2 : HasDerivAt (fun s : ℂ => c * s) c t := by
          simpa only [mul_one] using (hasDerivAt_id' t).const_mul c
        have h3 := (h1.comp t h2).const_mul c
        simpa only [Function.comp_def, Pi.smul_apply, smul_eq_mul, mul_assoc, mul_comm, mul_left_comm] using h3
      have hacc : (c * c) • (-christoffelAction g (γ₀ x (ci • v) (c * t))
            (deriv (γ₀ x (ci • v)) (c * t)) (deriv (γ₀ x (ci • v)) (c * t))) =
          -christoffelAction g (γ₀ x (ci • v) (c * t))
            (deriv (fun s => γ₀ x (ci • v) (c * s)) t)
            (deriv (fun s => γ₀ x (ci • v) (c * s)) t) := by
        rw [hderivEq t ht, b1_christoffelAction_smul, smul_neg]
      rw [hacc] at hd2
      exact hd2.congr_of_eventuallyEq hev

private theorem b1_exp_properties
    (hGeoU : T_4_2_geodesic_unique)
    {g : MetricField} {r_lin R_0 lam : ℝ} {γ : Point → Point → ℂ → Point}
    (hR0 : 0 < R_0) (hlam : 0 < lam)
    (hg : ∀ y : Point, ‖y‖ < r_lin → (∀ a b, AnalyticAt ℂ (fun x => g x a b) y) ∧
      (∀ a b, g y a b = g y b a) ∧ (g y).det ≠ 0)
    (hgeo : IsGeodesicFlowOn g R_0 lam 2 γ)
    (hstay : ∀ (x k : Point) (t : ℂ), ‖x‖ < R_0 → ‖k‖ < lam → ‖t‖ < 2 → ‖γ x k t‖ < r_lin)
    (hχA : AnalyticOnNhd ℂ (fun x => γ 0 x 1) (ball (0 : Point) lam)) :
    let χ : Point → Point := fun x => γ 0 x 1
    χ 0 = 0 ∧
    HasFDerivAt χ (ContinuousLinearMap.id ℂ Point) 0 ∧
    (∀ x : Point, ‖x‖ < lam / 2 → ∀ s : ℂ, ‖s‖ < 3 / 2 → χ (s • x) = γ 0 x s) ∧
    (∀ x : Point, ‖x‖ < lam / 2 → (pullback χ g x).det ≠ 0 →
      ∀ m : Index, (∑ a : Index, ∑ b : Index,
        connection (pullback χ g) (ordinaryMetricInverse (pullback χ g)) x a b m * x a * x b) = 0) := by
  let χ : Point → Point := fun x => γ 0 x 1
  have hopen : IsOpen (flowDom R_0 lam 2) :=
    (isOpen_lt continuous_fst.norm continuous_const).inter
      ((isOpen_lt (continuous_fst.comp continuous_snd).norm continuous_const).inter
        (isOpen_lt (continuous_snd.comp continuous_snd).norm continuous_const))
  have hγdiff (v : Point) (hv : ‖v‖ < lam) : DifferentiableOn ℂ (γ 0 v) (ball (0 : ℂ) 2) := by
    intro t ht
    have htn : ‖t‖ < 2 := by simpa only [mem_ball, dist_zero_right] using ht
    have hmem : ((0 : Point), v, t) ∈ flowDom R_0 lam 2 := ⟨by simpa using hR0, hv, htn⟩
    have hd : DifferentiableAt ℂ (fun q : Point × Point × ℂ => γ q.1 q.2.1 q.2.2) (0, v, t) :=
      (hgeo.1 _ hmem).differentiableAt (hopen.mem_nhds hmem)
    exact (DifferentiableAt.comp (f := fun u : ℂ => ((0 : Point), v, u))
      (g := fun q : Point × Point × ℂ => γ q.1 q.2.1 q.2.2) t hd
      ((differentiableAt_const _).prodMk ((differentiableAt_const _).prodMk differentiableAt_id))).differentiableWithinAt
  have hγ00 : χ 0 = 0 := by
    have h00 := hgeo.2 0 0 (by simpa using hR0) (by simpa using hlam)
    have hconst : ∀ t ∈ ball (0 : ℂ) 2, ‖(0 : Point)‖ < r_lin ∧
        HasDerivAt (deriv (fun _ : ℂ => (0 : Point)))
          (-christoffelAction g 0 (deriv (fun _ : ℂ => (0 : Point)) t)
            (deriv (fun _ : ℂ => (0 : Point)) t)) t := by
      intro t _
      have hr : 0 < r_lin := lt_of_le_of_lt (norm_nonneg _)
        (hstay 0 0 0 (by simpa using hR0) (by simpa using hlam) (by norm_num))
      refine ⟨by simpa using hr, ?_⟩
      have hd0 : deriv (fun _ : ℂ => (0 : Point)) = fun _ => 0 := by
        funext u; exact deriv_const u (0 : Point)
      rw [hd0]
      have hacc : -christoffelAction g 0 0 0 = 0 := by
        funext m; simp [christoffelAction]
      rw [hacc]
      exact hasDerivAt_const t (0 : Point)
    have heq := hGeoU g r_lin (ball (0 : ℂ) 2) (γ 0 0) (fun _ => 0) 0
      (fun y hy => ⟨(hg y hy).1, (hg y hy).2.2⟩) isOpen_ball (convex_ball _ _).isPreconnected
      (mem_ball_self (by norm_num)) (hγdiff 0 (by simpa using hlam)) (differentiableOn_const (0 : Point))
      (fun t ht => ⟨hstay 0 0 t (by simpa using hR0) (by simpa using hlam) (by simpa [mem_ball] using ht),
        h00.2.2 t (by simpa [mem_ball] using ht)⟩)
      hconst h00.1 (by rw [h00.2.1, deriv_const])
    exact heq (by simp [mem_ball])
  have hScale : ∀ x : Point, ‖x‖ < lam / 2 → ∀ s : ℂ, ‖s‖ < 3 / 2 → χ (s • x) = γ 0 x s := by
    intro x hx s hs
    have hxl : ‖x‖ < lam := by linarith
    have hsxl : ‖s • x‖ < lam := by
      rw [norm_smul]
      calc ‖s‖ * ‖x‖ ≤ (3 / 2) * ‖x‖ := mul_le_mul_of_nonneg_right hs.le (norm_nonneg _)
        _ < (3 / 2) * (lam / 2) := mul_lt_mul_of_pos_left hx (by norm_num)
        _ < lam := by linarith
    let D : Set ℂ := ball (0 : ℂ) (4 / 3)
    have hst : ∀ t ∈ D, ‖s * t‖ < 2 := by
      intro t ht
      have htn : ‖t‖ < 4 / 3 := by simpa only [D, mem_ball, dist_zero_right] using ht
      rw [norm_mul]
      calc ‖s‖ * ‖t‖ ≤ (3 / 2) * ‖t‖ := mul_le_mul_of_nonneg_right hs.le (norm_nonneg _)
        _ < (3 / 2) * (4 / 3) := mul_lt_mul_of_pos_left htn (by norm_num)
        _ = 2 := by norm_num
    obtain ⟨h10, h1'0, h1ode⟩ := hgeo.2 0 (s • x) (by simpa using hR0) hsxl
    obtain ⟨h20, h2'0, h2ode⟩ := hgeo.2 0 x (by simpa using hR0) hxl
    have hdiff2 : DifferentiableOn ℂ (fun t : ℂ => γ 0 x (s * t)) D := fun t ht =>
      ((hγdiff x hxl (s * t) (by simpa [mem_ball] using hst t ht)).differentiableAt
        (isOpen_ball.mem_nhds (by simpa [mem_ball] using hst t ht))).comp t
        (differentiableAt_id.const_mul s) |>.differentiableWithinAt
    have hderiv2 : ∀ t ∈ D, deriv (fun u : ℂ => γ 0 x (s * u)) t = s • deriv (γ 0 x) (s * t) := by
      intro t ht
      have hd : DifferentiableAt ℂ (γ 0 x) (s * t) :=
        (hγdiff x hxl (s * t) (by simpa [mem_ball] using hst t ht)).differentiableAt
          (isOpen_ball.mem_nhds (by simpa [mem_ball] using hst t ht))
      exact (b1_deriv_comp_mul_const hd).deriv
    have hode2 : ∀ t ∈ D, ‖γ 0 x (s * t)‖ < r_lin ∧
        HasDerivAt (deriv (fun u : ℂ => γ 0 x (s * u)))
          (-christoffelAction g (γ 0 x (s * t))
            (deriv (fun u : ℂ => γ 0 x (s * u)) t) (deriv (fun u : ℂ => γ 0 x (s * u)) t)) t := by
      intro t ht
      refine ⟨hstay 0 x (s * t) (by simpa using hR0) hxl (hst t ht), ?_⟩
      have hev : deriv (fun u : ℂ => γ 0 x (s * u)) =ᶠ[𝓝 t] fun u => s • deriv (γ 0 x) (s * u) := by
        filter_upwards [isOpen_ball.mem_nhds ht] with u hu
        exact hderiv2 u hu
      have hd2 : HasDerivAt (fun u => s • deriv (γ 0 x) (s * u))
          ((s * s) • (-christoffelAction g (γ 0 x (s * t))
            (deriv (γ 0 x) (s * t)) (deriv (γ 0 x) (s * t)))) t := by
        apply b1_hasDerivAt_pi
        intro m
        have ha := b1_hasDerivAt_proj (h2ode (s * t) (hst t ht)) m
        have hm : HasDerivAt (fun u : ℂ => s * u) s t := by
          simpa only [mul_one] using (hasDerivAt_id' t).const_mul s
        have hc := (ha.comp t hm).const_mul s
        simpa only [Function.comp_def, Pi.smul_apply, smul_eq_mul, mul_assoc, mul_comm, mul_left_comm] using hc
      have hacc : (s * s) • (-christoffelAction g (γ 0 x (s * t))
            (deriv (γ 0 x) (s * t)) (deriv (γ 0 x) (s * t))) =
          -christoffelAction g (γ 0 x (s * t))
            (deriv (fun u : ℂ => γ 0 x (s * u)) t) (deriv (fun u : ℂ => γ 0 x (s * u)) t) := by
        rw [hderiv2 t ht, b1_christoffelAction_smul, smul_neg]
      rw [hacc] at hd2
      exact hd2.congr_of_eventuallyEq hev
    have heq := hGeoU g r_lin D (γ 0 (s • x)) (fun t => γ 0 x (s * t)) 0
      (fun y hy => ⟨(hg y hy).1, (hg y hy).2.2⟩) isOpen_ball (convex_ball _ _).isPreconnected
      (mem_ball_self (by norm_num))
      ((hγdiff (s • x) hsxl).mono (ball_subset_ball (by norm_num)))
      hdiff2
      (fun t ht =>
        have htn : ‖t‖ < 2 := (show ‖t‖ < 4 / 3 by simpa [D, mem_ball] using ht).trans (by norm_num)
        ⟨hstay 0 (s • x) t (by simpa using hR0) hsxl htn, h1ode t htn⟩)
      hode2
      (by simp only [mul_zero, h10, h20])
      (by rw [hderiv2 0 (mem_ball_self (by norm_num)), mul_zero, h1'0, h2'0])
    have h1 := heq (show (1 : ℂ) ∈ D by simp [D, mem_ball]; norm_num)
    simpa only [χ, mul_one] using h1
  have hD0 : HasFDerivAt χ (ContinuousLinearMap.id ℂ Point) 0 := by
    have hdiff0 : DifferentiableAt ℂ χ 0 := (hχA 0 (mem_ball_self hlam)).differentiableAt
    have hfderiv : fderiv ℂ χ 0 = ContinuousLinearMap.id ℂ Point := by
      apply ContinuousLinearMap.ext
      intro w
      let r : ℝ := lam / (4 * (‖w‖ + 1))
      have hr : 0 < r := div_pos hlam (by positivity)
      let c : ℂ := (r : ℂ)
      have hc0 : c ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
      have hcw : ‖c • w‖ < lam / 2 := by
        rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hr.le]
        dsimp only [r]
        have hpos : 0 < ‖w‖ + 1 := by positivity
        have h1 : lam / (4 * (‖w‖ + 1)) * ‖w‖ < lam / (4 * (‖w‖ + 1)) * (‖w‖ + 1) :=
          mul_lt_mul_of_pos_left (by linarith) hr
        have h2 : lam / (4 * (‖w‖ + 1)) * (‖w‖ + 1) = lam / 4 := by
          field_simp [hpos.ne']
        linarith
      have hev : (fun s : ℂ => χ (s • (c • w))) =ᶠ[𝓝 (0 : ℂ)] γ 0 (c • w) := by
        filter_upwards [ball_mem_nhds (0 : ℂ) (by norm_num : (0 : ℝ) < 3 / 2)] with s hs
        exact hScale (c • w) hcw s (by simpa [mem_ball] using hs)
      have hd1 : HasDerivAt (fun s : ℂ => χ (s • (c • w))) (fderiv ℂ χ 0 (c • w)) 0 := by
        have h := ActualGeodesicAcceleration.radial_curve_derivative χ (c • w) 0
          (by simpa only [zero_smul] using hdiff0)
        rw [zero_smul] at h
        have hv : (jacobian χ 0).mulVec (c • w) = fderiv ℂ χ 0 (c • w) :=
          LinearMap.toMatrix'_mulVec (fderiv ℂ χ 0).toLinearMap (c • w)
        rwa [hv] at h
      have hd2 : deriv (fun s : ℂ => χ (s • (c • w))) 0 = c • w := by
        rw [hev.deriv_eq]
        exact (hgeo.2 0 (c • w) (by simpa using hR0) (by linarith)).2.1
      have hcw_eq : fderiv ℂ χ 0 (c • w) = c • w := hd1.deriv.symm.trans hd2
      rw [map_smul] at hcw_eq
      exact smul_right_injective Point hc0 hcw_eq
    have h := hdiff0.hasFDerivAt
    rw [hfderiv] at h
    exact h
  refine ⟨hγ00, hD0, hScale, ?_⟩
  intro x hx hdet
  have hxl : ‖x‖ < lam := by linarith
  have hχx : AnalyticAt ℂ χ x := hχA x (by simpa [mem_ball] using hxl)
  have hχx_in : ‖χ x‖ < r_lin := hstay 0 x 1 (by simpa using hR0) hxl (by norm_num)
  have hev : (fun s : ℂ => χ (s • x)) =ᶠ[𝓝 (1 : ℂ)] γ 0 x := by
    filter_upwards [isOpen_ball.mem_nhds (show (1 : ℂ) ∈ ball (0 : ℂ) (3 / 2) by simp [mem_ball]; norm_num)] with s hs
    exact hScale x hx s (by simpa [mem_ball] using hs)
  have hvelEq : (fun s : ℂ => (jacobian χ (s • x)).mulVec x) =ᶠ[𝓝 (1 : ℂ)] deriv (γ 0 x) := by
    have hcont : ContinuousAt (fun s : ℂ => s • x) 1 := continuousAt_id.smul continuousAt_const
    have hnear : ∀ᶠ s : ℂ in 𝓝 1, DifferentiableAt ℂ χ (s • x) := by
      have hmem : (1 : ℂ) • x ∈ ball (0 : Point) lam := by simpa [mem_ball] using hxl
      filter_upwards [hcont (isOpen_ball.mem_nhds hmem)] with s hs
      exact (hχA _ hs).differentiableAt
    filter_upwards [hev.eventually_nhds, hnear] with s hs_eq hs_diff
    rw [← Filter.EventuallyEq.deriv_eq hs_eq]
    exact (ActualGeodesicAcceleration.radial_curve_derivative χ x s hs_diff).deriv.symm
  have hheq : ∀ p : Index, ActualGeodesicAcceleration.hessianAction χ x x p =
      -(∑ q : Index, ∑ r : Index,
        connection g (ordinaryMetricInverse g) (χ x) q r p *
          ((jacobian χ x).mulVec x) q * ((jacobian χ x).mulVec x) r) := by
    intro p
    have hd1 := ActualGeodesicAcceleration.radial_velocity_derivative χ x p hχx
    have hd2 := b1_hasDerivAt_proj ((hgeo.2 0 x (by simpa using hR0) hxl).2.2 1 (by norm_num)) p
    have hd1' : HasDerivAt (fun s : ℂ => deriv (γ 0 x) s p)
        (ActualGeodesicAcceleration.hessianAction χ x x p) 1 :=
      hd1.congr_of_eventuallyEq (hvelEq.mono fun s hs => (congrFun hs p).symm)
    have huniq := hd1'.unique hd2
    have hγ1 : γ 0 x 1 = χ x := rfl
    have hγ'1 : deriv (γ 0 x) 1 = (jacobian χ x).mulVec x := by
      have h := hvelEq.self_of_nhds
      simpa only [one_smul] using h.symm
    rw [hγ1, hγ'1] at huniq
    exact huniq
  refine ActualGeodesicNormality.radial_zero_of_acceleration χ g x hχx (hg (χ x) hχx_in).1 ?_ hdet hheq
  filter_upwards [isOpen_ball.mem_nhds (show χ x ∈ ball (0 : Point) r_lin by simpa [mem_ball] using hχx_in)] with y hy
  exact (hg y (by simpa [mem_ball] using hy)).2.1

private theorem b1_jacobian_mulVec (Q : Matrix Index Index ℂ) (y : Point) :
    jacobian Q.mulVec y = Q := by
  let LQ : Point →L[ℂ] Point := Q.mulVecLin.toContinuousLinearMap
  unfold jacobian
  have hL : Q.mulVec = LQ := rfl
  rw [hL, LQ.hasFDerivAt.fderiv]
  ext i j
  simp [LinearMap.toMatrix'_apply, LQ, Matrix.mulVec, dotProduct, Pi.single_apply]

private theorem b1_linear_conj_geodesic_flow
    {Q : Matrix Index Index ℂ} {g_raw : MetricField} {rPt r_lin R_0 lam : ℝ}
    {γ_lin : Point → Point → ℂ → Point}
    (hQdet : Q.det ≠ 0)
    (hQbd : ∀ x : Point, ‖Q.mulVec x‖ ≤ 2 * ‖x‖ ∧ ‖Q⁻¹.mulVec x‖ ≤ 2 * ‖x‖)
    (h2r : 2 * r_lin ≤ rPt)
    (hgRawA : ∀ i j, AnalyticOnNhd ℂ (fun x : Point => g_raw x i j) (ball (0 : Point) rPt))
    (hgRawSymm : ∀ x ∈ ball (0 : Point) rPt, ∀ i j, g_raw x i j = g_raw x j i)
    (hgLinDet : ∀ x ∈ ball (0 : Point) r_lin, (pullback Q.mulVec g_raw x).det ≠ 0)
    (hgeoLin : IsGeodesicFlowOn (pullback Q.mulVec g_raw) R_0 lam 2 γ_lin)
    (hstayLin : ∀ (x k : Point) (t : ℂ), ‖x‖ < R_0 → ‖k‖ < lam → ‖t‖ < 2 → ‖γ_lin x k t‖ < r_lin) :
    IsGeodesicFlowOn g_raw (R_0 / 2) (lam / 2) 2
      (fun x v t => Q.mulVec (γ_lin (Q⁻¹.mulVec x) (Q⁻¹.mulVec v) t)) := by
  let g_lin := pullback Q.mulVec g_raw
  let LQ : Point →L[ℂ] Point := Q.mulVecLin.toContinuousLinearMap
  let LQi : Point →L[ℂ] Point := Q⁻¹.mulVecLin.toContinuousLinearMap
  have hQinvR : Q * Q⁻¹ = 1 := Matrix.mul_nonsing_inv Q (isUnit_iff_ne_zero.mpr hQdet)
  have hLC : ∀ (y : Point), ‖y‖ < r_lin → ∀ (u : Point),
      Q.mulVec (christoffelAction g_lin y u u) =
        christoffelAction g_raw (Q.mulVec y) (Q.mulVec u) (Q.mulVec u) := by
    intro y hy u
    have hQy : Q.mulVec y ∈ ball (0 : Point) rPt := by
      simp only [mem_ball, dist_zero_right]
      exact (hQbd y).1.trans_lt (by linarith)
    have hlaw (a p b : Index) :
        (∑ m : Index, Q p m * connection g_lin (ordinaryMetricInverse g_lin) y a b m) =
          ∑ r : Index, ∑ q : Index,
            connection g_raw (ordinaryMetricInverse g_raw) (Q.mulVec y) q r p * Q q a * Q r b := by
      have h := ActualLCTransformation.LC_coordinate_formula Q.mulVec g_raw y
        (LQ.analyticAt y)
        (fun i j => hgRawA i j (Q.mulVec y) hQy)
        (by filter_upwards [isOpen_ball.mem_nhds hQy] with z hz; exact hgRawSymm z hz)
        (hgLinDet y (by simpa [mem_ball] using hy)) a p b
      simp_rw [b1_jacobian_mulVec] at h
      have hconst0 : coordPartial a (fun _ : Point => Q p b) y = 0 := by
        change deriv (fun _ : ℂ => Q p b) 0 = 0
        exact deriv_const 0 _
      rw [hconst0, zero_add] at h
      exact h
    funext p
    change (∑ m : Index, Q p m * (∑ a : Index, ∑ b : Index,
      connection g_lin (ordinaryMetricInverse g_lin) y a b m * u a * u b)) =
      ∑ q : Index, ∑ r : Index,
        connection g_raw (ordinaryMetricInverse g_raw) (Q.mulVec y) q r p *
          (Q.mulVec u) q * (Q.mulVec u) r
    have hswap : (∑ m : Index, Q p m * (∑ a : Index, ∑ b : Index,
        connection g_lin (ordinaryMetricInverse g_lin) y a b m * u a * u b)) =
        ∑ a : Index, ∑ b : Index,
          (∑ m : Index, Q p m * connection g_lin (ordinaryMetricInverse g_lin) y a b m) * u a * u b := by
      simp only [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => ?_
      refine Finset.sum_congr rfl fun m _ => ?_
      ring
    rw [hswap]
    simp_rw [hlaw]
    exact ActualGeodesicNormality.quadratic_jacobian_contraction Q
      (fun q r => connection g_raw (ordinaryMetricInverse g_raw) (Q.mulVec y) q r p) u
  have hopen : IsOpen (flowDom R_0 lam 2) :=
    (isOpen_lt continuous_fst.norm continuous_const).inter
      ((isOpen_lt (continuous_fst.comp continuous_snd).norm continuous_const).inter
        (isOpen_lt (continuous_snd.comp continuous_snd).norm continuous_const))
  have hmap : MapsTo (fun q : Point × Point × ℂ => (Q⁻¹.mulVec q.1, Q⁻¹.mulVec q.2.1, q.2.2))
      (flowDom (R_0 / 2) (lam / 2) 2) (flowDom R_0 lam 2) := by
    rintro ⟨x, v, t⟩ ⟨hx, hv, ht⟩
    exact ⟨(hQbd x).2.trans_lt (by linarith), (hQbd v).2.trans_lt (by linarith), ht⟩
  refine ⟨?_, ?_⟩
  · have hlin : DifferentiableOn ℂ (fun q : Point × Point × ℂ => (LQi q.1, LQi q.2.1, q.2.2))
        (flowDom (R_0 / 2) (lam / 2) 2) :=
      (LQi.differentiable.comp differentiable_fst).differentiableOn.prodMk
        ((LQi.differentiable.comp (differentiable_fst.comp differentiable_snd)).differentiableOn.prodMk
          (differentiable_snd.comp differentiable_snd).differentiableOn)
    exact LQ.differentiable.comp_differentiableOn (hgeoLin.1.comp hlin hmap)
  · intro x v hx hv
    have hx' : ‖Q⁻¹.mulVec x‖ < R_0 := (hQbd x).2.trans_lt (by linarith)
    have hv' : ‖Q⁻¹.mulVec v‖ < lam := (hQbd v).2.trans_lt (by linarith)
    obtain ⟨h0, h'0, hode⟩ := hgeoLin.2 (Q⁻¹.mulVec x) (Q⁻¹.mulVec v) hx' hv'
    have hdiff : ∀ t : ℂ, ‖t‖ < 2 → DifferentiableAt ℂ (γ_lin (Q⁻¹.mulVec x) (Q⁻¹.mulVec v)) t := by
      intro t ht
      have hmem : (Q⁻¹.mulVec x, Q⁻¹.mulVec v, t) ∈ flowDom R_0 lam 2 := ⟨hx', hv', ht⟩
      have hd : DifferentiableAt ℂ (fun q : Point × Point × ℂ => γ_lin q.1 q.2.1 q.2.2)
          (Q⁻¹.mulVec x, Q⁻¹.mulVec v, t) := (hgeoLin.1 _ hmem).differentiableAt (hopen.mem_nhds hmem)
      exact DifferentiableAt.comp (f := fun u : ℂ => (Q⁻¹.mulVec x, Q⁻¹.mulVec v, u))
        (g := fun q : Point × Point × ℂ => γ_lin q.1 q.2.1 q.2.2) t hd
        ((differentiableAt_const _).prodMk ((differentiableAt_const _).prodMk differentiableAt_id))
    have hderivEq : ∀ t : ℂ, ‖t‖ < 2 →
        deriv (fun s => Q.mulVec (γ_lin (Q⁻¹.mulVec x) (Q⁻¹.mulVec v) s)) t =
          Q.mulVec (deriv (γ_lin (Q⁻¹.mulVec x) (Q⁻¹.mulVec v)) t) := fun t ht =>
      (LQ.hasFDerivAt.comp_hasDerivAt t (hdiff t ht).hasDerivAt).deriv
    refine ⟨?_, ?_, ?_⟩
    · dsimp only; rw [h0, Matrix.mulVec_mulVec, hQinvR, Matrix.one_mulVec]
    · dsimp only; rw [hderivEq 0 (by norm_num), h'0, Matrix.mulVec_mulVec, hQinvR, Matrix.one_mulVec]
    · intro t ht
      have hev : deriv (fun s => Q.mulVec (γ_lin (Q⁻¹.mulVec x) (Q⁻¹.mulVec v) s)) =ᶠ[𝓝 t]
          fun s => LQ (deriv (γ_lin (Q⁻¹.mulVec x) (Q⁻¹.mulVec v)) s) := by
        filter_upwards [isOpen_ball.mem_nhds (show t ∈ ball (0 : ℂ) 2 by simpa [mem_ball] using ht)] with s hs
        exact hderivEq s (by simpa [mem_ball] using hs)
      have hd2 := LQ.hasFDerivAt.comp_hasDerivAt t (hode t ht)
      have hacc : LQ (-christoffelAction g_lin (γ_lin (Q⁻¹.mulVec x) (Q⁻¹.mulVec v) t)
            (deriv (γ_lin (Q⁻¹.mulVec x) (Q⁻¹.mulVec v)) t)
            (deriv (γ_lin (Q⁻¹.mulVec x) (Q⁻¹.mulVec v)) t)) =
          -christoffelAction g_raw (Q.mulVec (γ_lin (Q⁻¹.mulVec x) (Q⁻¹.mulVec v) t))
            (deriv (fun s => Q.mulVec (γ_lin (Q⁻¹.mulVec x) (Q⁻¹.mulVec v) s)) t)
            (deriv (fun s => Q.mulVec (γ_lin (Q⁻¹.mulVec x) (Q⁻¹.mulVec v) s)) t) := by
        rw [map_neg, hderivEq t ht]
        change -(Q.mulVec (christoffelAction g_lin _ _ _)) = _
        rw [hLC _ (hstayLin _ _ t hx' hv' ht)]
      rw [hacc] at hd2
      exact hd2.congr_of_eventuallyEq hev

private theorem b1_pullback_comp_linear (Q : Matrix Index Index ℂ) (χ : Point → Point)
    (g : MetricField) (x : Point) (hχ : DifferentiableAt ℂ χ x) :
    pullback (fun y => Q.mulVec (χ y)) g x = pullback χ (pullback Q.mulVec g) x := by
  let LQ : Point →L[ℂ] Point := Q.mulVecLin.toContinuousLinearMap
  have hJcomp : jacobian (fun y => Q.mulVec (χ y)) x = Q * jacobian χ x := by
    unfold jacobian
    have hd : HasFDerivAt (fun y => LQ (χ y)) (LQ.comp (fderiv ℂ χ x)) x :=
      LQ.hasFDerivAt.comp x hχ.hasFDerivAt
    change LinearMap.toMatrix' (fderiv ℂ (fun y => LQ (χ y)) x).toLinearMap = _
    rw [hd.fderiv]
    change LinearMap.toMatrix' (LQ.toLinearMap.comp (fderiv ℂ χ x).toLinearMap) = _
    rw [LinearMap.toMatrix'_comp]
    congr 1
    ext i j
    simp [LinearMap.toMatrix'_apply, LQ, Matrix.mulVec, dotProduct, Pi.single_apply]
  unfold pullback
  rw [hJcomp, b1_jacobian_mulVec, Matrix.transpose_mul]
  noncomm_ring

private theorem b1_pullback_inverse_eq (f h : Point → Point) (g : MetricField) (x : Point)
    (hh : DifferentiableAt ℂ h x) (hf : DifferentiableAt ℂ f (h x))
    (hinv : (fun y => f (h y)) =ᶠ[𝓝 x] id) :
    pullback h (pullback f g) x = g x := by
  have hJmul : jacobian f (h x) * jacobian h x = 1 := by
    have hd : HasFDerivAt (fun y => f (h y)) ((fderiv ℂ f (h x)).comp (fderiv ℂ h x)) x :=
      hf.hasFDerivAt.comp x hh.hasFDerivAt
    have hid : ((fderiv ℂ f (h x)).comp (fderiv ℂ h x)) = ContinuousLinearMap.id ℂ Point :=
      (hd.congr_of_eventuallyEq hinv.symm).unique (hasFDerivAt_id x)
    unfold jacobian
    rw [← LinearMap.toMatrix'_comp]
    have hlin : (fderiv ℂ f (h x)).toLinearMap.comp (fderiv ℂ h x).toLinearMap = LinearMap.id :=
      congrArg ContinuousLinearMap.toLinearMap hid
    rw [hlin, LinearMap.toMatrix'_id]
  have hfx : f (h x) = x := hinv.self_of_nhds
  unfold pullback
  rw [hfx]
  have hT : (jacobian h x).transpose * (jacobian f (h x)).transpose = 1 := by
    rw [← Matrix.transpose_mul, hJmul, Matrix.transpose_one]
  calc (jacobian h x).transpose * ((jacobian f (h x)).transpose * g x * jacobian f (h x)) * jacobian h x
      = ((jacobian h x).transpose * (jacobian f (h x)).transpose) * g x * (jacobian f (h x) * jacobian h x) := by
        noncomm_ring
    _ = g x := by rw [hT, hJmul, Matrix.one_mul, Matrix.mul_one]

private theorem b1_joint_ricci_analyticAt (g : ℂ → MetricField) (u : ℂ × Point)
    (reg : ∀ a b, AnalyticAt ℂ (fun y : ℂ × Point => g y.1 y.2 a b) u)
    (det : (g u.1 u.2).det ≠ 0) (b c : Index) :
    AnalyticAt ℂ (fun y : ℂ × Point => generationRicci (g y.1) y.2 b c) u := by
  have conn := GenericAnalyticGeodesic.analyticAt_connection_joint g reg det
  have raised : ∀ a c' m, AnalyticAt ℂ (fun y : ℂ × Point =>
      raisedCurvature (g y.1) (ordinaryMetricInverse (g y.1)) y.2 a b c' m) u := by
    intro a c' m
    unfold raisedCurvature
    apply ((MultiParameterNativeJets.analyticAt_coordinatePartial (conn b c' m) a).fun_sub
      (MultiParameterNativeJets.analyticAt_coordinatePartial (conn a c' m) b)).fun_add
    apply Finset.analyticAt_fun_sum
    intro n _
    exact ((conn a n m).fun_mul (conn b c' n)).fun_sub ((conn b n m).fun_mul (conn a c' n))
  unfold generationRicci WaveMetricGeometry.ricci
  apply Finset.analyticAt_fun_sum
  intro a _
  apply Finset.analyticAt_fun_sum
  intro d _
  apply (GenericAnalyticGeodesic.analyticAt_inverse_component g reg det a d).fun_mul
  unfold CoordinateFields.curvature
  apply Finset.analyticAt_fun_sum
  intro m _
  exact (reg d m).fun_mul (raised a c m)

private theorem b1_jacobian_joint {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℂ Q]
    (χ : Q × Point → Point) (W : Set (Q × Point)) (hW : IsOpen W)
    (hχ : AnalyticOnNhd ℂ χ W) (p : Q × Point) (hp : p ∈ W) (a i : Index) :
    AnalyticAt ℂ (fun p' : Q × Point => jacobian (fun z => χ (p'.1, z)) p'.2 a i) p := by
  let E : ((Q × Point) →L[ℂ] Point) →L[ℂ] ℂ :=
    (ContinuousLinearMap.proj a : Point →L[ℂ] ℂ).comp
      (ContinuousLinearMap.apply ℂ Point ((0 : Q), (Pi.single i (1 : ℂ) : Point)))
  have hA : AnalyticAt ℂ (fun p' : Q × Point => E (fderiv ℂ χ p')) p :=
    (E.analyticAt _).comp (hχ.fderiv p hp)
  apply hA.congr
  filter_upwards [hW.mem_nhds hp] with p' hp'
  have hd : HasFDerivAt (fun z => χ (p'.1, z))
      ((fderiv ℂ χ p').comp (ContinuousLinearMap.inr ℂ Q Point)) p'.2 :=
    (hχ p' hp').differentiableAt.hasFDerivAt.comp p'.2 (hasFDerivAt_prodMk_right p'.1 p'.2)
  exact (congrArg (fun L : Point →L[ℂ] Point => L (Pi.single i (1 : ℂ)) a) hd.fderiv).symm

private theorem b1_geodesic_flat_const {g : MetricField} {r_lin R_0 lam : ℝ}
    {γ : Point → Point → ℂ → Point}
    (hg : ∀ y ∈ ball (0 : Point) r_lin, g y = FixedTangent.metric)
    (hgeo : IsGeodesicFlowOn g R_0 lam 2 γ)
    (hstay : ∀ (x k : Point) (t : ℂ), ‖x‖ < R_0 → ‖k‖ < lam → ‖t‖ < 2 → ‖γ x k t‖ < r_lin)
    (hR0 : 0 < R_0) (v : Point) (hv : ‖v‖ < lam) :
    γ 0 v 1 = v := by
  have hconn : ∀ y ∈ ball (0 : Point) r_lin, ∀ a b m,
      connection g (ordinaryMetricInverse g) y a b m = 0 := by
    intro y hy a b m
    have hmf : metricFirst g y = 0 := by
      funext i p q
      have ht : Tendsto (shift y i) (𝓝 (0 : ℂ)) (𝓝 y) := by
        simpa only [shift_zero] using (continuous_shift y i).continuousAt (x := (0 : ℂ)).tendsto
      have hev : (fun t : ℂ => g (shift y i t) p q) =ᶠ[𝓝 (0 : ℂ)] fun _ => FixedTangent.metric p q := by
        filter_upwards [ht.eventually (isOpen_ball.mem_nhds hy)] with t ht'
        exact congrArg (fun M : Matrix Index Index ℂ => M p q) (hg _ ht')
      change deriv (fun t : ℂ => g (shift y i t) p q) 0 = 0
      rw [hev.deriv_eq, deriv_const]
    unfold connection
    rw [hmf]
    have hlc : (fun n => CoordinateCurvature.lowerConnection (0 : CoordinateCurvature.First) a b n) = 0 := by
      funext n; simp [CoordinateCurvature.lowerConnection]
    rw [hlc, Matrix.mulVec_zero]
    rfl
  obtain ⟨h0, h'0, hode⟩ := hgeo.2 0 v (by simpa using hR0) hv
  have hopen : IsOpen (flowDom R_0 lam 2) :=
    (isOpen_lt continuous_fst.norm continuous_const).inter
      ((isOpen_lt (continuous_fst.comp continuous_snd).norm continuous_const).inter
        (isOpen_lt (continuous_snd.comp continuous_snd).norm continuous_const))
  have hdiff : ∀ s ∈ ball (0 : ℂ) 2, DifferentiableAt ℂ (γ 0 v) s := by
    intro s hs
    have hsn : ‖s‖ < 2 := by simpa only [mem_ball, dist_zero_right] using hs
    have hmem : ((0 : Point), v, s) ∈ flowDom R_0 lam 2 := ⟨by simpa using hR0, hv, hsn⟩
    have hd : DifferentiableAt ℂ (fun q : Point × Point × ℂ => γ q.1 q.2.1 q.2.2) (0, v, s) :=
      (hgeo.1 _ hmem).differentiableAt (hopen.mem_nhds hmem)
    exact DifferentiableAt.comp (f := fun u : ℂ => ((0 : Point), v, u))
      (g := fun q : Point × Point × ℂ => γ q.1 q.2.1 q.2.2) s hd
      ((differentiableAt_const _).prodMk ((differentiableAt_const _).prodMk differentiableAt_id))
  funext a
  have hdd0 : ∀ s ∈ ball (0 : ℂ) 2, HasDerivAt (fun u => deriv (γ 0 v) u a) 0 s := by
    intro s hs
    have hsn : ‖s‖ < 2 := by simpa only [mem_ball, dist_zero_right] using hs
    have hys : γ 0 v s ∈ ball (0 : Point) r_lin := by
      simpa only [mem_ball, dist_zero_right] using hstay 0 v s (by simpa using hR0) hv hsn
    have hacc : (-christoffelAction g (γ 0 v s) (deriv (γ 0 v) s) (deriv (γ 0 v) s)) a = 0 := by
      change -(∑ i : Index, ∑ j : Index,
        connection g (ordinaryMetricInverse g) (γ 0 v s) i j a *
          deriv (γ 0 v) s i * deriv (γ 0 v) s j) = 0
      have hz : (∑ i : Index, ∑ j : Index,
          connection g (ordinaryMetricInverse g) (γ 0 v s) i j a *
            deriv (γ 0 v) s i * deriv (γ 0 v) s j) = 0 :=
        Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => by rw [hconn _ hys i j a]; ring
      rw [hz, neg_zero]
    have h := b1_hasDerivAt_proj (hode s hsn) a
    rw [hacc] at h
    exact h
  have hvel : ∀ s ∈ ball (0 : ℂ) 2, deriv (γ 0 v) s a = v a := fun s hs =>
    (b1_const_on_complex_ball (by norm_num) hdd0 hs).trans (congrFun h'0 a)
  have hdsub : ∀ s ∈ ball (0 : ℂ) 2, HasDerivAt (fun u : ℂ => γ 0 v u a - u * v a) 0 s := by
    intro s hs
    have h1 : HasDerivAt (fun u : ℂ => γ 0 v u a) (v a) s := by
      have h := b1_hasDerivAt_proj (hdiff s hs).hasDerivAt a
      rw [hvel s hs] at h
      exact h
    have h2 : HasDerivAt (fun u : ℂ => u * v a) (v a) s := by
      simpa only [one_mul] using (hasDerivAt_id' s).mul_const (v a)
    simpa only [sub_self] using h1.fun_sub h2
  have h1 := b1_const_on_complex_ball (by norm_num) hdsub (show (1 : ℂ) ∈ ball (0 : ℂ) 2 by simp [mem_ball])
  rw [congrFun h0 a, Pi.zero_apply, zero_mul, sub_self, one_mul] at h1
  exact sub_eq_zero.mp h1

private theorem b1_ricci_pullback_jet (hJC : T_5_ft14_step_jet_calculus_v1)
    {N : ℕ} {Λ : ℂ} {η₁ r₁ rPt : ℝ}
    {g_raw : ℂ → MetricField} {fromNormal : ℂ → MPt → MPt}
    (hη₁ : 0 < η₁) (hr₁le : r₁ ≤ rPt)
    (hgRawA : ∀ a b, AnalyticOnNhd ℂ (fun u : ℂ × MPt => g_raw u.1 u.2 a b)
      (ball (0 : ℂ) η₁ ×ˢ ball (0 : MPt) rPt))
    (hgRawSymm : ∀ ε ∈ ball (0 : ℂ) η₁, ∀ y ∈ ball (0 : MPt) rPt, ∀ a b, g_raw ε y a b = g_raw ε y b a)
    (hgRaw0 : ∀ y ∈ ball (0 : MPt) rPt, g_raw 0 y = FixedTangent.metric)
    (hFromA : AnalyticOnNhd ℂ (fun u : ℂ × MPt => fromNormal u.1 u.2)
      (ball (0 : ℂ) η₁ ×ˢ ball (0 : MPt) r₁))
    (hFrom0 : ∀ x ∈ ball (0 : MPt) r₁, fromNormal 0 x = x)
    (hFromIn : ∀ ε ∈ ball (0 : ℂ) η₁, ∀ x ∈ ball (0 : MPt) r₁, fromNormal ε x ∈ ball (0 : MPt) rPt)
    (hOffDet : ∀ ε ∈ ball (0 : ℂ) η₁, ∀ x ∈ ball (0 : MPt) r₁,
      (pullback (fromNormal ε) (g_raw ε) x).det ≠ 0)
    (hRawRic : ∀ y ∈ ball (0 : MPt) rPt, ∀ a b : Index,
      jetTrunc N (fun ε => generationRicci (g_raw ε) y a b) =
        jetTrunc N (fun ε => (ε * Λ) * g_raw ε y a b))
    {x : MPt} (hx : x ∈ ball (0 : MPt) r₁) (i j : Index) :
    jetTrunc N (fun ε => generationRicci (pullback (fromNormal ε) (g_raw ε)) x i j) =
      jetTrunc N (fun ε => (ε * Λ) * pullback (fromNormal ε) (g_raw ε) x i j) := by
  let g_off : ℂ → MetricField := fun ε => pullback (fromNormal ε) (g_raw ε)
  have hxPt : x ∈ ball (0 : MPt) rPt := ball_subset_ball hr₁le hx
  have hF0x : fromNormal 0 x = x := hFrom0 x hx
  have hDet0 : ∀ y ∈ ball (0 : MPt) rPt, (g_raw 0 y).det ≠ 0 := fun y hy => by
    rw [hgRaw0 y hy]
    exact isUnit_iff_ne_zero.mp (Matrix.isUnit_det_of_right_inverse FixedTangent.metric_mul_self)
  have hH0 (a b : Index) :
      jetTrunc N (fun ε => generationRicci (g_raw ε) (fromNormal ε x) a b -
        (ε * Λ) * g_raw ε (fromNormal ε x) a b) = 0 := by
    let H : ℂ × Point → ℂ := fun u => generationRicci (g_raw u.1) u.2 a b - (u.1 * Λ) * g_raw u.1 u.2 a b
    have hHA : AnalyticAt ℂ H (0, fromNormal 0 x) := by
      rw [hF0x]
      have hric := b1_joint_ricci_analyticAt g_raw (0, x)
        (fun a₁ b₁ => hgRawA a₁ b₁ (0, x) ⟨mem_ball_self hη₁, hxPt⟩) (hDet0 x hxPt) a b
      exact hric.fun_sub ((analyticAt_fst.fun_mul analyticAt_const).fun_mul
        (hgRawA a b (0, x) ⟨mem_ball_self hη₁, hxPt⟩))
    have hYA (c : Index) : AnalyticAt ℂ (fun ε : ℂ => fromNormal ε x c) 0 :=
      ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Index => ℂ) c).analyticAt _).comp
        (f := fun ε : ℂ => fromNormal ε x) (x := 0)
        ((hFromA (0, x) ⟨mem_ball_self hη₁, hx⟩).comp
          (f := fun ε : ℂ => (ε, x)) (x := 0) (analyticAt_id.prod analyticAt_const))
    have hHz : ∀ᶠ y in 𝓝 (fromNormal 0 x), jetTrunc N (fun ε => H (ε, y)) = 0 := by
      rw [hF0x]
      filter_upwards [isOpen_ball.mem_nhds hxPt] with y hy
      have hricA : AnalyticAt ℂ (fun ε => generationRicci (g_raw ε) y a b) 0 :=
        (b1_joint_ricci_analyticAt g_raw (0, y)
          (fun a₁ b₁ => hgRawA a₁ b₁ (0, y) ⟨mem_ball_self hη₁, hy⟩) (hDet0 y hy) a b).comp
          (f := fun ε : ℂ => (ε, y)) (x := 0) (analyticAt_id.prod analyticAt_const)
      have hmulA : AnalyticAt ℂ (fun ε => (ε * Λ) * g_raw ε y a b) 0 :=
        (analyticAt_id.fun_mul analyticAt_const).fun_mul
          ((hgRawA a b (0, y) ⟨mem_ball_self hη₁, hy⟩).comp
            (f := fun ε : ℂ => (ε, y)) (x := 0) (analyticAt_id.prod analyticAt_const))
      rw [hJC.1.2.2.2.2.2.2.2.2.1 N hricA hmulA, hRawRic y hy a b, sub_self]
    exact hJC.2.1.2.2.2.2.2.2.2.1 N H (fun ε => fromNormal ε x) hHA hYA hHz
  have hJacA (a c : Index) : AnalyticAt ℂ (fun ε : ℂ => jacobian (fromNormal ε) x a c) 0 :=
    (b1_jacobian_joint (fun u : ℂ × MPt => fromNormal u.1 u.2)
      (ball (0 : ℂ) η₁ ×ˢ ball (0 : MPt) r₁) (isOpen_ball.prod isOpen_ball) hFromA
      (0, x) ⟨mem_ball_self hη₁, hx⟩ a c).comp
      (f := fun ε : ℂ => (ε, x)) (x := 0) (analyticAt_id.prod analyticAt_const)
  have hHεA (a b : Index) :
      AnalyticAt ℂ (fun ε : ℂ => generationRicci (g_raw ε) (fromNormal ε x) a b -
        (ε * Λ) * g_raw ε (fromNormal ε x) a b) 0 := by
    have hFεA : AnalyticAt ℂ (fun ε : ℂ => (ε, fromNormal ε x)) 0 :=
      analyticAt_id.prod ((hFromA (0, x) ⟨mem_ball_self hη₁, hx⟩).comp
        (f := fun ε : ℂ => (ε, x)) (x := 0) (analyticAt_id.prod analyticAt_const))
    have h0eq : ((0 : ℂ), fromNormal 0 x) = (0, x) := Prod.ext rfl hF0x
    have hric := b1_joint_ricci_analyticAt g_raw (0, x)
      (fun a₁ b₁ => hgRawA a₁ b₁ (0, x) ⟨mem_ball_self hη₁, hxPt⟩) (hDet0 x hxPt) a b
    have hHA : AnalyticAt ℂ (fun u : ℂ × Point =>
        generationRicci (g_raw u.1) u.2 a b - (u.1 * Λ) * g_raw u.1 u.2 a b) (0, fromNormal 0 x) := by
      rw [h0eq]
      exact hric.fun_sub ((analyticAt_fst.fun_mul analyticAt_const).fun_mul
        (hgRawA a b (0, x) ⟨mem_ball_self hη₁, hxPt⟩))
    exact hHA.comp (f := fun ε : ℂ => (ε, fromNormal ε x)) (x := 0) hFεA
  have hDiffEq : (fun ε : ℂ => generationRicci (g_off ε) x i j - (ε * Λ) * g_off ε x i j) =ᶠ[𝓝 (0 : ℂ)]
      (fun ε : ℂ => ∑ a : Index, ∑ b : Index,
        (jacobian (fromNormal ε) x a i * jacobian (fromNormal ε) x b j) *
          (generationRicci (g_raw ε) (fromNormal ε x) a b - (ε * Λ) * g_raw ε (fromNormal ε x) a b)) := by
    filter_upwards [ball_mem_nhds (0 : ℂ) hη₁] with ε hε
    have hFx : fromNormal ε x ∈ ball (0 : MPt) rPt := hFromIn ε hε x hx
    have hFε : AnalyticAt ℂ (fromNormal ε) x :=
      (hFromA (ε, x) ⟨hε, hx⟩).comp (f := fun y : MPt => (ε, y)) (x := x) (analyticAt_const.prod analyticAt_id)
    have hgε (a b : Index) : AnalyticAt ℂ (fun y => g_raw ε y a b) (fromNormal ε x) :=
      (hgRawA a b (ε, fromNormal ε x) ⟨hε, hFx⟩).comp
        (f := fun y : MPt => (ε, y)) (x := fromNormal ε x) (analyticAt_const.prod analyticAt_id)
    have hsym : ∀ᶠ y in 𝓝 (fromNormal ε x), ∀ a b, g_raw ε y a b = g_raw ε y b a := by
      filter_upwards [isOpen_ball.mem_nhds hFx] with y hy
      exact hgRawSymm ε hε y hy
    have hricPull := ActualRicciCoordinateNaturality.ricci_pullback
      (fromNormal ε) (g_raw ε) x hFε hgε hsym (hOffDet ε hε x hx) i j
    have hmetPull := ActualRicciCoordinateNaturality.pullback_entry (fromNormal ε) (g_raw ε) x i j
    change WaveMetricGeometry.ricci (pullback (fromNormal ε) (g_raw ε))
        (ordinaryMetricInverse (pullback (fromNormal ε) (g_raw ε))) x i j -
      (ε * Λ) * pullback (fromNormal ε) (g_raw ε) x i j = _
    rw [hricPull, hmetPull, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    unfold generationRicci
    ring
  have hDiffZero : jetTrunc N (fun ε : ℂ => generationRicci (g_off ε) x i j - (ε * Λ) * g_off ε x i j) = 0 := by
    rw [hJC.1.2.1 N hDiffEq]
    rw [hJC.1.2.2.2.2.2.2.2.2.2.1 N Finset.univ _ (fun a _ =>
      Finset.analyticAt_fun_sum Finset.univ fun b _ =>
        ((hJacA a i).fun_mul (hJacA b j)).fun_mul (hHεA a b))]
    refine Finset.sum_eq_zero fun a _ => ?_
    rw [hJC.1.2.2.2.2.2.2.2.2.2.1 N Finset.univ _ (fun b _ =>
      ((hJacA a i).fun_mul (hJacA b j)).fun_mul (hHεA a b))]
    refine Finset.sum_eq_zero fun b _ => ?_
    rw [hJC.1.2.2.2.2.2.2.1 N ((hJacA a i).fun_mul (hJacA b j)) (hHεA a b), hH0 a b, mul_zero]
  have hgOffA : ∀ a b, AnalyticAt ℂ (fun u : ℂ × MPt => g_off u.1 u.2 a b) (0, x) := by
    intro a b
    have hF0_mem : ((0 : ℂ), fromNormal 0 x) ∈ ball (0 : ℂ) η₁ ×ˢ ball (0 : MPt) rPt := by
      rw [hF0x]; exact ⟨mem_ball_self hη₁, hxPt⟩
    have hJ := fun c d => b1_jacobian_joint (fun u : ℂ × MPt => fromNormal u.1 u.2)
      (ball (0 : ℂ) η₁ ×ˢ ball (0 : MPt) r₁) (isOpen_ball.prod isOpen_ball) hFromA
      (0, x) ⟨mem_ball_self hη₁, hx⟩ c d
    have hgc (c d : Index) : AnalyticAt ℂ (fun u : ℂ × MPt => g_raw u.1 (fromNormal u.1 u.2) c d) (0, x) :=
      (hgRawA c d (0, fromNormal 0 x) hF0_mem).comp
        (f := fun u : ℂ × MPt => (u.1, fromNormal u.1 u.2)) (x := (0, x))
        (analyticAt_fst.prod (hFromA (0, x) ⟨mem_ball_self hη₁, hx⟩))
    change AnalyticAt ℂ (fun u : ℂ × MPt => ∑ d : Index,
      (∑ c : Index, jacobian (fromNormal u.1) u.2 c a * g_raw u.1 (fromNormal u.1 u.2) c d) *
        jacobian (fromNormal u.1) u.2 d b) (0, x)
    exact Finset.analyticAt_fun_sum Finset.univ fun d _ =>
      (Finset.analyticAt_fun_sum Finset.univ fun c _ => (hJ c a).fun_mul (hgc c d)).fun_mul (hJ d b)
  have hRicOffA : AnalyticAt ℂ (fun ε => generationRicci (g_off ε) x i j) 0 :=
    (b1_joint_ricci_analyticAt g_off (0, x) hgOffA (hOffDet 0 (mem_ball_self hη₁) x hx) i j).comp
      (f := fun ε : ℂ => (ε, x)) (x := 0) (analyticAt_id.prod analyticAt_const)
  have hMulOffA : AnalyticAt ℂ (fun ε => (ε * Λ) * g_off ε x i j) 0 :=
    (analyticAt_id.fun_mul analyticAt_const).fun_mul
      ((hgOffA i j).comp (f := fun ε : ℂ => (ε, x)) (x := 0) (analyticAt_id.prod analyticAt_const))
  rw [hJC.1.2.2.2.2.2.2.2.2.1 N hRicOffA hMulOffA] at hDiffZero
  exact sub_eq_zero.mp hDiffZero

private theorem b1_radial_chi_eq_rawGeodesic
    (hGeoU : T_4_2_geodesic_unique)
    {η₁ rPt r_det R_0 lam : ℝ}
    {g_raw : ℂ → MetricField} {Q : ℂ → Matrix Index Index ℂ}
    {γ_lin : ℂ × (Point × Point × ℂ) → Point}
    {χ : ℂ × Point → Point}
    (hη₁ : 0 < η₁) (hr_det : 0 < r_det) (hr_det_le : r_det ≤ rPt)
    (hR0 : 0 < R_0) (hlam : 0 < lam)
    (hgRawA : ∀ a b, AnalyticOnNhd ℂ (fun u : ℂ × MPt => g_raw u.1 u.2 a b)
      (ball (0 : ℂ) η₁ ×ˢ ball (0 : MPt) rPt))
    (hgRawDet : ∀ ε ∈ ball (0 : ℂ) η₁, ∀ y ∈ ball (0 : Point) r_det, (g_raw ε y).det ≠ 0)
    (hQbd : ∀ ε ∈ ball (0 : ℂ) η₁, ∀ x : Point, ‖(Q ε).mulVec x‖ ≤ 2 * ‖x‖ ∧ ‖(Q ε)⁻¹.mulVec x‖ ≤ 2 * ‖x‖)
    (hRawGeo : ∀ ε ∈ ball (0 : ℂ) η₁,
      IsGeodesicFlowOn (g_raw ε) (R_0 / 2) (lam / 2) 2
        (fun x v t => (Q ε).mulVec (γ_lin (ε, (Q ε)⁻¹.mulVec x, (Q ε)⁻¹.mulVec v, t))))
    (hχLinScale : ∀ ε ∈ ball (0 : ℂ) η₁, ∀ v : Point, ‖v‖ < lam / 2 → ∀ s : ℂ, ‖s‖ < 3 / 2 →
      γ_lin (ε, 0, s • v, 1) = γ_lin (ε, 0, v, s))
    (hFromCont : ContinuousAt (fun u : ℂ × Point => (Q u.1).mulVec (γ_lin (u.1, 0, u.2, 1))) (0, 0))
    (hFrom00 : (Q 0).mulVec (γ_lin (0, 0, 0, 1)) = 0)
    (hχA : AnalyticAt ℂ χ (0, 0))
    (hχInit : ∀ᶠ ε in 𝓝 (0 : ℂ), χ (ε, 0) = 0 ∧
      HasFDerivAt (fun x => χ (ε, x)) (ContinuousLinearMap.id ℂ Point) 0)
    (hχOde : ∀ᶠ z in 𝓝 ((0 : ℂ), (0 : Point)),
      let γ := fun t : ℂ => χ (z.1, t • z.2)
      HasDerivAt (deriv γ) (fun m => -(∑ a : Index, ∑ b : Index,
        connection (g_raw z.1) (ordinaryMetricInverse (g_raw z.1)) (χ z) a b m *
          deriv γ 1 a * deriv γ 1 b)) 1) :
    ∀ᶠ y in 𝓝 (0 : MPt), ∀ᶠ ε in 𝓝 (0 : ℂ),
      (Q ε).mulVec (γ_lin (ε, 0, (Q ε)⁻¹.mulVec y, 1)) = χ (ε, y) := by
  have hχ00 : χ (0, 0) = 0 := (hχInit.self_of_nhds).1
  have hχStay : ∀ᶠ z in 𝓝 ((0 : ℂ), (0 : Point)), ‖χ z‖ < r_det := by
    have h := hχA.continuousAt (isOpen_ball.mem_nhds (show χ (0, 0) ∈ ball (0 : Point) r_det by
      rw [hχ00]; exact mem_ball_self hr_det))
    filter_upwards [h] with z hz
    simpa only [mem_preimage, mem_ball, dist_zero_right] using hz
  have hFromStay : ∀ᶠ z in 𝓝 ((0 : ℂ), (0 : Point)),
      ‖(Q z.1).mulVec (γ_lin (z.1, 0, z.2, 1))‖ < r_det := by
    have h := hFromCont (isOpen_ball.mem_nhds (show (Q 0).mulVec (γ_lin (0, 0, 0, 1)) ∈ ball (0 : Point) r_det by
      rw [hFrom00]; exact mem_ball_self hr_det))
    filter_upwards [h] with z hz
    simpa only [mem_preimage, mem_ball, dist_zero_right] using hz
  have hJoint : ∀ᶠ z in 𝓝 ((0 : ℂ), (0 : Point)),
      AnalyticAt ℂ χ z ∧ ‖χ z‖ < r_det ∧ ‖(Q z.1).mulVec (γ_lin (z.1, 0, z.2, 1))‖ < r_det ∧
      (let γ := fun t : ℂ => χ (z.1, t • z.2)
       HasDerivAt (deriv γ) (-christoffelAction (g_raw z.1) (χ z) (deriv γ 1) (deriv γ 1)) 1) :=
    hχA.eventually_analyticAt.and (hχStay.and (hFromStay.and hχOde))
  obtain ⟨r_χ, hr_χ, hball_χ⟩ := Metric.eventually_nhds_iff.mp hJoint
  obtain ⟨η_init, hη_init, hball_init⟩ := Metric.eventually_nhds_iff.mp hχInit
  let η_u : ℝ := min η₁ (min η_init r_χ)
  have hη_u : 0 < η_u := lt_min hη₁ (lt_min hη_init hr_χ)
  let r_y : ℝ := min (r_χ / 4) (lam / 4)
  have hr_y : 0 < r_y := lt_min (by positivity) (by positivity)
  filter_upwards [ball_mem_nhds (0 : MPt) hr_y] with y hy
  have hyn : ‖y‖ < r_y := by simpa only [mem_ball, dist_zero_right] using hy
  filter_upwards [ball_mem_nhds (0 : ℂ) hη_u] with ε hε
  have hεn : ‖ε‖ < η_u := by simpa only [mem_ball, dist_zero_right] using hε
  have hε1 : ε ∈ ball (0 : ℂ) η₁ := by
    simp only [mem_ball, dist_zero_right]; exact hεn.trans_le (min_le_left _ _)
  have hεInit : χ (ε, 0) = 0 ∧ HasFDerivAt (fun x => χ (ε, x)) (ContinuousLinearMap.id ℂ Point) 0 :=
    hball_init (by simp only [dist_zero_right]; exact hεn.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
  have hεχ : ‖ε‖ < r_χ := hεn.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hBallZ : ∀ z : Point, ‖z‖ < r_χ →
      AnalyticAt ℂ χ (ε, z) ∧ ‖χ (ε, z)‖ < r_det ∧
      ‖(Q ε).mulVec (γ_lin (ε, 0, z, 1))‖ < r_det ∧
      (let γ := fun t : ℂ => χ (ε, t • z)
       HasDerivAt (deriv γ) (-christoffelAction (g_raw ε) (χ (ε, z)) (deriv γ 1) (deriv γ 1)) 1) := by
    intro z hz
    apply hball_χ
    rw [Prod.dist_eq, dist_zero_right, dist_zero_right, max_lt_iff]
    exact ⟨hεχ, hz⟩
  let D : Set ℂ := ball (0 : ℂ) (3 / 2)
  let α : ℂ → Point := fun t => χ (ε, t • y)
  let β : ℂ → Point := fun t => (Q ε).mulVec (γ_lin (ε, 0, (Q ε)⁻¹.mulVec y, t))
  have hty_lt : ∀ t ∈ D, ‖t • y‖ < r_χ := by
    intro t ht
    have htn : ‖t‖ < 3 / 2 := by simpa only [D, mem_ball, dist_zero_right] using ht
    have hy4 : ‖y‖ < r_χ / 4 := hyn.trans_le (min_le_left _ _)
    rw [norm_smul]
    calc ‖t‖ * ‖y‖ ≤ (3 / 2) * ‖y‖ := mul_le_mul_of_nonneg_right htn.le (norm_nonneg _)
      _ < (3 / 2) * (r_χ / 4) := mul_lt_mul_of_pos_left hy4 (by norm_num)
      _ < r_χ := by linarith
  have hαA : AnalyticOnNhd ℂ α D := fun t ht =>
    (hBallZ (t • y) (hty_lt t ht)).1.comp
      (f := fun s : ℂ => (ε, s • y)) (x := t) (analyticAt_const.prod (analyticAt_id.smul analyticAt_const))
  have hαOde_nz : ∀ t ∈ D, t ≠ 0 →
      deriv (deriv α) t = -christoffelAction (g_raw ε) (α t) (deriv α t) (deriv α t) := by
    intro t ht ht0
    have htz : ‖t • y‖ < r_χ := hty_lt t ht
    have hode1 := (hBallZ (t • y) htz).2.2.2
    have hscale_eq : (fun u : ℂ => χ (ε, u • (t • y))) = (fun u : ℂ => α (t * u)) := by
      funext u; dsimp only [α]; rw [smul_smul, mul_comm]
    have hα_at : AnalyticAt ℂ α t := hαA t ht
    have hd_near : ∀ᶠ u in 𝓝 (1 : ℂ), deriv (fun s => α (t * s)) u = t • deriv α (t * u) := by
      have hcont : ContinuousAt (fun u : ℂ => t * u) 1 := continuousAt_const.mul continuousAt_id
      have hmem : t * 1 ∈ D := by simpa only [mul_one] using ht
      filter_upwards [hcont (isOpen_ball.mem_nhds hmem)] with u hu
      exact (b1_deriv_comp_mul_const (hαA (t * u) hu).differentiableAt).deriv
    have hd2 : HasDerivAt (fun u : ℂ => deriv (fun s => α (t * s)) u)
        ((t * t) • deriv (deriv α) t) 1 := by
      have h1 : HasDerivAt (fun u : ℂ => t • deriv α (t * u)) ((t * t) • deriv (deriv α) t) 1 := by
        apply b1_hasDerivAt_pi
        intro m
        have hda : DifferentiableAt ℂ (deriv α) t := hα_at.deriv.differentiableAt
        have hp := b1_hasDerivAt_proj hda.hasDerivAt m
        have hm : HasDerivAt (fun u : ℂ => t * u) t 1 := by
          simpa only [mul_one] using (hasDerivAt_id' (1 : ℂ)).const_mul t
        have hc := (hp.comp_of_eq 1 hm (mul_one t).symm).const_mul t
        simpa only [Function.comp_def, Pi.smul_apply, smul_eq_mul, mul_assoc, mul_comm, mul_left_comm] using hc
      exact h1.congr_of_eventuallyEq hd_near
    rw [hscale_eq] at hode1
    have huniq := hd2.unique hode1
    have hd1 : deriv (fun s => α (t * s)) 1 = t • deriv α t := by
      simpa only [mul_one] using hd_near.self_of_nhds
    rw [hd1, b1_christoffelAction_smul, ← smul_neg] at huniq
    exact smul_right_injective Point (mul_ne_zero ht0 ht0) huniq
  have hαOde : ∀ t ∈ D, ‖α t‖ < r_det ∧
      HasDerivAt (deriv α) (-christoffelAction (g_raw ε) (α t) (deriv α t) (deriv α t)) t := by
    intro t ht
    refine ⟨(hBallZ (t • y) (hty_lt t ht)).2.1, ?_⟩
    have hda : HasDerivAt (deriv α) (deriv (deriv α) t) t := (hαA t ht).deriv.differentiableAt.hasDerivAt
    by_cases ht0 : t = 0
    · subst ht0
      have h0_lt : ‖(0 : Point)‖ < r_χ := by simpa only [zero_smul] using hty_lt 0 ht
      have hα0_det : α 0 ∈ ball (0 : Point) r_det := by
        simpa only [α, zero_smul, mem_ball, dist_zero_right] using (hBallZ 0 h0_lt).2.1
      have hLHS : ContinuousAt (deriv (deriv α)) 0 := (hαA 0 ht).deriv.deriv.continuousAt
      have hRHS : ContinuousAt (fun s => -christoffelAction (g_raw ε) (α s) (deriv α s) (deriv α s)) 0 := by
        rw [continuousAt_pi]
        intro m
        have hconnA (a b : Index) :
            AnalyticAt ℂ (fun y : Point => connection (g_raw ε) (ordinaryMetricInverse (g_raw ε)) y a b m) (α 0) :=
          (GenericAnalyticGeodesic.analyticAt_connection_joint (fun _ : ℂ => g_raw ε)
            (u := (0, α 0))
            (fun i j => (hgRawA i j (ε, α 0) ⟨hε1, ball_subset_ball hr_det_le hα0_det⟩).comp
              (f := fun w : ℂ × Point => (ε, w.2)) (x := (0, α 0))
              (analyticAt_const.prod analyticAt_snd))
            (hgRawDet ε hε1 (α 0) hα0_det)
            a b m).comp (f := fun y : Point => ((0 : ℂ), y)) (x := α 0)
            (analyticAt_const.prod analyticAt_id)
        have hα0A : AnalyticAt ℂ α 0 := hαA 0 ht
        change ContinuousAt (fun s => -(∑ a : Index, ∑ b : Index,
          connection (g_raw ε) (ordinaryMetricInverse (g_raw ε)) (α s) a b m *
            deriv α s a * deriv α s b)) 0
        refine ContinuousAt.neg (b1_continuousAt_sum fun a _ => b1_continuousAt_sum fun b _ => ?_)
        have hc := ((hconnA a b).comp (f := α) (x := 0) hα0A).continuousAt
        have hd_a : ContinuousAt (fun s => deriv α s a) 0 :=
          ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Index => ℂ) a).continuous.continuousAt).comp
            hα0A.deriv.continuousAt
        have hd_b : ContinuousAt (fun s => deriv α s b) 0 :=
          ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Index => ℂ) b).continuous.continuousAt).comp
            hα0A.deriv.continuousAt
        exact (hc.mul hd_a).mul hd_b
      have hev : deriv (deriv α) =ᶠ[𝓝[≠] (0 : ℂ)]
          fun s => -christoffelAction (g_raw ε) (α s) (deriv α s) (deriv α s) := by
        filter_upwards [nhdsWithin_le_nhds (isOpen_ball.mem_nhds ht), self_mem_nhdsWithin] with s hs hs0
        exact hαOde_nz s hs hs0
      have heq0 : deriv (deriv α) 0 = -christoffelAction (g_raw ε) (α 0) (deriv α 0) (deriv α 0) :=
        tendsto_nhds_unique (hLHS.tendsto.mono_left nhdsWithin_le_nhds)
          ((hRHS.tendsto.mono_left nhdsWithin_le_nhds).congr' hev.symm)
      rw [heq0] at hda
      exact hda
    · rw [hαOde_nz t ht ht0] at hda
      exact hda
  have hy_lam2 : ‖y‖ < lam / 2 := (hyn.trans_le (min_le_right _ _)).trans (by linarith)
  have hQiy_lam2 : ‖(Q ε)⁻¹.mulVec y‖ < lam / 2 :=
    (hQbd ε hε1 y).2.trans_lt (by have := hyn.trans_le (min_le_right _ _); linarith)
  have hgeo := hRawGeo ε hε1
  have hβ0_eq : β = fun t => (Q ε).mulVec (γ_lin (ε, (Q ε)⁻¹.mulVec 0, (Q ε)⁻¹.mulVec y, t)) := by
    funext t; simp only [β, Matrix.mulVec_zero]
  have hβProp := hgeo.2 0 y (by simpa using half_pos hR0) hy_lam2
  have hβDiff : DifferentiableOn ℂ β D := by
    rw [hβ0_eq]
    intro t ht
    have htn : ‖t‖ < 2 := (show ‖t‖ < 3 / 2 by simpa [D, mem_ball] using ht).trans (by norm_num)
    have hopen : IsOpen (flowDom (R_0 / 2) (lam / 2) 2) :=
      (isOpen_lt continuous_fst.norm continuous_const).inter
        ((isOpen_lt (continuous_fst.comp continuous_snd).norm continuous_const).inter
          (isOpen_lt (continuous_snd.comp continuous_snd).norm continuous_const))
    have hmem : ((0 : Point), y, t) ∈ flowDom (R_0 / 2) (lam / 2) 2 :=
      ⟨by simpa using half_pos hR0, hy_lam2, htn⟩
    have hd := (hgeo.1 _ hmem).differentiableAt (hopen.mem_nhds hmem)
    exact (DifferentiableAt.comp (f := fun u : ℂ => ((0 : Point), y, u))
      (g := fun q : Point × Point × ℂ => (Q ε).mulVec (γ_lin (ε, (Q ε)⁻¹.mulVec q.1, (Q ε)⁻¹.mulVec q.2.1, q.2.2)))
      t hd ((differentiableAt_const _).prodMk ((differentiableAt_const _).prodMk differentiableAt_id))).differentiableWithinAt
  have hβOde : ∀ t ∈ D, ‖β t‖ < r_det ∧
      HasDerivAt (deriv β) (-christoffelAction (g_raw ε) (β t) (deriv β t) (deriv β t)) t := by
    intro t ht
    have htn : ‖t‖ < 3 / 2 := by simpa only [D, mem_ball, dist_zero_right] using ht
    have hstayβ : ‖β t‖ < r_det := by
      have hsc : γ_lin (ε, 0, t • ((Q ε)⁻¹.mulVec y), 1) = γ_lin (ε, 0, (Q ε)⁻¹.mulVec y, t) :=
        hχLinScale ε hε1 ((Q ε)⁻¹.mulVec y) hQiy_lam2 t htn
      have hnorm : ‖t • ((Q ε)⁻¹.mulVec y)‖ < r_χ := by
        rw [norm_smul]
        have h1 : ‖(Q ε)⁻¹.mulVec y‖ < r_χ / 2 :=
          (hQbd ε hε1 y).2.trans_lt (by have := hyn.trans_le (min_le_left _ _); linarith)
        calc ‖t‖ * ‖(Q ε)⁻¹.mulVec y‖ ≤ (3 / 2) * ‖(Q ε)⁻¹.mulVec y‖ :=
              mul_le_mul_of_nonneg_right htn.le (norm_nonneg _)
          _ < (3 / 2) * (r_χ / 2) := mul_lt_mul_of_pos_left h1 (by norm_num)
          _ < r_χ := by linarith
      have h := (hBallZ (t • ((Q ε)⁻¹.mulVec y)) hnorm).2.2.1
      rw [hsc] at h
      exact h
    refine ⟨hstayβ, ?_⟩
    rw [hβ0_eq]
    exact hβProp.2.2 t (htn.trans (by norm_num))
  have hα0 : α 0 = 0 := by simp only [α, zero_smul]; exact hεInit.1
  have hα'0 : deriv α 0 = y := by
    have h := ActualGeodesicAcceleration.radial_curve_derivative (fun x => χ (ε, x)) y 0
      (by simpa only [zero_smul] using hεInit.2.differentiableAt)
    have hd : jacobian (fun x => χ (ε, x)) 0 = 1 := by
      unfold jacobian; rw [hεInit.2.fderiv]; exact LinearMap.toMatrix'_id
    simpa only [α, zero_smul, hd, Matrix.one_mulVec] using h.deriv
  have hβ0_val : β 0 = 0 := by rw [hβ0_eq]; exact hβProp.1
  have hβ'0_val : deriv β 0 = y := by rw [hβ0_eq]; exact hβProp.2.1
  have heq := hGeoU (g_raw ε) r_det D β α 0
    (fun z hz => ⟨fun a b => (hgRawA a b (ε, z) ⟨hε1, ball_subset_ball hr_det_le (by simpa [mem_ball] using hz)⟩).comp
      (f := fun w : Point => (ε, w)) (x := z) (analyticAt_const.prod analyticAt_id),
      hgRawDet ε hε1 z (by simpa [mem_ball] using hz)⟩)
    isOpen_ball (convex_ball _ _).isPreconnected (mem_ball_self (by norm_num))
    hβDiff hαA.differentiableOn hβOde hαOde (hβ0_val.trans hα0.symm) (hβ'0_val.trans hα'0.symm)
  have h1 := heq (show (1 : ℂ) ∈ D by simp [D, mem_ball]; norm_num)
  simpa only [β, α, one_smul] using h1

private theorem b1_formalMetric_match
    (hJC : T_5_ft14_step_jet_calculus_v1)
    (hPullJets : T_6_3_pullback_metric_jets)
    (hAmpTaylor : T_6_3_amp_coeff_spatial_taylor_slice)
    (hSliceA : T_6_3_spatial_taylor_slice_at_analytic)
    (hAmpDeriv : T_6_amp_coeff_spatial_deriv)
    {N : ℕ} {η₁ r₁ rPt : ℝ}
    {g_raw : ℂ → MetricField} {fromNormal : ℂ → MPt → MPt} {χ : ℂ × Point → Point}
    (hη₁ : 0 < η₁) (hr₁ : 0 < r₁) (hr₁le : r₁ ≤ rPt)
    (hgRawA : ∀ a b, AnalyticOnNhd ℂ (fun u : ℂ × MPt => g_raw u.1 u.2 a b)
      (ball (0 : ℂ) η₁ ×ˢ ball (0 : MPt) rPt))
    (hFromA : AnalyticOnNhd ℂ (fun u : ℂ × MPt => fromNormal u.1 u.2)
      (ball (0 : ℂ) η₁ ×ˢ ball (0 : MPt) r₁))
    (hFrom00 : fromNormal 0 0 = 0)
    (hχA : AnalyticAt ℂ χ (0, 0))
    (hχ00 : χ (0, 0) = 0)
    (hJetEq : ∀ᶠ y in 𝓝 (0 : MPt),
      jetTruncVec N (fun ε => fromNormal ε y) = jetTruncVec N (fun ε => χ (ε, y)))
    (hOffA : ∀ a b, AnalyticOnNhd ℂ
      (fun u : ℂ × Point => pullback (fromNormal u.1) (g_raw u.1) u.2 a b)
      (ball (0 : ℂ) η₁ ×ˢ ball (0 : Point) r₁))
    {H : ℂ → FormalNormalMetric.Metric ℂ} {i j : Index} {d : Index →₀ ℕ}
    (hH : ∀ᶠ ε in 𝓝 (0 : ℂ), ∃ h, H ε =
      ActualMarkedMetricTaylor.matrixTaylor (pullback (fun x => χ (ε, x)) (g_raw ε)) h) :
    ∃ H' : ℂ → FormalNormalMetric.Metric ℂ,
      (∀ᶠ ε in 𝓝 (0 : ℂ), ∃ h, H' ε =
        ActualMarkedMetricTaylor.matrixTaylor (pullback (fromNormal ε) (g_raw ε)) h) ∧
      jetTrunc N (fun ε => MvPowerSeries.coeff d (H ε i j)) =
        jetTrunc N (fun ε => MvPowerSeries.coeff d (H' ε i j)) := by
  classical
  let g_off : ℂ → MetricField := fun ε => pullback (fromNormal ε) (g_raw ε)
  let G : ℂ → MetricField := fun ε => pullback (fun x => χ (ε, x)) (g_raw ε)
  let H' : ℂ → FormalNormalMetric.Metric ℂ := fun ε =>
    if h : ∀ a b, AnalyticAt ℂ (fun x => g_off ε x a b) 0 then
      ActualMarkedMetricTaylor.matrixTaylor (g_off ε) h
    else 0
  have hH'ev : ∀ᶠ ε in 𝓝 (0 : ℂ), ∃ h, H' ε = ActualMarkedMetricTaylor.matrixTaylor (g_off ε) h := by
    filter_upwards [ball_mem_nhds (0 : ℂ) hη₁] with ε hε
    have hεA : ∀ a b, AnalyticAt ℂ (fun x => g_off ε x a b) 0 := fun a b =>
      (hOffA a b (ε, 0) ⟨hε, mem_ball_self hr₁⟩).comp
        (f := fun x : Point => (ε, x)) (x := 0) (analyticAt_const.prod analyticAt_id)
    exact ⟨hεA, by simp only [H', dite_eq_left hεA]⟩
  refine ⟨H', hH'ev, ?_⟩
  have hPull := hPullJets N (fun u => fromNormal u.1 u.2) χ
    (hFromA (0, 0) ⟨mem_ball_self hη₁, mem_ball_self hr₁⟩) hχA hFrom00 hχ00 hJetEq
    g_raw g_raw (min η₁ rPt) (lt_min hη₁ (hr₁.trans_le hr₁le))
    (fun a b => (hgRawA a b).mono (prod_mono (ball_subset_ball (min_le_left _ _))
      (ball_subset_ball (min_le_right _ _))))
    (fun a b => (hgRawA a b).mono (prod_mono (ball_subset_ball (min_le_left _ _))
      (ball_subset_ball (min_le_right _ _))))
    (fun _ _ _ _ => rfl)
  have hGA : AnalyticAt ℂ (fun u : ℂ × Point => G u.1 u.2 i j) (0, 0) := by
    obtain ⟨r_c, hr_c, hball_c⟩ := Metric.eventually_nhds_iff.mp
      (hχA.eventually_analyticAt.and (hχA.continuousAt (isOpen_ball.mem_nhds
        (show χ (0, 0) ∈ ball (0 : Point) rPt by rw [hχ00]; exact mem_ball_self (hr₁.trans_le hr₁le)))))
    let W_c : Set (ℂ × Point) := ball (0 : ℂ) (min η₁ (r_c / 2)) ×ˢ ball (0 : Point) (r_c / 2)
    have hWsub : W_c ⊆ ball ((0 : ℂ), (0 : Point)) r_c := by
      rintro ⟨ε, x⟩ ⟨hε, hx⟩
      simp only [mem_ball, Prod.dist_eq, dist_zero_right, max_lt_iff] at hε hx ⊢
      exact ⟨hε.trans_le ((min_le_right _ _).trans (half_le_self hr_c.le)) |>.trans_le le_rfl,
        hx.trans (half_lt_self hr_c)⟩
    have hWopen : IsOpen W_c := isOpen_ball.prod isOpen_ball
    have h0W : ((0 : ℂ), (0 : Point)) ∈ W_c :=
      ⟨mem_ball_self (lt_min hη₁ (half_pos hr_c)), mem_ball_self (half_pos hr_c)⟩
    have hχOnW : AnalyticOnNhd ℂ χ W_c := fun u hu => (hball_c (hWsub hu)).1
    have hJ (a b : Index) := b1_jacobian_joint χ W_c hWopen hχOnW (0, 0) h0W a b
    have hgc (a b : Index) : AnalyticAt ℂ (fun u : ℂ × Point => g_raw u.1 (χ u) a b) (0, 0) :=
      (hgRawA a b (0, χ (0, 0)) ⟨mem_ball_self hη₁, by
        rw [hχ00]; exact mem_ball_self (hr₁.trans_le hr₁le)⟩).comp
        (f := fun u : ℂ × Point => (u.1, χ u)) (x := (0, 0)) (analyticAt_fst.prod hχA)
    change AnalyticAt ℂ (fun u : ℂ × Point => ∑ b : Index,
      (∑ a : Index, jacobian (fun x => χ (u.1, x)) u.2 a i * g_raw u.1 (χ u) a b) *
        jacobian (fun x => χ (u.1, x)) u.2 b j) (0, 0)
    exact Finset.analyticAt_fun_sum Finset.univ fun b _ =>
      (Finset.analyticAt_fun_sum Finset.univ fun a _ => (hJ a i).fun_mul (hgc a b)).fun_mul (hJ b j)
  let f₁ : ℂ × Point → ℂ := fun u => G u.1 u.2 i j
  let f₂ : ℂ × Point → ℂ := fun u => g_off u.1 u.2 i j
  obtain ⟨r_s, hr_s, hball_s⟩ := Metric.eventually_nhds_iff.mp
    (hGA.eventually_analyticAt.and (hOffA i j (0, 0) ⟨mem_ball_self hη₁, mem_ball_self hr₁⟩).eventually_analyticAt)
  let ρ : ℝ := r_s / 2
  have hρ : 0 < ρ := half_pos hr_s
  have hProdSub : ball (0 : ℂ) ρ ×ˢ ball (0 : Point) ρ ⊆ ball ((0 : ℂ), (0 : Point)) r_s := by
    rintro ⟨ε, x⟩ ⟨hε, hx⟩
    simp only [mem_ball, Prod.dist_eq, dist_zero_right, max_lt_iff] at hε hx ⊢
    exact ⟨hε.trans (half_lt_self hr_s), hx.trans (half_lt_self hr_s)⟩
  have hf₁On : AnalyticOnNhd ℂ f₁ (ball (0 : ℂ) ρ ×ˢ ball (0 : Point) ρ) :=
    fun u hu => (hball_s (hProdSub hu)).1
  have hf₂On : AnalyticOnNhd ℂ f₂ (ball (0 : ℂ) ρ ×ˢ ball (0 : Point) ρ) :=
    fun u hu => (hball_s (hProdSub hu)).2
  have hH1 : (fun ε => MvPowerSeries.coeff d (H ε i j)) =ᶠ[𝓝 (0 : ℂ)]
      (fun ε => MvPowerSeries.coeff d (spatialTaylorSlice f₁ ε)) := by
    filter_upwards [hH, ball_mem_nhds (0 : ℂ) hρ] with ε ⟨h, hHeq⟩ _
    rw [hHeq]
    change MvPowerSeries.coeff d (ActualSpinTaylor.taylor (fun x => f₁ (ε, x)) (h i j)) = _
    rw [hSliceA (h i j)]
  have hH2 : (fun ε => MvPowerSeries.coeff d (H' ε i j)) =ᶠ[𝓝 (0 : ℂ)]
      (fun ε => MvPowerSeries.coeff d (spatialTaylorSlice f₂ ε)) := by
    filter_upwards [hH'ev, ball_mem_nhds (0 : ℂ) hρ] with ε ⟨h, hHeq⟩ _
    rw [hHeq]
    change MvPowerSeries.coeff d (ActualSpinTaylor.taylor (fun x => f₂ (ε, x)) (h i j)) = _
    rw [hSliceA (h i j)]
  rw [hJC.1.2.1 N hH1, hJC.1.2.1 N hH2, hJC.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
  intro m hm
  have hA₁ : AnalyticAt ℂ (fun x => ampTaylorCoeff (fun ε => f₁ (ε, x)) m) 0 :=
    (hAmpDeriv Point (ball (0 : Point) ρ) ρ f₁ isOpen_ball hρ hf₁On).1 m 0 (mem_ball_self hρ)
  have hA₂ : AnalyticAt ℂ (fun x => ampTaylorCoeff (fun ε => f₂ (ε, x)) m) 0 :=
    (hAmpDeriv Point (ball (0 : Point) ρ) ρ f₂ isOpen_ball hρ hf₂On).1 m 0 (mem_ball_self hρ)
  rw [hAmpTaylor isOpen_ball (mem_ball_self hρ) hρ m d f₁ hf₁On hA₁,
      hAmpTaylor isOpen_ball (mem_ball_self hρ) hρ m d f₂ hf₂On hA₂]
  congr 1
  apply ActualSpinTaylor.taylor_germ_eq _ _ hA₁ hA₂
  filter_upwards [hPull] with x hx
  exact ((hJC.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1 N _ _).mp (hx i j).2.2 m hm).symm

private def b1_fromNormal {k : ℕ} (Q : GenerationParam k → ℂ → Matrix Index Index ℂ)
    (χ_lin : (GenerationParam k × ℂ) × Point → Point) (p : GenerationParam k) (ε : ℂ) (x : MPt) :
    MPt :=
  (Q p ε).mulVec (χ_lin ((p, ε), x))

private def b1_rawGeodesic {k : ℕ} (Q : GenerationParam k → ℂ → Matrix Index Index ℂ)
    (γ_lin : (GenerationParam k × ℂ) × (Point × Point × ℂ) → Point)
    (p : GenerationParam k) (ε : ℂ) (x v : Point) (t : ℂ) : Point :=
  (Q p ε).mulVec (γ_lin ((p, ε), (Q p ε)⁻¹.mulVec x, (Q p ε)⁻¹.mulVec v, t))

private def b1_inv_good {k : ℕ} (U_inv V_inv Ω_q : Set ((GenerationParam k × ℂ) × MPt))
    (r_cap : ℝ) (F J_inv : (GenerationParam k × ℂ) × MPt → MPt) :
    Set ((GenerationParam k × ℂ) × MPt) :=
  {v | v ∈ U_inv ∧ v ∈ V_inv ∧ v ∈ Ω_q ∧ v.2 ∈ ball (0 : MPt) r_cap ∧
    J_inv v ∈ ball (0 : MPt) r_cap ∧ (v.1, F v) ∈ V_inv}

private theorem b1_fromNormal_inv_setup {k : ℕ}
    (hParamInv : T_6_2_compact_parameter_inverse)
    {U₀ U₁ : Set (GenerationParam k)} {η_q rPt lam : ℝ}
    {F : (GenerationParam k × ℂ) × MPt → MPt}
    (hK₀ : IsCompact (closure U₀)) (hU₁open : IsOpen U₁) (hU₀U₁ : closure U₀ ⊆ U₁)
    (hη_q : 0 < η_q) (hrPt : 0 < rPt) (hlam : 0 < lam)
    (hFA : AnalyticOnNhd ℂ F ((U₁ ×ˢ ball (0 : ℂ) η_q) ×ˢ ball (0 : MPt) lam))
    (hF0 : ∀ q ∈ U₁ ×ˢ ball (0 : ℂ) η_q, F (q, 0) = 0)
    (hFD0 : ∀ p ∈ U₁, HasFDerivAt (fun x => F ((p, 0), x)) (ContinuousLinearMap.id ℂ MPt) 0) :
    let r_cap : ℝ := min (lam / 2) rPt
    ∃ (U₁' : Set (GenerationParam k)) (η₁ r₁ : ℝ)
      (toNormal : GenerationParam k → ℂ → MPt → MPt),
      IsOpen U₁' ∧ closure U₀ ⊆ U₁' ∧ closure U₁' ⊆ U₁ ∧ IsCompact (closure U₁') ∧
      0 < η₁ ∧ η₁ ≤ η_q ∧ 0 < r₁ ∧ r₁ ≤ r_cap ∧ r₁ ≤ rPt ∧ r₁ ≤ lam / 2 ∧
      AnalyticOnNhd ℂ (fun v : (GenerationParam k × ℂ) × MPt => toNormal v.1.1 v.1.2 v.2)
        ((U₁' ×ˢ ball (0 : ℂ) η₁) ×ˢ ball (0 : MPt) r₁) ∧
      (∀ p ∈ U₁', ∀ ε ∈ ball (0 : ℂ) η₁, ∀ x ∈ ball (0 : MPt) r₁,
        toNormal p ε (F ((p, ε), x)) = x ∧
        F ((p, ε), toNormal p ε x) = x ∧
        toNormal p ε x ∈ ball (0 : MPt) r_cap ∧
        AnalyticAt ℂ (toNormal p ε) (F ((p, ε), x)) ∧
        (fun y : MPt => toNormal p ε (F ((p, ε), y))) =ᶠ[𝓝 x] id ∧
        (fun y : MPt => F ((p, ε), toNormal p ε y)) =ᶠ[𝓝 x] id) := by
  let Ω_q : Set (GenerationParam k × ℂ) := U₁ ×ˢ ball (0 : ℂ) η_q
  obtain ⟨d', hd', hcthick'⟩ := hK₀.exists_cthickening_subset_open hU₁open hU₀U₁
  let U₁' : Set (GenerationParam k) := thickening (d' / 2) (closure U₀)
  have hU₁'open : IsOpen U₁' := isOpen_thickening
  have hU₀U₁' : closure U₀ ⊆ U₁' := self_subset_thickening (half_pos hd') _
  have hU₁'U₁ : closure U₁' ⊆ U₁ :=
    (closure_thickening_subset_cthickening (d' / 2) _).trans
      ((cthickening_mono (half_le_self hd'.le) _).trans hcthick')
  have hK₁' : IsCompact (closure U₁') :=
    isCompact_of_isClosed_isBounded isClosed_closure
      ((hK₀.isBounded.cthickening).subset
        ((closure_thickening_subset_cthickening (d' / 2) _).trans (cthickening_mono (half_le_self hd'.le) _)))
  let C_inv : Set ((GenerationParam k × ℂ) × MPt) :=
    (closure U₁' ×ˢ ({(0 : ℂ)} : Set ℂ)) ×ˢ ({(0 : MPt)} : Set MPt)
  obtain ⟨U_inv, V_inv, J_inv, hUinvOpen, hCUinv, hVinvOpen, hHCinv, _, hJleft, hJright, hJA⟩ :=
    hParamInv F C_inv ((hK₁'.prod isCompact_singleton).prod isCompact_singleton)
      (by
        rintro ⟨⟨p1, ε1⟩, x1⟩ ⟨⟨_, hε1⟩, hx1⟩ ⟨⟨p2, ε2⟩, x2⟩ ⟨⟨_, hε2⟩, hx2⟩ heq
        rw [mem_singleton_iff] at hε1 hε2 hx1 hx2; subst hε1; subst hε2; subst hx1; subst hx2
        have hp : p1 = p2 := congrArg (fun z => z.1.1) heq
        subst hp; rfl)
      (by
        rintro ⟨⟨p, ε⟩, x⟩ ⟨⟨hp, hε⟩, hx⟩
        rw [mem_singleton_iff] at hε hx; subst hε; subst hx
        exact hFA ((p, 0), 0) ⟨⟨hU₁'U₁ hp, mem_ball_self hη_q⟩, mem_ball_self hlam⟩)
      (by
        rintro ⟨⟨p, ε⟩, x⟩ ⟨⟨hp, hε⟩, hx⟩
        rw [mem_singleton_iff] at hε hx; subst hε; subst hx
        exact ⟨ContinuousLinearEquiv.refl ℂ MPt, hFD0 p (hU₁'U₁ hp)⟩)
  let r_cap : ℝ := min (lam / 2) rPt
  have hr_cap : 0 < r_cap := lt_min (half_pos hlam) hrPt
  let Ω_ball : Set ((GenerationParam k × ℂ) × MPt) := Ω_q ×ˢ ball (0 : MPt) lam
  have hΩballOpen : IsOpen Ω_ball := (hU₁open.prod isOpen_ball).prod isOpen_ball
  let W_prod := b1_inv_good U_inv V_inv Ω_ball r_cap F J_inv
  have hWprodOpen : IsOpen W_prod := by
    rw [isOpen_iff_mem_nhds]
    intro v hv
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hv
    have e1 : ∀ᶠ w in 𝓝 v, w ∈ U_inv := hUinvOpen.mem_nhds h1
    have e2 : ∀ᶠ w in 𝓝 v, w ∈ V_inv := hVinvOpen.mem_nhds h2
    have e3 : ∀ᶠ w in 𝓝 v, w ∈ Ω_ball := hΩballOpen.mem_nhds h3
    have e4 : ∀ᶠ w in 𝓝 v, w.2 ∈ ball (0 : MPt) r_cap :=
      continuousAt_snd (isOpen_ball.mem_nhds h4)
    have e5 : ∀ᶠ w in 𝓝 v, J_inv w ∈ ball (0 : MPt) r_cap :=
      (hJA v h2).continuousAt (isOpen_ball.mem_nhds h5)
    have e6 : ∀ᶠ w in 𝓝 v, (w.1, F w) ∈ V_inv :=
      (continuousAt_fst.prodMk (hFA v h3).continuousAt) (hVinvOpen.mem_nhds h6)
    filter_upwards [e1, e2, e3, e4, e5, e6] with w a1 a2 a3 a4 a5 a6
    exact ⟨a1, a2, a3, a4, a5, a6⟩
  have hCsubWprod : ∀ p ∈ closure U₁', ((p, (0 : ℂ)), (0 : MPt)) ∈ W_prod := by
    intro p hp
    have hq : (p, (0 : ℂ)) ∈ Ω_q := ⟨hU₁'U₁ hp, mem_ball_self hη_q⟩
    have hH0 : ((p, (0 : ℂ)), F ((p, 0), 0)) = ((p, (0 : ℂ)), (0 : MPt)) :=
      Prod.ext rfl (hF0 (p, 0) hq)
    have hmemU : ((p, (0 : ℂ)), (0 : MPt)) ∈ U_inv := hCUinv ⟨⟨hp, rfl⟩, rfl⟩
    have hmemV : ((p, (0 : ℂ)), (0 : MPt)) ∈ V_inv := by
      rw [← hH0]; exact hHCinv ⟨((p, 0), 0), ⟨⟨hp, rfl⟩, rfl⟩, rfl⟩
    have hJ0 : J_inv ((p, 0), 0) = 0 := by rw [← hH0]; exact hJleft ((p, 0), 0) hmemU
    exact ⟨hmemU, hmemV, ⟨hq, mem_ball_self hlam⟩, mem_ball_self hr_cap,
      by rw [hJ0]; exact mem_ball_self hr_cap, by rw [hH0]; exact hmemV⟩
  let reassoc : GenerationParam k × ℂ × MPt → (GenerationParam k × ℂ) × MPt :=
    fun z => ((z.1, z.2.1), z.2.2)
  have hPreOpen : IsOpen (reassoc ⁻¹' W_prod) :=
    hWprodOpen.preimage ((continuous_fst.prodMk (continuous_fst.comp continuous_snd)).prodMk
      (continuous_snd.comp continuous_snd))
  have hSubPre : closure U₁' ×ˢ ({((0 : ℂ), (0 : MPt))} : Set (ℂ × MPt)) ⊆ reassoc ⁻¹' W_prod := by
    rintro ⟨p, ⟨ε, x⟩⟩ ⟨hp, hεx⟩
    rw [mem_singleton_iff] at hεx
    rcases Prod.ext_iff.mp hεx with ⟨hε, hx⟩
    dsimp only at hε hx
    subst hε; subst hx
    exact hCsubWprod p hp
  obtain ⟨_, V_rad, _, hVradOpen, hKrad, h0rad, hProdSub⟩ :=
    generalized_tube_lemma hK₁' (isCompact_singleton (x := ((0 : ℂ), (0 : MPt)))) hPreOpen hSubPre
  obtain ⟨ρ_rad, hρ_rad, hρ_ball⟩ := Metric.isOpen_iff.mp hVradOpen (0, 0) (h0rad (mem_singleton _))
  let η₁ : ℝ := min η_q (ρ_rad / 2)
  let r₁ : ℝ := min r_cap (ρ_rad / 2)
  have hη₁ : 0 < η₁ := lt_min hη_q (half_pos hρ_rad)
  have hr₁ : 0 < r₁ := lt_min hr_cap (half_pos hρ_rad)
  have hProdInW : ∀ p ∈ U₁', ∀ ε ∈ ball (0 : ℂ) η₁, ∀ x ∈ ball (0 : MPt) r₁,
      ((p, ε), x) ∈ W_prod := by
    intro p hp ε hε x hx
    have hεn : ‖ε‖ < ρ_rad := (show ‖ε‖ < η₁ by simpa [mem_ball] using hε).trans_le
      ((min_le_right _ _).trans (half_le_self hρ_rad.le))
    have hxn : ‖x‖ < ρ_rad := (show ‖x‖ < r₁ by simpa [mem_ball] using hx).trans_le
      ((min_le_right _ _).trans (half_le_self hρ_rad.le))
    have hmem : (p, (ε, x)) ∈ reassoc ⁻¹' W_prod :=
      hProdSub ⟨hKrad (subset_closure hp), hρ_ball (by
        simp only [mem_ball, Prod.dist_eq, dist_zero_right, max_lt_iff]; exact ⟨hεn, hxn⟩)⟩
    exact hmem
  let toNormal : GenerationParam k → ℂ → MPt → MPt := fun p ε x => J_inv ((p, ε), x)
  refine ⟨U₁', η₁, r₁, toNormal, hU₁'open, hU₀U₁', hU₁'U₁, hK₁',
    hη₁, min_le_left _ _, hr₁, min_le_left _ _, (min_le_left _ _).trans (min_le_right _ _),
    (min_le_left _ _).trans (min_le_left _ _),
    fun v hv => hJA v (hProdInW v.1.1 hv.1.1 v.1.2 hv.1.2 v.2 hv.2).2.1, ?_⟩
  intro p hp ε hε x hx
  have hv := hProdInW p hp ε hε x hx
  refine ⟨hJleft ((p, ε), x) hv.1, hJright ((p, ε), x) hv.2.1, hv.2.2.2.2.1,
    (hJA ((p, ε), F ((p, ε), x)) hv.2.2.2.2.2).comp (f := fun y : MPt => ((p, ε), y))
      (x := F ((p, ε), x)) (analyticAt_const.prod analyticAt_id), ?_, ?_⟩
  · have hmem : ∀ᶠ y in 𝓝 x, ((p, ε), y) ∈ U_inv :=
      (continuousAt_const.prodMk continuousAt_id) (hUinvOpen.mem_nhds hv.1)
    filter_upwards [hmem] with y hy; exact hJleft ((p, ε), y) hy
  · have hmem : ∀ᶠ y in 𝓝 x, ((p, ε), y) ∈ V_inv :=
      (continuousAt_const.prodMk continuousAt_id) (hVinvOpen.mem_nhds hv.2.1)
    filter_upwards [hmem] with y hy; exact hJright ((p, ε), y) hy

private theorem b1_g_off_core {k : ℕ}
    {U U₁ U₁' : Set (GenerationParam k)} {η η_q η₁ rPt r_lin R_0 lam r₁ : ℝ}
    {g_raw : GenerationParam k → ℂ → MetricField}
    {Q : GenerationParam k → ℂ → Matrix Index Index ℂ}
    {γ_lin : (GenerationParam k × ℂ) × (Point × Point × ℂ) → Point}
    {toNormal : GenerationParam k → ℂ → MPt → MPt}
    (hU₁open : IsOpen U₁) (hU₁U : closure U₁ ⊆ U) (hU₁'U₁ : closure U₁' ⊆ U₁)
    (hη_q : 0 < η_q) (hη_q_le : η_q ≤ η) (hη₁ : 0 < η₁) (hη₁_le : η₁ ≤ η_q)
    (hrPt : 0 < rPt) (h2r_lin : 2 * r_lin ≤ rPt) (hR_0 : 0 < R_0) (hlam : 0 < lam)
    (hr₁ : 0 < r₁) (hr₁le_rPt : r₁ ≤ rPt) (hr₁le_lam2 : r₁ ≤ lam / 2)
    (hgRawA : ∀ a₁ b₁, AnalyticOnNhd ℂ
      (fun v : GenerationParam k × ℂ × MPt => g_raw v.1 v.2.1 v.2.2 a₁ b₁)
      (U ×ˢ (ball (0 : ℂ) η ×ˢ ball (0 : MPt) rPt)))
    (hSymmAll : ∀ p ∈ U, ∀ ε ∈ ball (0 : ℂ) η, ∀ x ∈ ball (0 : MPt) rPt,
      ∀ i j, g_raw p ε x i j = g_raw p ε x j i)
    (hFlat0 : ∀ p ∈ U, ∀ x ∈ ball (0 : MPt) rPt, g_raw p 0 x = FixedTangent.metric)
    (hQ0 : ∀ p ∈ U₁, Q p 0 = 1)
    (hQprops : ∀ p ∈ U₁, ∀ ε ∈ ball (0 : ℂ) η_q, (Q p ε).det ≠ 0 ∧
      (Q p ε).transpose * g_raw p ε 0 * Q p ε = FixedTangent.metric ∧
      ∀ x : Point, ‖(Q p ε).mulVec x‖ ≤ 2 * ‖x‖ ∧ ‖(Q p ε)⁻¹.mulVec x‖ ≤ 2 * ‖x‖)
    (hgLin0 : ∀ p ∈ U₁, ∀ x ∈ ball (0 : Point) r_lin,
      pullback (Q p 0).mulVec (g_raw p 0) x = FixedTangent.metric)
    (hgLinProps : ∀ p ∈ U₁, ∀ ε ∈ ball (0 : ℂ) η_q,
      pullback (Q p ε).mulVec (g_raw p ε) 0 = FixedTangent.metric ∧
      ∀ x ∈ ball (0 : Point) r_lin,
        (∀ i j, pullback (Q p ε).mulVec (g_raw p ε) x i j = pullback (Q p ε).mulVec (g_raw p ε) x j i) ∧
        (pullback (Q p ε).mulVec (g_raw p ε) x).det ≠ 0)
    (hγLinGeo : ∀ q ∈ U₁ ×ˢ ball (0 : ℂ) η_q,
      IsGeodesicFlowOn (pullback (Q q.1 q.2).mulVec (g_raw q.1 q.2)) R_0 lam 2
        (fun x k t => γ_lin (q, x, k, t)) ∧
      ∀ (x k : Point) (t : ℂ), ‖x‖ < R_0 → ‖k‖ < lam → ‖t‖ < 2 → ‖γ_lin (q, x, k, t)‖ < r_lin)
    (hχLinA : AnalyticOnNhd ℂ (fun v : (GenerationParam k × ℂ) × Point => γ_lin (v.1, 0, v.2, 1))
      ((U₁ ×ˢ ball (0 : ℂ) η_q) ×ˢ ball (0 : Point) lam))
    (hχProps : ∀ q ∈ U₁ ×ˢ ball (0 : ℂ) η_q,
      γ_lin (q, 0, 0, 1) = 0 ∧
      HasFDerivAt (fun x => γ_lin (q, 0, x, 1)) (ContinuousLinearMap.id ℂ Point) 0 ∧
      (∀ x : Point, ‖x‖ < lam / 2 → (pullback (fun y => γ_lin (q, 0, y, 1))
        (pullback (Q q.1 q.2).mulVec (g_raw q.1 q.2)) x).det ≠ 0 →
        ∀ m : Index, (∑ a : Index, ∑ b : Index,
          connection (pullback (fun y => γ_lin (q, 0, y, 1)) (pullback (Q q.1 q.2).mulVec (g_raw q.1 q.2)))
            (ordinaryMetricInverse (pullback (fun y => γ_lin (q, 0, y, 1))
              (pullback (Q q.1 q.2).mulVec (g_raw q.1 q.2)))) x a b m * x a * x b) = 0))
    (hFromA : AnalyticOnNhd ℂ
      (fun v : (GenerationParam k × ℂ) × MPt =>
        b1_fromNormal Q (fun w => γ_lin (w.1, 0, w.2, 1)) v.1.1 v.1.2 v.2)
      ((U₁ ×ˢ ball (0 : ℂ) η_q) ×ˢ ball (0 : MPt) lam))
    (hFrom0 : ∀ q ∈ U₁ ×ˢ ball (0 : ℂ) η_q,
      b1_fromNormal Q (fun w => γ_lin (w.1, 0, w.2, 1)) q.1 q.2 0 = 0)
    (hToA : AnalyticOnNhd ℂ (fun v : (GenerationParam k × ℂ) × MPt => toNormal v.1.1 v.1.2 v.2)
      ((U₁' ×ˢ ball (0 : ℂ) η₁) ×ˢ ball (0 : MPt) r₁))
    (hInvProps : ∀ p ∈ U₁', ∀ ε ∈ ball (0 : ℂ) η₁, ∀ x ∈ ball (0 : MPt) r₁,
      toNormal p ε (b1_fromNormal Q (fun w => γ_lin (w.1, 0, w.2, 1)) p ε x) = x ∧
      b1_fromNormal Q (fun w => γ_lin (w.1, 0, w.2, 1)) p ε (toNormal p ε x) = x ∧
      toNormal p ε x ∈ ball (0 : MPt) (min (lam / 2) rPt) ∧
      AnalyticAt ℂ (toNormal p ε) (b1_fromNormal Q (fun w => γ_lin (w.1, 0, w.2, 1)) p ε x) ∧
      (fun y : MPt => toNormal p ε (b1_fromNormal Q (fun w => γ_lin (w.1, 0, w.2, 1)) p ε y)) =ᶠ[𝓝 x] id ∧
      (fun y : MPt => b1_fromNormal Q (fun w => γ_lin (w.1, 0, w.2, 1)) p ε (toNormal p ε y)) =ᶠ[𝓝 x] id) :
    let χ_lin : (GenerationParam k × ℂ) × Point → Point := fun w => γ_lin (w.1, 0, w.2, 1)
    let fromNormal := b1_fromNormal Q χ_lin
    let g_off : GenerationParam k → ℂ → MetricField := fun p ε => pullback (fromNormal p ε) (g_raw p ε)
    (∀ i j : Index, AnalyticOnNhd ℂ
      (fun v : (GenerationParam k × ℂ) × Point => g_off v.1.1 v.1.2 v.2 i j)
      ((U₁' ×ˢ ball (0 : ℂ) η₁) ×ˢ ball (0 : Point) r₁)) ∧
    (∀ p ∈ U₁', ∀ x ∈ ball (0 : Point) r₁,
      g_off p 0 x = FixedTangent.metric ∧ fromNormal p 0 x = x ∧ toNormal p 0 x = x) ∧
    (∀ p ∈ U₁', ∀ ε ∈ ball (0 : ℂ) η₁,
      IsMarkedRadialNormalOn (g_off p ε) r₁ ∧
      fromNormal p ε 0 = 0 ∧ toNormal p ε 0 = 0 ∧
      (∀ x ∈ ball (0 : MPt) r₁,
        toNormal p ε (fromNormal p ε x) = x ∧ fromNormal p ε (toNormal p ε x) = x) ∧
      (∀ x ∈ ball (0 : MPt) r₁, ∀ i j : Index,
        pullback (fromNormal p ε) (g_raw p ε) x i j = g_off p ε x i j ∧
        pullback (toNormal p ε) (g_off p ε) x i j = g_raw p ε x i j)) := by
  let Ω_q : Set (GenerationParam k × ℂ) := U₁ ×ˢ ball (0 : ℂ) η_q
  let χ_lin : (GenerationParam k × ℂ) × Point → Point := fun w => γ_lin (w.1, 0, w.2, 1)
  let fromNormal := b1_fromNormal Q χ_lin
  let g_lin : GenerationParam k → ℂ → MetricField := fun p ε => pullback (Q p ε).mulVec (g_raw p ε)
  let g_off : GenerationParam k → ℂ → MetricField := fun p ε => pullback (fromNormal p ε) (g_raw p ε)
  let r_cap : ℝ := min (lam / 2) rPt
  have hr_cap : 0 < r_cap := lt_min (half_pos hlam) hrPt
  have hgOffEq : ∀ p ∈ U₁', ∀ ε ∈ ball (0 : ℂ) η₁, ∀ x ∈ ball (0 : MPt) r_cap,
      g_off p ε x = pullback (fun y => χ_lin ((p, ε), y)) (g_lin p ε) x := by
    intro p hp ε hε x hx
    have hq : (p, ε) ∈ Ω_q := ⟨hU₁'U₁ (subset_closure hp), ball_subset_ball hη₁_le hε⟩
    have hχd : DifferentiableAt ℂ (fun y => χ_lin ((p, ε), y)) x :=
      ((hχLinA ((p, ε), x) ⟨hq, ball_subset_ball ((min_le_left _ _).trans (half_le_self hlam.le)) hx⟩).comp
        (f := fun y : Point => ((p, ε), y)) (x := x) (analyticAt_const.prod analyticAt_id)).differentiableAt
    exact b1_pullback_comp_linear (Q p ε) (fun y => χ_lin ((p, ε), y)) (g_raw p ε) x hχd
  have hgOffA : ∀ i j : Index, AnalyticOnNhd ℂ
      (fun v : (GenerationParam k × ℂ) × Point => g_off v.1.1 v.1.2 v.2 i j)
      ((U₁' ×ˢ ball (0 : ℂ) η₁) ×ˢ ball (0 : Point) r₁) := by
    intro i j v hv
    have hq : v.1 ∈ Ω_q := ⟨hU₁'U₁ (subset_closure hv.1.1), ball_subset_ball hη₁_le hv.1.2⟩
    have hvLam : v ∈ Ω_q ×ˢ ball (0 : MPt) lam :=
      ⟨hq, ball_subset_ball (hr₁le_lam2.trans (half_le_self hlam.le)) hv.2⟩
    have hJ := fun a₁ b₁ =>
      b1_jacobian_joint (fun w : (GenerationParam k × ℂ) × MPt => fromNormal w.1.1 w.1.2 w.2)
        (Ω_q ×ˢ ball (0 : MPt) lam) ((hU₁open.prod isOpen_ball).prod isOpen_ball) hFromA v hvLam a₁ b₁
    have hFx_mem : fromNormal v.1.1 v.1.2 v.2 ∈ ball (0 : MPt) rPt := by
      have hχin : ‖χ_lin v‖ < r_lin :=
        (hγLinGeo v.1 hq).2 0 v.2 1 (by simpa using hR_0) (by simpa [mem_ball] using hvLam.2) (by norm_num)
      simp only [mem_ball, dist_zero_right]
      exact ((hQprops v.1.1 hq.1 v.1.2 hq.2).2.2 (χ_lin v)).1.trans_lt (by linarith)
    have hgc (a₁ b₁ : Index) :
        AnalyticAt ℂ (fun w : (GenerationParam k × ℂ) × Point =>
          g_raw w.1.1 w.1.2 (fromNormal w.1.1 w.1.2 w.2) a₁ b₁) v :=
      (hgRawA a₁ b₁ (v.1.1, v.1.2, fromNormal v.1.1 v.1.2 v.2)
        ⟨hU₁U (subset_closure hq.1), ball_subset_ball hη_q_le hq.2, hFx_mem⟩).comp
        (f := fun w : (GenerationParam k × ℂ) × Point => (w.1.1, w.1.2, fromNormal w.1.1 w.1.2 w.2))
        (x := v)
        ((analyticAt_fst.comp analyticAt_fst).prod
          ((analyticAt_snd.comp analyticAt_fst).prod (hFromA v hvLam)))
    have hpullEq : (fun w : (GenerationParam k × ℂ) × Point => g_off w.1.1 w.1.2 w.2 i j) =
        fun w => ∑ b₁ : Index,
          (∑ a₁ : Index, jacobian (fromNormal w.1.1 w.1.2) w.2 a₁ i *
            g_raw w.1.1 w.1.2 (fromNormal w.1.1 w.1.2 w.2) a₁ b₁) *
            jacobian (fromNormal w.1.1 w.1.2) w.2 b₁ j :=
      funext fun w => by simp only [g_off, pullback, Matrix.mul_apply, Matrix.transpose_apply]
    rw [hpullEq]
    exact Finset.analyticAt_fun_sum Finset.univ fun b₁ _ =>
      (Finset.analyticAt_fun_sum Finset.univ fun a₁ _ => (hJ a₁ i).fun_mul (hgc a₁ b₁)).fun_mul (hJ b₁ j)
  have hFlatAll : ∀ p ∈ U₁', ∀ x ∈ ball (0 : Point) r₁,
      g_off p 0 x = FixedTangent.metric ∧ fromNormal p 0 x = x ∧ toNormal p 0 x = x := by
    intro p hp x hx
    have hq : (p, (0 : ℂ)) ∈ Ω_q := ⟨hU₁'U₁ (subset_closure hp), mem_ball_self hη_q⟩
    have hfromId : ∀ y ∈ ball (0 : Point) r₁, fromNormal p 0 y = y := fun y hy => by
      change (Q p 0).mulVec (χ_lin ((p, 0), y)) = y
      rw [hQ0 p hq.1, Matrix.one_mulVec]
      exact b1_geodesic_flat_const (hgLin0 p hq.1) (hγLinGeo (p, 0) hq).1 (hγLinGeo (p, 0) hq).2 hR_0 y
        ((show ‖y‖ < r₁ by simpa [mem_ball] using hy).trans_le (hr₁le_lam2.trans (half_le_self hlam.le)))
    have hfromx : fromNormal p 0 x = x := hfromId x hx
    have htox : toNormal p 0 x = x := by
      have h : toNormal p 0 (fromNormal p 0 x) = x := (hInvProps p hp 0 (mem_ball_self hη₁) x hx).1
      rwa [hfromx] at h
    have hg0x : g_off p 0 x = FixedTangent.metric := by
      have hev : fromNormal p 0 =ᶠ[𝓝 x] id := by
        filter_upwards [isOpen_ball.mem_nhds hx] with y hy; exact hfromId y hy
      have hJ1 : jacobian (fromNormal p 0) x = 1 := by
        unfold jacobian; rw [hev.fderiv_eq, (hasFDerivAt_id x).fderiv]; exact LinearMap.toMatrix'_id
      unfold g_off pullback
      rw [hJ1, hfromx, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]
      exact hFlat0 p (hU₁U (subset_closure hq.1)) x (ball_subset_ball hr₁le_rPt hx)
    exact ⟨hg0x, hfromx, htox⟩
  refine ⟨hgOffA, hFlatAll, ?_⟩
  intro p hp ε hε
  have hq : (p, ε) ∈ Ω_q := ⟨hU₁'U₁ (subset_closure hp), ball_subset_ball hη₁_le hε⟩
  have hF0 : fromNormal p ε 0 = 0 := hFrom0 (p, ε) hq
  have hT0 : toNormal p ε 0 = 0 := by
    have h : toNormal p ε (fromNormal p ε 0) = 0 := (hInvProps p hp ε hε 0 (mem_ball_self hr₁)).1
    rwa [hF0] at h
  have hInv : ∀ x ∈ ball (0 : MPt) r₁,
      toNormal p ε (fromNormal p ε x) = x ∧ fromNormal p ε (toNormal p ε x) = x := fun x hx =>
    ⟨(hInvProps p hp ε hε x hx).1, (hInvProps p hp ε hε x hx).2.1⟩
  have hDet : ∀ x ∈ ball (0 : MPt) r₁, (g_off p ε x).det ≠ 0 := by
    intro x hx
    have hχin : χ_lin ((p, ε), x) ∈ ball (0 : Point) r_lin := by
      simp only [mem_ball, dist_zero_right]
      exact (hγLinGeo (p, ε) hq).2 0 x 1 (by simpa using hR_0)
        ((show ‖x‖ < r₁ by simpa [mem_ball] using hx).trans_le (hr₁le_lam2.trans (half_le_self hlam.le)))
        (by norm_num)
    have hg_det : (g_raw p ε (fromNormal p ε x)).det ≠ 0 :=
      (ActualLCTransformation.pullback_det_factors (Q p ε).mulVec (g_raw p ε) _
        ((hgLinProps p hq.1 ε hq.2).2 _ hχin).2).2
    have hJdet : (jacobian (fromNormal p ε) x).det ≠ 0 := by
      have hFd : DifferentiableAt ℂ (fromNormal p ε) x :=
        ((hFromA ((p, ε), x) ⟨hq, ball_subset_ball (hr₁le_lam2.trans (half_le_self hlam.le)) hx⟩).comp
          (f := fun y : MPt => ((p, ε), y)) (x := x) (analyticAt_const.prod analyticAt_id)).differentiableAt
      have hTd : DifferentiableAt ℂ (toNormal p ε) (fromNormal p ε x) :=
        (hInvProps p hp ε hε x hx).2.2.2.1.differentiableAt
      have hd : HasFDerivAt (fun y => toNormal p ε (fromNormal p ε y))
          ((fderiv ℂ (toNormal p ε) (fromNormal p ε x)).comp (fderiv ℂ (fromNormal p ε) x)) x :=
        hTd.hasFDerivAt.comp x hFd.hasFDerivAt
      have hid := (hd.congr_of_eventuallyEq (hInvProps p hp ε hε x hx).2.2.2.2.1.symm).unique (hasFDerivAt_id x)
      have hmul : jacobian (toNormal p ε) (fromNormal p ε x) * jacobian (fromNormal p ε) x = 1 := by
        unfold jacobian
        rw [← LinearMap.toMatrix'_comp]
        change LinearMap.toMatrix' ((fderiv ℂ (toNormal p ε) (fromNormal p ε x)).comp
          (fderiv ℂ (fromNormal p ε) x)).toLinearMap = 1
        rw [hid]
        exact LinearMap.toMatrix'_id
      have hdet1 := congrArg Matrix.det hmul
      rw [Matrix.det_mul, Matrix.det_one] at hdet1
      exact right_ne_zero_of_mul (by rw [hdet1]; exact one_ne_zero)
    unfold g_off pullback
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
    exact mul_ne_zero (mul_ne_zero hJdet hg_det) hJdet
  have hgOff0 : g_off p ε 0 = FixedTangent.metric := by
    rw [hgOffEq p hp ε hε 0 (mem_ball_self hr_cap)]
    unfold pullback
    have hJ1 : jacobian (fun y => χ_lin ((p, ε), y)) 0 = 1 := by
      unfold jacobian; rw [(hχProps (p, ε) hq).2.1.fderiv]; exact LinearMap.toMatrix'_id
    dsimp only [χ_lin, g_lin]
    rw [hJ1, (hχProps (p, ε) hq).1, (hgLinProps p hq.1 ε hq.2).1,
      Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]
  have hMarked : IsMarkedRadialNormalOn (g_off p ε) r₁ := by
    refine ⟨hr₁, hgOff0, fun x hx => ?_⟩
    have hFx_in : fromNormal p ε x ∈ ball (0 : MPt) rPt := by
      have hχin : ‖χ_lin ((p, ε), x)‖ < r_lin :=
        (hγLinGeo (p, ε) hq).2 0 x 1 (by simpa using hR_0)
          ((show ‖x‖ < r₁ by simpa [mem_ball] using hx).trans_le (hr₁le_lam2.trans (half_le_self hlam.le)))
          (by norm_num)
      simp only [mem_ball, dist_zero_right]
      exact ((hQprops p hq.1 ε hq.2).2.2 _).1.trans_lt (by linarith)
    refine ⟨fun i j => (hgOffA i j ((p, ε), x) ⟨⟨hp, hε⟩, hx⟩).comp
      (f := fun y : Point => ((p, ε), y)) (x := x) (analyticAt_const.prod analyticAt_id),
      hDet x hx,
      ActualNonlinearMetricPullback.pullback_symmetric_at (fromNormal p ε) (g_raw p ε) x
        (hSymmAll p (hU₁U (subset_closure hq.1)) ε (ball_subset_ball hη_q_le hq.2) _ hFx_in), ?_⟩
    intro m
    have hr1cap : r₁ ≤ r_cap := le_min hr₁le_lam2 hr₁le_rPt
    have hevEq : g_off p ε =ᶠ[𝓝 x] pullback (fun y => χ_lin ((p, ε), y)) (g_lin p ε) := by
      filter_upwards [isOpen_ball.mem_nhds (ball_subset_ball hr1cap hx)] with y hy
      exact hgOffEq p hp ε hε y hy
    have hdetLin : (pullback (fun y => χ_lin ((p, ε), y)) (g_lin p ε) x).det ≠ 0 := by
      rw [← hgOffEq p hp ε hε x (ball_subset_ball hr1cap hx)]; exact hDet x hx
    have hrad := (hχProps (p, ε) hq).2.2 x
      ((show ‖x‖ < r₁ by simpa [mem_ball] using hx).trans_le hr₁le_lam2) hdetLin m
    have hcon : ∀ a b, connection (g_off p ε) (ordinaryMetricInverse (g_off p ε)) x a b m =
        connection (pullback (fun y => χ_lin ((p, ε), y)) (g_lin p ε))
          (ordinaryMetricInverse (pullback (fun y => χ_lin ((p, ε), y)) (g_lin p ε))) x a b m :=
      fun a b => b1_connection_congr_nhds hevEq a b m
    simp_rw [hcon]
    exact hrad
  refine ⟨hMarked, hF0, hT0, hInv, fun x hx i j => ⟨rfl, ?_⟩⟩
  have hTd : DifferentiableAt ℂ (toNormal p ε) x :=
    ((hToA ((p, ε), x) ⟨⟨hp, hε⟩, hx⟩).comp (f := fun y : MPt => ((p, ε), y)) (x := x)
      (analyticAt_const.prod analyticAt_id)).differentiableAt
  have hFd : DifferentiableAt ℂ (fromNormal p ε) (toNormal p ε x) :=
    ((hFromA ((p, ε), toNormal p ε x) ⟨hq,
      ball_subset_ball ((min_le_left _ _).trans (half_le_self hlam.le)) (hInvProps p hp ε hε x hx).2.2.1⟩).comp
      (f := fun y : MPt => ((p, ε), y)) (x := toNormal p ε x)
      (analyticAt_const.prod analyticAt_id)).differentiableAt
  exact congrArg (fun M : Matrix Index Index ℂ => M i j)
    (b1_pullback_inverse_eq (fromNormal p ε) (toNormal p ε) (g_raw p ε) x hTd hFd
      (hInvProps p hp ε hε x hx).2.2.2.2.2)

theorem S_5_9_offshell_normal_dev_v1_v1
    (hSqrt : T_5_9_offshell_metric_sqrt_v1)
    (hGeoFam : T_4_2_family_geodesic_flow)
    (hGeoU : T_4_2_geodesic_unique)
    (hJC : T_5_ft14_step_jet_calculus_v1)
    (hParamInv : T_6_2_compact_parameter_inverse)
    (hReadFM : T_6_2_transcript_readout_formal_metric)
    (hAmpTaylor : T_6_3_amp_coeff_spatial_taylor_slice)
    (hPullJets : T_6_3_pullback_metric_jets)
    (hSliceA : T_6_3_spatial_taylor_slice_at_analytic)
    (hAmpDeriv : T_6_amp_coeff_spatial_deriv)
    (hCompCong : T_6_jet_multivariate_comp_congruent) :
    T_5_9_offshell_normal_dev_v1 := by
  intro k N P a E U U₀ δ R rPt rDir η hP ha hE hM hU₀ hK₀ hU₀U hUnif
  let g_raw : GenerationParam k → ℂ → MetricField := fun p => (E.readout N p).lift.rawMetric
  have hUbase : U ⊆ a.base := hUnif.2.1
  have hrPt : 0 < rPt := hUnif.2.2.2.2.2.1
  have hStage := hUnif.2.2.2.2.2.2.2.2.1
  have hRad := hUnif.2.2.2.2.2.2.2.2.2.1
  have hgRawA := hUnif.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  -- Step 1: Symmetric pre-conjugation `Q` and exact-marked `g_lin`
  obtain ⟨U₁, η_q, r_lin, B_lin, Q, hU₁open, hU₀U₁, hU₁U, _,
      hη_q, hη_q_le, hr_lin, h2r_lin, _, hSymmAll, hFlat0,
      hQA, hQinvA, hQ0, hQjet, hQprops, hgLinA, hgLin0, hgLinProps⟩ :=
    hSqrt hP ha hE hM hU₀ hK₀ hU₀U hUnif
  let g_lin : GenerationParam k → ℂ → MetricField := fun p ε => pullback (Q p ε).mulVec (g_raw p ε)
  -- Step 2: Geodesic flow `γ_lin` for `g_lin` on `Ω_q = U₁ ×ˢ ball 0 η_q`, rescaled to `T = 2 > 1`
  obtain ⟨R_0, T_0, hR_0, _, hT_0, hGeoFn⟩ := hGeoFam r_lin B_lin 1 1 hr_lin zero_lt_one zero_lt_one
  let Ω_q : Set (GenerationParam k × ℂ) := U₁ ×ˢ ball (0 : ℂ) η_q
  obtain ⟨γ₀, hγ₀A, hγ₀Prop⟩ := hGeoFn (GenerationParam k × ℂ) Ω_q
    (fun v => g_lin v.1.1 v.1.2 v.2) (hU₁open.prod isOpen_ball) hgLinA
    (fun v hv => (hgLinProps v.1.1 hv.1.1 v.1.2 hv.1.2).2 v.2 hv.2)
  let lam : ℝ := min 1 (T_0 / 2)
  have hlam : 0 < lam := lt_min zero_lt_one (half_pos hT_0)
  have h2lam : 2 * lam ≤ T_0 := by have h : lam ≤ T_0 / 2 := min_le_right _ _; linarith
  let c : ℂ := ((lam : ℝ) : ℂ)
  let ci : ℂ := ((lam⁻¹ : ℝ) : ℂ)
  let γ_lin : (GenerationParam k × ℂ) × (Point × Point × ℂ) → Point :=
    fun v => γ₀ (v.1, v.2.1, ci • v.2.2.1, c * v.2.2.2)
  have hγLinA : AnalyticOnNhd ℂ γ_lin (Ω_q ×ˢ flowDom R_0 lam 2) := by
    intro v hv
    have hmapv : (v.1, v.2.1, ci • v.2.2.1, c * v.2.2.2) ∈ Ω_q ×ˢ flowDom R_0 1 T_0 := by
      refine ⟨hv.1, hv.2.1, ?_, ?_⟩
      · rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hlam.le)]
        calc lam⁻¹ * ‖v.2.2.1‖ < lam⁻¹ * lam := mul_lt_mul_of_pos_left hv.2.2.1 (inv_pos.mpr hlam)
          _ = 1 := inv_mul_cancel₀ hlam.ne'
      · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hlam.le]
        calc lam * ‖v.2.2.2‖ < lam * 2 := mul_lt_mul_of_pos_left hv.2.2.2 hlam
          _ = 2 * lam := by ring
          _ ≤ T_0 := h2lam
    exact (hγ₀A _ hmapv).comp
      (f := fun w : (GenerationParam k × ℂ) × (Point × Point × ℂ) =>
        (w.1, w.2.1, ci • w.2.2.1, c * w.2.2.2)) (x := v)
      (analyticAt_fst.prod ((analyticAt_fst.comp analyticAt_snd).prod
        ((AnalyticAt.fun_smul (f := fun _ => ci)
            (g := fun w : (GenerationParam k × ℂ) × (Point × Point × ℂ) => w.2.2.1)
            analyticAt_const (analyticAt_fst.comp (analyticAt_snd.comp analyticAt_snd))).prod
          (AnalyticAt.fun_mul (f := fun _ => c)
            (g := fun w : (GenerationParam k × ℂ) × (Point × Point × ℂ) => w.2.2.2)
            analyticAt_const (analyticAt_snd.comp (analyticAt_snd.comp analyticAt_snd))))))
  have hγLinGeo : ∀ q ∈ Ω_q, IsGeodesicFlowOn (g_lin q.1 q.2) R_0 lam 2 (fun x k t => γ_lin (q, x, k, t)) ∧
      ∀ (x k : Point) (t : ℂ), ‖x‖ < R_0 → ‖k‖ < lam → ‖t‖ < 2 → ‖γ_lin (q, x, k, t)‖ < r_lin := by
    intro q hq
    refine ⟨b1_rescaled_geodesic_flow hlam h2lam (hγ₀Prop q hq).1, fun x k t hx hk ht => ?_⟩
    have hk' : ‖ci • k‖ < 1 := by
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hlam.le)]
      calc lam⁻¹ * ‖k‖ < lam⁻¹ * lam := mul_lt_mul_of_pos_left hk (inv_pos.mpr hlam)
        _ = 1 := inv_mul_cancel₀ hlam.ne'
    have ht' : ‖c * t‖ < T_0 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hlam.le]
      calc lam * ‖t‖ < lam * 2 := mul_lt_mul_of_pos_left ht hlam
        _ = 2 * lam := by ring
        _ ≤ T_0 := h2lam
    exact ((hγ₀Prop q hq).2 x (ci • k) (c * t) hx hk' ht').1
  -- Step 3: Exponential map `χ_lin`, `fromNormal`, and compact-parameter inverse `toNormal`
  let χ_lin : (GenerationParam k × ℂ) × Point → Point := fun v => γ_lin (v.1, 0, v.2, 1)
  have hχLinA : AnalyticOnNhd ℂ χ_lin (Ω_q ×ˢ ball (0 : Point) lam) := fun v hv =>
    (hγLinA (v.1, 0, v.2, 1) ⟨hv.1, by simpa using hR_0, by simpa [mem_ball] using hv.2, by norm_num⟩).comp
      (f := fun w : (GenerationParam k × ℂ) × Point => (w.1, (0 : Point), w.2, (1 : ℂ))) (x := v)
      (analyticAt_fst.prod (analyticAt_const.prod (analyticAt_snd.prod analyticAt_const)))
  have hχProps : ∀ q ∈ Ω_q,
      χ_lin (q, 0) = 0 ∧
      HasFDerivAt (fun x => χ_lin (q, x)) (ContinuousLinearMap.id ℂ Point) 0 ∧
      (∀ x : Point, ‖x‖ < lam / 2 → ∀ s : ℂ, ‖s‖ < 3 / 2 → χ_lin (q, s • x) = γ_lin (q, 0, x, s)) ∧
      (∀ x : Point, ‖x‖ < lam / 2 → (pullback (fun y => χ_lin (q, y)) (g_lin q.1 q.2) x).det ≠ 0 →
        ∀ m : Index, (∑ a : Index, ∑ b : Index,
          connection (pullback (fun y => χ_lin (q, y)) (g_lin q.1 q.2))
            (ordinaryMetricInverse (pullback (fun y => χ_lin (q, y)) (g_lin q.1 q.2))) x a b m *
            x a * x b) = 0) := by
    intro q hq
    refine b1_exp_properties hGeoU hR_0 hlam ?_ (hγLinGeo q hq).1 (hγLinGeo q hq).2 ?_
    · intro y hy
      have hyb : y ∈ ball (0 : Point) r_lin := by simpa [mem_ball] using hy
      exact ⟨fun a₁ b₁ => (hgLinA a₁ b₁ (q, y) ⟨hq, hyb⟩).comp
        (f := fun z : Point => (q, z)) (x := y) (analyticAt_const.prod analyticAt_id),
        (hgLinProps q.1 hq.1 q.2 hq.2).2 y hyb |>.1,
        (hgLinProps q.1 hq.1 q.2 hq.2).2 y hyb |>.2.1⟩
    · intro x hx
      exact (hχLinA (q, x) ⟨hq, hx⟩).comp
        (f := fun z : Point => (q, z)) (x := x) (analyticAt_const.prod analyticAt_id)
  let fromNormal := b1_fromNormal Q χ_lin
  have hFromA : AnalyticOnNhd ℂ (fun v : (GenerationParam k × ℂ) × MPt => fromNormal v.1.1 v.1.2 v.2)
      (Ω_q ×ˢ ball (0 : MPt) lam) := by
    intro v hv
    rw [analyticAt_pi_iff]
    intro a₁
    have hEq : (fun w : (GenerationParam k × ℂ) × MPt => fromNormal w.1.1 w.1.2 w.2 a₁) =
        fun w => ∑ b₁ : Index, Q w.1.1 w.1.2 a₁ b₁ * χ_lin w b₁ :=
      funext fun w => by simp only [fromNormal, b1_fromNormal, Matrix.mulVec, dotProduct]
    rw [hEq]
    exact Finset.analyticAt_fun_sum Finset.univ fun b₁ _ =>
      ((hQA a₁ b₁ v.1 hv.1).comp (f := Prod.fst) (x := v) analyticAt_fst).fun_mul
        (((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Index => ℂ) b₁).analyticAt _).comp
          (f := χ_lin) (x := v) (hχLinA v hv))
  have hFrom0 : ∀ q ∈ Ω_q, fromNormal q.1 q.2 0 = 0 := fun q hq => by
    change (Q q.1 q.2).mulVec (χ_lin (q, 0)) = 0
    rw [(hχProps q hq).1, Matrix.mulVec_zero]
  have hFromD0 : ∀ q ∈ Ω_q, HasFDerivAt (fromNormal q.1 q.2)
      ((Q q.1 q.2).mulVecLin.toContinuousLinearMap : MPt →L[ℂ] MPt) 0 := by
    intro q hq
    let LQ : MPt →L[ℂ] MPt := (Q q.1 q.2).mulVecLin.toContinuousLinearMap
    have h : HasFDerivAt (fun x : MPt => LQ (χ_lin (q, x)))
        (LQ.comp (ContinuousLinearMap.id ℂ MPt)) 0 :=
      LQ.hasFDerivAt.comp (0 : MPt) (hχProps q hq).2.1
    rw [ContinuousLinearMap.comp_id] at h
    exact h
  obtain ⟨U₁', η₁, r₁, toNormal, hU₁'open, hU₀U₁', hU₁'U₁, hK₁',
      hη₁, hη₁_le, hr₁, _, hr₁le_rPt, hr₁le_lam2, hToA, hInvProps⟩ :=
    b1_fromNormal_inv_setup hParamInv hK₀ hU₁open hU₀U₁ hη_q hrPt hlam hFromA hFrom0
      (fun p hp => by
        have h := hFromD0 (p, 0) ⟨hp, mem_ball_self hη_q⟩
        rw [hQ0 p hp] at h
        convert h using 1
        ext v a₁; simp)
  -- Step 4: `g_off` properties via `b1_g_off_core`
  let g_off : GenerationParam k → ℂ → MetricField := fun p ε => pullback (fromNormal p ε) (g_raw p ε)
  let rawGeodesic := b1_rawGeodesic Q γ_lin
  obtain ⟨hgOffA, hFlatAll, hNormalAll⟩ :=
    b1_g_off_core hU₁open hU₁U hU₁'U₁ hη_q hη_q_le hη₁ hη₁_le hrPt h2r_lin hR_0 hlam hr₁
      hr₁le_rPt hr₁le_lam2 hgRawA hSymmAll hFlat0 hQ0 hQprops hgLin0
      (fun p hp ε hε => ⟨(hgLinProps p hp ε hε).1, fun x hx =>
        ⟨((hgLinProps p hp ε hε).2 x hx).1, ((hgLinProps p hp ε hε).2 x hx).2.1⟩⟩)
      hγLinGeo hχLinA (fun q hq => ⟨(hχProps q hq).1, (hχProps q hq).2.1, (hχProps q hq).2.2.2⟩)
      hFromA hFrom0 hToA hInvProps
  -- Step 5: Choose `formalMetric p` from `hReadFM` for `p ∈ a.base`
  classical
  let formalMetric : GenerationParam k → FormalNormalMetric.Metric (JetAlgebra N) := fun p =>
    if hp : p ∈ a.base then
      let χ := Classical.choose (hReadFM hE hM p hp N)
      finiteSpatialMetricTaylor N (fun e => pullback (fun x => χ (e, x)) (g_raw p e))
    else 0
  -- Assemble `IsOffshellNormalDev`
  refine ⟨U₁', η₁, r₁, R_0 / 2, lam / 2, 2, g_off, fromNormal, toNormal, rawGeodesic, formalMetric,
    hU₁'open, hU₀U₁', hU₁'U₁.trans (subset_closure.trans hU₁U), hK₁', hr₁le_rPt,
    hU₁'open, hη₁, hr₁, half_pos hR_0, half_pos hlam, one_lt_two,
    hgOffA,
    fun v hv => hFromA v ⟨⟨hU₁'U₁ (subset_closure hv.1.1), ball_subset_ball hη₁_le hv.1.2⟩,
      ball_subset_ball (hr₁le_lam2.trans (half_le_self hlam.le)) hv.2⟩,
    hToA,
    hFlatAll, hNormalAll, ?_⟩
  intro p hp
  have hp1 : p ∈ U₁ := hU₁'U₁ (subset_closure hp)
  have hpU : p ∈ U := hU₁U (subset_closure hp1)
  have hpBase : p ∈ a.base := hUbase hpU
  have hRawGeo : ∀ ε ∈ ball (0 : ℂ) η₁, IsGeodesicFlowOn (g_raw p ε) (R_0 / 2) (lam / 2) 2 (rawGeodesic p ε) := by
    intro ε hε
    have hq : (p, ε) ∈ Ω_q := ⟨hp1, ball_subset_ball hη₁_le hε⟩
    exact b1_linear_conj_geodesic_flow (hQprops p hp1 ε hq.2).1 (hQprops p hp1 ε hq.2).2.2 h2r_lin
      (fun a₁ b₁ x hx => (hgRawA a₁ b₁ (p, ε, x) ⟨hpU, ball_subset_ball hη_q_le hq.2, hx⟩).comp
        (f := fun y : Point => (p, ε, y)) (x := x) (analyticAt_const.prod (analyticAt_const.prod analyticAt_id)))
      (hSymmAll p hpU ε (ball_subset_ball hη_q_le hq.2))
      (fun x hx => ((hgLinProps p hp1 ε hq.2).2 x hx).2.1)
      (hγLinGeo (p, ε) hq).1 (hγLinGeo (p, ε) hq).2
  have hFromEqRaw : ∀ x ∈ ball (0 : MPt) (min r₁ (lam / 2)), ∀ q : Index,
      jetTrunc N (fun ε => fromNormal p ε x q) = jetTrunc N (fun ε => rawGeodesic p ε 0 x 1 q) := by
    intro x hx q
    have hxlam : x ∈ ball (0 : MPt) lam :=
      ball_subset_ball ((min_le_right _ _).trans (half_le_self hlam.le)) hx
    let F : ℂ × MPt → ℂ := fun u => ((Q p u.1).mulVec (γ_lin ((p, u.1), 0, u.2, 1))) q
    have hFA : AnalyticAt ℂ F (0, x) :=
      ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Index => ℂ) q).analyticAt _).comp
        (f := fun u : ℂ × MPt => fromNormal p u.1 u.2) (x := (0, x))
        ((hFromA ((p, 0), x) ⟨⟨hp1, mem_ball_self hη_q⟩, hxlam⟩).comp
          (f := fun u : ℂ × MPt => ((p, u.1), u.2)) (x := (0, x))
          ((analyticAt_const.prod analyticAt_fst).prod analyticAt_snd))
    let Y : ℂ → MPt := fun ε => (Q p ε)⁻¹.mulVec x
    have hYA : AnalyticAt ℂ Y 0 := by
      rw [analyticAt_pi_iff]
      intro a₁
      have hYeq : (fun ε : ℂ => Y ε a₁) = fun ε => ∑ b₁ : Index, (Q p ε)⁻¹ a₁ b₁ * x b₁ :=
        funext fun ε => by simp only [Y, Matrix.mulVec, dotProduct]
      rw [hYeq]
      exact Finset.analyticAt_fun_sum Finset.univ fun b₁ _ =>
        ((hQinvA a₁ b₁ (p, 0) ⟨hp1, mem_ball_self hη_q⟩).comp
          (f := fun ε : ℂ => (p, ε)) (x := 0) (analyticAt_const.prod analyticAt_id)).fun_mul analyticAt_const
    have hY0 : Y 0 = x := by
      change (Q p 0)⁻¹.mulVec x = x
      rw [hQ0 p hp1, Matrix.inv_eq_right_inv (Matrix.one_mul (1 : Matrix Index Index ℂ)), Matrix.one_mulVec]
    have hJeq : jetTruncVec N (fun _ : ℂ => x) = jetTruncVec N Y := by
      funext a₁
      change jetTrunc N (fun _ => x a₁) = jetTrunc N (fun ε => ∑ b₁ : Index, (Q p ε)⁻¹ a₁ b₁ * x b₁)
      have hQinvA_p (b₁ : Index) : AnalyticAt ℂ (fun ε : ℂ => (Q p ε)⁻¹ a₁ b₁ * x b₁) 0 :=
        ((hQinvA a₁ b₁ (p, 0) ⟨hp1, mem_ball_self hη_q⟩).comp
          (f := fun ε : ℂ => (p, ε)) (x := 0) (analyticAt_const.prod analyticAt_id)).fun_mul analyticAt_const
      rw [hJC.1.2.2.1 N (x a₁), hJC.1.2.2.2.2.2.2.2.2.2.1 N Finset.univ
        (fun b₁ ε => (Q p ε)⁻¹ a₁ b₁ * x b₁) (fun b₁ _ => hQinvA_p b₁)]
      have hterm (b₁ : Index) : jetTrunc N (fun ε => (Q p ε)⁻¹ a₁ b₁ * x b₁) =
          algebraMap ℂ _ ((1 : Matrix Index Index ℂ) a₁ b₁ * x b₁) := by
        have hqi : AnalyticAt ℂ (fun ε : ℂ => (Q p ε)⁻¹ a₁ b₁) 0 :=
          (hQinvA a₁ b₁ (p, 0) ⟨hp1, mem_ball_self hη_q⟩).comp
            (f := fun ε : ℂ => (p, ε)) (x := 0) (analyticAt_const.prod analyticAt_id)
        rw [hJC.1.2.2.2.2.2.2.1 N hqi analyticAt_const,
          (hQjet p hp1 a₁ b₁).2, hJC.1.2.2.1 N, ← map_mul]
      simp_rw [hterm, ← map_sum]
      congr 1
      exact (congrFun (Matrix.one_mulVec x) a₁).symm
    have hraw_eq : (fun ε => rawGeodesic p ε 0 x 1 q) = (fun ε => F (ε, Y ε)) := by
      funext ε; dsimp only [rawGeodesic, b1_rawGeodesic, F, Y]; rw [Matrix.mulVec_zero]
    rw [hraw_eq]
    exact hCompCong Index N F F (fun _ => x) Y analyticAt_const hYA hFA hFA
      (Eventually.of_forall fun _ => rfl) hJeq
  -- Readout formal metric from `hReadFM`
  let hEx := hReadFM hE hM p hpBase N
  let χ_p := Classical.choose hEx
  have hχSpec := Classical.choose_spec hEx
  obtain ⟨_, hχA, _, hχInit, _, hχOde, hFinGen, hFMtaylor⟩ := hχSpec
  have hFM_eq : formalMetric p = finiteSpatialMetricTaylor N (fun e => pullback (fun x => χ_p (e, x)) (g_raw p e)) := by
    dsimp only [formalMetric]
    split_ifs
    rfl
  refine ⟨by rw [hFM_eq]; exact hFinGen,
    Filter.eventually_of_mem (ball_mem_nhds (0 : ℂ) hη₁) hRawGeo,
    fun x hx q => ⟨hFromEqRaw x hx q, ?_, ?_⟩,
    fun q => ⟨?_, ?_⟩,
    fun v q => ⟨?_, ?_⟩,
    fun x hx i j => ?_,
    fun i j d => ?_⟩
  · have hev : (fun ε => toNormal p ε (fromNormal p ε x) q) =ᶠ[𝓝 (0 : ℂ)] fun _ => x q := by
      filter_upwards [ball_mem_nhds (0 : ℂ) hη₁] with ε hε
      exact congrFun ((hNormalAll p hp ε hε).2.2.2.1 x (ball_subset_ball (min_le_left _ _) hx)).1 q
    rw [hJC.1.2.1 N hev, hJC.1.2.2.1 N]
  · have hev : (fun ε => fromNormal p ε (toNormal p ε x) q) =ᶠ[𝓝 (0 : ℂ)] fun _ => x q := by
      filter_upwards [ball_mem_nhds (0 : ℂ) hη₁] with ε hε
      exact congrFun ((hNormalAll p hp ε hε).2.2.2.1 x (ball_subset_ball (min_le_left _ _) hx)).2 q
    rw [hJC.1.2.1 N hev, hJC.1.2.2.1 N]
  · have hev : (fun ε => fromNormal p ε 0 q) =ᶠ[𝓝 (0 : ℂ)] fun _ => 0 := by
      filter_upwards [ball_mem_nhds (0 : ℂ) hη₁] with ε hε
      exact congrFun (hNormalAll p hp ε hε).2.1 q
    rw [hJC.1.2.1 N hev, hJC.1.2.2.2.1 N]
  · have hev : (fun ε => toNormal p ε 0 q) =ᶠ[𝓝 (0 : ℂ)] fun _ => 0 := by
      filter_upwards [ball_mem_nhds (0 : ℂ) hη₁] with ε hε
      exact congrFun (hNormalAll p hp ε hε).2.2.1 q
    rw [hJC.1.2.1 N hev, hJC.1.2.2.2.1 N]
  · have hev : (fun ε => fderiv ℂ (fromNormal p ε) 0 v q) =ᶠ[𝓝 (0 : ℂ)]
        fun ε => ∑ b₁ : Index, Q p ε q b₁ * v b₁ := by
      filter_upwards [ball_mem_nhds (0 : ℂ) hη₁] with ε hε
      rw [(hFromD0 (p, ε) ⟨hp1, ball_subset_ball hη₁_le hε⟩).fderiv]; rfl
    have hQA_p (b₁ : Index) : AnalyticAt ℂ (fun ε : ℂ => Q p ε q b₁ * v b₁) 0 :=
      ((hQA q b₁ (p, 0) ⟨hp1, mem_ball_self hη_q⟩).comp
        (f := fun ε : ℂ => (p, ε)) (x := 0) (analyticAt_const.prod analyticAt_id)).fun_mul analyticAt_const
    rw [hJC.1.2.1 N hev, hJC.1.2.2.2.2.2.2.2.2.2.1 N Finset.univ
      (fun b₁ ε => Q p ε q b₁ * v b₁) (fun b₁ _ => hQA_p b₁)]
    have hterm (b₁ : Index) : jetTrunc N (fun ε => Q p ε q b₁ * v b₁) =
        algebraMap ℂ _ ((1 : Matrix Index Index ℂ) q b₁ * v b₁) := by
      have hqp : AnalyticAt ℂ (fun ε : ℂ => Q p ε q b₁) 0 :=
        (hQA q b₁ (p, 0) ⟨hp1, mem_ball_self hη_q⟩).comp
          (f := fun ε : ℂ => (p, ε)) (x := 0) (analyticAt_const.prod analyticAt_id)
      rw [hJC.1.2.2.2.2.2.2.1 N hqp analyticAt_const,
        (hQjet p hp1 q b₁).1, hJC.1.2.2.1 N, ← map_mul]
    simp_rw [hterm, ← map_sum]
    congr 1; exact congrFun (Matrix.one_mulVec v) q
  · have hev : (fun ε => fderiv ℂ (toNormal p ε) 0 v q) =ᶠ[𝓝 (0 : ℂ)]
        fun ε => ∑ b₁ : Index, (Q p ε)⁻¹ q b₁ * v b₁ := by
      filter_upwards [ball_mem_nhds (0 : ℂ) hη₁] with ε hε
      have hq : (p, ε) ∈ Ω_q := ⟨hp1, ball_subset_ball hη₁_le hε⟩
      have hFd := hFromD0 (p, ε) hq
      have hTd : DifferentiableAt ℂ (toNormal p ε) 0 :=
        ((hToA ((p, ε), 0) ⟨⟨hp, hε⟩, mem_ball_self hr₁⟩).comp
          (f := fun y : MPt => ((p, ε), y)) (x := 0) (analyticAt_const.prod analyticAt_id)).differentiableAt
      have hevInv : (fun y => toNormal p ε (fromNormal p ε y)) =ᶠ[𝓝 (0 : MPt)] id := by
        filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hr₁)] with y hy
        exact ((hNormalAll p hp ε hε).2.2.2.1 y hy).1
      have hTd' : HasFDerivAt (toNormal p ε) (fderiv ℂ (toNormal p ε) 0) (fromNormal p ε 0) := by
        rw [hFrom0 (p, ε) hq]; exact hTd.hasFDerivAt
      have hcomp := (hTd'.comp 0 hFd).congr_of_eventuallyEq hevInv.symm
      have hid := hcomp.unique (hasFDerivAt_id (0 : MPt))
      have hQv : fderiv ℂ (toNormal p ε) 0 ((Q p ε).mulVec ((Q p ε)⁻¹.mulVec v)) = (Q p ε)⁻¹.mulVec v :=
        congrArg (fun L : MPt →L[ℂ] MPt => L ((Q p ε)⁻¹.mulVec v)) hid
      have hQmul : (Q p ε).mulVec ((Q p ε)⁻¹.mulVec v) = v := by
        rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (hQprops p hp1 ε hq.2).1),
          Matrix.one_mulVec]
      rw [hQmul] at hQv
      exact congrFun hQv q
    have hQinvA_p (b₁ : Index) : AnalyticAt ℂ (fun ε : ℂ => (Q p ε)⁻¹ q b₁ * v b₁) 0 :=
      ((hQinvA q b₁ (p, 0) ⟨hp1, mem_ball_self hη_q⟩).comp
        (f := fun ε : ℂ => (p, ε)) (x := 0) (analyticAt_const.prod analyticAt_id)).fun_mul analyticAt_const
    rw [hJC.1.2.1 N hev, hJC.1.2.2.2.2.2.2.2.2.2.1 N Finset.univ
      (fun b₁ ε => (Q p ε)⁻¹ q b₁ * v b₁) (fun b₁ _ => hQinvA_p b₁)]
    have hterm (b₁ : Index) : jetTrunc N (fun ε => (Q p ε)⁻¹ q b₁ * v b₁) =
        algebraMap ℂ _ ((1 : Matrix Index Index ℂ) q b₁ * v b₁) := by
      have hqi : AnalyticAt ℂ (fun ε : ℂ => (Q p ε)⁻¹ q b₁) 0 :=
        (hQinvA q b₁ (p, 0) ⟨hp1, mem_ball_self hη_q⟩).comp
          (f := fun ε : ℂ => (p, ε)) (x := 0) (analyticAt_const.prod analyticAt_id)
      rw [hJC.1.2.2.2.2.2.2.1 N hqi analyticAt_const,
        (hQjet p hp1 q b₁).2, hJC.1.2.2.1 N, ← map_mul]
    simp_rw [hterm, ← map_sum]
    congr 1; exact congrFun (Matrix.one_mulVec v) q
  · exact b1_ricci_pullback_jet hJC hη₁ hr₁le_rPt
      (fun a₁ b₁ u hu => (hgRawA a₁ b₁ (p, u.1, u.2)
        ⟨hpU, ball_subset_ball (hη₁_le.trans hη_q_le) hu.1, hu.2⟩).comp
        (f := fun w : ℂ × MPt => (p, w.1, w.2)) (x := u) (analyticAt_const.prod analyticAt_id))
      (fun ε hε => hSymmAll p hpU ε (ball_subset_ball (hη₁_le.trans hη_q_le) hε))
      (hFlat0 p hpU)
      (fun u hu => (hFromA ((p, u.1), u.2) ⟨⟨hp1, ball_subset_ball hη₁_le hu.1⟩,
        ball_subset_ball (hr₁le_lam2.trans (half_le_self hlam.le)) hu.2⟩).comp
        (f := fun w : ℂ × MPt => ((p, w.1), w.2)) (x := u)
        ((analyticAt_const.prod analyticAt_fst).prod analyticAt_snd))
      (fun y hy => (hFlatAll p hp y hy).2.1)
      (fun ε hε y hy => by
        have hq : (p, ε) ∈ Ω_q := ⟨hp1, ball_subset_ball hη₁_le hε⟩
        have hχin : ‖χ_lin ((p, ε), y)‖ < r_lin :=
          (hγLinGeo (p, ε) hq).2 0 y 1 (by simpa using hR_0)
            ((show ‖y‖ < r₁ by simpa [mem_ball] using hy).trans_le (hr₁le_lam2.trans (half_le_self hlam.le)))
            (by norm_num)
        simp only [mem_ball, dist_zero_right]
        exact ((hQprops p hp1 ε hq.2).2.2 _).1.trans_lt (by linarith))
      (fun ε hε y hy => ((hNormalAll p hp ε hε).1.2.2 y hy).2.1)
      (fun y hy => (hStage p hpU).2.1.2.2.2.2.2.1 y (ball_subset_ball (hRad p hpU).1 hy))
      hx i j
  · obtain ⟨H, hH, hHcoef⟩ := hFMtaylor i j d
    have hRawDet : ∀ ε ∈ ball (0 : ℂ) η₁, ∀ y ∈ ball (0 : Point) (r_lin / 2), (g_raw p ε y).det ≠ 0 := by
      intro ε hε y hy
      have hq : (p, ε) ∈ Ω_q := ⟨hp1, ball_subset_ball hη₁_le hε⟩
      have hQiy : (Q p ε)⁻¹.mulVec y ∈ ball (0 : Point) r_lin := by
        simp only [mem_ball, dist_zero_right] at hy ⊢
        exact (hQprops p hp1 ε hq.2).2.2 y |>.2.trans_lt (by linarith)
      have hd := ((hgLinProps p hp1 ε hq.2).2 _ hQiy).2.1
      have hQinvR : (Q p ε).mulVec ((Q p ε)⁻¹.mulVec y) = y := by
        rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (hQprops p hp1 ε hq.2).1),
          Matrix.one_mulVec]
      have hfac := (ActualLCTransformation.pullback_det_factors (Q p ε).mulVec (g_raw p ε) _ hd).2
      rwa [hQinvR] at hfac
    have hRawEqχ := b1_radial_chi_eq_rawGeodesic (γ_lin := fun u => γ_lin ((p, u.1), u.2))
      hGeoU hη₁ (half_pos hr_lin) (by linarith) hR_0 hlam
      (fun a₁ b₁ u hu => (hgRawA a₁ b₁ (p, u.1, u.2)
        ⟨hpU, ball_subset_ball (hη₁_le.trans hη_q_le) hu.1, hu.2⟩).comp
        (f := fun w : ℂ × MPt => (p, w.1, w.2)) (x := u) (analyticAt_const.prod analyticAt_id))
      hRawDet
      (fun ε hε => (hQprops p hp1 ε (ball_subset_ball hη₁_le hε)).2.2)
      hRawGeo
      (fun ε hε => (hχProps (p, ε) ⟨hp1, ball_subset_ball hη₁_le hε⟩).2.2.1)
      (((hFromA ((p, 0), 0) ⟨⟨hp1, mem_ball_self hη_q⟩, mem_ball_self hlam⟩).comp
        (f := fun u : ℂ × Point => ((p, u.1), u.2)) (x := (0, 0))
        ((analyticAt_const.prod analyticAt_fst).prod analyticAt_snd)).continuousAt)
      (hFrom0 (p, 0) ⟨hp1, mem_ball_self hη_q⟩)
      hχA (hχInit.mono fun _ he => ⟨he.1, he.2.2.1⟩) hχOde
    have hJetEq : ∀ᶠ y in 𝓝 (0 : MPt),
        jetTruncVec N (fun ε => fromNormal p ε y) = jetTruncVec N (fun ε => χ_p (ε, y)) := by
      filter_upwards [hRawEqχ, ball_mem_nhds (0 : MPt) (lt_min hr₁ (half_pos hlam))] with y hy_eq hy_b
      funext q
      have h1 := hFromEqRaw y hy_b q
      have h2 : jetTrunc N (fun ε => rawGeodesic p ε 0 y 1 q) = jetTrunc N (fun ε => χ_p (ε, y) q) := by
        apply hJC.1.2.1 N
        filter_upwards [hy_eq] with ε hε
        dsimp only [rawGeodesic, b1_rawGeodesic]
        rw [Matrix.mulVec_zero]
        exact congrFun hε q
      exact h1.trans h2
    have hgRawA_p : ∀ a₁ b₁, AnalyticOnNhd ℂ
        (fun u : ℂ × MPt => g_raw p u.1 u.2 a₁ b₁) (ball (0 : ℂ) η₁ ×ˢ ball (0 : MPt) rPt) :=
      fun a₁ b₁ u hu => (hgRawA a₁ b₁ (p, u.1, u.2)
        ⟨hpU, ball_subset_ball (hη₁_le.trans hη_q_le) hu.1, hu.2⟩).comp
        (f := fun w : ℂ × MPt => (p, w.1, w.2)) (x := u) (analyticAt_const.prod analyticAt_id)
    have hFromA_p : AnalyticOnNhd ℂ
        (fun u : ℂ × MPt => fromNormal p u.1 u.2) (ball (0 : ℂ) η₁ ×ˢ ball (0 : MPt) r₁) :=
      fun u hu => (hFromA ((p, u.1), u.2) ⟨⟨hp1, ball_subset_ball hη₁_le hu.1⟩,
        ball_subset_ball (hr₁le_lam2.trans (half_le_self hlam.le)) hu.2⟩).comp
        (f := fun w : ℂ × MPt => ((p, w.1), w.2)) (x := u)
        ((analyticAt_const.prod analyticAt_fst).prod analyticAt_snd)
    have hgOffA_p : ∀ a₁ b₁, AnalyticOnNhd ℂ
        (fun u : ℂ × Point => pullback (fromNormal p u.1) (g_raw p u.1) u.2 a₁ b₁)
        (ball (0 : ℂ) η₁ ×ˢ ball (0 : Point) r₁) :=
      fun a₁ b₁ u hu => (hgOffA a₁ b₁ ((p, u.1), u.2) ⟨⟨hp, hu.1⟩, hu.2⟩).comp
        (f := fun w : ℂ × Point => ((p, w.1), w.2)) (x := u)
        ((analyticAt_const.prod analyticAt_fst).prod analyticAt_snd)
    obtain ⟨H', hH', hH'eq⟩ := b1_formalMetric_match (g_raw := g_raw p) (fromNormal := fromNormal p)
      (χ := χ_p) hJC hPullJets hAmpTaylor hSliceA hAmpDeriv
      hη₁ hr₁ hr₁le_rPt hgRawA_p hFromA_p (hFrom0 (p, 0) ⟨hp1, mem_ball_self hη_q⟩)
      hχA (hχInit.self_of_nhds).1 hJetEq hgOffA_p hH
    exact ⟨H', hH', by rw [hFM_eq, hHcoef, hH'eq]⟩

end ProjectiveTwistorEinsteinGerms.Cards

end
