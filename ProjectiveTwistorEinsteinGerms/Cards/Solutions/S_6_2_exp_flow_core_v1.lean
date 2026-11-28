module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_2_exp_flow_core
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_family_geodesic_flow
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_geodesic_unique
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_metric_christoffel_differentiable
public import ProjectiveTwistorEinsteinGerms.Analysis.AnalyticMatrixInverse
public import Mathlib.Analysis.Convex.PathConnected

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

section ExpFlowCore

open FixedTangent PlaneWaves CoordinateFields Filter
open scoped Topology

/-- A product box on which the family is analytic, symmetric, nondegenerate and bounded
(a copy of FN v008 `fn_flowBox`). -/
theorem S_6_2_exp_flow_core_v1.fnc3_flowBox (g : ℂ → MetricField)
    (hol : ∀ a b, AnalyticAt ℂ (fun z : ℂ × Point => g z.1 z.2 a b) (0, 0))
    (symm : ∀ᶠ z in 𝓝 ((0 : ℂ), (0 : Point)), ∀ a b, g z.1 z.2 a b = g z.1 z.2 b a)
    (unit : (g 0 0).det ≠ 0) :
    ∃ r B : ℝ, 0 < r ∧
      (∀ a b, AnalyticOnNhd ℂ (fun p : ℂ × Point => g p.1 p.2 a b)
        (Metric.ball (0 : ℂ) r ×ˢ Metric.ball (0 : Point) r)) ∧
      ∀ p ∈ Metric.ball (0 : ℂ) r ×ˢ Metric.ball (0 : Point) r,
        (∀ a b, g p.1 p.2 a b = g p.1 p.2 b a) ∧ (g p.1 p.2).det ≠ 0 ∧
          ∀ a b, ‖g p.1 p.2 a b‖ ≤ B ∧ ‖(g p.1 p.2)⁻¹ a b‖ ≤ B := by
  let M : ℂ × Point → Matrix Index Index ℂ := fun z => g z.1 z.2
  have hM : ∀ a b, AnalyticAt ℂ (fun z => M z a b) (0, 0) := hol
  let f : Index → Index → ℝ := fun a b => ‖M (0, 0) a b‖ + ‖(M (0, 0))⁻¹ a b‖
  let B : ℝ := ∑ a : Index, ∑ b : Index, f a b + 1
  have fnn : ∀ a b, 0 ≤ f a b := fun a b => add_nonneg (norm_nonneg _) (norm_nonneg _)
  have fle : ∀ a b, f a b ≤ ∑ a : Index, ∑ b : Index, f a b := fun a b =>
    (Finset.single_le_sum (f := fun b => f a b) (fun b _ => fnn a b) (Finset.mem_univ b)).trans
      (Finset.single_le_sum (f := fun a => ∑ b : Index, f a b)
        (fun a _ => Finset.sum_nonneg fun b _ => fnn a b) (Finset.mem_univ a))
  have live : ∀ᶠ z in 𝓝 ((0 : ℂ), (0 : Point)), ∀ a b,
      AnalyticAt ℂ (fun u : ℂ × Point => g u.1 u.2 a b) z :=
    Filter.eventually_all.mpr fun a => Filter.eventually_all.mpr fun b =>
      (hol a b).eventually_analyticAt
  have nearUnit : ∀ᶠ z in 𝓝 ((0 : ℂ), (0 : Point)), (M z).det ≠ 0 :=
    (AnalyticMatrixInverse.analyticAt_det M hM).continuousAt.eventually_ne unit
  have bound : ∀ᶠ z in 𝓝 ((0 : ℂ), (0 : Point)), ∀ a b,
      ‖M z a b‖ < ‖M (0, 0) a b‖ + 1 ∧ ‖(M z)⁻¹ a b‖ < ‖(M (0, 0))⁻¹ a b‖ + 1 := by
    refine Filter.eventually_all.mpr fun a => Filter.eventually_all.mpr fun b => ?_
    have c1 : ContinuousAt (fun z => ‖M z a b‖) (0, 0) := (hM a b).continuousAt.norm
    have c2 : ContinuousAt (fun z => ‖(M z)⁻¹ a b‖) (0, 0) :=
      (AnalyticMatrixInverse.analyticAt_inverse_component M hM unit a b).continuousAt.norm
    exact (c1.eventually_lt continuousAt_const (lt_add_one _)).and
      (c2.eventually_lt continuousAt_const (lt_add_one _))
  obtain ⟨r, hr, box⟩ := Metric.eventually_nhds_iff.mp
    (live.and (symm.and (nearUnit.and bound)))
  have inBox {p : ℂ × Point} (hp : p ∈ Metric.ball (0 : ℂ) r ×ˢ Metric.ball (0 : Point) r) :
      dist p ((0 : ℂ), (0 : Point)) < r := by
    rw [Prod.dist_eq]
    exact max_lt hp.1 hp.2
  refine ⟨r, B, hr, fun a b p hp => (box (inBox hp)).1 a b, fun p hp => ?_⟩
  obtain ⟨_, hs, hu, hb⟩ := box (inBox hp)
  refine ⟨hs, hu, fun a b => ⟨?_, ?_⟩⟩
  · have h1 := (hb a b).1
    have h2 : ‖M (0, 0) a b‖ ≤ f a b := le_add_of_nonneg_right (norm_nonneg _)
    have h3 := fle a b
    change ‖M p a b‖ ≤ B
    linarith
  · have h1 := (hb a b).2
    have h2 : ‖(M (0, 0))⁻¹ a b‖ ≤ f a b := le_add_of_nonneg_left (norm_nonneg _)
    have h3 := fle a b
    change ‖(M p)⁻¹ a b‖ ≤ B
    linarith

/-- `Γ_x(a v, a v) = a² Γ_x(v, v)`. -/
theorem S_6_2_exp_flow_core_v1.fnc3_christoffel_smul (g : MetricField) (x v : Point) (a : ℂ) :
    christoffelAction g x (a • v) (a • v) = (a * a) • christoffelAction g x v v := by
  funext j
  simp only [christoffelAction, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m _
  apply Finset.sum_congr rfl
  intro n _
  ring

/-- `(f (c ·))' = c f'(c ·)` for `c ≠ 0` (no differentiability needed). -/
theorem S_6_2_exp_flow_core_v1.fnc3_deriv_comp_mul (f : ℂ → Point) {c : ℂ} (hc : c ≠ 0) (x : ℂ) :
    deriv (fun s => f (c * s)) x = c • deriv f (c * x) := by
  by_cases hf : DifferentiableAt ℂ f (c * x)
  · exact (HasDerivAt.scomp (h := fun y : ℂ => c * y) x hf.hasDerivAt
      (hasDerivAt_const_mul c)).deriv
  · have hg : ¬ DifferentiableAt ℂ (fun s => f (c * s)) x := by
      intro hg
      apply hf
      have h1 : DifferentiableAt ℂ (fun w : ℂ => c⁻¹ * w) (c * x) :=
        (hasDerivAt_const_mul c⁻¹).differentiableAt
      have h2 : DifferentiableAt ℂ (fun s => f (c * s)) (c⁻¹ * (c * x)) := by
        rwa [← mul_assoc, inv_mul_cancel₀ hc, one_mul]
      have h3 := h2.comp (c * x) h1
      convert h3 using 1
      funext w
      show f w = f (c * (c⁻¹ * w))
      rw [← mul_assoc, mul_inv_cancel₀ hc, one_mul]
    rw [deriv_zero_of_not_differentiableAt hg, deriv_zero_of_not_differentiableAt hf, smul_zero]

theorem S_6_2_exp_flow_core_v1.fnc3_norm_ofReal {c : ℝ} (hc : 0 < c) : ‖(c : ℂ)‖ = c := by
  rw [Complex.norm_real, Real.norm_of_nonneg hc.le]

theorem S_6_2_exp_flow_core_v1.fnc3_inv_smul_lt {c : ℝ} (hc : 0 < c) {k : Point} (hk : ‖k‖ < c) :
    ‖(c : ℂ)⁻¹ • k‖ < 1 := by
  rw [norm_smul, norm_inv, fnc3_norm_ofReal hc]
  calc c⁻¹ * ‖k‖ < c⁻¹ * c := mul_lt_mul_of_pos_left hk (inv_pos.mpr hc)
    _ = 1 := inv_mul_cancel₀ hc.ne'

theorem S_6_2_exp_flow_core_v1.fnc3_mul_lt {c T : ℝ} (hc : 0 < c) (hcT : 2 * c ≤ T) {t : ℂ} (ht : ‖t‖ < 2) :
    ‖(c : ℂ) * t‖ < T := by
  rw [norm_mul, fnc3_norm_ofReal hc]
  calc c * ‖t‖ < c * 2 := mul_lt_mul_of_pos_left ht hc
    _ ≤ T := by linarith

/-- Rescaling a geodesic flow with velocity bound `1` and time bound `T` to velocity bound `c` and
time bound `2` (`2 c ≤ T`). -/
theorem S_6_2_exp_flow_core_v1.fnc3_geodesicFlow_rescale (g : MetricField) {R T c : ℝ} (hc : 0 < c) (hcT : 2 * c ≤ T)
    (γ : Point → Point → ℂ → Point) (hflow : IsGeodesicFlowOn g R 1 T γ) :
    IsGeodesicFlowOn g R c 2 (fun x k s => γ x ((c : ℂ)⁻¹ • k) ((c : ℂ) * s)) := by
  have hc0 : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc.ne'
  refine ⟨?_, fun x k hx hk => ?_⟩
  · have hm : Set.MapsTo (fun q : Point × Point × ℂ => (q.1, (c : ℂ)⁻¹ • q.2.1, (c : ℂ) * q.2.2))
        (flowDom R c 2) (flowDom R 1 T) := fun q hq =>
      ⟨hq.1, fnc3_inv_smul_lt hc hq.2.1, fnc3_mul_lt hc hcT hq.2.2⟩
    exact hflow.1.comp (by fun_prop) hm
  have hk' : ‖(c : ℂ)⁻¹ • k‖ < 1 := fnc3_inv_smul_lt hc hk
  obtain ⟨h0, hd0, heq⟩ := hflow.2 x ((c : ℂ)⁻¹ • k) hx hk'
  have hderivAt : ∀ s : ℂ, deriv (fun s : ℂ => γ x ((c : ℂ)⁻¹ • k) ((c : ℂ) * s)) s =
      (c : ℂ) • deriv (γ x ((c : ℂ)⁻¹ • k)) ((c : ℂ) * s) :=
    fun s => fnc3_deriv_comp_mul (γ x ((c : ℂ)⁻¹ • k)) hc0 s
  have hderiv : deriv (fun s : ℂ => γ x ((c : ℂ)⁻¹ • k) ((c : ℂ) * s)) =
      fun s => (c : ℂ) • deriv (γ x ((c : ℂ)⁻¹ • k)) ((c : ℂ) * s) :=
    funext hderivAt
  refine ⟨?_, ?_, fun t ht => ?_⟩
  · show γ x ((c : ℂ)⁻¹ • k) ((c : ℂ) * 0) = x
    rw [mul_zero]
    exact h0
  · show deriv (fun s : ℂ => γ x ((c : ℂ)⁻¹ • k) ((c : ℂ) * s)) 0 = k
    rw [hderivAt, mul_zero, hd0, smul_smul, mul_inv_cancel₀ hc0, one_smul]
  · have hct : ‖(c : ℂ) * t‖ < T := fnc3_mul_lt hc hcT ht
    have key : HasDerivAt (fun s : ℂ => (c : ℂ) • deriv (γ x ((c : ℂ)⁻¹ • k)) ((c : ℂ) * s))
        ((c : ℂ) • ((c : ℂ) • -christoffelAction g (γ x ((c : ℂ)⁻¹ • k) ((c : ℂ) * t))
          (deriv (γ x ((c : ℂ)⁻¹ • k)) ((c : ℂ) * t))
          (deriv (γ x ((c : ℂ)⁻¹ • k)) ((c : ℂ) * t)))) t :=
      (HasDerivAt.scomp (h := fun y : ℂ => (c : ℂ) * y) t (heq _ hct)
        (hasDerivAt_const_mul (c : ℂ))).const_smul (c : ℂ)
    show HasDerivAt (deriv fun s : ℂ => γ x ((c : ℂ)⁻¹ • k) ((c : ℂ) * s))
      (-christoffelAction g (γ x ((c : ℂ)⁻¹ • k) ((c : ℂ) * t))
        (deriv (fun s : ℂ => γ x ((c : ℂ)⁻¹ • k) ((c : ℂ) * s)) t)
        (deriv (fun s : ℂ => γ x ((c : ℂ)⁻¹ • k) ((c : ℂ) * s)) t)) t
    rw [hderivAt t, fnc3_christoffel_smul, hderiv]
    convert key using 1
    rw [smul_smul, smul_neg]

/-- **The normal development of a marked analytic metric family is the time-one map of a geodesic
flow.** -/
theorem S_6_2_exp_flow_core_v1.fnc3_expFlow_core
    (C_4_2_family_geodesic_flow : T_4_2_family_geodesic_flow)
    (C_4_2_geodesic_unique : T_4_2_geodesic_unique)
    (C_metric_christoffel_differentiable : T_metric_christoffel_differentiable)
    (g : ℂ → MetricField) (χ : ℂ × Point → Point)
    (hol : ∀ a b, AnalyticAt ℂ (fun u : ℂ × Point => g u.1 u.2 a b) (0, 0))
    (symm : ∀ᶠ q in 𝓝 ((0 : ℂ), (0 : Point)), ∀ a b : Index, g q.1 q.2 a b = g q.1 q.2 b a)
    (unit : (g 0 0).det ≠ 0) (aχ : AnalyticAt ℂ χ (0, 0))
    (init : ∀ᶠ e in 𝓝 (0 : ℂ), χ (e, 0) = 0 ∧
      HasFDerivAt (fun x => χ (e, x)) (ContinuousLinearMap.id ℂ Point) 0)
    (radial : ∀ᶠ z in 𝓝 ((0 : ℂ), (0 : Point)),
      HasDerivAt (deriv fun t : ℂ => χ (z.1, t • z.2))
        (-christoffelAction (g z.1) (χ z) (deriv (fun t : ℂ => χ (z.1, t • z.2)) 1)
          (deriv (fun t : ℂ => χ (z.1, t • z.2)) 1)) 1) :
    ∃ (γ : ℂ → Point → Point → ℂ → Point) (ρ K T : ℝ), 0 < ρ ∧ 0 < K ∧ 1 < T ∧
      (∀ᶠ ε in 𝓝 (0 : ℂ), IsGeodesicFlowOn (g ε) ρ K T (γ ε)) ∧
      ∀ x ∈ Metric.ball (0 : Point) K, ∀ᶠ ε in 𝓝 (0 : ℂ), γ ε 0 x 1 = χ (ε, x) := by
  obtain ⟨r, B, hr, hAn, hBox⟩ := fnc3_flowBox g hol symm unit
  obtain ⟨R, T, hR, _, hT, fam⟩ := C_4_2_family_geodesic_flow r B 1 1 hr one_pos one_pos
  obtain ⟨γ0, _, hγ0q⟩ := fam ℂ (Metric.ball (0 : ℂ) r) (fun p => g p.1 p.2)
    Metric.isOpen_ball (fun a b => hAn a b) hBox
  have hχ0 : χ (0, 0) = 0 := init.self_of_nhds.1
  have nearχ : ∀ᶠ z in 𝓝 ((0 : ℂ), (0 : Point)), AnalyticAt ℂ χ z ∧ ‖χ z‖ < r ∧
      HasDerivAt (deriv fun t : ℂ => χ (z.1, t • z.2))
        (-christoffelAction (g z.1) (χ z) (deriv (fun t : ℂ => χ (z.1, t • z.2)) 1)
          (deriv (fun t : ℂ => χ (z.1, t • z.2)) 1)) 1 :=
    aχ.eventually_analyticAt.and
      ((aχ.continuousAt.norm.eventually_lt continuousAt_const
        (show ‖χ (0, 0)‖ < r by rw [hχ0, norm_zero]; exact hr)).and radial)
  obtain ⟨s, hs, hsb⟩ := Metric.eventually_nhds_iff.mp nearχ
  obtain ⟨s', hs', hs'b⟩ := Metric.eventually_nhds_iff.mp init
  obtain ⟨c, hcdef⟩ : ∃ c : ℝ, c = min T s / 2 := ⟨_, rfl⟩
  have hc : 0 < c := by rw [hcdef]; exact half_pos (lt_min hT hs)
  have h2cT : 2 * c ≤ T := by rw [hcdef]; linarith [min_le_left T s]
  have h2cs : 2 * c ≤ s := by rw [hcdef]; linarith [min_le_right T s]
  have hres : ∀ ε ∈ Metric.ball (0 : ℂ) r, IsGeodesicFlowOn (g ε) R c 2
      (fun x k u => γ0 (ε, x, (c : ℂ)⁻¹ • k, (c : ℂ) * u)) := fun ε hε =>
    fnc3_geodesicFlow_rescale (g ε) hc h2cT (fun x k t => γ0 (ε, x, k, t)) (hγ0q ε hε).1
  refine ⟨fun ε x k u => γ0 (ε, x, (c : ℂ)⁻¹ • k, (c : ℂ) * u), R, c, 2, hR, hc, one_lt_two,
    ?_, fun x hx => ?_⟩
  · filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hr] with ε hε
    exact hres ε hε
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (lt_min hr (lt_min hs hs'))] with ε hε
  have hε' := mem_ball_zero_iff.mp hε
  have hεr : ‖ε‖ < r := hε'.trans_le (min_le_left _ _)
  have hεs : ‖ε‖ < s := hε'.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hεs' : ‖ε‖ < s' := hε'.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hεmem : ε ∈ Metric.ball (0 : ℂ) r := mem_ball_zero_iff.mpr hεr
  have hinitε := hs'b (show dist ε 0 < s' by rw [dist_zero_right]; exact hεs')
  have hxc : ‖x‖ < c := mem_ball_zero_iff.mp hx
  have hD0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 2 := Metric.mem_ball_self two_pos
  have inS : ∀ u ∈ Metric.ball (0 : ℂ) 2,
      dist ((ε, u • x) : ℂ × Point) ((0 : ℂ), (0 : Point)) < s := by
    intro u hu
    rw [Prod.dist_eq, dist_zero_right, dist_zero_right, norm_smul]
    refine max_lt hεs ?_
    calc ‖u‖ * ‖x‖ < 2 * c :=
          mul_lt_mul'' (mem_ball_zero_iff.mp hu) hxc (norm_nonneg _) (norm_nonneg _)
      _ ≤ s := h2cs
  -- the metric is analytic and nondegenerate on the ball of radius `r`
  have hmet : ∀ y : Point, ‖y‖ < r →
      (∀ a b, AnalyticAt ℂ (fun z => g ε z a b) y) ∧ (g ε y).det ≠ 0 := by
    intro y hy
    have hmem : ((ε, y) : ℂ × Point) ∈ Metric.ball (0 : ℂ) r ×ˢ Metric.ball (0 : Point) r :=
      ⟨hεmem, mem_ball_zero_iff.mpr hy⟩
    refine ⟨fun a b => ?_, (hBox (ε, y) hmem).2.1⟩
    have hlin : AnalyticAt ℂ (fun z : Point => ((ε, z) : ℂ × Point)) y := by fun_prop
    exact AnalyticAt.comp_of_eq (hAn a b (ε, y) hmem) hlin rfl
  have hmet0 : ∀ᶠ y in 𝓝 (0 : Point),
      (∀ a b, DifferentiableAt ℂ (fun z => g ε z a b) y) ∧ (g ε y).det ≠ 0 := by
    filter_upwards [Metric.ball_mem_nhds (0 : Point) hr] with y hy
    have h := hmet y (mem_ball_zero_iff.mp hy)
    exact ⟨fun a b => (h.1 a b).differentiableAt, h.2⟩
  -- the radial curve `f₁ u = χ (ε, u • x)`
  obtain ⟨f₁, hf₁⟩ : ∃ f : ℂ → Point, f = fun u => χ (ε, u • x) := ⟨_, rfl⟩
  have hf₁a : ∀ u ∈ Metric.ball (0 : ℂ) 2, AnalyticAt ℂ f₁ u := by
    intro u hu
    have hlin : AnalyticAt ℂ (fun w : ℂ => ((ε, w • x) : ℂ × Point)) u := by fun_prop
    rw [hf₁]
    exact AnalyticAt.comp_of_eq (hsb (inS u hu)).1 hlin rfl
  have hf₁0 : f₁ 0 = 0 := by
    rw [hf₁]
    show χ (ε, (0 : ℂ) • x) = 0
    rw [zero_smul]
    exact hinitε.1
  have hf₁d : HasDerivAt f₁ x 0 := by
    have hl : HasDerivAt (fun u : ℂ => u • x) ((1 : ℂ) • x) 0 :=
      (hasDerivAt_id' (x := (0 : ℂ))).smul_const x
    rw [one_smul] at hl
    have h := HasFDerivAt.comp_hasDerivAt_of_eq (x := (0 : ℂ)) hinitε.2 hl (zero_smul ℂ x).symm
    rw [ContinuousLinearMap.id_apply] at h
    rw [hf₁]
    exact h
  have eqn_ne : ∀ t ∈ Metric.ball (0 : ℂ) 2, t ≠ 0 →
      HasDerivAt (deriv f₁) (-christoffelAction (g ε) (f₁ t) (deriv f₁ t) (deriv f₁ t)) t := by
    intro t ht ht0
    obtain ⟨G, hG⟩ : ∃ G : ℂ → Point, G = fun τ => χ (ε, τ • t • x) := ⟨_, rfl⟩
    have hz : HasDerivAt (deriv G)
        (-christoffelAction (g ε) (χ (ε, t • x)) (deriv G 1) (deriv G 1)) 1 := by
      rw [hG]
      exact (hsb (inS t ht)).2.2
    have hfG : f₁ = fun w => G (t⁻¹ * w) := by
      subst hG hf₁
      funext w
      show χ (ε, w • x) = χ (ε, (t⁻¹ * w) • t • x)
      rw [smul_smul, mul_comm t⁻¹ w, mul_assoc, inv_mul_cancel₀ ht0, mul_one]
    have hdf : deriv f₁ = fun w => t⁻¹ • deriv G (t⁻¹ * w) := by
      funext w
      rw [hfG]
      exact fnc3_deriv_comp_mul G (inv_ne_zero ht0) w
    have hdt : deriv f₁ t = t⁻¹ • deriv G (t⁻¹ * t) := congrFun hdf t
    rw [inv_mul_cancel₀ ht0] at hdt
    have hft : f₁ t = χ (ε, t • x) := by rw [hf₁]
    have key : HasDerivAt (fun w : ℂ => t⁻¹ • deriv G (t⁻¹ * w))
        (t⁻¹ • (t⁻¹ • -christoffelAction (g ε) (χ (ε, t • x)) (deriv G 1) (deriv G 1))) t :=
      (HasDerivAt.scomp_of_eq (h := fun w : ℂ => t⁻¹ * w) (x := t) hz
        (hasDerivAt_const_mul t⁻¹) (inv_mul_cancel₀ ht0).symm).const_smul t⁻¹
    rw [hdt, hft, fnc3_christoffel_smul, hdf]
    convert key using 1
    rw [smul_smul, smul_neg]
  have eqn_zero :
      HasDerivAt (deriv f₁) (-christoffelAction (g ε) (f₁ 0) (deriv f₁ 0) (deriv f₁ 0)) 0 := by
    have hA0 := hf₁a 0 hD0
    have hdd : ContinuousAt (deriv (deriv f₁)) 0 := hA0.deriv.deriv.continuousAt
    have hdc : ContinuousAt (deriv f₁) 0 := hA0.deriv.continuousAt
    have hfc : ContinuousAt f₁ 0 := hA0.continuousAt
    have hconn0 := (C_metric_christoffel_differentiable (g ε) hmet0).self_of_nhds
    have hconn : ∀ a b m, ContinuousAt (fun u => connection (g ε)
        (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (g ε)) (f₁ u) a b m) 0 :=
      fun a b m => ContinuousAt.comp_of_eq (hconn0 a b m).continuousAt hfc hf₁0
    have hHc : ContinuousAt
        (fun u => -christoffelAction (g ε) (f₁ u) (deriv f₁ u) (deriv f₁ u)) 0 := by
      apply ContinuousAt.neg
      apply continuousAt_pi.mpr
      intro m
      show ContinuousAt (fun u => ∑ a : Index, ∑ b : Index,
        connection (g ε) (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (g ε))
          (f₁ u) a b m * deriv f₁ u a * deriv f₁ u b) 0
      exact tendsto_finsetSum Finset.univ fun a _ => tendsto_finsetSum Finset.univ fun b _ =>
        ((hconn a b m).mul ((continuousAt_apply a _).comp hdc)).mul
          ((continuousAt_apply b _).comp hdc)
    have hev : deriv (deriv f₁) =ᶠ[𝓝[≠] (0 : ℂ)]
        fun u => -christoffelAction (g ε) (f₁ u) (deriv f₁ u) (deriv f₁ u) := by
      filter_upwards [mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds (0 : ℂ) two_pos),
        self_mem_nhdsWithin] with u hu hu0
      exact (eqn_ne u hu (Set.mem_compl_singleton_iff.mp hu0)).deriv
    have hlim : deriv (deriv f₁) 0 = -christoffelAction (g ε) (f₁ 0) (deriv f₁ 0) (deriv f₁ 0) :=
      tendsto_nhds_unique ((hdd.tendsto.mono_left nhdsWithin_le_nhds).congr' hev)
        (hHc.tendsto.mono_left nhdsWithin_le_nhds)
    have h := hA0.deriv.differentiableAt.hasDerivAt
    rw [hlim] at h
    exact h
  have heq₁ : ∀ t ∈ Metric.ball (0 : ℂ) 2, ‖f₁ t‖ < r ∧
      HasDerivAt (deriv f₁) (-christoffelAction (g ε) (f₁ t) (deriv f₁ t) (deriv f₁ t)) t := by
    intro t ht
    refine ⟨?_, ?_⟩
    · rw [hf₁]
      exact (hsb (inS t ht)).2.1
    · by_cases ht0 : t = 0
      · subst ht0
        exact eqn_zero
      · exact eqn_ne t ht ht0
  have hd₁ : DifferentiableOn ℂ f₁ (Metric.ball (0 : ℂ) 2) := fun u hu =>
    (hf₁a u hu).differentiableAt.differentiableWithinAt
  -- the rescaled geodesic `f₂ u = γ̃ ε 0 x u`
  have h0R : ‖(0 : Point)‖ < R := by rw [norm_zero]; exact hR
  have hflowx := (hres ε hεmem).2 0 x h0R hxc
  have hd₂ : DifferentiableOn ℂ (fun u : ℂ => γ0 (ε, 0, (c : ℂ)⁻¹ • x, (c : ℂ) * u))
      (Metric.ball (0 : ℂ) 2) := by
    have hm : Set.MapsTo (fun u : ℂ => ((0 : Point), x, u)) (Metric.ball (0 : ℂ) 2)
        (flowDom R c 2) := fun u hu => ⟨h0R, hxc, mem_ball_zero_iff.mp hu⟩
    exact (hres ε hεmem).1.comp (by fun_prop) hm
  have heq₂ : ∀ t ∈ Metric.ball (0 : ℂ) 2,
      ‖γ0 (ε, 0, (c : ℂ)⁻¹ • x, (c : ℂ) * t)‖ < r ∧
      HasDerivAt (deriv fun u : ℂ => γ0 (ε, 0, (c : ℂ)⁻¹ • x, (c : ℂ) * u))
        (-christoffelAction (g ε) (γ0 (ε, 0, (c : ℂ)⁻¹ • x, (c : ℂ) * t))
          (deriv (fun u : ℂ => γ0 (ε, 0, (c : ℂ)⁻¹ • x, (c : ℂ) * u)) t)
          (deriv (fun u : ℂ => γ0 (ε, 0, (c : ℂ)⁻¹ • x, (c : ℂ) * u)) t)) t := fun t ht =>
    ⟨((hγ0q ε hεmem).2 0 ((c : ℂ)⁻¹ • x) ((c : ℂ) * t) h0R (fnc3_inv_smul_lt hc hxc)
      (fnc3_mul_lt hc h2cT (mem_ball_zero_iff.mp ht))).1,
      hflowx.2.2 t (mem_ball_zero_iff.mp ht)⟩
  have hUq := C_4_2_geodesic_unique (g ε) r (Metric.ball (0 : ℂ) 2) f₁
    (fun u => γ0 (ε, 0, (c : ℂ)⁻¹ • x, (c : ℂ) * u)) 0 hmet Metric.isOpen_ball
    (convex_ball (0 : ℂ) 2).isPreconnected hD0 hd₁ hd₂ heq₁ heq₂
    (by rw [hf₁0]; exact hflowx.1.symm) (by rw [hf₁d.deriv]; exact hflowx.2.1.symm)
  have h1 : f₁ 1 = γ0 (ε, 0, (c : ℂ)⁻¹ • x, (c : ℂ) * 1) :=
    hUq (show (1 : ℂ) ∈ Metric.ball (0 : ℂ) 2 by
      rw [mem_ball_zero_iff, norm_one]; exact one_lt_two)
  have h1' : χ (ε, (1 : ℂ) • x) = γ0 (ε, 0, (c : ℂ)⁻¹ • x, (c : ℂ) * 1) := by
    rw [hf₁] at h1
    exact h1
  rw [one_smul] at h1'
  exact h1'.symm


end ExpFlowCore

theorem S_6_2_exp_flow_core_v1
    (C_4_2_family_geodesic_flow : T_4_2_family_geodesic_flow)
    (C_4_2_geodesic_unique : T_4_2_geodesic_unique)
    (C_metric_christoffel_differentiable : T_metric_christoffel_differentiable) :
    T_6_2_exp_flow_core :=
  S_6_2_exp_flow_core_v1.fnc3_expFlow_core C_4_2_family_geodesic_flow C_4_2_geodesic_unique C_metric_christoffel_differentiable

end ProjectiveTwistorEinsteinGerms.Cards
