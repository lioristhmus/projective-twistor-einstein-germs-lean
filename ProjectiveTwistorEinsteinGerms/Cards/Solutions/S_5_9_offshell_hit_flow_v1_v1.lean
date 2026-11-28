module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_9_offshell_hit_flow_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_family_hit_flow_data
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_hit_unique
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_3_joint_initialized_tractor_transport
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_2_joint_material_sky_branch
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_osgood
public import ProjectiveTwistorEinsteinGerms.Analysis.AnalyticMatrixInverse
public import ProjectiveTwistorEinsteinGerms.Analysis.ActualGeodesicAcceleration
public import Mathlib.Analysis.Calculus.MeanValue

/-!
# Solution card `S_5_9_offshell_hit_flow_v1_v1`

Proves `T_5_9_offshell_hit_flow_v1` (Block I-B Card B2): family-uniform off-shell hit flow,
initialized tractor transport, hit transitions, joint material sky branches, and exact flat
`ε = 0` limits `F_hit((p, 0), x) = 1` and `γ_hit((p, 0), x, v, t) = x + t • v`.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Set Filter
open scoped Topology BigOperators

private theorem b2_connection_zero_of_eventually_const {g inv : MetricField} {y : Point}
    (hg : g =ᶠ[𝓝 y] fun _ => FixedTangent.metric) (b c m : Index) :
    connection g inv y b c m = 0 := by
  have hmf : metricFirst g y = 0 := by
    funext i p q
    have hcont : ContinuousAt (shift y i) 0 := (continuous_shift y i).continuousAt
    have hev : (fun t : ℂ => g (shift y i t) p q) =ᶠ[𝓝 (0 : ℂ)] fun _ => FixedTangent.metric p q := by
      have ht : Tendsto (shift y i) (𝓝 (0 : ℂ)) (𝓝 y) := by
        simpa only [shift_zero] using hcont.tendsto
      filter_upwards [ht.eventually hg] with t ht'
      exact congrArg (fun M : Matrix Index Index ℂ => M p q) ht'
    change deriv (fun t : ℂ => g (shift y i t) p q) 0 = 0
    rw [hev.deriv_eq, deriv_const]
  unfold connection
  rw [hmf]
  have hlc : (fun n => CoordinateCurvature.lowerConnection (0 : CoordinateCurvature.First) b c n) = 0 := by
    funext n
    simp [CoordinateCurvature.lowerConnection]
  rw [hlc, Matrix.mulVec_zero]
  rfl

private theorem b2_const_on_complex_ball {r : ℝ} {φ : ℂ → ℂ} (hr : 0 < r)
    (hd : ∀ t ∈ ball (0 : ℂ) r, HasDerivAt φ 0 t)
    {t : ℂ} (ht : t ∈ ball (0 : ℂ) r) :
    φ t = φ 0 := by
  apply (convex_ball (0 : ℂ) r).is_const_of_fderivWithin_eq_zero (𝕜 := ℝ)
  · exact fun u hu => ((hd u hu).hasFDerivAt.restrictScalars ℝ).differentiableAt.differentiableWithinAt
  · intro u hu
    rw [fderivWithin_of_isOpen isOpen_ball hu, ((hd u hu).hasFDerivAt.restrictScalars ℝ).fderiv]
    ext v
    simp
  · exact ht
  · exact mem_ball_self hr

private theorem b2_radial_frame_flat {g : MetricField} {R : ℝ} {F : Point → Matrix Index Index ℂ}
    (hR : 0 < R) (hg : ∀ x ∈ ball (0 : Point) R, g x = FixedTangent.metric)
    (hF : IsRadialFrameOn g R F) :
    ∀ x ∈ ball (0 : Point) R, F x = 1 := by
  have hconn : ∀ y ∈ ball (0 : Point) R, ∀ a b m,
      connection g (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse g) y a b m = 0 := by
    intro y hy a b m
    apply b2_connection_zero_of_eventually_const
    filter_upwards [isOpen_ball.mem_nhds hy] with z hz
    exact hg z hz
  intro x hx
  by_cases hx0 : x = 0
  · subst hx0
    exact hF.1
  · have hxn : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    have hlt : ‖x‖ < R := by simpa only [mem_ball, dist_zero_right] using hx
    let s : ℝ := (1 + R / ‖x‖) / 2
    have h1s : 1 < s := by
      have hdiv : 1 < R / ‖x‖ := (one_lt_div hxn).mpr hlt
      dsimp only [s]
      linarith
    have hs0 : 0 < s := zero_lt_one.trans h1s
    have hsx : s * ‖x‖ < R := by
      have h1 : (1 + R / ‖x‖) / 2 * ‖x‖ = (‖x‖ + R) / 2 := by
        field_simp [hxn.ne']
      calc s * ‖x‖ = (‖x‖ + R) / 2 := h1
        _ < R := by linarith
    ext m l
    let φ : ℂ → ℂ := fun t => F (t • x) m l
    have hin : ∀ t ∈ ball (0 : ℂ) s, t • x ∈ ball (0 : Point) R := by
      intro t ht
      have htn : ‖t‖ < s := by simpa only [mem_ball, dist_zero_right] using ht
      simp only [mem_ball, dist_zero_right, norm_smul]
      exact (mul_lt_mul_of_pos_right htn hxn).trans hsx
    have hφa : AnalyticOnNhd ℂ φ (ball (0 : ℂ) s) := by
      intro t ht
      have hF' := (hF.2 (t • x) (hin t ht)).1 m l
      exact hF'.comp (f := fun u : ℂ => u • x) (x := t) (analyticAt_id.smul analyticAt_const)
    have hderiv_ne : ∀ t ∈ ball (0 : ℂ) s, t ≠ 0 → deriv φ t = 0 := by
      intro t ht ht0
      have hy : t • x ∈ ball (0 : Point) R := hin t ht
      have hline : HasDerivAt (fun u : ℂ => u • x) x t :=
        ActualGeodesicAcceleration.radial_parameter_derivative x t
      have hfd := ((hF.2 (t • x) hy).1 m l).differentiableAt.hasFDerivAt.comp_hasDerivAt t hline
      have hdeq : deriv φ t = fderiv ℂ (fun z => F z m l) (t • x) x := hfd.deriv
      have hrad := (hF.2 (t • x) hy).2.2 m l
      have hsum0 : (∑ a : Index, ∑ b : Index,
          connection g (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse g) (t • x) a b m *
            (t • x) a * F (t • x) b l) = 0 := by
        apply Finset.sum_eq_zero
        intro a _
        apply Finset.sum_eq_zero
        intro b _
        rw [hconn (t • x) hy a b m]
        ring
      rw [hsum0, add_zero] at hrad
      have hmul : t * deriv φ t = 0 := by
        rw [hdeq, ← smul_eq_mul, ← map_smul]
        exact hrad
      exact (mul_eq_zero.mp hmul).resolve_left ht0
    have hderiv0 : deriv φ 0 = 0 := by
      have hcont : ContinuousAt (deriv φ) 0 := (hφa 0 (mem_ball_self hs0)).deriv.continuousAt
      have hev : deriv φ =ᶠ[𝓝[≠] (0 : ℂ)] fun _ => (0 : ℂ) := by
        filter_upwards [nhdsWithin_le_nhds (ball_mem_nhds (0 : ℂ) hs0), self_mem_nhdsWithin] with t ht ht0
        exact hderiv_ne t ht ht0
      exact tendsto_nhds_unique (hcont.tendsto.mono_left nhdsWithin_le_nhds)
        (tendsto_const_nhds.congr' hev.symm)
    have hderiv_all : ∀ t ∈ ball (0 : ℂ) s, HasDerivAt φ 0 t := by
      intro t ht
      have hd := (hφa t ht).differentiableAt.hasDerivAt
      have hdz : deriv φ t = 0 := by
        by_cases ht0 : t = 0
        · subst ht0; exact hderiv0
        · exact hderiv_ne t ht ht0
      rw [hdz] at hd
      exact hd
    have h1mem : (1 : ℂ) ∈ ball (0 : ℂ) s := by
      simpa only [mem_ball, dist_zero_right, norm_one] using h1s
    have hconst : φ 1 = φ 0 := b2_const_on_complex_ball hs0 hderiv_all h1mem
    simpa only [φ, one_smul, zero_smul, hF.1] using hconst

private theorem b2_geodesic_flat {g : MetricField} {ρ₀ R K T : ℝ}
    {γ : Point → Point → ℂ → Point}
    (hg : ∀ y ∈ ball (0 : Point) ρ₀, g y = FixedTangent.metric)
    (hgeo : IsGeodesicFlowOn g R K T γ)
    (hstay : ∀ x k : Point, ∀ t : ℂ, ‖x‖ < R → ‖k‖ < K → ‖t‖ < T → ‖γ x k t‖ < ρ₀)
    (hT : 0 < T)
    (x v : Point) (hx : x ∈ ball (0 : Point) R) (hv : v ∈ ball (0 : Point) K)
    (t : ℂ) (ht : t ∈ ball (0 : ℂ) T) :
    γ x v t = x + t • v := by
  have hxn : ‖x‖ < R := by simpa only [mem_ball, dist_zero_right] using hx
  have hvn : ‖v‖ < K := by simpa only [mem_ball, dist_zero_right] using hv
  obtain ⟨hγ0, hγ'0, hode⟩ := hgeo.2 x v hxn hvn
  have hconn : ∀ y ∈ ball (0 : Point) ρ₀, ∀ a b m,
      connection g (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse g) y a b m = 0 := by
    intro y hy a b m
    apply b2_connection_zero_of_eventually_const
    filter_upwards [isOpen_ball.mem_nhds hy] with z hz
    exact hg z hz
  have hdd0 : ∀ s ∈ ball (0 : ℂ) T, HasDerivAt (deriv (γ x v)) 0 s := by
    intro s hs
    have hsn : ‖s‖ < T := by simpa only [mem_ball, dist_zero_right] using hs
    have hys : γ x v s ∈ ball (0 : Point) ρ₀ := by
      simpa only [mem_ball, dist_zero_right] using hstay x v s hxn hvn hsn
    have hacc : -christoffelAction g (γ x v s) (deriv (γ x v) s) (deriv (γ x v) s) = 0 := by
      funext m
      change -(∑ a : Index, ∑ b : Index,
        connection g (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse g) (γ x v s) a b m *
          deriv (γ x v) s a * deriv (γ x v) s b) = 0
      have h0 : (∑ a : Index, ∑ b : Index,
          connection g (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse g) (γ x v s) a b m *
            deriv (γ x v) s a * deriv (γ x v) s b) = 0 := by
        apply Finset.sum_eq_zero
        intro a _
        apply Finset.sum_eq_zero
        intro b _
        rw [hconn _ hys a b m]
        ring
      rw [h0, neg_zero]
    have h := hode s hsn
    rw [hacc] at h
    exact h
  have hγdiff : ∀ s ∈ ball (0 : ℂ) T, DifferentiableAt ℂ (γ x v) s := by
    intro s hs
    have hsn : ‖s‖ < T := by simpa only [mem_ball, dist_zero_right] using hs
    have hmem : (x, v, s) ∈ flowDom R K T := ⟨hxn, hvn, hsn⟩
    have hopen : IsOpen (flowDom R K T) :=
      (isOpen_lt continuous_fst.norm continuous_const).inter
        ((isOpen_lt (continuous_fst.comp continuous_snd).norm continuous_const).inter
          (isOpen_lt (continuous_snd.comp continuous_snd).norm continuous_const))
    have hd : DifferentiableAt ℂ (fun q : Point × Point × ℂ => γ q.1 q.2.1 q.2.2) (x, v, s) :=
      (hgeo.1 (x, v, s) hmem).differentiableAt (hopen.mem_nhds hmem)
    have hslice : DifferentiableAt ℂ (fun u : ℂ => (x, v, u)) s :=
      (differentiableAt_const x).prodMk ((differentiableAt_const v).prodMk differentiableAt_id)
    exact DifferentiableAt.comp (f := fun u : ℂ => (x, v, u))
      (g := fun q : Point × Point × ℂ => γ q.1 q.2.1 q.2.2) s hd hslice
  funext a
  have hdd0_a : ∀ s ∈ ball (0 : ℂ) T, HasDerivAt (fun u : ℂ => deriv (γ x v) u a) 0 s := by
    intro s hs
    simpa only [Function.comp_def, ContinuousLinearMap.proj_apply, Pi.zero_apply] using
      ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Index => ℂ) a).hasFDerivAt.comp_hasDerivAt s
        (hdd0 s hs))
  have hvel_a : ∀ s ∈ ball (0 : ℂ) T, deriv (γ x v) s a = v a := by
    intro s hs
    exact (b2_const_on_complex_ball hT hdd0_a hs).trans (congrFun hγ'0 a)
  have hdiff0_a : ∀ s ∈ ball (0 : ℂ) T,
      HasDerivAt (fun u : ℂ => γ x v u a - (x a + u * v a)) 0 s := by
    intro s hs
    have h1 : HasDerivAt (fun u : ℂ => γ x v u a) (v a) s := by
      have h := (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Index => ℂ) a).hasFDerivAt.comp_hasDerivAt s
        (hγdiff s hs).hasDerivAt
      simpa only [Function.comp_def, ContinuousLinearMap.proj_apply, hvel_a s hs] using h
    have h2 : HasDerivAt (fun u : ℂ => x a + u * v a) (v a) s := by
      have hmul : HasDerivAt (fun u : ℂ => u * v a) (1 * v a) s :=
        (hasDerivAt_id' s).mul_const (v a)
      simpa only [one_mul] using hmul.const_add (x a)
    simpa only [sub_self] using h1.fun_sub h2
  have hsub0 := b2_const_on_complex_ball hT hdiff0_a ht
  rw [congrFun hγ0 a, zero_mul, add_zero, sub_self] at hsub0
  exact sub_eq_zero.mp hsub0

theorem S_5_9_offshell_hit_flow_v1_v1
    (hHitFlow : T_4_2_family_hit_flow_data)
    (hHitU : T_4_2_hit_unique)
    (hTr : T_5_3_joint_initialized_tractor_transport)
    (hSky : T_6_2_joint_material_sky_branch)
    (hOsgood : T_holo_osgood) :
    T_5_9_offshell_hit_flow_v1 := by
  intro k P a U₁ U₂ η₁ r₁ g_off hP ha hU₁ hU₂ hK₂ hU₂₁ hU₁base hη₁ hr₁ hgA hg0 hgN
  let η₂ : ℝ := η₁ / 2
  let ρ₀ : ℝ := r₁ / 2
  have hη₂ : 0 < η₂ := half_pos hη₁
  have hη₂lt : η₂ < η₁ := half_lt_self hη₁
  have hη₂le : η₂ ≤ η₁ := hη₂lt.le
  have hρ₀ : 0 < ρ₀ := half_pos hr₁
  have hρ₀lt : ρ₀ < r₁ := half_lt_self hr₁
  have hρ₀le : ρ₀ ≤ r₁ := hρ₀lt.le
  let Ω : Set (GenerationParam k × ℂ) := U₂ ×ˢ ball (0 : ℂ) η₂
  have hΩopen : IsOpen Ω := hU₂.prod isOpen_ball
  let K : Set ((GenerationParam k × ℂ) × Point) :=
    (closure U₂ ×ˢ closedBall (0 : ℂ) η₂) ×ˢ closedBall (0 : Point) ρ₀
  have hKcomp : IsCompact K :=
    (hK₂.prod (isCompact_closedBall (0 : ℂ) η₂)).prod (isCompact_closedBall (0 : Point) ρ₀)
  have hKsub : K ⊆ (U₁ ×ˢ ball (0 : ℂ) η₁) ×ˢ ball (0 : Point) r₁ := by
    rintro ⟨⟨p, ε⟩, x⟩ ⟨⟨hp, hε⟩, hx⟩
    exact ⟨⟨hU₂₁ hp, closedBall_subset_ball hη₂lt hε⟩, closedBall_subset_ball hρ₀lt hx⟩
  let G : (GenerationParam k × ℂ) × Point → Matrix Index Index ℂ := fun v => g_off v.1.1 v.1.2 v.2
  have hGA : ∀ i j, AnalyticOnNhd ℂ (fun v => G v i j)
      ((U₁ ×ˢ ball (0 : ℂ) η₁) ×ˢ ball (0 : Point) r₁) := hgA
  have hGinvA : ∀ i j, AnalyticOnNhd ℂ (fun v => (G v)⁻¹ i j)
      ((U₁ ×ˢ ball (0 : ℂ) η₁) ×ˢ ball (0 : Point) r₁) := by
    intro i j v hv
    exact AnalyticMatrixInverse.analyticAt_inverse_component G
      (fun a₁ b₁ => hGA a₁ b₁ v hv) ((hgN v.1.1 hv.1.1 v.1.2 hv.1.2).2.2 v.2 hv.2).2.1 i j
  let normFn : (GenerationParam k × ℂ) × Point → ℝ := fun v =>
    ∑ i : Index, ∑ j : Index, (‖G v i j‖ + ‖(G v)⁻¹ i j‖)
  have hnormCont : ContinuousOn normFn K := by
    apply continuousOn_finsetSum
    intro i _
    apply continuousOn_finsetSum
    intro j _
    exact ((hGA i j).continuousOn.mono hKsub).norm.add
      ((hGinvA i j).continuousOn.mono hKsub).norm
  obtain ⟨B, hB⟩ := hKcomp.exists_bound_of_continuousOn hnormCont
  have hΩsub : Ω ×ˢ ball (0 : Point) ρ₀ ⊆ K := by
    rintro ⟨⟨p, ε⟩, x⟩ ⟨⟨hp, hε⟩, hx⟩
    exact ⟨⟨subset_closure hp, ball_subset_closedBall hε⟩, ball_subset_closedBall hx⟩
  have hΩsub1 : Ω ×ˢ ball (0 : Point) ρ₀ ⊆ (U₁ ×ˢ ball (0 : ℂ) η₁) ×ˢ ball (0 : Point) r₁ :=
    hΩsub.trans hKsub
  obtain ⟨R_hit, T_hit, hR_hit, h3RT, hRρ₀, hHitFn⟩ := hHitFlow ρ₀ (max B 0) hρ₀
  obtain ⟨F_hit, γ_hit, hFA, hγA, hHitData⟩ := hHitFn (GenerationParam k × ℂ) Ω G hΩopen
    (fun a₁ b₁ => (hGA a₁ b₁).mono hΩsub1)
    (fun v hv => by
      have hv1 := hΩsub1 hv
      have hnorm := (hgN v.1.1 hv1.1.1 v.1.2 hv1.1.2).2.2 v.2 hv1.2
      refine ⟨hnorm.2.2.1, hnorm.2.1, fun a₁ b₁ => ?_⟩
      have hnv : ‖normFn v‖ ≤ B := hB v (hΩsub hv)
      have hnn : 0 ≤ normFn v :=
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => add_nonneg (norm_nonneg _) (norm_nonneg _)
      rw [Real.norm_of_nonneg hnn] at hnv
      have hsum_le : ‖G v a₁ b₁‖ + ‖(G v)⁻¹ a₁ b₁‖ ≤ normFn v :=
        le_trans
          (Finset.single_le_sum (f := fun j => ‖G v a₁ j‖ + ‖(G v)⁻¹ a₁ j‖)
            (fun _ _ => add_nonneg (norm_nonneg _) (norm_nonneg _)) (Finset.mem_univ b₁))
          (Finset.single_le_sum (f := fun i => ∑ j : Index, (‖G v i j‖ + ‖(G v)⁻¹ i j‖))
            (fun _ _ => Finset.sum_nonneg fun _ _ => add_nonneg (norm_nonneg _) (norm_nonneg _))
            (Finset.mem_univ a₁))
      have h1 : ‖G v a₁ b₁‖ ≤ B :=
        (le_add_of_nonneg_right (norm_nonneg _)).trans (hsum_le.trans hnv)
      have h2 : ‖(G v)⁻¹ a₁ b₁‖ ≤ B :=
        (le_add_of_nonneg_left (norm_nonneg _)).trans (hsum_le.trans hnv)
      exact ⟨h1.trans (le_max_left _ _), h2.trans (le_max_left _ _)⟩)
    (fun q hq => (hgN q.1 (hU₂₁ (subset_closure hq.1)) q.2
      (closedBall_subset_ball hη₂lt (ball_subset_closedBall hq.2))).2.1)
  have hT_hit : 0 < T_hit := by linarith
  have hLabelA : AnalyticOnNhd ℂ a.label a.base := by
    rcases ha.2.2.2.2.2 with rfl | hBnd
    · intro p _
      have hconst : a.label = fun _ => a.label p := by
        funext q
        exact congrArg a.label (Subsingleton.elim q p)
      rw [hconst]
      exact analyticAt_const
    · obtain ⟨_, _, _, _, _, _, hLabD, _, _⟩ := hBnd
      exact hOsgood (GenerationParam k) a.base a.label ha.1 hLabD
  have hΛA : AnalyticOnNhd ℂ (fun q : GenerationParam k × ℂ => q.2 * a.label q.1) Ω := by
    intro q hq
    have hqbase : q.1 ∈ a.base := hU₁base (hU₂₁ (subset_closure hq.1))
    exact analyticAt_snd.fun_mul
      ((hLabelA q.1 hqbase).comp (f := Prod.fst) (x := q) analyticAt_fst)
  obtain ⟨A_tr, hAtrA, hAtr⟩ := hTr hΩopen hΛA hT_hit
    (fun a₁ b₁ => (hGA a₁ b₁).mono hΩsub1) hγA hHitData
  have hSkyA : ∀ i, AnalyticOnNhd ℂ
      (materialSkyBranch F_hit γ_hit T_hit R_hit (P.physicalChart i)) (materialSkyDomain Ω R_hit) :=
    fun i => hSky hΩopen (fun q => g_off q.1 q.2) F_hit γ_hit hHitData hFA hγA
      hR_hit le_rfl h3RT le_rfl (P.physicalChart i)
  refine ⟨η₂, ρ₀, R_hit, T_hit, F_hit, γ_hit, A_tr, hη₂, hη₂le, hρ₀, hρ₀le,
    hU₂, hη₂, hR_hit, h3RT, hRρ₀, hFA, hγA, hAtrA, hSkyA, ?_, ?_, ?_⟩
  · intro p hp x hx
    have hp0 : (p, (0 : ℂ)) ∈ Ω := ⟨hp, mem_ball_self hη₂⟩
    have hd := hHitData (p, 0) hp0
    have hflat : ∀ y ∈ ball (0 : Point) R_hit, g_off p 0 y = FixedTangent.metric := fun y hy =>
      hg0 p (hU₂₁ (subset_closure hp)) y (ball_subset_ball (hRρ₀.le.trans hρ₀le) hy)
    exact b2_radial_frame_flat hR_hit hflat hd.2.2.2.2.2.1 x hx
  · intro p hp x hx v hv t ht
    have hp0 : (p, (0 : ℂ)) ∈ Ω := ⟨hp, mem_ball_self hη₂⟩
    have hd := hHitData (p, 0) hp0
    have hflat : ∀ y ∈ ball (0 : Point) ρ₀, g_off p 0 y = FixedTangent.metric := fun y hy =>
      hg0 p (hU₂₁ (subset_closure hp)) y (ball_subset_ball hρ₀le hy)
    exact b2_geodesic_flat hflat hd.2.2.2.2.2.2.1 hd.2.2.2.2.2.2.2.2.1 hT_hit x v hx hv t ht
  · intro q hq
    have hd := hHitData q hq
    refine ⟨hd, hAtr q hq, ?_⟩
    intro i j w hw
    obtain ⟨hwU, w', hw'U, s, τ, hhit⟩ := hw
    have hex : ∃ v : Fin 5 → ℂ, v ∈ canonChart R_hit (P.physicalChart j) ∧ ∃ s τ : ℂ,
        canonHitAt (fun x => F_hit (q, x)) (fun x k t => γ_hit (q, x, k, t)) T_hit
          (hitBase (P.physicalChart i) w) (canonDir (fun x => F_hit (q, x)) (P.physicalChart i) w)
          (P.physicalChart j) v s τ :=
      ⟨w', hw'U, s, τ, hhit⟩
    obtain ⟨hmem, s₀, τ₀, hhit₀⟩ := Classical.epsilon_spec hex
    refine ⟨hmem, s₀, τ₀, hhit₀, fun w'' s'' τ'' hw'' hhit'' => ?_⟩
    obtain ⟨h1, -, h3⟩ := hHitU (g_off q.1 q.2) (fun x => F_hit (q, x))
      (fun x k t => γ_hit (q, x, k, t)) ρ₀ R_hit 5 T_hit R_hit T_hit hd le_rfl le_rfl
      (P.physicalChart i) (P.physicalChart j) w w''
      (hitTransition (fun x => F_hit (q, x)) (fun x k t => γ_hit (q, x, k, t)) T_hit R_hit
        P.physicalChart i j w) s'' s₀ τ'' τ₀ hwU hw'' hmem hhit'' hhit₀
    exact ⟨h1, h3⟩

end ProjectiveTwistorEinsteinGerms.Cards

end
