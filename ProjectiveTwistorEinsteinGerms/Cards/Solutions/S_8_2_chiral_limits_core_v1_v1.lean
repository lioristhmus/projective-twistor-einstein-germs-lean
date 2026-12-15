module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_8_2_chiral_limits_core_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_1_ray_jet_identity
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_7_2_framed_curvature_taylor
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_7_2_jet_negative_weyl_vanishes
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_7_2_jet_positive_weyl_vanishes
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_7_2_normal_negative_weyl_vanishes
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_7_2_normal_positive_weyl_vanishes
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_7_2_negative_record_zero_negative_weyl_vanishes
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_7_2_positive_record_zero_positive_weyl_vanishes
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_3_1_residue_correspondence
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_3_1_residue_contour_rep_independent
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_1_factorial_realization
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_1_radial_frame_exists
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_1_marked_isometry_uniqueness
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_1_record_fixed_mark_invariant
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_a_4_formal_marked_normal_uniqueness
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_2_4_metric_level

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set
open scoped Topology BigOperators Matrix

/-! ### 1. Basic normal-germ, polynomial, and calculus helpers -/

private theorem germ_of_normal (Λ : ℂ) (g : MetricField) (ρ : ℝ)
    (hg : IsMarkedNormalEinsteinOn Λ g ρ) : IsMarkedEinsteinGerm Λ g := by
  obtain ⟨hρ, h0, hball⟩ := hg
  have hn : Metric.ball (0 : Point) ρ ∈ 𝓝 (0 : Point) := Metric.ball_mem_nhds 0 hρ
  refine ⟨(hball 0 (Metric.mem_ball_self hρ)).1, ?_, h0, ?_⟩
  · filter_upwards [hn] with y hy using (hball y hy).2.2.1
  · filter_upwards [hn] with y hy using (hball y hy).2.2.2.1

private theorem normal_shrink (Λ : ℂ) (g : MetricField) {ρ s : ℝ}
    (hg : IsMarkedNormalEinsteinOn Λ g ρ) (hs : 0 < s) (hsle : s ≤ ρ) :
    IsMarkedNormalEinsteinOn Λ g s :=
  ⟨hs, hg.2.1, fun x hx => hg.2.2 x (Metric.ball_subset_ball hsle hx)⟩

private theorem poly_fin_eq_zero :
    ∀ (m : ℕ) (c : Fin (m + 1) → ℂ),
      (∀ t : ℂ, ∑ k : Fin (m + 1), c k * t ^ k.val = 0) →
      ∀ k : Fin (m + 1), c k = 0
  | 0, c, h, k => by
    have hk : k = 0 := Fin.ext (by omega)
    subst hk
    have h0 := h 0
    rw [Fin.sum_univ_succ] at h0
    simpa only [Fin.val_zero, pow_zero, mul_one, Finset.univ_eq_empty, Finset.sum_empty,
      add_zero] using h0
  | m + 1, c, h, k => by
    have hc0 : c 0 = 0 := by
      have h0 := h 0
      rw [Fin.sum_univ_succ] at h0
      simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, zero_pow (Nat.succ_ne_zero _),
        mul_zero, Finset.sum_const_zero, add_zero] at h0
      exact h0
    have hrest_ne : ∀ t : ℂ, t ≠ 0 → ∑ j : Fin (m + 1), c j.succ * t ^ j.val = 0 := by
      intro t ht
      have h1 := h t
      rw [Fin.sum_univ_succ, hc0, zero_mul, zero_add] at h1
      simp only [Fin.val_succ] at h1
      have hfac : ∑ j : Fin (m + 1), c j.succ * t ^ (j.val + 1) =
          t * ∑ j : Fin (m + 1), c j.succ * t ^ j.val := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [pow_succ]
        ring
      rw [hfac] at h1
      exact (mul_eq_zero.mp h1).resolve_left ht
    have hcont : Continuous (fun t : ℂ => ∑ j : Fin (m + 1), c j.succ * t ^ j.val) :=
      continuous_finsetSum Finset.univ fun j _ => continuous_const.mul (continuous_pow j.val)
    have hrest : ∀ t : ℂ, ∑ j : Fin (m + 1), c j.succ * t ^ j.val = 0 := by
      intro t
      by_cases ht : t = 0
      · subst ht
        let seq : ℕ → ℂ := fun n => (((n + 1 : ℕ) : ℂ))⁻¹
        have hseq_ne : ∀ n : ℕ, seq n ≠ 0 := fun n =>
          inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n))
        have hseq_t : Tendsto seq atTop (𝓝 (0 : ℂ)) := by
          rw [Metric.tendsto_atTop]
          intro ε hε
          obtain ⟨N, hN⟩ := exists_nat_gt ε⁻¹
          refine ⟨N, fun n hn => ?_⟩
          rw [dist_zero_right, norm_inv, Complex.norm_natCast]
          have hpos : (0 : ℝ) < (n + 1 : ℕ) := by positivity
          have hgt : ε⁻¹ < ((n + 1 : ℕ) : ℝ) := by
            have h1 : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
            have h2 : (n : ℝ) < ((n + 1 : ℕ) : ℝ) := by push_cast; linarith
            linarith
          exact (inv_lt_comm₀ hpos hε).mpr hgt
        have h1 : Tendsto (fun n => ∑ j : Fin (m + 1), c j.succ * seq n ^ j.val) atTop
            (𝓝 (∑ j : Fin (m + 1), c j.succ * (0 : ℂ) ^ j.val)) :=
          hcont.continuousAt.tendsto.comp hseq_t
        have h2 : Tendsto (fun n => ∑ j : Fin (m + 1), c j.succ * seq n ^ j.val) atTop (𝓝 0) := by
          have heq : (fun n => ∑ j : Fin (m + 1), c j.succ * seq n ^ j.val) = fun _ => 0 :=
            funext fun n => hrest_ne (seq n) (hseq_ne n)
          rw [heq]
          exact tendsto_const_nhds
        exact tendsto_nhds_unique h1 h2
      · exact hrest_ne t ht
    refine Fin.cases hc0 (fun j => poly_fin_eq_zero m (fun i => c i.succ) hrest j) k

private theorem poly2_eq_zero {m n : ℕ} (c : Fin (m + 1) → Fin (n + 1) → ℂ)
    (h : ∀ s t : ℂ, ∑ a : Fin (m + 1), ∑ b : Fin (n + 1), c a b * s ^ a.val * t ^ b.val = 0)
    (a : Fin (m + 1)) (b : Fin (n + 1)) : c a b = 0 := by
  have hb : ∀ s : ℂ, ∀ b' : Fin (n + 1), ∑ a' : Fin (m + 1), c a' b' * s ^ a'.val = 0 := by
    intro s
    refine poly_fin_eq_zero n (fun b' => ∑ a' : Fin (m + 1), c a' b' * s ^ a'.val) fun t => ?_
    have hst := h s t
    rw [Finset.sum_comm] at hst
    simpa only [Finset.sum_mul] using hst
  exact poly_fin_eq_zero m (fun a' => c a' b) (fun s => hb s b) a

private theorem iteratedDeriv_eq_of_eventuallyEq :
    ∀ (n : ℕ) (f g : ℂ → ℂ), f =ᶠ[𝓝 (0 : ℂ)] g →
      iteratedDeriv n f 0 = iteratedDeriv n g 0
  | 0, f, g, hfg => by
    simp only [iteratedDeriv_zero]
    exact hfg.self_of_nhds
  | n + 1, f, g, hfg => by
    rw [iteratedDeriv_succ', iteratedDeriv_succ']
    refine iteratedDeriv_eq_of_eventuallyEq n (deriv f) (deriv g) ?_
    filter_upwards [hfg.eventually_nhds] with t ht
    exact Filter.EventuallyEq.deriv_eq ht

private theorem iteratedDeriv_eq_zero_of_eventually_zero :
    ∀ (n : ℕ) (f : ℂ → ℂ), (∀ᶠ t in 𝓝 (0 : ℂ), f t = 0) → iteratedDeriv n f 0 = 0
  | 0, f, hf => by
    simp only [iteratedDeriv_zero]
    exact hf.self_of_nhds
  | n + 1, f, hf => by
    rw [iteratedDeriv_succ']
    refine iteratedDeriv_eq_zero_of_eventually_zero n (deriv f) ?_
    filter_upwards [hf.eventually_nhds] with t ht
    exact (Filter.EventuallyEq.deriv_eq ht).trans (deriv_const t (0 : ℂ))

private theorem iteratedDeriv_sub_const_succ (k : ℕ) (f : ℂ → ℂ) (c : ℂ) (x : ℂ) :
    iteratedDeriv (k + 1) (fun t => f t - c) x = iteratedDeriv (k + 1) f x := by
  rw [iteratedDeriv_succ', iteratedDeriv_succ']
  have h : deriv (fun t => f t - c) = deriv f := by
    funext t
    exact deriv_sub_const c
  rw [h]

private theorem iteratedDeriv_const_mul_smooth :
    ∀ (n : ℕ) (c : ℂ) (f : ℂ → ℂ), AnalyticAt ℂ f 0 →
      iteratedDeriv n (fun t => c * f t) 0 = c * iteratedDeriv n f 0
  | 0, _, _, _ => by simp only [iteratedDeriv_zero]
  | n + 1, c, f, hf => by
    rw [iteratedDeriv_succ', iteratedDeriv_succ']
    have hev : deriv (fun t => c * f t) =ᶠ[𝓝 (0 : ℂ)] fun t => c * deriv f t := by
      filter_upwards [hf.eventually_analyticAt] with t ht
      exact deriv_const_mul c ht.differentiableAt
    rw [iteratedDeriv_eq_of_eventuallyEq n _ _ hev]
    exact iteratedDeriv_const_mul_smooth n c (deriv f) hf.deriv

private theorem iteratedDeriv_add_analytic :
    ∀ (n : ℕ) (f g : ℂ → ℂ), AnalyticAt ℂ f 0 → AnalyticAt ℂ g 0 →
      iteratedDeriv n (fun t => f t + g t) 0 = iteratedDeriv n f 0 + iteratedDeriv n g 0
  | 0, _, _, _, _ => by simp only [iteratedDeriv_zero]
  | n + 1, f, g, hf, hg => by
    rw [iteratedDeriv_succ', iteratedDeriv_succ', iteratedDeriv_succ']
    have hev : deriv (fun t => f t + g t) =ᶠ[𝓝 (0 : ℂ)] fun t => deriv f t + deriv g t := by
      filter_upwards [hf.eventually_analyticAt, hg.eventually_analyticAt] with t hft hgt
      exact deriv_add hft.differentiableAt hgt.differentiableAt
    rw [iteratedDeriv_eq_of_eventuallyEq n _ _ hev]
    exact iteratedDeriv_add_analytic n (deriv f) (deriv g) hf.deriv hg.deriv

private theorem iteratedDeriv_finset_sum_analytic {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (n : ℕ) (f : ι → ℂ → ℂ) (hf : ∀ i ∈ s, AnalyticAt ℂ (f i) 0) :
    iteratedDeriv n (fun t => ∑ i ∈ s, f i t) 0 = ∑ i ∈ s, iteratedDeriv n (f i) 0 := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact iteratedDeriv_eq_zero_of_eventually_zero n (fun _ => 0)
      (Filter.Eventually.of_forall fun _ => rfl)
  | insert a s ha ih =>
    have hfa : AnalyticAt ℂ (f a) 0 := hf a (Finset.mem_insert_self a s)
    have hfs : ∀ i ∈ s, AnalyticAt ℂ (f i) 0 := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hsumA : AnalyticAt ℂ (fun t => ∑ i ∈ s, f i t) 0 :=
      Finset.analyticAt_fun_sum s hfs
    have hfun : (fun t => ∑ i ∈ insert a s, f i t) = fun t => f a t + ∑ i ∈ s, f i t := by
      funext t
      exact Finset.sum_insert ha
    rw [hfun, Finset.sum_insert ha, iteratedDeriv_add_analytic n (f a) _ hfa hsumA, ih hfs]

private theorem analyticAt_framedCurvature_ray (Λ : ℂ) (g : MetricField) (ρ : ℝ)
    (E : Point → Matrix Index Index ℂ) (hg : IsMarkedNormalEinsteinOn Λ g ρ)
    (hE : IsRadialFrameOn g ρ E) (v : Point) (a b c d : Index) :
    AnalyticAt ℂ (fun t : ℂ => framedCurvature g E (t • v) a b c d) 0 := by
  have h0 : (0 : Point) ∈ Metric.ball (0 : Point) ρ := Metric.mem_ball_self hg.1
  obtain ⟨hga, hdet, _, _, _⟩ := hg.2.2 0 h0
  obtain ⟨hEa, _, _⟩ := hE.2 0 h0
  have hray : AnalyticAt ℂ (fun t : ℂ => t • v) 0 := analyticAt_id.smul analyticAt_const
  have hFC : AnalyticAt ℂ (fun x : Point => framedCurvature g E x a b c d) 0 := by
    unfold framedCurvature
    refine Finset.analyticAt_fun_sum Finset.univ fun a' _ =>
      Finset.analyticAt_fun_sum Finset.univ fun b' _ =>
      Finset.analyticAt_fun_sum Finset.univ fun c' _ =>
      Finset.analyticAt_fun_sum Finset.univ fun d' _ => ?_
    exact ((((ActualFullRiemannJets.analyticAt_riemannJet g 0 hga hdet 0 _).fun_mul
      (hEa a' a)).fun_mul (hEa b' b)).fun_mul (hEa c' c)).fun_mul (hEa d' d)
  have hFC' : AnalyticAt ℂ (fun x : Point => framedCurvature g E x a b c d) ((0 : ℂ) • v) := by
    simpa only [zero_smul] using hFC
  exact AnalyticAt.comp (g := fun x : Point => framedCurvature g E x a b c d)
    (f := fun t : ℂ => t • v) hFC' hray

/-! ### 2. Origin jet identification, algebraic properties, and radial derivatives -/

private theorem markJetWeyl_eq_candidate (Λ : ℂ) (g : MetricField)
    (hg : IsMarkedEinsteinGerm Λ g) (r : ℕ) :
    markJetWeyl Λ g r =
      FiniteCurvature.atOrderJet r
          (FiniteCurvature.candidateRaw (fun n => germRecordPair Λ g n) Λ) -
        FiniteCurvature.scalarJet r Λ := by
  obtain ⟨ha, hs, h0, hE⟩ := hg
  have h1 : ActualPointMarkedContraction.frameMatrix (LinearEquiv.refl ℂ Point) = 1 := by
    change LinearMap.toMatrix' (LinearMap.id : Point →ₗ[ℂ] Point) = _
    exact LinearMap.toMatrix'_id
  have hGram : (ActualPointMarkedContraction.frameMatrix (LinearEquiv.refl ℂ Point)).transpose *
      g 0 * ActualPointMarkedContraction.frameMatrix (LinearEquiv.refl ℂ Point) = metric := by
    rw [h1, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one, h0]
  rw [FiniteCurvature.atOrderJet_candidateRaw]
  funext w a b c d
  have hc := OriginalNormalGermUniqueness.framed_completed_origin g (LinearEquiv.refl ℂ Point)
    (fun n => germRecordPair Λ g n) Λ ha hs hE hGram (fun _ => rfl) r (Sum.elim w ![a, b, c, d])
  have hc' : ActualFullRiemannJets.riemannJet g r 0 (Sum.elim w ![a, b, c, d]) =
      FormalOriginalCompletedCurvature.completedC (fun n => germRecordPair Λ g n) Λ r
        (Sum.elim w ![a, b, c, d]) :=
    (FrameContraction.transform_identity (ActualFullRiemannJets.riemannJet g r 0)
      (Sum.elim w ![a, b, c, d])).symm.trans hc
  rw [FormalOriginalCompletedCurvature.completedC_complex] at hc'
  show ActualFullRiemannJets.riemannJet g r 0 (Sum.elim w ![a, b, c, d]) -
      FiniteCurvature.scalarJet r Λ w a b c d =
    FiniteCurvature.candidateJet (fun n => germRecordPair Λ g n) Λ r w a b c d -
      FiniteCurvature.scalarJet r Λ w a b c d
  rw [hc']
  rfl

private theorem markJetWeyl_proj (Λ : ℂ) (g : MetricField) (hg : IsMarkedEinsteinGerm Λ g)
    (r : ℕ) :
    HighestCurvature.plusInput (markJetWeyl Λ g r) = germPlusRecord Λ g r ∧
    HighestCurvature.minusInput (markJetWeyl Λ g r) = germMinusRecord Λ g r := by
  rw [markJetWeyl_eq_candidate Λ g hg r]
  have hCand :=
    (ActualOriginalCandidateConsistency.candidate_nativeFiniteCompletion
      (fun n => germRecordPair Λ g n) Λ r).2 r le_rfl
  exact ⟨congrArg Prod.fst hCand, congrArg Prod.snd hCand⟩

private theorem markJetWeyl_alg_ricci (Λ : ℂ) (g : MetricField) (hg : IsMarkedEinsteinGerm Λ g)
    (r : ℕ) (w : Fin r → Index) :
    OrderZeroCurvature.IsAlgebraic (markJetWeyl Λ g r w) ∧
    ∀ b c : Index, OrderZeroCurvature.ricci (markJetWeyl Λ g r w) b c = 0 := by
  rw [markJetWeyl_eq_candidate Λ g hg r]
  let F := FiniteCurvature.candidateRaw (fun n => germRecordPair Λ g n) Λ
  have hAt : OrderedCurvature.AtOrder r Λ F :=
    (TensorCurvature.nativeAtOrder_iff_raw _ r Λ).mp
      ((ActualOriginalCandidateConsistency.candidate_nativeFiniteCompletion
        (fun n => germRecordPair Λ g n) Λ r).1 r le_rfl)
  cases r with
  | zero =>
    have ha := hAt.algebraic (List.ofFn w) (by simp)
    have hr := hAt.ricci (List.ofFn w) (by simp)
    simp only [↓reduceIte] at hr
    refine ⟨ha.sub (OrderZeroCurvature.IsAlgebraic.scalarPart Λ), fun b c => ?_⟩
    show OrderZeroCurvature.ricci (F (List.ofFn w) - OrderZeroCurvature.scalarPart Λ) b c = 0
    rw [OrderZeroCurvature.ricci_sub, hr b c, OrderZeroCurvature.ricci_scalarPart, sub_self]
  | succ k =>
    have ha := hAt.algebraic (List.ofFn w) (by simp)
    have hr := hAt.ricci (List.ofFn w) (by simp)
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte] at hr
    refine ⟨?_, fun b c => ?_⟩
    · show OrderZeroCurvature.IsAlgebraic (F (List.ofFn w) - 0)
      simpa only [sub_zero] using ha
    · show OrderZeroCurvature.ricci (F (List.ofFn w) - 0) b c = 0
      simpa only [sub_zero] using hr b c

private theorem ray_iteratedDeriv_weyl (hRayJet : T_4_1_ray_jet_identity)
    (Λ : ℂ) (g : MetricField) (ρ : ℝ) (E : Point → Matrix Index Index ℂ)
    (hg : IsMarkedNormalEinsteinOn Λ g ρ) (hE : IsRadialFrameOn g ρ E)
    (v : Point) (r : ℕ) (a b c d : Index) :
    iteratedDeriv r
      (fun t : ℂ => OrderZeroCurvature.weylPart Λ (framedCurvature g E (t • v)) a b c d) 0 =
      ∑ w : Fin r → Index, (∏ i : Fin r, v (w i)) * markJetWeyl Λ g r w a b c d := by
  have hJ := hRayJet Λ g ρ E hg hE v r a b c d
  cases r with
  | zero =>
    simp only [iteratedDeriv_zero, Fintype.sum_unique, Finset.univ_eq_empty, Finset.prod_empty,
      one_mul] at hJ ⊢
    have hdef : (default : Fin 0 → Index) = Fin.elim0 := Subsingleton.elim _ _
    change framedCurvature g E ((0 : ℂ) • v) a b c d - OrderZeroCurvature.scalarPart Λ a b c d =
      ActualFullRiemannJets.riemannJet g 0 0 (Sum.elim (default : Fin 0 → Index) ![a, b, c, d]) -
        FiniteCurvature.scalarJet 0 Λ (default : Fin 0 → Index) a b c d
    unfold framedCurvature
    rw [hJ, hdef]
    rfl
  | succ k =>
    change iteratedDeriv (k + 1)
      (fun t : ℂ => framedCurvature g E (t • v) a b c d -
        OrderZeroCurvature.scalarPart Λ a b c d) 0 = _
    rw [iteratedDeriv_sub_const_succ]
    unfold framedCurvature
    rw [hJ]
    refine Finset.sum_congr rfl fun w _ => ?_
    simp [markJetWeyl, FiniteCurvature.scalarJet]

private theorem ray_iteratedDeriv_readMinus (hRayJet : T_4_1_ray_jet_identity)
    (Λ : ℂ) (g : MetricField) (ρ : ℝ) (E : Point → Matrix Index Index ℂ)
    (hg : IsMarkedNormalEinsteinOn Λ g ρ) (hE : IsRadialFrameOn g ρ E)
    (v : Point) (r : ℕ) (A B C D : SpinIndex) :
    iteratedDeriv r (fun t : ℂ => negativeWeylSpinor Λ g E (t • v) A B C D) 0 =
      ∑ w : Fin r → Index, (∏ i : Fin r, v (w i)) *
        OrderZeroCurvature.readMinus (markJetWeyl Λ g r w) A B C D := by
  have hAn (a b c d : Index) :
      AnalyticAt ℂ
        (fun t : ℂ => OrderZeroCurvature.weylPart Λ (framedCurvature g E (t • v)) a b c d) 0 :=
    (analyticAt_framedCurvature_ray Λ g ρ E hg hE v a b c d).sub analyticAt_const
  have hMul (a' b' c' d' : SpinIndex) :
      AnalyticAt ℂ
        (fun t : ℂ => (epsilonUpper a' b' * epsilonUpper c' d') *
          OrderZeroCurvature.weylPart Λ (framedCurvature g E (t • v))
            (a', A) (b', B) (c', C) (d', D)) 0 :=
    analyticAt_const.fun_mul (hAn _ _ _ _)
  unfold negativeWeylSpinor OrderZeroCurvature.readMinus
  have hS1 : AnalyticAt ℂ (fun t : ℂ => ∑ a' : SpinIndex, ∑ b' : SpinIndex, ∑ c' : SpinIndex,
      ∑ d' : SpinIndex, (epsilonUpper a' b' * epsilonUpper c' d') *
        OrderZeroCurvature.weylPart Λ (framedCurvature g E (t • v))
          (a', A) (b', B) (c', C) (d', D)) 0 :=
    Finset.analyticAt_fun_sum Finset.univ fun a' _ =>
      Finset.analyticAt_fun_sum Finset.univ fun b' _ =>
      Finset.analyticAt_fun_sum Finset.univ fun c' _ =>
      Finset.analyticAt_fun_sum Finset.univ fun d' _ => hMul a' b' c' d'
  rw [iteratedDeriv_const_mul_smooth r _ _ hS1]
  rw [iteratedDeriv_finset_sum_analytic Finset.univ r _ fun a' _ =>
    Finset.analyticAt_fun_sum Finset.univ fun b' _ =>
      Finset.analyticAt_fun_sum Finset.univ fun c' _ =>
      Finset.analyticAt_fun_sum Finset.univ fun d' _ => hMul a' b' c' d']
  have hterm (a' : SpinIndex) :
      iteratedDeriv r (fun t : ℂ => ∑ b' : SpinIndex, ∑ c' : SpinIndex, ∑ d' : SpinIndex,
        (epsilonUpper a' b' * epsilonUpper c' d') *
          OrderZeroCurvature.weylPart Λ (framedCurvature g E (t • v))
            (a', A) (b', B) (c', C) (d', D)) 0 =
      ∑ b' : SpinIndex, ∑ c' : SpinIndex, ∑ d' : SpinIndex,
        (epsilonUpper a' b' * epsilonUpper c' d') *
          ∑ w : Fin r → Index, (∏ i : Fin r, v (w i)) *
            markJetWeyl Λ g r w (a', A) (b', B) (c', C) (d', D) := by
    rw [iteratedDeriv_finset_sum_analytic Finset.univ r _ fun b' _ =>
      Finset.analyticAt_fun_sum Finset.univ fun c' _ =>
        Finset.analyticAt_fun_sum Finset.univ fun d' _ => hMul a' b' c' d']
    refine Finset.sum_congr rfl fun b' _ => ?_
    rw [iteratedDeriv_finset_sum_analytic Finset.univ r _ fun c' _ =>
      Finset.analyticAt_fun_sum Finset.univ fun d' _ => hMul a' b' c' d']
    refine Finset.sum_congr rfl fun c' _ => ?_
    rw [iteratedDeriv_finset_sum_analytic Finset.univ r _ fun d' _ => hMul a' b' c' d']
    refine Finset.sum_congr rfl fun d' _ => ?_
    rw [iteratedDeriv_const_mul_smooth r _ _ (hAn _ _ _ _),
      ray_iteratedDeriv_weyl hRayJet Λ g ρ E hg hE v r _ _ _ _]
  simp_rw [hterm]
  let F : SpinIndex → SpinIndex → SpinIndex → SpinIndex → (Fin r → Index) → ℂ :=
    fun a' b' c' d' w =>
      (-(1 / 4 : ℂ)) * (epsilonUpper a' b' * epsilonUpper c' d') *
        ((∏ i : Fin r, v (w i)) * markJetWeyl Λ g r w (a', A) (b', B) (c', C) (d', D))
  calc
    -(1 / 4 : ℂ) * ∑ a' : SpinIndex, ∑ b' : SpinIndex, ∑ c' : SpinIndex, ∑ d' : SpinIndex,
        (epsilonUpper a' b' * epsilonUpper c' d') *
          ∑ w : Fin r → Index, (∏ i : Fin r, v (w i)) *
            markJetWeyl Λ g r w (a', A) (b', B) (c', C) (d', D)
      = ∑ a' : SpinIndex, ∑ b' : SpinIndex, ∑ c' : SpinIndex, ∑ d' : SpinIndex,
          ∑ w : Fin r → Index, F a' b' c' d' w := by
        simp only [Finset.mul_sum, F]
        refine Finset.sum_congr rfl fun a' _ => Finset.sum_congr rfl fun b' _ =>
          Finset.sum_congr rfl fun c' _ => Finset.sum_congr rfl fun d' _ =>
          Finset.sum_congr rfl fun w _ => by ring
    _ = ∑ a' : SpinIndex, ∑ b' : SpinIndex, ∑ c' : SpinIndex, ∑ w : Fin r → Index,
          ∑ d' : SpinIndex, F a' b' c' d' w :=
        Finset.sum_congr rfl fun a' _ => Finset.sum_congr rfl fun b' _ =>
          Finset.sum_congr rfl fun c' _ => Finset.sum_comm
    _ = ∑ a' : SpinIndex, ∑ b' : SpinIndex, ∑ w : Fin r → Index, ∑ c' : SpinIndex,
          ∑ d' : SpinIndex, F a' b' c' d' w :=
        Finset.sum_congr rfl fun a' _ => Finset.sum_congr rfl fun b' _ => Finset.sum_comm
    _ = ∑ a' : SpinIndex, ∑ w : Fin r → Index, ∑ b' : SpinIndex, ∑ c' : SpinIndex,
          ∑ d' : SpinIndex, F a' b' c' d' w :=
        Finset.sum_congr rfl fun a' _ => Finset.sum_comm
    _ = ∑ w : Fin r → Index, ∑ a' : SpinIndex, ∑ b' : SpinIndex, ∑ c' : SpinIndex,
          ∑ d' : SpinIndex, F a' b' c' d' w := Finset.sum_comm
    _ = _ := by
        refine Finset.sum_congr rfl fun w _ => ?_
        simp only [Finset.mul_sum, F]
        refine Finset.sum_congr rfl fun a' _ => Finset.sum_congr rfl fun b' _ =>
          Finset.sum_congr rfl fun c' _ => Finset.sum_congr rfl fun d' _ => by ring

private theorem ray_iteratedDeriv_readPlus (hRayJet : T_4_1_ray_jet_identity)
    (Λ : ℂ) (g : MetricField) (ρ : ℝ) (E : Point → Matrix Index Index ℂ)
    (hg : IsMarkedNormalEinsteinOn Λ g ρ) (hE : IsRadialFrameOn g ρ E)
    (v : Point) (r : ℕ) (A B C D : SpinIndex) :
    iteratedDeriv r (fun t : ℂ => positiveWeylSpinor Λ g E (t • v) A B C D) 0 =
      ∑ w : Fin r → Index, (∏ i : Fin r, v (w i)) *
        OrderZeroCurvature.readPlus (markJetWeyl Λ g r w) A B C D := by
  have hAn (a b c d : Index) :
      AnalyticAt ℂ
        (fun t : ℂ => OrderZeroCurvature.weylPart Λ (framedCurvature g E (t • v)) a b c d) 0 :=
    (analyticAt_framedCurvature_ray Λ g ρ E hg hE v a b c d).sub analyticAt_const
  have hMul (a' b' c' d' : SpinIndex) :
      AnalyticAt ℂ
        (fun t : ℂ => (epsilonUpper a' b' * epsilonUpper c' d') *
          OrderZeroCurvature.weylPart Λ (framedCurvature g E (t • v))
            (A, a') (B, b') (C, c') (D, d')) 0 :=
    analyticAt_const.fun_mul (hAn _ _ _ _)
  unfold positiveWeylSpinor OrderZeroCurvature.readPlus
  have hS1 : AnalyticAt ℂ (fun t : ℂ => ∑ a' : SpinIndex, ∑ b' : SpinIndex, ∑ c' : SpinIndex,
      ∑ d' : SpinIndex, (epsilonUpper a' b' * epsilonUpper c' d') *
        OrderZeroCurvature.weylPart Λ (framedCurvature g E (t • v))
          (A, a') (B, b') (C, c') (D, d')) 0 :=
    Finset.analyticAt_fun_sum Finset.univ fun a' _ =>
      Finset.analyticAt_fun_sum Finset.univ fun b' _ =>
      Finset.analyticAt_fun_sum Finset.univ fun c' _ =>
      Finset.analyticAt_fun_sum Finset.univ fun d' _ => hMul a' b' c' d'
  rw [iteratedDeriv_const_mul_smooth r _ _ hS1]
  rw [iteratedDeriv_finset_sum_analytic Finset.univ r _ fun a' _ =>
    Finset.analyticAt_fun_sum Finset.univ fun b' _ =>
      Finset.analyticAt_fun_sum Finset.univ fun c' _ =>
      Finset.analyticAt_fun_sum Finset.univ fun d' _ => hMul a' b' c' d']
  have hterm (a' : SpinIndex) :
      iteratedDeriv r (fun t : ℂ => ∑ b' : SpinIndex, ∑ c' : SpinIndex, ∑ d' : SpinIndex,
        (epsilonUpper a' b' * epsilonUpper c' d') *
          OrderZeroCurvature.weylPart Λ (framedCurvature g E (t • v))
            (A, a') (B, b') (C, c') (D, d')) 0 =
      ∑ b' : SpinIndex, ∑ c' : SpinIndex, ∑ d' : SpinIndex,
        (epsilonUpper a' b' * epsilonUpper c' d') *
          ∑ w : Fin r → Index, (∏ i : Fin r, v (w i)) *
            markJetWeyl Λ g r w (A, a') (B, b') (C, c') (D, d') := by
    rw [iteratedDeriv_finset_sum_analytic Finset.univ r _ fun b' _ =>
      Finset.analyticAt_fun_sum Finset.univ fun c' _ =>
        Finset.analyticAt_fun_sum Finset.univ fun d' _ => hMul a' b' c' d']
    refine Finset.sum_congr rfl fun b' _ => ?_
    rw [iteratedDeriv_finset_sum_analytic Finset.univ r _ fun c' _ =>
      Finset.analyticAt_fun_sum Finset.univ fun d' _ => hMul a' b' c' d']
    refine Finset.sum_congr rfl fun c' _ => ?_
    rw [iteratedDeriv_finset_sum_analytic Finset.univ r _ fun d' _ => hMul a' b' c' d']
    refine Finset.sum_congr rfl fun d' _ => ?_
    rw [iteratedDeriv_const_mul_smooth r _ _ (hAn _ _ _ _),
      ray_iteratedDeriv_weyl hRayJet Λ g ρ E hg hE v r _ _ _ _]
  simp_rw [hterm]
  let F : SpinIndex → SpinIndex → SpinIndex → SpinIndex → (Fin r → Index) → ℂ :=
    fun a' b' c' d' w =>
      (-(1 / 4 : ℂ)) * (epsilonUpper a' b' * epsilonUpper c' d') *
        ((∏ i : Fin r, v (w i)) * markJetWeyl Λ g r w (A, a') (B, b') (C, c') (D, d'))
  calc
    -(1 / 4 : ℂ) * ∑ a' : SpinIndex, ∑ b' : SpinIndex, ∑ c' : SpinIndex, ∑ d' : SpinIndex,
        (epsilonUpper a' b' * epsilonUpper c' d') *
          ∑ w : Fin r → Index, (∏ i : Fin r, v (w i)) *
            markJetWeyl Λ g r w (A, a') (B, b') (C, c') (D, d')
      = ∑ a' : SpinIndex, ∑ b' : SpinIndex, ∑ c' : SpinIndex, ∑ d' : SpinIndex,
          ∑ w : Fin r → Index, F a' b' c' d' w := by
        simp only [Finset.mul_sum, F]
        refine Finset.sum_congr rfl fun a' _ => Finset.sum_congr rfl fun b' _ =>
          Finset.sum_congr rfl fun c' _ => Finset.sum_congr rfl fun d' _ =>
          Finset.sum_congr rfl fun w _ => by ring
    _ = ∑ a' : SpinIndex, ∑ b' : SpinIndex, ∑ c' : SpinIndex, ∑ w : Fin r → Index,
          ∑ d' : SpinIndex, F a' b' c' d' w :=
        Finset.sum_congr rfl fun a' _ => Finset.sum_congr rfl fun b' _ =>
          Finset.sum_congr rfl fun c' _ => Finset.sum_comm
    _ = ∑ a' : SpinIndex, ∑ b' : SpinIndex, ∑ w : Fin r → Index, ∑ c' : SpinIndex,
          ∑ d' : SpinIndex, F a' b' c' d' w :=
        Finset.sum_congr rfl fun a' _ => Finset.sum_congr rfl fun b' _ => Finset.sum_comm
    _ = ∑ a' : SpinIndex, ∑ w : Fin r → Index, ∑ b' : SpinIndex, ∑ c' : SpinIndex,
          ∑ d' : SpinIndex, F a' b' c' d' w :=
        Finset.sum_congr rfl fun a' _ => Finset.sum_comm
    _ = ∑ w : Fin r → Index, ∑ a' : SpinIndex, ∑ b' : SpinIndex, ∑ c' : SpinIndex,
          ∑ d' : SpinIndex, F a' b' c' d' w := Finset.sum_comm
    _ = _ := by
        refine Finset.sum_congr rfl fun w _ => ?_
        simp only [Finset.mul_sum, F]
        refine Finset.sum_congr rfl fun a' _ => Finset.sum_congr rfl fun b' _ =>
          Finset.sum_congr rfl fun c' _ => Finset.sum_congr rfl fun d' _ => by ring

/-! ### 3. Spinor-contraction converse (`Ψ⁻ = 0 → U⁻ = 0` and `Ψ⁺ = 0 → U⁺ = 0`) -/

private theorem average_weighted_sum {r : ℕ} (T : HighestSpinor.Array r)
    (ξ π : SpinIndex → ℂ) :
    (∑ u : HighestSpinor.Slots r → SpinIndex, ∑ p : Fin r → SpinIndex,
      (∏ i : Fin r, ξ (p i)) * (∏ j : HighestSpinor.Slots r, π (u j)) *
        HighestSpinor.average T u p) =
    ∑ u : HighestSpinor.Slots r → SpinIndex, ∑ p : Fin r → SpinIndex,
      (∏ i : Fin r, ξ (p i)) * (∏ j : HighestSpinor.Slots r, π (u j)) * T u p := by
  let c : ℂ := ((r + 4).factorial : ℂ) * (r.factorial : ℂ)
  have hc : c ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
      (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
  have hterm (σ : Equiv.Perm (HighestSpinor.Slots r)) (τ : Equiv.Perm (Fin r)) :
      (∑ u : HighestSpinor.Slots r → SpinIndex, ∑ p : Fin r → SpinIndex,
        (∏ i : Fin r, ξ (p i)) * (∏ j : HighestSpinor.Slots r, π (u j)) * T (u ∘ σ) (p ∘ τ)) =
      ∑ u : HighestSpinor.Slots r → SpinIndex, ∑ p : Fin r → SpinIndex,
        (∏ i : Fin r, ξ (p i)) * (∏ j : HighestSpinor.Slots r, π (u j)) * T u p := by
    let eU : (HighestSpinor.Slots r → SpinIndex) ≃ (HighestSpinor.Slots r → SpinIndex) :=
      Equiv.arrowCongr σ.symm (Equiv.refl SpinIndex)
    let eP : (Fin r → SpinIndex) ≃ (Fin r → SpinIndex) :=
      Equiv.arrowCongr τ.symm (Equiv.refl SpinIndex)
    have hU : ∀ u : HighestSpinor.Slots r → SpinIndex, eU u = u ∘ σ := fun _ => rfl
    have hP : ∀ p : Fin r → SpinIndex, eP p = p ∘ τ := fun _ => rfl
    calc
      ∑ u, ∑ p, (∏ i, ξ (p i)) * (∏ j, π (u j)) * T (u ∘ σ) (p ∘ τ)
        = ∑ u, ∑ p, (∏ i, ξ ((eP p) i)) * (∏ j, π ((eU u) j)) * T (eU u) (eP p) := by
          refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun p _ => ?_
          rw [hU, hP]
          simp only [Function.comp_apply]
          rw [Equiv.prod_comp τ (fun i => ξ (p i)),
            Equiv.prod_comp σ (fun j => π (u j))]
      _ = ∑ u, ∑ p, (∏ i, ξ (p i)) * (∏ j, π ((eU u) j)) * T (eU u) p :=
          Finset.sum_congr rfl fun u _ =>
            Fintype.sum_equiv eP _ _ fun _ => rfl
      _ = ∑ u, ∑ p, (∏ i, ξ (p i)) * (∏ j, π (u j)) * T u p :=
          Fintype.sum_equiv eU _ _ fun _ => rfl
  have hexp :
      (∑ u : HighestSpinor.Slots r → SpinIndex, ∑ p : Fin r → SpinIndex,
        (∏ i : Fin r, ξ (p i)) * (∏ j : HighestSpinor.Slots r, π (u j)) *
          HighestSpinor.average T u p) =
      c⁻¹ * ∑ σ : Equiv.Perm (HighestSpinor.Slots r), ∑ τ : Equiv.Perm (Fin r),
        ∑ u : HighestSpinor.Slots r → SpinIndex, ∑ p : Fin r → SpinIndex,
          (∏ i : Fin r, ξ (p i)) * (∏ j : HighestSpinor.Slots r, π (u j)) *
            T (u ∘ σ) (p ∘ τ) := by
    let G : (HighestSpinor.Slots r → SpinIndex) → (Fin r → SpinIndex) →
        Equiv.Perm (HighestSpinor.Slots r) → Equiv.Perm (Fin r) → ℂ :=
      fun u p σ τ =>
        (∏ i : Fin r, ξ (p i)) * (∏ j : HighestSpinor.Slots r, π (u j)) * T (u ∘ σ) (p ∘ τ)
    calc
      ∑ u, ∑ p, (∏ i, ξ (p i)) * (∏ j, π (u j)) * HighestSpinor.average T u p
        = c⁻¹ * ∑ u, ∑ p, ∑ σ, ∑ τ, G u p σ τ := by
          unfold HighestSpinor.average
          simp only [Finset.mul_sum, c, G]
          refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun p _ =>
            Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun τ _ => by ring
      _ = c⁻¹ * ∑ u, ∑ σ, ∑ p, ∑ τ, G u p σ τ :=
          congrArg (c⁻¹ * ·) (Finset.sum_congr rfl fun u _ => Finset.sum_comm)
      _ = c⁻¹ * ∑ σ, ∑ u, ∑ p, ∑ τ, G u p σ τ :=
          congrArg (c⁻¹ * ·) Finset.sum_comm
      _ = c⁻¹ * ∑ σ, ∑ u, ∑ τ, ∑ p, G u p σ τ :=
          congrArg (c⁻¹ * ·) (Finset.sum_congr rfl fun σ _ =>
            Finset.sum_congr rfl fun u _ => Finset.sum_comm)
      _ = c⁻¹ * ∑ σ, ∑ τ, ∑ u, ∑ p, G u p σ τ :=
          congrArg (c⁻¹ * ·) (Finset.sum_congr rfl fun σ _ => Finset.sum_comm)
  rw [hexp]
  simp_rw [hterm]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_perm,
    Fintype.card_sum, Fintype.card_fin]
  have hcard : (((r + 4).factorial : ℂ) * ((r.factorial : ℂ) *
      ∑ u : HighestSpinor.Slots r → SpinIndex, ∑ p : Fin r → SpinIndex,
        (∏ i : Fin r, ξ (p i)) * (∏ j : HighestSpinor.Slots r, π (u j)) * T u p)) =
      c * ∑ u : HighestSpinor.Slots r → SpinIndex, ∑ p : Fin r → SpinIndex,
        (∏ i : Fin r, ξ (p i)) * (∏ j : HighestSpinor.Slots r, π (u j)) * T u p := by
    simp only [c, mul_assoc]
  rw [hcard, ← mul_assoc, inv_mul_cancel₀ hc, one_mul]

private theorem prod_bin_fin {n : ℕ} (s : ℂ) (p : Fin n → SpinIndex) :
    (∏ i : Fin n, (![1, s] : SpinIndex → ℂ) (p i)) = s ^ (Spinor.onesCount p).val := by
  have hitem (i : Fin n) : (![1, s] : SpinIndex → ℂ) (p i) = if p i = 1 then s else 1 := by
    generalize p i = k
    fin_cases k <;> simp
  simp_rw [hitem, Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
  congr 1
  rw [Spinor.onesCount_eq_card, Fintype.card_subtype]

private theorem prod_bin_slots {r : ℕ} (t : ℂ) (u : HighestSpinor.Slots r → SpinIndex) :
    (∏ j : HighestSpinor.Slots r, (![1, t] : SpinIndex → ℂ) (u j)) =
      t ^ (HighestSpinor.count u).val := by
  rw [← Equiv.prod_comp (HighestSpinor.numbering r).symm
    (fun j => (![1, t] : SpinIndex → ℂ) (u j))]
  exact prod_bin_fin t (u ∘ (HighestSpinor.numbering r).symm)

private theorem minus_record_zero_of_selfDual (hRayJet : T_4_1_ray_jet_identity)
    (Λ : ℂ) (h : MetricField) (ρ : ℝ) (E : Point → Matrix Index Index ℂ)
    (hh : IsMarkedNormalEinsteinOn Λ h ρ) (hE : IsRadialFrameOn h ρ E)
    (hSD : IsSelfDualWeylOn Λ h ρ E) : IsPurePositiveChiralRecord Λ h := by
  have hgerm := germ_of_normal Λ h ρ hh
  intro r
  have hVan : ∀ (v : Point) (A B C D : SpinIndex),
      ∑ w : Fin r → Index, (∏ i : Fin r, v (w i)) *
        OrderZeroCurvature.readMinus (markJetWeyl Λ h r w) A B C D = 0 := by
    intro v A B C D
    rw [← ray_iteratedDeriv_readMinus hRayJet Λ h ρ E hh hE v r A B C D]
    refine iteratedDeriv_eq_zero_of_eventually_zero r _ ?_
    have hU : IsOpen {t : ℂ | t • v ∈ Metric.ball (0 : Point) ρ} :=
      Metric.isOpen_ball.preimage (continuous_id.smul continuous_const)
    have h0U : (0 : ℂ) ∈ {t : ℂ | t • v ∈ Metric.ball (0 : Point) ρ} := by
      show (0 : ℂ) • v ∈ Metric.ball (0 : Point) ρ
      rw [zero_smul]
      exact Metric.mem_ball_self hh.1
    filter_upwards [hU.mem_nhds h0U] with t ht
    exact hSD (t • v) ht A B C D
  have hContr : ∀ (s t : ℂ),
      ∑ u : HighestSpinor.Slots r → SpinIndex, ∑ p : Fin r → SpinIndex,
        (∏ i : Fin r, (![1, s] : SpinIndex → ℂ) (p i)) *
        (∏ j : HighestSpinor.Slots r, (![1, t] : SpinIndex → ℂ) (u j)) *
          HighestCurvature.minusArray (markJetWeyl Λ h r) u p = 0 := by
    intro s t
    let ξ : SpinIndex → ℂ := ![1, s]
    let π : SpinIndex → ℂ := ![1, t]
    let v : Point := fun idx => ξ idx.1 * π idx.2
    let e : (HighestSpinor.Slots r → SpinIndex) × (Fin r → SpinIndex) ≃
        ((SpinIndex × SpinIndex) × (SpinIndex × SpinIndex)) × (Fin r → Index) :=
      { toFun := fun q =>
          (((q.1 (.inr 0), q.1 (.inr 1)), (q.1 (.inr 2), q.1 (.inr 3))),
            fun i => (q.2 i, q.1 (.inl i)))
        invFun := fun q =>
          (Sum.elim (fun i => (q.2 i).2) ![q.1.1.1, q.1.1.2, q.1.2.1, q.1.2.2],
            fun i => (q.2 i).1)
        left_inv := fun ⟨u, p⟩ => by
          refine Prod.ext ?_ rfl
          funext x
          rcases x with i | j
          · rfl
          · fin_cases j <;> rfl
        right_inv := fun ⟨⟨⟨A, B⟩, ⟨C, D⟩⟩, w⟩ => rfl }
    have hSum0 :
        ∑ q : ((SpinIndex × SpinIndex) × (SpinIndex × SpinIndex)) × (Fin r → Index),
          (π q.1.1.1 * π q.1.1.2 * π q.1.2.1 * π q.1.2.2) *
          ((∏ i : Fin r, v (q.2 i)) *
            OrderZeroCurvature.readMinus (markJetWeyl Λ h r q.2)
              q.1.1.1 q.1.1.2 q.1.2.1 q.1.2.2) = 0 := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_eq_zero fun abcd _ => ?_
      dsimp only
      rw [← Finset.mul_sum, hVan v abcd.1.1 abcd.1.2 abcd.2.1 abcd.2.2, mul_zero]
    rw [← Fintype.sum_prod_type']
    rw [← hSum0]
    refine Fintype.sum_equiv e _ _ fun ⟨u, p⟩ => ?_
    have hprod_u : (∏ j : HighestSpinor.Slots r, π (u j)) =
        (∏ i : Fin r, π (u (.inl i))) * (π (u (.inr 0)) * π (u (.inr 1)) * π (u (.inr 2)) * π (u (.inr 3))) := by
      rw [Fintype.prod_sum_type, Fin.prod_univ_four]
    have hprod_v : (∏ i : Fin r, v (p i, u (.inl i))) =
        (∏ i : Fin r, ξ (p i)) * (∏ i : Fin r, π (u (.inl i))) :=
      Finset.prod_mul_distrib
    change (∏ i : Fin r, ξ (p i)) * (∏ j : HighestSpinor.Slots r, π (u j)) *
        OrderZeroCurvature.readMinus (markJetWeyl Λ h r (fun i => (p i, u (.inl i))))
          (u (.inr 0)) (u (.inr 1)) (u (.inr 2)) (u (.inr 3)) =
      (π (u (.inr 0)) * π (u (.inr 1)) * π (u (.inr 2)) * π (u (.inr 3))) *
        ((∏ i : Fin r, v (p i, u (.inl i))) *
          OrderZeroCurvature.readMinus (markJetWeyl Λ h r (fun i => (p i, u (.inl i))))
            (u (.inr 0)) (u (.inr 1)) (u (.inr 2)) (u (.inr 3)))
    rw [hprod_u, hprod_v]
    ring
  have hAvg : HighestSpinor.average (HighestCurvature.minusArray (markJetWeyl Λ h r)) =
      HighestSpinor.ofNegative (germMinusRecord Λ h r) := by
    rw [← (markJetWeyl_proj Λ h hgerm r).2]
    unfold HighestSpinor.ofNegative HighestCurvature.minusInput HighestSpinor.minusProjection
    rw [LinearEquiv.apply_symm_apply, HighestSpinor.ofInput_plusProjection]
  have hPoly : ∀ s t : ℂ,
      ∑ a : Fin (r + 1), ∑ b : Fin (r + 5),
        (((Finset.univ.filter (fun p : Fin r → SpinIndex => Spinor.onesCount p = a)).card : ℂ) *
         ((Finset.univ.filter (fun u : HighestSpinor.Slots r → SpinIndex => HighestSpinor.count u = b)).card : ℂ) *
         Spinor.mixedComponent ℂ r (r + 4) a b (germMinusRecord Λ h r)) *
          s ^ a.val * t ^ b.val = 0 := by
    intro s t
    have h0 := (average_weighted_sum (HighestCurvature.minusArray (markJetWeyl Λ h r))
      ![1, s] ![1, t]).trans (hContr s t)
    rw [hAvg] at h0
    have h1 :
        ∑ u : HighestSpinor.Slots r → SpinIndex, ∑ p : Fin r → SpinIndex,
          (∏ i : Fin r, (![1, s] : SpinIndex → ℂ) (p i)) *
          (∏ j : HighestSpinor.Slots r, (![1, t] : SpinIndex → ℂ) (u j)) *
            HighestSpinor.ofNegative (germMinusRecord Λ h r) u p =
        ∑ a : Fin (r + 1), ∑ b : Fin (r + 5),
          (((Finset.univ.filter (fun p : Fin r → SpinIndex => Spinor.onesCount p = a)).card : ℂ) *
           ((Finset.univ.filter (fun u : HighestSpinor.Slots r → SpinIndex => HighestSpinor.count u = b)).card : ℂ) *
           Spinor.mixedComponent ℂ r (r + 4) a b (germMinusRecord Λ h r)) *
            s ^ a.val * t ^ b.val := by
      simp_rw [prod_bin_fin, prod_bin_slots, HighestSpinor.ofNegative_component]
      rw [Finset.sum_comm]
      rw [← Finset.sum_fiberwise (Finset.univ : Finset (Fin r → SpinIndex)) Spinor.onesCount]
      refine Finset.sum_congr rfl fun a _ => ?_
      have hinner (p : Fin r → SpinIndex) (hp : p ∈ Finset.univ.filter (fun p => Spinor.onesCount p = a)) :
          ∑ u : HighestSpinor.Slots r → SpinIndex,
            s ^ (Spinor.onesCount p).val * t ^ (HighestSpinor.count u).val *
              Spinor.mixedComponent ℂ r (r + 4) (Spinor.onesCount p) (HighestSpinor.count u)
                (germMinusRecord Λ h r) =
          ∑ b : Fin (r + 5),
            ((Finset.univ.filter (fun u : HighestSpinor.Slots r → SpinIndex => HighestSpinor.count u = b)).card : ℂ) *
              (s ^ a.val * t ^ b.val *
                Spinor.mixedComponent ℂ r (r + 4) a b (germMinusRecord Λ h r)) := by
        have hpa : Spinor.onesCount p = a := (Finset.mem_filter.mp hp).2
        rw [hpa]
        rw [← Finset.sum_fiberwise (Finset.univ : Finset (HighestSpinor.Slots r → SpinIndex))
          HighestSpinor.count]
        refine Finset.sum_congr rfl fun b _ => ?_
        have hconst : ∀ u ∈ Finset.univ.filter (fun u : HighestSpinor.Slots r → SpinIndex =>
            HighestSpinor.count u = b),
            s ^ a.val * t ^ (HighestSpinor.count u).val *
              Spinor.mixedComponent ℂ r (r + 4) a (HighestSpinor.count u)
                (germMinusRecord Λ h r) =
            s ^ a.val * t ^ b.val *
              Spinor.mixedComponent ℂ r (r + 4) a b (germMinusRecord Λ h r) := by
          intro u hu
          rw [(Finset.mem_filter.mp hu).2]
        rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
      rw [Finset.sum_congr rfl hinner, Finset.sum_const, nsmul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => by ring
    exact h1.symm.trans h0
  refine Spinor.mixedComponent_ext ℂ fun a b => ?_
  rw [map_zero]
  have hcoeff := poly2_eq_zero _ hPoly a b
  have hca : ((Finset.univ.filter (fun p : Fin r → SpinIndex => Spinor.onesCount p = a)).card : ℂ) ≠ 0 := by
    refine Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr ?_)
    exact ⟨Spinor.canonicalSlots a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Spinor.onesCount_canonicalSlots a⟩⟩
  have hcb : ((Finset.univ.filter (fun u : HighestSpinor.Slots r → SpinIndex => HighestSpinor.count u = b)).card : ℂ) ≠ 0 := by
    refine Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr ?_)
    exact ⟨HighestSpinor.canonical b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, HighestSpinor.count_canonical b⟩⟩
  exact (mul_eq_zero.mp hcoeff).resolve_left (mul_ne_zero hca hcb)

private theorem plus_record_zero_of_antiSelfDual (hRayJet : T_4_1_ray_jet_identity)
    (Λ : ℂ) (h : MetricField) (ρ : ℝ) (E : Point → Matrix Index Index ℂ)
    (hh : IsMarkedNormalEinsteinOn Λ h ρ) (hE : IsRadialFrameOn h ρ E)
    (hASD : IsAntiSelfDualWeylOn Λ h ρ E) : IsPureNegativeChiralRecord Λ h := by
  have hgerm := germ_of_normal Λ h ρ hh
  intro r
  have hVan : ∀ (v : Point) (A B C D : SpinIndex),
      ∑ w : Fin r → Index, (∏ i : Fin r, v (w i)) *
        OrderZeroCurvature.readPlus (markJetWeyl Λ h r w) A B C D = 0 := by
    intro v A B C D
    rw [← ray_iteratedDeriv_readPlus hRayJet Λ h ρ E hh hE v r A B C D]
    refine iteratedDeriv_eq_zero_of_eventually_zero r _ ?_
    have hU : IsOpen {t : ℂ | t • v ∈ Metric.ball (0 : Point) ρ} :=
      Metric.isOpen_ball.preimage (continuous_id.smul continuous_const)
    have h0U : (0 : ℂ) ∈ {t : ℂ | t • v ∈ Metric.ball (0 : Point) ρ} := by
      show (0 : ℂ) • v ∈ Metric.ball (0 : Point) ρ
      rw [zero_smul]
      exact Metric.mem_ball_self hh.1
    filter_upwards [hU.mem_nhds h0U] with t ht
    exact hASD (t • v) ht A B C D
  have hContr : ∀ (s t : ℂ),
      ∑ u : HighestSpinor.Slots r → SpinIndex, ∑ p : Fin r → SpinIndex,
        (∏ i : Fin r, (![1, s] : SpinIndex → ℂ) (p i)) *
        (∏ j : HighestSpinor.Slots r, (![1, t] : SpinIndex → ℂ) (u j)) *
          HighestCurvature.plusArray (markJetWeyl Λ h r) u p = 0 := by
    intro s t
    let ξ : SpinIndex → ℂ := ![1, s]
    let π : SpinIndex → ℂ := ![1, t]
    let v : Point := fun idx => π idx.1 * ξ idx.2
    let e : (HighestSpinor.Slots r → SpinIndex) × (Fin r → SpinIndex) ≃
        ((SpinIndex × SpinIndex) × (SpinIndex × SpinIndex)) × (Fin r → Index) :=
      { toFun := fun q =>
          (((q.1 (.inr 0), q.1 (.inr 1)), (q.1 (.inr 2), q.1 (.inr 3))),
            fun i => (q.1 (.inl i), q.2 i))
        invFun := fun q =>
          (Sum.elim (fun i => (q.2 i).1) ![q.1.1.1, q.1.1.2, q.1.2.1, q.1.2.2],
            fun i => (q.2 i).2)
        left_inv := fun ⟨u, p⟩ => by
          refine Prod.ext ?_ rfl
          funext x
          rcases x with i | j
          · rfl
          · fin_cases j <;> rfl
        right_inv := fun ⟨⟨⟨A, B⟩, ⟨C, D⟩⟩, w⟩ => rfl }
    have hSum0 :
        ∑ q : ((SpinIndex × SpinIndex) × (SpinIndex × SpinIndex)) × (Fin r → Index),
          (π q.1.1.1 * π q.1.1.2 * π q.1.2.1 * π q.1.2.2) *
          ((∏ i : Fin r, v (q.2 i)) *
            OrderZeroCurvature.readPlus (markJetWeyl Λ h r q.2)
              q.1.1.1 q.1.1.2 q.1.2.1 q.1.2.2) = 0 := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_eq_zero fun abcd _ => ?_
      dsimp only
      rw [← Finset.mul_sum, hVan v abcd.1.1 abcd.1.2 abcd.2.1 abcd.2.2, mul_zero]
    rw [← Fintype.sum_prod_type']
    rw [← hSum0]
    refine Fintype.sum_equiv e _ _ fun ⟨u, p⟩ => ?_
    have hprod_u : (∏ j : HighestSpinor.Slots r, π (u j)) =
        (∏ i : Fin r, π (u (.inl i))) * (π (u (.inr 0)) * π (u (.inr 1)) * π (u (.inr 2)) * π (u (.inr 3))) := by
      rw [Fintype.prod_sum_type, Fin.prod_univ_four]
    have hprod_v : (∏ i : Fin r, v (u (.inl i), p i)) =
        (∏ i : Fin r, π (u (.inl i))) * (∏ i : Fin r, ξ (p i)) :=
      Finset.prod_mul_distrib
    change (∏ i : Fin r, ξ (p i)) * (∏ j : HighestSpinor.Slots r, π (u j)) *
        OrderZeroCurvature.readPlus (markJetWeyl Λ h r (fun i => (u (.inl i), p i)))
          (u (.inr 0)) (u (.inr 1)) (u (.inr 2)) (u (.inr 3)) =
      (π (u (.inr 0)) * π (u (.inr 1)) * π (u (.inr 2)) * π (u (.inr 3))) *
        ((∏ i : Fin r, v (u (.inl i), p i)) *
          OrderZeroCurvature.readPlus (markJetWeyl Λ h r (fun i => (u (.inl i), p i)))
            (u (.inr 0)) (u (.inr 1)) (u (.inr 2)) (u (.inr 3)))
    rw [hprod_u, hprod_v]
    ring
  have hAvg : HighestSpinor.average (HighestCurvature.plusArray (markJetWeyl Λ h r)) =
      HighestSpinor.ofInput (germPlusRecord Λ h r) := by
    rw [← (markJetWeyl_proj Λ h hgerm r).1]
    exact (HighestSpinor.ofInput_plusProjection _).symm
  have hPoly : ∀ s t : ℂ,
      ∑ a : Fin (r + 1), ∑ b : Fin (r + 5),
        (((Finset.univ.filter (fun p : Fin r → SpinIndex => Spinor.onesCount p = a)).card : ℂ) *
         ((Finset.univ.filter (fun u : HighestSpinor.Slots r → SpinIndex => HighestSpinor.count u = b)).card : ℂ) *
         Spinor.mixedComponent ℂ (r + 4) r b a (germPlusRecord Λ h r)) *
          s ^ a.val * t ^ b.val = 0 := by
    intro s t
    have h0 := (average_weighted_sum (HighestCurvature.plusArray (markJetWeyl Λ h r))
      ![1, s] ![1, t]).trans (hContr s t)
    rw [hAvg] at h0
    have h1 :
        ∑ u : HighestSpinor.Slots r → SpinIndex, ∑ p : Fin r → SpinIndex,
          (∏ i : Fin r, (![1, s] : SpinIndex → ℂ) (p i)) *
          (∏ j : HighestSpinor.Slots r, (![1, t] : SpinIndex → ℂ) (u j)) *
            HighestSpinor.ofInput (germPlusRecord Λ h r) u p =
        ∑ a : Fin (r + 1), ∑ b : Fin (r + 5),
          (((Finset.univ.filter (fun p : Fin r → SpinIndex => Spinor.onesCount p = a)).card : ℂ) *
           ((Finset.univ.filter (fun u : HighestSpinor.Slots r → SpinIndex => HighestSpinor.count u = b)).card : ℂ) *
           Spinor.mixedComponent ℂ (r + 4) r b a (germPlusRecord Λ h r)) *
            s ^ a.val * t ^ b.val := by
      simp_rw [prod_bin_fin, prod_bin_slots, HighestSpinor.ofInput]
      rw [Finset.sum_comm]
      rw [← Finset.sum_fiberwise (Finset.univ : Finset (Fin r → SpinIndex)) Spinor.onesCount]
      refine Finset.sum_congr rfl fun a _ => ?_
      have hinner (p : Fin r → SpinIndex) (hp : p ∈ Finset.univ.filter (fun p => Spinor.onesCount p = a)) :
          ∑ u : HighestSpinor.Slots r → SpinIndex,
            s ^ (Spinor.onesCount p).val * t ^ (HighestSpinor.count u).val *
              Spinor.mixedComponent ℂ (r + 4) r (HighestSpinor.count u) (Spinor.onesCount p)
                (germPlusRecord Λ h r) =
          ∑ b : Fin (r + 5),
            ((Finset.univ.filter (fun u : HighestSpinor.Slots r → SpinIndex => HighestSpinor.count u = b)).card : ℂ) *
              (s ^ a.val * t ^ b.val *
                Spinor.mixedComponent ℂ (r + 4) r b a (germPlusRecord Λ h r)) := by
        have hpa : Spinor.onesCount p = a := (Finset.mem_filter.mp hp).2
        rw [hpa]
        rw [← Finset.sum_fiberwise (Finset.univ : Finset (HighestSpinor.Slots r → SpinIndex))
          HighestSpinor.count]
        refine Finset.sum_congr rfl fun b _ => ?_
        have hconst : ∀ u ∈ Finset.univ.filter (fun u : HighestSpinor.Slots r → SpinIndex =>
            HighestSpinor.count u = b),
            s ^ a.val * t ^ (HighestSpinor.count u).val *
              Spinor.mixedComponent ℂ (r + 4) r (HighestSpinor.count u) a
                (germPlusRecord Λ h r) =
            s ^ a.val * t ^ b.val *
              Spinor.mixedComponent ℂ (r + 4) r b a (germPlusRecord Λ h r) := by
          intro u hu
          rw [(Finset.mem_filter.mp hu).2]
        rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
      rw [Finset.sum_congr rfl hinner, Finset.sum_const, nsmul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => by ring
    exact h1.symm.trans h0
  refine Spinor.mixedComponent_ext ℂ fun b a => ?_
  rw [map_zero]
  have hcoeff := poly2_eq_zero _ hPoly a b
  have hca : ((Finset.univ.filter (fun p : Fin r → SpinIndex => Spinor.onesCount p = a)).card : ℂ) ≠ 0 := by
    refine Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr ?_)
    exact ⟨Spinor.canonicalSlots a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Spinor.onesCount_canonicalSlots a⟩⟩
  have hcb : ((Finset.univ.filter (fun u : HighestSpinor.Slots r → SpinIndex => HighestSpinor.count u = b)).card : ℂ) ≠ 0 := by
    refine Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr ?_)
    exact ⟨HighestSpinor.canonical b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, HighestSpinor.count_canonical b⟩⟩
  exact (mul_eq_zero.mp hcoeff).resolve_left (mul_ne_zero hca hcb)

/-! ### 4. Constant curvature and flat Minkowski metric helpers -/

private theorem scalar_hasSum_local (Λ : ℂ) (x : Point) (a b c d : Index) :
    HasSum (fun n : ℕ => ((n.factorial : ℂ))⁻¹ * ∑ w : Fin n → Index,
        (∏ i : Fin n, x (w i)) * FiniteCurvature.scalarJet n Λ w a b c d)
      (OrderZeroCurvature.scalarPart Λ a b c d) := by
  have h0 : ((Nat.factorial 0 : ℂ))⁻¹ * ∑ w : Fin 0 → Index,
      (∏ i : Fin 0, x (w i)) * FiniteCurvature.scalarJet 0 Λ w a b c d =
      OrderZeroCurvature.scalarPart Λ a b c d := by
    simp [FiniteCurvature.scalarJet]
  rw [← h0]
  refine hasSum_single 0 fun n hn => ?_
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  simp [FiniteCurvature.scalarJet]

private theorem constantCurvature_of_double_zero
    (hTaylor : T_7_2_framed_curvature_taylor)
    (hJetM : T_7_2_jet_negative_weyl_vanishes)
    (hJetP : T_7_2_jet_positive_weyl_vanishes)
    (Λ : ℂ) (h : MetricField) (ρ : ℝ) (E : Point → Matrix Index Index ℂ)
    (hh : IsMarkedNormalEinsteinOn Λ h ρ) (hE : IsRadialFrameOn h ρ E)
    (hP : IsPurePositiveChiralRecord Λ h) (hN : IsPureNegativeChiralRecord Λ h) :
    IsConstantCurvatureOn Λ h ρ E := by
  have hgerm := germ_of_normal Λ h ρ hh
  have hjet0 : ∀ (n : ℕ) (w : Fin n → Index), markJetWeyl Λ h n w = 0 := by
    intro n w
    obtain ⟨halg, hric⟩ := markJetWeyl_alg_ricci Λ h hgerm n w
    refine OrderZeroCurvature.zero_of_ricci_and_records (markJetWeyl Λ h n w) halg hric ?_ ?_
    · intro k
      fin_cases k <;> exact hJetP Λ h hgerm hN n w _ _ _ _
    · intro k
      fin_cases k <;> exact hJetM Λ h hgerm hP n w _ _ _ _
  intro x hx
  funext a b c d
  have hsum := (hTaylor Λ h ρ E hh hE x hx a b c d).sub (scalar_hasSum_local Λ x a b c d)
  have hzero : (fun n : ℕ =>
      ((n.factorial : ℂ))⁻¹ * ∑ w : Fin n → Index, (∏ i : Fin n, x (w i)) *
        ActualFullRiemannJets.riemannJet h n 0 (Sum.elim w ![a, b, c, d]) -
      ((n.factorial : ℂ))⁻¹ * ∑ w : Fin n → Index, (∏ i : Fin n, x (w i)) *
        FiniteCurvature.scalarJet n Λ w a b c d) = fun _ => 0 := by
    funext n
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    have hterm (w : Fin n → Index) :
        (∏ i : Fin n, x (w i)) *
          ActualFullRiemannJets.riemannJet h n 0 (Sum.elim w ![a, b, c, d]) -
        (∏ i : Fin n, x (w i)) * FiniteCurvature.scalarJet n Λ w a b c d = 0 := by
      rw [← mul_sub]
      change (∏ i : Fin n, x (w i)) * markJetWeyl Λ h n w a b c d = 0
      rw [hjet0 n w]
      simp
    simp [hterm]
  rw [hzero] at hsum
  exact sub_eq_zero.mp (hsum.unique hasSum_zero)

private theorem flat_metricFirst_zero (x : Point) (i b c : Index) :
    metricFirst flatMetricField x i b c = 0 := by
  unfold metricFirst flatMetricField coordPartial
  exact deriv_const 0 (FixedTangent.metric b c)

private theorem flat_connection_zero (inv : MetricField) (x : Point) (b c m : Index) :
    connection flatMetricField inv x b c m = 0 := by
  have hlow (n : Index) : CoordinateCurvature.lowerConnection (metricFirst flatMetricField x) b c n = 0 := by
    unfold CoordinateCurvature.lowerConnection
    simp [flat_metricFirst_zero]
  simp [connection, hlow, Matrix.mulVec, dotProduct]

private theorem flat_raisedCurvature_zero (inv : MetricField) (x : Point) (a b c m : Index) :
    raisedCurvature flatMetricField inv x a b c m = 0 := by
  unfold raisedCurvature
  have hc : (fun y : Point => connection flatMetricField inv y b c m) = fun _ => 0 :=
    funext fun y => flat_connection_zero inv y b c m
  have hc' : (fun y : Point => connection flatMetricField inv y a c m) = fun _ => 0 :=
    funext fun y => flat_connection_zero inv y a c m
  rw [hc, hc']
  simp [coordPartial, flat_connection_zero]

private theorem flat_curvature_zero (inv : MetricField) (x : Point) (a b c d : Index) :
    curvature flatMetricField inv x a b c d = 0 := by
  simp [curvature, flat_raisedCurvature_zero]

private theorem flat_ricci_zero (inv : MetricField) (x : Point) (b c : Index) :
    WaveMetricGeometry.ricci flatMetricField inv x b c = 0 := by
  simp [WaveMetricGeometry.ricci, flat_curvature_zero]

private theorem flat_metric_det_ne_zero : (FixedTangent.metric).det ≠ 0 := by
  have h1 : ActualPointMarkedContraction.frameMatrix (LinearEquiv.refl ℂ Point) = 1 := by
    change LinearMap.toMatrix' (LinearMap.id : Point →ₗ[ℂ] Point) = _
    exact LinearMap.toMatrix'_id
  have hGram : (ActualPointMarkedContraction.frameMatrix (LinearEquiv.refl ℂ Point)).transpose *
      flatMetricField 0 * ActualPointMarkedContraction.frameMatrix (LinearEquiv.refl ℂ Point) =
      FixedTangent.metric := by
    rw [h1, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]
    rfl
  exact (ActualPointMarkedContraction.ordinary_inverse_of_point_gram flatMetricField 0
    (LinearEquiv.refl ℂ Point) hGram).2.1

private theorem flat_isMarkedNormal : IsMarkedNormalEinsteinOn 0 flatMetricField 1 := by
  refine ⟨zero_lt_one, rfl, fun x _ => ⟨fun i j => analyticAt_const, flat_metric_det_ne_zero,
    fun i j => FixedTangent.metric_symmetric i j,
    fun b c => by simp [flat_ricci_zero],
    fun m => by simp [flat_connection_zero]⟩⟩

private theorem flat_isRadialFrame : IsRadialFrameOn flatMetricField 1 (fun _ => 1) := by
  refine ⟨rfl, fun x _ => ⟨fun i k => analyticAt_const, ?_, fun m k => ?_⟩⟩
  · simp [flatMetricField]
  · simp [flat_connection_zero]

private theorem flat_framedCurvature_zero (x : Point) :
    framedCurvature flatMetricField (fun _ => 1) x = 0 := by
  funext a b c d
  unfold framedCurvature
  have hzero (a' b' c' d' : Index) :
      ActualFullRiemannJets.riemannJet flatMetricField 0 x (Sum.elim Fin.elim0 ![a', b', c', d']) = 0 :=
    flat_curvature_zero (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse flatMetricField)
      x a' b' c' d'
  simp [hzero]

private theorem scalarPart_zero : OrderZeroCurvature.scalarPart 0 = 0 := by
  funext a b c d
  simp [OrderZeroCurvature.scalarPart]

/-! ### 5. Čech zero-class and factorial-bound helpers -/

private theorem residueEncoderPlus_zero : residueEncoderPlus (fun _ => 0) = fun _ => 0 := by
  funext p
  unfold residueEncoderPlus cechNormalSeries cechNormalTerm residuePlusArray residuePlusComp
  have hterm (n : ℕ) :
      (∑ a ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (cechJCount 2 n),
        (if 4 ≤ n then
          (if h : a ≤ n - 4 + 4 ∧ j ≤ n - 4 then
            Spinor.mixedComponent ℂ (n - 4 + 4) (n - 4) ⟨a, Nat.lt_succ_of_le h.1⟩
              ⟨j, Nat.lt_succ_of_le h.2⟩ 0 else 0) /
            ((Nat.factorial (n - a) * Nat.factorial a : ℕ) : ℂ) else 0) *
          cechNormalMonomial n a j p) = 0 := by
    refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun j _ => ?_
    by_cases h4 : 4 ≤ n <;> simp [h4]
  simp_rw [hterm]
  exact tsum_zero

private theorem residueEncoderMinus_zero : residueEncoderMinus (fun _ => 0) = fun _ => 0 := by
  funext p
  unfold residueEncoderMinus cechNormalSeries cechNormalTerm residueMinusArray residueMinusComp
  have hterm (n : ℕ) :
      (∑ a ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (cechJCount (-6) n),
        ((if h : a ≤ n ∧ j ≤ n + 4 then
            Spinor.mixedComponent ℂ n (n + 4) ⟨a, Nat.lt_succ_of_le h.1⟩
              ⟨j, Nat.lt_succ_of_le h.2⟩ 0 else 0) /
          ((Nat.factorial (n - a) * Nat.factorial a : ℕ) : ℂ)) *
          cechNormalMonomial n a j p) = 0 := by
    refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun j _ => ?_
    simp
  simp_rw [hterm]
  exact tsum_zero

private theorem residueEvNormPlus_zero (r : ℕ) : residueEvNormPlus r 0 = 0 := by
  unfold residueEvNormPlus
  let : Nonempty {p : Spinor.Space ℂ × Spinor.Space ℂ // ResidueUnitBall p.1 ∧ ResidueUnitBall p.2} :=
    ⟨⟨(0, 0), by simp [ResidueUnitBall]⟩⟩
  simp only [map_zero, norm_zero, ciSup_const]

private theorem residueEvNormMinus_zero (r : ℕ) : residueEvNormMinus r 0 = 0 := by
  unfold residueEvNormMinus
  let : Nonempty {p : Spinor.Space ℂ × Spinor.Space ℂ // ResidueUnitBall p.1 ∧ ResidueUnitBall p.2} :=
    ⟨⟨(0, 0), by simp [ResidueUnitBall]⟩⟩
  simp only [map_zero, norm_zero, ciSup_const]

private theorem zero_factorialPlus : ResidueFactorialPlus (fun _ => 0) :=
  ⟨1, 1, zero_lt_one, zero_lt_one, fun r => by
    rw [residueEvNormPlus_zero]
    positivity⟩

private theorem zero_factorialMinus : ResidueFactorialMinus (fun _ => 0) :=
  ⟨1, 1, zero_lt_one, zero_lt_one, fun r => by
    rw [residueEvNormMinus_zero]
    positivity⟩

private theorem singleOrderPlus_factorial (U₀ : Spinor.FreePlus ℂ 0) :
    ResidueFactorialPlus (singleOrderPlusList U₀) := by
  refine ⟨max (residueEvNormPlus 0 U₀) 0 + 1, 1, by linarith [le_max_right (residueEvNormPlus 0 U₀) 0],
    zero_lt_one, fun r => ?_⟩
  cases r with
  | zero =>
    simp only [singleOrderPlusList, Nat.factorial_zero, Nat.cast_one, mul_one, pow_zero, inv_one]
    linarith [le_max_left (residueEvNormPlus 0 U₀) 0]
  | succ k =>
    simp only [singleOrderPlusList, residueEvNormPlus_zero, one_pow, inv_one, mul_one]
    have hC : 0 ≤ max (residueEvNormPlus 0 U₀) 0 + 1 := by
      linarith [le_max_right (residueEvNormPlus 0 U₀) 0]
    exact mul_nonneg hC (Nat.cast_nonneg _)

private theorem singleOrderMinus_factorial (V₀ : Spinor.FreeMinus ℂ 0) :
    ResidueFactorialMinus (singleOrderMinusList V₀) := by
  refine ⟨max (residueEvNormMinus 0 V₀) 0 + 1, 1, by linarith [le_max_right (residueEvNormMinus 0 V₀) 0],
    zero_lt_one, fun r => ?_⟩
  cases r with
  | zero =>
    simp only [singleOrderMinusList, Nat.factorial_zero, Nat.cast_one, mul_one, pow_zero, inv_one]
    linarith [le_max_left (residueEvNormMinus 0 V₀) 0]
  | succ k =>
    simp only [singleOrderMinusList, residueEvNormMinus_zero, one_pow, inv_one, mul_one]
    have hC : 0 ≤ max (residueEvNormMinus 0 V₀) 0 + 1 := by
      linarith [le_max_right (residueEvNormMinus 0 V₀) 0]
    exact mul_nonneg hC (Nat.cast_nonneg _)

private theorem cechOverlap_mono {δ₁ ρ₁ δ₂ ρ₂ : ℝ} (hδ : δ₁ ≤ δ₂) (hρ : ρ₁ ≤ ρ₂) :
    cechOverlapDomain δ₁ ρ₁ ⊆ cechOverlapDomain δ₂ ρ₂ := by
  intro q hq
  exact ⟨⟨hq.1.1.trans_le hδ, hq.1.2.trans_le hρ⟩, hq.2.1,
    ⟨hq.2.2.1.trans_le hδ, hq.2.2.2.trans_le hρ⟩⟩

private theorem cechChart_mono {δ₁ ρ₁ δ₂ ρ₂ : ℝ} (hδ : δ₁ ≤ δ₂) (hρ : ρ₁ ≤ ρ₂) :
    cechChartDomain δ₁ ρ₁ ⊆ cechChartDomain δ₂ ρ₂ := by
  intro q hq
  exact ⟨hq.1.trans_le hδ, hq.2.trans_le hρ⟩

/-! ### 6. Order-0 Weyl spinor readout identity -/

private theorem frame_collapse_id (X : Index → Index → Index → Index → ℂ) (a b c d : Index) :
    (∑ a' : Index, ∑ b' : Index, ∑ c' : Index, ∑ d' : Index,
      X a' b' c' d' * (1 : Matrix Index Index ℂ) a' a * (1 : Matrix Index Index ℂ) b' b *
        (1 : Matrix Index Index ℂ) c' c * (1 : Matrix Index Index ℂ) d' d) = X a b c d := by
  simp only [Matrix.one_apply, mul_ite, mul_one, mul_zero]
  simp [Finset.sum_ite_eq']

private theorem comp_perm_sym4 (ψ : Spinor.SymmetricFour ℂ)
    (q : Fin 4 → SpinIndex) (τ : Equiv.Perm (Fin 4)) :
    Spinor.component ψ (q (τ 0)) (q (τ 1)) (q (τ 2)) (q (τ 3)) =
      Spinor.component ψ (q 0) (q 1) (q 2) (q 3) := by
  have h1 : ((fun i => Spinor.basisVector ℂ (q i)) ∘ τ) =
      ![Spinor.basisVector ℂ (q (τ 0)), Spinor.basisVector ℂ (q (τ 1)),
        Spinor.basisVector ℂ (q (τ 2)), Spinor.basisVector ℂ (q (τ 3))] := by
    funext i
    fin_cases i <;> rfl
  have h2 : (fun i => Spinor.basisVector ℂ (q i)) =
      ![Spinor.basisVector ℂ (q 0), Spinor.basisVector ℂ (q 1),
        Spinor.basisVector ℂ (q 2), Spinor.basisVector ℂ (q 3)] := by
    funext i
    fin_cases i <;> rfl
  unfold Spinor.component
  rw [← h1, ← h2]
  exact ψ.property τ _

private theorem orderZero_weyl_readout (Λ : ℂ) (h : MetricField) (ρ : ℝ)
    (E : Point → Matrix Index Index ℂ)
    (hh : IsMarkedNormalEinsteinOn Λ h ρ) (hE : IsRadialFrameOn h ρ E)
    (A B C D : SpinIndex) :
    positiveWeylSpinor Λ h E 0 A B C D =
      Spinor.mixedComponent ℂ 4 0 (Spinor.onesCount ![A, B, C, D]) 0 (germPlusRecord Λ h 0) ∧
    negativeWeylSpinor Λ h E 0 A B C D =
      Spinor.mixedComponent ℂ 0 4 0 (Spinor.onesCount ![A, B, C, D]) (germMinusRecord Λ h 0) := by
  have hgerm := germ_of_normal Λ h ρ hh
  have hweyl0 : OrderZeroCurvature.weylPart Λ (framedCurvature h E 0) = markJetWeyl Λ h 0 Fin.elim0 := by
    funext a b c d
    change framedCurvature h E 0 a b c d - OrderZeroCurvature.scalarPart Λ a b c d =
      ActualFullRiemannJets.riemannJet h 0 0 (Sum.elim Fin.elim0 ![a, b, c, d]) -
        FiniteCurvature.scalarJet 0 Λ Fin.elim0 a b c d
    have hfc : framedCurvature h E 0 a b c d =
        ActualFullRiemannJets.riemannJet h 0 0 (Sum.elim Fin.elim0 ![a, b, c, d]) := by
      unfold framedCurvature
      rw [hE.1]
      exact frame_collapse_id
        (fun a' b' c' d' => ActualFullRiemannJets.riemannJet h 0 0 (Sum.elim Fin.elim0 ![a', b', c', d']))
        a b c d
    rw [hfc]
    rfl
  obtain ⟨halg, hric⟩ := markJetWeyl_alg_ricci Λ h hgerm 0 Fin.elim0
  have hcount : HighestSpinor.count (Sum.elim Fin.elim0 ![A, B, C, D]) = Spinor.onesCount ![A, B, C, D] := by
    unfold HighestSpinor.count HighestSpinor.numbering
    congr 1
    funext i
    fin_cases i <;> rfl
  have hzero : Spinor.onesCount (Fin.elim0 : Fin 0 → SpinIndex) = 0 := by
    apply Fin.ext
    simp [Spinor.onesCount]
  constructor
  · have hcomp : HighestSpinor.Compatible 0 (HighestCurvature.plusArray (markJetWeyl Λ h 0)) := by
      refine ⟨fun τ u p => ?_, fun σ u p => ?_, fun i => i.elim0⟩
      · have hfn : (fun i : Fin 0 => ((u ∘ Equiv.sumCongr (Equiv.refl (Fin 0)) τ) (.inl i), p i)) =
            Fin.elim0 := Subsingleton.elim _ _
        have hfn' : (fun i : Fin 0 => (u (.inl i), p i)) = Fin.elim0 := Subsingleton.elim _ _
        change OrderZeroCurvature.readPlus
            (markJetWeyl Λ h 0 (fun i => ((u ∘ Equiv.sumCongr (Equiv.refl (Fin 0)) τ) (.inl i), p i)))
            (u (.inr (τ 0))) (u (.inr (τ 1))) (u (.inr (τ 2))) (u (.inr (τ 3))) =
          OrderZeroCurvature.readPlus
            (markJetWeyl Λ h 0 (fun i => (u (.inl i), p i)))
            (u (.inr 0)) (u (.inr 1)) (u (.inr 2)) (u (.inr 3))
        rw [hfn, hfn', OrderZeroCurvature.readPlus_decoded _ halg hric,
          OrderZeroCurvature.readPlus_decoded _ halg hric]
        exact comp_perm_sym4 _ (fun j => u (.inr j)) τ
      · have hσ : σ = Equiv.refl (Fin 0) := Subsingleton.elim _ _
        subst hσ
        have hu : u ∘ Equiv.sumCongr (Equiv.refl (Fin 0)) (Equiv.refl (Fin 4)) = u := by
          funext x; rcases x with i | j <;> rfl
        have hp : p ∘ Equiv.refl (Fin 0) = p := rfl
        rw [hu, hp]
    have hrec : HighestSpinor.ofInput (germPlusRecord Λ h 0) =
        HighestCurvature.plusArray (markJetWeyl Λ h 0) := by
      rw [← (markJetWeyl_proj Λ h hgerm 0).1]
      exact (HighestSpinor.ofInput_plusProjection _).trans (HighestSpinor.average_eq hcomp)
    have hv := congrFun (congrFun hrec (Sum.elim Fin.elim0 ![A, B, C, D])) (Fin.elim0 : Fin 0 → SpinIndex)
    have hfn0 : (fun i : Fin 0 =>
        (Sum.elim Fin.elim0 ![A, B, C, D] (.inl i), (Fin.elim0 : Fin 0 → SpinIndex) i)) =
        Fin.elim0 := Subsingleton.elim _ _
    change Spinor.mixedComponent ℂ 4 0 (HighestSpinor.count (Sum.elim Fin.elim0 ![A, B, C, D]))
        (Spinor.onesCount (Fin.elim0 : Fin 0 → SpinIndex)) (germPlusRecord Λ h 0) =
      OrderZeroCurvature.readPlus
        (markJetWeyl Λ h 0 (fun i : Fin 0 =>
          (Sum.elim Fin.elim0 ![A, B, C, D] (.inl i), (Fin.elim0 : Fin 0 → SpinIndex) i)))
        A B C D at hv
    rw [hcount, hzero, hfn0] at hv
    unfold positiveWeylSpinor
    rw [hweyl0]
    exact hv.symm
  · have hcomp : HighestSpinor.Compatible 0 (HighestCurvature.minusArray (markJetWeyl Λ h 0)) := by
      refine ⟨fun τ u p => ?_, fun σ u p => ?_, fun i => i.elim0⟩
      · have hfn : (fun i : Fin 0 => (p i, (u ∘ Equiv.sumCongr (Equiv.refl (Fin 0)) τ) (.inl i))) =
            Fin.elim0 := Subsingleton.elim _ _
        have hfn' : (fun i : Fin 0 => (p i, u (.inl i))) = Fin.elim0 := Subsingleton.elim _ _
        change OrderZeroCurvature.readMinus
            (markJetWeyl Λ h 0 (fun i => (p i, (u ∘ Equiv.sumCongr (Equiv.refl (Fin 0)) τ) (.inl i))))
            (u (.inr (τ 0))) (u (.inr (τ 1))) (u (.inr (τ 2))) (u (.inr (τ 3))) =
          OrderZeroCurvature.readMinus
            (markJetWeyl Λ h 0 (fun i => (p i, u (.inl i))))
            (u (.inr 0)) (u (.inr 1)) (u (.inr 2)) (u (.inr 3))
        rw [hfn, hfn', OrderZeroCurvature.readMinus_decoded _ halg hric,
          OrderZeroCurvature.readMinus_decoded _ halg hric]
        exact comp_perm_sym4 _ (fun j => u (.inr j)) τ
      · have hσ : σ = Equiv.refl (Fin 0) := Subsingleton.elim _ _
        subst hσ
        have hu : u ∘ Equiv.sumCongr (Equiv.refl (Fin 0)) (Equiv.refl (Fin 4)) = u := by
          funext x; rcases x with i | j <;> rfl
        have hp : p ∘ Equiv.refl (Fin 0) = p := rfl
        rw [hu, hp]
    have hrec : HighestSpinor.ofNegative (germMinusRecord Λ h 0) =
        HighestCurvature.minusArray (markJetWeyl Λ h 0) := by
      rw [← (markJetWeyl_proj Λ h hgerm 0).2]
      unfold HighestSpinor.ofNegative HighestCurvature.minusInput HighestSpinor.minusProjection
      rw [LinearEquiv.apply_symm_apply, HighestSpinor.ofInput_plusProjection,
        HighestSpinor.average_eq hcomp]
    have hv := congrFun (congrFun hrec (Sum.elim Fin.elim0 ![A, B, C, D])) (Fin.elim0 : Fin 0 → SpinIndex)
    rw [HighestSpinor.ofNegative_component, hcount, hzero] at hv
    have hfn0 : (fun i : Fin 0 =>
        ((Fin.elim0 : Fin 0 → SpinIndex) i, Sum.elim Fin.elim0 ![A, B, C, D] (.inl i))) =
        Fin.elim0 := Subsingleton.elim _ _
    change Spinor.mixedComponent ℂ 0 4 0 (Spinor.onesCount ![A, B, C, D]) (germMinusRecord Λ h 0) =
      OrderZeroCurvature.readMinus
        (markJetWeyl Λ h 0 (fun i : Fin 0 =>
          ((Fin.elim0 : Fin 0 → SpinIndex) i, Sum.elim Fin.elim0 ![A, B, C, D] (.inl i))))
        A B C D at hv
    rw [hfn0] at hv
    unfold negativeWeylSpinor
    rw [hweyl0]
    exact hv.symm


private theorem cechCohomologous_refl (m : ℤ) (δ ρ : ℝ) (F : CechPt → ℂ)
    (hF : IsCechRep δ ρ F) : CechCohomologous m δ ρ F δ ρ F :=
  ⟨δ, ρ, hF.1, hF.2.1, le_rfl, le_rfl, le_rfl, le_rfl,
    fun _ => 0, fun _ => 0, differentiableOn_const 0, differentiableOn_const 0,
    fun p _ => by simp [cechDiff]⟩

/-! ### 7. Main Theorem (`S_8_2_chiral_limits_core_v1_v1`) -/

theorem S_8_2_chiral_limits_core_v1_v1
    (hRayJet : T_4_1_ray_jet_identity)
    (hTaylor : T_7_2_framed_curvature_taylor)
    (hJetM : T_7_2_jet_negative_weyl_vanishes)
    (hJetP : T_7_2_jet_positive_weyl_vanishes)
    (hNormM : T_7_2_normal_negative_weyl_vanishes)
    (hNormP : T_7_2_normal_positive_weyl_vanishes)
    (hRecM : T_7_2_negative_record_zero_negative_weyl_vanishes)
    (hRecP : T_7_2_positive_record_zero_positive_weyl_vanishes)
    (hResCorr : T_3_1_residue_correspondence)
    (hResRepInd : T_3_1_residue_contour_rep_independent)
    (hFacReal : T_4_1_factorial_realization)
    (hRadFrame : T_4_1_radial_frame_exists)
    (hMarkUniq : T_4_1_marked_isometry_uniqueness)
    (hRecInv : T_4_1_record_fixed_mark_invariant)
    (hNormUniq : T_a_4_formal_marked_normal_uniqueness)
    (hMetric : T_2_4_metric_level) :
    T_8_2_chiral_limits_core_v1 := by
  -- Clause (1a): Exact bidirectional characterization in normal coordinates
  have hClause1a :
      ∀ (Λ : ℂ) (h : MetricField) (ρ : ℝ) (E : Point → Matrix Index Index ℂ),
        IsMarkedNormalEinsteinOn Λ h ρ → IsRadialFrameOn h ρ E →
        (IsPurePositiveChiralRecord Λ h ↔ IsSelfDualWeylOn Λ h ρ E) ∧
        (IsPureNegativeChiralRecord Λ h ↔ IsAntiSelfDualWeylOn Λ h ρ E) ∧
        ((IsPurePositiveChiralRecord Λ h ∧ IsPureNegativeChiralRecord Λ h) ↔
          IsConstantCurvatureOn Λ h ρ E) := by
    intro Λ h ρ E hh hE
    have hIffP : IsPurePositiveChiralRecord Λ h ↔ IsSelfDualWeylOn Λ h ρ E :=
      ⟨fun hP => hNormM Λ h ρ E hh hE hP,
       fun hSD => minus_record_zero_of_selfDual hRayJet Λ h ρ E hh hE hSD⟩
    have hIffN : IsPureNegativeChiralRecord Λ h ↔ IsAntiSelfDualWeylOn Λ h ρ E :=
      ⟨fun hN => hNormP Λ h ρ E hh hE hN,
       fun hASD => plus_record_zero_of_antiSelfDual hRayJet Λ h ρ E hh hE hASD⟩
    refine ⟨hIffP, hIffN, ⟨fun ⟨hP, hN⟩ =>
      constantCurvature_of_double_zero hTaylor hJetM hJetP Λ h ρ E hh hE hP hN,
      fun hCC => ?_⟩⟩
    have hSD : IsSelfDualWeylOn Λ h ρ E := by
      intro x hx A B C D
      unfold negativeWeylSpinor
      rw [hCC x hx]
      simp [OrderZeroCurvature.weylPart, OrderZeroCurvature.readMinus]
    have hASD : IsAntiSelfDualWeylOn Λ h ρ E := by
      intro x hx A B C D
      unfold positiveWeylSpinor
      rw [hCC x hx]
      simp [OrderZeroCurvature.weylPart, OrderZeroCurvature.readPlus]
    exact ⟨hIffP.mpr hSD, hIffN.mpr hASD⟩
  -- Clause (1b): Exact bidirectional characterization on all marked Einstein germs
  have hClause1b :
      ∀ (Λ : ℂ) (g : MetricField), IsMarkedEinsteinGerm Λ g →
        (IsPurePositiveChiralRecord Λ g ↔
          ∃ (h : MetricField) (ρ : ℝ) (E : Point → Matrix Index Index ℂ),
            IsMarkedEinsteinGerm Λ h ∧ IsMarkedNormalEinsteinOn Λ h ρ ∧ IsRadialFrameOn h ρ E ∧
            FixedMarkIsometric g h ∧ FixedMarkIsometric h g ∧ IsSelfDualWeylOn Λ h ρ E) ∧
        (IsPureNegativeChiralRecord Λ g ↔
          ∃ (h : MetricField) (ρ : ℝ) (E : Point → Matrix Index Index ℂ),
            IsMarkedEinsteinGerm Λ h ∧ IsMarkedNormalEinsteinOn Λ h ρ ∧ IsRadialFrameOn h ρ E ∧
            FixedMarkIsometric g h ∧ FixedMarkIsometric h g ∧ IsAntiSelfDualWeylOn Λ h ρ E) := by
    intro Λ g hg
    refine ⟨⟨fun hP => hRecM Λ g hg hP, ?_⟩, ⟨fun hN => hRecP Λ g hg hN, ?_⟩⟩
    · rintro ⟨h, ρ, E, hh, hhNorm, hE, hgh, _, hSD⟩
      have hPh := (hClause1a Λ h ρ E hhNorm hE).1.mpr hSD
      have heq := (hRecInv Λ g h hg hh hgh).2
      intro r
      rw [congrFun heq r, hPh r]
    · rintro ⟨h, ρ, E, hh, hhNorm, hE, hgh, _, hASD⟩
      have hNh := (hClause1a Λ h ρ E hhNorm hE).2.1.mpr hASD
      have heq := (hRecInv Λ g h hg hh hgh).1
      intro r
      rw [congrFun heq r, hNh r]
  -- Clause (2b): Čech characterization of pure chiral inputs
  have hClause2b :
      ∀ a : OriginalInputRep, IsOriginalInput a →
        (IsPurePositiveInput a ↔ ∀ r : ℕ, generationMinus a r = 0) ∧
        (IsPureNegativeInput a ↔ ∀ r : ℕ, generationPlus a r = 0) := by
    intro a ha
    constructor
    · constructor
      · rintro ⟨_, hCoh⟩
        have hCoh' : CechCohomologous (-6) a.2.1 a.2.2.1 a.2.2.2 1 2 (residueEncoderMinus (fun _ => 0)) := by
          rw [residueEncoderMinus_zero]
          exact hCoh
        exact (hResRepInd.2.2 (fun _ => 0) zero_factorialMinus
          a.2.1 a.2.2.1 a.2.2.2 1 2 ha.2 hCoh').choose_spec.2.2
      · intro hgen0
        refine ⟨ha, ?_⟩
        obtain ⟨U, hU, δ', ρ', hδ', hρ', hδ'le, hρ'le, aN, aS, haN, haS, hSumA⟩ :=
          hResCorr.2.1 a.2.1 a.2.2.1 a.2.2.2 ha.2
        obtain ⟨δU, ρU, hRepU, hSumU⟩ := hResCorr.2.2.2 U hU
        let δ₀ := min δ' δU
        let ρ₀ := min ρ' ρU
        have hδ₀ : 0 < δ₀ := lt_min hδ' hRepU.1
        have hρ₀ : 1 < ρ₀ := lt_min hρ' hRepU.2.1
        have hCohU : CechCohomologous (-6) a.2.1 a.2.2.1 a.2.2.2 δU ρU (residueEncoderMinus U) := by
          refine ⟨δ₀, ρ₀, hδ₀, hρ₀, (min_le_left _ _).trans hδ'le, min_le_right _ _,
            (min_le_left _ _).trans hρ'le, min_le_right _ _, aN, aS,
            haN.mono (cechChart_mono (min_le_left _ _) (min_le_left _ _)),
            haS.mono (cechChart_mono (min_le_left _ _) (min_le_left _ _)),
            fun q hq => ?_⟩
          have h1 := hSumA q (cechOverlap_mono (min_le_left _ _) (min_le_left _ _) hq)
          have h2 := hSumU q (cechOverlap_mono (min_le_right _ _) (min_le_right _ _) hq)
          have heq := h1.unique h2
          linear_combination heq
        have hUgen := (hResRepInd.2.2 U hU a.2.1 a.2.2.1 a.2.2.2 δU ρU ha.2 hCohU).choose_spec.2.2
        have hU0 : U = fun _ => 0 := funext fun r => (hUgen r).symm.trans (hgen0 r)
        subst hU0
        let δ₁ := min δ₀ 1
        let ρ₁ := min ρ₀ 2
        refine ⟨δ₁, ρ₁, lt_min hδ₀ zero_lt_one, lt_min hρ₀ one_lt_two,
          (min_le_left _ _).trans ((min_le_left _ _).trans hδ'le), min_le_right _ _,
          (min_le_left _ _).trans ((min_le_left _ _).trans hρ'le), min_le_right _ _,
          aN, aS,
          haN.mono (cechChart_mono ((min_le_left _ _).trans (min_le_left _ _))
            ((min_le_left _ _).trans (min_le_left _ _))),
          haS.mono (cechChart_mono ((min_le_left _ _).trans (min_le_left _ _))
            ((min_le_left _ _).trans (min_le_left _ _))),
          fun q hq => ?_⟩
        have h1 := hSumA q (cechOverlap_mono ((min_le_left _ _).trans (min_le_left _ _))
          ((min_le_left _ _).trans (min_le_left _ _)) hq)
        have h2 := hSumU q (cechOverlap_mono ((min_le_left _ _).trans (min_le_right _ _))
          ((min_le_left _ _).trans (min_le_right _ _)) hq)
        rw [residueEncoderMinus_zero] at h2
        have heq := h1.unique h2
        change a.2.2.2 q - 0 = cechDiff (-6) aN aS q
        linear_combination heq
    · constructor
      · rintro ⟨_, hCoh⟩
        have hCoh' : CechCohomologous 2 a.1.1 a.1.2.1 a.1.2.2 1 2 (residueEncoderPlus (fun _ => 0)) := by
          rw [residueEncoderPlus_zero]
          exact hCoh
        exact (hResRepInd.1.2 (fun _ => 0) zero_factorialPlus
          a.1.1 a.1.2.1 a.1.2.2 1 2 ha.1 hCoh').choose_spec.2.2
      · intro hgen0
        refine ⟨ha, ?_⟩
        obtain ⟨U, hU, δ', ρ', hδ', hρ', hδ'le, hρ'le, aN, aS, haN, haS, hSumA⟩ :=
          hResCorr.1.1 a.1.1 a.1.2.1 a.1.2.2 ha.1
        obtain ⟨δU, ρU, hRepU, hSumU⟩ := hResCorr.1.2.2 U hU
        let δ₀ := min δ' δU
        let ρ₀ := min ρ' ρU
        have hδ₀ : 0 < δ₀ := lt_min hδ' hRepU.1
        have hρ₀ : 1 < ρ₀ := lt_min hρ' hRepU.2.1
        have hCohU : CechCohomologous 2 a.1.1 a.1.2.1 a.1.2.2 δU ρU (residueEncoderPlus U) := by
          refine ⟨δ₀, ρ₀, hδ₀, hρ₀, (min_le_left _ _).trans hδ'le, min_le_right _ _,
            (min_le_left _ _).trans hρ'le, min_le_right _ _, aN, aS,
            haN.mono (cechChart_mono (min_le_left _ _) (min_le_left _ _)),
            haS.mono (cechChart_mono (min_le_left _ _) (min_le_left _ _)),
            fun q hq => ?_⟩
          have h1 := hSumA q (cechOverlap_mono (min_le_left _ _) (min_le_left _ _) hq)
          have h2 := hSumU q (cechOverlap_mono (min_le_right _ _) (min_le_right _ _) hq)
          have heq := h1.unique h2
          linear_combination heq
        have hUgen := (hResRepInd.1.2 U hU a.1.1 a.1.2.1 a.1.2.2 δU ρU ha.1 hCohU).choose_spec.2.2
        have hU0 : U = fun _ => 0 := funext fun r => (hUgen r).symm.trans (hgen0 r)
        subst hU0
        let δ₁ := min δ₀ 1
        let ρ₁ := min ρ₀ 2
        refine ⟨δ₁, ρ₁, lt_min hδ₀ zero_lt_one, lt_min hρ₀ one_lt_two,
          (min_le_left _ _).trans ((min_le_left _ _).trans hδ'le), min_le_right _ _,
          (min_le_left _ _).trans ((min_le_left _ _).trans hρ'le), min_le_right _ _,
          aN, aS,
          haN.mono (cechChart_mono ((min_le_left _ _).trans (min_le_left _ _))
            ((min_le_left _ _).trans (min_le_left _ _))),
          haS.mono (cechChart_mono ((min_le_left _ _).trans (min_le_left _ _))
            ((min_le_left _ _).trans (min_le_left _ _))),
          fun q hq => ?_⟩
        have h1 := hSumA q (cechOverlap_mono ((min_le_left _ _).trans (min_le_left _ _))
          ((min_le_left _ _).trans (min_le_left _ _)) hq)
        have h2 := hSumU q (cechOverlap_mono ((min_le_left _ _).trans (min_le_right _ _))
          ((min_le_left _ _).trans (min_le_right _ _)) hq)
        rw [residueEncoderPlus_zero] at h2
        have heq := h1.unique h2
        change a.1.2.2 q - 0 = cechDiff 2 aN aS q
        linear_combination heq
  -- Clause (2a): Čech characterization for germs
  have hClause2a :
      ∀ (Λ : ℂ) (g : MetricField) (δ ρ : ℝ),
        IsMarkedEinsteinGerm Λ g → IsOriginalInput (germInput Λ g δ ρ) →
        (IsPurePositiveChiralRecord Λ g ↔ IsPurePositiveInput (germInput Λ g δ ρ)) ∧
        (IsPureNegativeChiralRecord Λ g ↔ IsPureNegativeInput (germInput Λ g δ ρ)) := by
    intro Λ g δ ρ hg hOrig
    obtain ⟨hfp, hfm, _⟩ := (hMetric Λ).2.1 g hg
    have hRefl2 : CechCohomologous 2 δ ρ (residueEncoderPlus (germPlusRecord Λ g))
        δ ρ (residueEncoderPlus (germPlusRecord Λ g)) :=
      cechCohomologous_refl 2 δ ρ _ hOrig.1
    have hRefl6 : CechCohomologous (-6) δ ρ (residueEncoderMinus (germMinusRecord Λ g))
        δ ρ (residueEncoderMinus (germMinusRecord Λ g)) :=
      cechCohomologous_refl (-6) δ ρ _ hOrig.2
    obtain ⟨_, _, _, hp⟩ := hResRepInd.1.2 (germPlusRecord Λ g) hfp δ ρ
      (residueEncoderPlus (germPlusRecord Λ g)) δ ρ hOrig.1 hRefl2
    obtain ⟨_, _, _, hm⟩ := hResRepInd.2.2 (germMinusRecord Λ g) hfm δ ρ
      (residueEncoderMinus (germMinusRecord Λ g)) δ ρ hOrig.2 hRefl6
    have hgp : generationPlus (germInput Λ g δ ρ) = germPlusRecord Λ g := funext hp
    have hgm : generationMinus (germInput Λ g δ ρ) = germMinusRecord Λ g := funext hm
    obtain ⟨hPosIff, hNegIff⟩ := hClause2b (germInput Λ g δ ρ) hOrig
    rw [hgm] at hPosIff
    rw [hgp] at hNegIff
    exact ⟨hPosIff.symm, hNegIff.symm⟩
  -- Clause (3a): Constant-curvature existence and uniqueness for every Λ ∈ ℂ
  have hClause3a :
      ∀ Λ : ℂ,
        (∃ (h : MetricField) (ρ : ℝ) (E : Point → Matrix Index Index ℂ),
          IsMarkedEinsteinGerm Λ h ∧ IsMarkedNormalEinsteinOn Λ h ρ ∧ IsRadialFrameOn h ρ E ∧
          IsConstantCurvatureOn Λ h ρ E ∧
          IsPurePositiveChiralRecord Λ h ∧ IsPureNegativeChiralRecord Λ h) ∧
        (∀ g₁ g₂ : MetricField, IsMarkedEinsteinGerm Λ g₁ → IsMarkedEinsteinGerm Λ g₂ →
          IsPurePositiveChiralRecord Λ g₁ → IsPureNegativeChiralRecord Λ g₁ →
          IsPurePositiveChiralRecord Λ g₂ → IsPureNegativeChiralRecord Λ g₂ →
          FixedMarkIsometric g₁ g₂ ∧ FixedMarkIsometric g₂ g₁) ∧
        (∀ (h₁ h₂ : MetricField) (ρ₁ ρ₂ : ℝ),
          IsMarkedNormalEinsteinOn Λ h₁ ρ₁ → IsMarkedNormalEinsteinOn Λ h₂ ρ₂ →
          IsPurePositiveChiralRecord Λ h₁ → IsPureNegativeChiralRecord Λ h₁ →
          IsPurePositiveChiralRecord Λ h₂ → IsPureNegativeChiralRecord Λ h₂ →
          h₁ =ᶠ[𝓝 (0 : Point)] h₂) := by
    intro Λ
    refine ⟨?_, ?_, ?_⟩
    · obtain ⟨h, ρ₀, hEin, hNorm₀, _, hRecP0, hRecM0⟩ :=
        hFacReal (fun _ => 0) (fun _ => 0) Λ zero_factorialPlus zero_factorialMinus
      obtain ⟨ρ, hρ, hρle, E, hE⟩ := hRadFrame Λ h ρ₀ hNorm₀
      have hNorm := normal_shrink Λ h hNorm₀ hρ hρle
      have hP : IsPurePositiveChiralRecord Λ h := fun r => congrFun hRecM0 r
      have hN : IsPureNegativeChiralRecord Λ h := fun r => congrFun hRecP0 r
      exact ⟨h, ρ, E, hEin, hNorm, hE, (hClause1a Λ h ρ E hNorm hE).2.2.mp ⟨hP, hN⟩, hP, hN⟩
    · intro g₁ g₂ hg₁ hg₂ hP₁ hN₁ hP₂ hN₂
      have hp : germPlusRecord Λ g₁ = germPlusRecord Λ g₂ := funext fun r => (hN₁ r).trans (hN₂ r).symm
      have hm : germMinusRecord Λ g₁ = germMinusRecord Λ g₂ := funext fun r => (hP₁ r).trans (hP₂ r).symm
      exact ⟨hMarkUniq Λ g₁ g₂ hg₁ hg₂ hp hm, hMarkUniq Λ g₂ g₁ hg₂ hg₁ hp.symm hm.symm⟩
    · intro h₁ h₂ ρ₁ ρ₂ hn₁ hn₂ hP₁ hN₁ hP₂ hN₂
      have hg₁ := germ_of_normal Λ h₁ ρ₁ hn₁
      have hg₂ := germ_of_normal Λ h₂ ρ₂ hn₂
      refine hNormUniq.2.2 h₁ h₂ Λ hg₁.1 hg₂.1 hg₁.2.1 hg₂.2.1 hg₁.2.2.1 hg₂.2.2.1
        hg₁.2.2.2 hg₂.2.2.2 ?_ ?_ fun r => ?_
      · filter_upwards [Metric.ball_mem_nhds (0 : Point) hn₁.1] with x hx using (hn₁.2.2 x hx).2.2.2.2
      · filter_upwards [Metric.ball_mem_nhds (0 : Point) hn₂.1] with x hx using (hn₂.2.2 x hx).2.2.2.2
      · change germRecordPair Λ h₁ r = germRecordPair Λ h₂ r
        exact Prod.ext ((hN₁ r).trans (hN₂ r).symm) ((hP₁ r).trans (hP₂ r).symm)
  -- Clause (3b): Flat Minkowski limit Λ = 0
  have hClause3b :
      IsMarkedEinsteinGerm 0 flatMetricField ∧
      IsMarkedNormalEinsteinOn 0 flatMetricField 1 ∧
      IsRadialFrameOn flatMetricField 1 (fun _ => 1) ∧
      IsConstantCurvatureOn 0 flatMetricField 1 (fun _ => 1) ∧
      (∀ x : Point, framedCurvature flatMetricField (fun _ => 1) x = 0) ∧
      IsPurePositiveChiralRecord 0 flatMetricField ∧
      IsPureNegativeChiralRecord 0 flatMetricField ∧
      ∀ g : MetricField, IsMarkedEinsteinGerm 0 g →
        IsPurePositiveChiralRecord 0 g → IsPureNegativeChiralRecord 0 g →
        FixedMarkIsometric g flatMetricField ∧ FixedMarkIsometric flatMetricField g := by
    have hFEin : IsMarkedEinsteinGerm 0 flatMetricField := germ_of_normal 0 flatMetricField 1 flat_isMarkedNormal
    have hFCC : IsConstantCurvatureOn 0 flatMetricField 1 (fun _ => 1) := fun x _ => by
      rw [flat_framedCurvature_zero x, scalarPart_zero]
    obtain ⟨hFP, hFN⟩ := (hClause1a 0 flatMetricField 1 (fun _ => 1) flat_isMarkedNormal flat_isRadialFrame).2.2.mpr hFCC
    refine ⟨hFEin, flat_isMarkedNormal, flat_isRadialFrame, hFCC, flat_framedCurvature_zero, hFP, hFN,
      fun g hg hPg hNg => (hClause3a 0).2.1 g flatMetricField hg hFEin hPg hNg hFP hFN⟩
  -- Clause (4): Full algebraic Weyl (Petrov) type realization on both pure axes and mixed
  have hClause4 :
      ∀ (Λ : ℂ) (U₀ : Spinor.FreePlus ℂ 0) (V₀ : Spinor.FreeMinus ℂ 0),
        (∃ (h : MetricField) (ρ : ℝ) (E : Point → Matrix Index Index ℂ),
          IsMarkedEinsteinGerm Λ h ∧ IsMarkedNormalEinsteinOn Λ h ρ ∧ IsRadialFrameOn h ρ E ∧
          germPlusRecord Λ h 0 = U₀ ∧
          (∀ r : ℕ, germPlusRecord Λ h (r + 1) = 0) ∧
          IsPurePositiveChiralRecord Λ h ∧
          IsSelfDualWeylOn Λ h ρ E ∧
          ∀ A B C D : SpinIndex,
            positiveWeylSpinor Λ h E 0 A B C D =
              Spinor.mixedComponent ℂ 4 0 (Spinor.onesCount ![A, B, C, D]) 0 U₀) ∧
        (∃ (h : MetricField) (ρ : ℝ) (E : Point → Matrix Index Index ℂ),
          IsMarkedEinsteinGerm Λ h ∧ IsMarkedNormalEinsteinOn Λ h ρ ∧ IsRadialFrameOn h ρ E ∧
          germMinusRecord Λ h 0 = V₀ ∧
          (∀ r : ℕ, germMinusRecord Λ h (r + 1) = 0) ∧
          IsPureNegativeChiralRecord Λ h ∧
          IsAntiSelfDualWeylOn Λ h ρ E ∧
          ∀ A B C D : SpinIndex,
            negativeWeylSpinor Λ h E 0 A B C D =
              Spinor.mixedComponent ℂ 0 4 0 (Spinor.onesCount ![A, B, C, D]) V₀) ∧
        (∃ (h : MetricField) (ρ : ℝ) (E : Point → Matrix Index Index ℂ),
          IsMarkedEinsteinGerm Λ h ∧ IsMarkedNormalEinsteinOn Λ h ρ ∧ IsRadialFrameOn h ρ E ∧
          germPlusRecord Λ h 0 = U₀ ∧ germMinusRecord Λ h 0 = V₀ ∧
          (∀ A B C D : SpinIndex,
            positiveWeylSpinor Λ h E 0 A B C D =
              Spinor.mixedComponent ℂ 4 0 (Spinor.onesCount ![A, B, C, D]) 0 U₀) ∧
          (∀ A B C D : SpinIndex,
            negativeWeylSpinor Λ h E 0 A B C D =
              Spinor.mixedComponent ℂ 0 4 0 (Spinor.onesCount ![A, B, C, D]) V₀)) := by
    intro Λ U₀ V₀
    refine ⟨?_, ?_, ?_⟩
    · obtain ⟨h, ρ₀, hEin, hNorm₀, _, hRecP0, hRecM0⟩ :=
        hFacReal (singleOrderPlusList U₀) (fun _ => 0) Λ (singleOrderPlus_factorial U₀) zero_factorialMinus
      obtain ⟨ρ, hρ, hρle, E, hE⟩ := hRadFrame Λ h ρ₀ hNorm₀
      have hNorm := normal_shrink Λ h hNorm₀ hρ hρle
      have hP : IsPurePositiveChiralRecord Λ h := fun r => congrFun hRecM0 r
      have hU0 : germPlusRecord Λ h 0 = U₀ := congrFun hRecP0 0
      refine ⟨h, ρ, E, hEin, hNorm, hE, hU0, fun r => congrFun hRecP0 (r + 1), hP,
        (hClause1a Λ h ρ E hNorm hE).1.mp hP, fun A B C D => ?_⟩
      rw [(orderZero_weyl_readout Λ h ρ E hNorm hE A B C D).1, hU0]
    · obtain ⟨h, ρ₀, hEin, hNorm₀, _, hRecP0, hRecM0⟩ :=
        hFacReal (fun _ => 0) (singleOrderMinusList V₀) Λ zero_factorialPlus (singleOrderMinus_factorial V₀)
      obtain ⟨ρ, hρ, hρle, E, hE⟩ := hRadFrame Λ h ρ₀ hNorm₀
      have hNorm := normal_shrink Λ h hNorm₀ hρ hρle
      have hN : IsPureNegativeChiralRecord Λ h := fun r => congrFun hRecP0 r
      have hV0 : germMinusRecord Λ h 0 = V₀ := congrFun hRecM0 0
      refine ⟨h, ρ, E, hEin, hNorm, hE, hV0, fun r => congrFun hRecM0 (r + 1), hN,
        (hClause1a Λ h ρ E hNorm hE).2.1.mp hN, fun A B C D => ?_⟩
      rw [(orderZero_weyl_readout Λ h ρ E hNorm hE A B C D).2, hV0]
    · obtain ⟨h, ρ₀, hEin, hNorm₀, _, hRecP0, hRecM0⟩ :=
        hFacReal (singleOrderPlusList U₀) (singleOrderMinusList V₀) Λ
          (singleOrderPlus_factorial U₀) (singleOrderMinus_factorial V₀)
      obtain ⟨ρ, hρ, hρle, E, hE⟩ := hRadFrame Λ h ρ₀ hNorm₀
      have hNorm := normal_shrink Λ h hNorm₀ hρ hρle
      have hU0 : germPlusRecord Λ h 0 = U₀ := congrFun hRecP0 0
      have hV0 : germMinusRecord Λ h 0 = V₀ := congrFun hRecM0 0
      refine ⟨h, ρ, E, hEin, hNorm, hE, hU0, hV0, fun A B C D => ?_, fun A B C D => ?_⟩
      · rw [(orderZero_weyl_readout Λ h ρ E hNorm hE A B C D).1, hU0]
      · rw [(orderZero_weyl_readout Λ h ρ E hNorm hE A B C D).2, hV0]
  exact ⟨hClause1a, hClause1b, hClause2a, hClause2b, hClause3a, hClause3b, hClause4⟩

end ProjectiveTwistorEinsteinGerms.Cards

end
