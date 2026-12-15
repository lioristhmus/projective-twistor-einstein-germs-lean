module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_8_3_physical_isometry_hom_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_8_3_spin_transport_and_lift_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_8_3_record_flow_readout_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_a_4_formal_marked_normal_uniqueness
public import ProjectiveTwistorEinsteinGerms.Curvature.ActualMarkedGeodesicChart
public import ProjectiveTwistorEinsteinGerms.Analysis.ActualGeodesicNormality
public import ProjectiveTwistorEinsteinGerms.Analysis.ActualRicciCoordinateNaturality
public import ProjectiveTwistorEinsteinGerms.Analysis.ActualLCTransformation
public import ProjectiveTwistorEinsteinGerms.Curvature.FiniteSpinOriginalSourceProjection
public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination

/-!
# Proof of `T_8_3_physical_isometry_hom_v1` (Section 8.3, Block PA Part 1)
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology BigOperators Matrix

/-! ### Part 0: Matrix, calculus, and Gronwall helpers -/

private def pa_matrixEquiv (M : Matrix Index Index ℂ) (hdet : M.det ≠ 0) :
    Point ≃ₗ[ℂ] Point :=
  LinearEquiv.ofLinearMap (Matrix.toLin' M) (Matrix.toLin' M⁻¹)
    (by
      rw [← Matrix.toLin'_mul, Matrix.mul_nonsing_inv M (isUnit_iff_ne_zero.mpr hdet),
        Matrix.toLin'_one])
    (by
      rw [← Matrix.toLin'_mul, Matrix.nonsing_inv_mul M (isUnit_iff_ne_zero.mpr hdet),
        Matrix.toLin'_one])

private theorem pa_matrixEquiv_frameMatrix (M : Matrix Index Index ℂ) (hdet : M.det ≠ 0) :
    ActualPointMarkedContraction.frameMatrix (pa_matrixEquiv M hdet) = M := by
  change LinearMap.toMatrix' (Matrix.toLin' M) = M
  exact LinearMap.toMatrix'_toLin' M

private theorem pa_matrixEquiv_toCLM (M : Matrix Index Index ℂ) (hdet : M.det ≠ 0) :
    (pa_matrixEquiv M hdet).toContinuousLinearEquiv.toContinuousLinearMap =
      (Matrix.toLin' M).toContinuousLinearMap := by
  apply ContinuousLinearMap.ext; intro v; rfl

private theorem pa_frame_spin_gram_det
    (Λ : ℂ) (h : MetricField) (ρ : ℝ) (E : Point → Matrix Index Index ℂ)
    (hh : IsMarkedNormalEinsteinOn Λ h ρ) (hE : IsRadialFrameOn h ρ E)
    (a : Point) (ha : a ∈ Metric.ball (0 : Point) ρ) (A : FullSpinGroup.Spin) :
    (E a * FullSpinGroup.vectorMatrix A)ᵀ * h a * (E a * FullSpinGroup.vectorMatrix A) = metric ∧
    (E a * FullSpinGroup.vectorMatrix A).det ≠ 0 := by
  have hAgram : (FullSpinGroup.vectorMatrix A)ᵀ * metric * FullSpinGroup.vectorMatrix A = metric := by
    have hg := FiniteSpinOriginalSourceProjection.vectorAction_gram A
    rwa [FiniteSpinOriginalSourceProjection.frameMatrix_vectorAction] at hg
  have hgram : (E a * FullSpinGroup.vectorMatrix A)ᵀ * h a *
      (E a * FullSpinGroup.vectorMatrix A) = metric := by
    calc (E a * FullSpinGroup.vectorMatrix A)ᵀ * h a * (E a * FullSpinGroup.vectorMatrix A)
        = (FullSpinGroup.vectorMatrix A)ᵀ * ((E a)ᵀ * h a * E a) *
            FullSpinGroup.vectorMatrix A := by
          rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
      _ = (FullSpinGroup.vectorMatrix A)ᵀ * metric * FullSpinGroup.vectorMatrix A := by
          rw [(hE.2 a ha).2.1]
      _ = metric := hAgram
  have hdet_metric : metric.det ≠ 0 := by
    have h0 : (0 : Point) ∈ Metric.ball (0 : Point) ρ := Metric.mem_ball_self hh.1
    rw [← hh.2.1]
    exact (hh.2.2 0 h0).2.1
  have hdet : (E a * FullSpinGroup.vectorMatrix A).det ≠ 0 := by
    have hmul := congrArg Matrix.det hgram
    simp only [Matrix.det_mul, Matrix.det_transpose] at hmul
    intro hzero
    rw [Matrix.det_mul] at hzero
    rw [hzero, zero_mul, mul_zero] at hmul
    exact hdet_metric hmul.symm
  exact ⟨hgram, hdet⟩

private def pa_pointBasisCLM (m : Index) : ℂ →L[ℝ] Point :=
  (LinearMap.toContinuousLinearMap
    ({ toFun := fun (c : ℂ) (i : Index) => if i = m then c else 0
       map_add' := fun c₁ c₂ => by
         funext i
         change (if i = m then c₁ + c₂ else 0) =
           (if i = m then c₁ else 0) + (if i = m then c₂ else 0)
         split_ifs <;> simp
       map_smul' := fun r c => by
         funext i
         change (if i = m then r * c else 0) = r * (if i = m then c else 0)
         split_ifs <;> simp } : ℂ →ₗ[ℂ] Point)).restrictScalars ℝ

private theorem pa_hasDerivWithinAt_point {f : ℝ → Point} {d : Point} {s : Set ℝ} {t : ℝ}
    (hf : ∀ m : Index, HasDerivWithinAt (fun u => f u m) (d m) s t) :
    HasDerivWithinAt f d s t := by
  have hsum := HasDerivWithinAt.fun_sum (u := Finset.univ)
    (fun m (_ : m ∈ Finset.univ) =>
      ((pa_pointBasisCLM m).hasFDerivAt (x := f t m)).comp_hasDerivWithinAt t (hf m))
  change HasDerivWithinAt (fun u => ∑ m : Index, pa_pointBasisCLM m (f u m))
    (∑ m : Index, pa_pointBasisCLM m (d m)) s t at hsum
  have hfeq : (fun u => ∑ m : Index, pa_pointBasisCLM m (f u m)) = f := by
    funext u a
    simp only [Finset.sum_apply]
    change (∑ m : Index, if a = m then f u m else 0) = f u a
    rw [Finset.sum_ite_eq Finset.univ a (fun m => f u m)]
    simp
  have hdeq : (∑ m : Index, pa_pointBasisCLM m (d m)) = d := by
    funext a
    simp only [Finset.sum_apply]
    change (∑ m : Index, if a = m then d m else 0) = d a
    rw [Finset.sum_ite_eq Finset.univ a (fun m => d m)]
    simp
  rwa [hfeq, hdeq] at hsum

private def pa_matBasisCLM (a b : Index) : ℂ →L[ℝ] (Index → Index → ℂ) :=
  (LinearMap.toContinuousLinearMap
    ({ toFun := fun (c : ℂ) (i j : Index) => if i = a ∧ j = b then c else 0
       map_add' := fun c₁ c₂ => by
         funext i j
         change (if i = a ∧ j = b then c₁ + c₂ else 0) =
           (if i = a ∧ j = b then c₁ else 0) + (if i = a ∧ j = b then c₂ else 0)
         split_ifs <;> simp
       map_smul' := fun r c => by
         funext i j
         change (if i = a ∧ j = b then r * c else 0) = r * (if i = a ∧ j = b then c else 0)
         split_ifs <;> simp } : ℂ →ₗ[ℂ] (Index → Index → ℂ))).restrictScalars ℝ

private theorem pa_hasDerivWithinAt_mat {f : ℝ → Index → Index → ℂ} {d : Index → Index → ℂ}
    {s : Set ℝ} {t : ℝ}
    (hf : ∀ a b : Index, HasDerivWithinAt (fun u => f u a b) (d a b) s t) :
    HasDerivWithinAt f d s t := by
  have hsum := HasDerivWithinAt.fun_sum (u := Finset.univ)
    (fun a (_ : a ∈ Finset.univ) =>
      HasDerivWithinAt.fun_sum (u := Finset.univ)
        (fun b (_ : b ∈ Finset.univ) =>
          ((pa_matBasisCLM a b).hasFDerivAt (x := f t a b)).comp_hasDerivWithinAt t (hf a b)))
  change HasDerivWithinAt (fun u => ∑ a : Index, ∑ b : Index, pa_matBasisCLM a b (f u a b))
    (∑ a : Index, ∑ b : Index, pa_matBasisCLM a b (d a b)) s t at hsum
  have hfeq : (fun u => ∑ a : Index, ∑ b : Index, pa_matBasisCLM a b (f u a b)) = f := by
    funext u i j
    simp only [Finset.sum_apply]
    change (∑ a : Index, ∑ b : Index, if i = a ∧ j = b then f u a b else 0) = f u i j
    have hinner (a : Index) : (∑ b : Index, if i = a ∧ j = b then f u a b else 0) =
        if i = a then f u a j else 0 := by
      by_cases hia : i = a
      · simp [hia]
      · simp [hia]
    simp_rw [hinner]
    rw [Finset.sum_ite_eq Finset.univ i (fun a => f u a j)]
    simp
  have hdeq : (∑ a : Index, ∑ b : Index, pa_matBasisCLM a b (d a b)) = d := by
    funext i j
    simp only [Finset.sum_apply]
    change (∑ a : Index, ∑ b : Index, if i = a ∧ j = b then d a b else 0) = d i j
    have hinner (a : Index) : (∑ b : Index, if i = a ∧ j = b then d a b else 0) =
        if i = a then d a j else 0 := by
      by_cases hia : i = a
      · simp [hia]
      · simp [hia]
    simp_rw [hinner]
    rw [Finset.sum_ite_eq Finset.univ i (fun a => d a j)]
    simp
  rwa [hfeq, hdeq] at hsum

private theorem pa_continuousWithinAt_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℂ)
    {S : Set ℝ} {t : ℝ} (hf : ∀ i ∈ s, ContinuousWithinAt (f i) S t) :
    ContinuousWithinAt (fun u => ∑ i ∈ s, f i u) S t := by
  classical
  induction s using Finset.induction with
  | empty =>
    simp only [Finset.sum_empty]
    exact continuousWithinAt_const
  | insert a s ha ih =>
    have hfun : (fun u => ∑ i ∈ insert a s, f i u) = fun u => f a u + ∑ i ∈ s, f i u := by
      funext u
      exact Finset.sum_insert ha
    rw [hfun]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private theorem pa_continuousAt_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℂ)
    {t : ℝ} (hf : ∀ i ∈ s, ContinuousAt (f i) t) :
    ContinuousAt (fun u => ∑ i ∈ s, f i u) t := by
  classical
  induction s using Finset.induction with
  | empty =>
    simp only [Finset.sum_empty]
    exact continuousAt_const
  | insert a s ha ih =>
    have hfun : (fun u => ∑ i ∈ insert a s, f i u) = fun u => f a u + ∑ i ∈ s, f i u := by
      funext u
      exact Finset.sum_insert ha
    rw [hfun]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private theorem pa_connection_eq_of_germ_eq (g₁ g₂ : MetricField) (x : Point)
    (hg : g₁ =ᶠ[𝓝 x] g₂) (a b m : Index) :
    connection g₁ (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse g₁) x a b m =
      connection g₂ (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse g₂) x a b m := by
  have hfirst : metricFirst g₁ x = metricFirst g₂ x := by
    funext p q r
    exact ActualCoordinateCalculus.coordPartial_congr
      (hg.mono fun z hz => congrArg (fun M : Matrix Index Index ℂ => M q r) hz) p
  unfold connection ActualMetricCovariantSlotCommutator.ordinaryMetricInverse
  rw [hg.self_of_nhds, hfirst]

private theorem pa_hasDerivWithinAt_scalar_comp (f : Point → ℂ) (c : ℝ → Point)
    (v : Point) (s : Set ℝ) (t : ℝ)
    (hf : AnalyticAt ℂ f (c t)) (hc : HasDerivWithinAt c v s t) :
    HasDerivWithinAt (fun u => f (c u)) (∑ a : Index, coordPartial a f (c t) * v a) s t := by
  have hfd := (hf.differentiableAt.hasFDerivAt.restrictScalars ℝ).comp_hasDerivWithinAt t hc
  apply hfd.congr_deriv
  change fderiv ℂ f (c t) v = ∑ a : Index, coordPartial a f (c t) * v a
  rw [ActualCoordinateCalculus.clm_apply_coordinate_sum]
  apply Finset.sum_congr rfl; intro a _
  rw [ActualSpinTaylor.coordPartial_eq_fderiv f (c t) hf.differentiableAt a]

private theorem pa_hasDerivWithinAt_point_comp (F : Point → Point) (c : ℝ → Point)
    (v : Point) (s : Set ℝ) (t : ℝ)
    (hF : AnalyticAt ℂ F (c t)) (hc : HasDerivWithinAt c v s t) :
    HasDerivWithinAt (fun u => F (c u))
      ((ActualNonlinearMetricPullback.jacobian F (c t)).mulVec v) s t := by
  have hfd := (hF.differentiableAt.hasFDerivAt.restrictScalars ℝ).comp_hasDerivWithinAt t hc
  apply hfd.congr_deriv
  exact (LinearMap.toMatrix'_mulVec (fderiv ℂ F (c t)).toLinearMap v).symm

private theorem pa_linear_mat_ode_zero_on_Icc
    (A : ℝ → Index → Index → ℂ) (D : ℝ → Index → Index → ℂ)
    (hA : ∀ m q, ContinuousOn (fun t => A t m q) (Set.Icc (0 : ℝ) 1))
    (hD : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ m k : Index,
      HasDerivWithinAt (fun s => D s m k)
        (-(∑ q : Index, A t m q * D t q k)) (Set.Icc (0 : ℝ) 1) t)
    (h0 : D 0 = 0) :
    ∀ t ∈ Set.Icc (0 : ℝ) 1, D t = 0 := by
  have hD_vec : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivWithinAt D (fun m k => -(∑ q : Index, A t m q * D t q k)) (Set.Icc (0 : ℝ) 1) t :=
    fun t ht => pa_hasDerivWithinAt_mat (hD t ht)
  have hD_cont : ContinuousOn D (Set.Icc (0 : ℝ) 1) :=
    fun t ht => (hD_vec t ht).continuousWithinAt
  have hA_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ m q : Index, ‖A t m q‖ ≤ C := by
    have hfin (m q : Index) : ∃ B : ℝ, ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖A t m q‖ ≤ B :=
      isCompact_Icc.exists_bound_of_continuousOn (hA m q)
    choose B hB using hfin
    let C : ℝ := max 0 (∑ m : Index, ∑ q : Index, max 0 (B m q))
    refine ⟨C, le_max_left _ _, fun t ht m q => ?_⟩
    have h1 : ‖A t m q‖ ≤ max 0 (B m q) := (hB m q t ht).trans (le_max_right _ _)
    have h2 : max 0 (B m q) ≤ ∑ q' : Index, max 0 (B m q') :=
      Finset.single_le_sum (f := fun q' => max 0 (B m q'))
        (fun q' _ => le_max_left _ _) (Finset.mem_univ q)
    have h3 : (∑ q' : Index, max 0 (B m q')) ≤ ∑ m' : Index, ∑ q' : Index, max 0 (B m' q') :=
      Finset.single_le_sum (f := fun m' => ∑ q' : Index, max 0 (B m' q'))
        (fun m' _ => Finset.sum_nonneg fun q' _ => le_max_left _ _) (Finset.mem_univ m)
    exact (h1.trans (h2.trans h3)).trans (le_max_right _ _)
  obtain ⟨C, hC_nonneg, hC⟩ := hA_bound
  let D' : ℝ → Index → Index → ℂ := fun t m k => -(∑ q : Index, A t m q * D t q k)
  have hD_right : ∀ t ∈ Set.Ico (0 : ℝ) 1, HasDerivWithinAt D (D' t) (Set.Ici t) t := by
    intro t ht
    have hmem : Set.Icc (0 : ℝ) 1 ∈ 𝓝[≥] t := Icc_mem_nhdsGE_of_mem ht
    exact (hD_vec t ⟨ht.1, ht.2.le⟩).mono_of_mem_nhdsWithin hmem
  have hbound : ∀ t ∈ Set.Ico (0 : ℝ) 1, ‖D' t‖ ≤ (4 * C) * ‖D t‖ := by
    intro t ht
    rw [pi_norm_le_iff_of_nonneg (by positivity)]
    intro m
    rw [pi_norm_le_iff_of_nonneg (by positivity)]
    intro k
    change ‖-(∑ q : Index, A t m q * D t q k)‖ ≤ (4 * C) * ‖D t‖
    rw [norm_neg]
    calc ‖∑ q : Index, A t m q * D t q k‖
        ≤ ∑ q : Index, ‖A t m q * D t q k‖ := norm_sum_le _ _
      _ ≤ ∑ _q : Index, C * ‖D t‖ := by
          apply Finset.sum_le_sum; intro q _
          rw [norm_mul]
          have hDq : ‖D t q k‖ ≤ ‖D t‖ :=
            (norm_le_pi_norm (D t q) k).trans (norm_le_pi_norm (D t) q)
          exact mul_le_mul (hC t ⟨ht.1, ht.2.le⟩ m q) hDq (norm_nonneg _) hC_nonneg
      _ = (4 * C) * ‖D t‖ := by
          simp only [Finset.sum_const, Finset.card_univ]
          have hcard : Fintype.card Index = 4 := by decide
          rw [nsmul_eq_mul, hcard]
          ring
  exact eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right hD_cont hD_right h0 hbound

/-! ### Part 1: Physical exponential map existence and uniqueness -/

private theorem pa_exp_map_exists
    (Λ : ℂ) (h : MetricField) (ρ : ℝ) (E : Point → Matrix Index Index ℂ)
    (hh : IsMarkedNormalEinsteinOn Λ h ρ) (hE : IsRadialFrameOn h ρ E)
    (a : Point) (ha : a ∈ Metric.ball (0 : Point) ρ) (A : FullSpinGroup.Spin) :
    ∃ Ξ Ψ : Point → Point,
      IsPhysicalExpMap h ρ E a A Ξ ∧
      AnalyticAt ℂ Ψ a ∧ Ψ a = 0 ∧
      (fun x => Ψ (Ξ x)) =ᶠ[𝓝 (0 : Point)] id ∧
      (fun x => Ξ (Ψ x)) =ᶠ[𝓝 a] id ∧
      (∀ᶠ ξ in 𝓝 (0 : Point), ∀ m : Index,
        (∑ p : Index, ∑ q : Index,
          connection (ActualNonlinearMetricPullback.pullback Ξ h)
            (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse
              (ActualNonlinearMetricPullback.pullback Ξ h)) ξ p q m * ξ p * ξ q) = 0) := by
  obtain ⟨hgram, hdet⟩ := pa_frame_spin_gram_det Λ h ρ E hh hE a ha A
  let M : Matrix Index Index ℂ := E a * FullSpinGroup.vectorMatrix A
  let EM : Point ≃ₗ[ℂ] Point := pa_matrixEquiv M hdet
  let G : Point → MetricField := fun _ => h
  have hG : ∀ p q, AnalyticAt ℂ (fun y : Point × Point => G y.1 y.2 p q) ((0 : Point), a) := by
    intro p q
    exact AnalyticAt.comp (g := fun y : Point => h y p q) (f := Prod.snd) (x := ((0 : Point), a))
      ((hh.2.2 a ha).1 p q) analyticAt_snd
  obtain ⟨X, V, r, hs, Ξ, Ψ, hr, hhs, hhsr, hΞ, hΨ, hΞ0, hΨa, hDΞ, hΞX, hleft, hright,
      hODE, hscale⟩ :=
    ActualMarkedGeodesicChart.exists_same_marked_geodesic_chart G (0 : Point) a hG
      (hh.2.2 a ha).2.1 EM
  have hsym : ∀ᶠ y in 𝓝 a, ∀ p q, h y p q = h y q p := by
    filter_upwards [Metric.isOpen_ball.mem_nhds ha] with y hy
    exact (hh.2.2 y hy).2.2.1
  have hG0 : (ActualMarkedMetricTaylor.frameMatrix EM).transpose * h a *
      ActualMarkedMetricTaylor.frameMatrix EM = metric := by
    change (ActualPointMarkedContraction.frameMatrix EM).transpose * h a *
      ActualPointMarkedContraction.frameMatrix EM = metric
    rw [pa_matrixEquiv_frameMatrix]
    exact hgram
  have hdet_germ : ∀ᶠ ξ in 𝓝 (0 : Point), (ActualNonlinearMetricPullback.pullback Ξ h ξ).det ≠ 0 :=
    ActualNonlinearMetricPullback.pullback_det_germ Ξ hΞ h a EM hΞ0 (hh.2.2 a ha).1 hDΞ hG0
  have hRad := ActualGeodesicNormality.radial_zero_of_same_geodesic G (0 : Point) a r hs hhsr
    EM X V Ξ hΞ hΞ0 (hh.2.2 a ha).1 hsym hdet_germ hΞX
    (fun y hy => (hODE y hy).2.2)
    (fun t ht q v s hL hR => (hscale t ht q v s hL hR).1)
  have hDΞ' : HasFDerivAt Ξ (Matrix.toLin' M).toContinuousLinearMap 0 := by
    rw [← pa_matrixEquiv_toCLM M hdet]
    exact hDΞ
  have hΞ_ball : ∀ᶠ u in 𝓝 (0 : Point), Ξ u ∈ Metric.ball (0 : Point) ρ := by
    have ht := hΞ.continuousAt.tendsto
    rw [hΞ0] at ht
    exact ht.eventually (Metric.isOpen_ball.mem_nhds ha)
  obtain ⟨δ₁, hδ₁, hball₁⟩ := Metric.eventually_nhds_iff.mp hΞ_ball
  let L : Point →L[ℂ] Point := hs⁻¹ • (Matrix.toLin' M).toContinuousLinearMap
  have hL_small : ∀ᶠ v in 𝓝 (0 : Point), ‖L v‖ < r := by
    have ht := L.continuous.continuousAt (x := (0 : Point)) |>.norm.tendsto
    rw [map_zero, norm_zero] at ht
    exact ht.eventually (gt_mem_nhds hr)
  have hhs_lt : ‖hs‖ < r := by simpa only [Metric.mem_ball, dist_zero_right] using hhsr
  have hgeo_ev : ∀ᶠ v in 𝓝 (0 : Point), ∃ γ vel : ℝ → Point,
      IsGeodesicSegment h ρ a (M.mulVec v) γ vel ∧ Ξ v = γ 1 := by
    filter_upwards [Metric.ball_mem_nhds (0 : Point) hδ₁, hL_small] with v hv1 hvL
    have hv1' : ‖v‖ < δ₁ := by simpa only [Metric.mem_ball, dist_zero_right] using hv1
    let w₀ : Point := hs⁻¹ • EM v
    have hw₀_eq : w₀ = L v := rfl
    have hw₀_lt : ‖w₀‖ < r := by rw [hw₀_eq]; exact hvL
    let γ : ℝ → Point := fun t => X (((0 : Point), w₀), (t : ℂ) * hs)
    let vel : ℝ → Point := fun t => hs • V (((0 : Point), w₀), (t : ℂ) * hs)
    have hmem_ball (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
        (((0 : Point), w₀), (t : ℂ) * hs) ∈ Metric.ball (((0 : Point), (0 : Point)), (0 : ℂ)) r := by
      rw [Metric.mem_ball, dist_eq_norm]
      change max (max ‖(0 : Point) - 0‖ ‖w₀ - 0‖) ‖(t : ℂ) * hs - 0‖ < r
      rw [sub_self, norm_zero, sub_zero, sub_zero]
      have hth : ‖(t : ℂ) * hs‖ < r := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1]
        exact (mul_le_of_le_one_left (norm_nonneg hs) ht.2).trans_lt hhs_lt
      exact max_lt (max_lt hr hw₀_lt) hth
    have hmem_scaled (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
        (((0 : Point), (t : ℂ) • w₀), hs) ∈ Metric.ball (((0 : Point), (0 : Point)), (0 : ℂ)) r := by
      rw [Metric.mem_ball, dist_eq_norm]
      change max (max ‖(0 : Point) - 0‖ ‖(t : ℂ) • w₀ - 0‖) ‖hs - 0‖ < r
      rw [sub_self, norm_zero, sub_zero, sub_zero]
      have htw : ‖(t : ℂ) • w₀‖ < r := by
        rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1]
        exact (mul_le_of_le_one_left (norm_nonneg w₀) ht.2).trans_lt hw₀_lt
      exact max_lt (max_lt hr htw) hhs_lt
    have hγ_eq_Ξ (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : γ t = Ξ ((t : ℂ) • v) := by
      have ht1 : ‖(t : ℂ)‖ ≤ 1 := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1]
        exact ht.2
      have hsc := (hscale (t : ℂ) ht1 (0 : Point) w₀ hs (hmem_scaled t ht) (hmem_ball t ht)).1
      rw [hΞX ((t : ℂ) • v)]
      have hsm : hs⁻¹ • EM ((t : ℂ) • v) = (t : ℂ) • w₀ := by
        dsimp only [w₀]
        rw [map_smul, smul_comm]
      rw [hsm]
      exact hsc.symm
    refine ⟨γ, vel, ⟨?_, ?_, ?_⟩, ?_⟩
    · have h0 := (hODE _ (hmem_ball 0 ⟨le_rfl, zero_le_one⟩)).1
      change X (((0 : Point), w₀), ((0 : ℝ) : ℂ) * hs) = a
      rw [Complex.ofReal_zero, zero_mul]
      exact h0
    · have h0 := (hODE _ (hmem_ball 0 ⟨le_rfl, zero_le_one⟩)).2.1
      change hs • V (((0 : Point), w₀), ((0 : ℝ) : ℂ) * hs) = M.mulVec v
      rw [Complex.ofReal_zero, zero_mul, h0]
      change hs • (hs⁻¹ • M.mulVec v) = M.mulVec v
      rw [smul_smul, mul_inv_cancel₀ hhs, one_smul]
    · intro t ht
      have htv : dist ((t : ℂ) • v) 0 < δ₁ := by
        rw [dist_zero_right, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1]
        exact (mul_le_of_le_one_left (norm_nonneg v) ht.2).trans_lt hv1'
      have hγ_mem : γ t ∈ Metric.ball (0 : Point) ρ := by
        rw [hγ_eq_Ξ t ht]
        exact hball₁ htv
      have hlin : HasDerivAt (fun s : ℝ => (s : ℂ) * hs) hs t := by
        have h1 := (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const hs
        simp only [Complex.ofRealCLM_apply, Complex.ofReal_one, one_mul] at h1
        exact h1
      have hdt := (hODE _ (hmem_ball t ht)).2.2
      refine ⟨hγ_mem, ?_, ?_⟩
      · exact (hdt.1.scomp t hlin).hasDerivWithinAt
      · have hd := (hdt.2.scomp t hlin).const_smul hs
        apply hd.hasDerivWithinAt.congr_deriv
        funext m
        change hs * (hs * (-(∑ p : Index, ∑ q : Index,
          connection h (GenericAnalyticGeodesic.inverseField G 0) (γ t) p q m *
            V (((0 : Point), w₀), (t : ℂ) * hs) p *
            V (((0 : Point), w₀), (t : ℂ) * hs) q))) =
          -(∑ p : Index, ∑ q : Index,
            connection h (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse h) (γ t) p q m *
              (hs * V (((0 : Point), w₀), (t : ℂ) * hs) p) *
              (hs * V (((0 : Point), w₀), (t : ℂ) * hs) q))
        have hinv : GenericAnalyticGeodesic.inverseField G 0 =
            ActualMetricCovariantSlotCommutator.ordinaryMetricInverse h := rfl
        rw [hinv]
        simp only [mul_neg, Finset.mul_sum]
        congr 1
        apply Finset.sum_congr rfl; intro p _
        apply Finset.sum_congr rfl; intro q _
        ring
    · change Ξ v = X (((0 : Point), w₀), ((1 : ℝ) : ℂ) * hs)
      rw [Complex.ofReal_one, one_mul, hΞX v]
  exact ⟨Ξ, Ψ, ⟨hΞ, hΞ0, hDΞ', hgeo_ev⟩, hΨ, hΨa, hleft, hright, hRad⟩

private theorem pa_exp_map_unique (hSP1 : T_8_3_spin_transport_and_lift_v1)
    (Λ : ℂ) (h : MetricField) (ρ : ℝ) (E : Point → Matrix Index Index ℂ)
    (hh : IsMarkedNormalEinsteinOn Λ h ρ)
    (a : Point) (A : FullSpinGroup.Spin) (Ξ₁ Ξ₂ : Point → Point)
    (h₁ : IsPhysicalExpMap h ρ E a A Ξ₁) (h₂ : IsPhysicalExpMap h ρ E a A Ξ₂) :
    Ξ₁ =ᶠ[𝓝 (0 : Point)] Ξ₂ := by
  filter_upwards [h₁.2.2.2, h₂.2.2.2] with v hv₁ hv₂
  rcases hv₁ with ⟨γ₁, vel₁, hgeo₁, hΞ₁v⟩
  rcases hv₂ with ⟨γ₂, vel₂, hgeo₂, hΞ₂v⟩
  have huniq := hSP1.2.2.2.1 Λ h ρ a ((E a * FullSpinGroup.vectorMatrix A).mulVec v)
    γ₁ vel₁ γ₂ vel₂ hh hgeo₁ hgeo₂ 1 ⟨zero_le_one, le_rfl⟩
  rw [hΞ₁v, hΞ₂v, huniq.1]

/-! ### Part 2: Local isometry naturality on geodesics and parallel frames -/

private theorem pa_isometry_geodesic_pushforward
    (Λ : ℂ) (g h : MetricField) (ρg ρh : ℝ) (F : Point → Point)
    (hg : IsMarkedNormalEinsteinOn Λ g ρg) (hh : IsMarkedNormalEinsteinOn Λ h ρh)
    (c vel : ℝ → Point) (hgeo : IsGeodesicSegment g ρg (c 0) (vel 0) c vel)
    (hF : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      AnalyticAt ℂ F (c t) ∧
      F (c t) ∈ Metric.ball (0 : Point) ρh ∧
      ActualNonlinearMetricPullback.pullback F h =ᶠ[𝓝 (c t)] g) :
    IsGeodesicSegment h ρh (F (c 0))
      ((ActualNonlinearMetricPullback.jacobian F (c 0)).mulVec (vel 0))
      (fun t => F (c t))
      (fun t => (ActualNonlinearMetricPullback.jacobian F (c t)).mulVec (vel t)) := by
  refine ⟨rfl, rfl, fun t ht => ?_⟩
  rcases hgeo.2.2 t ht with ⟨hc_mem, hc_d, hvel_d⟩
  rcases hF t ht with ⟨hF_an, hFc_mem, hpull⟩
  have hγ_d := pa_hasDerivWithinAt_point_comp F c (vel t) (Set.Icc (0 : ℝ) 1) t hF_an hc_d
  refine ⟨hFc_mem, hγ_d, ?_⟩
  apply pa_hasDerivWithinAt_point
  intro m
  have hcoord (b : Index) : HasDerivWithinAt
      (fun u => ActualNonlinearMetricPullback.jacobian F (c u) m b * vel u b)
      ((∑ a : Index, coordPartial a (fun y => ActualNonlinearMetricPullback.jacobian F y m b) (c t) *
          vel t a) * vel t b +
        ActualNonlinearMetricPullback.jacobian F (c t) m b *
          (-(∑ a : Index, ∑ r : Index,
            connection g (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse g) (c t) a r b *
              vel t a * vel t r)))
      (Set.Icc (0 : ℝ) 1) t := by
    have hj_d := pa_hasDerivWithinAt_scalar_comp
      (fun y => ActualNonlinearMetricPullback.jacobian F y m b) c (vel t) (Set.Icc (0 : ℝ) 1) t
      (ActualCoordinateCalculus.jacobian_analytic_at F (c t) hF_an m b) hc_d
    have hv_d := (((ContinuousLinearMap.proj b : Point →L[ℂ] ℂ).restrictScalars ℝ).hasFDerivAt
      (x := vel t)).comp_hasDerivWithinAt t hvel_d
    exact hj_d.fun_mul hv_d
  have hsum := HasDerivWithinAt.fun_sum (u := Finset.univ) (fun b _ => hcoord b)
  apply hsum.congr_deriv
  have hsym : ∀ᶠ y in 𝓝 (F (c t)), ∀ p q, h y p q = h y q p := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hFc_mem] with y hy
    exact (hh.2.2 y hy).2.2.1
  have hdet_pull : (ActualNonlinearMetricPullback.pullback F h (c t)).det ≠ 0 := by
    rw [hpull.self_of_nhds]
    exact (hg.2.2 (c t) hc_mem).2.1
  have hLC (a b : Index) :
      coordPartial a (fun y => ActualNonlinearMetricPullback.jacobian F y m b) (c t) -
        ∑ r : Index, ActualNonlinearMetricPullback.jacobian F (c t) m r *
          connection g (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse g) (c t) a b r =
      -(∑ r : Index, ∑ q : Index,
        connection h (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse h) (F (c t)) q r m *
          ActualNonlinearMetricPullback.jacobian F (c t) q a *
          ActualNonlinearMetricPullback.jacobian F (c t) r b) := by
    have hform := ActualLCTransformation.LC_coordinate_formula F h (c t) hF_an
      (hh.2.2 (F (c t)) hFc_mem).1 hsym hdet_pull a m b
    have hceq (r : Index) :
        connection (ActualNonlinearMetricPullback.pullback F h)
            (fun y => (ActualNonlinearMetricPullback.pullback F h y)⁻¹) (c t) a b r =
          connection g (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse g) (c t) a b r :=
      pa_connection_eq_of_germ_eq (ActualNonlinearMetricPullback.pullback F h) g (c t) hpull a b r
    simp_rw [hceq] at hform
    linear_combination -hform
  have hre : (∑ b : Index,
        ((∑ a : Index, coordPartial a (fun y => ActualNonlinearMetricPullback.jacobian F y m b)
            (c t) * vel t a) * vel t b +
          ActualNonlinearMetricPullback.jacobian F (c t) m b *
            (-(∑ a : Index, ∑ r : Index,
              connection g (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse g)
                (c t) a r b * vel t a * vel t r)))) =
      ∑ a : Index, ∑ b : Index,
        (coordPartial a (fun y => ActualNonlinearMetricPullback.jacobian F y m b) (c t) -
          ∑ r : Index, ActualNonlinearMetricPullback.jacobian F (c t) m r *
            connection g (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse g)
              (c t) a b r) * vel t a * vel t b := by
    rw [Finset.sum_add_distrib]
    have h1 : (∑ b : Index, (∑ a : Index,
          coordPartial a (fun y => ActualNonlinearMetricPullback.jacobian F y m b) (c t) *
            vel t a) * vel t b) =
        ∑ a : Index, ∑ b : Index,
          coordPartial a (fun y => ActualNonlinearMetricPullback.jacobian F y m b) (c t) *
            vel t a * vel t b := by
      simp_rw [Finset.sum_mul]
      exact Finset.sum_comm
    have h2 : (∑ r : Index, ActualNonlinearMetricPullback.jacobian F (c t) m r *
          (-(∑ a : Index, ∑ b : Index,
            connection g (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse g)
              (c t) a b r * vel t a * vel t b))) =
        -(∑ a : Index, ∑ b : Index,
          (∑ r : Index, ActualNonlinearMetricPullback.jacobian F (c t) m r *
            connection g (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse g)
              (c t) a b r) * vel t a * vel t b) := by
      simp_rw [mul_neg, Finset.sum_neg_distrib, Finset.mul_sum]
      congr 1
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro a _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro b _
      simp_rw [Finset.sum_mul]
      apply Finset.sum_congr rfl; intro r _
      ring
    rw [h1, h2, ← sub_eq_add_neg, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro a _
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro b _
    ring
  rw [hre]
  simp_rw [hLC]
  simp only [neg_mul, Finset.sum_neg_distrib]
  congr 1
  calc ∑ a : Index, ∑ b : Index,
        (∑ r : Index, ∑ q : Index,
          connection h (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse h)
            (F (c t)) q r m *
            ActualNonlinearMetricPullback.jacobian F (c t) q a *
            ActualNonlinearMetricPullback.jacobian F (c t) r b) * vel t a * vel t b
      = ∑ a : Index, ∑ b : Index, ∑ q : Index, ∑ r : Index,
          connection h (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse h)
            (F (c t)) q r m *
            (ActualNonlinearMetricPullback.jacobian F (c t) q a * vel t a) *
            (ActualNonlinearMetricPullback.jacobian F (c t) r b * vel t b) := by
        apply Finset.sum_congr rfl; intro a _
        apply Finset.sum_congr rfl; intro b _
        simp_rw [Finset.sum_mul]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro q _
        apply Finset.sum_congr rfl; intro r _
        ring
    _ = ∑ q : Index, ∑ r : Index, ∑ a : Index, ∑ b : Index,
          connection h (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse h)
            (F (c t)) q r m *
            (ActualNonlinearMetricPullback.jacobian F (c t) q a * vel t a) *
            (ActualNonlinearMetricPullback.jacobian F (c t) r b * vel t b) := by
        calc ∑ a : Index, ∑ b : Index, ∑ q : Index, ∑ r : Index,
              connection h (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse h)
                (F (c t)) q r m *
                (ActualNonlinearMetricPullback.jacobian F (c t) q a * vel t a) *
                (ActualNonlinearMetricPullback.jacobian F (c t) r b * vel t b)
            = ∑ a : Index, ∑ q : Index, ∑ b : Index, ∑ r : Index,
                connection h (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse h)
                  (F (c t)) q r m *
                  (ActualNonlinearMetricPullback.jacobian F (c t) q a * vel t a) *
                  (ActualNonlinearMetricPullback.jacobian F (c t) r b * vel t b) := by
              apply Finset.sum_congr rfl; intro a _; exact Finset.sum_comm
          _ = ∑ q : Index, ∑ a : Index, ∑ b : Index, ∑ r : Index,
                connection h (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse h)
                  (F (c t)) q r m *
                  (ActualNonlinearMetricPullback.jacobian F (c t) q a * vel t a) *
                  (ActualNonlinearMetricPullback.jacobian F (c t) r b * vel t b) :=
              Finset.sum_comm
          _ = ∑ q : Index, ∑ a : Index, ∑ r : Index, ∑ b : Index,
                connection h (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse h)
                  (F (c t)) q r m *
                  (ActualNonlinearMetricPullback.jacobian F (c t) q a * vel t a) *
                  (ActualNonlinearMetricPullback.jacobian F (c t) r b * vel t b) := by
              apply Finset.sum_congr rfl; intro q _
              apply Finset.sum_congr rfl; intro a _
              exact Finset.sum_comm
          _ = ∑ q : Index, ∑ r : Index, ∑ a : Index, ∑ b : Index,
                connection h (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse h)
                  (F (c t)) q r m *
                  (ActualNonlinearMetricPullback.jacobian F (c t) q a * vel t a) *
                  (ActualNonlinearMetricPullback.jacobian F (c t) r b * vel t b) := by
              apply Finset.sum_congr rfl; intro q _; exact Finset.sum_comm
    _ = ∑ q : Index, ∑ r : Index,
          connection h (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse h)
            (F (c t)) q r m *
            (∑ a : Index, ActualNonlinearMetricPullback.jacobian F (c t) q a * vel t a) *
            (∑ b : Index, ActualNonlinearMetricPullback.jacobian F (c t) r b * vel t b) := by
        apply Finset.sum_congr rfl; intro q _
        apply Finset.sum_congr rfl; intro r _
        have hfac (a : Index) :
            (∑ b : Index,
              connection h (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse h)
                (F (c t)) q r m *
                (ActualNonlinearMetricPullback.jacobian F (c t) q a * vel t a) *
                (ActualNonlinearMetricPullback.jacobian F (c t) r b * vel t b)) =
            (connection h (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse h)
              (F (c t)) q r m *
              (ActualNonlinearMetricPullback.jacobian F (c t) q a * vel t a)) *
            (∑ b : Index, ActualNonlinearMetricPullback.jacobian F (c t) r b * vel t b) :=
          (Finset.mul_sum _ _ _).symm
        simp_rw [hfac]
        rw [← Finset.sum_mul, ← Finset.mul_sum]
    _ = ∑ q : Index, ∑ r : Index,
          connection h (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse h)
            (F (c t)) q r m *
            ((ActualNonlinearMetricPullback.jacobian F (c t)).mulVec (vel t) q) *
            ((ActualNonlinearMetricPullback.jacobian F (c t)).mulVec (vel t) r) := rfl

private theorem pa_isometry_parallel_frame_pushforward
    (hSP1 : T_8_3_spin_transport_and_lift_v1)
    (Λ : ℂ) (g h : MetricField) (ρg ρh : ℝ) (Eh : Point → Matrix Index Index ℂ)
    (F : Point → Point) (c vel : ℝ → Point) (Mg : ℝ → Matrix Index Index ℂ)
    (S : ℝ → FullSpinGroup.Spin) (A₀ : FullSpinGroup.Spin)
    (hg : IsMarkedNormalEinsteinOn Λ g ρg) (hh : IsMarkedNormalEinsteinOn Λ h ρh)
    (hEh : IsRadialFrameOn h ρh Eh)
    (hF : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      c t ∈ Metric.ball (0 : Point) ρg ∧
      HasDerivWithinAt c (vel t) (Set.Icc (0 : ℝ) 1) t ∧
      AnalyticAt ℂ F (c t) ∧
      F (c t) ∈ Metric.ball (0 : Point) ρh ∧
      ActualNonlinearMetricPullback.pullback F h =ᶠ[𝓝 (c t)] g)
    (hvel_cont : ContinuousOn vel (Set.Icc (0 : ℝ) 1))
    (hMg : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ m k : Index,
      HasDerivWithinAt (fun s => Mg s m k)
        (-(∑ p : Index, ∑ q : Index,
          connection g (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse g)
            (c t) p q m * vel t p * Mg t q k))
        (Set.Icc (0 : ℝ) 1) t)
    (hS : IsSpinTransportAlong h Eh (fun t => F (c t))
      (fun t => (ActualNonlinearMetricPullback.jacobian F (c t)).mulVec (vel t)) S)
    (h0 : ActualNonlinearMetricPullback.jacobian F (c 0) * Mg 0 =
      Eh (F (c 0)) * FullSpinGroup.vectorMatrix A₀) :
    ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ActualNonlinearMetricPullback.jacobian F (c t) * Mg t =
        Eh (F (c t)) * FullSpinGroup.vectorMatrix (S t * A₀) := by
  let γ : ℝ → Point := fun t => F (c t)
  let w : ℝ → Point := fun t => (ActualNonlinearMetricPullback.jacobian F (c t)).mulVec (vel t)
  let M₁ : ℝ → Matrix Index Index ℂ := fun t => ActualNonlinearMetricPullback.jacobian F (c t) * Mg t
  let M₂ : ℝ → Matrix Index Index ℂ := fun t => Eh (γ t) * FullSpinGroup.vectorMatrix (S t * A₀)
  have hc_cont : ContinuousOn c (Set.Icc (0 : ℝ) 1) :=
    fun t ht => (hF t ht).2.1.continuousWithinAt
  have hw_cont : ContinuousOn w (Set.Icc (0 : ℝ) 1) := by
    intro t ht
    apply continuousWithinAt_pi.mpr; intro m
    change ContinuousWithinAt (fun u => ∑ b : Index,
      ActualNonlinearMetricPullback.jacobian F (c u) m b * vel u b) (Set.Icc (0 : ℝ) 1) t
    have hterm (b : Index) : ContinuousWithinAt
        (fun u => ActualNonlinearMetricPullback.jacobian F (c u) m b * vel u b)
        (Set.Icc (0 : ℝ) 1) t := by
      have hj := ContinuousAt.comp_continuousWithinAt
        (g := fun y => ActualNonlinearMetricPullback.jacobian F y m b) (f := c) (x := t)
        (ActualCoordinateCalculus.jacobian_analytic_at F (c t) (hF t ht).2.2.1 m b).continuousAt
        (hc_cont t ht)
      have hv := (continuousWithinAt_pi.mp (hvel_cont t ht)) b
      exact hj.mul hv
    exact pa_continuousWithinAt_sum Finset.univ _ (fun b _ => hterm b)
  have hM₁_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ m k : Index,
      HasDerivWithinAt (fun u => M₁ u m k)
        (-(∑ q : Index, ∑ r : Index,
          connection h (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse h)
            (γ t) q r m * w t q * M₁ t r k))
        (Set.Icc (0 : ℝ) 1) t := by
    intro t ht m k
    rcases hF t ht with ⟨hc_mem, hc_d, hF_an, hFc_mem, hpull⟩
    have hcoord (b : Index) : HasDerivWithinAt
        (fun u => ActualNonlinearMetricPullback.jacobian F (c u) m b * Mg u b k)
        ((∑ a : Index, coordPartial a (fun y => ActualNonlinearMetricPullback.jacobian F y m b)
            (c t) * vel t a) * Mg t b k +
          ActualNonlinearMetricPullback.jacobian F (c t) m b *
            (-(∑ a : Index, ∑ r : Index,
              connection g (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse g)
                (c t) a r b * vel t a * Mg t r k)))
        (Set.Icc (0 : ℝ) 1) t := by
      have hj_d := pa_hasDerivWithinAt_scalar_comp
        (fun y => ActualNonlinearMetricPullback.jacobian F y m b) c (vel t) (Set.Icc (0 : ℝ) 1) t
        (ActualCoordinateCalculus.jacobian_analytic_at F (c t) hF_an m b) hc_d
      exact hj_d.fun_mul (hMg t ht b k)
    have hsum := HasDerivWithinAt.fun_sum (u := Finset.univ) (fun b _ => hcoord b)
    apply hsum.congr_deriv
    have hsym : ∀ᶠ y in 𝓝 (γ t), ∀ p q, h y p q = h y q p := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hFc_mem] with y hy
      exact (hh.2.2 y hy).2.2.1
    have hdet_pull : (ActualNonlinearMetricPullback.pullback F h (c t)).det ≠ 0 := by
      rw [hpull.self_of_nhds]
      exact (hg.2.2 (c t) hc_mem).2.1
    have hLC (a b : Index) :
        coordPartial a (fun y => ActualNonlinearMetricPullback.jacobian F y m b) (c t) -
          ∑ r : Index, ActualNonlinearMetricPullback.jacobian F (c t) m r *
            connection g (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse g)
              (c t) a b r =
        -(∑ r : Index, ∑ q : Index,
          connection h (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse h)
            (γ t) q r m *
            ActualNonlinearMetricPullback.jacobian F (c t) q a *
            ActualNonlinearMetricPullback.jacobian F (c t) r b) := by
      have hform := ActualLCTransformation.LC_coordinate_formula F h (c t) hF_an
        (hh.2.2 (γ t) hFc_mem).1 hsym hdet_pull a m b
      have hceq (r : Index) :
          connection (ActualNonlinearMetricPullback.pullback F h)
              (fun y => (ActualNonlinearMetricPullback.pullback F h y)⁻¹) (c t) a b r =
            connection g (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse g) (c t) a b r :=
        pa_connection_eq_of_germ_eq (ActualNonlinearMetricPullback.pullback F h) g (c t) hpull a b r
      simp_rw [hceq] at hform
      linear_combination -hform
    have hre : (∑ b : Index,
          ((∑ a : Index, coordPartial a (fun y => ActualNonlinearMetricPullback.jacobian F y m b)
              (c t) * vel t a) * Mg t b k +
            ActualNonlinearMetricPullback.jacobian F (c t) m b *
              (-(∑ a : Index, ∑ r : Index,
                connection g (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse g)
                  (c t) a r b * vel t a * Mg t r k)))) =
        ∑ a : Index, ∑ b : Index,
          (coordPartial a (fun y => ActualNonlinearMetricPullback.jacobian F y m b) (c t) -
            ∑ r : Index, ActualNonlinearMetricPullback.jacobian F (c t) m r *
              connection g (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse g)
                (c t) a b r) * vel t a * Mg t b k := by
      rw [Finset.sum_add_distrib]
      have h1 : (∑ b : Index, (∑ a : Index,
            coordPartial a (fun y => ActualNonlinearMetricPullback.jacobian F y m b) (c t) *
              vel t a) * Mg t b k) =
          ∑ a : Index, ∑ b : Index,
            coordPartial a (fun y => ActualNonlinearMetricPullback.jacobian F y m b) (c t) *
              vel t a * Mg t b k := by
        simp_rw [Finset.sum_mul]
        exact Finset.sum_comm
      have h2 : (∑ r : Index, ActualNonlinearMetricPullback.jacobian F (c t) m r *
            (-(∑ a : Index, ∑ b : Index,
              connection g (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse g)
                (c t) a b r * vel t a * Mg t b k))) =
          -(∑ a : Index, ∑ b : Index,
            (∑ r : Index, ActualNonlinearMetricPullback.jacobian F (c t) m r *
              connection g (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse g)
                (c t) a b r) * vel t a * Mg t b k) := by
        simp_rw [mul_neg, Finset.sum_neg_distrib, Finset.mul_sum]
        congr 1
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro a _
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro b _
        simp_rw [Finset.sum_mul]
        apply Finset.sum_congr rfl; intro r _
        ring
      rw [h1, h2, ← sub_eq_add_neg, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro a _
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro b _
      ring
    rw [hre]
    simp_rw [hLC]
    simp only [neg_mul, Finset.sum_neg_distrib]
    congr 1
    calc ∑ a : Index, ∑ b : Index,
          (∑ r : Index, ∑ q : Index,
            connection h (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse h)
              (γ t) q r m *
              ActualNonlinearMetricPullback.jacobian F (c t) q a *
              ActualNonlinearMetricPullback.jacobian F (c t) r b) * vel t a * Mg t b k
        = ∑ a : Index, ∑ b : Index, ∑ q : Index, ∑ r : Index,
            connection h (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse h)
              (γ t) q r m *
              (ActualNonlinearMetricPullback.jacobian F (c t) q a * vel t a) *
              (ActualNonlinearMetricPullback.jacobian F (c t) r b * Mg t b k) := by
          apply Finset.sum_congr rfl; intro a _
          apply Finset.sum_congr rfl; intro b _
          simp_rw [Finset.sum_mul]
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro q _
          apply Finset.sum_congr rfl; intro r _
          ring
      _ = ∑ q : Index, ∑ r : Index, ∑ a : Index, ∑ b : Index,
            connection h (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse h)
              (γ t) q r m *
              (ActualNonlinearMetricPullback.jacobian F (c t) q a * vel t a) *
              (ActualNonlinearMetricPullback.jacobian F (c t) r b * Mg t b k) := by
          calc ∑ a : Index, ∑ b : Index, ∑ q : Index, ∑ r : Index,
                connection h (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse h)
                  (γ t) q r m *
                  (ActualNonlinearMetricPullback.jacobian F (c t) q a * vel t a) *
                  (ActualNonlinearMetricPullback.jacobian F (c t) r b * Mg t b k)
              = ∑ a : Index, ∑ q : Index, ∑ b : Index, ∑ r : Index,
                  connection h (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse h)
                    (γ t) q r m *
                    (ActualNonlinearMetricPullback.jacobian F (c t) q a * vel t a) *
                    (ActualNonlinearMetricPullback.jacobian F (c t) r b * Mg t b k) := by
                apply Finset.sum_congr rfl; intro a _; exact Finset.sum_comm
            _ = ∑ q : Index, ∑ a : Index, ∑ b : Index, ∑ r : Index,
                  connection h (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse h)
                    (γ t) q r m *
                    (ActualNonlinearMetricPullback.jacobian F (c t) q a * vel t a) *
                    (ActualNonlinearMetricPullback.jacobian F (c t) r b * Mg t b k) :=
                Finset.sum_comm
            _ = ∑ q : Index, ∑ a : Index, ∑ r : Index, ∑ b : Index,
                  connection h (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse h)
                    (γ t) q r m *
                    (ActualNonlinearMetricPullback.jacobian F (c t) q a * vel t a) *
                    (ActualNonlinearMetricPullback.jacobian F (c t) r b * Mg t b k) := by
                apply Finset.sum_congr rfl; intro q _
                apply Finset.sum_congr rfl; intro a _
                exact Finset.sum_comm
            _ = ∑ q : Index, ∑ r : Index, ∑ a : Index, ∑ b : Index,
                  connection h (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse h)
                    (γ t) q r m *
                    (ActualNonlinearMetricPullback.jacobian F (c t) q a * vel t a) *
                    (ActualNonlinearMetricPullback.jacobian F (c t) r b * Mg t b k) := by
                apply Finset.sum_congr rfl; intro q _; exact Finset.sum_comm
      _ = ∑ q : Index, ∑ r : Index,
            connection h (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse h)
              (γ t) q r m *
              (∑ a : Index, ActualNonlinearMetricPullback.jacobian F (c t) q a * vel t a) *
              (∑ b : Index, ActualNonlinearMetricPullback.jacobian F (c t) r b * Mg t b k) := by
          apply Finset.sum_congr rfl; intro q _
          apply Finset.sum_congr rfl; intro r _
          have hfac (a : Index) :
              (∑ b : Index,
                connection h (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse h)
                  (γ t) q r m *
                  (ActualNonlinearMetricPullback.jacobian F (c t) q a * vel t a) *
                  (ActualNonlinearMetricPullback.jacobian F (c t) r b * Mg t b k)) =
              (connection h (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse h)
                (γ t) q r m *
                (ActualNonlinearMetricPullback.jacobian F (c t) q a * vel t a)) *
              (∑ b : Index, ActualNonlinearMetricPullback.jacobian F (c t) r b * Mg t b k) :=
            (Finset.mul_sum _ _ _).symm
          simp_rw [hfac]
          rw [← Finset.sum_mul, ← Finset.mul_sum]
      _ = ∑ q : Index, ∑ r : Index,
            connection h (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse h)
              (γ t) q r m * w t q * M₁ t r k := rfl
  have hM₂_vec := (hSP1.2.2.1 Λ h ρh Eh γ w hh hEh
    (fun t ht => (hF t ht).2.2.2.1) hw_cont).1 S hS
  have hM₂_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ m k : Index,
      HasDerivWithinAt (fun u => M₂ u m k)
        (-(∑ q : Index, ∑ r : Index,
          connection h (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse h)
            (γ t) q r m * w t q * M₂ t r k))
        (Set.Icc (0 : ℝ) 1) t := by
    intro t ht m k
    have hfun : (fun u => M₂ u m k) =
        fun u => ∑ l : Index, (Eh (γ u) * FullSpinGroup.vectorMatrix (S u)) m l *
          FullSpinGroup.vectorMatrix A₀ l k := by
      funext u
      change (Eh (γ u) * FullSpinGroup.vectorMatrix (S u * A₀)) m k = _
      rw [FullSpinGroup.vectorMatrix_mul, ← Matrix.mul_assoc, Matrix.mul_apply]
    rw [hfun]
    have hsum := HasDerivWithinAt.fun_sum (u := Finset.univ) (fun l _ =>
      (hM₂_vec.2 t ht m l).mul_const (FullSpinGroup.vectorMatrix A₀ l k))
    apply hsum.congr_deriv
    simp_rw [neg_mul, Finset.sum_neg_distrib]
    congr 1
    calc ∑ l : Index, (∑ q : Index, ∑ r : Index,
            connection h (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse h)
              (γ t) q r m * w t q * (Eh (γ t) * FullSpinGroup.vectorMatrix (S t)) r l) *
            FullSpinGroup.vectorMatrix A₀ l k
        = ∑ q : Index, ∑ r : Index,
            connection h (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse h)
              (γ t) q r m * w t q *
              (∑ l : Index, (Eh (γ t) * FullSpinGroup.vectorMatrix (S t)) r l *
                FullSpinGroup.vectorMatrix A₀ l k) := by
          simp_rw [Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro q _
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro r _
          apply Finset.sum_congr rfl; intro l _
          ring
      _ = ∑ q : Index, ∑ r : Index,
            connection h (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse h)
              (γ t) q r m * w t q * M₂ t r k := by
          apply Finset.sum_congr rfl; intro q _
          apply Finset.sum_congr rfl; intro r _
          congr 1
          change _ = (Eh (γ t) * FullSpinGroup.vectorMatrix (S t * A₀)) r k
          rw [FullSpinGroup.vectorMatrix_mul, ← Matrix.mul_assoc, Matrix.mul_apply]
  let A_ode : ℝ → Index → Index → ℂ := fun t m r =>
    ∑ q : Index, connection h (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse h)
      (γ t) q r m * w t q
  let D_ode : ℝ → Index → Index → ℂ := fun t m k => M₁ t m k - M₂ t m k
  have hA_cont : ∀ m r : Index, ContinuousOn (fun t => A_ode t m r) (Set.Icc (0 : ℝ) 1) := by
    intro m r t ht
    have hγ_cont : ContinuousWithinAt γ (Set.Icc (0 : ℝ) 1) t :=
      ContinuousAt.comp_continuousWithinAt (g := F) (f := c) (x := t)
        (hF t ht).2.2.1.continuousAt (hc_cont t ht)
    have hterm (q : Index) : ContinuousWithinAt
        (fun u => connection h (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse h)
          (γ u) q r m * w u q) (Set.Icc (0 : ℝ) 1) t := by
      have hconn_an := ActualMetricCovariantSlotCommutator.analyticAt_connection h (γ t)
        (hh.2.2 (γ t) (hF t ht).2.2.2.1).1 (hh.2.2 (γ t) (hF t ht).2.2.2.1).2.1 q r m
      have hcc := ContinuousAt.comp_continuousWithinAt
        (g := fun y => connection h (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse h)
          y q r m) (f := γ) (x := t) hconn_an.continuousAt hγ_cont
      exact hcc.mul ((continuousWithinAt_pi.mp (hw_cont t ht)) q)
    exact pa_continuousWithinAt_sum Finset.univ _ (fun q _ => hterm q)
  have hD_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ m k : Index,
      HasDerivWithinAt (fun s => D_ode s m k)
        (-(∑ r : Index, A_ode t m r * D_ode t r k)) (Set.Icc (0 : ℝ) 1) t := by
    intro t ht m k
    have hd := (hM₁_deriv t ht m k).fun_sub (hM₂_deriv t ht m k)
    apply hd.congr_deriv
    dsimp only [A_ode, D_ode]
    rw [sub_neg_eq_add, ← sub_eq_neg_add, ← neg_sub, ← Finset.sum_sub_distrib]
    congr 1
    simp_rw [← Finset.sum_sub_distrib]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro r _
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl; intro q _
    ring
  have hD0 : D_ode 0 = 0 := by
    funext m k
    change M₁ 0 m k - M₂ 0 m k = 0
    have hM20 : M₂ 0 = Eh (F (c 0)) * FullSpinGroup.vectorMatrix A₀ := by
      dsimp only [M₂, γ]
      rw [hS.1, one_mul]
    rw [hM20]
    change (ActualNonlinearMetricPullback.jacobian F (c 0) * Mg 0) m k -
      (Eh (F (c 0)) * FullSpinGroup.vectorMatrix A₀) m k = 0
    rw [h0, sub_self]
  have hzero := pa_linear_mat_ode_zero_on_Icc A_ode D_ode hA_cont hD_deriv hD0
  intro t ht
  ext m k
  exact sub_eq_zero.mp (congrFun (congrFun (hzero t ht) m) k)

/-! ### Part 3: Physical spin-isometries ↔ exponential maps ↔ source arrows -/

private theorem pa_isometry_is_exp_map
    (Λ : ℂ) (g h : MetricField) (ρg ρh : ℝ) (Eh : Point → Matrix Index Index ℂ)
    (hg : IsMarkedNormalEinsteinOn Λ g ρg) (hh : IsMarkedNormalEinsteinOn Λ h ρh)
    (F : Point → Point) (A : FullSpinGroup.Spin)
    (hIso : IsPhysicalSpinIsometry g h ρh Eh F A) :
    IsPhysicalExpMap h ρh Eh (F 0) A F := by
  rcases hIso with ⟨hF_an, hF0_mem, hDF, hpull⟩
  refine ⟨hF_an, rfl, hDF, ?_⟩
  have hF_ball : ∀ᶠ x in 𝓝 (0 : Point), F x ∈ Metric.ball (0 : Point) ρh :=
    hF_an.continuousAt.tendsto.eventually (Metric.isOpen_ball.mem_nhds hF0_mem)
  have hgood : ∀ᶠ x in 𝓝 (0 : Point),
      x ∈ Metric.ball (0 : Point) ρg ∧
      AnalyticAt ℂ F x ∧
      F x ∈ Metric.ball (0 : Point) ρh ∧
      ActualNonlinearMetricPullback.pullback F h =ᶠ[𝓝 x] g := by
    filter_upwards [Metric.ball_mem_nhds (0 : Point) hg.1, hF_an.eventually_analyticAt,
      hF_ball, hpull.eventually_nhds] with x hx1 hx2 hx3 hx4
    exact ⟨hx1, hx2, hx3, hx4⟩
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hgood
  filter_upwards [Metric.ball_mem_nhds (0 : Point) hδ] with v hv
  have hv_lt : ‖v‖ < δ := by simpa only [Metric.mem_ball, dist_zero_right] using hv
  have htv_mem (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : dist ((t : ℂ) • v) 0 < δ := by
    rw [dist_zero_right, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg v) ht.2).trans_lt hv_lt
  have hgeo_g : IsGeodesicSegment g ρg 0 v (fun t => (t : ℂ) • v) (fun _ => v) := by
    refine ⟨by dsimp only; rw [Complex.ofReal_zero, zero_smul], rfl, fun t ht => ?_⟩
    have htmem : (t : ℂ) • v ∈ Metric.ball (0 : Point) ρg := (hball (htv_mem t ht)).1
    refine ⟨htmem, ?_, ?_⟩
    · have hd := (Complex.ofRealCLM.hasDerivAt (x := t)).smul_const v
      simp only [Complex.ofRealCLM_apply, Complex.ofReal_one, one_smul] at hd
      exact hd.hasDerivWithinAt
    · have hrad_t : (fun m => -(∑ p : Index, ∑ q : Index,
          connection g (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse g)
            ((t : ℂ) • v) p q m * v p * v q)) = 0 := by
        by_cases ht0 : t = 0
        · subst ht0
          funext m
          have h0_mem : (0 : Point) ∈ Metric.ball (0 : Point) ρg := Metric.mem_ball_self hg.1
          have hcont : ContinuousAt (fun s : ℝ =>
              ∑ p : Index, ∑ q : Index,
                connection g (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse g)
                  ((s : ℂ) • v) p q m * v p * v q) 0 := by
            have hlin : Continuous (fun s : ℝ => (s : ℂ) • v) :=
              Complex.continuous_ofReal.smul continuous_const
            have hterm (p q : Index) : ContinuousAt (fun s : ℝ =>
                connection g (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse g)
                  ((s : ℂ) • v) p q m * v p * v q) 0 := by
              have hc := ActualMetricCovariantSlotCommutator.analyticAt_connection g 0
                (hg.2.2 0 h0_mem).1 (hg.2.2 0 h0_mem).2.1 p q m
              have hcomp : ContinuousAt (fun s : ℝ =>
                  connection g (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse g)
                    ((s : ℂ) • v) p q m) 0 := by
                have hcc : ContinuousAt (fun s : ℝ =>
                    connection g (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse g)
                      ((s : ℂ) • v) p q m) 0 :=
                  ContinuousAt.comp (g := fun y =>
                    connection g (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse g) y p q m)
                    (f := fun s : ℝ => (s : ℂ) • v) (x := (0 : ℝ))
                    (by rw [Complex.ofReal_zero, zero_smul]; exact hc.continuousAt) hlin.continuousAt
                exact hcc
              exact (hcomp.mul continuousAt_const).mul continuousAt_const
            exact pa_continuousAt_sum Finset.univ _ fun p _ =>
              pa_continuousAt_sum Finset.univ _ fun q _ => hterm p q
          have hseq : ∀ n : ℕ, (∑ p : Index, ∑ q : Index,
              connection g (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse g)
                ((((1 / ((n : ℝ) + 1)) : ℝ) : ℂ) • v) p q m * v p * v q) = 0 := by
            intro n
            have hs_pos : 0 < (1 : ℝ) / ((n : ℝ) + 1) := by positivity
            have hs_le : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
            have hsmem : (((1 / ((n : ℝ) + 1) : ℝ) : ℂ) • v) ∈ Metric.ball (0 : Point) ρg :=
              (hball (htv_mem _ ⟨hs_pos.le, hs_le⟩)).1
            have hrad := (hg.2.2 _ hsmem).2.2.2.2 m
            have hfac : (∑ p : Index, ∑ q : Index,
                connection g (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse g)
                  ((((1 / ((n : ℝ) + 1)) : ℝ) : ℂ) • v) p q m *
                  ((((1 / ((n : ℝ) + 1)) : ℝ) : ℂ) • v) p *
                  ((((1 / ((n : ℝ) + 1)) : ℝ) : ℂ) • v) q) =
                ((((1 / ((n : ℝ) + 1)) : ℝ) : ℂ) * (((1 / ((n : ℝ) + 1)) : ℝ) : ℂ)) *
                (∑ p : Index, ∑ q : Index,
                  connection g (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse g)
                    ((((1 / ((n : ℝ) + 1)) : ℝ) : ℂ) • v) p q m * v p * v q) := by
              rw [Finset.mul_sum]
              apply Finset.sum_congr rfl; intro p _
              rw [Finset.mul_sum]
              apply Finset.sum_congr rfl; intro q _
              change connection g (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse g)
                  ((((1 / ((n : ℝ) + 1)) : ℝ) : ℂ) • v) p q m *
                  ((((1 / ((n : ℝ) + 1)) : ℝ) : ℂ) * v p) *
                  ((((1 / ((n : ℝ) + 1)) : ℝ) : ℂ) * v q) = _
              ring
            rw [hfac] at hrad
            have hne : ((((1 / ((n : ℝ) + 1)) : ℝ) : ℂ) * (((1 / ((n : ℝ) + 1)) : ℝ) : ℂ)) ≠ 0 := by
              have h1 : (((1 / ((n : ℝ) + 1)) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt hs_pos
              exact mul_ne_zero h1 h1
            exact (mul_eq_zero.mp hrad).resolve_left hne
          have htend : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 (0 : ℝ)) :=
            tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
          have hlim1 := hcont.tendsto.comp htend
          have hlim2 : Tendsto (fun n : ℕ => ∑ p : Index, ∑ q : Index,
              connection g (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse g)
                ((((1 / ((n : ℝ) + 1)) : ℝ) : ℂ) • v) p q m * v p * v q) atTop (𝓝 (0 : ℂ)) := by
            simp_rw [hseq]; exact tendsto_const_nhds
          have hz := tendsto_nhds_unique hlim1 hlim2
          change -(∑ p : Index, ∑ q : Index,
            connection g (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse g)
              (((0 : ℝ) : ℂ) • v) p q m * v p * v q) = 0
          rw [hz, neg_zero]
        · funext m
          have hrad := (hg.2.2 ((t : ℂ) • v) htmem).2.2.2.2 m
          have hfac : (∑ p : Index, ∑ q : Index,
              connection g (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse g)
                ((t : ℂ) • v) p q m * ((t : ℂ) • v) p * ((t : ℂ) • v) q) =
              ((t : ℂ) * (t : ℂ)) * (∑ p : Index, ∑ q : Index,
                connection g (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse g)
                  ((t : ℂ) • v) p q m * v p * v q) := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl; intro p _
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl; intro q _
            change connection g (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse g)
                ((t : ℂ) • v) p q m * ((t : ℂ) * v p) * ((t : ℂ) * v q) = _
            ring
          rw [hfac] at hrad
          have hne : (t : ℂ) * (t : ℂ) ≠ 0 := by
            have h1 : (t : ℂ) ≠ 0 := by exact_mod_cast ht0
            exact mul_ne_zero h1 h1
          have hz := (mul_eq_zero.mp hrad).resolve_left hne
          change -(∑ p : Index, ∑ q : Index,
            connection g (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse g)
              ((t : ℂ) • v) p q m * v p * v q) = 0
          rw [hz, neg_zero]
      rw [hrad_t]
      exact hasDerivWithinAt_const t _ v
  have hpush := pa_isometry_geodesic_pushforward Λ g h ρg ρh F hg hh
    (fun t => (t : ℂ) • v) (fun _ => v)
    (by simpa only [Complex.ofReal_zero, zero_smul] using hgeo_g)
    (fun t ht => (hball (htv_mem t ht)).2)
  have hJ0_eq : ActualNonlinearMetricPullback.jacobian F 0 =
      Eh (F 0) * FullSpinGroup.vectorMatrix A := by
    change LinearMap.toMatrix' (fderiv ℂ F 0).toLinearMap = _
    rw [hDF.fderiv]
    exact LinearMap.toMatrix'_toLin' (Eh (F 0) * FullSpinGroup.vectorMatrix A)
  rw [Complex.ofReal_zero, zero_smul, hJ0_eq] at hpush
  refine ⟨fun t => F ((t : ℂ) • v),
    fun t => (ActualNonlinearMetricPullback.jacobian F ((t : ℂ) • v)).mulVec v, hpush, ?_⟩
  dsimp only
  rw [Complex.ofReal_one, one_smul]

private theorem pa_isometry_to_sourceArrow
    (hSP2 : T_8_3_record_flow_readout_v1)
    (Λ : ℂ) (g h : MetricField) (ρh : ℝ) (Eh : Point → Matrix Index Index ℂ)
    (hh : IsMarkedNormalEinsteinOn Λ h ρh) (hEh : IsRadialFrameOn h ρh Eh)
    (F : Point → Point) (A : FullSpinGroup.Spin)
    (hIso : IsPhysicalSpinIsometry g h ρh Eh F A) :
    IsSourceArrow Λ (germRecordPair Λ h) (F 0) A (germRecordPair Λ g) := by
  rcases hIso with ⟨hF_an, hF0_mem, hDF, hpull⟩
  have hrec_eq : germRecordPair Λ g = germRecordPairAt Λ h Eh (F 0) A := by
    have h1 := hSP2.2.2.2.2.2.2.2.1 Λ (ActualNonlinearMetricPullback.pullback F h) g hpull
    have h2 := (hSP2.2.2.2.2.2.2.2.2.1 Λ h ρh Eh hh hEh).2.2 (F 0) A F hF0_mem hF_an rfl hDF
    exact h1.symm.trans h2
  exact ((hSP2.2.2.2.2.2.2.2.2.2.1 Λ h ρh Eh hh hEh (F 0) hF0_mem).2 A (germRecordPair Λ g)).mpr
    hrec_eq

private theorem pa_sourceArrow_to_isometry
    (hSP1 : T_8_3_spin_transport_and_lift_v1)
    (hSP2 : T_8_3_record_flow_readout_v1)
    (hA4 : T_a_4_formal_marked_normal_uniqueness)
    (Λ : ℂ) (g h : MetricField) (ρg ρh : ℝ) (Eh : Point → Matrix Index Index ℂ)
    (hg : IsMarkedNormalEinsteinOn Λ g ρg) (hh : IsMarkedNormalEinsteinOn Λ h ρh)
    (hEh : IsRadialFrameOn h ρh Eh)
    (a : Point) (ha : a ∈ Metric.ball (0 : Point) ρh) (A : FullSpinGroup.Spin)
    (hArr : IsSourceArrow Λ (germRecordPair Λ h) a A (germRecordPair Λ g))
    (Ξ : Point → Point) (hΞ : IsPhysicalExpMap h ρh Eh a A Ξ) :
    IsPhysicalSpinIsometry g h ρh Eh Ξ A := by
  obtain ⟨Ξ₀, _, hΞ₀_exp, _, _, _, _, hRad₀⟩ := pa_exp_map_exists Λ h ρh Eh hh hEh a ha A
  have hgerm : Ξ =ᶠ[𝓝 (0 : Point)] Ξ₀ := pa_exp_map_unique hSP1 Λ h ρh Eh hh a A Ξ Ξ₀ hΞ hΞ₀_exp
  have hpull_eq : ActualNonlinearMetricPullback.pullback Ξ h =ᶠ[𝓝 (0 : Point)]
      ActualNonlinearMetricPullback.pullback Ξ₀ h := by
    filter_upwards [hgerm, hgerm.eventually_nhds] with y hy hy_nhds
    have hjac : ActualNonlinearMetricPullback.jacobian Ξ y =
        ActualNonlinearMetricPullback.jacobian Ξ₀ y := by
      change LinearMap.toMatrix' (fderiv ℂ Ξ y).toLinearMap =
        LinearMap.toMatrix' (fderiv ℂ Ξ₀ y).toLinearMap
      rw [Filter.EventuallyEq.fderiv_eq hy_nhds]
    change (ActualNonlinearMetricPullback.jacobian Ξ y)ᵀ * h (Ξ y) *
        ActualNonlinearMetricPullback.jacobian Ξ y =
      (ActualNonlinearMetricPullback.jacobian Ξ₀ y)ᵀ * h (Ξ₀ y) *
        ActualNonlinearMetricPullback.jacobian Ξ₀ y
    rw [hjac, hy]
  obtain ⟨hgram, hdet⟩ := pa_frame_spin_gram_det Λ h ρh Eh hh hEh a ha A
  let M : Matrix Index Index ℂ := Eh a * FullSpinGroup.vectorMatrix A
  let EM : Point ≃ₗ[ℂ] Point := pa_matrixEquiv M hdet
  have hDM : HasFDerivAt Ξ₀ EM.toContinuousLinearEquiv.toContinuousLinearMap 0 := by
    rw [pa_matrixEquiv_toCLM]
    exact hΞ₀_exp.2.2.1
  have hG0 : (ActualMarkedMetricTaylor.frameMatrix EM).transpose * h a *
      ActualMarkedMetricTaylor.frameMatrix EM = metric := by
    change (ActualPointMarkedContraction.frameMatrix EM).transpose * h a *
      ActualPointMarkedContraction.frameMatrix EM = metric
    rw [pa_matrixEquiv_frameMatrix]
    exact hgram
  have hsym_a : ∀ᶠ y in 𝓝 a, ∀ p q, h y p q = h y q p := by
    filter_upwards [Metric.isOpen_ball.mem_nhds ha] with y hy
    exact (hh.2.2 y hy).2.2.1
  have hdp : (ActualNonlinearMetricPullback.pullback Ξ₀ h 0).det ≠ 0 :=
    ActualNonlinearMetricPullback.pullback_origin_det_ne_zero Ξ₀ h a EM hΞ₀_exp.2.1 hDM hG0
  have hP_an := ActualNonlinearMetricPullback.pullback_analytic Ξ₀ hΞ₀_exp.1 h a hΞ₀_exp.2.1
    (hh.2.2 a ha).1
  have hP_sym := ActualNonlinearMetricPullback.pullback_symmetric_germ Ξ₀ hΞ₀_exp.1 h a
    hΞ₀_exp.2.1 hsym_a
  have hP_0 := ActualNonlinearMetricPullback.pullback_origin Ξ₀ h a EM hΞ₀_exp.2.1 hDM hG0
  have hP_ein : ∀ᶠ y in 𝓝 (0 : Point), ∀ b c,
      WaveMetricGeometry.ricci (ActualNonlinearMetricPullback.pullback Ξ₀ h)
        (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse
          (ActualNonlinearMetricPullback.pullback Ξ₀ h)) y b c =
        Λ * ActualNonlinearMetricPullback.pullback Ξ₀ h y b c := by
    have hT : Tendsto Ξ₀ (𝓝 (0 : Point)) (𝓝 a) := by
      have ht := hΞ₀_exp.1.continuousAt.tendsto
      rw [hΞ₀_exp.2.1] at ht
      exact ht
    have hha : ∀ p q, AnalyticAt ℂ (fun y => h y p q) (Ξ₀ 0) := by
      rw [hΞ₀_exp.2.1]; exact (hh.2.2 a ha).1
    have hsym' : ∀ᶠ y in 𝓝 (Ξ₀ 0), ∀ p q, h y p q = h y q p := by
      rw [hΞ₀_exp.2.1]; exact hsym_a
    filter_upwards [ActualDoubleCovariantNaturality.coordinate_hypotheses Ξ₀ h 0
        hΞ₀_exp.1 hha hsym' hdp,
      hT.eventually (Metric.isOpen_ball.mem_nhds ha)] with y hy hyb
    exact fun b c => ActualRicciCoordinateNaturality.einstein_pullback Ξ₀ h y
      hy.1 hy.2.1 hy.2.2.1 hy.2.2.2 Λ (hh.2.2 (Ξ₀ y) hyb).2.2.2.1 b c
  have hg0_mem : (0 : Point) ∈ Metric.ball (0 : Point) ρg := Metric.mem_ball_self hg.1
  have hg_sym : ∀ᶠ y in 𝓝 (0 : Point), ∀ p q, g y p q = g y q p := by
    filter_upwards [Metric.ball_mem_nhds (0 : Point) hg.1] with y hy
    exact (hg.2.2 y hy).2.2.1
  have hg_ein : ∀ᶠ y in 𝓝 (0 : Point), ∀ b c,
      WaveMetricGeometry.ricci g (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse g) y b c =
        Λ * g y b c := by
    filter_upwards [Metric.ball_mem_nhds (0 : Point) hg.1] with y hy
    exact (hg.2.2 y hy).2.2.2.1
  have hg_rad : ∀ᶠ y in 𝓝 (0 : Point), ∀ m,
      (∑ p : Index, ∑ q : Index,
        connection g (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse g) y p q m *
          y p * y q) = 0 := by
    filter_upwards [Metric.ball_mem_nhds (0 : Point) hg.1] with y hy
    exact (hg.2.2 y hy).2.2.2.2
  have hrec_P : germRecordPair Λ (ActualNonlinearMetricPullback.pullback Ξ₀ h) =
      germRecordPairAt Λ h Eh a A :=
    (hSP2.2.2.2.2.2.2.2.2.1 Λ h ρh Eh hh hEh).2.2 a A Ξ₀ ha hΞ₀_exp.1 hΞ₀_exp.2.1 hΞ₀_exp.2.2.1
  have hrec_g : germRecordPair Λ g = germRecordPairAt Λ h Eh a A :=
    ((hSP2.2.2.2.2.2.2.2.2.2.1 Λ h ρh Eh hh hEh a ha).2 A (germRecordPair Λ g)).mp hArr
  have hsame : ∀ r, FiniteCurvature.sourceProjection r Λ
      (ActualPointMarkedScalarProjection.framedFamily (LinearEquiv.refl ℂ Point)
        (ActualFullRiemannJets.riemannJet (ActualNonlinearMetricPullback.pullback Ξ₀ h)) 0) =
      FiniteCurvature.sourceProjection r Λ
      (ActualPointMarkedScalarProjection.framedFamily (LinearEquiv.refl ℂ Point)
        (ActualFullRiemannJets.riemannJet g) 0) :=
    fun r => congrFun (hrec_P.trans hrec_g.symm) r
  have hP_eq_g : ActualNonlinearMetricPullback.pullback Ξ₀ h =ᶠ[𝓝 (0 : Point)] g :=
    hA4.2.2 (ActualNonlinearMetricPullback.pullback Ξ₀ h) g Λ hP_an (hg.2.2 0 hg0_mem).1
      hP_sym hg_sym hP_0 hg.2.1 hP_ein hg_ein hRad₀ hg_rad hsame
  refine ⟨hΞ.1, ?_, ?_, hpull_eq.trans hP_eq_g⟩
  · rw [hΞ.2.1]; exact ha
  · rw [hΞ.2.1]; exact hΞ.2.2.1

/-! ### Part 4: Hom bijection and nontrivial central arrow -/

private theorem pa_hom_bijection
    (hSP1 : T_8_3_spin_transport_and_lift_v1)
    (hSP2 : T_8_3_record_flow_readout_v1)
    (hA4 : T_a_4_formal_marked_normal_uniqueness)
    (Λ : ℂ) (g h : MetricField) (ρg ρh : ℝ) (Eh : Point → Matrix Index Index ℂ)
    (hg : IsMarkedNormalEinsteinOn Λ g ρg) (hh : IsMarkedNormalEinsteinOn Λ h ρh)
    (hEh : IsRadialFrameOn h ρh Eh) :
    (∀ p : Point × FullSpinGroup.Spin,
      p.1 ∈ Metric.ball (0 : Point) ρh →
      IsSourceArrow Λ (germRecordPair Λ h) p.1 p.2 (germRecordPair Λ g) →
      ∃ F : Point → Point,
        IsPhysicalSpinIsometry g h ρh Eh F p.2 ∧ F 0 = p.1 ∧
        ∀ F' : Point → Point,
          IsPhysicalSpinIsometry g h ρh Eh F' p.2 → F' 0 = p.1 →
          PhysicalSpinArrowGermEq (F', p.2) (F, p.2)) ∧
    (∀ F A, IsPhysicalSpinIsometry g h ρh Eh F A →
      ∃! p : Point × FullSpinGroup.Spin,
        p.1 ∈ Metric.ball (0 : Point) ρh ∧
        IsSourceArrow Λ (germRecordPair Λ h) p.1 p.2 (germRecordPair Λ g) ∧
        ∀ Ξ : Point → Point, IsPhysicalExpMap h ρh Eh p.1 p.2 Ξ →
          PhysicalSpinArrowGermEq (F, A) (Ξ, p.2)) ∧
    (∃ e :
      {p : Point × FullSpinGroup.Spin //
        p.1 ∈ Metric.ball (0 : Point) ρh ∧
        IsSourceArrow Λ (germRecordPair Λ h) p.1 p.2 (germRecordPair Λ g)} ≃
      Quot (fun q₁ q₂ : {q : (Point → Point) × FullSpinGroup.Spin //
          IsPhysicalSpinIsometry g h ρh Eh q.1 q.2} =>
        PhysicalSpinArrowGermEq q₁.1 q₂.1),
      ∀ q : {q : (Point → Point) × FullSpinGroup.Spin //
          IsPhysicalSpinIsometry g h ρh Eh q.1 q.2},
        (e.symm (Quot.mk _ q)).1 = (q.1.1 0, q.1.2)) := by
  have hrig : ∀ F₁ F₂ A,
      IsPhysicalSpinIsometry g h ρh Eh F₁ A →
      IsPhysicalSpinIsometry g h ρh Eh F₂ A →
      F₁ 0 = F₂ 0 → F₁ =ᶠ[𝓝 (0 : Point)] F₂ := by
    intro F₁ F₂ A h₁ h₂ h0
    have he₁ := pa_isometry_is_exp_map Λ g h ρg ρh Eh hg hh F₁ A h₁
    have he₂ := pa_isometry_is_exp_map Λ g h ρg ρh Eh hg hh F₂ A h₂
    rw [h0] at he₁
    exact pa_exp_map_unique hSP1 Λ h ρh Eh hh (F₂ 0) A F₁ F₂ he₁ he₂
  refine ⟨?_, ?_, ?_⟩
  · intro p hp1 hp2
    obtain ⟨Ξ, _, hΞ_exp, _, _, _, _, _⟩ := pa_exp_map_exists Λ h ρh Eh hh hEh p.1 hp1 p.2
    have hIso := pa_sourceArrow_to_isometry hSP1 hSP2 hA4 Λ g h ρg ρh Eh hg hh hEh p.1 hp1 p.2 hp2
      Ξ hΞ_exp
    refine ⟨Ξ, hIso, hΞ_exp.2.1, fun F' hF' hF'0 => ⟨?_, rfl⟩⟩
    exact hrig F' Ξ p.2 hF' hIso (hF'0.trans hΞ_exp.2.1.symm)
  · intro F A hIso
    refine ⟨(F 0, A), ⟨hIso.2.1, pa_isometry_to_sourceArrow hSP2 Λ g h ρh Eh hh hEh F A hIso,
      fun Ξ hΞ => ⟨pa_exp_map_unique hSP1 Λ h ρh Eh hh (F 0) A F Ξ
        (pa_isometry_is_exp_map Λ g h ρg ρh Eh hg hh F A hIso) hΞ, rfl⟩⟩, ?_⟩
    rintro ⟨a', A'⟩ ⟨ha', _, hmatch⟩
    obtain ⟨Ξ', _, hΞ'_exp, _, _, _, _, _⟩ := pa_exp_map_exists Λ h ρh Eh hh hEh a' ha' A'
    have hm := hmatch Ξ' hΞ'_exp
    exact Prod.ext (hm.1.self_of_nhds.trans hΞ'_exp.2.1).symm hm.2.symm
  · let Src := {p : Point × FullSpinGroup.Spin //
      p.1 ∈ Metric.ball (0 : Point) ρh ∧
      IsSourceArrow Λ (germRecordPair Λ h) p.1 p.2 (germRecordPair Λ g)}
    let Phys := {q : (Point → Point) × FullSpinGroup.Spin //
      IsPhysicalSpinIsometry g h ρh Eh q.1 q.2}
    let Rel : Phys → Phys → Prop := fun q₁ q₂ => PhysicalSpinArrowGermEq q₁.1 q₂.1
    let toF : Src → Quot Rel := fun p =>
      let Ξ := (pa_exp_map_exists Λ h ρh Eh hh hEh p.1.1 p.2.1 p.1.2).choose
      let hΞ_exp := (pa_exp_map_exists Λ h ρh Eh hh hEh p.1.1 p.2.1 p.1.2).choose_spec.choose_spec.1
      Quot.mk Rel ⟨(Ξ, p.1.2),
        pa_sourceArrow_to_isometry hSP1 hSP2 hA4 Λ g h ρg ρh Eh hg hh hEh
          p.1.1 p.2.1 p.1.2 p.2.2 Ξ hΞ_exp⟩
    let invF : Quot Rel → Src := Quot.lift
      (fun q => ⟨(q.1.1 0, q.1.2), q.2.2.1,
        pa_isometry_to_sourceArrow hSP2 Λ g h ρh Eh hh hEh q.1.1 q.1.2 q.2⟩)
      (fun q₁ q₂ hq => Subtype.ext (Prod.ext hq.1.self_of_nhds hq.2))
    refine ⟨{
      toFun := toF
      invFun := invF
      left_inv := fun p => by
        apply Subtype.ext
        have hΞ_exp := (pa_exp_map_exists Λ h ρh Eh hh hEh p.1.1 p.2.1 p.1.2).choose_spec.choose_spec.1
        exact Prod.ext hΞ_exp.2.1 rfl
      right_inv := fun x => by
        refine Quot.inductionOn x (fun q => ?_)
        apply Quot.sound
        change PhysicalSpinArrowGermEq
          ((pa_exp_map_exists Λ h ρh Eh hh hEh (q.1.1 0) q.2.2.1 q.1.2).choose, q.1.2) q.1
        have hΞ_exp := (pa_exp_map_exists Λ h ρh Eh hh hEh (q.1.1 0) q.2.2.1 q.1.2).choose_spec.choose_spec.1
        have hArr := pa_isometry_to_sourceArrow hSP2 Λ g h ρh Eh hh hEh q.1.1 q.1.2 q.2
        have hIsoΞ := pa_sourceArrow_to_isometry hSP1 hSP2 hA4 Λ g h ρg ρh Eh hg hh hEh
          (q.1.1 0) q.2.2.1 q.1.2 hArr _ hΞ_exp
        exact ⟨hrig _ q.1.1 q.1.2 hIsoΞ q.2 hΞ_exp.2.1, rfl⟩ }, fun q => rfl⟩

private theorem pa_central_arrows (hSP1 : T_8_3_spin_transport_and_lift_v1)
    (Λ : ℂ) (h : MetricField) (ρ : ℝ) (E : Point → Matrix Index Index ℂ)
    (hh : IsMarkedNormalEinsteinOn Λ h ρ) (hE : IsRadialFrameOn h ρ E) :
    IsPhysicalSpinIsometry h h ρ E id 1 ∧
    IsPhysicalSpinIsometry h h ρ E id FullSpinGroup.central ∧
    ¬ PhysicalSpinArrowGermEq (id, FullSpinGroup.central) (id, 1) := by
  have h0_mem : (0 : Point) ∈ Metric.ball (0 : Point) ρ := Metric.mem_ball_self hh.1
  have hid_pull : ActualNonlinearMetricPullback.pullback id h =ᶠ[𝓝 (0 : Point)] h :=
    OriginalAnalyticFormalRealization.pullback_eventually_eq_of_id id h (Eventually.of_forall fun _ => rfl)
  have hD_id : HasFDerivAt (id : Point → Point) (Matrix.toLin' (1 : Matrix Index Index ℂ)).toContinuousLinearMap 0 := by
    have h1 : (Matrix.toLin' (1 : Matrix Index Index ℂ)).toContinuousLinearMap =
        ContinuousLinearMap.id ℂ Point := by
      apply ContinuousLinearMap.ext; intro v
      change (1 : Matrix Index Index ℂ).mulVec v = v
      exact Matrix.one_mulVec v
    rw [h1]
    exact hasFDerivAt_id (0 : Point)
  have h1 : IsPhysicalSpinIsometry h h ρ E id 1 := by
    refine ⟨analyticAt_id, h0_mem, ?_, hid_pull⟩
    change HasFDerivAt id (Matrix.toLin' (E 0 * FullSpinGroup.vectorMatrix 1)).toContinuousLinearMap 0
    rw [hE.1, FullSpinGroup.vectorMatrix_one, Matrix.mul_one]
    exact hD_id
  have hc : IsPhysicalSpinIsometry h h ρ E id FullSpinGroup.central := by
    refine ⟨analyticAt_id, h0_mem, ?_, hid_pull⟩
    change HasFDerivAt id
      (Matrix.toLin' (E 0 * FullSpinGroup.vectorMatrix FullSpinGroup.central)).toContinuousLinearMap 0
    rw [hE.1, hSP1.2.2.2.2.2.2.2.1, Matrix.mul_one]
    exact hD_id
  have hne : ¬ PhysicalSpinArrowGermEq (id, FullSpinGroup.central) (id, 1) :=
    fun heq => hSP1.2.2.2.2.2.2.1 heq.2
  exact ⟨h1, hc, hne⟩

/-! ### Main Theorem Assembly -/

theorem S_8_3_physical_isometry_hom_v1_v1
    (hSP1 : T_8_3_spin_transport_and_lift_v1)
    (hSP2 : T_8_3_record_flow_readout_v1)
    (hA4 : T_a_4_formal_marked_normal_uniqueness) :
    T_8_3_physical_isometry_hom_v1 := by
  refine ⟨?_, pa_isometry_geodesic_pushforward, pa_isometry_parallel_frame_pushforward hSP1, ?_,
    pa_hom_bijection hSP1 hSP2 hA4, pa_central_arrows hSP1⟩
  · intro Λ h ρ E hh hE a ha A
    exact ⟨pa_exp_map_exists Λ h ρ E hh hE a ha A,
      pa_exp_map_unique hSP1 Λ h ρ E hh a A⟩
  · intro Λ g h ρg ρh Eh hg hh hEh
    refine ⟨fun F A hIso =>
        ⟨pa_isometry_is_exp_map Λ g h ρg ρh Eh hg hh F A hIso,
          pa_isometry_to_sourceArrow hSP2 Λ g h ρh Eh hh hEh F A hIso⟩,
      fun F₁ F₂ A h₁ h₂ h0 => by
        have he₁ := pa_isometry_is_exp_map Λ g h ρg ρh Eh hg hh F₁ A h₁
        have he₂ := pa_isometry_is_exp_map Λ g h ρg ρh Eh hg hh F₂ A h₂
        rw [h0] at he₁
        exact pa_exp_map_unique hSP1 Λ h ρh Eh hh (F₂ 0) A F₁ F₂ he₁ he₂,
      fun a ha A hArr Ξ hΞ =>
        pa_sourceArrow_to_isometry hSP1 hSP2 hA4 Λ g h ρg ρh Eh hg hh hEh a ha A hArr Ξ hΞ⟩

end ProjectiveTwistorEinsteinGerms.Cards
