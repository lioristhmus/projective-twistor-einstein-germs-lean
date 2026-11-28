module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_analytic_six_component_comparison_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_4_normal_tractor_prolongation_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_ft14_step_jet_calculus_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_direct_cartan_taylor_construction
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_metric_coefficient_comparison
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_amplitude_metric_entry_germ_eq_of_taylor
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_cauchy_tail
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_taylor_hasSum
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_trunc_value_at_one
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_multivariate_comp_congruent
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_launch_joint_finite_metric_from_storage
public import ProjectiveTwistorEinsteinGerms.Analysis.ActualRicciCoordinateNaturality
public import ProjectiveTwistorEinsteinGerms.Analysis.ActualNonlinearMetricPullback
public import ProjectiveTwistorEinsteinGerms.Analysis.ActualSpinTaylor
public import ProjectiveTwistorEinsteinGerms.Analysis.AnalyticMatrixInverse
public import ProjectiveTwistorEinsteinGerms.Curvature.MultiParameterNativeJets
public import ProjectiveTwistorEinsteinGerms.Curvature.GenericAnalyticGeodesic
public import ProjectiveTwistorEinsteinGerms.Curvature.WaveMetricGeometry
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Analytic.Linear
public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith

/-!
# Stage 1 Proof of Analytic-Side Six-Component Section & Direct `(F, B)` Comparison (`S_6_3_analytic_six_component_comparison_v1_v1`)

Proves `T_6_3_analytic_six_component_comparison_v1` in Stage 1 from existing closed cards:
- Clause (1): exact `HasSameAuxiliaryWholeSectionAt` on the analytic normalization `B` via
  `ActualRicciCoordinateNaturality.ricci_pullback` and `T_5_4_normal_tractor_prolongation_v1`,
  together with compact-set tube extraction for uniform analyticity, uniform bound `M_I`, `ε = 1`
  convergence (`T_6_3_taylor_hasSum`), and eq. (42) geometric Cauchy tail (`T_6_3_cauchy_tail`).
- Clause (2): direct modulo-`ε^(N+1)` agreement of physical metrics, auxiliary metrics, all six
  components of `normalProlongationI` and `selectedAuxiliaryTractor`, slot-by-slot components
  (`σ`, `normalGradient`, `normalProlongationRho`, `normalProlongationLambda`), `ε = 1` tail bounds
  from the finite six-component jets `I_F`, and ray-atlas rank-6 bundle & Cauchy comparison on the
  exact same `(P, a, E, F, W, B)` and a common marked ball.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Set Filter
open ActualMetricCovariantSlotCommutator (ordinaryMetricInverse)
open ActualNonlinearMetricPullback (jacobian pullback)
open MultiParameterNativeJets (coordinatePartial analyticAt_coordinatePartial)
open scoped Topology BigOperators

/-! ### Part 1: Elementary Tractor Algebra and Metric Helpers -/

private theorem asc_trMu_trVec (σ : ℂ) (μ : Point) (ρ : ℂ) : trMu (trVec σ μ ρ) = μ := by
  funext ⟨a, b⟩
  fin_cases a <;> fin_cases b <;> simp [trMu, trVec, trIdx, trUnIdx]

private theorem asc_trMu_smul (c : ℂ) (v : Fin 6 → ℂ) : trMu (c • v) = c • trMu v := by
  funext ⟨a, b⟩
  fin_cases a <;> fin_cases b <;> simp [trMu, trIdx]

private theorem asc_trFormAt_trX (m : Matrix Index Index ℂ) (σ : ℂ) (μ : Point) (ρ : ℂ) :
    trFormAt m (trVec σ μ ρ) trX = σ := by
  have hμX : trMu trX = 0 := asc_trMu_trVec 0 0 1
  unfold trFormAt
  rw [hμX]
  simp [trX, trVec, metricPair]

private theorem asc_trFormAt_smul_right (m : Matrix Index Index ℂ) (u v : Fin 6 → ℂ) (c : ℂ) :
    trFormAt m u (c • v) = c * trFormAt m u v := by
  unfold trFormAt
  rw [asc_trMu_smul]
  have hmp : metricPair m (trMu u) (c • trMu v) = c * metricPair m (trMu u) (trMu v) := by
    unfold metricPair
    simp only [Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]
  rw [hmp]
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

private theorem asc_metricPair_gradient (g : MetricField) (s : Point → ℂ) (x : Point)
    (hdet : (g x).det ≠ 0) (v : Point) :
    metricPair (g x) v (normalGradient g s x) = fderiv ℂ s x v := by
  have hmul : g x * (g x)⁻¹ = 1 := Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet)
  have h1 : metricPair (g x) v (normalGradient g s x) =
      ∑ i : Index, v i * fderiv ℂ s x (Pi.single i 1) := by
    unfold metricPair normalGradient
    rw [Matrix.mulVec_mulVec, hmul, Matrix.one_mulVec]
    rfl
  have hv : (∑ i : Index, v i • Pi.single i (1 : ℂ)) = v := by
    ext j; simp [Finset.sum_apply, Pi.single_apply]
  calc metricPair (g x) v (normalGradient g s x)
      = ∑ i : Index, v i * fderiv ℂ s x (Pi.single i 1) := h1
    _ = fderiv ℂ s x (∑ i : Index, v i • Pi.single i (1 : ℂ)) := by simp
    _ = fderiv ℂ s x v := congrArg _ hv

private theorem asc_smul_matrix_inv {c : ℂ} (hc : c ≠ 0) {M : Matrix Index Index ℂ}
    (hM : M.det ≠ 0) : (c • M)⁻¹ = c⁻¹ • M⁻¹ := by
  apply Matrix.inv_eq_right_inv
  rw [Matrix.mul_smul, Matrix.smul_mul, smul_smul, inv_mul_cancel₀ hc, one_smul,
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hM)]

private theorem asc_transportedPhysicalPosition (χ : Point → Point) (g : MetricField)
    (ω : Point → ℂ) (x : Point) :
    transportedPhysicalPosition χ g ω x = (ω x)⁻¹ • trX := by
  have hμX : trMu trX = 0 := asc_trMu_trVec 0 0 1
  have hcoordX : normalTractorCoordinatePullback χ x trX = trX := by
    unfold normalTractorCoordinatePullback
    rw [hμX, Matrix.mulVec_zero]
    rfl
  unfold transportedPhysicalPosition
  rw [hcoordX]
  unfold normalTractorScaleChange
  have h0 : trX 0 = 0 := rfl
  have h5 : trX 5 = 1 := rfl
  rw [hμX, h0, h5]
  have hmp : metricPair (pullback χ g x) (normalScaleUpsilon (pullback χ g) ω x) 0 = 0 := by
    simp [metricPair]
  dsimp only
  rw [hmp]
  funext q
  fin_cases q <;> simp [trVec, trX]

private theorem asc_selected_vs_prolongation (χ : Point → Point) (g : MetricField) (σ : Point → ℂ)
    (Λ : ℂ) (x : Point) (hσ : σ x ≠ 0) (hdh : (pullback χ g x).det ≠ 0) :
    let g_aux : MetricField := normalRescaledMetric (pullback χ g) σ
    (∀ q : Fin 6, q ≠ 5 → selectedAuxiliaryTractor χ g σ Λ x q = normalProlongationI g_aux σ x q) ∧
    selectedAuxiliaryTractor χ g σ Λ x 5 - normalProlongationI g_aux σ x 5 =
      (normalProlongationLambda g_aux σ x - Λ) / (6 * σ x) := by
  intro g_aux
  let h : MetricField := pullback χ g
  have hσ2 : σ x ^ 2 ≠ 0 := pow_ne_zero 2 hσ
  have hinv_aux : (g_aux x)⁻¹ = (σ x ^ 2)⁻¹ • (h x)⁻¹ := asc_smul_matrix_inv hσ2 hdh
  have hcoordI : normalTractorCoordinatePullback χ x (trI Λ) = trI Λ := by
    unfold normalTractorCoordinatePullback trI
    rw [asc_trMu_trVec, Matrix.mulVec_zero]
    rfl
  have hU_eq : normalScaleUpsilon h σ x = σ x • normalGradient g_aux σ x := by
    unfold normalScaleUpsilon normalGradient
    rw [hinv_aux, Matrix.smul_mulVec, smul_smul]
    congr 1; field_simp [hσ]
  have hgrad_eq : (σ x)⁻¹ • ((0 : Point) + (1 : ℂ) • normalScaleUpsilon h σ x) =
      normalGradient g_aux σ x := by
    rw [zero_add, one_smul, hU_eq, smul_smul, inv_mul_cancel₀ hσ, one_smul]
  have hpair_eq : metricPair (h x) (normalScaleUpsilon h σ x) (normalScaleUpsilon h σ x) =
      metricPair (g_aux x) (normalGradient g_aux σ x) (normalGradient g_aux σ x) := by
    rw [hU_eq]; unfold metricPair g_aux normalRescaledMetric
    simp only [Matrix.smul_mulVec, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]
    ring
  have hsel : selectedAuxiliaryTractor χ g σ Λ x =
      trVec (σ x) (normalGradient g_aux σ x)
        ((σ x)⁻¹ * (-Λ / 6 - (1 / 2 : ℂ) *
          metricPair (g_aux x) (normalGradient g_aux σ x) (normalGradient g_aux σ x))) := by
    unfold selectedAuxiliaryTractor; rw [hcoordI]; unfold normalTractorScaleChange trI
    dsimp only; rw [asc_trMu_trVec]
    have h0 : (trVec (1 : ℂ) 0 (-Λ / 6)) 0 = 1 := rfl
    have h5 : (trVec (1 : ℂ) 0 (-Λ / 6)) 5 = -Λ / 6 := rfl
    change trVec (σ x * (trVec (1 : ℂ) 0 (-Λ / 6)) 0)
        ((σ x)⁻¹ • ((0 : Point) + (trVec (1 : ℂ) 0 (-Λ / 6)) 0 • normalScaleUpsilon h σ x))
        ((σ x)⁻¹ * ((trVec (1 : ℂ) 0 (-Λ / 6)) 5 - metricPair (h x) (normalScaleUpsilon h σ x) 0 -
          ((trVec (1 : ℂ) 0 (-Λ / 6)) 0 / 2) *
            metricPair (h x) (normalScaleUpsilon h σ x) (normalScaleUpsilon h σ x))) = _
    rw [h0, h5, mul_one, hgrad_eq, hpair_eq]
    have hzero : metricPair (h x) (normalScaleUpsilon h σ x) 0 = 0 := by simp [metricPair]
    rw [hzero, sub_zero]
  constructor
  · intro q hq5; rw [hsel]; unfold normalProlongationI
    fin_cases q
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · exact absurd rfl hq5
  · rw [hsel]; unfold normalProlongationI normalProlongationLambda
    have h5a : trVec (σ x) (normalGradient g_aux σ x)
        ((σ x)⁻¹ * (-Λ / 6 - (1 / 2 : ℂ) *
          metricPair (g_aux x) (normalGradient g_aux σ x) (normalGradient g_aux σ x))) 5 =
        (σ x)⁻¹ * (-Λ / 6 - (1 / 2 : ℂ) *
          metricPair (g_aux x) (normalGradient g_aux σ x) (normalGradient g_aux σ x)) := rfl
    have h5b : trVec (σ x) (normalGradient g_aux σ x) (normalProlongationRho g_aux σ x) 5 =
        normalProlongationRho g_aux σ x := rfl
    rw [h5a, h5b]; field_simp [hσ]; ring

private theorem asc_analyticAt_spatial_slice {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : E × Point → ℂ} {e : E} {x : Point} (h : AnalyticAt ℂ f (e, x)) :
    AnalyticAt ℂ (fun y => f (e, y)) x :=
  AnalyticAt.comp_of_eq (g := f) (f := fun y : Point => (e, y)) h
    (analyticAt_const.prod analyticAt_id) rfl

private theorem asc_analyticAt_param_slice {f : ℂ → Point → ℂ} {x : Point}
    (h : AnalyticAt ℂ (fun u : ℂ × Point => f u.1 u.2) (0, x)) :
    AnalyticAt ℂ (fun ε => f ε x) 0 :=
  AnalyticAt.comp_of_eq (g := fun u : ℂ × Point => f u.1 u.2) (f := fun ε : ℂ => (ε, x)) h
    (analyticAt_id.prod analyticAt_const) rfl

private theorem asc_analyticAt_param_slice_coordPartial {f : ℂ → Point → ℂ} {x : Point}
    (h : AnalyticAt ℂ (fun u : ℂ × Point => f u.1 u.2) (0, x)) (a : Index) :
    AnalyticAt ℂ (fun ε => coordPartial a (fun z => f ε z) x) 0 :=
  AnalyticAt.comp_of_eq (g := coordinatePartial a (fun u : ℂ × Point => f u.1 u.2))
    (f := fun ε : ℂ => (ε, x)) (analyticAt_coordinatePartial h a)
    (analyticAt_id.prod analyticAt_const) rfl

private theorem asc_reassoc_analyticAt {A B C D : Type}
    [NormedAddCommGroup A] [NormedSpace ℂ A]
    [NormedAddCommGroup B] [NormedSpace ℂ B]
    [NormedAddCommGroup C] [NormedSpace ℂ C]
    [NormedAddCommGroup D] [NormedSpace ℂ D]
    {f : (A × B) × C → D} {a : A} {b : B} {c : C}
    (h : AnalyticAt ℂ f ((a, b), c)) :
    AnalyticAt ℂ (fun v : A × B × C => f ((v.1, v.2.1), v.2.2)) (a, b, c) :=
  AnalyticAt.comp_of_eq (g := f) (f := fun v : A × B × C => ((v.1, v.2.1), v.2.2))
    h ((analyticAt_fst.prod (analyticAt_fst.comp analyticAt_snd)).prod
      (analyticAt_snd.comp analyticAt_snd)) rfl

private theorem asc_eps_slice_analyticAt {A B C D : Type}
    [NormedAddCommGroup A] [NormedSpace ℂ A]
    [NormedAddCommGroup B] [NormedSpace ℂ B]
    [NormedAddCommGroup C] [NormedSpace ℂ C]
    [NormedAddCommGroup D] [NormedSpace ℂ D]
    {f : A × B × C → D} {a : A} {b : B} {c : C}
    (h : AnalyticAt ℂ f (a, b, c)) :
    AnalyticAt ℂ (fun y : B => f (a, y, c)) b :=
  AnalyticAt.comp_of_eq (g := f) (f := fun y : B => (a, y, c))
    h (analyticAt_const.prod (analyticAt_id.prod analyticAt_const)) rfl

private theorem asc_normalTractorD_congr {g : MetricField} {s₁ s₂ : Point → Fin 6 → ℂ}
    {x v : Point} (h : s₁ =ᶠ[𝓝 x] s₂) :
    normalTractorD g s₁ x v = normalTractorD g s₂ x v := by
  have hx : s₁ x = s₂ x := h.self_of_nhds
  have h0 : fderiv ℂ (fun y => s₁ y 0) x = fderiv ℂ (fun y => s₂ y 0) x :=
    Filter.EventuallyEq.fderiv_eq (h.mono fun y hy => congrFun hy 0)
  have h5 : fderiv ℂ (fun y => s₁ y 5) x = fderiv ℂ (fun y => s₂ y 5) x :=
    Filter.EventuallyEq.fderiv_eq (h.mono fun y hy => congrFun hy 5)
  have hμ : fderiv ℂ (fun y => trMu (s₁ y)) x = fderiv ℂ (fun y => trMu (s₂ y)) x :=
    Filter.EventuallyEq.fderiv_eq (h.mono fun y hy => congrArg trMu hy)
  unfold normalTractorD normalCovariantDerivative
  dsimp only
  rw [hx, h0, h5, hμ]

private theorem asc_det_pullback_ne_zero {χ : Point → Point} {g : MetricField} {x : Point}
    (hJ : (jacobian χ x).det ≠ 0) (hg : (g (χ x)).det ≠ 0) :
    (pullback χ g x).det ≠ 0 := by
  unfold pullback
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
  exact mul_ne_zero (mul_ne_zero hJ hg) hJ

private theorem asc_det_rescaled_ne_zero {g : MetricField} {σ : Point → ℂ} {x : Point}
    (hσ : σ x ≠ 0) (hg : (g x).det ≠ 0) :
    (normalRescaledMetric g σ x).det ≠ 0 := by
  unfold normalRescaledMetric
  rw [Matrix.det_smul]
  exact mul_ne_zero (pow_ne_zero _ (pow_ne_zero 2 hσ)) hg

/-! ### Part 2: Polymorphic Joint Analyticity of `normalProlongationI` -/

private theorem asc_joint_ricci {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (g : E → MetricField) (u : E × Point)
    (reg : ∀ a b, AnalyticAt ℂ (fun y : E × Point => g y.1 y.2 a b) u)
    (det : (g u.1 u.2).det ≠ 0) (b c : Index) :
    AnalyticAt ℂ (fun y : E × Point => generationRicci (g y.1) y.2 b c) u := by
  have conn := GenericAnalyticGeodesic.analyticAt_connection_joint g reg det
  have raised : ∀ a c' m, AnalyticAt ℂ (fun y : E × Point =>
      raisedCurvature (g y.1) (ordinaryMetricInverse (g y.1)) y.2 a b c' m) u := fun a c' m => by
    unfold raisedCurvature
    exact ((analyticAt_coordinatePartial (conn b c' m) a).fun_sub
      (analyticAt_coordinatePartial (conn a c' m) b)).fun_add
      (Finset.analyticAt_fun_sum Finset.univ fun n _ =>
        ((conn a n m).fun_mul (conn b c' n)).fun_sub ((conn b n m).fun_mul (conn a c' n)))
  unfold generationRicci WaveMetricGeometry.ricci
  refine Finset.analyticAt_fun_sum Finset.univ fun a _ =>
    Finset.analyticAt_fun_sum Finset.univ fun d _ =>
      (GenericAnalyticGeodesic.analyticAt_inverse_component g reg det a d).fun_mul ?_
  unfold CoordinateFields.curvature
  exact Finset.analyticAt_fun_sum Finset.univ fun m _ => (reg d m).fun_mul (raised a c m)

private theorem asc_joint_normalProlongation {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (g : E → MetricField) (σ : E → Point → ℂ) (u : E × Point)
    (hg : ∀ a b, AnalyticAt ℂ (fun y : E × Point => g y.1 y.2 a b) u)
    (hdet : (g u.1 u.2).det ≠ 0)
    (hσ : AnalyticAt ℂ (fun y : E × Point => σ y.1 y.2) u) :
    (∀ a : Index, AnalyticAt ℂ (fun y : E × Point => normalGradient (g y.1) (σ y.1) y.2 a) u) ∧
    AnalyticAt ℂ (fun y : E × Point => normalLaplacian (g y.1) (σ y.1) y.2) u ∧
    AnalyticAt ℂ (fun y : E × Point => normalProlongationRho (g y.1) (σ y.1) y.2) u ∧
    (∀ q : Fin 6, AnalyticAt ℂ (fun y : E × Point => normalProlongationI (g y.1) (σ y.1) y.2 q) u) ∧
    AnalyticAt ℂ (fun y : E × Point => normalProlongationLambda (g y.1) (σ y.1) y.2) u := by
  have hgrad : ∀ a : Index, AnalyticAt ℂ (fun y : E × Point => normalGradient (g y.1) (σ y.1) y.2 a) u :=
    fun a => by
      have hdef : ∀ᶠ y : E × Point in 𝓝 u,
          normalGradient (g y.1) (σ y.1) y.2 a =
            ∑ j : Index, (g y.1 y.2)⁻¹ a j * coordinatePartial j (fun z : E × Point => σ z.1 z.2) y := by
        filter_upwards [hσ.eventually_analyticAt] with y hy
        unfold normalGradient Matrix.mulVec dotProduct
        refine Finset.sum_congr rfl fun j _ => ?_
        congr 1
        exact (ActualSpinTaylor.coordPartial_eq_fderiv (σ y.1) y.2
          (asc_analyticAt_spatial_slice hy).differentiableAt j).symm
      exact (Finset.analyticAt_fun_sum Finset.univ fun j _ =>
        (GenericAnalyticGeodesic.analyticAt_inverse_component g hg hdet a j).fun_mul
          (analyticAt_coordinatePartial hσ j)).congr (hdef.mono fun _ h => h.symm)
  have hconn := GenericAnalyticGeodesic.analyticAt_connection_joint g hg hdet
  have hlap : AnalyticAt ℂ (fun y : E × Point => normalLaplacian (g y.1) (σ y.1) y.2) u := by
    have hdef : ∀ᶠ y : E × Point in 𝓝 u,
        normalLaplacian (g y.1) (σ y.1) y.2 =
          ∑ i : Index, (coordinatePartial i (fun z : E × Point => normalGradient (g z.1) (σ z.1) z.2 i) y +
            ∑ a' : Index, ∑ b' : Index,
              connection (g y.1) (ordinaryMetricInverse (g y.1)) y.2 a' b' i *
                (Pi.single i (1 : ℂ) : Point) a' * normalGradient (g y.1) (σ y.1) y.2 b') := by
      have hall_g : ∀ᶠ y : E × Point in 𝓝 u,
          ∀ i, AnalyticAt ℂ (fun z : E × Point => normalGradient (g z.1) (σ z.1) z.2 i) y :=
        Filter.eventually_all.mpr fun i => (hgrad i).eventually_analyticAt
      filter_upwards [hall_g] with y hy
      unfold normalLaplacian normalCovariantDerivative christoffelAction
      refine Finset.sum_congr rfl fun i _ => ?_
      change fderiv ℂ (normalGradient (g y.1) (σ y.1)) y.2 (Pi.single i 1) i + _ = _
      congr 1
      have hgi : DifferentiableAt ℂ (normalGradient (g y.1) (σ y.1)) y.2 :=
        (AnalyticAt.pi fun j => asc_analyticAt_spatial_slice (hy j)).differentiableAt
      have hp := (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Index => ℂ) i).hasFDerivAt.comp
        y.2 hgi.hasFDerivAt
      have hf1 := congrArg (fun L : Point →L[ℂ] ℂ => L (Pi.single i 1)) hp.fderiv
      change fderiv ℂ (fun z => normalGradient (g y.1) (σ y.1) z i) y.2 (Pi.single i 1) =
        fderiv ℂ (normalGradient (g y.1) (σ y.1)) y.2 (Pi.single i 1) i at hf1
      rw [← hf1]
      exact (ActualSpinTaylor.coordPartial_eq_fderiv _ y.2
        (asc_analyticAt_spatial_slice (hy i)).differentiableAt i).symm
    exact (Finset.analyticAt_fun_sum Finset.univ fun i _ =>
      (analyticAt_coordinatePartial (hgrad i) i).fun_add
        (Finset.analyticAt_fun_sum Finset.univ fun a' _ =>
          Finset.analyticAt_fun_sum Finset.univ fun b' _ =>
            ((hconn a' b' i).fun_mul analyticAt_const).fun_mul (hgrad b'))).congr
      (hdef.mono fun _ h => h.symm)
  have hsch : ∀ i j, AnalyticAt ℂ (fun y : E × Point => normalSchouten (g y.1) y.2 i j) u :=
    fun i j => by
      have hric := asc_joint_ricci g u hg hdet
      have hsc : AnalyticAt ℂ (fun y : E × Point => ∑ a' : Index, ∑ b' : Index,
          (g y.1 y.2)⁻¹ a' b' * generationRicci (g y.1) y.2 a' b') u :=
        Finset.analyticAt_fun_sum Finset.univ fun a' _ =>
          Finset.analyticAt_fun_sum Finset.univ fun b' _ =>
            (GenericAnalyticGeodesic.analyticAt_inverse_component g hg hdet a' b').fun_mul
              (hric a' b')
      change AnalyticAt ℂ (fun y : E × Point =>
        (generationRicci (g y.1) y.2 i j -
          (∑ a' : Index, ∑ b' : Index,
            (g y.1 y.2)⁻¹ a' b' * generationRicci (g y.1) y.2 a' b') / 6 *
          g y.1 y.2 i j) / 2) u
      exact ((hric i j).fun_sub ((hsc.div_const).fun_mul (hg i j))).div_const
  have hJ : AnalyticAt ℂ (fun y : E × Point => normalSchoutenTrace (g y.1) y.2) u := by
    unfold normalSchoutenTrace normalSchoutenSharp
    exact Finset.analyticAt_fun_sum Finset.univ fun i _ =>
      Finset.analyticAt_fun_sum Finset.univ fun k _ =>
        (GenericAnalyticGeodesic.analyticAt_inverse_component g hg hdet i k).fun_mul (hsch k i)
  have hrho : AnalyticAt ℂ (fun y : E × Point => normalProlongationRho (g y.1) (σ y.1) y.2) u := by
    unfold normalProlongationRho
    exact (hlap.fun_add (hJ.fun_mul hσ)).neg.div_const
  have hI : ∀ q : Fin 6, AnalyticAt ℂ (fun y : E × Point => normalProlongationI (g y.1) (σ y.1) y.2 q) u :=
    fun q => by
      unfold normalProlongationI trVec
      fin_cases q
      · exact hσ
      · exact hgrad (trUnIdx 1)
      · exact hgrad (trUnIdx 2)
      · exact hgrad (trUnIdx 3)
      · exact hgrad (trUnIdx 4)
      · exact hrho
  have hlam : AnalyticAt ℂ (fun y : E × Point => normalProlongationLambda (g y.1) (σ y.1) y.2) u := by
    have hmp : AnalyticAt ℂ (fun y : E × Point =>
        metricPair (g y.1 y.2) (normalGradient (g y.1) (σ y.1) y.2)
          (normalGradient (g y.1) (σ y.1) y.2)) u := by
      unfold metricPair Matrix.mulVec dotProduct
      exact Finset.analyticAt_fun_sum Finset.univ fun i _ =>
        (hgrad i).fun_mul (Finset.analyticAt_fun_sum Finset.univ fun j _ =>
          (hg i j).fun_mul (hgrad j))
    unfold normalProlongationLambda
    exact analyticAt_const.fun_mul (((analyticAt_const.fun_mul hσ).fun_mul hrho).fun_add hmp)
  exact ⟨hgrad, hlap, hrho, hI, hlam⟩

/-! ### Part 3: Point-Level Exact Whole-Section Theorem on Analytic Einstein Pullbacks -/

private theorem asc_analytic_wholeSection_at
    (hProp54 : T_5_4_normal_tractor_prolongation_v1)
    (hJetCalc : T_5_ft14_step_jet_calculus_v1)
    {g_phys : MetricField} {χ : Point → Point} {σ : Point → ℂ} {Λ : ℂ} {x : Point} {rW : ℝ}
    (hχ_an : AnalyticAt ℂ χ x) (hχ_in : χ x ∈ Metric.ball (0 : Point) rW)
    (hJdet : (jacobian χ x).det ≠ 0)
    (hEin : ∀ y ∈ Metric.ball (0 : Point) rW,
      (∀ a b, AnalyticAt ℂ (fun z => g_phys z a b) y) ∧
      (g_phys y).det ≠ 0 ∧
      (∀ a b, g_phys y a b = g_phys y b a) ∧
      ∀ a b, generationRicci g_phys y a b = Λ * g_phys y a b)
    (hσ_an : AnalyticAt ℂ σ x) (hσ_ne : σ x ≠ 0) :
    let h_pb := pullback χ g_phys
    let g_aux := normalRescaledMetric h_pb σ
    let I := normalProlongationI g_aux σ
    HasSameAuxiliaryWholeSectionAt χ g_phys σ Λ x ∧
    (∀ q : Fin 6, selectedAuxiliaryTractor χ g_phys σ Λ x q = I x q) ∧
    trMu (I x) = normalGradient g_aux σ x ∧
    (∀ v : Point, metricPair (g_aux x) v (trMu (I x)) = fderiv ℂ σ x v) ∧
    normalProlongationLambda g_aux σ x = Λ ∧
    (∀ a b : Index, normalTraceFreeHessianSchouten g_aux σ x a b = 0) ∧
    normalTractorScaleChange g_aux (fun y => (σ y)⁻¹) x (I x) = trI Λ := by
  intro h_pb g_aux I
  have hJ_an : ∀ a b, AnalyticAt ℂ (fun y => jacobian χ y a b) x := fun a b => by
    have h1 : AnalyticAt ℂ (fun y => coordPartial b (fun z => χ z a) y) x := by
      have h2 := analyticAt_coordinatePartial (P := ℂ) (F := fun u : ℂ × Point => χ u.2 a)
        (u := ((0 : ℂ), x))
        (AnalyticAt.comp_of_eq (g := fun z : Point => χ z a) (f := fun u : ℂ × Point => u.2)
          (analyticAt_pi_iff.mp hχ_an a) analyticAt_snd rfl) b
      exact h2.comp_of_eq (analyticAt_const.prod analyticAt_id) rfl
    refine h1.congr ?_
    filter_upwards [hχ_an.eventually_analyticAt] with y hy
    have hya : DifferentiableAt ℂ (fun z => χ z a) y := (analyticAt_pi_iff.mp hy a).differentiableAt
    change coordPartial b (fun z => χ z a) y = jacobian χ y a b
    unfold jacobian
    rw [ActualSpinTaylor.coordPartial_eq_fderiv _ y hya b, LinearMap.toMatrix'_apply]
    have hp := (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Index => ℂ) a).hasFDerivAt.comp
      y hy.differentiableAt.hasFDerivAt
    exact congrArg (fun L : Point →L[ℂ] ℂ => L (Pi.single b 1)) hp.fderiv
  have hgχ_an : ∀ a b, AnalyticAt ℂ (fun y => g_phys (χ y) a b) x := fun a b =>
    ((hEin (χ x) hχ_in).1 a b).comp hχ_an
  have hpb_an : ∀ a b, AnalyticAt ℂ (fun y => h_pb y a b) x := fun a b => by
    have hdef : (fun y => h_pb y a b) = fun y => ∑ j : Index, ∑ k : Index,
        (jacobian χ y j a * g_phys (χ y) j k) * jacobian χ y k b :=
      funext fun y => ActualRicciCoordinateNaturality.pullback_entry χ g_phys y a b
    rw [hdef]
    exact Finset.analyticAt_fun_sum Finset.univ fun j _ =>
      Finset.analyticAt_fun_sum Finset.univ fun k _ =>
        ((hJ_an j a).fun_mul (hgχ_an j k)).fun_mul (hJ_an k b)
  have hgaux_an : ∀ a b, AnalyticAt ℂ (fun y => g_aux y a b) x := fun a b =>
    (hσ_an.pow 2).fun_mul (hpb_an a b)
  have hJdet_ev : ∀ᶠ y in 𝓝 x, (jacobian χ y).det ≠ 0 :=
    (AnalyticMatrixInverse.analyticAt_det (jacobian χ) hJ_an).continuousAt.eventually_ne hJdet
  have hχin_ev : ∀ᶠ y in 𝓝 x, χ y ∈ Metric.ball (0 : Point) rW :=
    hχ_an.continuousAt.eventually (isOpen_ball.mem_nhds hχ_in)
  have hσne_ev : ∀ᶠ y in 𝓝 x, σ y ≠ 0 := hσ_an.continuousAt.eventually_ne hσ_ne
  have hgaux_an_ev : ∀ᶠ y in 𝓝 x, ∀ a b, AnalyticAt ℂ (fun z => g_aux z a b) y :=
    Filter.eventually_all.mpr fun a => Filter.eventually_all.mpr fun b => (hgaux_an a b).eventually_analyticAt
  have hgood_ev : ∀ᶠ y in 𝓝 x,
      AnalyticAt ℂ χ y ∧ χ y ∈ Metric.ball (0 : Point) rW ∧ (jacobian χ y).det ≠ 0 ∧
      AnalyticAt ℂ σ y ∧ σ y ≠ 0 ∧
      (∀ a b, AnalyticAt ℂ (fun z => g_aux z a b) y) := by
    filter_upwards [hχ_an.eventually_analyticAt, hχin_ev, hJdet_ev,
      hσ_an.eventually_analyticAt, hσne_ev, hgaux_an_ev] with y h1 h2 h3 h4 h5 h6
    exact ⟨h1, h2, h3, h4, h5, h6⟩
  -- For every `y` near `x`, `Ric(h_pb) = Λ * h_pb`, `TFHS(g_aux, σ) = 0`, `λ_σ = Λ`, and `selected = I`
  have hnear_props : ∀ᶠ y in 𝓝 x,
      (h_pb y).det ≠ 0 ∧ (g_aux y).det ≠ 0 ∧
      (∀ a b, h_pb y a b = h_pb y b a) ∧
      (∀ a b, g_aux y a b = g_aux y b a) ∧
      (∀ a b, generationRicci h_pb y a b = Λ * h_pb y a b) ∧
      (∀ a b, normalTraceFreeHessianSchouten g_aux σ y a b = 0) ∧
      normalProlongationLambda g_aux σ y = Λ ∧
      selectedAuxiliaryTractor χ g_phys σ Λ y = I y := by
    filter_upwards [hgood_ev.eventually_nhds] with y hy_nhds
    obtain ⟨hχy, hχyin, hJy, hσy, hσyne, hgaux_y⟩ := hy_nhds.self_of_nhds
    obtain ⟨hgy_an, hgy_det, hgy_sym, hgy_ein⟩ := hEin (χ y) hχyin
    have hpb_det : (h_pb y).det ≠ 0 := asc_det_pullback_ne_zero hJy hgy_det
    have hgaux_det : (g_aux y).det ≠ 0 := asc_det_rescaled_ne_zero hσyne hpb_det
    have hpb_sym : ∀ a b, h_pb y a b = h_pb y b a :=
      ActualNonlinearMetricPullback.pullback_symmetric_at χ g_phys y hgy_sym
    have hgaux_sym : ∀ a b, g_aux y a b = g_aux y b a := fun a b => by
      change σ y ^ 2 * h_pb y a b = σ y ^ 2 * h_pb y b a; rw [hpb_sym a b]
    have hsym_g_nhds : ∀ᶠ z in 𝓝 (χ y), ∀ a b, g_phys z a b = g_phys z b a :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds hχyin) fun z hz => (hEin z hz).2.2.1
    have hric_pb : ∀ a b, generationRicci h_pb y a b = Λ * h_pb y a b := fun a b => by
      have hric := ActualRicciCoordinateNaturality.ricci_pullback χ g_phys y hχy hgy_an hsym_g_nhds hpb_det a b
      have hpb_e := ActualRicciCoordinateNaturality.pullback_entry χ g_phys y a b
      change WaveMetricGeometry.ricci h_pb (ordinaryMetricInverse h_pb) y a b = Λ * pullback χ g_phys y a b
      rw [hric, hpb_e, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      have he := hgy_ein j k
      unfold generationRicci at he
      rw [he]; ring
    have htr_pb : generationEinsteinTrace h_pb y = Λ := by
      have hmul1 : (h_pb y)⁻¹ * h_pb y = 1 :=
        Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hpb_det)
      have htr4 : (∑ i : Index, ∑ j : Index, (h_pb y)⁻¹ i j * h_pb y i j) = 4 := by
        have hrow : ∀ i : Index, (∑ j : Index, (h_pb y)⁻¹ i j * h_pb y i j) = 1 := fun i => by
          have h1 := congrFun (congrFun hmul1 i) i
          rw [Matrix.mul_apply, Matrix.one_apply_eq] at h1
          rw [← h1]
          exact Finset.sum_congr rfl fun j _ => by rw [hpb_sym i j]
        simp [hrow]
      unfold generationEinsteinTrace
      change (∑ i : Index, ∑ j : Index, (h_pb y)⁻¹ i j * generationRicci h_pb y i j) / 4 = Λ
      have hsum : (∑ i : Index, ∑ j : Index, (h_pb y)⁻¹ i j * generationRicci h_pb y i j) = Λ * 4 := by
        calc (∑ i : Index, ∑ j : Index, (h_pb y)⁻¹ i j * generationRicci h_pb y i j)
            = ∑ i : Index, ∑ j : Index, (h_pb y)⁻¹ i j * (Λ * h_pb y i j) :=
              Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hric_pb i j]
          _ = Λ * ∑ i : Index, ∑ j : Index, (h_pb y)⁻¹ i j * h_pb y i j := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun _ _ => ?_
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun _ _ => by ring
          _ = Λ * 4 := by rw [htr4]
      rw [hsum]; norm_num
    have hTFS_pb : ∀ a b, generationTraceFreeSchouten h_pb y a b = 0 := fun a b => by
      unfold generationTraceFreeSchouten
      rw [hric_pb a b, htr_pb, sub_self, zero_div]
    have hres_eq : normalRescaledMetric g_aux (fun z => (σ z)⁻¹) =ᶠ[𝓝 y] h_pb := by
      filter_upwards [hy_nhds] with z hz
      have hσz : σ z ≠ 0 := hz.2.2.2.2.1
      ext a b
      change (σ z)⁻¹ ^ 2 * (σ z ^ 2 * h_pb z a b) = h_pb z a b
      field_simp [hσz]
    have hgaux_sym_nhds : ∀ᶠ z in 𝓝 y, ∀ a b, g_aux z a b = g_aux z b a := by
      filter_upwards [hy_nhds] with z hz a b
      change σ z ^ 2 * pullback χ g_phys z a b = σ z ^ 2 * pullback χ g_phys z b a
      rw [ActualNonlinearMetricPullback.pullback_symmetric_at χ g_phys z (hEin (χ z) hz.2.1).2.2.1]
    have hTFHS : ∀ a b, normalTraceFreeHessianSchouten g_aux σ y a b = 0 := fun a b => by
      have h4 := hProp54.2.2.2.1 g_aux σ y hgaux_y hgaux_det hgaux_sym_nhds hσy hσyne a b
      have hcongr : generationTraceFreeSchouten (normalRescaledMetric g_aux (fun z => (σ z)⁻¹)) y a b =
          generationTraceFreeSchouten h_pb y a b := by
        unfold generationTraceFreeSchouten generationEinsteinTrace
        have hrc : ∀ i j, generationRicci (normalRescaledMetric g_aux (fun z => (σ z)⁻¹)) y i j =
            generationRicci h_pb y i j := fun i j => hJetCalc.2.2.2.2.2.2.2.2.2.1 hres_eq i j
        have hy_eq : normalRescaledMetric g_aux (fun z => (σ z)⁻¹) y = h_pb y := hres_eq.self_of_nhds
        simp only [hrc, ordinaryMetricInverse, hy_eq]
      rw [hcongr, hTFS_pb a b] at h4
      have hmul0 : (σ y)⁻¹ * normalTraceFreeHessianSchouten g_aux σ y a b = 0 := h4.symm
      exact (mul_eq_zero.mp hmul0).resolve_left (inv_ne_zero hσyne)
    have hlam : normalProlongationLambda g_aux σ y = Λ := by
      have h5 := hProp54.2.2.2.2.1 g_aux σ y hgaux_y hgaux_det hgaux_sym_nhds hσy hσyne hTFHS
      have hnz : ∃ a b : Index, h_pb y a b ≠ 0 := by
        by_contra h
        push Not at h
        have hzero : h_pb y = 0 := by ext a b; exact h a b
        rw [hzero, Matrix.det_zero] at hpb_det
        exact hpb_det rfl
      obtain ⟨a, b, hab⟩ := hnz
      have hric5 := (h5 a b).2
      rw [hJetCalc.2.2.2.2.2.2.2.2.2.1 hres_eq a b, hres_eq.self_of_nhds, hric_pb a b] at hric5
      exact mul_right_cancel₀ hab hric5.symm
    have hsel_eq : selectedAuxiliaryTractor χ g_phys σ Λ y = I y := by
      have hsp := asc_selected_vs_prolongation χ g_phys σ Λ y hσyne hpb_det
      funext q
      by_cases hq5 : q = 5
      · subst hq5
        have hdiff := hsp.2
        rw [hlam, sub_self, zero_div] at hdiff
        exact sub_eq_zero.mp hdiff
      · exact hsp.1 q hq5
    exact ⟨hpb_det, hgaux_det, hpb_sym, hgaux_sym, hric_pb, hTFHS, hlam, hsel_eq⟩
  obtain ⟨_, hgaux_det, _, _, _, hTFHS_x, hlam_x, hsel_x⟩ := hnear_props.self_of_nhds
  have hgaux_sym_nhds : ∀ᶠ y in 𝓝 x, ∀ a b, g_aux y a b = g_aux y b a :=
    hnear_props.mono fun _ hy => hy.2.2.2.1
  have hTFHS_nhds : ∀ᶠ y in 𝓝 x, ∀ a b, normalTraceFreeHessianSchouten g_aux σ y a b = 0 :=
    hnear_props.mono fun _ hy => hy.2.2.2.2.2.1
  have hsel_nhds : selectedAuxiliaryTractor χ g_phys σ Λ =ᶠ[𝓝 x] I :=
    hnear_props.mono fun _ hy => hy.2.2.2.2.2.2.2
  have hpar_I : ∀ v, normalTractorD g_aux I x v = 0 :=
    (hProp54.1 g_aux σ x hgaux_an hgaux_det hgaux_sym_nhds hσ_an hTFHS_nhds).1
  have hnorm_I : trFormAt (g_aux x) (I x) (I x) = -Λ / 3 := by
    rw [hProp54.2.1 g_aux σ x, hlam_x]
  have hscale_I : normalTractorScaleChange g_aux (fun y => (σ y)⁻¹) x (I x) = trI Λ := by
    rw [hProp54.2.2.1 g_aux σ x hσ_an.differentiableAt hσ_ne, hlam_x]
  have hpos : transportedPhysicalPosition χ g_phys σ x = (σ x)⁻¹ • trX :=
    asc_transportedPhysicalPosition χ g_phys σ x
  have hposPair : trFormAt (g_aux x) (I x) trX = σ x :=
    asc_trFormAt_trX (g_aux x) (σ x) (normalGradient g_aux σ x) (normalProlongationRho g_aux σ x)
  have hphysPair : trFormAt (g_aux x) (I x) (transportedPhysicalPosition χ g_phys σ x) = 1 := by
    rw [hpos, asc_trFormAt_smul_right, hposPair, inv_mul_cancel₀ hσ_ne]
  have hwhole : HasSameAuxiliaryWholeSectionAt χ g_phys σ Λ x :=
    { components := hsel_x
      parallel := fun v => (asc_normalTractorD_congr hsel_nhds).trans (hpar_I v)
      norm := by rw [hsel_x]; exact hnorm_I
      position := hpos
      positionPair := by rw [hsel_x]; exact hposPair
      physicalPositionPair := by rw [hsel_x]; exact hphysPair }
  refine ⟨hwhole, fun q => congrFun hsel_x q, asc_trMu_trVec _ _ _, fun v => ?_,
    hlam_x, hTFHS_x, hscale_I⟩
  dsimp only [I, normalProlongationI]
  rw [asc_trMu_trVec]
  exact asc_metricPair_gradient g_aux σ x hgaux_det v

/-! ### Part 4: Clause (1) Proof (Analytic Side `B`) -/

private theorem asc_clause1
    (hProp54 : T_5_4_normal_tractor_prolongation_v1)
    (hJetCalc : T_5_ft14_step_jet_calculus_v1)
    (hTail : T_6_3_cauchy_tail)
    (hHasSum : T_6_3_taylor_hasSum)
    (hValOne : T_6_jet_trunc_value_at_one)
    {k : ℕ} {P : GenerationPresentation} {a : GenerationInput k}
    {W : CartanGenerationWitness k} {B : AnalyticGenerationNormalization k}
    (ha : IsGenerationInput a)
    (hW : IsCartanGenerationWitness P a W)
    (hB : IsLaunchAnalyticNormalization P a W B) :
    let χ_B : GenerationParam k → ℂ → MPt → MPt := fun p ε => storedEval (B.Y p ε) true
    let σ_B : GenerationParam k → ℂ → MPt → ℂ := fun p ε => B.Y p ε (.density false)
    let g_aux_B : GenerationParam k → ℂ → MetricField :=
      fun p ε => generationAuxMetric (B.Y p ε) (W.metric p ε)
    let I_B : GenerationParam k → ℂ → MPt → Fin 6 → ℂ :=
      fun p ε => normalProlongationI (g_aux_B p ε) (σ_B p ε)
    (∀ p ∈ B.nearby, ∃ rB : ℝ, 0 < rB ∧ rB ≤ B.D.pointRadius ∧
      (∀ ε ∈ Metric.closedBall (0 : ℂ) B.Tc,
        σ_B p ε 0 = 1 ∧
        (∀ x ∈ Metric.ball (0 : MPt) rB,
          HasSameAuxiliaryWholeSectionAt (χ_B p ε) (W.metric p ε) (σ_B p ε) (ε * a.label p) x ∧
          (∀ q : Fin 6,
            selectedAuxiliaryTractor (χ_B p ε) (W.metric p ε) (σ_B p ε) (ε * a.label p) x q =
              I_B p ε x q) ∧
          trMu (I_B p ε x) = normalGradient (g_aux_B p ε) (σ_B p ε) x ∧
          (∀ v : MPt, metricPair (g_aux_B p ε x) v (trMu (I_B p ε x)) = fderiv ℂ (σ_B p ε) x v) ∧
          normalProlongationLambda (g_aux_B p ε) (σ_B p ε) x = ε * a.label p ∧
          (∀ a₁ b₁ : Index,
            normalTraceFreeHessianSchouten (g_aux_B p ε) (σ_B p ε) x a₁ b₁ = 0) ∧
          normalTractorScaleChange (g_aux_B p ε) (fun y => (σ_B p ε y)⁻¹) x (I_B p ε x) =
            trI (ε * a.label p)) ∧
        (∀ (i : K5Chart) (z : P9Pt) (x_ray : ℂ → MPt),
          x_ray 0 ∈ Metric.ball (0 : MPt) rB →
          DifferentiableAt ℂ x_ray 0 →
          (fun q => B.Y p ε (.cauchy i q) z) = opticalCauchyJet (σ_B p ε ∘ x_ray) 0 →
          B.Y p ε (.cauchy i 0) z = σ_B p ε (x_ray 0) ∧
          B.Y p ε (.cauchy i 1) z =
            metricPair (g_aux_B p ε (x_ray 0)) (deriv x_ray 0) (trMu (I_B p ε (x_ray 0))))) ∧
      ∀ x ∈ Metric.ball (0 : MPt) rB, ∀ q : Fin 6,
        AnalyticOnNhd ℂ (fun ε => I_B p ε x q) (Metric.closedBall (0 : ℂ) B.Tc) ∧
        HasSum (ampTaylorCoeff (fun ε => I_B p ε x q)) (I_B p 1 x q)) ∧
    ∃ (U_B : Set (GenerationParam k)) (rUnif M_I : ℝ),
      IsOpen U_B ∧ a.retained ⊆ U_B ∧ U_B ⊆ B.nearby ∧
      0 < rUnif ∧ rUnif ≤ B.D.pointRadius ∧ 0 ≤ M_I ∧
      (∀ q : Fin 6, AnalyticOnNhd ℂ
        (fun v : GenerationParam k × ℂ × MPt => I_B v.1 v.2.1 v.2.2 q)
        (U_B ×ˢ (Metric.closedBall (0 : ℂ) B.Tc ×ˢ Metric.ball (0 : MPt) rUnif))) ∧
      (∀ p ∈ U_B, ∀ ε ∈ Metric.closedBall (0 : ℂ) B.Tc, ∀ x ∈ Metric.ball (0 : MPt) rUnif,
        HasSameAuxiliaryWholeSectionAt (χ_B p ε) (W.metric p ε) (σ_B p ε) (ε * a.label p) x ∧
        (∀ q : Fin 6,
          selectedAuxiliaryTractor (χ_B p ε) (W.metric p ε) (σ_B p ε) (ε * a.label p) x q =
            I_B p ε x q) ∧
        normalProlongationLambda (g_aux_B p ε) (σ_B p ε) x = ε * a.label p) ∧
      (∀ p ∈ a.retained, ∀ ε : ℂ, ‖ε‖ = B.Tc → ∀ x ∈ Metric.ball (0 : MPt) rUnif, ∀ q : Fin 6,
        ‖I_B p ε x q‖ ≤ M_I) ∧
      (∀ Tstar : ℝ, 1 < Tstar → Tstar < B.Tc →
        ∀ p ∈ a.retained, ∀ x ∈ Metric.ball (0 : MPt) rUnif, ∀ q : Fin 6,
          HasSum (ampTaylorCoeff (fun ε => I_B p ε x q)) (I_B p 1 x q) ∧
          ∀ N : ℕ,
            ‖I_B p 1 x q - polynomialValueAtOne N (jetTrunc N (fun ε => I_B p ε x q))‖ ≤
              M_I * (Tstar ^ (N + 1))⁻¹ / (1 - Tstar⁻¹)) := by
  intro χ_B σ_B g_aux_B I_B
  obtain ⟨⟨hBOpen, hBRet, hBBase⟩, hBuf, hTc1, hTcTb, _, hHolB, _, _, hBAll⟩ := hB
  obtain ⟨hPtPos, _, _, _, _, _, _, hCorePt, _, _, hBufS⟩ := hBuf
  obtain ⟨_, hTbTin, hWrad, hWMetAn, _, hWAll⟩ := hW
  have hTcTin : B.Tc < W.Tin := hTcTb.trans hTbTin
  have hχ_joint_an : ∀ p ∈ B.nearby, ∀ ε ∈ Metric.closedBall (0 : ℂ) B.Tc,
      ∀ x ∈ Metric.ball (0 : MPt) B.D.pointRadius,
        AnalyticAt ℂ (fun v : (GenerationParam k × ℂ) × MPt => χ_B v.1.1 v.1.2 v.2) ((p, ε), x) := by
    intro p hp ε hε x hx
    refine AnalyticAt.pi fun s => ?_
    have hpar : x ∈ B.D.parent (.evaluation true s) :=
      (hBufS (.evaluation true s)).2.2.1 ((hCorePt x hx).1 true s)
    exact (hHolB (.evaluation true s) (p, ε, x) ⟨hp, hε, hpar⟩).comp_of_eq
      ((analyticAt_fst.comp analyticAt_fst).prod ((analyticAt_snd.comp analyticAt_fst).prod analyticAt_snd)) rfl
  have hσ_joint_an : ∀ p ∈ B.nearby, ∀ ε ∈ Metric.closedBall (0 : ℂ) B.Tc,
      ∀ x ∈ Metric.ball (0 : MPt) B.D.pointRadius,
        AnalyticAt ℂ (fun v : (GenerationParam k × ℂ) × MPt => σ_B v.1.1 v.1.2 v.2) ((p, ε), x) := by
    intro p hp ε hε x hx
    have hpar : x ∈ B.D.parent (.density false) :=
      (hBufS (.density false)).2.2.1 ((hCorePt x hx).2.1 false)
    exact (hHolB (.density false) (p, ε, x) ⟨hp, hε, hpar⟩).comp_of_eq
      ((analyticAt_fst.comp analyticAt_fst).prod ((analyticAt_snd.comp analyticAt_fst).prod analyticAt_snd)) rfl
  -- Local open box around every `(p, ε, 0)` with `p ∈ B.nearby`, `ε ∈ closedBall 0 B.Tc`
  have hGoodBox : ∀ p ∈ B.nearby, ∀ ε ∈ Metric.closedBall (0 : ℂ) B.Tc,
      ∃ (Vp : Set (GenerationParam k)) (Wε : Set ℂ) (r : ℝ),
        IsOpen Vp ∧ p ∈ Vp ∧ Vp ⊆ B.nearby ∧
        IsOpen Wε ∧ ε ∈ Wε ∧
        0 < r ∧ r ≤ B.D.pointRadius ∧
        ∀ q ∈ Vp, ∀ ζ ∈ Wε, ∀ x ∈ Metric.ball (0 : MPt) r,
          χ_B q ζ x ∈ Metric.ball (0 : MPt) W.radius ∧
          (jacobian (χ_B q ζ) x).det ≠ 0 ∧
          σ_B q ζ x ≠ 0 ∧
          AnalyticAt ℂ (χ_B q ζ) x ∧
          AnalyticAt ℂ (σ_B q ζ) x ∧
          ∀ slot : Fin 6,
            AnalyticAt ℂ (fun v : GenerationParam k × ℂ × MPt => I_B v.1 v.2.1 v.2.2 slot) (q, ζ, x) := by
    intro p hp ε hε
    have hε_Tb : ε ∈ Metric.closedBall (0 : ℂ) W.Tb := Metric.closedBall_subset_closedBall hTcTb.le hε
    have hε_Tin : ε ∈ Metric.ball (0 : ℂ) W.Tin := by
      rw [Metric.mem_ball, dist_zero_right]
      exact (mem_closedBall_zero_iff.mp hε).trans_lt hTcTin
    have h0_pt : (0 : MPt) ∈ Metric.ball (0 : MPt) B.D.pointRadius := Metric.mem_ball_self hPtPos
    have hBpe := hBAll p hp ε hε
    have hCent := hBpe.2.2.2.2.2.2.1
    have hχ0 : χ_B p ε 0 = 0 := by
      rcases hray : B.ray p ε with ⟨_, _, _, _, _, _, _, _, _, _, _⟩
      rw [hray] at hCent; exact hCent.2.1
    have hJ0 : jacobian (χ_B p ε) 0 = 1 := by
      rcases hray : B.ray p ε with ⟨_, _, _, _, _, _, _, _, _, _, _⟩
      rw [hray] at hCent
      unfold jacobian; rw [hCent.2.2.2.1.fderiv]; exact LinearMap.toMatrix'_id
    have hJdet0 : (jacobian (χ_B p ε) 0).det ≠ 0 := by rw [hJ0, Matrix.det_one]; exact one_ne_zero
    have hσ0 : σ_B p ε 0 = 1 := by
      have hLCN := hBpe.2.2.1
      rcases hw : W.ray p ε with ⟨_, _, _, _, _, _, _, _, _, _, _⟩
      rcases hb : B.ray p ε with ⟨_, _, _, _, _, _, _, _, _, _, _⟩
      rw [hw, hb] at hLCN
      exact (hLCN.2.2 0 h0_pt).2.2.2.1 rfl
    have hχ_an0 := hχ_joint_an p hp ε hε 0 h0_pt
    have hσ_an0 := hσ_joint_an p hp ε hε 0 h0_pt
    have hJ_an0 : ∀ a₁ b₁, AnalyticAt ℂ (fun v : (GenerationParam k × ℂ) × MPt =>
        jacobian (χ_B v.1.1 v.1.2) v.2 a₁ b₁) ((p, ε), 0) := fun a₁ b₁ => by
      have h1 := analyticAt_coordinatePartial (analyticAt_pi_iff.mp hχ_an0 a₁) b₁
      refine h1.congr ?_
      filter_upwards [hχ_an0.eventually_analyticAt] with v hv
      have hs := asc_analyticAt_spatial_slice (analyticAt_pi_iff.mp hv a₁)
      have hχs : DifferentiableAt ℂ (χ_B v.1.1 v.1.2) v.2 :=
        (hv.comp_of_eq (analyticAt_const.prod analyticAt_id) rfl).differentiableAt
      change coordPartial b₁ (fun y => χ_B v.1.1 v.1.2 y a₁) v.2 = jacobian (χ_B v.1.1 v.1.2) v.2 a₁ b₁
      unfold jacobian
      rw [ActualSpinTaylor.coordPartial_eq_fderiv _ v.2 hs.differentiableAt b₁, LinearMap.toMatrix'_apply]
      have hp' := (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Index => ℂ) a₁).hasFDerivAt.comp
        v.2 hχs.hasFDerivAt
      exact congrArg (fun L : MPt →L[ℂ] ℂ => L (Pi.single b₁ 1)) hp'.fderiv
    have hWχ_an0 : ∀ a₁ b₁, AnalyticAt ℂ (fun v : (GenerationParam k × ℂ) × MPt =>
        W.metric v.1.1 v.1.2 (χ_B v.1.1 v.1.2 v.2) a₁ b₁) ((p, ε), 0) := fun a₁ b₁ =>
      (hWMetAn a₁ b₁ (p, ε, 0) ⟨hBBase hp, hε_Tin, Metric.mem_ball_self hWrad⟩).comp_of_eq
        ((analyticAt_fst.comp analyticAt_fst).prod ((analyticAt_snd.comp analyticAt_fst).prod hχ_an0))
        (Prod.ext rfl (Prod.ext rfl hχ0))
    have hpb_an0 : ∀ a₁ b₁, AnalyticAt ℂ (fun v : (GenerationParam k × ℂ) × MPt =>
        pullback (χ_B v.1.1 v.1.2) (W.metric v.1.1 v.1.2) v.2 a₁ b₁) ((p, ε), 0) := fun a₁ b₁ => by
      have hdef : (fun v : (GenerationParam k × ℂ) × MPt =>
          pullback (χ_B v.1.1 v.1.2) (W.metric v.1.1 v.1.2) v.2 a₁ b₁) =
          fun v => ∑ j : Index, ∑ l : Index,
            (jacobian (χ_B v.1.1 v.1.2) v.2 j a₁ * W.metric v.1.1 v.1.2 (χ_B v.1.1 v.1.2 v.2) j l) *
              jacobian (χ_B v.1.1 v.1.2) v.2 l b₁ :=
        funext fun v => ActualRicciCoordinateNaturality.pullback_entry (χ_B v.1.1 v.1.2) (W.metric v.1.1 v.1.2) v.2 a₁ b₁
      rw [hdef]
      exact Finset.analyticAt_fun_sum Finset.univ fun j _ =>
        Finset.analyticAt_fun_sum Finset.univ fun l _ =>
          ((hJ_an0 j a₁).fun_mul (hWχ_an0 j l)).fun_mul (hJ_an0 l b₁)
    have hgaux_an0 : ∀ a₁ b₁, AnalyticAt ℂ (fun v : (GenerationParam k × ℂ) × MPt =>
        g_aux_B v.1.1 v.1.2 v.2 a₁ b₁) ((p, ε), 0) := fun a₁ b₁ =>
      (hσ_an0.pow 2).fun_mul (hpb_an0 a₁ b₁)
    have hW0_det : (W.metric p ε 0).det ≠ 0 :=
      ((hWAll p (hBBase hp) ε hε_Tb).2.1.2.2 0 (Metric.mem_ball_self hWrad)).2.1
    have hpb0_det : (pullback (χ_B p ε) (W.metric p ε) 0).det ≠ 0 :=
      asc_det_pullback_ne_zero hJdet0 (by rwa [hχ0])
    have hgaux0_det : (g_aux_B p ε 0).det ≠ 0 :=
      asc_det_rescaled_ne_zero (by change σ_B p ε 0 ≠ 0; rw [hσ0]; exact one_ne_zero) hpb0_det
    have hI_an0 : ∀ slot : Fin 6, AnalyticAt ℂ (fun v : (GenerationParam k × ℂ) × MPt =>
        I_B v.1.1 v.1.2 v.2 slot) ((p, ε), 0) :=
      (asc_joint_normalProlongation (fun q : GenerationParam k × ℂ => g_aux_B q.1 q.2)
        (fun q : GenerationParam k × ℂ => σ_B q.1 q.2) ((p, ε), 0) hgaux_an0 hgaux0_det hσ_an0).2.2.2.1
    have hev : ∀ᶠ v : (GenerationParam k × ℂ) × MPt in 𝓝 ((p, ε), (0 : MPt)),
        v.1.1 ∈ B.nearby ∧ v.2 ∈ Metric.ball (0 : MPt) B.D.pointRadius ∧
        χ_B v.1.1 v.1.2 v.2 ∈ Metric.ball (0 : MPt) W.radius ∧
        (jacobian (χ_B v.1.1 v.1.2) v.2).det ≠ 0 ∧
        σ_B v.1.1 v.1.2 v.2 ≠ 0 ∧
        AnalyticAt ℂ (fun u : (GenerationParam k × ℂ) × MPt => χ_B u.1.1 u.1.2 u.2) v ∧
        AnalyticAt ℂ (fun u : (GenerationParam k × ℂ) × MPt => σ_B u.1.1 u.1.2 u.2) v ∧
        ∀ slot : Fin 6, AnalyticAt ℂ (fun u : (GenerationParam k × ℂ) × MPt => I_B u.1.1 u.1.2 u.2 slot) v := by
      have hI_all : ∀ᶠ v in 𝓝 ((p, ε), (0 : MPt)),
          ∀ slot : Fin 6, AnalyticAt ℂ (fun u : (GenerationParam k × ℂ) × MPt => I_B u.1.1 u.1.2 u.2 slot) v :=
        Filter.eventually_all.mpr fun slot => (hI_an0 slot).eventually_analyticAt
      have hχ_mem_nhds : ∀ᶠ y : MPt in 𝓝 (χ_B p ε 0), y ∈ Metric.ball (0 : MPt) W.radius := by
        rw [hχ0]; exact isOpen_ball.mem_nhds (Metric.mem_ball_self hWrad)
      filter_upwards [
        (continuous_fst.comp continuous_fst).continuousAt.eventually (hBOpen.mem_nhds hp),
        continuous_snd.continuousAt.eventually (isOpen_ball.mem_nhds h0_pt),
        hχ_an0.continuousAt.eventually hχ_mem_nhds,
        (AnalyticMatrixInverse.analyticAt_det (fun v : (GenerationParam k × ℂ) × MPt => jacobian (χ_B v.1.1 v.1.2) v.2) hJ_an0).continuousAt.eventually_ne hJdet0,
        hσ_an0.continuousAt.eventually_ne (by change σ_B p ε 0 ≠ 0; rw [hσ0]; exact one_ne_zero),
        hχ_an0.eventually_analyticAt, hσ_an0.eventually_analyticAt, hI_all] with
        v h1 h2 h3 h4 h5 h6 h7 h8
      exact ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hev
    let r : ℝ := min (δ / 2) B.D.pointRadius
    have hr_pos : 0 < r := lt_min (half_pos hδ) hPtPos
    refine ⟨Metric.ball p (δ / 2) ∩ B.nearby, Metric.ball ε (δ / 2), r,
      isOpen_ball.inter hBOpen, ⟨Metric.mem_ball_self (half_pos hδ), hp⟩, Set.inter_subset_right,
      isOpen_ball, Metric.mem_ball_self (half_pos hδ), hr_pos, min_le_right _ _, ?_⟩
    intro q hq ζ hζ x hx
    have hdist : dist ((q, ζ), x) ((p, ε), (0 : MPt)) < δ := by
      rw [Prod.dist_eq, Prod.dist_eq, max_lt_iff, max_lt_iff]
      refine ⟨⟨(Metric.mem_ball.mp hq.1).trans (half_lt_self hδ),
        (Metric.mem_ball.mp hζ).trans (half_lt_self hδ)⟩, ?_⟩
      exact (Metric.mem_ball.mp hx).trans_le ((min_le_left _ _).trans (half_lt_self hδ).le)
    have hv := hball hdist
    refine ⟨hv.2.2.1, hv.2.2.2.1, hv.2.2.2.2.1,
      AnalyticAt.comp_of_eq (g := fun u : (GenerationParam k × ℂ) × MPt => χ_B u.1.1 u.1.2 u.2)
        (f := fun y : MPt => ((q, ζ), y)) hv.2.2.2.2.2.1 (analyticAt_const.prod analyticAt_id) rfl,
      AnalyticAt.comp_of_eq (g := fun u : (GenerationParam k × ℂ) × MPt => σ_B u.1.1 u.1.2 u.2)
        (f := fun y : MPt => ((q, ζ), y)) hv.2.2.2.2.2.2.1 (analyticAt_const.prod analyticAt_id) rfl,
      fun slot => asc_reassoc_analyticAt (hv.2.2.2.2.2.2.2 slot)⟩
  -- Helper: from a point `(p, ε, x)` satisfying `hGoodBox`'s conclusion, deduce whole-section theorem
  have hWholeAt : ∀ p ∈ B.nearby, ∀ ε ∈ Metric.closedBall (0 : ℂ) B.Tc, ∀ x : MPt,
      χ_B p ε x ∈ Metric.ball (0 : MPt) W.radius →
      (jacobian (χ_B p ε) x).det ≠ 0 →
      σ_B p ε x ≠ 0 →
      AnalyticAt ℂ (χ_B p ε) x →
      AnalyticAt ℂ (σ_B p ε) x →
      HasSameAuxiliaryWholeSectionAt (χ_B p ε) (W.metric p ε) (σ_B p ε) (ε * a.label p) x ∧
      (∀ q : Fin 6, selectedAuxiliaryTractor (χ_B p ε) (W.metric p ε) (σ_B p ε) (ε * a.label p) x q = I_B p ε x q) ∧
      trMu (I_B p ε x) = normalGradient (g_aux_B p ε) (σ_B p ε) x ∧
      (∀ v : MPt, metricPair (g_aux_B p ε x) v (trMu (I_B p ε x)) = fderiv ℂ (σ_B p ε) x v) ∧
      normalProlongationLambda (g_aux_B p ε) (σ_B p ε) x = ε * a.label p ∧
      (∀ a₁ b₁ : Index, normalTraceFreeHessianSchouten (g_aux_B p ε) (σ_B p ε) x a₁ b₁ = 0) ∧
      normalTractorScaleChange (g_aux_B p ε) (fun y => (σ_B p ε y)⁻¹) x (I_B p ε x) = trI (ε * a.label p) := by
    intro p hp ε hε x hχin hJdet hσne hχan hσan
    have hε_Tb : ε ∈ Metric.closedBall (0 : ℂ) W.Tb := Metric.closedBall_subset_closedBall hTcTb.le hε
    have hEin : ∀ y ∈ Metric.ball (0 : Point) W.radius,
        (∀ a₁ b₁, AnalyticAt ℂ (fun z => W.metric p ε z a₁ b₁) y) ∧
        (W.metric p ε y).det ≠ 0 ∧
        (∀ a₁ b₁, W.metric p ε y a₁ b₁ = W.metric p ε y b₁ a₁) ∧
        ∀ a₁ b₁, generationRicci (W.metric p ε) y a₁ b₁ = (ε * a.label p) * W.metric p ε y a₁ b₁ := fun y hy => by
      have hm := (hWAll p (hBBase hp) ε hε_Tb).2.1.2.2 y hy
      exact ⟨hm.1, hm.2.1, hm.2.2.1, hm.2.2.2.1⟩
    exact asc_analytic_wholeSection_at hProp54 hJetCalc hχan hχin hJdet hEin hσan hσne
  -- Tube extraction over compact `closedBall 0 B.Tc` for every `p ∈ B.nearby`
  have hFiberTube : ∀ p ∈ B.nearby, ∃ (Vp : Set (GenerationParam k)) (rB : ℝ),
      IsOpen Vp ∧ p ∈ Vp ∧ Vp ⊆ B.nearby ∧ 0 < rB ∧ rB ≤ B.D.pointRadius ∧
      ∀ q ∈ Vp, ∀ ε ∈ Metric.closedBall (0 : ℂ) B.Tc, ∀ x ∈ Metric.ball (0 : MPt) rB,
        χ_B q ε x ∈ Metric.ball (0 : MPt) W.radius ∧
        (jacobian (χ_B q ε) x).det ≠ 0 ∧
        σ_B q ε x ≠ 0 ∧
        AnalyticAt ℂ (χ_B q ε) x ∧
        AnalyticAt ℂ (σ_B q ε) x ∧
        ∀ slot : Fin 6,
          AnalyticAt ℂ (fun v : GenerationParam k × ℂ × MPt => I_B v.1 v.2.1 v.2.2 slot) (q, ε, x) := by
    intro p hp
    have hcov : ∀ ε : ℂ, ∃ (Vp : Set (GenerationParam k)) (Wε : Set ℂ) (r : ℝ),
        ε ∈ Metric.closedBall (0 : ℂ) B.Tc →
        IsOpen Vp ∧ p ∈ Vp ∧ Vp ⊆ B.nearby ∧ IsOpen Wε ∧ ε ∈ Wε ∧
        0 < r ∧ r ≤ B.D.pointRadius ∧
        ∀ q ∈ Vp, ∀ ζ ∈ Wε, ∀ x ∈ Metric.ball (0 : MPt) r,
          χ_B q ζ x ∈ Metric.ball (0 : MPt) W.radius ∧
          (jacobian (χ_B q ζ) x).det ≠ 0 ∧ σ_B q ζ x ≠ 0 ∧
          AnalyticAt ℂ (χ_B q ζ) x ∧ AnalyticAt ℂ (σ_B q ζ) x ∧
          ∀ slot : Fin 6,
            AnalyticAt ℂ (fun v : GenerationParam k × ℂ × MPt => I_B v.1 v.2.1 v.2.2 slot) (q, ζ, x) := fun ε => by
      by_cases hε : ε ∈ Metric.closedBall (0 : ℂ) B.Tc
      · obtain ⟨Vp, Wε, r, h⟩ := hGoodBox p hp ε hε
        exact ⟨Vp, Wε, r, fun _ => h⟩
      · exact ⟨Set.univ, Set.univ, 1, fun h => absurd h hε⟩
    choose Vp Wε rε hspec using hcov
    have hcomp : IsCompact (Metric.closedBall (0 : ℂ) B.Tc) := isCompact_closedBall 0 B.Tc
    obtain ⟨s, hs⟩ := hcomp.elim_finite_subcover
      (fun ε : Metric.closedBall (0 : ℂ) B.Tc => Wε ε.1)
      (fun ε => (hspec ε.1 ε.2).2.2.2.1)
      (fun ε hε => Set.mem_iUnion.mpr ⟨⟨ε, hε⟩, (hspec ε hε).2.2.2.2.1⟩)
    let V0 : Set (GenerationParam k) := (⋂ ε ∈ s, Vp ε.1) ∩ B.nearby
    have hV0_open : IsOpen V0 :=
      (isOpen_biInter_finset fun ε _ => (hspec ε.1 ε.2).1).inter hBOpen
    have hp_V0 : p ∈ V0 := ⟨Set.mem_iInter₂.mpr fun ε _ => (hspec ε.1 ε.2).2.1, hp⟩
    let rB : ℝ := s.inf' (by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      have h0mem : (0 : ℂ) ∈ Metric.closedBall (0 : ℂ) B.Tc :=
        Metric.mem_closedBall_self (zero_lt_one.trans hTc1).le
      have h0in := hs h0mem
      simp [hempty] at h0in) (fun ε => rε ε.1)
    have hrB_pos : 0 < rB :=
      (Finset.lt_inf'_iff _).mpr fun ε _ => (hspec ε.1 ε.2).2.2.2.2.2.1
    have hrB_le : rB ≤ B.D.pointRadius := by
      have hne : s.Nonempty := by
        by_contra hempty
        rw [Finset.not_nonempty_iff_eq_empty] at hempty
        have h0in := hs (Metric.mem_closedBall_self (zero_lt_one.trans hTc1).le)
        simp [hempty] at h0in
      obtain ⟨ε₀, hε₀⟩ := hne
      exact (Finset.inf'_le (fun ε : Metric.closedBall (0 : ℂ) B.Tc => rε ε.1) hε₀).trans
        (hspec ε₀.1 ε₀.2).2.2.2.2.2.2.1
    refine ⟨V0, rB, hV0_open, hp_V0, Set.inter_subset_right, hrB_pos, hrB_le, ?_⟩
    intro q hq ε hε x hx
    obtain ⟨ε₀, hε₀s, hεW⟩ := Set.mem_iUnion₂.mp (hs hε)
    have hqV : q ∈ Vp ε₀.1 := Set.mem_iInter₂.mp hq.1 ε₀ hε₀s
    have hxr : x ∈ Metric.ball (0 : MPt) (rε ε₀.1) :=
      Metric.ball_subset_ball (Finset.inf'_le (fun u : Metric.closedBall (0 : ℂ) B.Tc => rε u.1) hε₀s) hx
    exact (hspec ε₀.1 ε₀.2).2.2.2.2.2.2.2 q hqV ε hεW x hxr
  constructor
  · -- Clause (1a)
    intro p hp
    obtain ⟨Vp, rB, _, hpV, _, hrB_pos, hrB_le, hTub⟩ := hFiberTube p hp
    refine ⟨rB, hrB_pos, hrB_le, ?_, ?_⟩
    · intro ε hε
      have hBpe := hBAll p hp ε hε
      have hσ0 : σ_B p ε 0 = 1 := by
        have hLCN := hBpe.2.2.1
        rcases hw : W.ray p ε with ⟨_, _, _, _, _, _, _, _, _, _, _⟩
        rcases hb : B.ray p ε with ⟨_, _, _, _, _, _, _, _, _, _, _⟩
        rw [hw, hb] at hLCN
        exact (hLCN.2.2 0 (Metric.mem_ball_self hPtPos)).2.2.2.1 rfl
      refine ⟨hσ0, fun x hx => ?_, fun i z x_ray hx0 hxd hjet => ?_⟩
      · obtain ⟨h1, h2, h3, h4, h5, _⟩ := hTub p hpV ε hε x hx
        exact hWholeAt p hp ε hε x h1 h2 h3 h4 h5
      · obtain ⟨h1, h2, h3, h4, h5, _⟩ := hTub p hpV ε hε (x_ray 0) hx0
        have hw := hWholeAt p hp ε hε (x_ray 0) h1 h2 h3 h4 h5
        have h0 := congrFun hjet 0
        have h1' := congrFun hjet 1
        dsimp only [opticalCauchyJet] at h0 h1'
        refine ⟨h0, ?_⟩
        rw [h1', hw.2.2.2.1 (deriv x_ray 0)]
        have hcomp : HasDerivAt (σ_B p ε ∘ x_ray) (fderiv ℂ (σ_B p ε) (x_ray 0) (deriv x_ray 0)) 0 :=
          h5.differentiableAt.hasFDerivAt.comp_hasDerivAt 0 hxd.hasDerivAt
        exact hcomp.deriv
    · intro x hx slot
      have hAn : AnalyticOnNhd ℂ (fun ε => I_B p ε x slot) (Metric.closedBall (0 : ℂ) B.Tc) :=
        fun ε hε => asc_eps_slice_analyticAt ((hTub p hpV ε hε x hx).2.2.2.2.2 slot)
      have hdiff : DifferentiableOn ℂ (fun ε => I_B p ε x slot) (Metric.ball 0 B.Tc) :=
        (hAn.mono Metric.ball_subset_closedBall).differentiableOn
      have h1 : ‖(1 : ℂ)‖ < B.Tc := by rw [norm_one]; exact hTc1
      exact ⟨hAn, by simpa only [one_pow, one_smul] using hHasSum ℂ (fun ε => I_B p ε x slot) B.Tc 1 hdiff h1⟩
  · -- Clause (1b): Uniform `U_B ⊇ a.retained`, `rUnif`, and uniform bound `M_I`
    have hRetCov : ∀ p : a.retained, ∃ (Vp : Set (GenerationParam k)) (rB : ℝ),
        IsOpen Vp ∧ p.1 ∈ Vp ∧ Vp ⊆ B.nearby ∧ 0 < rB ∧ rB ≤ B.D.pointRadius ∧
        ∀ q ∈ Vp, ∀ ε ∈ Metric.closedBall (0 : ℂ) B.Tc, ∀ x ∈ Metric.ball (0 : MPt) rB,
          χ_B q ε x ∈ Metric.ball (0 : MPt) W.radius ∧
          (jacobian (χ_B q ε) x).det ≠ 0 ∧ σ_B q ε x ≠ 0 ∧
          AnalyticAt ℂ (χ_B q ε) x ∧ AnalyticAt ℂ (σ_B q ε) x ∧
          ∀ slot : Fin 6,
            AnalyticAt ℂ (fun v : GenerationParam k × ℂ × MPt => I_B v.1 v.2.1 v.2.2 slot) (q, ε, x) :=
      fun p => hFiberTube p.1 (hBRet p.2)
    choose Vret rret hretSpec using hRetCov
    obtain ⟨s, hs⟩ := ha.2.1.elim_finite_subcover
      (fun p : a.retained => Vret p)
      (fun p => (hretSpec p).1)
      (fun p hp => Set.mem_iUnion.mpr ⟨⟨p, hp⟩, (hretSpec ⟨p, hp⟩).2.1⟩)
    have hs_ne : s.Nonempty := by
      obtain ⟨p₀, hp₀⟩ := ha.2.2.1
      obtain ⟨q, hqs, _⟩ := Set.mem_iUnion₂.mp (hs hp₀)
      exact ⟨q, hqs⟩
    let U_B : Set (GenerationParam k) := (⋃ p ∈ s, Vret p) ∩ B.nearby
    have hUB_open : IsOpen U_B :=
      (isOpen_biUnion fun p _ => (hretSpec p).1).inter hBOpen
    have hUB_ret : a.retained ⊆ U_B := fun p hp => ⟨hs hp, hBRet hp⟩
    let rUnif0 : ℝ := s.inf' hs_ne rret
    have hr0_pos : 0 < rUnif0 := (Finset.lt_inf'_iff hs_ne).mpr fun p _ => (hretSpec p).2.2.2.1
    have hr0_le : rUnif0 ≤ B.D.pointRadius := by
      obtain ⟨p₀, hp₀⟩ := hs_ne
      exact (Finset.inf'_le rret hp₀).trans (hretSpec p₀).2.2.2.2.1
    have hUnifGood : ∀ p ∈ U_B, ∀ ε ∈ Metric.closedBall (0 : ℂ) B.Tc, ∀ x ∈ Metric.ball (0 : MPt) rUnif0,
        χ_B p ε x ∈ Metric.ball (0 : MPt) W.radius ∧
        (jacobian (χ_B p ε) x).det ≠ 0 ∧ σ_B p ε x ≠ 0 ∧
        AnalyticAt ℂ (χ_B p ε) x ∧ AnalyticAt ℂ (σ_B p ε) x ∧
        ∀ slot : Fin 6,
          AnalyticAt ℂ (fun v : GenerationParam k × ℂ × MPt => I_B v.1 v.2.1 v.2.2 slot) (p, ε, x) := by
      intro p hp ε hε x hx
      obtain ⟨p₀, hp₀s, hpV⟩ := Set.mem_iUnion₂.mp hp.1
      have hxr : x ∈ Metric.ball (0 : MPt) (rret p₀) :=
        Metric.ball_subset_ball (Finset.inf'_le rret hp₀s) hx
      exact (hretSpec p₀).2.2.2.2.2 p hpV ε hε x hxr
    let rUnif : ℝ := rUnif0 / 2
    have hrUnif_pos : 0 < rUnif := half_pos hr0_pos
    have hrUnif_lt : rUnif < rUnif0 := half_lt_self hr0_pos
    have hrUnif_le : rUnif ≤ B.D.pointRadius := hrUnif_lt.le.trans hr0_le
    have hK_comp : IsCompact (a.retained ×ˢ (Metric.closedBall (0 : ℂ) B.Tc ×ˢ Metric.closedBall (0 : MPt) rUnif)) :=
      ha.2.1.prod ((isCompact_closedBall 0 B.Tc).prod (isCompact_closedBall 0 rUnif))
    have hK_sub : a.retained ×ˢ (Metric.closedBall (0 : ℂ) B.Tc ×ˢ Metric.closedBall (0 : MPt) rUnif) ⊆
        U_B ×ˢ (Metric.closedBall (0 : ℂ) B.Tc ×ˢ Metric.ball (0 : MPt) rUnif0) := by
      rintro ⟨p, ε, x⟩ ⟨hp, hε, hx⟩
      exact ⟨hUB_ret hp, hε, Metric.closedBall_subset_ball hrUnif_lt hx⟩
    have hSumCont : ContinuousOn
        (fun v : GenerationParam k × ℂ × MPt => ∑ slot : Fin 6, ‖I_B v.1 v.2.1 v.2.2 slot‖)
        (a.retained ×ˢ (Metric.closedBall (0 : ℂ) B.Tc ×ˢ Metric.closedBall (0 : MPt) rUnif)) := by
      refine continuousOn_finsetSum Finset.univ fun slot _ => ?_
      exact ContinuousOn.norm fun v hv =>
        ((hUnifGood v.1 (hK_sub hv).1 v.2.1 (hK_sub hv).2.1 v.2.2 (hK_sub hv).2.2).2.2.2.2.2 slot).continuousAt.continuousWithinAt
    obtain ⟨M₀, hM₀⟩ := hK_comp.exists_bound_of_continuousOn hSumCont
    let M_I : ℝ := max 0 M₀
    have hMI_nonneg : 0 ≤ M_I := le_max_left _ _
    have hMI_bd : ∀ p ∈ a.retained, ∀ ε : ℂ, ‖ε‖ = B.Tc → ∀ x ∈ Metric.ball (0 : MPt) rUnif, ∀ slot : Fin 6,
        ‖I_B p ε x slot‖ ≤ M_I := by
      intro p hp ε hε x hx slot
      have hv : (p, ε, x) ∈ a.retained ×ˢ (Metric.closedBall (0 : ℂ) B.Tc ×ˢ Metric.closedBall (0 : MPt) rUnif) :=
        ⟨hp, by rw [Metric.mem_closedBall, dist_zero_right, hε], Metric.ball_subset_closedBall hx⟩
      have h1 : ‖I_B p ε x slot‖ ≤ ∑ j : Fin 6, ‖I_B p ε x j‖ :=
        Finset.single_le_sum (fun j _ => norm_nonneg _) (Finset.mem_univ slot)
      have h2 : ∑ j : Fin 6, ‖I_B p ε x j‖ ≤ M₀ := by
        have h3 := hM₀ (p, ε, x) hv
        rwa [Real.norm_of_nonneg (Finset.sum_nonneg fun j _ => norm_nonneg _)] at h3
      exact (h1.trans h2).trans (le_max_right 0 M₀)
    refine ⟨U_B, rUnif, M_I, hUB_open, hUB_ret, Set.inter_subset_right, hrUnif_pos, hrUnif_le, hMI_nonneg,
      fun slot v hv => (hUnifGood v.1 hv.1 v.2.1 hv.2.1 v.2.2 (Metric.ball_subset_ball hrUnif_lt.le hv.2.2)).2.2.2.2.2 slot,
      fun p hp ε hε x hx => ?_, hMI_bd, ?_⟩
    · obtain ⟨h1, h2, h3, h4, h5, _⟩ := hUnifGood p hp ε hε x (Metric.ball_subset_ball hrUnif_lt.le hx)
      have hw := hWholeAt p hp.2 ε hε x h1 h2 h3 h4 h5
      exact ⟨hw.1, hw.2.1, hw.2.2.2.2.1⟩
    · intro Tstar hTs1 hTsTc p hp x hx slot
      have hAn : AnalyticOnNhd ℂ (fun ε => I_B p ε x slot) (Metric.closedBall (0 : ℂ) B.Tc) :=
        fun ε hε => asc_eps_slice_analyticAt ((hUnifGood p (hUB_ret hp) ε hε x (Metric.ball_subset_ball hrUnif_lt.le hx)).2.2.2.2.2 slot)
      have hdiff : DifferentiableOn ℂ (fun ε => I_B p ε x slot) (Metric.ball 0 B.Tc) :=
        (hAn.mono Metric.ball_subset_closedBall).differentiableOn
      have hcont : ContinuousOn (fun ε => I_B p ε x slot) (Metric.closedBall 0 B.Tc) := hAn.continuousOn
      obtain ⟨hsum, htail⟩ := hTail ℂ (fun ε => I_B p ε x slot) B.Tc Tstar M_I hTs1 hTsTc hdiff hcont
        (fun ε hε => hMI_bd p hp ε hε x hx slot)
      refine ⟨hsum, fun N => ?_⟩
      rw [hValOne N (fun ε => I_B p ε x slot)]
      exact htail N

/-! ### Part 5: `jetTrunc N` Propagation Through Derivatives, Inverses, Connection, Ricci, and Prolongation -/

private theorem asc_jetTrunc_coordPartial_eq
    (hJetCalc : T_5_ft14_step_jet_calculus_v1)
    {N : ℕ} {r : ℝ} {x : Point} (_hr : 0 < r) (hx : x ∈ Metric.ball (0 : Point) r)
    {F G : ℂ × Point → ℂ}
    (hF : ∀ y ∈ Metric.ball (0 : Point) r, AnalyticAt ℂ F (0, y))
    (hG : ∀ y ∈ Metric.ball (0 : Point) r, AnalyticAt ℂ G (0, y))
    (hEq : ∀ y ∈ Metric.ball (0 : Point) r,
      jetTrunc N (fun ε => F (ε, y)) = jetTrunc N (fun ε => G (ε, y)))
    (a : Index) :
    jetTrunc N (fun ε => coordPartial a (fun y => F (ε, y)) x) =
      jetTrunc N (fun ε => coordPartial a (fun y => G (ε, y)) x) := by
  let L : ℂ → Point := fun t => x + t • Pi.single a 1
  have hL_an : AnalyticAt ℂ L 0 :=
    analyticAt_const.fun_add (analyticAt_id.smul analyticAt_const)
  have hL0 : L 0 = x := by simp [L]
  have hL_deriv : HasDerivAt L (Pi.single a 1) 0 := by
    have h1 : HasDerivAt (fun t : ℂ => t • (Pi.single a (1 : ℂ) : Point)) ((1 : ℂ) • Pi.single a 1) 0 :=
      (hasDerivAt_id (0 : ℂ)).smul_const (Pi.single a 1)
    simpa [L, one_smul] using h1.const_add x
  let fL : ℂ × ℂ → ℂ := fun u => F (u.1, L u.2)
  let gL : ℂ × ℂ → ℂ := fun u => G (u.1, L u.2)
  have hfst_cc : AnalyticAt ℂ (fun u : ℂ × ℂ => u.1) ((0 : ℂ), (0 : ℂ)) := analyticAt_fst
  have hL_snd : AnalyticAt ℂ (fun u : ℂ × ℂ => L u.2) ((0 : ℂ), (0 : ℂ)) :=
    AnalyticAt.comp_of_eq (g := L) (f := fun u : ℂ × ℂ => u.2) hL_an analyticAt_snd rfl
  have hfL_an : AnalyticAt ℂ fL ((0 : ℂ), (0 : ℂ)) :=
    (hF x hx).comp_of_eq (hfst_cc.prod hL_snd) (Prod.ext (rfl : (0 : ℂ) = 0) hL0)
  have hgL_an : AnalyticAt ℂ gL ((0 : ℂ), (0 : ℂ)) :=
    (hG x hx).comp_of_eq (hfst_cc.prod hL_snd) (Prod.ext (rfl : (0 : ℂ) = 0) hL0)
  have hL_ev : ∀ᶠ t in 𝓝 (0 : ℂ), L t ∈ Metric.ball (0 : Point) r :=
    hL_an.continuousAt.eventually (by rw [hL0]; exact isOpen_ball.mem_nhds hx)
  have hderiv_eq : jetTrunc N (fun ε => deriv (fun t => fL (ε, t)) 0) =
      jetTrunc N (fun ε => deriv (fun t => gL (ε, t)) 0) :=
    hJetCalc.2.1.2.2.2.1 N hfL_an hgL_an (hL_ev.mono fun t ht => hEq (L t) ht)
  have hF_germ : (fun ε => coordPartial a (fun y => F (ε, y)) x) =ᶠ[𝓝 (0 : ℂ)]
      fun ε => deriv (fun t => fL (ε, t)) 0 := by
    have hFx_ev : ∀ᶠ ε in 𝓝 (0 : ℂ), AnalyticAt ℂ F (ε, x) :=
      (continuousAt_id.prodMk continuousAt_const).eventually (hF x hx).eventually_analyticAt
    filter_upwards [hFx_ev] with ε hε
    have hs : DifferentiableAt ℂ (fun y => F (ε, y)) x := (asc_analyticAt_spatial_slice hε).differentiableAt
    rw [ActualSpinTaylor.coordPartial_eq_fderiv _ x hs a]
    have hcomp : HasDerivAt (fun t => F (ε, L t)) (fderiv ℂ (fun y => F (ε, y)) x (Pi.single a 1)) 0 :=
      (by simpa [hL0] using hs.hasFDerivAt : HasFDerivAt (fun y => F (ε, y)) _ (L 0)).comp_hasDerivAt 0 hL_deriv
    exact hcomp.deriv.symm
  have hG_germ : (fun ε => coordPartial a (fun y => G (ε, y)) x) =ᶠ[𝓝 (0 : ℂ)]
      fun ε => deriv (fun t => gL (ε, t)) 0 := by
    have hGx_ev : ∀ᶠ ε in 𝓝 (0 : ℂ), AnalyticAt ℂ G (ε, x) :=
      (continuousAt_id.prodMk continuousAt_const).eventually (hG x hx).eventually_analyticAt
    filter_upwards [hGx_ev] with ε hε
    have hs : DifferentiableAt ℂ (fun y => G (ε, y)) x := (asc_analyticAt_spatial_slice hε).differentiableAt
    rw [ActualSpinTaylor.coordPartial_eq_fderiv _ x hs a]
    have hcomp : HasDerivAt (fun t => G (ε, L t)) (fderiv ℂ (fun y => G (ε, y)) x (Pi.single a 1)) 0 :=
      (by simpa [hL0] using hs.hasFDerivAt : HasFDerivAt (fun y => G (ε, y)) _ (L 0)).comp_hasDerivAt 0 hL_deriv
    exact hcomp.deriv.symm
  rw [hJetCalc.1.2.1 N hF_germ, hJetCalc.1.2.1 N hG_germ]
  exact hderiv_eq

private theorem asc_jetTrunc_matrix_inv_eq
    (hJetCalc : T_5_ft14_step_jet_calculus_v1)
    {N : ℕ} {A B : ℂ → Matrix Index Index ℂ}
    (hA : ∀ i j, AnalyticAt ℂ (fun ε => A ε i j) 0)
    (hB : ∀ i j, AnalyticAt ℂ (fun ε => B ε i j) 0)
    (hAdet : (A 0).det ≠ 0)
    (hEq : ∀ i j, jetTrunc N (fun ε => A ε i j) = jetTrunc N (fun ε => B ε i j)) :
    ∀ i j, jetTrunc N (fun ε => (A ε)⁻¹ i j) = jetTrunc N (fun ε => (B ε)⁻¹ i j) := by
  have hAB0 : A 0 = B 0 := by
    ext i j
    have h0 := (hJetCalc.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1 N _ _).mp (hEq i j) 0 (Nat.zero_le N)
    simpa [ampTaylorCoeff] using h0
  have hBdet : (B 0).det ≠ 0 := by rwa [← hAB0]
  have hAinv : ∀ i j, AnalyticAt ℂ (fun ε => (A ε)⁻¹ i j) 0 :=
    fun i j => AnalyticMatrixInverse.analyticAt_inverse_component A hA hAdet i j
  have hBinv : ∀ i j, AnalyticAt ℂ (fun ε => (B ε)⁻¹ i j) 0 :=
    fun i j => AnalyticMatrixInverse.analyticAt_inverse_component B hB hBdet i j
  let JA : Matrix Index Index (JetAlgebra N) := fun i j => jetTrunc N (fun ε => A ε i j)
  let JB : Matrix Index Index (JetAlgebra N) := fun i j => jetTrunc N (fun ε => B ε i j)
  let JAi : Matrix Index Index (JetAlgebra N) := fun i j => jetTrunc N (fun ε => (A ε)⁻¹ i j)
  let JBi : Matrix Index Index (JetAlgebra N) := fun i j => jetTrunc N (fun ε => (B ε)⁻¹ i j)
  have hJA_eq_JB : JA = JB := by ext i j; exact hEq i j
  have hleft : JAi * JA = 1 := by
    ext i j
    rw [Matrix.mul_apply]
    have hsum := hJetCalc.1.2.2.2.2.2.2.2.2.2.1 N Finset.univ
      (fun k ε => (A ε)⁻¹ i k * A ε k j) fun k _ => (hAinv i k).fun_mul (hA k j)
    have hprod : ∀ k, jetTrunc N (fun ε => (A ε)⁻¹ i k) * jetTrunc N (fun ε => A ε k j) =
        jetTrunc N (fun ε => (A ε)⁻¹ i k * A ε k j) := fun k =>
      (hJetCalc.1.2.2.2.2.2.2.1 N (hAinv i k) (hA k j)).symm
    change (∑ k : Index, jetTrunc N (fun ε => (A ε)⁻¹ i k) * jetTrunc N (fun ε => A ε k j)) =
      (1 : Matrix Index Index (JetAlgebra N)) i j
    simp_rw [hprod]
    rw [← hsum]
    have hev : (fun ε => ∑ k : Index, (A ε)⁻¹ i k * A ε k j) =ᶠ[𝓝 (0 : ℂ)]
        fun _ => (1 : Matrix Index Index ℂ) i j := by
      filter_upwards [(AnalyticMatrixInverse.analyticAt_det A hA).continuousAt.eventually_ne hAdet] with ε hε
      have hm := Matrix.nonsing_inv_mul (A ε) (isUnit_iff_ne_zero.mpr hε)
      exact congrFun (congrFun hm i) j
    rw [hJetCalc.1.2.1 N hev, hJetCalc.1.2.2.1 N]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  have hright : JB * JBi = 1 := by
    ext i j
    rw [Matrix.mul_apply]
    have hsum := hJetCalc.1.2.2.2.2.2.2.2.2.2.1 N Finset.univ
      (fun k ε => B ε i k * (B ε)⁻¹ k j) fun k _ => (hB i k).fun_mul (hBinv k j)
    have hprod : ∀ k, jetTrunc N (fun ε => B ε i k) * jetTrunc N (fun ε => (B ε)⁻¹ k j) =
        jetTrunc N (fun ε => B ε i k * (B ε)⁻¹ k j) := fun k =>
      (hJetCalc.1.2.2.2.2.2.2.1 N (hB i k) (hBinv k j)).symm
    change (∑ k : Index, jetTrunc N (fun ε => B ε i k) * jetTrunc N (fun ε => (B ε)⁻¹ k j)) =
      (1 : Matrix Index Index (JetAlgebra N)) i j
    simp_rw [hprod]
    rw [← hsum]
    have hev : (fun ε => ∑ k : Index, B ε i k * (B ε)⁻¹ k j) =ᶠ[𝓝 (0 : ℂ)]
        fun _ => (1 : Matrix Index Index ℂ) i j := by
      filter_upwards [(AnalyticMatrixInverse.analyticAt_det B hB).continuousAt.eventually_ne hBdet] with ε hε
      have hm := Matrix.mul_nonsing_inv (B ε) (isUnit_iff_ne_zero.mpr hε)
      exact congrFun (congrFun hm i) j
    rw [hJetCalc.1.2.1 N hev, hJetCalc.1.2.2.1 N]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  have hinv_eq : JAi = JBi := by
    calc JAi = JAi * 1 := (Matrix.mul_one JAi).symm
      _ = JAi * (JB * JBi) := by rw [hright]
      _ = (JAi * JA) * JBi := by rw [← Matrix.mul_assoc, ← hJA_eq_JB]
      _ = 1 * JBi := by rw [hleft]
      _ = JBi := Matrix.one_mul JBi
  intro i j
  exact congrFun (congrFun hinv_eq i) j

private theorem asc_jetTrunc_prolongation_eq
    (hJetCalc : T_5_ft14_step_jet_calculus_v1)
    {N : ℕ} {r : ℝ} (hr : 0 < r)
    {g₁ g₂ : ℂ → MetricField} {σ₁ σ₂ : ℂ → Point → ℂ}
    (hg₁ : ∀ y ∈ Metric.ball (0 : Point) r, ∀ a b, AnalyticAt ℂ (fun u : ℂ × Point => g₁ u.1 u.2 a b) (0, y))
    (hg₂ : ∀ y ∈ Metric.ball (0 : Point) r, ∀ a b, AnalyticAt ℂ (fun u : ℂ × Point => g₂ u.1 u.2 a b) (0, y))
    (hdet₁ : ∀ y ∈ Metric.ball (0 : Point) r, (g₁ 0 y).det ≠ 0)
    (hdet₂ : ∀ y ∈ Metric.ball (0 : Point) r, (g₂ 0 y).det ≠ 0)
    (hσ₁ : ∀ y ∈ Metric.ball (0 : Point) r, AnalyticAt ℂ (fun u : ℂ × Point => σ₁ u.1 u.2) (0, y))
    (hσ₂ : ∀ y ∈ Metric.ball (0 : Point) r, AnalyticAt ℂ (fun u : ℂ × Point => σ₂ u.1 u.2) (0, y))
    (hg_eq : ∀ y ∈ Metric.ball (0 : Point) r, ∀ a b,
      jetTrunc N (fun ε => g₁ ε y a b) = jetTrunc N (fun ε => g₂ ε y a b))
    (hσ_eq : ∀ y ∈ Metric.ball (0 : Point) r,
      jetTrunc N (fun ε => σ₁ ε y) = jetTrunc N (fun ε => σ₂ ε y)) :
    ∀ x ∈ Metric.ball (0 : Point) r,
      (∀ a : Index, jetTrunc N (fun ε => normalGradient (g₁ ε) (σ₁ ε) x a) =
        jetTrunc N (fun ε => normalGradient (g₂ ε) (σ₂ ε) x a)) ∧
      jetTrunc N (fun ε => normalProlongationRho (g₁ ε) (σ₁ ε) x) =
        jetTrunc N (fun ε => normalProlongationRho (g₂ ε) (σ₂ ε) x) ∧
      (∀ q : Fin 6, jetTrunc N (fun ε => normalProlongationI (g₁ ε) (σ₁ ε) x q) =
        jetTrunc N (fun ε => normalProlongationI (g₂ ε) (σ₂ ε) x q)) ∧
      jetTrunc N (fun ε => normalProlongationLambda (g₁ ε) (σ₁ ε) x) =
        jetTrunc N (fun ε => normalProlongationLambda (g₂ ε) (σ₂ ε) x) := by
  have hinv_an₁ : ∀ y ∈ Metric.ball (0 : Point) r, ∀ a b,
      AnalyticAt ℂ (fun u : ℂ × Point => (g₁ u.1 u.2)⁻¹ a b) (0, y) := fun y hy a b =>
    GenericAnalyticGeodesic.analyticAt_inverse_component g₁ (hg₁ y hy) (hdet₁ y hy) a b
  have hinv_an₂ : ∀ y ∈ Metric.ball (0 : Point) r, ∀ a b,
      AnalyticAt ℂ (fun u : ℂ × Point => (g₂ u.1 u.2)⁻¹ a b) (0, y) := fun y hy a b =>
    GenericAnalyticGeodesic.analyticAt_inverse_component g₂ (hg₂ y hy) (hdet₂ y hy) a b
  have hinv_eq : ∀ y ∈ Metric.ball (0 : Point) r, ∀ a b,
      jetTrunc N (fun ε => (g₁ ε y)⁻¹ a b) = jetTrunc N (fun ε => (g₂ ε y)⁻¹ a b) := fun y hy =>
    asc_jetTrunc_matrix_inv_eq hJetCalc
      (fun a b => asc_analyticAt_param_slice (f := fun ε z => g₁ ε z a b) (hg₁ y hy a b))
      (fun a b => asc_analyticAt_param_slice (f := fun ε z => g₂ ε z a b) (hg₂ y hy a b))
      (hdet₁ y hy) (hg_eq y hy)
  have hdg_eq : ∀ y ∈ Metric.ball (0 : Point) r, ∀ c a b,
      jetTrunc N (fun ε => coordPartial c (fun z => g₁ ε z a b) y) =
        jetTrunc N (fun ε => coordPartial c (fun z => g₂ ε z a b) y) := fun y hy c a b =>
    asc_jetTrunc_coordPartial_eq hJetCalc hr hy (fun z hz => hg₁ z hz a b) (fun z hz => hg₂ z hz a b)
      (fun z hz => hg_eq z hz a b) c
  have hdσ_eq : ∀ y ∈ Metric.ball (0 : Point) r, ∀ c,
      jetTrunc N (fun ε => coordPartial c (σ₁ ε) y) =
        jetTrunc N (fun ε => coordPartial c (σ₂ ε) y) := fun y hy c =>
    asc_jetTrunc_coordPartial_eq hJetCalc hr hy hσ₁ hσ₂ hσ_eq c
  have hdg_an₁ : ∀ y ∈ Metric.ball (0 : Point) r, ∀ c a b,
      AnalyticAt ℂ (fun u : ℂ × Point => coordPartial c (fun z => g₁ u.1 z a b) u.2) (0, y) := fun y hy c a b =>
    analyticAt_coordinatePartial (hg₁ y hy a b) c
  have hdg_an₂ : ∀ y ∈ Metric.ball (0 : Point) r, ∀ c a b,
      AnalyticAt ℂ (fun u : ℂ × Point => coordPartial c (fun z => g₂ u.1 z a b) u.2) (0, y) := fun y hy c a b =>
    analyticAt_coordinatePartial (hg₂ y hy a b) c
  have hdσ_an₁ : ∀ y ∈ Metric.ball (0 : Point) r, ∀ c,
      AnalyticAt ℂ (fun u : ℂ × Point => coordPartial c (σ₁ u.1) u.2) (0, y) := fun y hy c =>
    analyticAt_coordinatePartial (hσ₁ y hy) c
  have hdσ_an₂ : ∀ y ∈ Metric.ball (0 : Point) r, ∀ c,
      AnalyticAt ℂ (fun u : ℂ × Point => coordPartial c (σ₂ u.1) u.2) (0, y) := fun y hy c =>
    analyticAt_coordinatePartial (hσ₂ y hy) c
  have hconn_an₁ : ∀ y ∈ Metric.ball (0 : Point) r, ∀ a b m,
      AnalyticAt ℂ (fun u : ℂ × Point => connection (g₁ u.1) (ordinaryMetricInverse (g₁ u.1)) u.2 a b m) (0, y) :=
    fun y hy => GenericAnalyticGeodesic.analyticAt_connection_joint g₁ (hg₁ y hy) (hdet₁ y hy)
  have hconn_an₂ : ∀ y ∈ Metric.ball (0 : Point) r, ∀ a b m,
      AnalyticAt ℂ (fun u : ℂ × Point => connection (g₂ u.1) (ordinaryMetricInverse (g₂ u.1)) u.2 a b m) (0, y) :=
    fun y hy => GenericAnalyticGeodesic.analyticAt_connection_joint g₂ (hg₂ y hy) (hdet₂ y hy)
  have hconn_eq : ∀ y ∈ Metric.ball (0 : Point) r, ∀ a b m,
      jetTrunc N (fun ε => connection (g₁ ε) (ordinaryMetricInverse (g₁ ε)) y a b m) =
        jetTrunc N (fun ε => connection (g₂ ε) (ordinaryMetricInverse (g₂ ε)) y a b m) := by
    intro y hy a b m
    have hinv_p₁ : ∀ d, AnalyticAt ℂ (fun ε => (g₁ ε y)⁻¹ m d) 0 := fun d =>
      asc_analyticAt_param_slice (f := fun ε z => (g₁ ε z)⁻¹ m d) (hinv_an₁ y hy m d)
    have hinv_p₂ : ∀ d, AnalyticAt ℂ (fun ε => (g₂ ε y)⁻¹ m d) 0 := fun d =>
      asc_analyticAt_param_slice (f := fun ε z => (g₂ ε z)⁻¹ m d) (hinv_an₂ y hy m d)
    have hdg_p₁ : ∀ c i j, AnalyticAt ℂ (fun ε => coordPartial c (fun z => g₁ ε z i j) y) 0 := fun c i j =>
      asc_analyticAt_param_slice (f := fun ε z => coordPartial c (fun w => g₁ ε w i j) z) (hdg_an₁ y hy c i j)
    have hdg_p₂ : ∀ c i j, AnalyticAt ℂ (fun ε => coordPartial c (fun z => g₂ ε z i j) y) 0 := fun c i j =>
      asc_analyticAt_param_slice (f := fun ε z => coordPartial c (fun w => g₂ ε w i j) z) (hdg_an₂ y hy c i j)
    have h1_def : (fun ε => connection (g₁ ε) (ordinaryMetricInverse (g₁ ε)) y a b m) =
        fun ε => ∑ d : Index, (g₁ ε y)⁻¹ m d *
          ((coordPartial a (fun z => g₁ ε z b d) y + coordPartial b (fun z => g₁ ε z a d) y -
            coordPartial d (fun z => g₁ ε z a b) y) * (2 : ℂ)⁻¹) := by
      funext ε
      unfold connection ordinaryMetricInverse Matrix.mulVec dotProduct CoordinateCurvature.lowerConnection metricFirst
      refine Finset.sum_congr rfl fun d _ => by dsimp only; rw [div_eq_mul_inv]
    have h2_def : (fun ε => connection (g₂ ε) (ordinaryMetricInverse (g₂ ε)) y a b m) =
        fun ε => ∑ d : Index, (g₂ ε y)⁻¹ m d *
          ((coordPartial a (fun z => g₂ ε z b d) y + coordPartial b (fun z => g₂ ε z a d) y -
            coordPartial d (fun z => g₂ ε z a b) y) * (2 : ℂ)⁻¹) := by
      funext ε
      unfold connection ordinaryMetricInverse Matrix.mulVec dotProduct CoordinateCurvature.lowerConnection metricFirst
      refine Finset.sum_congr rfl fun d _ => by dsimp only; rw [div_eq_mul_inv]
    rw [h1_def, h2_def,
      hJetCalc.1.2.2.2.2.2.2.2.2.2.1 N Finset.univ _ (fun d _ =>
        (hinv_p₁ d).fun_mul ((((hdg_p₁ a b d).fun_add (hdg_p₁ b a d)).fun_sub (hdg_p₁ d a b)).fun_mul analyticAt_const)),
      hJetCalc.1.2.2.2.2.2.2.2.2.2.1 N Finset.univ _ (fun d _ =>
        (hinv_p₂ d).fun_mul ((((hdg_p₂ a b d).fun_add (hdg_p₂ b a d)).fun_sub (hdg_p₂ d a b)).fun_mul analyticAt_const))]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [hJetCalc.1.2.2.2.2.2.2.1 N (hinv_p₁ d)
        ((((hdg_p₁ a b d).fun_add (hdg_p₁ b a d)).fun_sub (hdg_p₁ d a b)).fun_mul analyticAt_const),
      hJetCalc.1.2.2.2.2.2.2.1 N (hinv_p₂ d)
        ((((hdg_p₂ a b d).fun_add (hdg_p₂ b a d)).fun_sub (hdg_p₂ d a b)).fun_mul analyticAt_const),
      hinv_eq y hy m d,
      hJetCalc.1.2.2.2.2.2.2.1 N (((hdg_p₁ a b d).fun_add (hdg_p₁ b a d)).fun_sub (hdg_p₁ d a b)) analyticAt_const,
      hJetCalc.1.2.2.2.2.2.2.1 N (((hdg_p₂ a b d).fun_add (hdg_p₂ b a d)).fun_sub (hdg_p₂ d a b)) analyticAt_const,
      hJetCalc.1.2.2.2.2.2.2.2.2.1 N ((hdg_p₁ a b d).fun_add (hdg_p₁ b a d)) (hdg_p₁ d a b),
      hJetCalc.1.2.2.2.2.2.2.2.2.1 N ((hdg_p₂ a b d).fun_add (hdg_p₂ b a d)) (hdg_p₂ d a b),
      hJetCalc.1.2.2.2.2.2.1 N (hdg_p₁ a b d) (hdg_p₁ b a d),
      hJetCalc.1.2.2.2.2.2.1 N (hdg_p₂ a b d) (hdg_p₂ b a d),
      hdg_eq y hy a b d, hdg_eq y hy b a d, hdg_eq y hy d a b]
  have hgrad_an₁ : ∀ y ∈ Metric.ball (0 : Point) r, ∀ a,
      AnalyticAt ℂ (fun u : ℂ × Point => normalGradient (g₁ u.1) (σ₁ u.1) u.2 a) (0, y) :=
    fun y hy => (asc_joint_normalProlongation g₁ σ₁ (0, y) (hg₁ y hy) (hdet₁ y hy) (hσ₁ y hy)).1
  have hgrad_an₂ : ∀ y ∈ Metric.ball (0 : Point) r, ∀ a,
      AnalyticAt ℂ (fun u : ℂ × Point => normalGradient (g₂ u.1) (σ₂ u.1) u.2 a) (0, y) :=
    fun y hy => (asc_joint_normalProlongation g₂ σ₂ (0, y) (hg₂ y hy) (hdet₂ y hy) (hσ₂ y hy)).1
  have hgrad_eq : ∀ y ∈ Metric.ball (0 : Point) r, ∀ a,
      jetTrunc N (fun ε => normalGradient (g₁ ε) (σ₁ ε) y a) =
        jetTrunc N (fun ε => normalGradient (g₂ ε) (σ₂ ε) y a) := by
    intro y hy a
    have hg1_ev : (fun ε => normalGradient (g₁ ε) (σ₁ ε) y a) =ᶠ[𝓝 (0 : ℂ)]
        fun ε => ∑ j : Index, (g₁ ε y)⁻¹ a j * coordPartial j (σ₁ ε) y := by
      have hev : ∀ᶠ ε in 𝓝 (0 : ℂ), AnalyticAt ℂ (fun u : ℂ × Point => σ₁ u.1 u.2) (ε, y) :=
        (continuousAt_id.prodMk continuousAt_const).eventually (hσ₁ y hy).eventually_analyticAt
      filter_upwards [hev] with ε hε
      unfold normalGradient Matrix.mulVec dotProduct
      refine Finset.sum_congr rfl fun j _ => ?_
      congr 1; exact (ActualSpinTaylor.coordPartial_eq_fderiv _ y (asc_analyticAt_spatial_slice hε).differentiableAt j).symm
    have hg2_ev : (fun ε => normalGradient (g₂ ε) (σ₂ ε) y a) =ᶠ[𝓝 (0 : ℂ)]
        fun ε => ∑ j : Index, (g₂ ε y)⁻¹ a j * coordPartial j (σ₂ ε) y := by
      have hev : ∀ᶠ ε in 𝓝 (0 : ℂ), AnalyticAt ℂ (fun u : ℂ × Point => σ₂ u.1 u.2) (ε, y) :=
        (continuousAt_id.prodMk continuousAt_const).eventually (hσ₂ y hy).eventually_analyticAt
      filter_upwards [hev] with ε hε
      unfold normalGradient Matrix.mulVec dotProduct
      refine Finset.sum_congr rfl fun j _ => ?_
      congr 1; exact (ActualSpinTaylor.coordPartial_eq_fderiv _ y (asc_analyticAt_spatial_slice hε).differentiableAt j).symm
    have hinv_p₁ : ∀ j, AnalyticAt ℂ (fun ε => (g₁ ε y)⁻¹ a j) 0 := fun j =>
      asc_analyticAt_param_slice (f := fun ε z => (g₁ ε z)⁻¹ a j) (hinv_an₁ y hy a j)
    have hinv_p₂ : ∀ j, AnalyticAt ℂ (fun ε => (g₂ ε y)⁻¹ a j) 0 := fun j =>
      asc_analyticAt_param_slice (f := fun ε z => (g₂ ε z)⁻¹ a j) (hinv_an₂ y hy a j)
    have hdσ_p₁ : ∀ j, AnalyticAt ℂ (fun ε => coordPartial j (σ₁ ε) y) 0 := fun j =>
      asc_analyticAt_param_slice (f := fun ε z => coordPartial j (σ₁ ε) z) (hdσ_an₁ y hy j)
    have hdσ_p₂ : ∀ j, AnalyticAt ℂ (fun ε => coordPartial j (σ₂ ε) y) 0 := fun j =>
      asc_analyticAt_param_slice (f := fun ε z => coordPartial j (σ₂ ε) z) (hdσ_an₂ y hy j)
    rw [hJetCalc.1.2.1 N hg1_ev, hJetCalc.1.2.1 N hg2_ev,
      hJetCalc.1.2.2.2.2.2.2.2.2.2.1 N Finset.univ _ (fun j _ => (hinv_p₁ j).fun_mul (hdσ_p₁ j)),
      hJetCalc.1.2.2.2.2.2.2.2.2.2.1 N Finset.univ _ (fun j _ => (hinv_p₂ j).fun_mul (hdσ_p₂ j))]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hJetCalc.1.2.2.2.2.2.2.1 N (hinv_p₁ j) (hdσ_p₁ j),
      hJetCalc.1.2.2.2.2.2.2.1 N (hinv_p₂ j) (hdσ_p₂ j),
      hinv_eq y hy a j, hdσ_eq y hy j]
  have hdgrad_eq : ∀ y ∈ Metric.ball (0 : Point) r, ∀ i,
      jetTrunc N (fun ε => coordPartial i (fun z => normalGradient (g₁ ε) (σ₁ ε) z i) y) =
        jetTrunc N (fun ε => coordPartial i (fun z => normalGradient (g₂ ε) (σ₂ ε) z i) y) := fun y hy i =>
    asc_jetTrunc_coordPartial_eq hJetCalc hr hy (fun z hz => hgrad_an₁ z hz i) (fun z hz => hgrad_an₂ z hz i)
      (fun z hz => hgrad_eq z hz i) i
  have hlap_eq : ∀ y ∈ Metric.ball (0 : Point) r,
      jetTrunc N (fun ε => normalLaplacian (g₁ ε) (σ₁ ε) y) =
        jetTrunc N (fun ε => normalLaplacian (g₂ ε) (σ₂ ε) y) := by
    intro y hy
    have h1_ev : (fun ε => normalLaplacian (g₁ ε) (σ₁ ε) y) =ᶠ[𝓝 (0 : ℂ)]
        fun ε => ∑ i : Index, (coordPartial i (fun z => normalGradient (g₁ ε) (σ₁ ε) z i) y +
          ∑ a' : Index, ∑ b' : Index,
            connection (g₁ ε) (ordinaryMetricInverse (g₁ ε)) y a' b' i *
              (Pi.single i (1 : ℂ) : Point) a' * normalGradient (g₁ ε) (σ₁ ε) y b') := by
      have hall : ∀ᶠ ε in 𝓝 (0 : ℂ), ∀ i, AnalyticAt ℂ (fun u : ℂ × Point => normalGradient (g₁ u.1) (σ₁ u.1) u.2 i) (ε, y) :=
        Filter.eventually_all.mpr fun i =>
          (continuousAt_id.prodMk continuousAt_const).eventually (hgrad_an₁ y hy i).eventually_analyticAt
      filter_upwards [hall] with ε hε
      unfold normalLaplacian normalCovariantDerivative christoffelAction
      refine Finset.sum_congr rfl fun i _ => ?_
      change fderiv ℂ (normalGradient (g₁ ε) (σ₁ ε)) y (Pi.single i 1) i + _ = _
      congr 1
      have hgi : DifferentiableAt ℂ (normalGradient (g₁ ε) (σ₁ ε)) y :=
        (AnalyticAt.pi fun j => asc_analyticAt_spatial_slice (hε j)).differentiableAt
      have hp := (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Index => ℂ) i).hasFDerivAt.comp y hgi.hasFDerivAt
      have hf1 := congrArg (fun L : Point →L[ℂ] ℂ => L (Pi.single i 1)) hp.fderiv
      change fderiv ℂ (fun z => normalGradient (g₁ ε) (σ₁ ε) z i) y (Pi.single i 1) =
        fderiv ℂ (normalGradient (g₁ ε) (σ₁ ε)) y (Pi.single i 1) i at hf1
      rw [← hf1]
      exact (ActualSpinTaylor.coordPartial_eq_fderiv _ y (asc_analyticAt_spatial_slice (hε i)).differentiableAt i).symm
    have h2_ev : (fun ε => normalLaplacian (g₂ ε) (σ₂ ε) y) =ᶠ[𝓝 (0 : ℂ)]
        fun ε => ∑ i : Index, (coordPartial i (fun z => normalGradient (g₂ ε) (σ₂ ε) z i) y +
          ∑ a' : Index, ∑ b' : Index,
            connection (g₂ ε) (ordinaryMetricInverse (g₂ ε)) y a' b' i *
              (Pi.single i (1 : ℂ) : Point) a' * normalGradient (g₂ ε) (σ₂ ε) y b') := by
      have hall : ∀ᶠ ε in 𝓝 (0 : ℂ), ∀ i, AnalyticAt ℂ (fun u : ℂ × Point => normalGradient (g₂ u.1) (σ₂ u.1) u.2 i) (ε, y) :=
        Filter.eventually_all.mpr fun i =>
          (continuousAt_id.prodMk continuousAt_const).eventually (hgrad_an₂ y hy i).eventually_analyticAt
      filter_upwards [hall] with ε hε
      unfold normalLaplacian normalCovariantDerivative christoffelAction
      refine Finset.sum_congr rfl fun i _ => ?_
      change fderiv ℂ (normalGradient (g₂ ε) (σ₂ ε)) y (Pi.single i 1) i + _ = _
      congr 1
      have hgi : DifferentiableAt ℂ (normalGradient (g₂ ε) (σ₂ ε)) y :=
        (AnalyticAt.pi fun j => asc_analyticAt_spatial_slice (hε j)).differentiableAt
      have hp := (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Index => ℂ) i).hasFDerivAt.comp y hgi.hasFDerivAt
      have hf1 := congrArg (fun L : Point →L[ℂ] ℂ => L (Pi.single i 1)) hp.fderiv
      change fderiv ℂ (fun z => normalGradient (g₂ ε) (σ₂ ε) z i) y (Pi.single i 1) =
        fderiv ℂ (normalGradient (g₂ ε) (σ₂ ε)) y (Pi.single i 1) i at hf1
      rw [← hf1]
      exact (ActualSpinTaylor.coordPartial_eq_fderiv _ y (asc_analyticAt_spatial_slice (hε i)).differentiableAt i).symm
    have hdgrad_p₁ : ∀ i, AnalyticAt ℂ (fun ε => coordPartial i (fun z => normalGradient (g₁ ε) (σ₁ ε) z i) y) 0 :=
      fun i => asc_analyticAt_param_slice_coordPartial (f := fun ε z => normalGradient (g₁ ε) (σ₁ ε) z i) (hgrad_an₁ y hy i) i
    have hdgrad_p₂ : ∀ i, AnalyticAt ℂ (fun ε => coordPartial i (fun z => normalGradient (g₂ ε) (σ₂ ε) z i) y) 0 :=
      fun i => asc_analyticAt_param_slice_coordPartial (f := fun ε z => normalGradient (g₂ ε) (σ₂ ε) z i) (hgrad_an₂ y hy i) i
    have hconn_p₁ : ∀ a' b' i, AnalyticAt ℂ (fun ε => connection (g₁ ε) (ordinaryMetricInverse (g₁ ε)) y a' b' i) 0 :=
      fun a' b' i => asc_analyticAt_param_slice (f := fun ε z => connection (g₁ ε) (ordinaryMetricInverse (g₁ ε)) z a' b' i) (hconn_an₁ y hy a' b' i)
    have hconn_p₂ : ∀ a' b' i, AnalyticAt ℂ (fun ε => connection (g₂ ε) (ordinaryMetricInverse (g₂ ε)) y a' b' i) 0 :=
      fun a' b' i => asc_analyticAt_param_slice (f := fun ε z => connection (g₂ ε) (ordinaryMetricInverse (g₂ ε)) z a' b' i) (hconn_an₂ y hy a' b' i)
    have hgrad_p₁ : ∀ b', AnalyticAt ℂ (fun ε => normalGradient (g₁ ε) (σ₁ ε) y b') 0 :=
      fun b' => asc_analyticAt_param_slice (f := fun ε z => normalGradient (g₁ ε) (σ₁ ε) z b') (hgrad_an₁ y hy b')
    have hgrad_p₂ : ∀ b', AnalyticAt ℂ (fun ε => normalGradient (g₂ ε) (σ₂ ε) y b') 0 :=
      fun b' => asc_analyticAt_param_slice (f := fun ε z => normalGradient (g₂ ε) (σ₂ ε) z b') (hgrad_an₂ y hy b')
    rw [hJetCalc.1.2.1 N h1_ev, hJetCalc.1.2.1 N h2_ev,
      hJetCalc.1.2.2.2.2.2.2.2.2.2.1 N Finset.univ _ (fun i _ =>
        (hdgrad_p₁ i).fun_add
          (Finset.analyticAt_fun_sum Finset.univ fun a' _ => Finset.analyticAt_fun_sum Finset.univ fun b' _ =>
            ((hconn_p₁ a' b' i).fun_mul analyticAt_const).fun_mul (hgrad_p₁ b'))),
      hJetCalc.1.2.2.2.2.2.2.2.2.2.1 N Finset.univ _ (fun i _ =>
        (hdgrad_p₂ i).fun_add
          (Finset.analyticAt_fun_sum Finset.univ fun a' _ => Finset.analyticAt_fun_sum Finset.univ fun b' _ =>
            ((hconn_p₂ a' b' i).fun_mul analyticAt_const).fun_mul (hgrad_p₂ b')))]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hJetCalc.1.2.2.2.2.2.1 N (hdgrad_p₁ i)
        (Finset.analyticAt_fun_sum Finset.univ fun a' _ => Finset.analyticAt_fun_sum Finset.univ fun b' _ =>
          ((hconn_p₁ a' b' i).fun_mul analyticAt_const).fun_mul (hgrad_p₁ b')),
      hJetCalc.1.2.2.2.2.2.1 N (hdgrad_p₂ i)
        (Finset.analyticAt_fun_sum Finset.univ fun a' _ => Finset.analyticAt_fun_sum Finset.univ fun b' _ =>
          ((hconn_p₂ a' b' i).fun_mul analyticAt_const).fun_mul (hgrad_p₂ b')),
      hdgrad_eq y hy i]
    congr 1
    rw [hJetCalc.1.2.2.2.2.2.2.2.2.2.1 N Finset.univ _ (fun a' _ =>
        Finset.analyticAt_fun_sum Finset.univ fun b' _ =>
          ((hconn_p₁ a' b' i).fun_mul analyticAt_const).fun_mul (hgrad_p₁ b')),
      hJetCalc.1.2.2.2.2.2.2.2.2.2.1 N Finset.univ _ (fun a' _ =>
        Finset.analyticAt_fun_sum Finset.univ fun b' _ =>
          ((hconn_p₂ a' b' i).fun_mul analyticAt_const).fun_mul (hgrad_p₂ b'))]
    refine Finset.sum_congr rfl fun a' _ => ?_
    rw [hJetCalc.1.2.2.2.2.2.2.2.2.2.1 N Finset.univ _ (fun b' _ =>
        ((hconn_p₁ a' b' i).fun_mul analyticAt_const).fun_mul (hgrad_p₁ b')),
      hJetCalc.1.2.2.2.2.2.2.2.2.2.1 N Finset.univ _ (fun b' _ =>
        ((hconn_p₂ a' b' i).fun_mul analyticAt_const).fun_mul (hgrad_p₂ b'))]
    refine Finset.sum_congr rfl fun b' _ => ?_
    rw [hJetCalc.1.2.2.2.2.2.2.1 N ((hconn_p₁ a' b' i).fun_mul analyticAt_const) (hgrad_p₁ b'),
      hJetCalc.1.2.2.2.2.2.2.1 N ((hconn_p₂ a' b' i).fun_mul analyticAt_const) (hgrad_p₂ b'),
      hJetCalc.1.2.2.2.2.2.2.1 N (hconn_p₁ a' b' i) analyticAt_const,
      hJetCalc.1.2.2.2.2.2.2.1 N (hconn_p₂ a' b' i) analyticAt_const,
      hconn_eq y hy a' b' i, hgrad_eq y hy b']
  have hric_an₁ : ∀ y ∈ Metric.ball (0 : Point) r, ∀ b c,
      AnalyticAt ℂ (fun u : ℂ × Point => generationRicci (g₁ u.1) u.2 b c) (0, y) :=
    fun y hy => asc_joint_ricci g₁ (0, y) (hg₁ y hy) (hdet₁ y hy)
  have hric_an₂ : ∀ y ∈ Metric.ball (0 : Point) r, ∀ b c,
      AnalyticAt ℂ (fun u : ℂ × Point => generationRicci (g₂ u.1) u.2 b c) (0, y) :=
    fun y hy => asc_joint_ricci g₂ (0, y) (hg₂ y hy) (hdet₂ y hy)
  have hric_eq : ∀ y ∈ Metric.ball (0 : Point) r, ∀ b c,
      jetTrunc N (fun ε => generationRicci (g₁ ε) y b c) =
        jetTrunc N (fun ε => generationRicci (g₂ ε) y b c) := by
    intro y hy b c
    have hdconn : ∀ a b' c' m,
        jetTrunc N (fun ε => coordPartial a (fun z => connection (g₁ ε) (ordinaryMetricInverse (g₁ ε)) z b' c' m) y) =
          jetTrunc N (fun ε => coordPartial a (fun z => connection (g₂ ε) (ordinaryMetricInverse (g₂ ε)) z b' c' m) y) :=
      fun a b' c' m => asc_jetTrunc_coordPartial_eq hJetCalc hr hy
        (fun z hz => hconn_an₁ z hz b' c' m) (fun z hz => hconn_an₂ z hz b' c' m)
        (fun z hz => hconn_eq z hz b' c' m) a
    have hconn_p₁ : ∀ a₁ b₁ m, AnalyticAt ℂ (fun ε => connection (g₁ ε) (ordinaryMetricInverse (g₁ ε)) y a₁ b₁ m) 0 :=
      fun a₁ b₁ m => asc_analyticAt_param_slice (f := fun ε z => connection (g₁ ε) (ordinaryMetricInverse (g₁ ε)) z a₁ b₁ m) (hconn_an₁ y hy a₁ b₁ m)
    have hconn_p₂ : ∀ a₁ b₁ m, AnalyticAt ℂ (fun ε => connection (g₂ ε) (ordinaryMetricInverse (g₂ ε)) y a₁ b₁ m) 0 :=
      fun a₁ b₁ m => asc_analyticAt_param_slice (f := fun ε z => connection (g₂ ε) (ordinaryMetricInverse (g₂ ε)) z a₁ b₁ m) (hconn_an₂ y hy a₁ b₁ m)
    have hdconn_p₁ : ∀ a₁ b₁ c₁ m, AnalyticAt ℂ (fun ε => coordPartial a₁ (fun z => connection (g₁ ε) (ordinaryMetricInverse (g₁ ε)) z b₁ c₁ m) y) 0 :=
      fun a₁ b₁ c₁ m => asc_analyticAt_param_slice_coordPartial (f := fun ε z => connection (g₁ ε) (ordinaryMetricInverse (g₁ ε)) z b₁ c₁ m) (hconn_an₁ y hy b₁ c₁ m) a₁
    have hdconn_p₂ : ∀ a₁ b₁ c₁ m, AnalyticAt ℂ (fun ε => coordPartial a₁ (fun z => connection (g₂ ε) (ordinaryMetricInverse (g₂ ε)) z b₁ c₁ m) y) 0 :=
      fun a₁ b₁ c₁ m => asc_analyticAt_param_slice_coordPartial (f := fun ε z => connection (g₂ ε) (ordinaryMetricInverse (g₂ ε)) z b₁ c₁ m) (hconn_an₂ y hy b₁ c₁ m) a₁
    have hinv_p₁ : ∀ a₁ d, AnalyticAt ℂ (fun ε => (g₁ ε y)⁻¹ a₁ d) 0 :=
      fun a₁ d => asc_analyticAt_param_slice (f := fun ε z => (g₁ ε z)⁻¹ a₁ d) (hinv_an₁ y hy a₁ d)
    have hinv_p₂ : ∀ a₁ d, AnalyticAt ℂ (fun ε => (g₂ ε y)⁻¹ a₁ d) 0 :=
      fun a₁ d => asc_analyticAt_param_slice (f := fun ε z => (g₂ ε z)⁻¹ a₁ d) (hinv_an₂ y hy a₁ d)
    have hg_p₁ : ∀ d m, AnalyticAt ℂ (fun ε => g₁ ε y d m) 0 :=
      fun d m => asc_analyticAt_param_slice (f := fun ε z => g₁ ε z d m) (hg₁ y hy d m)
    have hg_p₂ : ∀ d m, AnalyticAt ℂ (fun ε => g₂ ε y d m) 0 :=
      fun d m => asc_analyticAt_param_slice (f := fun ε z => g₂ ε z d m) (hg₂ y hy d m)
    have hrc_an₁ : ∀ a c' m, AnalyticAt ℂ (fun ε =>
        raisedCurvature (g₁ ε) (ordinaryMetricInverse (g₁ ε)) y a b c' m) 0 := fun a c' m => by
      unfold raisedCurvature
      exact ((hdconn_p₁ a b c' m).fun_sub (hdconn_p₁ b a c' m)).fun_add
        (Finset.analyticAt_fun_sum Finset.univ fun n _ =>
          ((hconn_p₁ a n m).fun_mul (hconn_p₁ b c' n)).fun_sub
            ((hconn_p₁ b n m).fun_mul (hconn_p₁ a c' n)))
    have hrc_an₂ : ∀ a c' m, AnalyticAt ℂ (fun ε =>
        raisedCurvature (g₂ ε) (ordinaryMetricInverse (g₂ ε)) y a b c' m) 0 := fun a c' m => by
      unfold raisedCurvature
      exact ((hdconn_p₂ a b c' m).fun_sub (hdconn_p₂ b a c' m)).fun_add
        (Finset.analyticAt_fun_sum Finset.univ fun n _ =>
          ((hconn_p₂ a n m).fun_mul (hconn_p₂ b c' n)).fun_sub
            ((hconn_p₂ b n m).fun_mul (hconn_p₂ a c' n)))
    have hrc_eq : ∀ a c' m,
        jetTrunc N (fun ε => raisedCurvature (g₁ ε) (ordinaryMetricInverse (g₁ ε)) y a b c' m) =
          jetTrunc N (fun ε => raisedCurvature (g₂ ε) (ordinaryMetricInverse (g₂ ε)) y a b c' m) := fun a c' m => by
      unfold raisedCurvature
      rw [hJetCalc.1.2.2.2.2.2.1 N
          ((hdconn_p₁ a b c' m).fun_sub (hdconn_p₁ b a c' m))
          (Finset.analyticAt_fun_sum Finset.univ fun n _ =>
            ((hconn_p₁ a n m).fun_mul (hconn_p₁ b c' n)).fun_sub
              ((hconn_p₁ b n m).fun_mul (hconn_p₁ a c' n))),
        hJetCalc.1.2.2.2.2.2.1 N
          ((hdconn_p₂ a b c' m).fun_sub (hdconn_p₂ b a c' m))
          (Finset.analyticAt_fun_sum Finset.univ fun n _ =>
            ((hconn_p₂ a n m).fun_mul (hconn_p₂ b c' n)).fun_sub
              ((hconn_p₂ b n m).fun_mul (hconn_p₂ a c' n))),
        hJetCalc.1.2.2.2.2.2.2.2.2.1 N (hdconn_p₁ a b c' m) (hdconn_p₁ b a c' m),
        hJetCalc.1.2.2.2.2.2.2.2.2.1 N (hdconn_p₂ a b c' m) (hdconn_p₂ b a c' m),
        hdconn a b c' m, hdconn b a c' m]
      congr 1
      rw [hJetCalc.1.2.2.2.2.2.2.2.2.2.1 N Finset.univ _ (fun n _ =>
          ((hconn_p₁ a n m).fun_mul (hconn_p₁ b c' n)).fun_sub
            ((hconn_p₁ b n m).fun_mul (hconn_p₁ a c' n))),
        hJetCalc.1.2.2.2.2.2.2.2.2.2.1 N Finset.univ _ (fun n _ =>
          ((hconn_p₂ a n m).fun_mul (hconn_p₂ b c' n)).fun_sub
            ((hconn_p₂ b n m).fun_mul (hconn_p₂ a c' n)))]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [hJetCalc.1.2.2.2.2.2.2.2.2.1 N
          ((hconn_p₁ a n m).fun_mul (hconn_p₁ b c' n))
          ((hconn_p₁ b n m).fun_mul (hconn_p₁ a c' n)),
        hJetCalc.1.2.2.2.2.2.2.2.2.1 N
          ((hconn_p₂ a n m).fun_mul (hconn_p₂ b c' n))
          ((hconn_p₂ b n m).fun_mul (hconn_p₂ a c' n)),
        hJetCalc.1.2.2.2.2.2.2.1 N (hconn_p₁ a n m) (hconn_p₁ b c' n),
        hJetCalc.1.2.2.2.2.2.2.1 N (hconn_p₂ a n m) (hconn_p₂ b c' n),
        hJetCalc.1.2.2.2.2.2.2.1 N (hconn_p₁ b n m) (hconn_p₁ a c' n),
        hJetCalc.1.2.2.2.2.2.2.1 N (hconn_p₂ b n m) (hconn_p₂ a c' n),
        hconn_eq y hy a n m, hconn_eq y hy b c' n, hconn_eq y hy b n m, hconn_eq y hy a c' n]
    change jetTrunc N (fun ε => ∑ a : Index, ∑ d : Index,
        (g₁ ε y)⁻¹ a d * ∑ m : Index, g₁ ε y d m * raisedCurvature (g₁ ε) (ordinaryMetricInverse (g₁ ε)) y a b c m) =
      jetTrunc N (fun ε => ∑ a : Index, ∑ d : Index,
        (g₂ ε y)⁻¹ a d * ∑ m : Index, g₂ ε y d m * raisedCurvature (g₂ ε) (ordinaryMetricInverse (g₂ ε)) y a b c m)
    rw [hJetCalc.1.2.2.2.2.2.2.2.2.2.1 N Finset.univ _ (fun a _ =>
        Finset.analyticAt_fun_sum Finset.univ fun d _ =>
          (hinv_p₁ a d).fun_mul
            (Finset.analyticAt_fun_sum Finset.univ fun m _ => (hg_p₁ d m).fun_mul (hrc_an₁ a c m))),
      hJetCalc.1.2.2.2.2.2.2.2.2.2.1 N Finset.univ _ (fun a _ =>
        Finset.analyticAt_fun_sum Finset.univ fun d _ =>
          (hinv_p₂ a d).fun_mul
            (Finset.analyticAt_fun_sum Finset.univ fun m _ => (hg_p₂ d m).fun_mul (hrc_an₂ a c m)))]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [hJetCalc.1.2.2.2.2.2.2.2.2.2.1 N Finset.univ _ (fun d _ =>
        (hinv_p₁ a d).fun_mul
          (Finset.analyticAt_fun_sum Finset.univ fun m _ => (hg_p₁ d m).fun_mul (hrc_an₁ a c m))),
      hJetCalc.1.2.2.2.2.2.2.2.2.2.1 N Finset.univ _ (fun d _ =>
        (hinv_p₂ a d).fun_mul
          (Finset.analyticAt_fun_sum Finset.univ fun m _ => (hg_p₂ d m).fun_mul (hrc_an₂ a c m)))]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [hJetCalc.1.2.2.2.2.2.2.1 N (hinv_p₁ a d)
        (Finset.analyticAt_fun_sum Finset.univ fun m _ => (hg_p₁ d m).fun_mul (hrc_an₁ a c m)),
      hJetCalc.1.2.2.2.2.2.2.1 N (hinv_p₂ a d)
        (Finset.analyticAt_fun_sum Finset.univ fun m _ => (hg_p₂ d m).fun_mul (hrc_an₂ a c m)),
      hinv_eq y hy a d,
      hJetCalc.1.2.2.2.2.2.2.2.2.2.1 N Finset.univ _ (fun m _ => (hg_p₁ d m).fun_mul (hrc_an₁ a c m)),
      hJetCalc.1.2.2.2.2.2.2.2.2.2.1 N Finset.univ _ (fun m _ => (hg_p₂ d m).fun_mul (hrc_an₂ a c m))]
    congr 1; refine Finset.sum_congr rfl fun m _ => ?_
    rw [hJetCalc.1.2.2.2.2.2.2.1 N (hg_p₁ d m) (hrc_an₁ a c m),
      hJetCalc.1.2.2.2.2.2.2.1 N (hg_p₂ d m) (hrc_an₂ a c m),
      hg_eq y hy d m, hrc_eq a c m]
  -- Assemble `normalSchouten`, `normalSchoutenTrace`, `normalProlongationRho`, `normalProlongationI`, `normalProlongationLambda`
  intro x hx
  have hinv_x₁ : ∀ a' b', AnalyticAt ℂ (fun ε => (g₁ ε x)⁻¹ a' b') 0 :=
    fun a' b' => asc_analyticAt_param_slice (f := fun ε z => (g₁ ε z)⁻¹ a' b') (hinv_an₁ x hx a' b')
  have hinv_x₂ : ∀ a' b', AnalyticAt ℂ (fun ε => (g₂ ε x)⁻¹ a' b') 0 :=
    fun a' b' => asc_analyticAt_param_slice (f := fun ε z => (g₂ ε z)⁻¹ a' b') (hinv_an₂ x hx a' b')
  have hric_x₁ : ∀ a' b', AnalyticAt ℂ (fun ε => generationRicci (g₁ ε) x a' b') 0 :=
    fun a' b' => asc_analyticAt_param_slice (f := fun ε z => generationRicci (g₁ ε) z a' b') (hric_an₁ x hx a' b')
  have hric_x₂ : ∀ a' b', AnalyticAt ℂ (fun ε => generationRicci (g₂ ε) x a' b') 0 :=
    fun a' b' => asc_analyticAt_param_slice (f := fun ε z => generationRicci (g₂ ε) z a' b') (hric_an₂ x hx a' b')
  have hg_x₁ : ∀ i j, AnalyticAt ℂ (fun ε => g₁ ε x i j) 0 :=
    fun i j => asc_analyticAt_param_slice (f := fun ε z => g₁ ε z i j) (hg₁ x hx i j)
  have hg_x₂ : ∀ i j, AnalyticAt ℂ (fun ε => g₂ ε x i j) 0 :=
    fun i j => asc_analyticAt_param_slice (f := fun ε z => g₂ ε z i j) (hg₂ x hx i j)
  have hσ_x₁ : AnalyticAt ℂ (fun ε => σ₁ ε x) 0 :=
    asc_analyticAt_param_slice (f := σ₁) (hσ₁ x hx)
  have hσ_x₂ : AnalyticAt ℂ (fun ε => σ₂ ε x) 0 :=
    asc_analyticAt_param_slice (f := σ₂) (hσ₂ x hx)
  have hgrad_x₁ : ∀ i, AnalyticAt ℂ (fun ε => normalGradient (g₁ ε) (σ₁ ε) x i) 0 :=
    fun i => asc_analyticAt_param_slice (f := fun ε z => normalGradient (g₁ ε) (σ₁ ε) z i) (hgrad_an₁ x hx i)
  have hgrad_x₂ : ∀ i, AnalyticAt ℂ (fun ε => normalGradient (g₂ ε) (σ₂ ε) x i) 0 :=
    fun i => asc_analyticAt_param_slice (f := fun ε z => normalGradient (g₂ ε) (σ₂ ε) z i) (hgrad_an₂ x hx i)
  have hsc_an₁ : AnalyticAt ℂ (fun ε => ∑ a' : Index, ∑ b' : Index, (g₁ ε x)⁻¹ a' b' * generationRicci (g₁ ε) x a' b') 0 :=
    Finset.analyticAt_fun_sum Finset.univ fun a' _ => Finset.analyticAt_fun_sum Finset.univ fun b' _ =>
      (hinv_x₁ a' b').fun_mul (hric_x₁ a' b')
  have hsc_an₂ : AnalyticAt ℂ (fun ε => ∑ a' : Index, ∑ b' : Index, (g₂ ε x)⁻¹ a' b' * generationRicci (g₂ ε) x a' b') 0 :=
    Finset.analyticAt_fun_sum Finset.univ fun a' _ => Finset.analyticAt_fun_sum Finset.univ fun b' _ =>
      (hinv_x₂ a' b').fun_mul (hric_x₂ a' b')
  have hsc_eq : jetTrunc N (fun ε => ∑ a' : Index, ∑ b' : Index, (g₁ ε x)⁻¹ a' b' * generationRicci (g₁ ε) x a' b') =
      jetTrunc N (fun ε => ∑ a' : Index, ∑ b' : Index, (g₂ ε x)⁻¹ a' b' * generationRicci (g₂ ε) x a' b') := by
    rw [hJetCalc.1.2.2.2.2.2.2.2.2.2.1 N Finset.univ _ (fun a' _ =>
        Finset.analyticAt_fun_sum Finset.univ fun b' _ => (hinv_x₁ a' b').fun_mul (hric_x₁ a' b')),
      hJetCalc.1.2.2.2.2.2.2.2.2.2.1 N Finset.univ _ (fun a' _ =>
        Finset.analyticAt_fun_sum Finset.univ fun b' _ => (hinv_x₂ a' b').fun_mul (hric_x₂ a' b'))]
    refine Finset.sum_congr rfl fun a' _ => ?_
    rw [hJetCalc.1.2.2.2.2.2.2.2.2.2.1 N Finset.univ _ (fun b' _ => (hinv_x₁ a' b').fun_mul (hric_x₁ a' b')),
      hJetCalc.1.2.2.2.2.2.2.2.2.2.1 N Finset.univ _ (fun b' _ => (hinv_x₂ a' b').fun_mul (hric_x₂ a' b'))]
    refine Finset.sum_congr rfl fun b' _ => ?_
    rw [hJetCalc.1.2.2.2.2.2.2.1 N (hinv_x₁ a' b') (hric_x₁ a' b'),
      hJetCalc.1.2.2.2.2.2.2.1 N (hinv_x₂ a' b') (hric_x₂ a' b'),
      hinv_eq x hx a' b', hric_eq x hx a' b']
  have hsch_an₁ : ∀ i j, AnalyticAt ℂ (fun ε => normalSchouten (g₁ ε) x i j) 0 := fun i j => by
    change AnalyticAt ℂ (fun ε => (generationRicci (g₁ ε) x i j -
      (∑ a' : Index, ∑ b' : Index, (g₁ ε x)⁻¹ a' b' * generationRicci (g₁ ε) x a' b') / 6 * g₁ ε x i j) / 2) 0
    exact ((hric_x₁ i j).fun_sub ((hsc_an₁.div_const).fun_mul (hg_x₁ i j))).div_const
  have hsch_an₂ : ∀ i j, AnalyticAt ℂ (fun ε => normalSchouten (g₂ ε) x i j) 0 := fun i j => by
    change AnalyticAt ℂ (fun ε => (generationRicci (g₂ ε) x i j -
      (∑ a' : Index, ∑ b' : Index, (g₂ ε x)⁻¹ a' b' * generationRicci (g₂ ε) x a' b') / 6 * g₂ ε x i j) / 2) 0
    exact ((hric_x₂ i j).fun_sub ((hsc_an₂.div_const).fun_mul (hg_x₂ i j))).div_const
  have hsch_eq : ∀ i j, jetTrunc N (fun ε => normalSchouten (g₁ ε) x i j) =
      jetTrunc N (fun ε => normalSchouten (g₂ ε) x i j) := fun i j => by
    change jetTrunc N (fun ε => (generationRicci (g₁ ε) x i j -
      (∑ a' : Index, ∑ b' : Index, (g₁ ε x)⁻¹ a' b' * generationRicci (g₁ ε) x a' b') / 6 * g₁ ε x i j) / 2) =
      jetTrunc N (fun ε => (generationRicci (g₂ ε) x i j -
      (∑ a' : Index, ∑ b' : Index, (g₂ ε x)⁻¹ a' b' * generationRicci (g₂ ε) x a' b') / 6 * g₂ ε x i j) / 2)
    have hd2 : ∀ f : ℂ → ℂ, (fun ε => f ε / (2 : ℂ)) = fun ε => f ε * (2 : ℂ)⁻¹ := fun _ => funext fun _ => div_eq_mul_inv _ _
    have hd6 : ∀ f : ℂ → ℂ, (fun ε => f ε / (6 : ℂ)) = fun ε => f ε * (6 : ℂ)⁻¹ := fun _ => funext fun _ => div_eq_mul_inv _ _
    rw [hd2, hd2,
      hJetCalc.1.2.2.2.2.2.2.1 N ((hric_x₁ i j).fun_sub ((hsc_an₁.div_const).fun_mul (hg_x₁ i j))) analyticAt_const,
      hJetCalc.1.2.2.2.2.2.2.1 N ((hric_x₂ i j).fun_sub ((hsc_an₂.div_const).fun_mul (hg_x₂ i j))) analyticAt_const,
      hJetCalc.1.2.2.2.2.2.2.2.2.1 N (hric_x₁ i j) ((hsc_an₁.div_const).fun_mul (hg_x₁ i j)),
      hJetCalc.1.2.2.2.2.2.2.2.2.1 N (hric_x₂ i j) ((hsc_an₂.div_const).fun_mul (hg_x₂ i j)),
      hric_eq x hx i j,
      hJetCalc.1.2.2.2.2.2.2.1 N hsc_an₁.div_const (hg_x₁ i j),
      hJetCalc.1.2.2.2.2.2.2.1 N hsc_an₂.div_const (hg_x₂ i j),
      hg_eq x hx i j, hd6, hd6,
      hJetCalc.1.2.2.2.2.2.2.1 N hsc_an₁ analyticAt_const,
      hJetCalc.1.2.2.2.2.2.2.1 N hsc_an₂ analyticAt_const, hsc_eq]
  have hJ_def : ∀ (g : ℂ → MetricField),
      (fun ε => normalSchoutenTrace (g ε) x) =
        fun ε => ∑ i : Index, ∑ k : Index, (g ε x)⁻¹ i k * normalSchouten (g ε) x k i := fun g =>
    funext fun ε => by
      unfold normalSchoutenTrace normalSchoutenSharp
      simp [Matrix.mul_apply]
  have hJ_an₁ : AnalyticAt ℂ (fun ε => normalSchoutenTrace (g₁ ε) x) 0 := by
    rw [hJ_def g₁]
    exact Finset.analyticAt_fun_sum Finset.univ fun i _ => Finset.analyticAt_fun_sum Finset.univ fun k _ =>
      (hinv_x₁ i k).fun_mul (hsch_an₁ k i)
  have hJ_an₂ : AnalyticAt ℂ (fun ε => normalSchoutenTrace (g₂ ε) x) 0 := by
    rw [hJ_def g₂]
    exact Finset.analyticAt_fun_sum Finset.univ fun i _ => Finset.analyticAt_fun_sum Finset.univ fun k _ =>
      (hinv_x₂ i k).fun_mul (hsch_an₂ k i)
  have hJ_eq : jetTrunc N (fun ε => normalSchoutenTrace (g₁ ε) x) =
      jetTrunc N (fun ε => normalSchoutenTrace (g₂ ε) x) := by
    rw [hJ_def g₁, hJ_def g₂,
      hJetCalc.1.2.2.2.2.2.2.2.2.2.1 N Finset.univ _ (fun i _ =>
        Finset.analyticAt_fun_sum Finset.univ fun k _ => (hinv_x₁ i k).fun_mul (hsch_an₁ k i)),
      hJetCalc.1.2.2.2.2.2.2.2.2.2.1 N Finset.univ _ (fun i _ =>
        Finset.analyticAt_fun_sum Finset.univ fun k _ => (hinv_x₂ i k).fun_mul (hsch_an₂ k i))]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hJetCalc.1.2.2.2.2.2.2.2.2.2.1 N Finset.univ _ (fun k _ => (hinv_x₁ i k).fun_mul (hsch_an₁ k i)),
      hJetCalc.1.2.2.2.2.2.2.2.2.2.1 N Finset.univ _ (fun k _ => (hinv_x₂ i k).fun_mul (hsch_an₂ k i))]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hJetCalc.1.2.2.2.2.2.2.1 N (hinv_x₁ i k) (hsch_an₁ k i),
      hJetCalc.1.2.2.2.2.2.2.1 N (hinv_x₂ i k) (hsch_an₂ k i),
      hinv_eq x hx i k, hsch_eq k i]
  have hlap_an₁ : AnalyticAt ℂ (fun ε => normalLaplacian (g₁ ε) (σ₁ ε) x) 0 :=
    asc_analyticAt_param_slice (f := fun ε z => normalLaplacian (g₁ ε) (σ₁ ε) z)
      (asc_joint_normalProlongation g₁ σ₁ (0, x) (hg₁ x hx) (hdet₁ x hx) (hσ₁ x hx)).2.1
  have hlap_an₂ : AnalyticAt ℂ (fun ε => normalLaplacian (g₂ ε) (σ₂ ε) x) 0 :=
    asc_analyticAt_param_slice (f := fun ε z => normalLaplacian (g₂ ε) (σ₂ ε) z)
      (asc_joint_normalProlongation g₂ σ₂ (0, x) (hg₂ x hx) (hdet₂ x hx) (hσ₂ x hx)).2.1
  have hrho_eq : jetTrunc N (fun ε => normalProlongationRho (g₁ ε) (σ₁ ε) x) =
      jetTrunc N (fun ε => normalProlongationRho (g₂ ε) (σ₂ ε) x) := by
    unfold normalProlongationRho
    have hd4 : ∀ f : ℂ → ℂ, (fun ε => -(f ε) / (4 : ℂ)) = fun ε => -(f ε) * (4 : ℂ)⁻¹ :=
      fun _ => funext fun _ => div_eq_mul_inv _ _
    rw [hd4, hd4,
      hJetCalc.1.2.2.2.2.2.2.1 N (hlap_an₁.fun_add (hJ_an₁.fun_mul hσ_x₁)).fun_neg analyticAt_const,
      hJetCalc.1.2.2.2.2.2.2.1 N (hlap_an₂.fun_add (hJ_an₂.fun_mul hσ_x₂)).fun_neg analyticAt_const,
      hJetCalc.1.2.2.2.2.2.2.2.1 N (hlap_an₁.fun_add (hJ_an₁.fun_mul hσ_x₁)),
      hJetCalc.1.2.2.2.2.2.2.2.1 N (hlap_an₂.fun_add (hJ_an₂.fun_mul hσ_x₂)),
      hJetCalc.1.2.2.2.2.2.1 N hlap_an₁ (hJ_an₁.fun_mul hσ_x₁),
      hJetCalc.1.2.2.2.2.2.1 N hlap_an₂ (hJ_an₂.fun_mul hσ_x₂),
      hlap_eq x hx,
      hJetCalc.1.2.2.2.2.2.2.1 N hJ_an₁ hσ_x₁,
      hJetCalc.1.2.2.2.2.2.2.1 N hJ_an₂ hσ_x₂,
      hJ_eq, hσ_eq x hx]
  have hI_eq : ∀ q : Fin 6, jetTrunc N (fun ε => normalProlongationI (g₁ ε) (σ₁ ε) x q) =
      jetTrunc N (fun ε => normalProlongationI (g₂ ε) (σ₂ ε) x q) := fun q => by
    unfold normalProlongationI trVec
    fin_cases q
    · exact hσ_eq x hx
    · exact hgrad_eq x hx (trUnIdx 1)
    · exact hgrad_eq x hx (trUnIdx 2)
    · exact hgrad_eq x hx (trUnIdx 3)
    · exact hgrad_eq x hx (trUnIdx 4)
    · exact hrho_eq
  have hrho_an₁ : AnalyticAt ℂ (fun ε => normalProlongationRho (g₁ ε) (σ₁ ε) x) 0 :=
    asc_analyticAt_param_slice (f := fun ε z => normalProlongationRho (g₁ ε) (σ₁ ε) z)
      (asc_joint_normalProlongation g₁ σ₁ (0, x) (hg₁ x hx) (hdet₁ x hx) (hσ₁ x hx)).2.2.1
  have hrho_an₂ : AnalyticAt ℂ (fun ε => normalProlongationRho (g₂ ε) (σ₂ ε) x) 0 :=
    asc_analyticAt_param_slice (f := fun ε z => normalProlongationRho (g₂ ε) (σ₂ ε) z)
      (asc_joint_normalProlongation g₂ σ₂ (0, x) (hg₂ x hx) (hdet₂ x hx) (hσ₂ x hx)).2.2.1
  have hmp_an₁ : AnalyticAt ℂ (fun ε => metricPair (g₁ ε x) (normalGradient (g₁ ε) (σ₁ ε) x) (normalGradient (g₁ ε) (σ₁ ε) x)) 0 := by
    unfold metricPair Matrix.mulVec dotProduct
    exact Finset.analyticAt_fun_sum Finset.univ fun i _ =>
      (hgrad_x₁ i).fun_mul (Finset.analyticAt_fun_sum Finset.univ fun j _ => (hg_x₁ i j).fun_mul (hgrad_x₁ j))
  have hmp_an₂ : AnalyticAt ℂ (fun ε => metricPair (g₂ ε x) (normalGradient (g₂ ε) (σ₂ ε) x) (normalGradient (g₂ ε) (σ₂ ε) x)) 0 := by
    unfold metricPair Matrix.mulVec dotProduct
    exact Finset.analyticAt_fun_sum Finset.univ fun i _ =>
      (hgrad_x₂ i).fun_mul (Finset.analyticAt_fun_sum Finset.univ fun j _ => (hg_x₂ i j).fun_mul (hgrad_x₂ j))
  have hmp_eq : jetTrunc N (fun ε => metricPair (g₁ ε x) (normalGradient (g₁ ε) (σ₁ ε) x) (normalGradient (g₁ ε) (σ₁ ε) x)) =
      jetTrunc N (fun ε => metricPair (g₂ ε x) (normalGradient (g₂ ε) (σ₂ ε) x) (normalGradient (g₂ ε) (σ₂ ε) x)) := by
    unfold metricPair Matrix.mulVec dotProduct
    rw [hJetCalc.1.2.2.2.2.2.2.2.2.2.1 N Finset.univ _ (fun i _ =>
        (hgrad_x₁ i).fun_mul (Finset.analyticAt_fun_sum Finset.univ fun j _ => (hg_x₁ i j).fun_mul (hgrad_x₁ j))),
      hJetCalc.1.2.2.2.2.2.2.2.2.2.1 N Finset.univ _ (fun i _ =>
        (hgrad_x₂ i).fun_mul (Finset.analyticAt_fun_sum Finset.univ fun j _ => (hg_x₂ i j).fun_mul (hgrad_x₂ j)))]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hJetCalc.1.2.2.2.2.2.2.1 N (hgrad_x₁ i)
        (Finset.analyticAt_fun_sum Finset.univ fun j _ => (hg_x₁ i j).fun_mul (hgrad_x₁ j)),
      hJetCalc.1.2.2.2.2.2.2.1 N (hgrad_x₂ i)
        (Finset.analyticAt_fun_sum Finset.univ fun j _ => (hg_x₂ i j).fun_mul (hgrad_x₂ j)),
      hgrad_eq x hx i,
      hJetCalc.1.2.2.2.2.2.2.2.2.2.1 N Finset.univ _ (fun j _ => (hg_x₁ i j).fun_mul (hgrad_x₁ j)),
      hJetCalc.1.2.2.2.2.2.2.2.2.2.1 N Finset.univ _ (fun j _ => (hg_x₂ i j).fun_mul (hgrad_x₂ j))]
    congr 1; refine Finset.sum_congr rfl fun j _ => ?_
    rw [hJetCalc.1.2.2.2.2.2.2.1 N (hg_x₁ i j) (hgrad_x₁ j),
      hJetCalc.1.2.2.2.2.2.2.1 N (hg_x₂ i j) (hgrad_x₂ j),
      hg_eq x hx i j, hgrad_eq x hx j]
  have hlam_eq : jetTrunc N (fun ε => normalProlongationLambda (g₁ ε) (σ₁ ε) x) =
      jetTrunc N (fun ε => normalProlongationLambda (g₂ ε) (σ₂ ε) x) := by
    unfold normalProlongationLambda
    rw [hJetCalc.1.2.2.2.2.2.2.1 N analyticAt_const (((analyticAt_const.fun_mul hσ_x₁).fun_mul hrho_an₁).fun_add hmp_an₁),
      hJetCalc.1.2.2.2.2.2.2.1 N analyticAt_const (((analyticAt_const.fun_mul hσ_x₂).fun_mul hrho_an₂).fun_add hmp_an₂),
      hJetCalc.1.2.2.2.2.2.1 N ((analyticAt_const.fun_mul hσ_x₁).fun_mul hrho_an₁) hmp_an₁,
      hJetCalc.1.2.2.2.2.2.1 N ((analyticAt_const.fun_mul hσ_x₂).fun_mul hrho_an₂) hmp_an₂,
      hJetCalc.1.2.2.2.2.2.2.1 N (analyticAt_const.fun_mul hσ_x₁) hrho_an₁,
      hJetCalc.1.2.2.2.2.2.2.1 N (analyticAt_const.fun_mul hσ_x₂) hrho_an₂,
      hJetCalc.1.2.2.2.2.2.2.1 N analyticAt_const hσ_x₁,
      hJetCalc.1.2.2.2.2.2.2.1 N analyticAt_const hσ_x₂,
      hσ_eq x hx, hrho_eq, hmp_eq]
  exact ⟨hgrad_eq x hx, hrho_eq, hI_eq, hlam_eq⟩

/-! ### Part 6: Main Theorem Assembly (`S_6_3_analytic_six_component_comparison_v1_v1`) -/

theorem S_6_3_analytic_six_component_comparison_v1_v1
    (hProp54 : T_5_4_normal_tractor_prolongation_v1)
    (hJetCalc : T_5_ft14_step_jet_calculus_v1)
    (hCartanTaylor : T_6_3_direct_cartan_taylor_construction)
    (hFormal : T_6_3_metric_coefficient_comparison)
    (hGermTaylor : T_6_3_amplitude_metric_entry_germ_eq_of_taylor)
    (hTail : T_6_3_cauchy_tail)
    (hHasSum : T_6_3_taylor_hasSum)
    (hValOne : T_6_jet_trunc_value_at_one)
    (hCompCong : T_6_jet_multivariate_comp_congruent)
    (hJointMet : T_6_3_launch_joint_finite_metric_from_storage) :
    T_6_3_analytic_six_component_comparison_v1 := by
  refine ⟨fun {_ _ _ _ _} _ ha hW hB => asc_clause1 hProp54 hJetCalc hTail hHasSum hValOne ha hW hB, ?_⟩
  -- Clause (2)
  intro k P a E W F B hP ha _hE hW hF _hSixF hB hAgree
  dsimp only
  obtain ⟨hC1a, U_B, rUnif, M_I, _, hUB_ret, _, hrUnif_pos, hrUnif_le, hMI_nn, _, _, hMI_bd, hC1b_tail⟩ :=
    asc_clause1 hProp54 hJetCalc hTail hHasSum hValOne ha hW hB
  obtain ⟨X_ext, _, _, hXExt, _, _, _, _, _, _⟩ := hAgree
  obtain ⟨J_W, hJW⟩ := hCartanTaylor P k a W hW
  obtain ⟨⟨hBOpen, hBRet, hBBase⟩, hBufB, hTc1, hTcTb, _, hHolB, _, _, hBAll⟩ := hB
  obtain ⟨hPtB_pos, _, _, _, _, _, _, hCorePtB, _, _, hBufSB⟩ := hBufB
  obtain ⟨_, hTbTin, hWrad, hWMetAn, _, hWAll⟩ := hW
  have h2a : ∀ p ∈ storedJetComparisonBase F B, ∀ N : ℕ,
      ∀ (L : FiniteSourceMetricLift) (A : FinitePhysicalRayFlow)
        (normalized' : ℂ → RayTuple K5Chart) (Y : ℂ → StoredRayTuple ℂ),
        IsFiniteSixComponentProlongationWitness P a E F N p L A normalized' Y →
        let χ_F : ℂ → MPt → MPt := fun ε => storedEval (Y ε) true
        let σ_F : ℂ → MPt → ℂ := fun ε => Y ε (.density false)
        let g_aux_F : ℂ → MetricField := fun ε => generationAuxMetric (Y ε) (L.metric ε)
        let I_F : ℂ → MPt → Fin 6 → ℂ := fun ε => normalProlongationI (g_aux_F ε) (σ_F ε)
        ∃ rCommon : ℝ, 0 < rCommon ∧
          rCommon ≤ (F.domain N p).pointRadius ∧ rCommon ≤ B.D.pointRadius ∧
          ∀ x ∈ Metric.ball (0 : MPt) rCommon,
            (∀ a₁ b₁ : Index,
              jetTrunc N (fun ε => L.metric ε x a₁ b₁) =
                jetTrunc N (fun ε => W.metric p ε x a₁ b₁) ∧
              jetTrunc N (fun ε => g_aux_F ε x a₁ b₁) =
                jetTrunc N (fun ε => generationAuxMetric (B.Y p ε) (W.metric p ε) x a₁ b₁)) ∧
            (∀ q : Fin 6,
              jetTrunc N (fun ε => I_F ε x q) =
                jetTrunc N (fun ε => normalProlongationI (generationAuxMetric (B.Y p ε) (W.metric p ε)) (B.Y p ε (.density false)) x q) ∧
              jetTrunc N (fun ε =>
                selectedAuxiliaryTractor (χ_F ε) (L.metric ε) (σ_F ε) (ε * a.label p) x q) =
                jetTrunc N (fun ε =>
                  selectedAuxiliaryTractor (storedEval (B.Y p ε) true) (W.metric p ε) (B.Y p ε (.density false)) (ε * a.label p) x q) ∧
              jetTrunc N (fun ε => I_F ε x q) =
                jetTrunc N (fun ε =>
                  selectedAuxiliaryTractor (storedEval (B.Y p ε) true) (W.metric p ε) (B.Y p ε (.density false)) (ε * a.label p) x q)) ∧
            (jetTrunc N (fun ε => σ_F ε x) = jetTrunc N (fun ε => B.Y p ε (.density false) x) ∧
             F.X N p (.density false) x = jetTrunc N (fun ε => B.Y p ε (.density false) x) ∧
             (∀ a₁ : Index,
               jetTrunc N (fun ε => normalGradient (g_aux_F ε) (σ_F ε) x a₁) =
                 jetTrunc N (fun ε => normalGradient (generationAuxMetric (B.Y p ε) (W.metric p ε)) (B.Y p ε (.density false)) x a₁)) ∧
             jetTrunc N (fun ε => normalProlongationRho (g_aux_F ε) (σ_F ε) x) =
               jetTrunc N (fun ε => normalProlongationRho (generationAuxMetric (B.Y p ε) (W.metric p ε)) (B.Y p ε (.density false)) x) ∧
             jetTrunc N (fun ε => normalProlongationLambda (g_aux_F ε) (σ_F ε) x) =
               jetTrunc N (fun ε => normalProlongationLambda (generationAuxMetric (B.Y p ε) (W.metric p ε)) (B.Y p ε (.density false)) x)) ∧
            (∀ ε ∈ Metric.closedBall (0 : ℂ) B.Tc,
              HasSameAuxiliaryWholeSectionAt (storedEval (B.Y p ε) true) (W.metric p ε) (B.Y p ε (.density false)) (ε * a.label p) x) ∧
            (∀ q : Fin 6,
              HasSum (ampTaylorCoeff (fun ε => normalProlongationI (generationAuxMetric (B.Y p ε) (W.metric p ε)) (B.Y p ε (.density false)) x q))
                (normalProlongationI (generationAuxMetric (B.Y p 1) (W.metric p 1)) (B.Y p 1 (.density false)) x q) ∧
              ∀ M : ℝ, (∀ ε : ℂ, ‖ε‖ = B.Tc → ‖normalProlongationI (generationAuxMetric (B.Y p ε) (W.metric p ε)) (B.Y p ε (.density false)) x q‖ ≤ M) →
                ∀ Tstar : ℝ, 1 < Tstar → Tstar < B.Tc →
                  ‖normalProlongationI (generationAuxMetric (B.Y p 1) (W.metric p 1)) (B.Y p 1 (.density false)) x q -
                      polynomialValueAtOne N (jetTrunc N (fun ε => I_F ε x q))‖ ≤
                    M * (Tstar ^ (N + 1))⁻¹ / (1 - Tstar⁻¹)) := by
    intro p hp N L A normalized' Y hWit
    dsimp only
    let χ_F : ℂ → MPt → MPt := fun ε => storedEval (Y ε) true
    let σ_F : ℂ → MPt → ℂ := fun ε => Y ε (.density false)
    let g_aux_F : ℂ → MetricField := fun ε => generationAuxMetric (Y ε) (L.metric ε)
    let I_F : ℂ → MPt → Fin 6 → ℂ := fun ε => normalProlongationI (g_aux_F ε) (σ_F ε)
    let χ_B : ℂ → MPt → MPt := fun ε => storedEval (B.Y p ε) true
    let σ_B : ℂ → MPt → ℂ := fun ε => B.Y p ε (.density false)
    let g_aux_B : ℂ → MetricField := fun ε => generationAuxMetric (B.Y p ε) (W.metric p ε)
    let I_B : ℂ → MPt → Fin 6 → ℂ := fun ε => normalProlongationI (g_aux_B ε) (σ_B ε)
    obtain ⟨hBufF, hFM_F, _⟩ := hF.2.2 N p hp.1
    have ⟨hPtF_pos, _, _, _, _, _, _, hCorePtF, _, _, hBufSF⟩ := hBufF
    obtain ⟨_, _, _, hTrans, _, _, hCenter0, hAnY, hEvY, _, hFX, _, _, _,
      rSec, hrSec_pos, hrSec_pt, _, hPerSec, _, _, hFM_tay⟩ := hWit
    obtain ⟨rB, hrB_pos, hrB_le, hB_fib, hB_anSum⟩ := hC1a p hp.2
    -- Step 1: Joint analyticity of `L.metric` at `(0, 0)` and metric germ equality `L.metric ≡ W.metric p` mod `ε^(N+1)`
    have holL : ∀ i j, AnalyticAt ℂ (fun u : ℂ × Point => L.metric u.1 u.2 i j) (0, 0) :=
      hJointMet P hP Y normalized' hBufF ⟨hTrans.1, hTrans.2.1, hTrans.2.2.1⟩ hCenter0 hAnY
        (hEvY.mono fun ε h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1,
          h.2.2.2.2.2.1, h.2.2.2.2.2.2.1⟩)
    have hMetGerm : ∀ i j : Index,
        (fun x => jetTrunc N (fun ε => L.metric ε x i j)) =ᶠ[𝓝 (0 : Point)]
          fun x => jetTrunc N (fun ε => W.metric p ε x i j) := by
      obtain ⟨hJW_fin, HW, hHWev, hJW_coeff⟩ := hJW N p (hBBase hp.2)
      have hCoeffEq : ∀ i j d, MvPowerSeries.coeff d (F.formalMetric N p i j) =
          MvPowerSeries.coeff d (J_W N p i j) :=
        hFormal N (JetAlgebra N) (AlgHom.id ℂ (JetAlgebra N))
          (generationFormalLambda N (a.label p)) (J_W N p) (F.formalMetric N p)
          hJW_fin.1 hJW_fin.2.1 hJW_fin.2.2.1 hFM_F.1 hFM_F.2.1 hFM_F.2.2.1
          (fun r u => (hFM_F.2.2.2 r u).trans (hJW_fin.2.2.2 r u).symm)
      intro i j
      have holW : AnalyticAt ℂ (fun u : ℂ × Point => W.metric p u.1 u.2 i j) (0, 0) :=
        (hWMetAn i j (p, 0, 0) ⟨hBBase hp.2, Metric.mem_ball_self (zero_lt_one.trans (hTc1.trans (hTcTb.trans hTbTin))),
          Metric.mem_ball_self hWrad⟩).comp_of_eq (analyticAt_const.prod analyticAt_id) rfl
      obtain ⟨δL, hδL, hBL⟩ := Metric.eventually_nhds_iff.mp (holL i j).eventually_analyticAt
      obtain ⟨δW, hδW, hBW⟩ := Metric.eventually_nhds_iff.mp holW.eventually_analyticAt
      let ρ : ℝ := min (δL / 2) (δW / 2)
      have hρ : 0 < ρ := lt_min (half_pos hδL) (half_pos hδW)
      refine hGermTaylor N isOpen_ball (Metric.mem_ball_self hρ) hρ
        (fun u => L.metric u.1 u.2 i j) (fun u => W.metric p u.1 u.2 i j) ?_ ?_ ?_
      · rintro ⟨ε, y⟩ ⟨hε, hy⟩
        exact hBL (by rw [Prod.dist_eq, max_lt_iff]; exact ⟨(Metric.mem_ball.mp hε).trans_le ((min_le_left _ _).trans (half_lt_self hδL).le),
          (Metric.mem_ball.mp hy).trans_le ((min_le_left _ _).trans (half_lt_self hδL).le)⟩)
      · rintro ⟨ε, y⟩ ⟨hε, hy⟩
        exact hBW (by rw [Prod.dist_eq, max_lt_iff]; exact ⟨(Metric.mem_ball.mp hε).trans_le ((min_le_right _ _).trans (half_lt_self hδW).le),
          (Metric.mem_ball.mp hy).trans_le ((min_le_right _ _).trans (half_lt_self hδW).le)⟩)
      · intro d
        rw [← hFM_tay i j d, hCoeffEq i j d, hJW_coeff i j d]
        refine hJetCalc.1.2.1 N ?_
        filter_upwards [hHWev] with ε ⟨hA, hH⟩
        rw [hH]
        change MvPowerSeries.coeff d (ActualSpinTaylor.taylor (fun y => W.metric p ε y i j) (hA i j)) =
          MvPowerSeries.coeff d (spatialTaylorSlice (fun u : ℂ × Point => W.metric p u.1 u.2 i j) ε)
        simp only [spatialTaylorSlice, dite_eq_left (hA i j)]
    -- Step 2: Stored germ equalities `σ_F ≡ σ_B` and `χ_F ≡ χ_B` near `0`
    have hσ_germ : (fun x => jetTrunc N (fun ε => σ_F ε x)) =ᶠ[𝓝 (0 : MPt)]
        fun x => jetTrunc N (fun ε => σ_B ε x) := by
      obtain ⟨V, hVopen, hVcore, hVsub, hVeq⟩ := hXExt.1 N (.density false)
      have h0in : (p, (0 : MPt)) ∈ V := hVcore ⟨hp, rfl⟩
      have hmem : ∀ᶠ x in 𝓝 (0 : MPt), (p, x) ∈ V :=
        (continuousAt_const.prodMk continuousAt_id).eventually (hVopen.mem_nhds h0in)
      filter_upwards [hmem, Metric.ball_mem_nhds (0 : MPt) hPtF_pos, Metric.ball_mem_nhds (0 : MPt) hPtB_pos] with
        x hpx hxF hxB
      have h1 := hFX (.density false) x ((hCorePtF x hxF).2.1 false)
      have h2 := hVeq hpx
      have h3 := hXExt.2 N p hp (.density false) x ((hCorePtB x hxB).2.1 false)
      exact h1.symm.trans (h2.symm.trans h3)
    have hχ_germ : ∀ s : Index, (fun x => jetTrunc N (fun ε => χ_F ε x s)) =ᶠ[𝓝 (0 : MPt)]
        fun x => jetTrunc N (fun ε => χ_B ε x s) := fun s => by
      obtain ⟨V, hVopen, hVcore, hVsub, hVeq⟩ := hXExt.1 N (.evaluation true s)
      have h0in : (p, (0 : MPt)) ∈ V := hVcore ⟨hp, rfl⟩
      have hmem : ∀ᶠ x in 𝓝 (0 : MPt), (p, x) ∈ V :=
        (continuousAt_const.prodMk continuousAt_id).eventually (hVopen.mem_nhds h0in)
      filter_upwards [hmem, Metric.ball_mem_nhds (0 : MPt) hPtF_pos, Metric.ball_mem_nhds (0 : MPt) hPtB_pos] with
        x hpx hxF hxB
      have h1 := hFX (.evaluation true s) x ((hCorePtF x hxF).1 true s)
      have h2 := hVeq hpx
      have h3 := hXExt.2 N p hp (.evaluation true s) x ((hCorePtB x hxB).1 true s)
      exact h1.symm.trans (h2.symm.trans h3)
    -- Step 3: Joint analyticity of `χ_F, σ_F, g_aux_F, χ_B, σ_B, g_aux_B` and nondegeneracy at `(0, 0)`
    have hσF_an0 : AnalyticAt ℂ (fun u : ℂ × MPt => σ_F u.1 u.2) (0, 0) :=
      (hAnY (.density false) ((0 : GenerationParam 0), 0, 0)
        ⟨Set.mem_univ _, Metric.mem_closedBall_self le_rfl,
          (hBufSF (.density false)).2.2.1 ((hCorePtF 0 (Metric.mem_ball_self hPtF_pos)).2.1 false)⟩).comp_of_eq
        (analyticAt_const.prod (analyticAt_fst.prod analyticAt_snd)) rfl
    have hχF_an0 : AnalyticAt ℂ (fun u : ℂ × MPt => χ_F u.1 u.2) (0, 0) :=
      AnalyticAt.pi fun s =>
        (hAnY (.evaluation true s) ((0 : GenerationParam 0), 0, 0)
          ⟨Set.mem_univ _, Metric.mem_closedBall_self le_rfl,
            (hBufSF (.evaluation true s)).2.2.1 ((hCorePtF 0 (Metric.mem_ball_self hPtF_pos)).1 true s)⟩).comp_of_eq
          (analyticAt_const.prod (analyticAt_fst.prod analyticAt_snd)) rfl
    have hσB_an0 : AnalyticAt ℂ (fun u : ℂ × MPt => σ_B u.1 u.2) (0, 0) :=
      (hHolB (.density false) (p, 0, 0)
        ⟨hp.2, Metric.mem_closedBall_self (zero_lt_one.trans hTc1).le,
          (hBufSB (.density false)).2.2.1 ((hCorePtB 0 (Metric.mem_ball_self hPtB_pos)).2.1 false)⟩).comp_of_eq
        (analyticAt_const.prod (analyticAt_fst.prod analyticAt_snd)) rfl
    have hχB_an0 : AnalyticAt ℂ (fun u : ℂ × MPt => χ_B u.1 u.2) (0, 0) :=
      AnalyticAt.pi fun s =>
        (hHolB (.evaluation true s) (p, 0, 0)
          ⟨hp.2, Metric.mem_closedBall_self (zero_lt_one.trans hTc1).le,
            (hBufSB (.evaluation true s)).2.2.1 ((hCorePtB 0 (Metric.mem_ball_self hPtB_pos)).1 true s)⟩).comp_of_eq
          (analyticAt_const.prod (analyticAt_fst.prod analyticAt_snd)) rfl
    have hχF0 : χ_F 0 0 = 0 := by
      rcases h0 : normalized' 0 with ⟨_, _, _, _, _, _, _, _, _, _, _⟩
      have hC0 := hCenter0; rw [h0] at hC0; exact hC0.2.1
    have hχB0 : χ_B 0 0 = 0 := by
      have hC0 := (hBAll p hp.2 0 (Metric.mem_closedBall_self (zero_lt_one.trans hTc1).le)).2.2.2.2.2.2.1
      rcases h0 : B.ray p 0 with ⟨_, _, _, _, _, _, _, _, _, _, _⟩
      rw [h0] at hC0; exact hC0.2.1
    have hJF_an0 : ∀ a₁ b₁, AnalyticAt ℂ (fun u : ℂ × MPt => jacobian (χ_F u.1) u.2 a₁ b₁) (0, 0) :=
      fun a₁ b₁ => by
        refine (analyticAt_coordinatePartial (analyticAt_pi_iff.mp hχF_an0 a₁) b₁).congr ?_
        filter_upwards [hχF_an0.eventually_analyticAt] with u hu
        have hs := asc_analyticAt_spatial_slice (analyticAt_pi_iff.mp hu a₁)
        have hχs : DifferentiableAt ℂ (χ_F u.1) u.2 :=
          (hu.comp_of_eq (analyticAt_const.prod analyticAt_id) rfl).differentiableAt
        change coordPartial b₁ (fun y => χ_F u.1 y a₁) u.2 = jacobian (χ_F u.1) u.2 a₁ b₁
        unfold jacobian; rw [ActualSpinTaylor.coordPartial_eq_fderiv _ u.2 hs.differentiableAt b₁, LinearMap.toMatrix'_apply]
        have hp' := (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Index => ℂ) a₁).hasFDerivAt.comp u.2 hχs.hasFDerivAt
        exact congrArg (fun M : MPt →L[ℂ] ℂ => M (Pi.single b₁ 1)) hp'.fderiv
    have hJB_an0 : ∀ a₁ b₁, AnalyticAt ℂ (fun u : ℂ × MPt => jacobian (χ_B u.1) u.2 a₁ b₁) (0, 0) :=
      fun a₁ b₁ => by
        refine (analyticAt_coordinatePartial (analyticAt_pi_iff.mp hχB_an0 a₁) b₁).congr ?_
        filter_upwards [hχB_an0.eventually_analyticAt] with u hu
        have hs := asc_analyticAt_spatial_slice (analyticAt_pi_iff.mp hu a₁)
        have hχs : DifferentiableAt ℂ (χ_B u.1) u.2 :=
          (hu.comp_of_eq (analyticAt_const.prod analyticAt_id) rfl).differentiableAt
        change coordPartial b₁ (fun y => χ_B u.1 y a₁) u.2 = jacobian (χ_B u.1) u.2 a₁ b₁
        unfold jacobian; rw [ActualSpinTaylor.coordPartial_eq_fderiv _ u.2 hs.differentiableAt b₁, LinearMap.toMatrix'_apply]
        have hp' := (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Index => ℂ) a₁).hasFDerivAt.comp u.2 hχs.hasFDerivAt
        exact congrArg (fun M : MPt →L[ℂ] ℂ => M (Pi.single b₁ 1)) hp'.fderiv
    have holW0 : ∀ a₁ b₁, AnalyticAt ℂ (fun u : ℂ × MPt => W.metric p u.1 u.2 a₁ b₁) (0, 0) := fun a₁ b₁ =>
      (hWMetAn a₁ b₁ (p, 0, 0) ⟨hBBase hp.2, Metric.mem_ball_self (zero_lt_one.trans (hTc1.trans (hTcTb.trans hTbTin))),
        Metric.mem_ball_self hWrad⟩).comp_of_eq (analyticAt_const.prod analyticAt_id) rfl
    have hLχ_an0 : ∀ a₁ b₁, AnalyticAt ℂ (fun u : ℂ × MPt => L.metric u.1 (χ_F u.1 u.2) a₁ b₁) (0, 0) :=
      fun a₁ b₁ => (holL a₁ b₁).comp_of_eq (analyticAt_fst.prod hχF_an0) (Prod.ext rfl hχF0)
    have hWχ_an0 : ∀ a₁ b₁, AnalyticAt ℂ (fun u : ℂ × MPt => W.metric p u.1 (χ_B u.1 u.2) a₁ b₁) (0, 0) :=
      fun a₁ b₁ => (holW0 a₁ b₁).comp_of_eq (analyticAt_fst.prod hχB_an0) (Prod.ext rfl hχB0)
    have hgauxF_an0 : ∀ a₁ b₁, AnalyticAt ℂ (fun u : ℂ × MPt => g_aux_F u.1 u.2 a₁ b₁) (0, 0) := fun a₁ b₁ => by
      have hpb : AnalyticAt ℂ (fun u : ℂ × MPt => pullback (χ_F u.1) (L.metric u.1) u.2 a₁ b₁) (0, 0) := by
        have hdef : (fun u : ℂ × MPt => pullback (χ_F u.1) (L.metric u.1) u.2 a₁ b₁) =
            fun u => ∑ j : Index, ∑ l : Index, (jacobian (χ_F u.1) u.2 j a₁ * L.metric u.1 (χ_F u.1 u.2) j l) * jacobian (χ_F u.1) u.2 l b₁ :=
          funext fun u => ActualRicciCoordinateNaturality.pullback_entry (χ_F u.1) (L.metric u.1) u.2 a₁ b₁
        rw [hdef]
        exact Finset.analyticAt_fun_sum Finset.univ fun j _ => Finset.analyticAt_fun_sum Finset.univ fun l _ =>
          ((hJF_an0 j a₁).fun_mul (hLχ_an0 j l)).fun_mul (hJF_an0 l b₁)
      exact (hσF_an0.pow 2).fun_mul hpb
    have hgauxB_an0 : ∀ a₁ b₁, AnalyticAt ℂ (fun u : ℂ × MPt => g_aux_B u.1 u.2 a₁ b₁) (0, 0) := fun a₁ b₁ => by
      have hpb : AnalyticAt ℂ (fun u : ℂ × MPt => pullback (χ_B u.1) (W.metric p u.1) u.2 a₁ b₁) (0, 0) := by
        have hdef : (fun u : ℂ × MPt => pullback (χ_B u.1) (W.metric p u.1) u.2 a₁ b₁) =
            fun u => ∑ j : Index, ∑ l : Index, (jacobian (χ_B u.1) u.2 j a₁ * W.metric p u.1 (χ_B u.1 u.2) j l) * jacobian (χ_B u.1) u.2 l b₁ :=
          funext fun u => ActualRicciCoordinateNaturality.pullback_entry (χ_B u.1) (W.metric p u.1) u.2 a₁ b₁
        rw [hdef]
        exact Finset.analyticAt_fun_sum Finset.univ fun j _ => Finset.analyticAt_fun_sum Finset.univ fun l _ =>
          ((hJB_an0 j a₁).fun_mul (hWχ_an0 j l)).fun_mul (hJB_an0 l b₁)
      exact (hσB_an0.pow 2).fun_mul hpb
    have hgF0_det : (g_aux_F 0 0).det ≠ 0 := (hEvY.self_of_nhds.2.2.1 0 (Metric.mem_ball_self hPtF_pos)).1
    have hgB0_det : (g_aux_B 0 0).det ≠ 0 :=
      ((hBAll p hp.2 0 (Metric.mem_closedBall_self (zero_lt_one.trans hTc1).le)).2.2.2.1 0 (Metric.mem_ball_self hPtB_pos)).1
    -- Step 4: Collect one common ball `ball (0 : MPt) rCommon` where all germs, analyticities, and nondegeneracies hold
    have hnear0 : ∀ᶠ x in 𝓝 (0 : MPt),
        (∀ a₁ b₁, jetTrunc N (fun ε => L.metric ε x a₁ b₁) = jetTrunc N (fun ε => W.metric p ε x a₁ b₁)) ∧
        jetTrunc N (fun ε => σ_F ε x) = jetTrunc N (fun ε => σ_B ε x) ∧
        (∀ s, jetTrunc N (fun ε => χ_F ε x s) = jetTrunc N (fun ε => χ_B ε x s)) ∧
        AnalyticAt ℂ (fun u : ℂ × MPt => σ_F u.1 u.2) (0, x) ∧
        AnalyticAt ℂ (fun u : ℂ × MPt => σ_B u.1 u.2) (0, x) ∧
        AnalyticAt ℂ (fun u : ℂ × MPt => χ_F u.1 u.2) (0, x) ∧
        AnalyticAt ℂ (fun u : ℂ × MPt => χ_B u.1 u.2) (0, x) ∧
        (∀ a₁ b₁, AnalyticAt ℂ (fun u : ℂ × MPt => L.metric u.1 u.2 a₁ b₁) (0, x)) ∧
        (∀ a₁ b₁, AnalyticAt ℂ (fun u : ℂ × MPt => W.metric p u.1 u.2 a₁ b₁) (0, x)) ∧
        (∀ a₁ b₁, AnalyticAt ℂ (fun u : ℂ × MPt => g_aux_F u.1 u.2 a₁ b₁) (0, x)) ∧
        (∀ a₁ b₁, AnalyticAt ℂ (fun u : ℂ × MPt => g_aux_B u.1 u.2 a₁ b₁) (0, x)) ∧
        (∀ a₁ b₁, AnalyticAt ℂ (fun u : ℂ × MPt => jacobian (χ_F u.1) u.2 a₁ b₁) (0, x)) ∧
        (∀ a₁ b₁, AnalyticAt ℂ (fun u : ℂ × MPt => jacobian (χ_B u.1) u.2 a₁ b₁) (0, x)) ∧
        (∀ a₁ b₁, AnalyticAt ℂ (fun u : ℂ × MPt => L.metric u.1 (χ_F u.1 u.2) a₁ b₁) (0, x)) ∧
        (∀ a₁ b₁, AnalyticAt ℂ (fun u : ℂ × MPt => W.metric p u.1 (χ_B u.1 u.2) a₁ b₁) (0, x)) ∧
        (g_aux_F 0 x).det ≠ 0 ∧ (g_aux_B 0 x).det ≠ 0 ∧
        (∀ a₁ b₁, AnalyticAt ℂ (fun u : ℂ × MPt => L.metric u.1 u.2 a₁ b₁) (0, χ_F 0 x)) ∧
        (∀ a₁ b₁, AnalyticAt ℂ (fun u : ℂ × MPt => W.metric p u.1 u.2 a₁ b₁) (0, χ_F 0 x)) ∧
        (∀ a₁ b₁, ∀ᶠ y in 𝓝 (χ_F 0 x),
          jetTrunc N (fun ε => L.metric ε y a₁ b₁) = jetTrunc N (fun ε => W.metric p ε y a₁ b₁)) := by
      have h0x : Tendsto (fun x : MPt => ((0 : ℂ), x)) (𝓝 (0 : MPt)) (𝓝 ((0 : ℂ), (0 : MPt))) :=
        continuousAt_const.prodMk continuousAt_id
      have hχF0_tend : Tendsto (fun x : MPt => χ_F 0 x) (𝓝 (0 : MPt)) (𝓝 (0 : MPt)) := by
        have hcont : ContinuousAt (fun x : MPt => χ_F 0 x) 0 :=
          (AnalyticAt.comp_of_eq (g := fun u : ℂ × MPt => χ_F u.1 u.2)
            (f := fun x : MPt => ((0 : ℂ), x)) hχF_an0 (analyticAt_const.prod analyticAt_id) rfl).continuousAt
        simpa [hχF0] using hcont.tendsto
      have hmet_all : ∀ᶠ x in 𝓝 (0 : MPt), ∀ a₁ b₁,
          jetTrunc N (fun ε => L.metric ε x a₁ b₁) = jetTrunc N (fun ε => W.metric p ε x a₁ b₁) :=
        Filter.eventually_all.mpr fun a₁ => Filter.eventually_all.mpr fun b₁ => hMetGerm a₁ b₁
      have hχ_all : ∀ᶠ x in 𝓝 (0 : MPt), ∀ s, jetTrunc N (fun ε => χ_F ε x s) = jetTrunc N (fun ε => χ_B ε x s) :=
        Filter.eventually_all.mpr hχ_germ
      have hL_ev : ∀ᶠ x in 𝓝 (0 : MPt), ∀ a₁ b₁, AnalyticAt ℂ (fun u : ℂ × MPt => L.metric u.1 u.2 a₁ b₁) (0, x) :=
        Filter.eventually_all.mpr fun a₁ => Filter.eventually_all.mpr fun b₁ => h0x.eventually (holL a₁ b₁).eventually_analyticAt
      have hW_ev : ∀ᶠ x in 𝓝 (0 : MPt), ∀ a₁ b₁, AnalyticAt ℂ (fun u : ℂ × MPt => W.metric p u.1 u.2 a₁ b₁) (0, x) :=
        Filter.eventually_all.mpr fun a₁ => Filter.eventually_all.mpr fun b₁ => h0x.eventually (holW0 a₁ b₁).eventually_analyticAt
      have hgF_ev : ∀ᶠ x in 𝓝 (0 : MPt), ∀ a₁ b₁, AnalyticAt ℂ (fun u : ℂ × MPt => g_aux_F u.1 u.2 a₁ b₁) (0, x) :=
        Filter.eventually_all.mpr fun a₁ => Filter.eventually_all.mpr fun b₁ => h0x.eventually (hgauxF_an0 a₁ b₁).eventually_analyticAt
      have hgB_ev : ∀ᶠ x in 𝓝 (0 : MPt), ∀ a₁ b₁, AnalyticAt ℂ (fun u : ℂ × MPt => g_aux_B u.1 u.2 a₁ b₁) (0, x) :=
        Filter.eventually_all.mpr fun a₁ => Filter.eventually_all.mpr fun b₁ => h0x.eventually (hgauxB_an0 a₁ b₁).eventually_analyticAt
      have hJF_ev : ∀ᶠ x in 𝓝 (0 : MPt), ∀ a₁ b₁, AnalyticAt ℂ (fun u : ℂ × MPt => jacobian (χ_F u.1) u.2 a₁ b₁) (0, x) :=
        Filter.eventually_all.mpr fun a₁ => Filter.eventually_all.mpr fun b₁ => h0x.eventually (hJF_an0 a₁ b₁).eventually_analyticAt
      have hJB_ev : ∀ᶠ x in 𝓝 (0 : MPt), ∀ a₁ b₁, AnalyticAt ℂ (fun u : ℂ × MPt => jacobian (χ_B u.1) u.2 a₁ b₁) (0, x) :=
        Filter.eventually_all.mpr fun a₁ => Filter.eventually_all.mpr fun b₁ => h0x.eventually (hJB_an0 a₁ b₁).eventually_analyticAt
      have hLχ_ev : ∀ᶠ x in 𝓝 (0 : MPt), ∀ a₁ b₁, AnalyticAt ℂ (fun u : ℂ × MPt => L.metric u.1 (χ_F u.1 u.2) a₁ b₁) (0, x) :=
        Filter.eventually_all.mpr fun a₁ => Filter.eventually_all.mpr fun b₁ => h0x.eventually (hLχ_an0 a₁ b₁).eventually_analyticAt
      have hWχ_ev : ∀ᶠ x in 𝓝 (0 : MPt), ∀ a₁ b₁, AnalyticAt ℂ (fun u : ℂ × MPt => W.metric p u.1 (χ_B u.1 u.2) a₁ b₁) (0, x) :=
        Filter.eventually_all.mpr fun a₁ => Filter.eventually_all.mpr fun b₁ => h0x.eventually (hWχ_an0 a₁ b₁).eventually_analyticAt
      have hdetF_ev : ∀ᶠ x in 𝓝 (0 : MPt), (g_aux_F 0 x).det ≠ 0 :=
        h0x.eventually ((AnalyticMatrixInverse.analyticAt_det (fun u : ℂ × MPt => g_aux_F u.1 u.2) hgauxF_an0).continuousAt.eventually_ne hgF0_det)
      have hdetB_ev : ∀ᶠ x in 𝓝 (0 : MPt), (g_aux_B 0 x).det ≠ 0 :=
        h0x.eventually ((AnalyticMatrixInverse.analyticAt_det (fun u : ℂ × MPt => g_aux_B u.1 u.2) hgauxB_an0).continuousAt.eventually_ne hgB0_det)
      have hmet_nhds : ∀ᶠ x in 𝓝 (0 : MPt), ∀ a₁ b₁, ∀ᶠ y in 𝓝 (χ_F 0 x),
          jetTrunc N (fun ε => L.metric ε y a₁ b₁) = jetTrunc N (fun ε => W.metric p ε y a₁ b₁) :=
        Filter.eventually_all.mpr fun a₁ => Filter.eventually_all.mpr fun b₁ =>
          hχF0_tend.eventually (hMetGerm a₁ b₁).eventually_nhds
      filter_upwards [hmet_all, hσ_germ, hχ_all,
        h0x.eventually hσF_an0.eventually_analyticAt, h0x.eventually hσB_an0.eventually_analyticAt,
        h0x.eventually hχF_an0.eventually_analyticAt, h0x.eventually hχB_an0.eventually_analyticAt,
        hL_ev, hW_ev, hgF_ev, hgB_ev, hJF_ev, hJB_ev, hLχ_ev, hWχ_ev,
        hdetF_ev, hdetB_ev, hχF0_tend.eventually hL_ev, hχF0_tend.eventually hW_ev, hmet_nhds] with
        x h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20
      exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20⟩
    obtain ⟨rNear, hrNear_pos, hNearBall⟩ := Metric.eventually_nhds_iff.mp hnear0
    let rCommon : ℝ := min rSec (min rB (rNear / 2))
    have hrC_pos : 0 < rCommon := lt_min hrSec_pos (lt_min hrB_pos (half_pos hrNear_pos))
    have hrC_sec : rCommon ≤ rSec := min_le_left _ _
    have hrC_B : rCommon ≤ rB := (min_le_right _ _).trans (min_le_left _ _)
    have hrC_near : rCommon < rNear :=
      ((min_le_right _ _).trans (min_le_right _ _)).trans_lt (half_lt_self hrNear_pos)
    have hNearMem : ∀ y ∈ Metric.ball (0 : MPt) rCommon, dist y 0 < rNear := fun y hy => by
      simpa [dist_zero_right] using (mem_ball_zero_iff.mp hy).trans hrC_near
    -- Deduce `g_aux_F ≡ g_aux_B` on `ball 0 rCommon`
    have hgaux_eq : ∀ y ∈ Metric.ball (0 : MPt) rCommon, ∀ a₁ b₁,
        jetTrunc N (fun ε => g_aux_F ε y a₁ b₁) = jetTrunc N (fun ε => g_aux_B ε y a₁ b₁) := by
      intro y hy a₁ b₁
      obtain ⟨_, hσ_y, hχ_y, hσF_y, hσB_y, hχF_y, hχB_y, _, _, _, _, hJF_y, hJB_y, hLχ_y, hWχ_y,
        _, _, hLχ0_y, hWχ0_y, hMetN_y⟩ := hNearBall (hNearMem y hy)
      have hJ_eq : ∀ j c, jetTrunc N (fun ε => jacobian (χ_F ε) y j c) =
          jetTrunc N (fun ε => jacobian (χ_B ε) y j c) := fun j c => by
        have hF_ev : (fun ε => jacobian (χ_F ε) y j c) =ᶠ[𝓝 (0 : ℂ)]
            fun ε => coordPartial c (fun z => χ_F ε z j) y := by
          have hev : ∀ᶠ ε in 𝓝 (0 : ℂ), AnalyticAt ℂ (fun u : ℂ × MPt => χ_F u.1 u.2) (ε, y) :=
            (continuousAt_id.prodMk continuousAt_const).eventually hχF_y.eventually_analyticAt
          filter_upwards [hev] with ε hε
          have hs := asc_analyticAt_spatial_slice (analyticAt_pi_iff.mp hε j)
          have hχs : DifferentiableAt ℂ (χ_F ε) y :=
            (AnalyticAt.comp_of_eq (g := fun u : ℂ × MPt => χ_F u.1 u.2)
              (f := fun z : MPt => (ε, z)) hε (analyticAt_const.prod analyticAt_id) rfl).differentiableAt
          unfold jacobian
          rw [ActualSpinTaylor.coordPartial_eq_fderiv _ y hs.differentiableAt c, LinearMap.toMatrix'_apply]
          have hp' := (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Index => ℂ) j).hasFDerivAt.comp y hχs.hasFDerivAt
          exact (congrArg (fun M : MPt →L[ℂ] ℂ => M (Pi.single c 1)) hp'.fderiv).symm
        have hB_ev : (fun ε => jacobian (χ_B ε) y j c) =ᶠ[𝓝 (0 : ℂ)]
            fun ε => coordPartial c (fun z => χ_B ε z j) y := by
          have hev : ∀ᶠ ε in 𝓝 (0 : ℂ), AnalyticAt ℂ (fun u : ℂ × MPt => χ_B u.1 u.2) (ε, y) :=
            (continuousAt_id.prodMk continuousAt_const).eventually hχB_y.eventually_analyticAt
          filter_upwards [hev] with ε hε
          have hs := asc_analyticAt_spatial_slice (analyticAt_pi_iff.mp hε j)
          have hχs : DifferentiableAt ℂ (χ_B ε) y :=
            (AnalyticAt.comp_of_eq (g := fun u : ℂ × MPt => χ_B u.1 u.2)
              (f := fun z : MPt => (ε, z)) hε (analyticAt_const.prod analyticAt_id) rfl).differentiableAt
          unfold jacobian
          rw [ActualSpinTaylor.coordPartial_eq_fderiv _ y hs.differentiableAt c, LinearMap.toMatrix'_apply]
          have hp' := (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Index => ℂ) j).hasFDerivAt.comp y hχs.hasFDerivAt
          exact (congrArg (fun M : MPt →L[ℂ] ℂ => M (Pi.single c 1)) hp'.fderiv).symm
        rw [hJetCalc.1.2.1 N hF_ev, hJetCalc.1.2.1 N hB_ev]
        exact asc_jetTrunc_coordPartial_eq hJetCalc hrC_pos hy
          (fun z hz => analyticAt_pi_iff.mp (hNearBall (hNearMem z hz)).2.2.2.2.2.1 j)
          (fun z hz => analyticAt_pi_iff.mp (hNearBall (hNearMem z hz)).2.2.2.2.2.2.1 j)
          (fun z hz => (hNearBall (hNearMem z hz)).2.2.1 j) c
      have hLW_eq : ∀ j l, jetTrunc N (fun ε => L.metric ε (χ_F ε y) j l) =
          jetTrunc N (fun ε => W.metric p ε (χ_B ε y) j l) := fun j l =>
        hCompCong Index N (fun u => L.metric u.1 u.2 j l) (fun u => W.metric p u.1 u.2 j l)
          (fun ε => χ_F ε y) (fun ε => χ_B ε y)
          (AnalyticAt.comp_of_eq (g := fun u : ℂ × MPt => χ_F u.1 u.2)
            (f := fun ε : ℂ => (ε, y)) hχF_y (analyticAt_id.prod analyticAt_const) rfl)
          (AnalyticAt.comp_of_eq (g := fun u : ℂ × MPt => χ_B u.1 u.2)
            (f := fun ε : ℂ => (ε, y)) hχB_y (analyticAt_id.prod analyticAt_const) rfl)
          (hLχ0_y j l) (hWχ0_y j l) (hMetN_y j l) (funext fun s => hχ_y s)
      have hJF_p : ∀ j c, AnalyticAt ℂ (fun ε => jacobian (χ_F ε) y j c) 0 := fun j c =>
        asc_analyticAt_param_slice (f := fun ε z => jacobian (χ_F ε) z j c) (hJF_y j c)
      have hJB_p : ∀ j c, AnalyticAt ℂ (fun ε => jacobian (χ_B ε) y j c) 0 := fun j c =>
        asc_analyticAt_param_slice (f := fun ε z => jacobian (χ_B ε) z j c) (hJB_y j c)
      have hLχ_p : ∀ j l, AnalyticAt ℂ (fun ε => L.metric ε (χ_F ε y) j l) 0 := fun j l =>
        asc_analyticAt_param_slice (f := fun ε z => L.metric ε (χ_F ε z) j l) (hLχ_y j l)
      have hWχ_p : ∀ j l, AnalyticAt ℂ (fun ε => W.metric p ε (χ_B ε y) j l) 0 := fun j l =>
        asc_analyticAt_param_slice (f := fun ε z => W.metric p ε (χ_B ε z) j l) (hWχ_y j l)
      have hpb_eq : jetTrunc N (fun ε => pullback (χ_F ε) (L.metric ε) y a₁ b₁) =
          jetTrunc N (fun ε => pullback (χ_B ε) (W.metric p ε) y a₁ b₁) := by
        have hF_def : (fun ε => pullback (χ_F ε) (L.metric ε) y a₁ b₁) =
            fun ε => ∑ j : Index, ∑ l : Index, (jacobian (χ_F ε) y j a₁ * L.metric ε (χ_F ε y) j l) * jacobian (χ_F ε) y l b₁ :=
          funext fun ε => ActualRicciCoordinateNaturality.pullback_entry (χ_F ε) (L.metric ε) y a₁ b₁
        have hB_def : (fun ε => pullback (χ_B ε) (W.metric p ε) y a₁ b₁) =
            fun ε => ∑ j : Index, ∑ l : Index, (jacobian (χ_B ε) y j a₁ * W.metric p ε (χ_B ε y) j l) * jacobian (χ_B ε) y l b₁ :=
          funext fun ε => ActualRicciCoordinateNaturality.pullback_entry (χ_B ε) (W.metric p ε) y a₁ b₁
        rw [hF_def, hB_def,
          hJetCalc.1.2.2.2.2.2.2.2.2.2.1 N Finset.univ _ (fun j _ => Finset.analyticAt_fun_sum Finset.univ fun l _ =>
            ((hJF_p j a₁).fun_mul (hLχ_p j l)).fun_mul (hJF_p l b₁)),
          hJetCalc.1.2.2.2.2.2.2.2.2.2.1 N Finset.univ _ (fun j _ => Finset.analyticAt_fun_sum Finset.univ fun l _ =>
            ((hJB_p j a₁).fun_mul (hWχ_p j l)).fun_mul (hJB_p l b₁))]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hJetCalc.1.2.2.2.2.2.2.2.2.2.1 N Finset.univ _ (fun l _ =>
            ((hJF_p j a₁).fun_mul (hLχ_p j l)).fun_mul (hJF_p l b₁)),
          hJetCalc.1.2.2.2.2.2.2.2.2.2.1 N Finset.univ _ (fun l _ =>
            ((hJB_p j a₁).fun_mul (hWχ_p j l)).fun_mul (hJB_p l b₁))]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [hJetCalc.1.2.2.2.2.2.2.1 N ((hJF_p j a₁).fun_mul (hLχ_p j l)) (hJF_p l b₁),
          hJetCalc.1.2.2.2.2.2.2.1 N ((hJB_p j a₁).fun_mul (hWχ_p j l)) (hJB_p l b₁),
          hJetCalc.1.2.2.2.2.2.2.1 N (hJF_p j a₁) (hLχ_p j l),
          hJetCalc.1.2.2.2.2.2.2.1 N (hJB_p j a₁) (hWχ_p j l),
          hJ_eq j a₁, hLW_eq j l, hJ_eq l b₁]
      have hF_aux : (fun ε => g_aux_F ε y a₁ b₁) =
          fun ε => σ_F ε y ^ 2 * pullback (χ_F ε) (L.metric ε) y a₁ b₁ := by
        funext ε
        simp only [g_aux_F, generationAuxMetric, Matrix.smul_apply, smul_eq_mul, σ_F, χ_F]
      have hB_aux : (fun ε => g_aux_B ε y a₁ b₁) =
          fun ε => σ_B ε y ^ 2 * pullback (χ_B ε) (W.metric p ε) y a₁ b₁ := by
        funext ε
        simp only [g_aux_B, generationAuxMetric, Matrix.smul_apply, smul_eq_mul, σ_B, χ_B]
      rw [hF_aux, hB_aux]
      have hpbF_an : AnalyticAt ℂ (fun ε => pullback (χ_F ε) (L.metric ε) y a₁ b₁) 0 := by
        have hdef : (fun ε => pullback (χ_F ε) (L.metric ε) y a₁ b₁) =
            fun ε => ∑ j : Index, ∑ l : Index, (jacobian (χ_F ε) y j a₁ * L.metric ε (χ_F ε y) j l) * jacobian (χ_F ε) y l b₁ :=
          funext fun ε => ActualRicciCoordinateNaturality.pullback_entry (χ_F ε) (L.metric ε) y a₁ b₁
        rw [hdef]
        exact Finset.analyticAt_fun_sum Finset.univ fun j _ => Finset.analyticAt_fun_sum Finset.univ fun l _ =>
          ((hJF_p j a₁).fun_mul (hLχ_p j l)).fun_mul (hJF_p l b₁)
      have hpbB_an : AnalyticAt ℂ (fun ε => pullback (χ_B ε) (W.metric p ε) y a₁ b₁) 0 := by
        have hdef : (fun ε => pullback (χ_B ε) (W.metric p ε) y a₁ b₁) =
            fun ε => ∑ j : Index, ∑ l : Index, (jacobian (χ_B ε) y j a₁ * W.metric p ε (χ_B ε y) j l) * jacobian (χ_B ε) y l b₁ :=
          funext fun ε => ActualRicciCoordinateNaturality.pullback_entry (χ_B ε) (W.metric p ε) y a₁ b₁
        rw [hdef]
        exact Finset.analyticAt_fun_sum Finset.univ fun j _ => Finset.analyticAt_fun_sum Finset.univ fun l _ =>
          ((hJB_p j a₁).fun_mul (hWχ_p j l)).fun_mul (hJB_p l b₁)
      have hσF_p : AnalyticAt ℂ (fun ε => σ_F ε y) 0 := asc_analyticAt_param_slice (f := σ_F) hσF_y
      have hσB_p : AnalyticAt ℂ (fun ε => σ_B ε y) 0 := asc_analyticAt_param_slice (f := σ_B) hσB_y
      rw [hJetCalc.1.2.2.2.2.2.2.1 N (hσF_p.fun_pow 2) hpbF_an,
        hJetCalc.1.2.2.2.2.2.2.1 N (hσB_p.fun_pow 2) hpbB_an, hpb_eq]
      congr 1
      have hsq : ∀ f : ℂ → ℂ, (fun ε => f ε ^ 2) = fun ε => f ε * f ε := fun _ => funext fun _ => sq _
      rw [hsq, hsq, hJetCalc.1.2.2.2.2.2.2.1 N hσF_p hσF_p, hJetCalc.1.2.2.2.2.2.2.1 N hσB_p hσB_p, hσ_y]
    -- Propagate to `normalGradient`, `normalProlongationRho`, `normalProlongationI`, `normalProlongationLambda`
    have hProl := asc_jetTrunc_prolongation_eq hJetCalc hrC_pos
      (fun y hy => (hNearBall (hNearMem y hy)).2.2.2.2.2.2.2.2.2.1)
      (fun y hy => (hNearBall (hNearMem y hy)).2.2.2.2.2.2.2.2.2.2.1)
      (fun y hy => (hNearBall (hNearMem y hy)).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
      (fun y hy => (hNearBall (hNearMem y hy)).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
      (fun y hy => (hNearBall (hNearMem y hy)).2.2.2.1)
      (fun y hy => (hNearBall (hNearMem y hy)).2.2.2.2.1)
      hgaux_eq (fun y hy => (hNearBall (hNearMem y hy)).2.1)
    refine ⟨rCommon, hrC_pos, hrC_sec.trans hrSec_pt, hrC_B.trans hrB_le, fun x hx => ?_⟩
    have hxSec : x ∈ Metric.ball (0 : MPt) rSec := Metric.ball_subset_ball hrC_sec hx
    have hxB : x ∈ Metric.ball (0 : MPt) rB := Metric.ball_subset_ball hrC_B hx
    have hNx := hNearBall (hNearMem x hx)
    obtain ⟨hGr_eq, hRho_eq, hI_eq, hLam_eq⟩ := hProl x hx
    have hPerX := hPerSec x hxSec
    have hselB_eq : ∀ q : Fin 6, jetTrunc N (fun ε =>
        selectedAuxiliaryTractor (χ_B ε) (W.metric p ε) (σ_B ε) (ε * a.label p) x q) =
        jetTrunc N (fun ε => I_B ε x q) := fun q => by
      refine hJetCalc.1.2.1 N ?_
      filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (zero_lt_one.trans hTc1)] with ε hε
      exact ((hB_fib ε (Metric.ball_subset_closedBall hε)).2.1 x hxB).2.1 q
    refine ⟨fun a₁ b₁ => ⟨hNx.1 a₁ b₁, hgaux_eq x hx a₁ b₁⟩,
      fun q => ⟨hI_eq q, (hPerX.2.1 q).trans ((hI_eq q).trans (hselB_eq q).symm), (hI_eq q).trans (hselB_eq q).symm⟩,
      ⟨hNx.2.1, hPerX.1.trans hNx.2.1, hGr_eq, hRho_eq, hLam_eq⟩,
      fun ε hε => ((hB_fib ε hε).2.1 x hxB).1,
      fun q => ⟨(hB_anSum x hxB q).2, fun M hM Tstar hTs1 hTsTc => ?_⟩⟩
    have hAn_q := (hB_anSum x hxB q).1
    obtain ⟨_, htail⟩ := hTail ℂ (fun ε => I_B ε x q) B.Tc Tstar M hTs1 hTsTc
      (hAn_q.mono Metric.ball_subset_closedBall).differentiableOn hAn_q.continuousOn hM
    rw [hI_eq q, hValOne N (fun ε => I_B ε x q)]
    exact htail N
  refine ⟨h2a, ?_, ?_⟩
  · -- Clause (2b): Uniform retained-family 6-component Cauchy tail from finite 6-component jets
    refine ⟨rUnif, M_I, hrUnif_pos, hrUnif_le, hMI_nn, hMI_bd, fun p hp N L A normalized' Y hWit => ?_⟩
    have hpBase : p ∈ storedJetComparisonBase F B := ⟨hF.1.2.1 hp, hBRet hp⟩
    obtain ⟨rCommon, hrC_pos, hrC_F, _, hC⟩ := h2a p hpBase N L A normalized' Y hWit
    let rN : ℝ := min rUnif rCommon
    refine ⟨rN, lt_min hrUnif_pos hrC_pos, min_le_left _ _, (min_le_right _ _).trans hrC_F,
      fun x hx q => ?_⟩
    have hIeq := ((hC x (Metric.ball_subset_ball (min_le_right _ _) hx)).2.1 q).1
    refine ⟨hIeq, fun Tstar hTs1 hTsTc => ?_⟩
    rw [hIeq]
    exact (hC1b_tail Tstar hTs1 hTsTc p hp x (Metric.ball_subset_ball (min_le_left _ _) hx) q).2 N
  · -- Clause (2c): Ray-atlas rank-6 bundle & Cauchy storage comparison under `HasCanonicalSectionPreservation`
    intro hPres p hp N L A normalized' Y hWit
    refine ⟨?_, ?_⟩
    · intro ε hε
      change match normalized' ε, B.ray p ε with
        | (_, _, _, _, _, _, _, H_F, I_F_ray, Y_F_ray, _),
          (_, _, _, _, _, _, _, H_B, I_B_ray, Y_B_ray, _) =>
          ∀ i, ∀ z ∈ (F.domain N p).chart i ∩ B.D.chart i,
            I_F_ray i z = I_B_ray i z ∧
            Y_F_ray i z = Y_B_ray i z ∧
            bundleForm (H_F i z) (I_F_ray i z) (I_F_ray i z) =
              bundleForm (H_B i z) (I_B_ray i z) (I_B_ray i z) ∧
            bundleForm (H_F i z) (I_F_ray i z) (Y_F_ray i z) =
              bundleForm (H_B i z) (I_B_ray i z) (Y_B_ray i z) ∧
            bundleForm (H_F i z) (Y_F_ray i z) (Y_F_ray i z) =
              bundleForm (H_B i z) (Y_B_ray i z) (Y_B_ray i z)
      have hFBun := hWit.2.2.2.2.2.2.2.2.2.2.2.2.1 ε
      have hBBun := (hPres p hp.2 ε hε).2.1
      rcases hN : normalized' ε with ⟨_, _, _, _, _, _, _, H_F, I_F_ray, Y_F_ray, _⟩
      rcases hR : B.ray p ε with ⟨_, _, _, _, _, _, _, H_B, I_B_ray, Y_B_ray, _⟩
      rcases hW_r : W.ray p ε with ⟨_, _, _, _, _, _, _, _, _, _, _⟩
      rcases hC_r : B.comparison p ε with ⟨_, _, _, _, _, _⟩
      rw [hN] at hFBun
      rw [hR, hW_r, hC_r] at hBBun
      dsimp only
      have hBBun1 := hBBun.1
      intro i z hz
      have h1 := hFBun i z hz.1
      have h2 := hBBun1 i z hz.2
      refine ⟨h1.2.1.trans h2.1.symm, h1.2.2.1.trans h2.2.1.symm, ?_, ?_, ?_⟩
      · rw [h2.1, h1.2.2.2.1, h2.2.2.1]
      · rw [h2.1, h2.2.1, h1.2.2.2.2.1, h2.2.2.2.1]
      · rw [h2.2.1, h1.2.2.2.2.2.1, h2.2.2.2.2.1]
    · intro i q
      obtain ⟨V, hVopen, hVcore, hVsub, hVeq⟩ := hXExt.1 N (.cauchy i q)
      refine ⟨V, hVopen, hVcore, hVsub, fun v hv => ?_⟩
      have hvp := hVsub hv
      exact (hVeq hv).symm.trans (hXExt.2 N v.1 ⟨((hF.2.1 N (.cauchy i q)).2.2 v hvp.1).1, hvp.2.1⟩ (.cauchy i q) v.2 hvp.2.2)

end ProjectiveTwistorEinsteinGerms.Cards

end
