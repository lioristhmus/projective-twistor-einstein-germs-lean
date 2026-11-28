module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_ft14_step_s6_unconditional_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_jet_coeff_basic
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_jet_lift
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_poly_pderiv_hom
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_symbol_correction
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_amp_coeff_spatial_deriv
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_coeff_trunc_formula
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_trunc_lift
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_trunc_residue
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_trunc_truncate
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_osgood
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_ft5_nine_density_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_ft14_step_jet_calculus_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_ft14_fixed_presentation_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_ft13_marked_gram_coboundary_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_ft13_linearized_curvature_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_ft13_eikonal_linearize_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_ft13_contact_to_metric_v1
public import ProjectiveTwistorEinsteinGerms.Analysis.AnalyticMatrixInverse
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields CoordinateCurvature ActualMetricCovariantSlotCommutator
  Amplitude Metric Matrix Set Filter
open scoped NNReal Topology BigOperators

private class FT14StepS6Hyp (P : Prop) : Prop where
  out : P

private abbrev C_5_jet_coeff_basic [FT14StepS6Hyp T_5_jet_coeff_basic] : T_5_jet_coeff_basic := FT14StepS6Hyp.out (P := T_5_jet_coeff_basic)
private abbrev C_5_jet_lift [FT14StepS6Hyp T_5_jet_lift] : T_5_jet_lift := FT14StepS6Hyp.out (P := T_5_jet_lift)
private abbrev C_5_poly_pderiv_hom [FT14StepS6Hyp T_5_poly_pderiv_hom] : T_5_poly_pderiv_hom := FT14StepS6Hyp.out (P := T_5_poly_pderiv_hom)
private abbrev C_5_symbol_correction [FT14StepS6Hyp T_5_symbol_correction] : T_5_symbol_correction := FT14StepS6Hyp.out (P := T_5_symbol_correction)
private abbrev C_6_amp_coeff_spatial_deriv [FT14StepS6Hyp T_6_amp_coeff_spatial_deriv] : T_6_amp_coeff_spatial_deriv := FT14StepS6Hyp.out (P := T_6_amp_coeff_spatial_deriv)
private abbrev C_6_jet_coeff_trunc_formula [FT14StepS6Hyp T_6_jet_coeff_trunc_formula] : T_6_jet_coeff_trunc_formula := FT14StepS6Hyp.out (P := T_6_jet_coeff_trunc_formula)
private abbrev C_6_jet_trunc_lift [FT14StepS6Hyp T_6_jet_trunc_lift] : T_6_jet_trunc_lift := FT14StepS6Hyp.out (P := T_6_jet_trunc_lift)
private abbrev C_6_jet_trunc_residue [FT14StepS6Hyp T_6_jet_trunc_residue] : T_6_jet_trunc_residue := FT14StepS6Hyp.out (P := T_6_jet_trunc_residue)
private abbrev C_6_jet_trunc_truncate [FT14StepS6Hyp T_6_jet_trunc_truncate] : T_6_jet_trunc_truncate := FT14StepS6Hyp.out (P := T_6_jet_trunc_truncate)
private abbrev C_holo_osgood [FT14StepS6Hyp T_holo_osgood] : T_holo_osgood := FT14StepS6Hyp.out (P := T_holo_osgood)

private def FT13MarkedGramSpec : Prop :=
  ∀ {N : ℕ} {P : GenerationPresentation}
    (S : GenerationStage (N + 1)) {r_pt r_dir ρ₀ : ℝ},
    IsGenerationPresentation P →
    FT14LightStageGraphHyp P S r_pt r_dir ρ₀ →
    (∀ i j m, S.logCoeff i j m ∈ k5CubicGauge (S.overlap j i)) →
    (∀ x ∈ ball (0 : MPt) r_pt, ∀ a₁ b₁ : Bool,
      S.graph (false, false) x ![if a₁ then 1 else 0, if b₁ then 1 else 0] =
        algebraMap ℂ _ (ft2FlatScalar (false, false) x ![if a₁ then 1 else 0, if b₁ then 1 else 0])) →
    ∀ a b : Index,
      jetTrunc (N + 1) (fun ε =>
        trialMetricOfGraph (fun e => ft4GraphLift S.graph e (false, false)) ε 0 a b) =
        metricOver (JetAlgebra (N + 1)) a b

private abbrev ft4_liftedDensity [FT14StepS6Hyp T_5_ft5_nine_density_v1]
    {N : ℕ} {C : GenerationStage N} {R : SourceStageReadout} :=
  (FT14StepS6Hyp.out (P := T_5_ft5_nine_density_v1)).2.2.2.2 (N := N) (C := C) (R := R)

private abbrev ft14j_jetLift_zero [FT14StepS6Hyp T_5_ft14_step_jet_calculus_v1] :=
  (FT14StepS6Hyp.out (P := T_5_ft14_step_jet_calculus_v1)).1.1
private abbrev ft14j_jetTrunc_congr [FT14StepS6Hyp T_5_ft14_step_jet_calculus_v1] :=
  (FT14StepS6Hyp.out (P := T_5_ft14_step_jet_calculus_v1)).1.2.1
private abbrev ft14j_jetTrunc_const [FT14StepS6Hyp T_5_ft14_step_jet_calculus_v1] :=
  (FT14StepS6Hyp.out (P := T_5_ft14_step_jet_calculus_v1)).1.2.2.1
private abbrev ft14j_jetTrunc_one [FT14StepS6Hyp T_5_ft14_step_jet_calculus_v1] :=
  (FT14StepS6Hyp.out (P := T_5_ft14_step_jet_calculus_v1)).1.2.2.2.2.1
private abbrev ft14j_jetTrunc_add [FT14StepS6Hyp T_5_ft14_step_jet_calculus_v1] :=
  (FT14StepS6Hyp.out (P := T_5_ft14_step_jet_calculus_v1)).1.2.2.2.2.2.1
private abbrev ft14j_jetTrunc_mul [FT14StepS6Hyp T_5_ft14_step_jet_calculus_v1] :=
  (FT14StepS6Hyp.out (P := T_5_ft14_step_jet_calculus_v1)).1.2.2.2.2.2.2.1
private abbrev ft14j_jetTrunc_sub [FT14StepS6Hyp T_5_ft14_step_jet_calculus_v1] :=
  (FT14StepS6Hyp.out (P := T_5_ft14_step_jet_calculus_v1)).1.2.2.2.2.2.2.2.2.1
private abbrev ft14j_jetTrunc_sum [FT14StepS6Hyp T_5_ft14_step_jet_calculus_v1] :=
  (FT14StepS6Hyp.out (P := T_5_ft14_step_jet_calculus_v1)).1.2.2.2.2.2.2.2.2.2.1
private abbrev ft14j_jetTrunc_inv_mul [FT14StepS6Hyp T_5_ft14_step_jet_calculus_v1] :=
  (FT14StepS6Hyp.out (P := T_5_ft14_step_jet_calculus_v1)).1.2.2.2.2.2.2.2.2.2.2.1
private abbrev ft14j_jetTrunc_inv_congr [FT14StepS6Hyp T_5_ft14_step_jet_calculus_v1] :=
  (FT14StepS6Hyp.out (P := T_5_ft14_step_jet_calculus_v1)).1.2.2.2.2.2.2.2.2.2.2.2.1
private abbrev ft14j_jetTrunc_div [FT14StepS6Hyp T_5_ft14_step_jet_calculus_v1] :=
  (FT14StepS6Hyp.out (P := T_5_ft14_step_jet_calculus_v1)).1.2.2.2.2.2.2.2.2.2.2.2.2.1
private abbrev ft14j_jetTrunc_eq_iff [FT14StepS6Hyp T_5_ft14_step_jet_calculus_v1] :=
  (FT14StepS6Hyp.out (P := T_5_ft14_step_jet_calculus_v1)).1.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private abbrev ft14j_jetTrunc_eq_zero_iff [FT14StepS6Hyp T_5_ft14_step_jet_calculus_v1] :=
  (FT14StepS6Hyp.out (P := T_5_ft14_step_jet_calculus_v1)).1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private abbrev ft14j_jetTrunc_mul_zero_of_res_zero_and_prev_zero [FT14StepS6Hyp T_5_ft14_step_jet_calculus_v1] :=
  (FT14StepS6Hyp.out (P := T_5_ft14_step_jet_calculus_v1)).1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
private abbrev ft14j_jetTrunc_fderiv_zero [FT14StepS6Hyp T_5_ft14_step_jet_calculus_v1]
    {ι : Type} [Fintype ι] :=
  (FT14StepS6Hyp.out (P := T_5_ft14_step_jet_calculus_v1)).2.1.2.2.2.2.2.2.1 (ι := ι)
private abbrev ft14_trialMetricOfGraph_symm [FT14StepS6Hyp T_5_ft14_step_jet_calculus_v1] :=
  (FT14StepS6Hyp.out (P := T_5_ft14_step_jet_calculus_v1)).2.2.1
private abbrev ft14_stage_point_residue [FT14StepS6Hyp T_5_ft14_step_jet_calculus_v1]
    {N : ℕ} {P : GenerationPresentation} :=
  (FT14StepS6Hyp.out (P := T_5_ft14_step_jet_calculus_v1)).2.2.2.1 (N := N) (P := P)
private abbrev ft14_auxMetric_zero_eq_flat [FT14StepS6Hyp T_5_ft14_step_jet_calculus_v1]
    {N : ℕ} {P : GenerationPresentation} :=
  (FT14StepS6Hyp.out (P := T_5_ft14_step_jet_calculus_v1)).2.2.2.2.2.2.1 (N := N) (P := P)

private abbrev ft13_marked_gram_of_cubic_gauge [FT14StepS6Hyp T_5_ft13_marked_gram_coboundary_v1]
    {N : ℕ} {P : GenerationPresentation} :=
  (FT14StepS6Hyp.out (P := T_5_ft13_marked_gram_coboundary_v1)).2.2.2.2.2 (N := N) (P := P)

private abbrev ft13_quadratic_conformal_shift [FT14StepS6Hyp T_5_ft13_linearized_curvature_v1]
    {U : Set MPt} :=
  (FT14StepS6Hyp.out (P := T_5_ft13_linearized_curvature_v1)).2.2.2.1 (U := U)
private abbrev ft13_linearized_record_shift [FT14StepS6Hyp T_5_ft13_linearized_curvature_v1]
    {U : Set MPt} :=
  (FT14StepS6Hyp.out (P := T_5_ft13_linearized_curvature_v1)).2.2.2.2.2.1 (U := U)
private abbrev ft13_conformal_record_invariance [FT14StepS6Hyp T_5_ft13_linearized_curvature_v1]
    {U : Set MPt} :=
  (FT14StepS6Hyp.out (P := T_5_ft13_linearized_curvature_v1)).2.2.2.2.2.2.1 (U := U)
private abbrev ft13_contracted_bianchi_const_trace [FT14StepS6Hyp T_5_ft13_linearized_curvature_v1]
    {r : ℝ} :=
  (FT14StepS6Hyp.out (P := T_5_ft13_linearized_curvature_v1)).2.2.2.2.2.2.2.2 (r := r)

private abbrev ft13_sym_tf_zero_of_null_quad [FT14StepS6Hyp T_5_ft13_eikonal_linearize_v1] :=
  (FT14StepS6Hyp.out (P := T_5_ft13_eikonal_linearize_v1)).1
private abbrev ft13_eikonal_linearize [FT14StepS6Hyp T_5_ft13_eikonal_linearize_v1]
    {N : ℕ} :=
  (FT14StepS6Hyp.out (P := T_5_ft13_eikonal_linearize_v1)).2 (N := N)

private abbrev ft13_homTaylorPoly_spec [FT14StepS6Hyp T_5_ft13_contact_to_metric_v1]
    {f : MPt → ℂ} :=
  (FT14StepS6Hyp.out (P := T_5_ft13_contact_to_metric_v1)).1 (f := f)
private abbrev ft13_contact_to_metric_of_c1_series
    [FT14StepS6Hyp T_5_ft13_contact_to_metric_v1] [FT14StepS6Hyp T_5_poly_pderiv_hom]
    {N : ℕ} (P : GenerationPresentation) (hP : IsGenerationPresentation P) (R_guard : ℝ≥0) :=
  (FT14StepS6Hyp.out (P := T_5_ft13_contact_to_metric_v1)).2.2.1 (N := N) P hP R_guard C_5_poly_pderiv_hom

private abbrev ft14_mainPresentation_s4_inputs [FT14StepS6Hyp T_5_ft14_fixed_presentation_v1] :=
  (FT14StepS6Hyp.out (P := T_5_ft14_fixed_presentation_v1)).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

/-! ## Part 1: Private helpers (metric analyticity, symmetry, and order-`N` uniqueness) -/

private theorem s6_eta_sym (a b : Index) : FixedTangent.metric a b = FixedTangent.metric b a := by
  rcases a with ⟨a1, a2⟩; rcases b with ⟨b1, b2⟩
  fin_cases a1 <;> fin_cases a2 <;> fin_cases b1 <;> fin_cases b2 <;>
    simp [FixedTangent.metric, epsilonLower]

private theorem s6_eta_det : FixedTangent.metric.det ≠ 0 := by
  intro h0
  have hd := congrArg Matrix.det FixedTangent.metric_mul_self
  rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at hd
  exact zero_ne_one hd

private theorem s6_eta_quad_contract (M : Matrix Index Index ℂ) (u1 u2 : ℂ) :
    let α : Index → ℂ := fun a => ft2FlatScalar (false, false) (Pi.single a 1) ![u1, u2]
    let k : MPt := ft2RayDir (false, false) ![0, 0, u1, 0, u2]
    metricPair (FixedTangent.metric * M * FixedTangent.metric) k k =
      ∑ a : Index, ∑ b : Index, α a * M a b * α b := by
  intro α k
  have hηk : ∀ c : Index, (∑ a : Index, k a * FixedTangent.metric a c) = α c := fun ⟨c1, c2⟩ => by
    fin_cases c1 <;> fin_cases c2 <;>
      simp [α, k, Fintype.sum_prod_type, FixedTangent.metric, epsilonLower,
        ft2RayDir, ft2Sign, ft2Coord, ft2FlatScalar, p1Hat, p1Other]
  have hηk' : ∀ d : Index, (∑ b : Index, FixedTangent.metric d b * k b) = α d := fun d => by
    rw [← hηk d]
    exact Finset.sum_congr rfl fun b _ => by rw [s6_eta_sym d b, mul_comm]
  simp only [metricPair, dotProduct, Matrix.mulVec, Matrix.mul_apply]
  calc (∑ a : Index, k a * ∑ b : Index,
          (∑ d : Index, (∑ c : Index, FixedTangent.metric a c * M c d) * FixedTangent.metric d b) * k b)
      = ∑ a : Index, ∑ b : Index, ∑ d : Index, ∑ c : Index,
          (k a * FixedTangent.metric a c) * M c d * (FixedTangent.metric d b * k b) := by
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => ?_
          rw [Finset.sum_mul, Finset.mul_sum]; refine Finset.sum_congr rfl fun d _ => ?_
          rw [Finset.sum_mul, Finset.sum_mul, Finset.mul_sum]
          exact Finset.sum_congr rfl fun c _ => by ring
    _ = ∑ c : Index, ∑ d : Index,
          (∑ a : Index, k a * FixedTangent.metric a c) * M c d *
            (∑ b : Index, FixedTangent.metric d b * k b) := by
          rw [Finset.sum_comm]
          have h1 : ∀ b : Index, (∑ a : Index, ∑ d : Index, ∑ c : Index,
              (k a * FixedTangent.metric a c) * M c d * (FixedTangent.metric d b * k b)) =
              ∑ c : Index, ∑ d : Index, (∑ a : Index, k a * FixedTangent.metric a c) * M c d *
                (FixedTangent.metric d b * k b) := fun b => by
            rw [Finset.sum_comm]
            have h2 : ∀ d : Index, (∑ a : Index, ∑ c : Index,
                (k a * FixedTangent.metric a c) * M c d * (FixedTangent.metric d b * k b)) =
                ∑ c : Index, (∑ a : Index, k a * FixedTangent.metric a c) * M c d *
                  (FixedTangent.metric d b * k b) := fun d => by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun c _ => ?_
              rw [Finset.sum_mul, Finset.sum_mul]
            simp_rw [h2]; rw [Finset.sum_comm]
          simp_rw [h1]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun c _ => ?_
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun d _ => ?_
          rw [← Finset.mul_sum]
    _ = ∑ c : Index, ∑ d : Index, α c * M c d * α d := by simp_rw [hηk, hηk']

private theorem s6_eqOn_ball_of_eventuallyEq {r : ℝ} (hr : 0 < r) {f g : MPt → ℂ}
    (hf : AnalyticOnNhd ℂ f (ball (0 : MPt) r))
    (hg : AnalyticOnNhd ℂ g (ball (0 : MPt) r))
    (hev : f =ᶠ[𝓝 (0 : MPt)] g) :
    ∀ x ∈ ball (0 : MPt) r, f x = g x :=
  hf.eqOn_of_preconnected_of_eventuallyEq hg (convex_ball (0 : MPt) r).isPreconnected
    (mem_ball_self hr) hev

private theorem s6_coordPartial_eq_fderiv {f : MPt → ℂ} {x : MPt}
    (hf : DifferentiableAt ℂ f x) (a : Index) :
    coordPartial a f x = fderiv ℂ f x (Pi.single a 1) := by
  have he : (fun t : ℂ => shift x a t) = fun t => x + t • Pi.single a (1 : ℂ) := by
    funext t j; by_cases hj : j = a
    · subst hj; simp [shift]
    · simp [shift, hj]
  have h0 : x + (0 : ℂ) • Pi.single a (1 : ℂ) = x := by simp
  have h1 := hf.hasFDerivAt
  rw [← h0] at h1
  have hcomp := h1.comp_hasDerivAt 0
    (((hasDerivAt_id (0 : ℂ)).smul_const (Pi.single a (1 : ℂ) : MPt)).const_add x)
  simpa only [coordPartial, he, Function.comp_def, id_eq, h0, one_smul] using hcomp.deriv

private theorem s6_joint_coordPartial_analyticAt {F : ℂ × MPt → ℂ} {x : MPt}
    (hF : AnalyticAt ℂ F (0, x)) (a : Index) :
    AnalyticAt ℂ (fun p : ℂ × MPt => coordPartial a (fun y => F (p.1, y)) p.2) (0, x) := by
  let ev : ((ℂ × MPt) →L[ℂ] ℂ) →L[ℂ] ℂ :=
    ContinuousLinearMap.apply ℂ ℂ ((0 : ℂ), (Pi.single a (1 : ℂ) : MPt))
  have hdir : AnalyticAt ℂ (fun p : ℂ × MPt => fderiv ℂ F p (0, Pi.single a 1)) (0, x) :=
    (ev.analyticAt _).comp hF.fderiv
  refine hdir.congr ?_
  exact hF.eventually_analyticAt.mono fun p hp => by
    dsimp only
    have hcomp : HasFDerivAt (fun y : MPt => F (p.1, y))
        (fderiv ℂ F p ∘L ContinuousLinearMap.prod 0 (ContinuousLinearMap.id ℂ MPt)) p.2 :=
      hp.differentiableAt.hasFDerivAt.comp p.2
        ((hasFDerivAt_const (𝕜 := ℂ) p.1 p.2).prodMk (hasFDerivAt_id p.2))
    rw [s6_coordPartial_eq_fderiv hcomp.differentiableAt a, hcomp.fderiv]; rfl

private theorem s6_ricci_trace_joint_analyticAt {g : ℂ → MetricField} {x : MPt}
    (hg : ∀ a b, AnalyticAt ℂ (fun p : ℂ × MPt => g p.1 p.2 a b) (0, x))
    (hdet : (g 0 x).det ≠ 0) :
    (∀ b c, AnalyticAt ℂ (fun p : ℂ × MPt => generationRicci (g p.1) p.2 b c) (0, x)) ∧
    AnalyticAt ℂ (fun p : ℂ × MPt => generationEinsteinTrace (g p.1) p.2) (0, x) := by
  have hinv : ∀ a b, AnalyticAt ℂ (fun p : ℂ × MPt => ordinaryMetricInverse (g p.1) p.2 a b) (0, x) :=
    fun a b => AnalyticMatrixInverse.analyticAt_inverse_component (fun p : ℂ × MPt => g p.1 p.2) hg hdet a b
  have hdiv_c : ∀ {F : ℂ × MPt → ℂ}, AnalyticAt ℂ F (0, x) → ∀ c : ℂ,
      AnalyticAt ℂ (fun p : ℂ × MPt => F p / c) (0, x) := fun hFa c => by
    simpa only [div_eq_mul_inv] using hFa.fun_mul analyticAt_const
  have hconn : ∀ p₁ q₁ m₁, AnalyticAt ℂ (fun p : ℂ × MPt =>
      connection (g p.1) (ordinaryMetricInverse (g p.1)) p.2 p₁ q₁ m₁) (0, x) := fun p₁ q₁ m₁ => by
    simp only [connection, Matrix.mulVec, dotProduct, lowerConnection, metricFirst]
    exact Finset.analyticAt_fun_sum Finset.univ fun n _ =>
      (hinv m₁ n).fun_mul (hdiv_c (((s6_joint_coordPartial_analyticAt (hg q₁ n) p₁).fun_add
        (s6_joint_coordPartial_analyticAt (hg p₁ n) q₁)).fun_sub
        (s6_joint_coordPartial_analyticAt (hg p₁ q₁) n)) 2)
  have hRic : ∀ b c, AnalyticAt ℂ (fun p : ℂ × MPt => generationRicci (g p.1) p.2 b c) (0, x) := fun b c => by
    unfold generationRicci WaveMetricGeometry.ricci curvature raisedCurvature
    exact Finset.analyticAt_fun_sum Finset.univ fun a₁ _ =>
      Finset.analyticAt_fun_sum Finset.univ fun d₁ _ =>
        (hinv a₁ d₁).fun_mul (Finset.analyticAt_fun_sum Finset.univ fun e₁ _ =>
          (hg d₁ e₁).fun_mul (((s6_joint_coordPartial_analyticAt (hconn b c e₁) a₁).fun_sub
            (s6_joint_coordPartial_analyticAt (hconn a₁ c e₁) b)).fun_add
            (Finset.analyticAt_fun_sum Finset.univ fun n _ =>
              ((hconn a₁ n e₁).fun_mul (hconn b c n)).fun_sub
                ((hconn b n e₁).fun_mul (hconn a₁ c n)))))
  refine ⟨hRic, ?_⟩
  unfold generationEinsteinTrace
  exact hdiv_c (Finset.analyticAt_fun_sum Finset.univ fun i _ =>
    Finset.analyticAt_fun_sum Finset.univ fun j _ => (hinv i j).fun_mul (hRic i j)) 4

private theorem s6_riemannJet_joint_analyticAt {g : ℂ → MetricField} {x : MPt}
    (hg : ∀ a b, AnalyticAt ℂ (fun p : ℂ × MPt => g p.1 p.2 a b) (0, x))
    (hdet : (g 0 x).det ≠ 0) (r : ℕ) (v : CoordinateCovariantJets.Slots r → Index) :
    AnalyticAt ℂ (fun p : ℂ × MPt => ActualFullRiemannJets.riemannJet (g p.1) r p.2 v) (0, x) := by
  have hinv : ∀ a b, AnalyticAt ℂ (fun p : ℂ × MPt => ordinaryMetricInverse (g p.1) p.2 a b) (0, x) :=
    fun a b => AnalyticMatrixInverse.analyticAt_inverse_component (fun p : ℂ × MPt => g p.1 p.2) hg hdet a b
  have hdiv_c : ∀ {F : ℂ × MPt → ℂ}, AnalyticAt ℂ F (0, x) → ∀ c : ℂ,
      AnalyticAt ℂ (fun p : ℂ × MPt => F p / c) (0, x) := fun hFa c => by
    simpa only [div_eq_mul_inv] using hFa.fun_mul analyticAt_const
  have hconn : ∀ p₁ q₁ m₁, AnalyticAt ℂ (fun p : ℂ × MPt =>
      connection (g p.1) (ordinaryMetricInverse (g p.1)) p.2 p₁ q₁ m₁) (0, x) := fun p₁ q₁ m₁ => by
    simp only [connection, Matrix.mulVec, dotProduct, lowerConnection, metricFirst]
    exact Finset.analyticAt_fun_sum Finset.univ fun n _ =>
      (hinv m₁ n).fun_mul (hdiv_c (((s6_joint_coordPartial_analyticAt (hg q₁ n) p₁).fun_add
        (s6_joint_coordPartial_analyticAt (hg p₁ n) q₁)).fun_sub
        (s6_joint_coordPartial_analyticAt (hg p₁ q₁) n)) 2)
  have hcurv : ∀ a b c d, AnalyticAt ℂ (fun p : ℂ × MPt =>
      curvature (g p.1) (ordinaryMetricInverse (g p.1)) p.2 a b c d) (0, x) := fun a b c d => by
    unfold curvature raisedCurvature
    exact Finset.analyticAt_fun_sum Finset.univ fun e₁ _ =>
      (hg d e₁).fun_mul (((s6_joint_coordPartial_analyticAt (hconn b c e₁) a).fun_sub
        (s6_joint_coordPartial_analyticAt (hconn a c e₁) b)).fun_add
        (Finset.analyticAt_fun_sum Finset.univ fun n _ =>
          ((hconn a n e₁).fun_mul (hconn b c n)).fun_sub
            ((hconn b n e₁).fun_mul (hconn a c n))))
  induction r with
  | zero =>
      exact hcurv (v (.inr 0)) (v (.inr 1)) (v (.inr 2)) (v (.inr 3))
  | succ r ih =>
      change AnalyticAt ℂ (fun p : ℂ × MPt =>
        coordPartial (v (.inl 0)) (fun y => ActualFullRiemannJets.riemannJet (g p.1) r y
          (CoordinateCovariantJets.tail v)) p.2 -
          ∑ s : CoordinateCovariantJets.Slots r, ∑ m : Index,
            connection (g p.1) (ordinaryMetricInverse (g p.1)) p.2
              (v (.inl 0)) (CoordinateCovariantJets.tail v s) m *
              ActualFullRiemannJets.riemannJet (g p.1) r p.2
                (Function.update (CoordinateCovariantJets.tail v) s m)) (0, x)
      apply (s6_joint_coordPartial_analyticAt (ih (CoordinateCovariantJets.tail v)) (v (.inl 0))).fun_sub
      exact Finset.analyticAt_fun_sum Finset.univ fun s _ =>
        Finset.analyticAt_fun_sum Finset.univ fun m _ =>
          (hconn _ _ m).fun_mul (ih _)

private theorem s6_germRecordComp_analyticAt {g : ℂ → MetricField} {Λ : ℂ → ℂ}
    (hg : ∀ a b, AnalyticAt ℂ (fun p : ℂ × MPt => g p.1 p.2 a b) (0, 0))
    (hdet : (g 0 0).det ≠ 0) (hΛ : AnalyticAt ℂ Λ 0) (r a₁ j : ℕ) :
    AnalyticAt ℂ (fun ε => residuePlusComp r (germPlusRecord (Λ ε) (g ε) r) a₁ j) 0 ∧
    AnalyticAt ℂ (fun ε => residueMinusComp r (germMinusRecord (Λ ε) (g ε) r) a₁ j) 0 := by
  let J : ℂ → HighestCurvature.Jet r := fun ε =>
    FiniteCurvature.atOrderJet r
      (ActualPointMarkedScalarProjection.framedFamily (LinearEquiv.refl ℂ Point)
        (ActualFullRiemannJets.riemannJet (g ε)) 0) -
    FiniteCurvature.scalarJet r (Λ ε)
  have hJ : ∀ v a b c d, AnalyticAt ℂ (fun ε => J ε v a b c d) 0 := fun v a b c d => by
    have h1 : (fun ε => FiniteCurvature.atOrderJet r
        (ActualPointMarkedScalarProjection.framedFamily (LinearEquiv.refl ℂ Point)
          (ActualFullRiemannJets.riemannJet (g ε)) 0) v a b c d) =
        fun ε => ActualFullRiemannJets.riemannJet (g ε) r 0 (Sum.elim v ![a, b, c, d]) := by
      funext ε
      simp only [FiniteCurvature.atOrderJet, ActualPointMarkedScalarProjection.framedFamily,
        TensorCurvature.rawOfFamily_ofFn, TensorCurvature.components_tensor]
      have hrefl : (fun i : Index => (LinearEquiv.refl ℂ Point) (Pi.single i (1 : ℂ))) =
          fun i => Pi.single i (1 : ℂ) := rfl
      rw [hrefl, FrameContraction.transform_identity]
    have hA1 : AnalyticAt ℂ (fun ε => ActualFullRiemannJets.riemannJet (g ε) r 0 (Sum.elim v ![a, b, c, d])) 0 :=
      AnalyticAt.comp
        (g := fun p : ℂ × MPt => ActualFullRiemannJets.riemannJet (g p.1) r p.2 (Sum.elim v ![a, b, c, d]))
        (f := fun ε => (ε, (0 : MPt))) (s6_riemannJet_joint_analyticAt hg hdet r _) (analyticAt_id.prod analyticAt_const)
    have hA2 : AnalyticAt ℂ (fun ε => FiniteCurvature.scalarJet r (Λ ε) v a b c d) 0 := by
      cases r with
      | zero =>
        change AnalyticAt ℂ (fun ε => (Λ ε / 3) * (FixedTangent.metric a d * FixedTangent.metric b c -
          FixedTangent.metric b d * FixedTangent.metric a c)) 0
        have hdiv : AnalyticAt ℂ (fun ε => Λ ε / 3) 0 := by
          simpa only [div_eq_mul_inv] using hΛ.fun_mul (analyticAt_const (v := (3 : ℂ)⁻¹))
        exact hdiv.fun_mul analyticAt_const
      | succ _ => exact analyticAt_const
    have hA1' : AnalyticAt ℂ (fun ε => FiniteCurvature.atOrderJet r
        (ActualPointMarkedScalarProjection.framedFamily (LinearEquiv.refl ℂ Point)
          (ActualFullRiemannJets.riemannJet (g ε)) 0) v a b c d) 0 := by
      rw [h1]; exact hA1
    show AnalyticAt ℂ (fun ε => FiniteCurvature.atOrderJet r
        (ActualPointMarkedScalarProjection.framedFamily (LinearEquiv.refl ℂ Point)
          (ActualFullRiemannJets.riemannJet (g ε)) 0) v a b c d -
        FiniteCurvature.scalarJet r (Λ ε) v a b c d) 0
    exact hA1'.fun_sub hA2
  have hproj : ∀ (neg : Bool) (k : Fin ((r + 4) + 1) × Fin (r + 1)),
      AnalyticAt ℂ (fun ε => FiniteCurvature.projectionCoordinate neg k (J ε)) 0 := fun neg k => by
    unfold FiniteCurvature.projectionCoordinate
    simp only [LinearMap.smul_apply, LinearMap.sum_apply, smul_eq_mul]
    refine analyticAt_const.fun_mul (Finset.analyticAt_fun_sum Finset.univ fun σ _ =>
      Finset.analyticAt_fun_sum Finset.univ fun τ _ => ?_)
    cases neg
    · simp only [FiniteCurvature.chiralCoordinate, FiniteCurvature.coordinate, Bool.false_eq_true,
        ↓reduceIte, LinearMap.smul_apply, LinearMap.sum_apply, LinearMap.coe_mk, AddHom.coe_mk, smul_eq_mul]
      exact analyticAt_const.fun_mul (Finset.analyticAt_fun_sum Finset.univ fun a' _ =>
        Finset.analyticAt_fun_sum Finset.univ fun b' _ =>
          Finset.analyticAt_fun_sum Finset.univ fun c' _ =>
            Finset.analyticAt_fun_sum Finset.univ fun d' _ =>
              analyticAt_const.fun_mul (hJ _ _ _ _ _))
    · simp only [FiniteCurvature.chiralCoordinate, FiniteCurvature.coordinate, ↓reduceIte,
        LinearMap.smul_apply, LinearMap.sum_apply, LinearMap.coe_mk, AddHom.coe_mk, smul_eq_mul]
      exact analyticAt_const.fun_mul (Finset.analyticAt_fun_sum Finset.univ fun a' _ =>
        Finset.analyticAt_fun_sum Finset.univ fun b' _ =>
          Finset.analyticAt_fun_sum Finset.univ fun c' _ =>
            Finset.analyticAt_fun_sum Finset.univ fun d' _ =>
              analyticAt_const.fun_mul (hJ _ _ _ _ _))
  constructor
  · by_cases h : a₁ ≤ r + 4 ∧ j ≤ r
    · let k : Fin ((r + 4) + 1) × Fin (r + 1) := (⟨a₁, Nat.lt_succ_of_le h.1⟩, ⟨j, Nat.lt_succ_of_le h.2⟩)
      have heq : (fun ε => residuePlusComp r (germPlusRecord (Λ ε) (g ε) r) a₁ j) =
          fun ε => FiniteCurvature.projectionCoordinate false k (J ε) := funext fun ε => by
        unfold residuePlusComp germPlusRecord germRecordPair FiniteCurvature.sourceProjection
        simp only [h, and_self, ↓reduceDIte]
        have hc := (FiniteCurvature.coefficientMap_projection_plus (J ε) k).symm
        change Spinor.mixedComponent ℂ (r + 4) r k.1 k.2 _ = _
        rw [hc]; rfl
      rw [heq]; exact hproj false k
    · have heq : (fun ε => residuePlusComp r (germPlusRecord (Λ ε) (g ε) r) a₁ j) = fun _ => 0 :=
        funext fun ε => by simp [residuePlusComp, h]
      rw [heq]; exact analyticAt_const
  · by_cases h : a₁ ≤ r ∧ j ≤ r + 4
    · let k : Fin ((r + 4) + 1) × Fin (r + 1) := (⟨j, Nat.lt_succ_of_le h.2⟩, ⟨a₁, Nat.lt_succ_of_le h.1⟩)
      have heq : (fun ε => residueMinusComp r (germMinusRecord (Λ ε) (g ε) r) a₁ j) =
          fun ε => FiniteCurvature.projectionCoordinate true k (J ε) := funext fun ε => by
        unfold residueMinusComp germMinusRecord germRecordPair FiniteCurvature.sourceProjection
        simp only [h, and_self, ↓reduceDIte]
        have hc := (FiniteCurvature.coefficientMap_projection_minus (J ε) k).symm
        change Spinor.mixedComponent ℂ r (r + 4) k.2 k.1 _ = _
        rw [hc]; rfl
      rw [heq]; exact hproj true k
    · have heq : (fun ε => residueMinusComp r (germMinusRecord (Λ ε) (g ε) r) a₁ j) = fun _ => 0 :=
        funext fun ε => by simp [residueMinusComp, h]
      rw [heq]; exact analyticAt_const

private theorem s6_jetTrunc_mat_mul [FT14StepS6Hyp T_5_ft14_step_jet_calculus_v1] {n : Type} [Fintype n] [DecidableEq n] (M : ℕ)
    (A B : ℂ → Matrix n n ℂ)
    (hA : ∀ i j, AnalyticAt ℂ (fun ε => A ε i j) 0)
    (hB : ∀ i j, AnalyticAt ℂ (fun ε => B ε i j) 0) :
    Matrix.of (fun i j => jetTrunc M (fun ε => (A ε * B ε) i j)) =
      Matrix.of (fun i j => jetTrunc M (fun ε => A ε i j)) *
        Matrix.of (fun i j => jetTrunc M (fun ε => B ε i j)) := by
  ext i j; simp only [Matrix.of_apply, Matrix.mul_apply]
  rw [ft14j_jetTrunc_sum M Finset.univ (fun k ε => A ε i k * B ε k j) fun k _ => (hA i k).fun_mul (hB k j)]
  exact Finset.sum_congr rfl fun k _ => ft14j_jetTrunc_mul M (hA i k) (hB k j)

private theorem s6_jetTrunc_mat_inv_mul [FT14StepS6Hyp T_5_ft14_step_jet_calculus_v1] {n : Type} [Fintype n] [DecidableEq n] (M : ℕ)
    (A : ℂ → Matrix n n ℂ) (hA : ∀ i j, AnalyticAt ℂ (fun ε => A ε i j) 0) (hdet : (A 0).det ≠ 0) :
    Matrix.of (fun i j => jetTrunc M (fun ε => A ε i j)) *
        Matrix.of (fun i j => jetTrunc M (fun ε => (A ε)⁻¹ i j)) = 1 ∧
      Matrix.of (fun i j => jetTrunc M (fun ε => (A ε)⁻¹ i j)) *
        Matrix.of (fun i j => jetTrunc M (fun ε => A ε i j)) = 1 := by
  have hAi : ∀ i j, AnalyticAt ℂ (fun ε => (A ε)⁻¹ i j) 0 := fun i j =>
    AnalyticMatrixInverse.analyticAt_inverse_component A hA hdet i j
  have hdet_ev : ∀ᶠ ε in 𝓝 (0 : ℂ), (A ε).det ≠ 0 :=
    (AnalyticMatrixInverse.analyticAt_det A hA).continuousAt.eventually_ne hdet
  have hone : Matrix.of (fun i j : n => jetTrunc M (fun _ : ℂ => (1 : Matrix n n ℂ) i j)) = 1 := by
    ext i j; simp only [Matrix.of_apply, Matrix.one_apply]
    by_cases h : i = j
    · subst h; simp only [↓reduceIte, ft14j_jetTrunc_const, map_one]
    · simp only [h, ↓reduceIte, ft14j_jetTrunc_const, map_zero]
  refine ⟨?_, ?_⟩
  · rw [← s6_jetTrunc_mat_mul M A (fun ε => (A ε)⁻¹) hA hAi, ← hone]
    ext i j; simp only [Matrix.of_apply]
    exact ft14j_jetTrunc_congr M (hdet_ev.mono fun ε hε => by
      dsimp only; rw [Matrix.mul_nonsing_inv (A ε) (isUnit_iff_ne_zero.2 hε)])
  · rw [← s6_jetTrunc_mat_mul M (fun ε => (A ε)⁻¹) A hAi hA, ← hone]
    ext i j; simp only [Matrix.of_apply]
    exact ft14j_jetTrunc_congr M (hdet_ev.mono fun ε hε => by
      dsimp only; rw [Matrix.nonsing_inv_mul (A ε) (isUnit_iff_ne_zero.2 hε)])

private theorem s6_jetTrunc_mat_inv_congr [FT14StepS6Hyp T_5_ft14_step_jet_calculus_v1] {n : Type} [Fintype n] [DecidableEq n] (M : ℕ)
    (A B : ℂ → Matrix n n ℂ)
    (hA : ∀ i j, AnalyticAt ℂ (fun ε => A ε i j) 0)
    (hB : ∀ i j, AnalyticAt ℂ (fun ε => B ε i j) 0)
    (hdetA : (A 0).det ≠ 0) (hdetB : (B 0).det ≠ 0)
    (heq : ∀ i j, jetTrunc M (fun ε => A ε i j) = jetTrunc M (fun ε => B ε i j)) :
    ∀ i j, jetTrunc M (fun ε => (A ε)⁻¹ i j) = jetTrunc M (fun ε => (B ε)⁻¹ i j) := by
  let jA : Matrix n n (JetAlgebra M) := Matrix.of fun i j => jetTrunc M (fun ε => A ε i j)
  let jAi : Matrix n n (JetAlgebra M) := Matrix.of fun i j => jetTrunc M (fun ε => (A ε)⁻¹ i j)
  let jBi : Matrix n n (JetAlgebra M) := Matrix.of fun i j => jetTrunc M (fun ε => (B ε)⁻¹ i j)
  have hAB : Matrix.of (fun i j => jetTrunc M (fun ε => B ε i j)) = jA := by ext i j; exact (heq i j).symm
  have h1 : jAi * jA = 1 := (s6_jetTrunc_mat_inv_mul M A hA hdetA).2
  have h2 : jA * jBi = 1 := by rw [← hAB]; exact (s6_jetTrunc_mat_inv_mul M B hB hdetB).1
  have hinv : jAi = jBi := by
    calc jAi = jAi * 1 := (Matrix.mul_one jAi).symm
      _ = jAi * (jA * jBi) := by rw [h2]
      _ = (jAi * jA) * jBi := (Matrix.mul_assoc _ _ _).symm
      _ = 1 * jBi := by rw [h1]
      _ = jBi := Matrix.one_mul jBi
  intro i j; exact congrFun (congrFun hinv i) j

private theorem s6_eta_conj_trace (M : Matrix Index Index ℂ) :
    (∑ c : Index, ∑ d : Index, FixedTangent.metric c d *
      (FixedTangent.metric * M * FixedTangent.metric) c d) =
    ∑ c : Index, ∑ d : Index, FixedTangent.metric c d * M c d := by
  have htr : ∀ N : Matrix Index Index ℂ,
      (∑ c : Index, ∑ d : Index, FixedTangent.metric c d * N c d) =
        (N * FixedTangent.metric).trace := fun N => by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
    exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => by
      rw [s6_eta_sym c d, mul_comm]
  rw [htr, htr]
  calc ((FixedTangent.metric * M * FixedTangent.metric) * FixedTangent.metric).trace
      = (FixedTangent.metric * M * (FixedTangent.metric * FixedTangent.metric)).trace := by
        simp only [Matrix.mul_assoc]
    _ = (FixedTangent.metric * M).trace := by
        rw [FixedTangent.metric_mul_self, Matrix.mul_one]
    _ = (M * FixedTangent.metric).trace := Matrix.trace_mul_comm FixedTangent.metric M

private theorem s6_jetCoeff_sum [FT14StepS6Hyp T_5_jet_coeff_basic] {ι : Type*} (s : Finset ι) (M k : ℕ) (f : ι → JetAlgebra M) :
    jetCoeff M (∑ i ∈ s, f i) k = ∑ i ∈ s, jetCoeff M (f i) k := by
  classical
  induction s using Finset.induction with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty,
      show (0 : JetAlgebra M) = algebraMap ℂ (JetAlgebra M) 0 from (map_zero _).symm,
      (C_5_jet_coeff_basic M).2.2.2.1]
    split_ifs <;> rfl
  | insert i s hi ihs =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, (C_5_jet_coeff_basic M).1, ihs]

private theorem s6_residue_jetCoeffLift (N : ℕ) (a : JetAlgebra N) :
    residue (N + 1) (jetCoeffLift N a) = residue N a := by
  unfold jetCoeffLift
  rw [residue_mk]
  have h := congrArg (residue N) (coefficientPolynomial_represents N a)
  rw [residue_mk] at h
  exact h

private theorem s6_iteratedDeriv_zero_fun (n : ℕ) :
    iteratedDeriv n (fun _ : ℂ => (0 : ℂ)) 0 = 0 := by
  induction n with
  | zero => rw [iteratedDeriv_zero]
  | succ k ih => rw [iteratedDeriv_succ']; simp [ih]

private theorem s6_jetCoeffLift_one [FT14StepS6Hyp T_5_jet_coeff_basic] [FT14StepS6Hyp T_5_jet_lift] (N : ℕ) :
    jetCoeffLift N (1 : JetAlgebra N) = 1 := by
  apply (C_5_jet_coeff_basic (N + 1)).2.2.2.2.2
  intro k _
  rw [(C_5_jet_lift N).2.1]
  have h1N : (1 : JetAlgebra N) = algebraMap ℂ (JetAlgebra N) 1 := (map_one _).symm
  have h1S : (1 : JetAlgebra (N + 1)) = algebraMap ℂ (JetAlgebra (N + 1)) 1 := (map_one _).symm
  rw [h1N, h1S, (C_5_jet_coeff_basic N).2.2.2.1, (C_5_jet_coeff_basic (N + 1)).2.2.2.1]

private theorem s6_pow_succ_eq_jetLift_hi [FT14StepS6Hyp T_5_jet_coeff_basic] (m : ℕ) :
    (fun ε : ℂ => ε ^ (m + 1)) = jetLift (m + 1) (highestGenerator m) := funext fun ε => by
  have hsum : jetLift (m + 1) (highestGenerator m) ε =
      ∑ r ∈ Finset.range (m + 2), jetCoeff (m + 1) (highestGenerator m) r * ε ^ r := by
    refine Polynomial.eval_eq_sum_range' (p := coefficientPolynomial (m + 1) _) (n := m + 2)
      (Nat.lt_add_one_iff.mpr ?_) ε
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    exact fun r hr => (C_5_jet_coeff_basic (m + 1)).2.2.1 _ r hr
  rw [hsum, Finset.sum_eq_single (m + 1)]
  · rw [highestGenerator, (C_5_jet_coeff_basic (m + 1)).2.2.2.2.1 (m + 1) (m + 1) le_rfl]; simp
  · intro r _ hr; rw [highestGenerator, (C_5_jet_coeff_basic (m + 1)).2.2.2.2.1 (m + 1) r le_rfl]; simp [hr]
  · intro hm'; exact absurd (Finset.mem_range.2 (Nat.lt_succ_self (m + 1))) hm'

private theorem s6_jetTrunc_pow_succ_eq_hi [FT14StepS6Hyp T_5_jet_coeff_basic] [FT14StepS6Hyp T_6_jet_trunc_lift] (m : ℕ) :
    jetTrunc (m + 1) (fun ε : ℂ => ε ^ (m + 1)) = highestGenerator m := by
  rw [s6_pow_succ_eq_jetLift_hi m, C_6_jet_trunc_lift]

private theorem s6_jetTrunc_pow_succ_eq_zero [FT14StepS6Hyp T_5_jet_coeff_basic] [FT14StepS6Hyp T_6_jet_coeff_trunc_formula] [FT14StepS6Hyp T_6_jet_trunc_lift] [FT14StepS6Hyp T_5_ft14_step_jet_calculus_v1] [FT14StepS6Hyp T_5_ft13_eikonal_linearize_v1] (m : ℕ) :
    jetTrunc m (fun ε : ℂ => ε ^ (m + 1)) = 0 := by
  rw [ft14j_jetTrunc_eq_zero_iff]; intro l hl
  have hc := C_6_jet_coeff_trunc_formula (m + 1) (jetLift (m + 1) (highestGenerator m)) l
  rw [C_6_jet_trunc_lift, ← s6_pow_succ_eq_jetLift_hi m] at hc
  simp only [show l ≤ m + 1 by omega, ↓reduceIte] at hc
  rw [← hc, highestGenerator, (C_5_jet_coeff_basic (m + 1)).2.2.2.2.1 (m + 1) l le_rfl]
  simp [show l ≠ m + 1 by omega]

/-- Order-`N` uniqueness of inverse auxiliary metric from trace `= 4` and 9 null grid covectors
via induction using `ft13_sym_tf_zero_of_null_quad`! -/
private theorem s6_auxInv_eq_of_nine_null [FT14StepS6Hyp T_5_jet_coeff_basic] [FT14StepS6Hyp T_6_jet_coeff_trunc_formula] [FT14StepS6Hyp T_6_jet_trunc_lift] [FT14StepS6Hyp T_6_jet_trunc_residue] [FT14StepS6Hyp T_5_ft14_step_jet_calculus_v1] [FT14StepS6Hyp T_5_ft13_eikonal_linearize_v1] {N : ℕ}
    {I₁ I₂ : ℂ → Matrix Index Index ℂ} {α : Fin 9 → ℂ → Index → ℂ}
    (hI₁ : ∀ a b, AnalyticAt ℂ (fun ε => I₁ ε a b) 0)
    (hI₂ : ∀ a b, AnalyticAt ℂ (fun ε => I₂ ε a b) 0)
    (hα : ∀ j a, AnalyticAt ℂ (fun ε => α j ε a) 0)
    (hα0 : ∀ j a, α j 0 a = ft2FlatScalar (false, false) (Pi.single a 1)
      ![(nineDirectionGrid (K := ℂ) j).1, (nineDirectionGrid (K := ℂ) j).2])
    (hsym₁ : ∀ a b, jetTrunc N (fun ε => I₁ ε a b) = jetTrunc N (fun ε => I₁ ε b a))
    (hsym₂ : ∀ a b, jetTrunc N (fun ε => I₂ ε a b) = jetTrunc N (fun ε => I₂ ε b a))
    (htr : jetTrunc N (fun ε => ∑ a : Index, ∑ b : Index, FixedTangent.metric a b * (I₁ ε a b - I₂ ε a b)) = 0)
    (hnull : ∀ j : Fin 9, jetTrunc N (fun ε =>
      ∑ a : Index, ∑ b : Index, α j ε a * (I₁ ε a b - I₂ ε a b) * α j ε b) = 0) :
    ∀ a b, jetTrunc N (fun ε => I₁ ε a b) = jetTrunc N (fun ε => I₂ ε a b) := by
  have hind : ∀ m : ℕ, m ≤ N → ∀ a b : Index, jetTrunc m (fun ε => I₁ ε a b - I₂ ε a b) = 0 := by
    intro m
    induction m with
    | zero =>
      intro _ a b
      let M : Matrix Index Index ℂ := fun c d => I₁ 0 c d - I₂ 0 c d
      let Nmat : Matrix Index Index ℂ := FixedTangent.metric * M * FixedTangent.metric
      have hMsym : ∀ c d, M c d = M d c := fun c d => by
        have h1 := congrArg (residue N) (hsym₁ c d)
        have h2 := congrArg (residue N) (hsym₂ c d)
        rw [C_6_jet_trunc_residue, C_6_jet_trunc_residue] at h1 h2
        dsimp only [M]; rw [h1, h2]
      have hMtf : (∑ c : Index, ∑ d : Index, FixedTangent.metric c d * M c d) = 0 := by
        have h := congrArg (residue N) htr
        rw [C_6_jet_trunc_residue, map_zero] at h
        exact h
      have hNsym : ∀ c d, Nmat c d = Nmat d c := fun c d => by
        have ht : Nmatᵀ = Nmat := by
          have hMt : Mᵀ = M := by ext p q; exact hMsym q p
          have hηt : FixedTangent.metricᵀ = FixedTangent.metric := by ext p q; exact s6_eta_sym q p
          dsimp only [Nmat]; rw [Matrix.transpose_mul, Matrix.transpose_mul, hηt, hMt, Matrix.mul_assoc]
        exact congrFun (congrFun ht d) c
      have hNtf : (∑ c : Index, ∑ d : Index, FixedTangent.metric c d * Nmat c d) = 0 := by
        rw [s6_eta_conj_trace M, hMtf]
      have hNnull : ∀ j : Fin 9,
          let u := nineDirectionGrid (K := ℂ) j
          let k := ft2RayDir (false, false) ![0, 0, u.1, 0, u.2]
          metricPair Nmat k k = 0 := fun j => by
        dsimp only [Nmat]
        rw [s6_eta_quad_contract M (nineDirectionGrid (K := ℂ) j).1 (nineDirectionGrid (K := ℂ) j).2]
        have h := congrArg (residue N) (hnull j)
        rw [C_6_jet_trunc_residue, map_zero] at h
        simpa only [← hα0 j] using h
      have hN0 : Nmat = 0 := ft13_sym_tf_zero_of_null_quad Nmat hNsym hNtf hNnull
      have hM0 : M = 0 := by
        have hrec : M = FixedTangent.metric * Nmat * FixedTangent.metric := by
          dsimp only [Nmat]
          rw [Matrix.mul_assoc, Matrix.mul_assoc, FixedTangent.metric_mul_self, Matrix.mul_one,
            ← Matrix.mul_assoc, FixedTangent.metric_mul_self, Matrix.one_mul]
        rw [hrec, hN0, Matrix.mul_zero, Matrix.zero_mul]
      rw [ft14j_jetTrunc_eq_zero_iff]
      intro k hk
      have hk0 : k = 0 := Nat.eq_zero_of_le_zero hk
      subst hk0
      rw [ampTaylorCoeff, Nat.factorial_zero, Nat.cast_one, inv_one, one_smul, iteratedDeriv_zero]
      exact congrFun (congrFun hM0 a) b
    | succ m ih =>
      intro hm a b
      have ihm := ih (Nat.le_of_succ_le hm)
      let M : Matrix Index Index ℂ := fun c d => ampTaylorCoeff (fun ε => I₁ ε c d - I₂ ε c d) (m + 1)
      let Nmat : Matrix Index Index ℂ := FixedTangent.metric * M * FixedTangent.metric
      have hMsym : ∀ c d, M c d = M d c := fun c d => by
        have h1 := (ft14j_jetTrunc_eq_iff N _ _).1 (hsym₁ c d) (m + 1) hm
        have h2 := (ft14j_jetTrunc_eq_iff N _ _).1 (hsym₂ c d) (m + 1) hm
        have hsub : ∀ p q, M p q = ampTaylorCoeff (fun ε => I₁ ε p q) (m + 1) -
            ampTaylorCoeff (fun ε => I₂ ε p q) (m + 1) := fun p q => by
          have hj := ft14j_jetTrunc_sub (m + 1) (hI₁ p q) (hI₂ p q)
          have hc := congrArg (fun x => jetCoeff (m + 1) x (m + 1)) hj
          rw [C_6_jet_coeff_trunc_formula, sub_eq_add_neg, (C_5_jet_coeff_basic (m + 1)).1,
            show -jetTrunc (m + 1) (fun ε => I₂ ε p q) = (-1 : ℂ) • jetTrunc (m + 1) (fun ε => I₂ ε p q) from by simp,
            (C_5_jet_coeff_basic (m + 1)).2.1, C_6_jet_coeff_trunc_formula, C_6_jet_coeff_trunc_formula] at hc
          simp only [le_rfl, ↓reduceIte] at hc
          dsimp only [M]; linear_combination hc
        rw [hsub c d, hsub d c, h1, h2]
      have hMtf : (∑ c : Index, ∑ d : Index, FixedTangent.metric c d * M c d) = 0 := by
        have htr_m : jetTrunc (m + 1) (fun ε => ∑ c : Index, ∑ d : Index, FixedTangent.metric c d *
            (I₁ ε c d - I₂ ε c d)) = 0 := by
          rw [ft14j_jetTrunc_eq_zero_iff]
          intro k hk
          exact (ft14j_jetTrunc_eq_zero_iff N _).1 htr k (hk.trans hm)
        rw [ft14j_jetTrunc_sum (m + 1) Finset.univ
          (fun c ε => ∑ d : Index, FixedTangent.metric c d * (I₁ ε c d - I₂ ε c d)) fun c _ =>
          Finset.analyticAt_fun_sum Finset.univ fun d _ =>
            (analyticAt_const (v := FixedTangent.metric c d)).fun_mul ((hI₁ c d).fun_sub (hI₂ c d))] at htr_m
        have hc := congrArg (fun x => jetCoeff (m + 1) x (m + 1)) htr_m
        rw [show (0 : JetAlgebra (m + 1)) = algebraMap ℂ (JetAlgebra (m + 1)) 0 from (map_zero _).symm,
          (C_5_jet_coeff_basic (m + 1)).2.2.2.1] at hc
        simp only [Nat.succ_ne_zero, ↓reduceIte] at hc
        have hsum_c : jetCoeff (m + 1) (∑ c : Index, jetTrunc (m + 1) (fun ε =>
            ∑ d : Index, FixedTangent.metric c d * (I₁ ε c d - I₂ ε c d))) (m + 1) =
            ∑ c : Index, ∑ d : Index, FixedTangent.metric c d * M c d := by
          refine (s6_jetCoeff_sum Finset.univ (m + 1) (m + 1) _).trans ?_
          refine Finset.sum_congr rfl fun c _ => ?_
          rw [ft14j_jetTrunc_sum (m + 1) Finset.univ
              (fun d ε => FixedTangent.metric c d * (I₁ ε c d - I₂ ε c d)) fun d _ =>
              (analyticAt_const (v := FixedTangent.metric c d)).fun_mul ((hI₁ c d).fun_sub (hI₂ c d))]
          refine (s6_jetCoeff_sum Finset.univ (m + 1) (m + 1) _).trans ?_
          refine Finset.sum_congr rfl fun d _ => ?_
          rw [ft14j_jetTrunc_mul (m + 1) (analyticAt_const (v := FixedTangent.metric c d)) ((hI₁ c d).fun_sub (hI₂ c d)),
            ft14j_jetTrunc_const, ← Algebra.smul_def, (C_5_jet_coeff_basic (m + 1)).2.1,
            C_6_jet_coeff_trunc_formula]
          simp only [le_rfl, ↓reduceIte]; rfl
        rwa [hsum_c] at hc
      have hNsym : ∀ c d, Nmat c d = Nmat d c := fun c d => by
        have ht : Nmatᵀ = Nmat := by
          have hMt : Mᵀ = M := by ext p q; exact hMsym q p
          have hηt : FixedTangent.metricᵀ = FixedTangent.metric := by ext p q; exact s6_eta_sym q p
          dsimp only [Nmat]; rw [Matrix.transpose_mul, Matrix.transpose_mul, hηt, hMt, Matrix.mul_assoc]
        exact congrFun (congrFun ht d) c
      have hNtf : (∑ c : Index, ∑ d : Index, FixedTangent.metric c d * Nmat c d) = 0 := by
        rw [s6_eta_conj_trace M, hMtf]
      have hNnull : ∀ j : Fin 9,
          let u := nineDirectionGrid (K := ℂ) j
          let k := ft2RayDir (false, false) ![0, 0, u.1, 0, u.2]
          metricPair Nmat k k = 0 := fun j => by
        dsimp only [Nmat]
        rw [s6_eta_quad_contract M (nineDirectionGrid (K := ℂ) j).1 (nineDirectionGrid (K := ℂ) j).2]
        have hnj : jetTrunc (m + 1) (fun ε => ∑ c : Index, ∑ d : Index,
            α j ε c * (I₁ ε c d - I₂ ε c d) * α j ε d) = 0 := by
          rw [ft14j_jetTrunc_eq_zero_iff]
          intro k hk
          exact (ft14j_jetTrunc_eq_zero_iff N _).1 (hnull j) k (hk.trans hm)
        have hterm : ∀ c d : Index, jetTrunc (m + 1) (fun ε => α j ε c * (I₁ ε c d - I₂ ε c d) * α j ε d) =
            (α j 0 c * M c d * α j 0 d) • highestGenerator m := fun c d => by
          have htop : jetTrunc (m + 1) (fun ε => I₁ ε c d - I₂ ε c d) = M c d • highestGenerator m := by
            apply (C_5_jet_coeff_basic (m + 1)).2.2.2.2.2
            intro k hk
            rw [C_6_jet_coeff_trunc_formula, (C_5_jet_coeff_basic (m + 1)).2.1, highestGenerator,
              (C_5_jet_coeff_basic (m + 1)).2.2.2.2.1 (m + 1) k le_rfl]
            simp only [hk, ↓reduceIte]
            by_cases hkeq : k = m + 1
            · subst hkeq; simp [M]
            · simp only [hkeq, ↓reduceIte, mul_zero]
              exact (ft14j_jetTrunc_eq_zero_iff m _).1 (ihm c d) k (by omega)
          have hmul_hi : ∀ {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0),
              jetTrunc (m + 1) f * highestGenerator m = f 0 • highestGenerator m := fun {f} hf => by
            have hpow : AnalyticAt ℂ (fun ε : ℂ => ε ^ (m + 1)) 0 := analyticAt_id.pow (m + 1)
            have hf_sub : jetTrunc (m + 1) (fun ε => f ε - f 0) * highestGenerator m = 0 := by
              have h0 := ft14j_jetTrunc_mul_zero_of_res_zero_and_prev_zero m (hf.fun_sub analyticAt_const)
                hpow (sub_self (f 0)) (s6_jetTrunc_pow_succ_eq_zero m)
              rw [ft14j_jetTrunc_mul (m + 1) (hf.fun_sub analyticAt_const) hpow,
                s6_jetTrunc_pow_succ_eq_hi m] at h0
              exact h0
            rw [ft14j_jetTrunc_sub (m + 1) hf analyticAt_const, ft14j_jetTrunc_const, sub_mul, ← Algebra.smul_def] at hf_sub
            exact sub_eq_zero.1 hf_sub
          rw [ft14j_jetTrunc_mul (m + 1) ((hα j c).fun_mul ((hI₁ c d).fun_sub (hI₂ c d))) (hα j d),
            ft14j_jetTrunc_mul (m + 1) (hα j c) ((hI₁ c d).fun_sub (hI₂ c d)), htop,
            mul_smul_comm, hmul_hi (hα j c), smul_smul, smul_mul_assoc, mul_comm (highestGenerator m),
            hmul_hi (hα j d), smul_smul]
          congr 1; ring
        rw [ft14j_jetTrunc_sum (m + 1) Finset.univ _ fun c _ =>
          Finset.analyticAt_fun_sum Finset.univ fun d _ => ((hα j c).fun_mul ((hI₁ c d).fun_sub (hI₂ c d))).fun_mul (hα j d)] at hnj
        have hsum_val : (∑ c : Index, jetTrunc (m + 1) (fun ε => ∑ d : Index,
            α j ε c * (I₁ ε c d - I₂ ε c d) * α j ε d)) =
            (∑ c : Index, ∑ d : Index, α j 0 c * M c d * α j 0 d) • highestGenerator m := by
          rw [Finset.sum_smul]
          refine Finset.sum_congr rfl fun c _ => ?_
          rw [ft14j_jetTrunc_sum (m + 1) Finset.univ _ fun d _ =>
            ((hα j c).fun_mul ((hI₁ c d).fun_sub (hI₂ c d))).fun_mul (hα j d), Finset.sum_smul]
          exact Finset.sum_congr rfl fun d _ => hterm c d
        rw [hsum_val] at hnj
        have hc := congrArg (fun x => jetCoeff (m + 1) x (m + 1)) hnj
        rw [(C_5_jet_coeff_basic (m + 1)).2.1, highestGenerator,
          (C_5_jet_coeff_basic (m + 1)).2.2.2.2.1 (m + 1) (m + 1) le_rfl,
          show (0 : JetAlgebra (m + 1)) = algebraMap ℂ (JetAlgebra (m + 1)) 0 from (map_zero _).symm,
          (C_5_jet_coeff_basic (m + 1)).2.2.2.1] at hc
        simp only [Nat.succ_ne_zero, ↓reduceIte, mul_one] at hc
        simpa only [← hα0 j] using hc
      have hN0 : Nmat = 0 := ft13_sym_tf_zero_of_null_quad Nmat hNsym hNtf hNnull
      have hM0 : M = 0 := by
        have hrec : M = FixedTangent.metric * Nmat * FixedTangent.metric := by
          dsimp only [Nmat]
          rw [Matrix.mul_assoc, Matrix.mul_assoc, FixedTangent.metric_mul_self, Matrix.mul_one,
            ← Matrix.mul_assoc, FixedTangent.metric_mul_self, Matrix.one_mul]
        rw [hrec, hN0, Matrix.mul_zero, Matrix.zero_mul]
      rw [ft14j_jetTrunc_eq_zero_iff]
      intro k hk
      by_cases hkeq : k = m + 1
      · subst hkeq; exact congrFun (congrFun hM0 a) b
      · exact (ft14j_jetTrunc_eq_zero_iff m _).1 (ihm a b) k (by omega)
  intro a b
  have h0 := hind N le_rfl a b
  rw [ft14j_jetTrunc_sub N (hI₁ a b) (hI₂ a b)] at h0
  exact sub_eq_zero.1 h0

/-- Local congruence of `generationEinsteinTrace` at `0` for two metric families agreeing mod `ε^{N+1}`
on a neighborhood of `0`. -/
private theorem s6_einsteinTrace_eq_of_metric_eq [FT14StepS6Hyp T_5_ft14_step_jet_calculus_v1] {N : ℕ} {g₁ g₂ : ℂ → MetricField}
    (hg₁ : ∀ a b, AnalyticAt ℂ (fun p : ℂ × MPt => g₁ p.1 p.2 a b) (0, 0))
    (hg₂ : ∀ a b, AnalyticAt ℂ (fun p : ℂ × MPt => g₂ p.1 p.2 a b) (0, 0))
    (hdet₁ : (g₁ 0 0).det ≠ 0) (hdet₂ : (g₂ 0 0).det ≠ 0)
    (heq : ∀ᶠ x in 𝓝 (0 : MPt), ∀ a b : Index,
      jetTrunc N (fun ε => g₁ ε x a b) = jetTrunc N (fun ε => g₂ ε x a b)) :
    jetTrunc N (fun ε => generationEinsteinTrace (g₁ ε) 0) =
      jetTrunc N (fun ε => generationEinsteinTrace (g₂ ε) 0) := by
  have hcp_eq : ∀ (F₁ F₂ : ℂ × MPt → ℂ) (a : Index),
      AnalyticAt ℂ F₁ (0, 0) → AnalyticAt ℂ F₂ (0, 0) →
      (∀ᶠ x in 𝓝 (0 : MPt), jetTrunc N (fun ε => F₁ (ε, x)) = jetTrunc N (fun ε => F₂ (ε, x))) →
      ∀ᶠ x in 𝓝 (0 : MPt),
        jetTrunc N (fun ε => coordPartial a (fun y => F₁ (ε, y)) x) =
        jetTrunc N (fun ε => coordPartial a (fun y => F₂ (ε, y)) x) := by
    intro F₁ F₂ a hF₁ hF₂ hFeq
    have h0 := ft14j_jetTrunc_fderiv_zero N (fun p : ℂ × MPt => F₁ p - F₂ p) 0 (hF₁.fun_sub hF₂)
      (by
        filter_upwards [hFeq, (continuousAt_const.prodMk continuousAt_id).eventually
          (hF₁.eventually_analyticAt.and hF₂.eventually_analyticAt)] with x hx hA
        have h1 : AnalyticAt ℂ (fun ε => F₁ (ε, x)) 0 :=
          AnalyticAt.comp (g := F₁) (f := fun ε => (ε, x)) hA.1 (analyticAt_id.prod analyticAt_const)
        have h2 : AnalyticAt ℂ (fun ε => F₂ (ε, x)) 0 :=
          AnalyticAt.comp (g := F₂) (f := fun ε => (ε, x)) hA.2 (analyticAt_id.prod analyticAt_const)
        rw [ft14j_jetTrunc_sub N h1 h2, hx, sub_self])
      (Pi.single a 1)
    filter_upwards [h0, (continuousAt_const.prodMk continuousAt_id).eventually
      (hF₁.eventually_analyticAt.and hF₂.eventually_analyticAt)] with x hx hA
    have hev : (fun ε => fderiv ℂ (fun p : ℂ × MPt => F₁ p - F₂ p) (ε, x) (0, Pi.single a 1)) =ᶠ[𝓝 (0 : ℂ)]
        fun ε => coordPartial a (fun y => F₁ (ε, y)) x - coordPartial a (fun y => F₂ (ε, y)) x := by
      filter_upwards [(continuousAt_id.prodMk (continuousAt_const : ContinuousAt (fun _ : ℂ => x) 0)).eventually
        (hA.1.eventually_analyticAt.and hA.2.eventually_analyticAt)] with ε hε
      have h1 : HasFDerivAt (fun y : MPt => F₁ (ε, y))
          (fderiv ℂ F₁ (ε, x) ∘L ContinuousLinearMap.prod 0 (ContinuousLinearMap.id ℂ MPt)) x :=
        hε.1.differentiableAt.hasFDerivAt.comp x ((hasFDerivAt_const (𝕜 := ℂ) ε x).prodMk (hasFDerivAt_id x))
      have h2 : HasFDerivAt (fun y : MPt => F₂ (ε, y))
          (fderiv ℂ F₂ (ε, x) ∘L ContinuousLinearMap.prod 0 (ContinuousLinearMap.id ℂ MPt)) x :=
        hε.2.differentiableAt.hasFDerivAt.comp x ((hasFDerivAt_const (𝕜 := ℂ) ε x).prodMk (hasFDerivAt_id x))
      have hsub : HasFDerivAt (fun y : MPt => F₁ (ε, y) - F₂ (ε, y))
          (fderiv ℂ (fun p : ℂ × MPt => F₁ p - F₂ p) (ε, x) ∘L
            ContinuousLinearMap.prod 0 (ContinuousLinearMap.id ℂ MPt)) x :=
        (hε.1.fun_sub hε.2).differentiableAt.hasFDerivAt.comp x
          ((hasFDerivAt_const (𝕜 := ℂ) ε x).prodMk (hasFDerivAt_id x))
      rw [s6_coordPartial_eq_fderiv h1.differentiableAt a, s6_coordPartial_eq_fderiv h2.differentiableAt a]
      have hfd1 : fderiv ℂ (fun p : ℂ × MPt => F₁ p - F₂ p) (ε, x) (0, Pi.single a 1) =
          fderiv ℂ (fun y => F₁ (ε, y) - F₂ (ε, y)) x (Pi.single a 1) := by rw [hsub.fderiv]; rfl
      rw [hfd1, (h1.differentiableAt.hasFDerivAt.fun_sub h2.differentiableAt.hasFDerivAt).fderiv]; rfl
    rw [ft14j_jetTrunc_congr N hev] at hx
    have h1 : AnalyticAt ℂ (fun ε => coordPartial a (fun y => F₁ (ε, y)) x) 0 :=
      AnalyticAt.comp (g := fun p : ℂ × MPt => coordPartial a (fun y => F₁ (p.1, y)) p.2)
        (f := fun ε => (ε, x)) (s6_joint_coordPartial_analyticAt hA.1 a) (analyticAt_id.prod analyticAt_const)
    have h2 : AnalyticAt ℂ (fun ε => coordPartial a (fun y => F₂ (ε, y)) x) 0 :=
      AnalyticAt.comp (g := fun p : ℂ × MPt => coordPartial a (fun y => F₂ (p.1, y)) p.2)
        (f := fun ε => (ε, x)) (s6_joint_coordPartial_analyticAt hA.2 a) (analyticAt_id.prod analyticAt_const)
    rw [ft14j_jetTrunc_sub N h1 h2] at hx
    exact sub_eq_zero.1 hx
  have hinv₁ : ∀ a b, AnalyticAt ℂ (fun p : ℂ × MPt => ordinaryMetricInverse (g₁ p.1) p.2 a b) (0, 0) :=
    fun a b => AnalyticMatrixInverse.analyticAt_inverse_component (fun p : ℂ × MPt => g₁ p.1 p.2) hg₁ hdet₁ a b
  have hinv₂ : ∀ a b, AnalyticAt ℂ (fun p : ℂ × MPt => ordinaryMetricInverse (g₂ p.1) p.2 a b) (0, 0) :=
    fun a b => AnalyticMatrixInverse.analyticAt_inverse_component (fun p : ℂ × MPt => g₂ p.1 p.2) hg₂ hdet₂ a b
  have hinv_eq : ∀ᶠ x in 𝓝 (0 : MPt), ∀ a b : Index,
      jetTrunc N (fun ε => ordinaryMetricInverse (g₁ ε) x a b) =
      jetTrunc N (fun ε => ordinaryMetricInverse (g₂ ε) x a b) := by
    have hd1 := ((AnalyticMatrixInverse.analyticAt_det (fun p : ℂ × MPt => g₁ p.1 p.2) hg₁).comp
      (analyticAt_const.prod analyticAt_id)).continuousAt.eventually_ne hdet₁
    have hd2 := ((AnalyticMatrixInverse.analyticAt_det (fun p : ℂ × MPt => g₂ p.1 p.2) hg₂).comp
      (analyticAt_const.prod analyticAt_id)).continuousAt.eventually_ne hdet₂
    have hA1 := Filter.eventually_all.2 fun a => Filter.eventually_all.2 fun b =>
      (continuousAt_const.prodMk continuousAt_id).eventually (hg₁ a b).eventually_analyticAt
    have hA2 := Filter.eventually_all.2 fun a => Filter.eventually_all.2 fun b =>
      (continuousAt_const.prodMk continuousAt_id).eventually (hg₂ a b).eventually_analyticAt
    filter_upwards [heq, hd1, hd2, hA1, hA2] with x hx hd1x hd2x hA1x hA2x a b
    exact s6_jetTrunc_mat_inv_congr N (fun ε => g₁ ε x) (fun ε => g₂ ε x)
      (fun p q => AnalyticAt.comp (g := fun v : ℂ × MPt => g₁ v.1 v.2 p q) (f := fun ε => (ε, x))
        (hA1x p q) (analyticAt_id.prod analyticAt_const))
      (fun p q => AnalyticAt.comp (g := fun v : ℂ × MPt => g₂ v.1 v.2 p q) (f := fun ε => (ε, x))
        (hA2x p q) (analyticAt_id.prod analyticAt_const))
      hd1x hd2x hx a b
  have hdiv_c : ∀ {F : ℂ × MPt → ℂ}, AnalyticAt ℂ F (0, 0) → ∀ c : ℂ,
      AnalyticAt ℂ (fun p : ℂ × MPt => F p / c) (0, 0) := fun hFa c => by
    simpa only [div_eq_mul_inv] using hFa.fun_mul analyticAt_const
  have hconn₁ : ∀ p₁ q₁ m₁, AnalyticAt ℂ (fun p : ℂ × MPt =>
      connection (g₁ p.1) (ordinaryMetricInverse (g₁ p.1)) p.2 p₁ q₁ m₁) (0, 0) := fun p₁ q₁ m₁ => by
    simp only [connection, Matrix.mulVec, dotProduct, lowerConnection, metricFirst]
    exact Finset.analyticAt_fun_sum Finset.univ fun n _ =>
      (hinv₁ m₁ n).fun_mul (hdiv_c (((s6_joint_coordPartial_analyticAt (hg₁ q₁ n) p₁).fun_add
        (s6_joint_coordPartial_analyticAt (hg₁ p₁ n) q₁)).fun_sub
        (s6_joint_coordPartial_analyticAt (hg₁ p₁ q₁) n)) 2)
  have hconn₂ : ∀ p₁ q₁ m₁, AnalyticAt ℂ (fun p : ℂ × MPt =>
      connection (g₂ p.1) (ordinaryMetricInverse (g₂ p.1)) p.2 p₁ q₁ m₁) (0, 0) := fun p₁ q₁ m₁ => by
    simp only [connection, Matrix.mulVec, dotProduct, lowerConnection, metricFirst]
    exact Finset.analyticAt_fun_sum Finset.univ fun n _ =>
      (hinv₂ m₁ n).fun_mul (hdiv_c (((s6_joint_coordPartial_analyticAt (hg₂ q₁ n) p₁).fun_add
        (s6_joint_coordPartial_analyticAt (hg₂ p₁ n) q₁)).fun_sub
        (s6_joint_coordPartial_analyticAt (hg₂ p₁ q₁) n)) 2)
  have hdg_eq : ∀ a b c : Index, ∀ᶠ x in 𝓝 (0 : MPt),
      jetTrunc N (fun ε => metricFirst (g₁ ε) x a b c) = jetTrunc N (fun ε => metricFirst (g₂ ε) x a b c) :=
    fun a b c => hcp_eq (fun p => g₁ p.1 p.2 b c) (fun p => g₂ p.1 p.2 b c) a (hg₁ b c) (hg₂ b c)
      (heq.mono fun x hx => hx b c)
  have hconn_eq : ∀ p₁ q₁ m₁ : Index, ∀ᶠ x in 𝓝 (0 : MPt),
      jetTrunc N (fun ε => connection (g₁ ε) (ordinaryMetricInverse (g₁ ε)) x p₁ q₁ m₁) =
      jetTrunc N (fun ε => connection (g₂ ε) (ordinaryMetricInverse (g₂ ε)) x p₁ q₁ m₁) := by
    intro p₁ q₁ m₁
    have hdg := Filter.eventually_all.2 fun a => Filter.eventually_all.2 fun b =>
      Filter.eventually_all.2 fun c => hdg_eq a b c
    have hA1 := Filter.eventually_all.2 fun a => Filter.eventually_all.2 fun b =>
      (continuousAt_const.prodMk continuousAt_id).eventually
        ((hinv₁ a b).eventually_analyticAt.and ((hg₁ a b).eventually_analyticAt))
    have hA2 := Filter.eventually_all.2 fun a => Filter.eventually_all.2 fun b =>
      (continuousAt_const.prodMk continuousAt_id).eventually
        ((hinv₂ a b).eventually_analyticAt.and ((hg₂ a b).eventually_analyticAt))
    filter_upwards [hinv_eq, hdg, hA1, hA2] with x hinvx hdgx hA1x hA2x
    simp only [connection, Matrix.mulVec, dotProduct, lowerConnection]
    have hdiv1 : ∀ {F : ℂ → ℂ}, AnalyticAt ℂ F 0 → ∀ c : ℂ, AnalyticAt ℂ (fun ε => F ε / c) 0 := fun hFa c => by
      simpa only [div_eq_mul_inv] using hFa.fun_mul analyticAt_const
    have hT1 : ∀ n : Index, AnalyticAt ℂ (fun ε => ordinaryMetricInverse (g₁ ε) x m₁ n *
        ((metricFirst (g₁ ε) x p₁ q₁ n + metricFirst (g₁ ε) x q₁ p₁ n - metricFirst (g₁ ε) x n p₁ q₁) / 2)) 0 :=
      fun n => (AnalyticAt.comp (g := fun p : ℂ × MPt => ordinaryMetricInverse (g₁ p.1) p.2 m₁ n)
          (f := fun ε => (ε, x)) (hA1x m₁ n).1 (analyticAt_id.prod analyticAt_const)).fun_mul
        (hdiv1 (((AnalyticAt.comp (g := fun p : ℂ × MPt => coordPartial p₁ (fun y => g₁ p.1 y q₁ n) p.2)
            (f := fun ε => (ε, x)) (s6_joint_coordPartial_analyticAt (hA1x q₁ n).2 p₁) (analyticAt_id.prod analyticAt_const)).fun_add
          (AnalyticAt.comp (g := fun p : ℂ × MPt => coordPartial q₁ (fun y => g₁ p.1 y p₁ n) p.2)
            (f := fun ε => (ε, x)) (s6_joint_coordPartial_analyticAt (hA1x p₁ n).2 q₁) (analyticAt_id.prod analyticAt_const))).fun_sub
          (AnalyticAt.comp (g := fun p : ℂ × MPt => coordPartial n (fun y => g₁ p.1 y p₁ q₁) p.2)
            (f := fun ε => (ε, x)) (s6_joint_coordPartial_analyticAt (hA1x p₁ q₁).2 n) (analyticAt_id.prod analyticAt_const))) 2)
    have hT2 : ∀ n : Index, AnalyticAt ℂ (fun ε => ordinaryMetricInverse (g₂ ε) x m₁ n *
        ((metricFirst (g₂ ε) x p₁ q₁ n + metricFirst (g₂ ε) x q₁ p₁ n - metricFirst (g₂ ε) x n p₁ q₁) / 2)) 0 :=
      fun n => (AnalyticAt.comp (g := fun p : ℂ × MPt => ordinaryMetricInverse (g₂ p.1) p.2 m₁ n)
          (f := fun ε => (ε, x)) (hA2x m₁ n).1 (analyticAt_id.prod analyticAt_const)).fun_mul
        (hdiv1 (((AnalyticAt.comp (g := fun p : ℂ × MPt => coordPartial p₁ (fun y => g₂ p.1 y q₁ n) p.2)
            (f := fun ε => (ε, x)) (s6_joint_coordPartial_analyticAt (hA2x q₁ n).2 p₁) (analyticAt_id.prod analyticAt_const)).fun_add
          (AnalyticAt.comp (g := fun p : ℂ × MPt => coordPartial q₁ (fun y => g₂ p.1 y p₁ n) p.2)
            (f := fun ε => (ε, x)) (s6_joint_coordPartial_analyticAt (hA2x p₁ n).2 q₁) (analyticAt_id.prod analyticAt_const))).fun_sub
          (AnalyticAt.comp (g := fun p : ℂ × MPt => coordPartial n (fun y => g₂ p.1 y p₁ q₁) p.2)
            (f := fun ε => (ε, x)) (s6_joint_coordPartial_analyticAt (hA2x p₁ q₁).2 n) (analyticAt_id.prod analyticAt_const))) 2)
    rw [ft14j_jetTrunc_sum N Finset.univ _ fun n _ => hT1 n,
      ft14j_jetTrunc_sum N Finset.univ _ fun n _ => hT2 n]
    refine Finset.sum_congr rfl fun n _ => ?_
    have hm1 : ∀ a b c : Index, AnalyticAt ℂ (fun ε => metricFirst (g₁ ε) x a b c) 0 := fun a b c =>
      AnalyticAt.comp (g := fun p : ℂ × MPt => coordPartial a (fun y => g₁ p.1 y b c) p.2)
        (f := fun ε => (ε, x)) (s6_joint_coordPartial_analyticAt (hA1x b c).2 a) (analyticAt_id.prod analyticAt_const)
    have hm2 : ∀ a b c : Index, AnalyticAt ℂ (fun ε => metricFirst (g₂ ε) x a b c) 0 := fun a b c =>
      AnalyticAt.comp (g := fun p : ℂ × MPt => coordPartial a (fun y => g₂ p.1 y b c) p.2)
        (f := fun ε => (ε, x)) (s6_joint_coordPartial_analyticAt (hA2x b c).2 a) (analyticAt_id.prod analyticAt_const)
    have hi1 : AnalyticAt ℂ (fun ε => ordinaryMetricInverse (g₁ ε) x m₁ n) 0 :=
      AnalyticAt.comp (g := fun p : ℂ × MPt => ordinaryMetricInverse (g₁ p.1) p.2 m₁ n)
        (f := fun ε => (ε, x)) (hA1x m₁ n).1 (analyticAt_id.prod analyticAt_const)
    have hi2 : AnalyticAt ℂ (fun ε => ordinaryMetricInverse (g₂ ε) x m₁ n) 0 :=
      AnalyticAt.comp (g := fun p : ℂ × MPt => ordinaryMetricInverse (g₂ p.1) p.2 m₁ n)
        (f := fun ε => (ε, x)) (hA2x m₁ n).1 (analyticAt_id.prod analyticAt_const)
    rw [ft14j_jetTrunc_mul N hi1 (hdiv1 (((hm1 p₁ q₁ n).fun_add (hm1 q₁ p₁ n)).fun_sub (hm1 n p₁ q₁)) 2),
      ft14j_jetTrunc_mul N hi2 (hdiv1 (((hm2 p₁ q₁ n).fun_add (hm2 q₁ p₁ n)).fun_sub (hm2 n p₁ q₁)) 2),
      hinvx m₁ n,
      ft14j_jetTrunc_div N (((hm1 p₁ q₁ n).fun_add (hm1 q₁ p₁ n)).fun_sub (hm1 n p₁ q₁)) analyticAt_const (by norm_num),
      ft14j_jetTrunc_div N (((hm2 p₁ q₁ n).fun_add (hm2 q₁ p₁ n)).fun_sub (hm2 n p₁ q₁)) analyticAt_const (by norm_num),
      ft14j_jetTrunc_sub N ((hm1 p₁ q₁ n).fun_add (hm1 q₁ p₁ n)) (hm1 n p₁ q₁),
      ft14j_jetTrunc_sub N ((hm2 p₁ q₁ n).fun_add (hm2 q₁ p₁ n)) (hm2 n p₁ q₁),
      ft14j_jetTrunc_add N (hm1 p₁ q₁ n) (hm1 q₁ p₁ n),
      ft14j_jetTrunc_add N (hm2 p₁ q₁ n) (hm2 q₁ p₁ n),
      hdgx p₁ q₁ n, hdgx q₁ p₁ n, hdgx n p₁ q₁]
  have hdconn_eq : ∀ a p₁ q₁ m₁ : Index,
      jetTrunc N (fun ε => coordPartial a (fun y => connection (g₁ ε) (ordinaryMetricInverse (g₁ ε)) y p₁ q₁ m₁) 0) =
      jetTrunc N (fun ε => coordPartial a (fun y => connection (g₂ ε) (ordinaryMetricInverse (g₂ ε)) y p₁ q₁ m₁) 0) :=
    fun a p₁ q₁ m₁ => (hcp_eq _ _ a (hconn₁ p₁ q₁ m₁) (hconn₂ p₁ q₁ m₁) (hconn_eq p₁ q₁ m₁)).self_of_nhds
  -- Now compare `generationRicci` and `generationEinsteinTrace` at `0` term-by-term!
  have hconn1_0 : ∀ p₁ q₁ m₁, AnalyticAt ℂ (fun ε => connection (g₁ ε) (ordinaryMetricInverse (g₁ ε)) 0 p₁ q₁ m₁) 0 :=
    fun p₁ q₁ m₁ => AnalyticAt.comp (g := fun p : ℂ × MPt => connection (g₁ p.1) (ordinaryMetricInverse (g₁ p.1)) p.2 p₁ q₁ m₁)
      (f := fun ε => (ε, (0 : MPt))) (hconn₁ p₁ q₁ m₁) (analyticAt_id.prod analyticAt_const)
  have hconn2_0 : ∀ p₁ q₁ m₁, AnalyticAt ℂ (fun ε => connection (g₂ ε) (ordinaryMetricInverse (g₂ ε)) 0 p₁ q₁ m₁) 0 :=
    fun p₁ q₁ m₁ => AnalyticAt.comp (g := fun p : ℂ × MPt => connection (g₂ p.1) (ordinaryMetricInverse (g₂ p.1)) p.2 p₁ q₁ m₁)
      (f := fun ε => (ε, (0 : MPt))) (hconn₂ p₁ q₁ m₁) (analyticAt_id.prod analyticAt_const)
  have hdconn1_0 : ∀ a p₁ q₁ m₁, AnalyticAt ℂ (fun ε => coordPartial a (fun y => connection (g₁ ε) (ordinaryMetricInverse (g₁ ε)) y p₁ q₁ m₁) 0) 0 :=
    fun a p₁ q₁ m₁ => AnalyticAt.comp (g := fun p : ℂ × MPt => coordPartial a (fun y => connection (g₁ p.1) (ordinaryMetricInverse (g₁ p.1)) y p₁ q₁ m₁) p.2)
      (f := fun ε => (ε, (0 : MPt))) (s6_joint_coordPartial_analyticAt (hconn₁ p₁ q₁ m₁) a) (analyticAt_id.prod analyticAt_const)
  have hdconn2_0 : ∀ a p₁ q₁ m₁, AnalyticAt ℂ (fun ε => coordPartial a (fun y => connection (g₂ ε) (ordinaryMetricInverse (g₂ ε)) y p₁ q₁ m₁) 0) 0 :=
    fun a p₁ q₁ m₁ => AnalyticAt.comp (g := fun p : ℂ × MPt => coordPartial a (fun y => connection (g₂ p.1) (ordinaryMetricInverse (g₂ p.1)) y p₁ q₁ m₁) p.2)
      (f := fun ε => (ε, (0 : MPt))) (s6_joint_coordPartial_analyticAt (hconn₂ p₁ q₁ m₁) a) (analyticAt_id.prod analyticAt_const)
  have hg1_0 : ∀ a b, AnalyticAt ℂ (fun ε => g₁ ε 0 a b) 0 := fun a b =>
    AnalyticAt.comp (g := fun p : ℂ × MPt => g₁ p.1 p.2 a b) (f := fun ε => (ε, (0 : MPt))) (hg₁ a b) (analyticAt_id.prod analyticAt_const)
  have hg2_0 : ∀ a b, AnalyticAt ℂ (fun ε => g₂ ε 0 a b) 0 := fun a b =>
    AnalyticAt.comp (g := fun p : ℂ × MPt => g₂ p.1 p.2 a b) (f := fun ε => (ε, (0 : MPt))) (hg₂ a b) (analyticAt_id.prod analyticAt_const)
  have hi1_0 : ∀ a b, AnalyticAt ℂ (fun ε => ordinaryMetricInverse (g₁ ε) 0 a b) 0 := fun a b =>
    AnalyticAt.comp (g := fun p : ℂ × MPt => ordinaryMetricInverse (g₁ p.1) p.2 a b) (f := fun ε => (ε, (0 : MPt))) (hinv₁ a b) (analyticAt_id.prod analyticAt_const)
  have hi2_0 : ∀ a b, AnalyticAt ℂ (fun ε => ordinaryMetricInverse (g₂ ε) 0 a b) 0 := fun a b =>
    AnalyticAt.comp (g := fun p : ℂ × MPt => ordinaryMetricInverse (g₂ p.1) p.2 a b) (f := fun ε => (ε, (0 : MPt))) (hinv₂ a b) (analyticAt_id.prod analyticAt_const)
  have hrc1_0 : ∀ a b c e₁, AnalyticAt ℂ (fun ε => raisedCurvature (g₁ ε) (ordinaryMetricInverse (g₁ ε)) 0 a b c e₁) 0 :=
    fun a b c e₁ => ((hdconn1_0 a b c e₁).fun_sub (hdconn1_0 b a c e₁)).fun_add
      (Finset.analyticAt_fun_sum Finset.univ fun n _ =>
        ((hconn1_0 a n e₁).fun_mul (hconn1_0 b c n)).fun_sub
          ((hconn1_0 b n e₁).fun_mul (hconn1_0 a c n)))
  have hrc2_0 : ∀ a b c e₁, AnalyticAt ℂ (fun ε => raisedCurvature (g₂ ε) (ordinaryMetricInverse (g₂ ε)) 0 a b c e₁) 0 :=
    fun a b c e₁ => ((hdconn2_0 a b c e₁).fun_sub (hdconn2_0 b a c e₁)).fun_add
      (Finset.analyticAt_fun_sum Finset.univ fun n _ =>
        ((hconn2_0 a n e₁).fun_mul (hconn2_0 b c n)).fun_sub
          ((hconn2_0 b n e₁).fun_mul (hconn2_0 a c n)))
  have hrc_eq : ∀ a b c e₁,
      jetTrunc N (fun ε => raisedCurvature (g₁ ε) (ordinaryMetricInverse (g₁ ε)) 0 a b c e₁) =
      jetTrunc N (fun ε => raisedCurvature (g₂ ε) (ordinaryMetricInverse (g₂ ε)) 0 a b c e₁) := fun a b c e₁ => by
    unfold raisedCurvature
    rw [ft14j_jetTrunc_add N ((hdconn1_0 a b c e₁).fun_sub (hdconn1_0 b a c e₁))
        (Finset.analyticAt_fun_sum Finset.univ fun n _ =>
          ((hconn1_0 a n e₁).fun_mul (hconn1_0 b c n)).fun_sub
            ((hconn1_0 b n e₁).fun_mul (hconn1_0 a c n))),
      ft14j_jetTrunc_add N ((hdconn2_0 a b c e₁).fun_sub (hdconn2_0 b a c e₁))
        (Finset.analyticAt_fun_sum Finset.univ fun n _ =>
          ((hconn2_0 a n e₁).fun_mul (hconn2_0 b c n)).fun_sub
            ((hconn2_0 b n e₁).fun_mul (hconn2_0 a c n))),
      ft14j_jetTrunc_sub N (hdconn1_0 a b c e₁) (hdconn1_0 b a c e₁),
      ft14j_jetTrunc_sub N (hdconn2_0 a b c e₁) (hdconn2_0 b a c e₁),
      hdconn_eq a b c e₁, hdconn_eq b a c e₁,
      ft14j_jetTrunc_sum N Finset.univ _ fun n _ =>
        ((hconn1_0 a n e₁).fun_mul (hconn1_0 b c n)).fun_sub
          ((hconn1_0 b n e₁).fun_mul (hconn1_0 a c n)),
      ft14j_jetTrunc_sum N Finset.univ _ fun n _ =>
        ((hconn2_0 a n e₁).fun_mul (hconn2_0 b c n)).fun_sub
          ((hconn2_0 b n e₁).fun_mul (hconn2_0 a c n))]
    congr 1
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [ft14j_jetTrunc_sub N ((hconn1_0 a n e₁).fun_mul (hconn1_0 b c n))
        ((hconn1_0 b n e₁).fun_mul (hconn1_0 a c n)),
      ft14j_jetTrunc_sub N ((hconn2_0 a n e₁).fun_mul (hconn2_0 b c n))
        ((hconn2_0 b n e₁).fun_mul (hconn2_0 a c n)),
      ft14j_jetTrunc_mul N (hconn1_0 a n e₁) (hconn1_0 b c n),
      ft14j_jetTrunc_mul N (hconn2_0 a n e₁) (hconn2_0 b c n),
      ft14j_jetTrunc_mul N (hconn1_0 b n e₁) (hconn1_0 a c n),
      ft14j_jetTrunc_mul N (hconn2_0 b n e₁) (hconn2_0 a c n),
      (hconn_eq a n e₁).self_of_nhds, (hconn_eq b c n).self_of_nhds,
      (hconn_eq b n e₁).self_of_nhds, (hconn_eq a c n).self_of_nhds]
  have hRic1_0 : ∀ b c, AnalyticAt ℂ (fun ε => generationRicci (g₁ ε) 0 b c) 0 := fun b c =>
    AnalyticAt.comp (g := fun p : ℂ × MPt => generationRicci (g₁ p.1) p.2 b c) (f := fun ε => (ε, (0 : MPt)))
      ((s6_ricci_trace_joint_analyticAt hg₁ hdet₁).1 b c) (analyticAt_id.prod analyticAt_const)
  have hRic2_0 : ∀ b c, AnalyticAt ℂ (fun ε => generationRicci (g₂ ε) 0 b c) 0 := fun b c =>
    AnalyticAt.comp (g := fun p : ℂ × MPt => generationRicci (g₂ p.1) p.2 b c) (f := fun ε => (ε, (0 : MPt)))
      ((s6_ricci_trace_joint_analyticAt hg₂ hdet₂).1 b c) (analyticAt_id.prod analyticAt_const)
  have hRic_eq : ∀ b c, jetTrunc N (fun ε => generationRicci (g₁ ε) 0 b c) =
      jetTrunc N (fun ε => generationRicci (g₂ ε) 0 b c) := fun b c => by
    unfold generationRicci WaveMetricGeometry.ricci curvature
    rw [ft14j_jetTrunc_sum N Finset.univ _ fun a _ => Finset.analyticAt_fun_sum Finset.univ fun d _ =>
        (hi1_0 a d).fun_mul (Finset.analyticAt_fun_sum Finset.univ fun e₁ _ => (hg1_0 d e₁).fun_mul (hrc1_0 a b c e₁)),
      ft14j_jetTrunc_sum N Finset.univ _ fun a _ => Finset.analyticAt_fun_sum Finset.univ fun d _ =>
        (hi2_0 a d).fun_mul (Finset.analyticAt_fun_sum Finset.univ fun e₁ _ => (hg2_0 d e₁).fun_mul (hrc2_0 a b c e₁))]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [ft14j_jetTrunc_sum N Finset.univ _ fun d _ => (hi1_0 a d).fun_mul (Finset.analyticAt_fun_sum Finset.univ fun e₁ _ => (hg1_0 d e₁).fun_mul (hrc1_0 a b c e₁)),
      ft14j_jetTrunc_sum N Finset.univ _ fun d _ => (hi2_0 a d).fun_mul (Finset.analyticAt_fun_sum Finset.univ fun e₁ _ => (hg2_0 d e₁).fun_mul (hrc2_0 a b c e₁))]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [ft14j_jetTrunc_mul N (hi1_0 a d) (Finset.analyticAt_fun_sum Finset.univ fun e₁ _ => (hg1_0 d e₁).fun_mul (hrc1_0 a b c e₁)),
      ft14j_jetTrunc_mul N (hi2_0 a d) (Finset.analyticAt_fun_sum Finset.univ fun e₁ _ => (hg2_0 d e₁).fun_mul (hrc2_0 a b c e₁)),
      hinv_eq.self_of_nhds a d,
      ft14j_jetTrunc_sum N Finset.univ _ fun e₁ _ => (hg1_0 d e₁).fun_mul (hrc1_0 a b c e₁),
      ft14j_jetTrunc_sum N Finset.univ _ fun e₁ _ => (hg2_0 d e₁).fun_mul (hrc2_0 a b c e₁)]
    congr 1; refine Finset.sum_congr rfl fun e₁ _ => ?_
    rw [ft14j_jetTrunc_mul N (hg1_0 d e₁) (hrc1_0 a b c e₁),
      ft14j_jetTrunc_mul N (hg2_0 d e₁) (hrc2_0 a b c e₁), heq.self_of_nhds d e₁, hrc_eq a b c e₁]
  unfold generationEinsteinTrace
  rw [ft14j_jetTrunc_div N (Finset.analyticAt_fun_sum Finset.univ fun a _ => Finset.analyticAt_fun_sum Finset.univ fun b _ => (hi1_0 a b).fun_mul (hRic1_0 a b)) analyticAt_const (by norm_num),
    ft14j_jetTrunc_div N (Finset.analyticAt_fun_sum Finset.univ fun a _ => Finset.analyticAt_fun_sum Finset.univ fun b _ => (hi2_0 a b).fun_mul (hRic2_0 a b)) analyticAt_const (by norm_num),
    ft14j_jetTrunc_sum N Finset.univ _ fun a _ => Finset.analyticAt_fun_sum Finset.univ fun b _ => (hi1_0 a b).fun_mul (hRic1_0 a b),
    ft14j_jetTrunc_sum N Finset.univ _ fun a _ => Finset.analyticAt_fun_sum Finset.univ fun b _ => (hi2_0 a b).fun_mul (hRic2_0 a b)]
  congr 1; refine Finset.sum_congr rfl fun a _ => ?_
  rw [ft14j_jetTrunc_sum N Finset.univ _ fun b _ => (hi1_0 a b).fun_mul (hRic1_0 a b),
    ft14j_jetTrunc_sum N Finset.univ _ fun b _ => (hi2_0 a b).fun_mul (hRic2_0 a b)]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [ft14j_jetTrunc_mul N (hi1_0 a b) (hRic1_0 a b), ft14j_jetTrunc_mul N (hi2_0 a b) (hRic2_0 a b),
    hinv_eq.self_of_nhds a b, hRic_eq a b]

/-! ## Part 2: Main S-6 theorem (`ft13_stepS6MetricSupply`, `rfl`-equal to `FT14StepS6MetricSupply`) -/

set_option maxHeartbeats 400000 in
/-- **S-6 pure metric bridge (`FT14StepS6MetricSupply`)**: proves the order-`(N + 1)` Einstein
equation on `ball 0 r_pt_n`, free-record reproduction at all `r`, and marked Gram normalization
at `x = 0` for `g_next`, parameterized by `hMarkedGram : FT13MarkedGramSpec`. -/
private theorem ft13_stepS6MetricSupply_of_markedGram [FT14StepS6Hyp T_5_jet_coeff_basic] [FT14StepS6Hyp T_5_jet_lift] [FT14StepS6Hyp T_5_poly_pderiv_hom] [FT14StepS6Hyp T_5_symbol_correction] [FT14StepS6Hyp T_6_amp_coeff_spatial_deriv] [FT14StepS6Hyp T_6_jet_coeff_trunc_formula] [FT14StepS6Hyp T_6_jet_trunc_lift] [FT14StepS6Hyp T_6_jet_trunc_residue] [FT14StepS6Hyp T_6_jet_trunc_truncate] [FT14StepS6Hyp T_holo_osgood] [FT14StepS6Hyp T_5_ft5_nine_density_v1] [FT14StepS6Hyp T_5_ft14_step_jet_calculus_v1] [FT14StepS6Hyp T_5_ft13_linearized_curvature_v1] [FT14StepS6Hyp T_5_ft13_eikonal_linearize_v1] [FT14StepS6Hyp T_5_ft13_contact_to_metric_v1] {k : ℕ} (P : GenerationPresentation) (R_guard : ℝ≥0)
    (a : GenerationInput k) (hP : IsGenerationPresentation P)
    (hLift : P.liftCorrection = (appendixCGuardedC1Presentation P C_5_poly_pderiv_hom R_guard).liftCorrection)
    (hMarkedGram : FT13MarkedGramSpec) :
    ∀ p ∈ a.base, ∀ (N : ℕ) (C : GenerationStage N) (R : SourceStageReadout),
      IsFT14MoserStageInvariant P a p C R →
      ∀ (δ e r_t r_n : ℝ) (zeroLift trial next : GenerationStage (N + 1))
        (H : K5Chart → K5Chart → P9Pt → ℂ)
        (r_pt_t r_dir_t ρ₀_t r_pt_n r_dir_n ρ₀_n : ℝ) (T : SourceStageReadout)
        (den_pre : MPt → JetAlgebra (N + 1)) (d_pre : ℂ → MPt → ℂ),
        0 < e → e ≤ δ → 1 < r_n → r_n ≤ r_t → r_t < (R_guard : ℝ) →
        r_pt_t ≤ R.pointRadius → r_pt_n ≤ r_pt_t →
        trial.chart = (fun _ => k5Tube δ r_t) →
        trial.overlap = supplementTubeOverlap δ r_t →
        next.chart = (fun _ => k5Tube e r_n) →
        next.overlap = supplementTubeOverlap e r_n →
        let g_trial := ft5RawOfAux (fun e => ft4GraphLift trial.graph e (false, false))
          (ft4LiftedDensity C)
        let g_pre := ft5RawOfAux (fun e => ft4GraphLift next.graph e (false, false)) d_pre
        let c_corr : ℂ :=
          ((if N = 0 then a.label p else 0) -
            ampTaylorCoeff (fun ε => generationEinsteinTrace (g_pre ε) 0) (N + 1)) / 12
        let d_next : ℂ → MPt → ℂ := fun ε x =>
          d_pre ε x + ε ^ (N + 1) * (c_corr * metricPair FixedTangent.metric x x)
        let g_next := ft5RawOfAux (fun e => ft4GraphLift next.graph e (false, false)) d_next
        let before0 : GenerationStage (N + 1) := { next with density := den_pre }
        Sec5StepRepair P a p C
          ⟨next, sec5JunkReadout, zeroLift, trial, sec5JunkReadout,
            sec5JunkStage (N + 1), sec5JunkReadout⟩ →
        FT14LightStageGraphHyp P trial r_pt_t r_dir_t ρ₀_t →
        (∀ x ∈ ball (0 : MPt) r_pt_t, ∀ i : K5Chart, ∀ q ∈ ball (0 : K5Dir) r_dir_t,
          restriction N (trial.graph i x q) = C.graph i x q) →
        (∀ x ∈ ball (0 : MPt) r_pt_t, ∀ a₁ b₁ : Bool,
          trial.graph (false, false) x ![if a₁ then 1 else 0, if b₁ then 1 else 0] =
            algebraMap ℂ _ (ft2FlatScalar (false, false) x ![if a₁ then 1 else 0, if b₁ then 1 else 0])) →
        FT14CanonicalReadoutData { trial with density := fun x => jetCoeffLift N (C.density x) }
          r_pt_t r_dir_t ρ₀_t (ft4LiftedDensity C) ft14LightConstBundle T →
        (∀ᶠ x in 𝓝 (0 : MPt), ∀ a₁ b₁ : Index,
          jetTrunc N (fun ε => generationTraceFreeSchouten (g_trial ε) x a₁ b₁) = 0) →
        (∀ m, 2 ≤ m →
          ft3TrialSchoutenReadout N g_trial m (ft3TrialSchoutenOf N g_trial m) ∧
          d5SymbolD m (Submodule.Quotient.mk (ft3TrialSchoutenOf N g_trial m) : D5Q m) = 0) →
        (∀ i j, H i j ∈ k5CubicGauge (next.overlap j i)) →
        (∀ i j, ∀ z ∈ next.overlap i j, ∀ d : Fin 5,
          next.point i j z d - trial.point i j z d =
            -(p81ContactVector (H i j) (k5Transition i j z) d) • highestGenerator N) →
        (∀ i j, ∀ w ∈ next.overlap j i,
          H i j w = ∑' m : ℕ, P.liftCorrection (m + 2)
            (-d5L (m + 2) (Submodule.Quotient.mk (ft3TrialSchoutenOf N g_trial (m + 2)) : D5Q (m + 2)) +
              d5Iota (m + 2)
                ((if N = 0 then
                  (generationPlus (a.input p) (m + 2 - 2), generationMinus (a.input p) (m + 2 - 2))
                  else 0) - trialCoefficientRecord g_trial (N + 1) (m + 2 - 2))) i j w) →
        Sec5StepCorrectedAtlasCore P a p C
          ⟨{ next with
              trialSchouten := ft3TrialSchoutenOf N g_trial,
              trialRecord := fun m => trialCoefficientRecord g_trial (N + 1) (m - 2) },
            sec5JunkReadout, zeroLift, trial, sec5JunkReadout,
            sec5JunkStage (N + 1), sec5JunkReadout⟩ →
        FT14LightStageGraphHyp P next r_pt_n r_dir_n ρ₀_n →
        (∀ x ∈ ball (0 : MPt) r_pt_n, ∀ i : K5Chart, ∀ q ∈ ball (0 : K5Dir) r_dir_n,
          restriction N (next.graph i x q) = C.graph i x q) →
        (∀ x ∈ ball (0 : MPt) r_pt_n, ∀ a₁ b₁ : Bool,
          next.graph (false, false) x ![if a₁ then 1 else 0, if b₁ then 1 else 0] =
            algebraMap ℂ _ (ft2FlatScalar (false, false) x ![if a₁ then 1 else 0, if b₁ then 1 else 0])) →
        FT14LightStageDensityHyp before0 r_pt_n d_pre →
        (∀ᶠ x in 𝓝 (0 : MPt), residue (N + 1) (den_pre x) = 1) →
        (∀ x ∈ ball (0 : MPt) r_pt_n, restriction N (den_pre x) = C.density x) →
        (∀ x ∈ ball (0 : MPt) r_pt_n, ∀ b c : Index,
          jetTrunc (N + 1) (fun ε => generationTraceFreeSchouten (g_pre ε) x b c) = 0) →
        den_pre 0 = jetCoeffLift N (C.density 0) →
        (∀ v : MPt, generationJetDerivative (N + 1) den_pre 0 v =
          jetCoeffLift N (generationJetDerivative N C.density 0 v)) →
        (∀ K_base : SourceStageReadout,
          FT14CanonicalReadoutData before0 r_pt_n r_dir_n ρ₀_n d_pre ft14LightConstBundle K_base →
          ∃ c_pre : ℂ → K5Chart → K5Chart → P9Pt → ℂ,
            (∀ i j, ∀ z ∈ next.overlap i j,
              AnalyticAt ℂ (fun v : ℂ × P9Pt => c_pre v.1 i j v.2) (0, z) ∧
              c_pre 0 i j z = k5Multiplier i j z) ∧
            let B_pre : FT14LightRawBundle := { ft14LightConstBundle with c := c_pre }
            let K := ft14LightRebundle B_pre (ft4PolyTransition next.point) K_base
            ∀ i j, ∀ z ∈ next.overlap i j, ∀ q : Fin 2,
              jetTrunc (N + 1) (fun ε => finiteSourceOpticalDefect K.lift ε i j z q) = 0) →
        (∀ x ∈ ball (0 : MPt) r_pt_n, ∀ b c : Index,
          jetTrunc (N + 1) (fun ε => generationRicci (g_next ε) x b c) =
          jetTrunc (N + 1) (fun ε => (ε * a.label p) * g_next ε x b c)) ∧
        (∀ r a₁ j : ℕ,
          jetTrunc (N + 1) (fun ε =>
            residuePlusComp r (germPlusRecord (ε * a.label p) (g_next ε) r) a₁ j) =
            parameter (N + 1) * algebraMap ℂ _ (residuePlusComp r (generationPlus (a.input p) r) a₁ j) ∧
          jetTrunc (N + 1) (fun ε =>
            residueMinusComp r (germMinusRecord (ε * a.label p) (g_next ε) r) a₁ j) =
            parameter (N + 1) * algebraMap ℂ _ (residueMinusComp r (generationMinus (a.input p) r) a₁ j)) ∧
        ∀ a₁ b₁ : Index,
          jetTrunc (N + 1) (fun ε => g_next ε 0 a₁ b₁) = metricOver (JetAlgebra (N + 1)) a₁ b₁ := by
  intro p _hp N C R hInv δ e r_t r_n zeroLift trial next H
    r_pt_t r_dir_t ρ₀_t r_pt_n r_dir_n ρ₀_n T den_pre d_pre
    he heδ hrn1 hrnt hrtG hrpt_tR hrpt_nt hTrCh hTrOv hNxCh hNxOv
    g_trial g_pre c_corr d_next g_next before0
    hRep hGraph_t hRestr_t _hNorm4_t hT_can _hSchZero hSchRead
    hH_cg hShift hH_tsum hCorr hGraph_n hRestr_n hNorm4_n
    hDen_pre hRes_den hRestr_den hP0 hDen0 _hDen_grad _hOpt
  have hrpt_n : 0 < r_pt_n := hGraph_n.2.2.1
  have hrdir_t : 1 < r_dir_t := hGraph_t.2.2.2.1
  have hrdir_n : 1 < r_dir_n := hGraph_n.2.2.2.1
  let r_dir : ℝ := min r_dir_t r_dir_n
  have hrdir : 1 < r_dir := lt_min hrdir_t hrdir_n
  have hrpt_nR : r_pt_n ≤ R.pointRadius := hrpt_nt.trans hrpt_tR
  let A_t := trialMetricOfGraph (fun e => ft4GraphLift trial.graph e (false, false))
  let A_n := trialMetricOfGraph (fun e => ft4GraphLift next.graph e (false, false))
  let d_base := ft4LiftedDensity C
  -- 1. Regularity of `d_base`, `d_pre`, `d_next`, `A_t`, `A_n`, `g_trial`, `g_pre`, `g_next` on `ball 0 r_pt_n`
  have hd_base_ana : ∀ x ∈ ball (0 : MPt) r_pt_n, AnalyticAt ℂ (fun p' : ℂ × MPt => d_base p'.1 p'.2) (0, x) :=
    fun x hx => (ft4_liftedDensity hInv.1.1.1 x (ball_subset_ball hrpt_nR hx)).1
  have hd_base_trunc : ∀ x ∈ ball (0 : MPt) r_pt_n,
      jetTrunc (N + 1) (fun ε => d_base ε x) = jetCoeffLift N (C.density x) := fun x hx =>
    (ft4_liftedDensity hInv.1.1.1 x (ball_subset_ball hrpt_nR hx)).2
  have hd_base0 : ∀ x ∈ ball (0 : MPt) r_pt_n, d_base 0 x = 1 :=
    s6_eqOn_ball_of_eventuallyEq hrpt_n
      (fun x hx => AnalyticAt.comp (g := fun p' : ℂ × MPt => d_base p'.1 p'.2) (f := fun y => ((0 : ℂ), y))
        (hd_base_ana x hx) (analyticAt_const.prod analyticAt_id))
      (fun _ _ => analyticAt_const)
      (by
        filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hrpt_n), hInv.2.2.1] with x hx hres
        have h1 := congrArg (residue (N + 1)) (hd_base_trunc x hx)
        rw [C_6_jet_trunc_residue] at h1
        exact h1.trans ((s6_residue_jetCoeffLift N (C.density x)).trans hres))
  have hd_pre_ana : ∀ x ∈ ball (0 : MPt) r_pt_n, AnalyticAt ℂ (fun p' : ℂ × MPt => d_pre p'.1 p'.2) (0, x) :=
    fun x hx => (hDen_pre x hx).1
  have hd_pre0 : ∀ x ∈ ball (0 : MPt) r_pt_n, d_pre 0 x = 1 :=
    s6_eqOn_ball_of_eventuallyEq hrpt_n
      (fun x hx => AnalyticAt.comp (g := fun p' : ℂ × MPt => d_pre p'.1 p'.2) (f := fun y => ((0 : ℂ), y))
        (hd_pre_ana x hx) (analyticAt_const.prod analyticAt_id))
      (fun _ _ => analyticAt_const)
      (by
        filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hrpt_n), hRes_den] with x hx hres
        have h1 := congrArg (residue (N + 1)) (hDen_pre x hx).2.2
        rw [C_6_jet_trunc_residue] at h1
        exact h1.symm.trans hres)
  have hQuad_ana : ∀ x : MPt, AnalyticAt ℂ (fun y : MPt => c_corr * metricPair FixedTangent.metric y y) x := fun x => by
    have e : (fun y : MPt => c_corr * metricPair FixedTangent.metric y y) =
        fun y => c_corr * ∑ p' : Index, ∑ q' : Index, FixedTangent.metric p' q' * y p' * y q' := funext fun y => by
      simp only [metricPair, dotProduct, Matrix.mulVec]; congr 1
      refine Finset.sum_congr rfl fun p' _ => ?_; rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun q' _ => by ring
    rw [e]
    exact analyticAt_const.fun_mul (Finset.analyticAt_fun_sum Finset.univ fun p' _ =>
      Finset.analyticAt_fun_sum Finset.univ fun q' _ =>
        (analyticAt_const.fun_mul ((ContinuousLinearMap.proj (R := ℂ) p' : MPt →L[ℂ] ℂ).analyticAt x)).fun_mul
          ((ContinuousLinearMap.proj (R := ℂ) q' : MPt →L[ℂ] ℂ).analyticAt x))
  have hd_next_ana : ∀ x ∈ ball (0 : MPt) r_pt_n, AnalyticAt ℂ (fun p' : ℂ × MPt => d_next p'.1 p'.2) (0, x) := by
    intro x hx
    have hp1 : AnalyticAt ℂ (fun p' : ℂ × MPt => p'.1 ^ (N + 1)) (0, x) := analyticAt_fst.pow (N + 1)
    have hq2 : AnalyticAt ℂ (fun p' : ℂ × MPt => c_corr * metricPair FixedTangent.metric p'.2 p'.2) (0, x) :=
      AnalyticAt.comp (g := fun y : MPt => c_corr * metricPair FixedTangent.metric y y)
        (f := Prod.snd) (hQuad_ana x) analyticAt_snd
    exact (hd_pre_ana x hx).fun_add (hp1.fun_mul hq2)
  have hd_next0 : ∀ x ∈ ball (0 : MPt) r_pt_n, d_next 0 x = 1 := fun x hx => by
    dsimp only [d_next]; rw [zero_pow (Nat.succ_ne_zero N), zero_mul, add_zero]; exact hd_pre0 x hx
  -- Regularity of `A_t` and `A_n` on `ball 0 r_pt_n` via `ft13_eikonal_linearize` + `hT_can` / `ft14_auxMetric_zero_eq_flat`
  have hEik_lin := ft13_eikonal_linearize trial next hrpt_n hrdir
    (fun i k => (hGraph_t.2.2.2.2.2.2.1 i k).mono
      (Set.prod_mono (ball_subset_ball hrpt_nt) (ball_subset_ball (min_le_left _ _))))
    (fun i k => (hGraph_n.2.2.2.2.2.2.1 i k).mono
      (Set.prod_mono Subset.rfl (ball_subset_ball (min_le_right _ _))))
    (fun x hx q => hGraph_t.2.2.2.2.2.2.2.1 (false, false) x (ball_subset_ball hrpt_nt hx) q)
    (fun x hx q => hGraph_n.2.2.2.2.2.2.2.1 (false, false) x hx q)
    (fun x hx q hq => (hRestr_n x hx (false, false) q (ball_subset_ball (min_le_right _ _) hq)).trans
      (hRestr_t x (ball_subset_ball hrpt_nt hx) (false, false) q (ball_subset_ball (min_le_left _ _) hq)).symm)
    (fun y hy q hq => hGraph_t.2.2.2.2.2.2.2.2.1 (false, false) y (ball_subset_ball hrpt_nt hy) q
      (ball_subset_ball (min_le_left _ _) hq))
    (fun y hy q hq => hGraph_n.2.2.2.2.2.2.2.2.1 (false, false) y hy q
      (ball_subset_ball (min_le_right _ _) hq))
  have hAt_ana : ∀ x ∈ ball (0 : MPt) r_pt_n, ∀ a₁ b₁ : Index,
      AnalyticAt ℂ (fun p' : ℂ × MPt => A_t p'.1 p'.2 a₁ b₁) (0, x) := fun x hx a₁ b₁ => by
    have h := hT_can.2.2.2.2.2.2.2.2.2.2.1.2.2.1 x (by rw [hT_can.1]; exact ball_subset_ball hrpt_nt hx) a₁ b₁
    rwa [hT_can.2.2.2.2.2.1] at h
  have hAt0 : ∀ x ∈ ball (0 : MPt) r_pt_n, A_t 0 x = FixedTangent.metric := fun x hx => by
    have h := ft14_auxMetric_zero_eq_flat { trial with density := fun y => jetCoeffLift N (C.density y) }
      (ft4LiftedDensity C) ft14LightConstBundle T hGraph_t hT_can (ball_subset_ball hrpt_nt hx)
    rwa [hT_can.2.2.2.2.2.1] at h
  have hAn_ana : ∀ x ∈ ball (0 : MPt) r_pt_n, ∀ a₁ b₁ : Index,
      AnalyticAt ℂ (fun p' : ℂ × MPt => A_n p'.1 p'.2 a₁ b₁) (0, x) := by
    intro x hx a₁ b₁
    -- `A_n` is analytic because `ft13_eikonal_linearize` proved `A_n` analytic via `cc_trialMetric_basic`, OR directly from `hGraph_n`!
    -- Even simpler: compute `A_n` analyticity from `hAt_ana` + `next.graph` analyticity via `AnalyticMatrixInverse`!
    have hGn_ana : ∀ l, AnalyticOnNhd ℂ
        (fun p' : MPt × K5Dir => jetCoeff (N + 1) (next.graph (false, false) p'.1 p'.2) l)
        (ball (0 : MPt) r_pt_n ×ˢ ball (0 : K5Dir) r_dir_n) := fun l =>
      C_holo_osgood (MPt × K5Dir) _ _ (isOpen_ball.prod isOpen_ball) (hGraph_n.2.2.2.2.2.2.1 (false, false) l)
    have hgrid : ∀ j : Fin 9, (![(nineDirectionGrid (K := ℂ) j).1,
        (nineDirectionGrid (K := ℂ) j).2] : K5Dir) ∈ ball (0 : K5Dir) r_dir_n := fun j => by
      rw [mem_ball_zero_iff]
      refine (pi_norm_lt_iff (zero_lt_one.trans hrdir_n)).2 fun m => ?_
      fin_cases j <;> fin_cases m <;> simp [nineDirectionGrid, zero_lt_one.trans hrdir_n, hrdir_n]
    have hfn_A : ∀ j : Fin 9, AnalyticAt ℂ (fun p' : ℂ × MPt =>
        ft4GraphLift next.graph p'.1 (false, false) p'.2
          ![(nineDirectionGrid (K := ℂ) j).1, (nineDirectionGrid (K := ℂ) j).2]) (0, x) := fun j => by
      have e : (fun p' : ℂ × MPt => ft4GraphLift next.graph p'.1 (false, false) p'.2
            ![(nineDirectionGrid (K := ℂ) j).1, (nineDirectionGrid (K := ℂ) j).2]) =
          fun p' => ∑ l ∈ Finset.range (N + 2),
            jetCoeff (N + 1) (next.graph (false, false) p'.2
              ![(nineDirectionGrid (K := ℂ) j).1, (nineDirectionGrid (K := ℂ) j).2]) l * p'.1 ^ l :=
        funext fun p' => by
          refine Polynomial.eval_eq_sum_range' (p := coefficientPolynomial (N + 1) _) (n := N + 2)
            (Nat.lt_add_one_iff.mpr ?_) p'.1
          rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
          exact fun k hk => (C_5_jet_coeff_basic (N + 1)).2.2.1 _ k hk
      rw [e]
      refine Finset.analyticAt_fun_sum _ fun l _ => ?_
      have hc : AnalyticAt ℂ (fun p' : ℂ × MPt => jetCoeff (N + 1) (next.graph (false, false) p'.2
          ![(nineDirectionGrid (K := ℂ) j).1, (nineDirectionGrid (K := ℂ) j).2]) l) (0, x) :=
        AnalyticAt.comp (g := fun q' : MPt × K5Dir => jetCoeff (N + 1) (next.graph (false, false) q'.1 q'.2) l)
          (f := fun p' : ℂ × MPt => (p'.2, ![(nineDirectionGrid (K := ℂ) j).1, (nineDirectionGrid (K := ℂ) j).2]))
          (hGn_ana l (x, _) ⟨hx, hgrid j⟩) (analyticAt_snd.prod analyticAt_const)
      have hp : AnalyticAt ℂ (fun p' : ℂ × MPt => p'.1 ^ l) (0, x) := analyticAt_fst.pow l
      exact hc.fun_mul hp
    have hcov_A : ∀ j : Fin 9, ∀ c : Index, AnalyticAt ℂ (fun p' : ℂ × MPt =>
        nineGraphCovectors (ft4GraphLift next.graph p'.1 (false, false)) p'.2 j c) (0, x) := fun j c => by
      have hcp := s6_joint_coordPartial_analyticAt (hfn_A j) c
      refine hcp.congr ?_
      exact (hfn_A j).eventually_analyticAt.mono fun p' hp' => by
        dsimp only
        have hpair : DifferentiableAt ℂ (fun y : MPt => (p'.1, y)) p'.2 :=
          (differentiableAt_const p'.1).prodMk differentiableAt_id
        exact s6_coordPartial_eq_fderiv (hp'.differentiableAt.comp p'.2 hpair) c
    have hsys_A : ∀ r s : Fin 10, AnalyticAt ℂ (fun p' : ℂ × MPt =>
        trialNineDirectionSystem (fun e => ft4GraphLift next.graph e (false, false)) p' r s) (0, x) := by
      have hsp : ∀ j : Fin 9, ∀ m : Fin 4, AnalyticAt ℂ (fun p' : ℂ × MPt =>
          nineSpinEntries (nineGraphCovectors (ft4GraphLift next.graph p'.1 (false, false)) p'.2 j) m) (0, x) :=
        fun j m => by fin_cases m <;> exact hcov_A j _
      have hq : ∀ j : Fin 9, ∀ s : Fin 10, AnalyticAt ℂ (fun p' : ℂ × MPt =>
          nineQuadRow (nineSpinEntries (nineGraphCovectors (ft4GraphLift next.graph p'.1 (false, false)) p'.2 j)) s) (0, x) := by
        intro j s; fin_cases s
        · exact (hsp j 0).fun_mul (hsp j 0)
        · exact (analyticAt_const.fun_mul (hsp j 0)).fun_mul (hsp j 1)
        · exact (analyticAt_const.fun_mul (hsp j 0)).fun_mul (hsp j 2)
        · exact (analyticAt_const.fun_mul (hsp j 0)).fun_mul (hsp j 3)
        · exact (hsp j 1).fun_mul (hsp j 1)
        · exact (analyticAt_const.fun_mul (hsp j 1)).fun_mul (hsp j 2)
        · exact (analyticAt_const.fun_mul (hsp j 1)).fun_mul (hsp j 3)
        · exact (hsp j 2).fun_mul (hsp j 2)
        · exact (analyticAt_const.fun_mul (hsp j 2)).fun_mul (hsp j 3)
        · exact (hsp j 3).fun_mul (hsp j 3)
      intro r s; fin_cases r
      · exact hq 0 s
      · exact hq 1 s
      · exact hq 2 s
      · exact hq 3 s
      · exact hq 4 s
      · exact hq 5 s
      · exact hq 6 s
      · exact hq 7 s
      · exact hq 8 s
      · exact analyticAt_const
    -- At `ε = 0`, `next.graph 0 = ft2FlatScalar = trial.graph 0`, so `trialNineDirectionSystem` at `(0, x)` matches `trial`!
    have hsys0_eq : trialNineDirectionSystem (fun e => ft4GraphLift next.graph e (false, false)) (0, x) =
        trialNineDirectionSystem (fun e => ft4GraphLift trial.graph e (false, false)) (0, x) := by
      unfold trialNineDirectionSystem; congr 1; funext j; congr 1; funext c
      change fderiv ℂ (fun y => ft4GraphLift next.graph 0 (false, false) y _) x (Pi.single c 1) =
        fderiv ℂ (fun y => ft4GraphLift trial.graph 0 (false, false) y _) x (Pi.single c 1)
      have hev : (fun y => ft4GraphLift next.graph 0 (false, false) y
            ![(nineDirectionGrid (K := ℂ) j).1, (nineDirectionGrid (K := ℂ) j).2]) =ᶠ[𝓝 x]
          fun y => ft4GraphLift trial.graph 0 (false, false) y
            ![(nineDirectionGrid (K := ℂ) j).1, (nineDirectionGrid (K := ℂ) j).2] :=
        Filter.eventually_of_mem (isOpen_ball.mem_nhds hx) fun y hy => by
          change jetLift (N + 1) (next.graph (false, false) y _) 0 =
            jetLift (N + 1) (trial.graph (false, false) y _) 0
          rw [ft14j_jetLift_zero, ft14j_jetLift_zero, hGraph_n.2.2.2.2.2.2.2.1 (false, false) y hy,
            hGraph_t.2.2.2.2.2.2.2.1 (false, false) y (ball_subset_ball hrpt_nt hy)]
      rw [hev.fderiv_eq (𝕜 := ℂ)]
    have hdet_sys0 : (trialNineDirectionSystem (fun e => ft4GraphLift next.graph e (false, false)) (0, x)).det ≠ 0 := by
      -- Prove via `ft13_sym_tf_zero_of_null_quad` or `A_t 0 x = FixedTangent.metric`!
      rw [hsys0_eq]
      intro h0
      have hcoef0 : trialNineDirectionCoefficients (fun e => ft4GraphLift trial.graph e (false, false)) (0, x) = 0 := by
        unfold trialNineDirectionCoefficients
        rw [Matrix.inv_def, h0, Ring.inverse_zero, zero_smul, Matrix.zero_mulVec]
      have hA0_zero : A_t 0 x = 0 := by
        show (trialUnpack (trialNineDirectionCoefficients (fun e => ft4GraphLift trial.graph e (false, false)) (0, x)))⁻¹ = 0
        rw [hcoef0]
        have hu0 : trialUnpack (0 : Fin 10 → ℂ) = 0 := by
          ext ⟨p1, p2⟩ ⟨q1, q2⟩; fin_cases p1 <;> fin_cases p2 <;> fin_cases q1 <;> fin_cases q2 <;> rfl
        rw [hu0, Matrix.inv_def, Matrix.det_zero, Ring.inverse_zero, zero_smul]
      rw [hAt0 x hx] at hA0_zero
      exact s6_eta_det (by rw [hA0_zero, Matrix.det_zero])
    have hcoef_A : ∀ m : Fin 10, AnalyticAt ℂ (fun p' : ℂ × MPt =>
        trialNineDirectionCoefficients (fun e => ft4GraphLift next.graph e (false, false)) p' m) (0, x) := fun m =>
      Finset.analyticAt_fun_sum Finset.univ fun s _ =>
        (AnalyticMatrixInverse.analyticAt_inverse_component
          (fun p' : ℂ × MPt => trialNineDirectionSystem (fun e => ft4GraphLift next.graph e (false, false)) p')
          hsys_A hdet_sys0 m s).fun_mul analyticAt_const
    have hunp_A : ∀ c d : Index, AnalyticAt ℂ (fun p' : ℂ × MPt =>
        trialUnpack (trialNineDirectionCoefficients (fun e => ft4GraphLift next.graph e (false, false)) p') c d) (0, x) := by
      intro ⟨c1, c2⟩ ⟨d1, d2⟩
      fin_cases c1 <;> fin_cases c2 <;> fin_cases d1 <;> fin_cases d2 <;> exact hcoef_A _
    have hdet_unp0 : (trialUnpack (trialNineDirectionCoefficients (fun e => ft4GraphLift next.graph e (false, false)) (0, x))).det ≠ 0 := by
      have heq_u : trialUnpack (trialNineDirectionCoefficients (fun e => ft4GraphLift next.graph e (false, false)) (0, x)) =
          trialUnpack (trialNineDirectionCoefficients (fun e => ft4GraphLift trial.graph e (false, false)) (0, x)) := by
        unfold trialNineDirectionCoefficients; rw [hsys0_eq]
      rw [heq_u]
      intro h0
      have hA0_z : A_t 0 x = 0 := by
        show (trialUnpack (trialNineDirectionCoefficients (fun e => ft4GraphLift trial.graph e (false, false)) (0, x)))⁻¹ = 0
        rw [Matrix.inv_def, h0, Ring.inverse_zero, zero_smul]
      rw [hAt0 x hx] at hA0_z
      exact s6_eta_det (by rw [hA0_z, Matrix.det_zero])
    exact AnalyticMatrixInverse.analyticAt_inverse_component
      (fun p' : ℂ × MPt => trialUnpack (trialNineDirectionCoefficients (fun e => ft4GraphLift next.graph e (false, false)) p'))
      hunp_A hdet_unp0 a₁ b₁
  have hAn0 : ∀ x ∈ ball (0 : MPt) r_pt_n, A_n 0 x = FixedTangent.metric := fun x hx => by
    rw [← hAt0 x hx]; ext a₁ b₁
    have hr := congrArg (residue N) (hEik_lin.1 x hx a₁ b₁)
    rw [C_6_jet_trunc_residue, map_zero] at hr
    exact sub_eq_zero.1 hr
  have hg_pre_ana : ∀ x ∈ ball (0 : MPt) r_pt_n, ∀ a₁ b₁ : Index,
      AnalyticAt ℂ (fun p' : ℂ × MPt => g_pre p'.1 p'.2 a₁ b₁) (0, x) := fun x hx a₁ b₁ => by
    have hsq : AnalyticAt ℂ (fun p' : ℂ × MPt => d_pre p'.1 p'.2 ^ 2) (0, x) := (hd_pre_ana x hx).pow 2
    exact (hsq.fun_inv (by rw [hd_pre0 x hx]; norm_num)).fun_mul (hAn_ana x hx a₁ b₁)
  have hg_next_ana : ∀ x ∈ ball (0 : MPt) r_pt_n, ∀ a₁ b₁ : Index,
      AnalyticAt ℂ (fun p' : ℂ × MPt => g_next p'.1 p'.2 a₁ b₁) (0, x) := fun x hx a₁ b₁ => by
    have hsq : AnalyticAt ℂ (fun p' : ℂ × MPt => d_next p'.1 p'.2 ^ 2) (0, x) := (hd_next_ana x hx).pow 2
    exact (hsq.fun_inv (by rw [hd_next0 x hx]; norm_num)).fun_mul (hAn_ana x hx a₁ b₁)
  have hg_next0 : ∀ x ∈ ball (0 : MPt) r_pt_n, g_next 0 x = FixedTangent.metric := fun x hx => by
    ext a₁ b₁; change (d_next 0 x ^ 2)⁻¹ * A_n 0 x a₁ b₁ = FixedTangent.metric a₁ b₁
    rw [hd_next0 x hx, hAn0 x hx]; simp
  have hg_pre0 : ∀ x ∈ ball (0 : MPt) r_pt_n, g_pre 0 x = FixedTangent.metric := fun x hx => by
    ext a₁ b₁; change (d_pre 0 x ^ 2)⁻¹ * A_n 0 x a₁ b₁ = FixedTangent.metric a₁ b₁
    rw [hd_pre0 x hx, hAn0 x hx]; simp
  -- 2. Order-`N` equality `g_pre ≡ R.lift.rawMetric` and `g_next ≡ R.lift.rawMetric` on `𝓝 (0 : MPt)`
  have hg_pre_eq_R : ∀ᶠ x in 𝓝 (0 : MPt), ∀ a₁ b₁ : Index,
      jetTrunc N (fun ε => g_pre ε x a₁ b₁) = jetTrunc N (fun ε => R.lift.rawMetric ε x a₁ b₁) := by
    have hIncR := hInv.1.1.1.2.2.1
    have hAnaR := hInv.2.2.2.2.2.1
    have hRawAnaR := hInv.1.1.1.2.2.2.1
    have hSymR := hInv.2.2.2.2.2.2.1
    have hdirR : 1 < R.directionRadius := hInv.1.1.1.2.1
    have hptR : 0 < R.pointRadius := hrpt_n.trans_le hrpt_nR
    -- Slice symmetry of `R.lift.rawMetric` near `(0, 0)`
    obtain ⟨δs, hδs, hball_s⟩ := Metric.mem_nhds_iff.1 hSymR
    have hSymX : ∀ᶠ x in 𝓝 (0 : MPt), ∀ᶠ ε in 𝓝 (0 : ℂ), ∀ a₁ b₁, R.lift.rawMetric ε x a₁ b₁ = R.lift.rawMetric ε x b₁ a₁ :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds (mem_ball_self hδs)) fun x hx =>
        Filter.eventually_of_mem (isOpen_ball.mem_nhds (mem_ball_self hδs)) fun ε hε =>
          hball_s (show (ε, x) ∈ ball ((0 : ℂ), (0 : MPt)) δs by rw [← ball_prod_same]; exact ⟨hε, hx⟩)
    have hgridR : ∀ j : Fin 9, ‖(![(nineDirectionGrid (K := ℂ) j).1,
        (nineDirectionGrid (K := ℂ) j).2] : K5Dir)‖ < R.directionRadius := fun j => by
      refine (pi_norm_lt_iff (zero_lt_one.trans hdirR)).2 fun m => ?_
      fin_cases j <;> fin_cases m <;> simp [nineDirectionGrid, zero_lt_one.trans hdirR, hdirR]
    have hgridN : ∀ j : Fin 9, (![(nineDirectionGrid (K := ℂ) j).1,
        (nineDirectionGrid (K := ℂ) j).2] : K5Dir) ∈ ball (0 : K5Dir) r_dir_n := fun j => by
      rw [mem_ball_zero_iff]
      refine (pi_norm_lt_iff (zero_lt_one.trans hrdir_n)).2 fun m => ?_
      fin_cases j <;> fin_cases m <;> simp [nineDirectionGrid, zero_lt_one.trans hrdir_n, hrdir_n]
    have hGn_ana : ∀ l, AnalyticOnNhd ℂ
        (fun p' : MPt × K5Dir => jetCoeff (N + 1) (next.graph (false, false) p'.1 p'.2) l)
        (ball (0 : MPt) r_pt_n ×ˢ ball (0 : K5Dir) r_dir_n) := fun l =>
      C_holo_osgood (MPt × K5Dir) _ _ (isOpen_ball.prod isOpen_ball) (hGraph_n.2.2.2.2.2.2.1 (false, false) l)
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hrpt_n), hSymX] with x hx hsymx
    have hxR : x ∈ ball (0 : MPt) R.pointRadius := ball_subset_ball hrpt_nR hx
    -- Show `A_n ε x` and `R.lift.auxMetric ε x` have identical `jetTrunc N` via `s6_auxInv_eq_of_nine_null`!
    have hAn_e : ∀ a₁ b₁, AnalyticAt ℂ (fun ε => A_n ε x a₁ b₁) 0 := fun a₁ b₁ =>
      AnalyticAt.comp (g := fun p' : ℂ × MPt => A_n p'.1 p'.2 a₁ b₁) (f := fun ε => (ε, x))
        (hAn_ana x hx a₁ b₁) (analyticAt_id.prod analyticAt_const)
    have hAR_e : ∀ a₁ b₁, AnalyticAt ℂ (fun ε => R.lift.auxMetric ε x a₁ b₁) 0 := fun a₁ b₁ =>
      AnalyticAt.comp (g := fun p' : ℂ × MPt => R.lift.auxMetric p'.1 p'.2 a₁ b₁) (f := fun ε => (ε, x))
        (hAnaR.2.2.1 x hxR a₁ b₁) (analyticAt_id.prod analyticAt_const)
    have hAn_det : (A_n 0 x).det ≠ 0 := by rw [hAn0 x hx]; exact s6_eta_det
    have hAR_det : (R.lift.auxMetric 0 x).det ≠ 0 := (hIncR.2.1 x hxR).1
    have hAnI_e : ∀ a₁ b₁, AnalyticAt ℂ (fun ε => (A_n ε x)⁻¹ a₁ b₁) 0 := fun a₁ b₁ =>
      AnalyticMatrixInverse.analyticAt_inverse_component (fun ε => A_n ε x) hAn_e hAn_det a₁ b₁
    have hARI_e : ∀ a₁ b₁, AnalyticAt ℂ (fun ε => (R.lift.auxMetric ε x)⁻¹ a₁ b₁) 0 := fun a₁ b₁ =>
      AnalyticMatrixInverse.analyticAt_inverse_component (fun ε => R.lift.auxMetric ε x) hAR_e hAR_det a₁ b₁
    -- Symmetry of `A_n⁻¹` and `R.lift.auxMetric⁻¹` mod `ε^{N+1}`
    have hAnI_sym : ∀ a₁ b₁, jetTrunc N (fun ε => (A_n ε x)⁻¹ a₁ b₁) = jetTrunc N (fun ε => (A_n ε x)⁻¹ b₁ a₁) := by
      have hsym_e : ∀ ε a₁ b₁, (A_n ε x)⁻¹ a₁ b₁ = (A_n ε x)⁻¹ b₁ a₁ := fun ε a₁ b₁ => by
        have ht : (A_n ε x)ᵀ = A_n ε x := by ext p q; exact ft14_trialMetricOfGraph_symm _ ε x q p
        have hti : ((A_n ε x)⁻¹)ᵀ = (A_n ε x)⁻¹ := by rw [Matrix.transpose_nonsing_inv, ht]
        exact congrFun (congrFun hti b₁) a₁
      intro a₁ b₁; exact ft14j_jetTrunc_congr N (Filter.Eventually.of_forall fun ε => hsym_e ε a₁ b₁)
    have hARI_sym : ∀ a₁ b₁, jetTrunc N (fun ε => (R.lift.auxMetric ε x)⁻¹ a₁ b₁) =
        jetTrunc N (fun ε => (R.lift.auxMetric ε x)⁻¹ b₁ a₁) := by
      have hAR_sym : ∀ a₁ b₁, jetTrunc N (fun ε => R.lift.auxMetric ε x a₁ b₁) =
          jetTrunc N (fun ε => R.lift.auxMetric ε x b₁ a₁) := fun a₁ b₁ => by
        rw [(hIncR.2.2.2.1 x hxR).2 a₁ b₁, (hIncR.2.2.2.1 x hxR).2 b₁ a₁]
        exact ft14j_jetTrunc_congr N (hsymx.mono fun ε hε => by dsimp only; rw [hε a₁ b₁])
      let jA : Matrix Index Index (JetAlgebra N) := Matrix.of fun a₁ b₁ => jetTrunc N (fun ε => R.lift.auxMetric ε x a₁ b₁)
      let jAi : Matrix Index Index (JetAlgebra N) := Matrix.of fun a₁ b₁ => jetTrunc N (fun ε => (R.lift.auxMetric ε x)⁻¹ a₁ b₁)
      have hAt : jAᵀ = jA := by ext a₁ b₁; exact hAR_sym b₁ a₁
      have h1 : jA * jAi = 1 := (s6_jetTrunc_mat_inv_mul N (fun ε => R.lift.auxMetric ε x) hAR_e hAR_det).1
      have h3 : jAiᵀ * jA = 1 := by
        have ht := congrArg Matrix.transpose h1
        rw [Matrix.transpose_mul, Matrix.transpose_one, hAt] at ht; exact ht
      have hsym : jAiᵀ = jAi := by
        calc jAiᵀ = jAiᵀ * 1 := (Matrix.mul_one _).symm
          _ = jAiᵀ * (jA * jAi) := by rw [h1]
          _ = (jAiᵀ * jA) * jAi := (Matrix.mul_assoc _ _ _).symm
          _ = 1 * jAi := by rw [h3]
          _ = jAi := Matrix.one_mul _
      intro a₁ b₁; exact congrFun (congrFun hsym b₁) a₁
    -- Both 9-direction covectors agree mod `ε^{N+1}`
    let αn : Fin 9 → ℂ → Index → ℂ := fun j ε c =>
      nineGraphCovectors (ft4GraphLift next.graph ε (false, false)) x j c
    let αR : Fin 9 → ℂ → Index → ℂ := fun j ε c =>
      nineGraphCovectors (R.lift.graph ε (false, false)) x j c
    have hfn_joint : ∀ j : Fin 9, AnalyticAt ℂ (fun p' : ℂ × MPt =>
        ft4GraphLift next.graph p'.1 (false, false) p'.2
          ![(nineDirectionGrid (K := ℂ) j).1, (nineDirectionGrid (K := ℂ) j).2]) (0, x) := fun j => by
      have e : (fun p' : ℂ × MPt => ft4GraphLift next.graph p'.1 (false, false) p'.2
            ![(nineDirectionGrid (K := ℂ) j).1, (nineDirectionGrid (K := ℂ) j).2]) =
          fun p' => ∑ l ∈ Finset.range (N + 2),
            jetCoeff (N + 1) (next.graph (false, false) p'.2
              ![(nineDirectionGrid (K := ℂ) j).1, (nineDirectionGrid (K := ℂ) j).2]) l * p'.1 ^ l :=
        funext fun p' => by
          refine Polynomial.eval_eq_sum_range' (p := coefficientPolynomial (N + 1) _) (n := N + 2)
            (Nat.lt_add_one_iff.mpr ?_) p'.1
          rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
          exact fun k hk => (C_5_jet_coeff_basic (N + 1)).2.2.1 _ k hk
      rw [e]
      refine Finset.analyticAt_fun_sum _ fun l _ => ?_
      have hc : AnalyticAt ℂ (fun p' : ℂ × MPt => jetCoeff (N + 1) (next.graph (false, false) p'.2
          ![(nineDirectionGrid (K := ℂ) j).1, (nineDirectionGrid (K := ℂ) j).2]) l) (0, x) :=
        AnalyticAt.comp (g := fun q' : MPt × K5Dir => jetCoeff (N + 1) (next.graph (false, false) q'.1 q'.2) l)
          (f := fun p' : ℂ × MPt => (p'.2, ![(nineDirectionGrid (K := ℂ) j).1, (nineDirectionGrid (K := ℂ) j).2]))
          (hGn_ana l (x, _) ⟨hx, hgridN j⟩) (analyticAt_snd.prod analyticAt_const)
      have hp : AnalyticAt ℂ (fun p' : ℂ × MPt => p'.1 ^ l) (0, x) := analyticAt_fst.pow l
      exact hc.fun_mul hp
    have hfR_joint : ∀ j : Fin 9, AnalyticAt ℂ (fun p' : ℂ × MPt =>
        R.lift.graph p'.1 (false, false) p'.2
          ![(nineDirectionGrid (K := ℂ) j).1, (nineDirectionGrid (K := ℂ) j).2]) (0, x) := fun j =>
      AnalyticAt.comp (g := fun v : ℂ × MPt × K5Dir => R.lift.graph v.1 (false, false) v.2.1 v.2.2)
        (f := fun p' : ℂ × MPt => (p'.1, p'.2, ![(nineDirectionGrid (K := ℂ) j).1, (nineDirectionGrid (K := ℂ) j).2]))
        (hAnaR.1 (false, false) x hxR _ (hgridR j))
        (analyticAt_fst.prod (analyticAt_snd.prod analyticAt_const))
    have hαn_A : ∀ j c, AnalyticAt ℂ (fun ε => αn j ε c) 0 := fun j c =>
      AnalyticAt.comp (g := fun p' : ℂ × MPt => coordPartial c (fun y => ft4GraphLift next.graph p'.1 (false, false) y
          ![(nineDirectionGrid (K := ℂ) j).1, (nineDirectionGrid (K := ℂ) j).2]) p'.2)
        (f := fun ε => (ε, x)) (s6_joint_coordPartial_analyticAt (hfn_joint j) c) (analyticAt_id.prod analyticAt_const)
      |>.congr (((continuousAt_id.prodMk (continuousAt_const : ContinuousAt (fun _ : ℂ => x) 0)).eventually
        (hfn_joint j).eventually_analyticAt).mono fun ε hε => by
        dsimp only
        have hpair : DifferentiableAt ℂ (fun y : MPt => (ε, y)) x :=
          (differentiableAt_const ε).prodMk differentiableAt_id
        exact s6_coordPartial_eq_fderiv (hε.differentiableAt.comp x hpair) c)
    have hαR_A : ∀ j c, AnalyticAt ℂ (fun ε => αR j ε c) 0 := fun j c =>
      AnalyticAt.comp (g := fun p' : ℂ × MPt => coordPartial c (fun y => R.lift.graph p'.1 (false, false) y
          ![(nineDirectionGrid (K := ℂ) j).1, (nineDirectionGrid (K := ℂ) j).2]) p'.2)
        (f := fun ε => (ε, x)) (s6_joint_coordPartial_analyticAt (hfR_joint j) c) (analyticAt_id.prod analyticAt_const)
      |>.congr (((continuousAt_id.prodMk (continuousAt_const : ContinuousAt (fun _ : ℂ => x) 0)).eventually
        (hfR_joint j).eventually_analyticAt).mono fun ε hε => by
        dsimp only
        have hpair : DifferentiableAt ℂ (fun y : MPt => (ε, y)) x :=
          (differentiableAt_const ε).prodMk differentiableAt_id
        exact s6_coordPartial_eq_fderiv (hε.differentiableAt.comp x hpair) c)
    have hα_eq : ∀ j c, jetTrunc N (fun ε => αn j ε c) = jetTrunc N (fun ε => αR j ε c) := fun j c => by
      have h0 := (ft14j_jetTrunc_fderiv_zero N
        (fun p' : ℂ × MPt => ft4GraphLift next.graph p'.1 (false, false) p'.2
          ![(nineDirectionGrid (K := ℂ) j).1, (nineDirectionGrid (K := ℂ) j).2] -
          R.lift.graph p'.1 (false, false) p'.2
          ![(nineDirectionGrid (K := ℂ) j).1, (nineDirectionGrid (K := ℂ) j).2])
        x ((hfn_joint j).fun_sub (hfR_joint j))
        (by
          filter_upwards [isOpen_ball.mem_nhds hx, (continuousAt_const.prodMk continuousAt_id).eventually
            ((hfn_joint j).eventually_analyticAt.and (hfR_joint j).eventually_analyticAt)] with y hy hAy
          have h1 : jetTrunc N (fun ε => ft4GraphLift next.graph ε (false, false) y
              ![(nineDirectionGrid (K := ℂ) j).1, (nineDirectionGrid (K := ℂ) j).2]) =
              C.graph (false, false) y
                ![(nineDirectionGrid (K := ℂ) j).1, (nineDirectionGrid (K := ℂ) j).2] := by
            have hl := congrArg (restriction N) (C_6_jet_trunc_lift (N + 1)
              (next.graph (false, false) y ![(nineDirectionGrid (K := ℂ) j).1, (nineDirectionGrid (K := ℂ) j).2]))
            rw [C_6_jet_trunc_truncate N (N + 1) (Nat.le_succ N),
              hRestr_n y hy (false, false) ![(nineDirectionGrid (K := ℂ) j).1, (nineDirectionGrid (K := ℂ) j).2]
                (hgridN j)] at hl
            exact hl
          have h2 : C.graph (false, false) y
              ![(nineDirectionGrid (K := ℂ) j).1, (nineDirectionGrid (K := ℂ) j).2] =
              jetTrunc N (fun ε => R.lift.graph ε (false, false) y
                ![(nineDirectionGrid (K := ℂ) j).1, (nineDirectionGrid (K := ℂ) j).2]) :=
            hIncR.1 (false, false) y (ball_subset_ball hrpt_nR hy) _ (hgridR j)
          have hA1y : AnalyticAt ℂ (fun ε => ft4GraphLift next.graph ε (false, false) y
              ![(nineDirectionGrid (K := ℂ) j).1, (nineDirectionGrid (K := ℂ) j).2]) 0 :=
            AnalyticAt.comp (g := fun p' : ℂ × MPt => ft4GraphLift next.graph p'.1 (false, false) p'.2 _)
              (f := fun ε => (ε, y)) hAy.1 (analyticAt_id.prod analyticAt_const)
          have hA2y : AnalyticAt ℂ (fun ε => R.lift.graph ε (false, false) y
              ![(nineDirectionGrid (K := ℂ) j).1, (nineDirectionGrid (K := ℂ) j).2]) 0 :=
            AnalyticAt.comp (g := fun p' : ℂ × MPt => R.lift.graph p'.1 (false, false) p'.2 _)
              (f := fun ε => (ε, y)) hAy.2 (analyticAt_id.prod analyticAt_const)
          rw [ft14j_jetTrunc_sub N hA1y hA2y, h1, h2, sub_self])
        (Pi.single c 1)).self_of_nhds
      have hev : (fun ε => fderiv ℂ (fun p' : ℂ × MPt => ft4GraphLift next.graph p'.1 (false, false) p'.2
            ![(nineDirectionGrid (K := ℂ) j).1, (nineDirectionGrid (K := ℂ) j).2] -
            R.lift.graph p'.1 (false, false) p'.2
            ![(nineDirectionGrid (K := ℂ) j).1, (nineDirectionGrid (K := ℂ) j).2]) (ε, x) (0, Pi.single c 1)) =ᶠ[𝓝 (0 : ℂ)]
          fun ε => αn j ε c - αR j ε c := by
        filter_upwards [(continuousAt_id.prodMk (continuousAt_const : ContinuousAt (fun _ : ℂ => x) 0)).eventually
          ((hfn_joint j).eventually_analyticAt.and (hfR_joint j).eventually_analyticAt)] with ε hε
        have h1 : HasFDerivAt (fun y : MPt => ft4GraphLift next.graph ε (false, false) y
              ![(nineDirectionGrid (K := ℂ) j).1, (nineDirectionGrid (K := ℂ) j).2])
            (fderiv ℂ (fun p' : ℂ × MPt => ft4GraphLift next.graph p'.1 (false, false) p'.2
              ![(nineDirectionGrid (K := ℂ) j).1, (nineDirectionGrid (K := ℂ) j).2]) (ε, x) ∘L
              ContinuousLinearMap.prod 0 (ContinuousLinearMap.id ℂ MPt)) x :=
          hε.1.differentiableAt.hasFDerivAt.comp x ((hasFDerivAt_const (𝕜 := ℂ) ε x).prodMk (hasFDerivAt_id x))
        have h2 : HasFDerivAt (fun y : MPt => R.lift.graph ε (false, false) y
              ![(nineDirectionGrid (K := ℂ) j).1, (nineDirectionGrid (K := ℂ) j).2])
            (fderiv ℂ (fun p' : ℂ × MPt => R.lift.graph p'.1 (false, false) p'.2
              ![(nineDirectionGrid (K := ℂ) j).1, (nineDirectionGrid (K := ℂ) j).2]) (ε, x) ∘L
              ContinuousLinearMap.prod 0 (ContinuousLinearMap.id ℂ MPt)) x :=
          hε.2.differentiableAt.hasFDerivAt.comp x ((hasFDerivAt_const (𝕜 := ℂ) ε x).prodMk (hasFDerivAt_id x))
        have hsub : HasFDerivAt (fun y : MPt => ft4GraphLift next.graph ε (false, false) y
              ![(nineDirectionGrid (K := ℂ) j).1, (nineDirectionGrid (K := ℂ) j).2] -
              R.lift.graph ε (false, false) y
              ![(nineDirectionGrid (K := ℂ) j).1, (nineDirectionGrid (K := ℂ) j).2])
            (fderiv ℂ (fun p' : ℂ × MPt => ft4GraphLift next.graph p'.1 (false, false) p'.2
              ![(nineDirectionGrid (K := ℂ) j).1, (nineDirectionGrid (K := ℂ) j).2] -
              R.lift.graph p'.1 (false, false) p'.2
              ![(nineDirectionGrid (K := ℂ) j).1, (nineDirectionGrid (K := ℂ) j).2]) (ε, x) ∘L
              ContinuousLinearMap.prod 0 (ContinuousLinearMap.id ℂ MPt)) x :=
          (hε.1.fun_sub hε.2).differentiableAt.hasFDerivAt.comp x
            ((hasFDerivAt_const (𝕜 := ℂ) ε x).prodMk (hasFDerivAt_id x))
        have he1 : fderiv ℂ (fun p' : ℂ × MPt => ft4GraphLift next.graph p'.1 (false, false) p'.2
              ![(nineDirectionGrid (K := ℂ) j).1, (nineDirectionGrid (K := ℂ) j).2] -
            R.lift.graph p'.1 (false, false) p'.2
              ![(nineDirectionGrid (K := ℂ) j).1, (nineDirectionGrid (K := ℂ) j).2]) (ε, x) (0, Pi.single c 1) =
            fderiv ℂ (fun y => ft4GraphLift next.graph ε (false, false) y
              ![(nineDirectionGrid (K := ℂ) j).1, (nineDirectionGrid (K := ℂ) j).2] -
              R.lift.graph ε (false, false) y
              ![(nineDirectionGrid (K := ℂ) j).1, (nineDirectionGrid (K := ℂ) j).2]) x (Pi.single c 1) := by
          rw [hsub.fderiv]; rfl
        rw [he1, (h1.differentiableAt.hasFDerivAt.fun_sub h2.differentiableAt.hasFDerivAt).fderiv]; rfl
      rw [ft14j_jetTrunc_congr N hev, ft14j_jetTrunc_sub N (hαn_A j c) (hαR_A j c)] at h0
      exact sub_eq_zero.1 h0
    have hαn0 : ∀ j c, αn j 0 c = ft2FlatScalar (false, false) (Pi.single c 1)
        ![(nineDirectionGrid (K := ℂ) j).1, (nineDirectionGrid (K := ℂ) j).2] := fun j c => by
      have hev : (fun y => ft4GraphLift next.graph 0 (false, false) y
            ![(nineDirectionGrid (K := ℂ) j).1, (nineDirectionGrid (K := ℂ) j).2]) =ᶠ[𝓝 x]
          fun y => ft2FlatScalar (false, false) y
            ![(nineDirectionGrid (K := ℂ) j).1, (nineDirectionGrid (K := ℂ) j).2] :=
        Filter.eventually_of_mem (isOpen_ball.mem_nhds hx) fun y hy => by
          change jetLift (N + 1) (next.graph (false, false) y _) 0 = _
          rw [ft14j_jetLift_zero, hGraph_n.2.2.2.2.2.2.2.1 (false, false) y hy]
      have hclm : (fun y => ft2FlatScalar (false, false) y
            ![(nineDirectionGrid (K := ℂ) j).1, (nineDirectionGrid (K := ℂ) j).2]) =
          ⇑(ft2ScalarCLM (false, false) ![(nineDirectionGrid (K := ℂ) j).1, (nineDirectionGrid (K := ℂ) j).2]) :=
        funext fun y => by simp [ft2ScalarCLM, ft2FlatScalar]
      dsimp only [αn, nineGraphCovectors]
      rw [hev.fderiv_eq (𝕜 := ℂ), hclm, ContinuousLinearMap.fderiv]
      simp [ft2ScalarCLM, ft2FlatScalar]
    -- Trace of `(A_n ε x)⁻¹` equals `4` mod `ε^{N+1}`
    have htr_An : jetTrunc N (fun ε => ∑ a₁ : Index, ∑ b₁ : Index, FixedTangent.metric a₁ b₁ * (A_n ε x)⁻¹ a₁ b₁) =
        jetTrunc N (fun _ => (4 : ℂ)) := by
      have htr_ev : ∀ᶠ ε in 𝓝 (0 : ℂ),
          ∑ a₁ : Index, ∑ b₁ : Index, FixedTangent.metric a₁ b₁ * (A_n ε x)⁻¹ a₁ b₁ = 4 := by
        -- From `trialNineDirectionSystem` row 9 = `![0,0,0,2,0,-2,0,0,0,0]` and `trialNineDirectionCoefficients`!
        have hGn_a : ∀ l, AnalyticOnNhd ℂ
            (fun p' : MPt × K5Dir => jetCoeff (N + 1) (next.graph (false, false) p'.1 p'.2) l)
            (ball (0 : MPt) r_pt_n ×ˢ ball (0 : K5Dir) r_dir_n) := hGn_ana
        have hsys_e : ∀ r s : Fin 10, AnalyticAt ℂ (fun ε =>
            trialNineDirectionSystem (fun e => ft4GraphLift next.graph e (false, false)) (ε, x) r s) 0 := by
          have hsp : ∀ j : Fin 9, ∀ m : Fin 4, AnalyticAt ℂ (fun ε =>
              nineSpinEntries (nineGraphCovectors (ft4GraphLift next.graph ε (false, false)) x j) m) 0 :=
            fun j m => by fin_cases m <;> exact hαn_A j _
          have hq : ∀ j : Fin 9, ∀ s : Fin 10, AnalyticAt ℂ (fun ε =>
              nineQuadRow (nineSpinEntries (nineGraphCovectors (ft4GraphLift next.graph ε (false, false)) x j)) s) 0 := by
            intro j s; fin_cases s
            · exact (hsp j 0).fun_mul (hsp j 0)
            · exact (analyticAt_const.fun_mul (hsp j 0)).fun_mul (hsp j 1)
            · exact (analyticAt_const.fun_mul (hsp j 0)).fun_mul (hsp j 2)
            · exact (analyticAt_const.fun_mul (hsp j 0)).fun_mul (hsp j 3)
            · exact (hsp j 1).fun_mul (hsp j 1)
            · exact (analyticAt_const.fun_mul (hsp j 1)).fun_mul (hsp j 2)
            · exact (analyticAt_const.fun_mul (hsp j 1)).fun_mul (hsp j 3)
            · exact (hsp j 2).fun_mul (hsp j 2)
            · exact (analyticAt_const.fun_mul (hsp j 2)).fun_mul (hsp j 3)
            · exact (hsp j 3).fun_mul (hsp j 3)
          intro r s; fin_cases r
          · exact hq 0 s
          · exact hq 1 s
          · exact hq 2 s
          · exact hq 3 s
          · exact hq 4 s
          · exact hq 5 s
          · exact hq 6 s
          · exact hq 7 s
          · exact hq 8 s
          · exact analyticAt_const
        have hdet_sys0 : (trialNineDirectionSystem (fun e => ft4GraphLift next.graph e (false, false)) (0, x)).det ≠ 0 := by
          intro h0
          have hc0 : trialNineDirectionCoefficients (fun e => ft4GraphLift next.graph e (false, false)) (0, x) = 0 := by
            unfold trialNineDirectionCoefficients; rw [Matrix.inv_def, h0, Ring.inverse_zero, zero_smul, Matrix.zero_mulVec]
          have hA0z : A_n 0 x = 0 := by
            show (trialUnpack (trialNineDirectionCoefficients (fun e => ft4GraphLift next.graph e (false, false)) (0, x)))⁻¹ = 0
            rw [hc0]
            have hu0 : trialUnpack (0 : Fin 10 → ℂ) = 0 := by
              ext ⟨p1, p2⟩ ⟨q1, q2⟩; fin_cases p1 <;> fin_cases p2 <;> fin_cases q1 <;> fin_cases q2 <;> rfl
            rw [hu0, Matrix.inv_def, Matrix.det_zero, Ring.inverse_zero, zero_smul]
          rw [hAn0 x hx] at hA0z; exact s6_eta_det (by rw [hA0z, Matrix.det_zero])
        have hdet_unp0 : (trialUnpack (trialNineDirectionCoefficients (fun e => ft4GraphLift next.graph e (false, false)) (0, x))).det ≠ 0 := by
          intro h0
          have hA0z : A_n 0 x = 0 := by
            show (trialUnpack (trialNineDirectionCoefficients (fun e => ft4GraphLift next.graph e (false, false)) (0, x)))⁻¹ = 0
            rw [Matrix.inv_def, h0, Ring.inverse_zero, zero_smul]
          rw [hAn0 x hx] at hA0z; exact s6_eta_det (by rw [hA0z, Matrix.det_zero])
        have hc_e : ∀ m : Fin 10, AnalyticAt ℂ (fun ε => trialNineDirectionCoefficients (fun e => ft4GraphLift next.graph e (false, false)) (ε, x) m) 0 :=
          fun m => Finset.analyticAt_fun_sum Finset.univ fun s _ =>
            (AnalyticMatrixInverse.analyticAt_inverse_component
              (fun ε : ℂ => trialNineDirectionSystem (fun e => ft4GraphLift next.graph e (false, false)) (ε, x))
              hsys_e hdet_sys0 m s).fun_mul analyticAt_const
        have hu_e : ∀ a₁ b₁ : Index, AnalyticAt ℂ (fun ε => trialUnpack (trialNineDirectionCoefficients (fun e => ft4GraphLift next.graph e (false, false)) (ε, x)) a₁ b₁) 0 := by
          intro ⟨a1, a2⟩ ⟨b1, b2⟩; fin_cases a1 <;> fin_cases a2 <;> fin_cases b1 <;> fin_cases b2 <;> exact hc_e _
        have hds := (AnalyticMatrixInverse.analyticAt_det
          (fun ε : ℂ => trialNineDirectionSystem (fun e => ft4GraphLift next.graph e (false, false)) (ε, x))
          hsys_e).continuousAt.eventually_ne hdet_sys0
        have hdu := (AnalyticMatrixInverse.analyticAt_det
          (fun ε : ℂ => trialUnpack (trialNineDirectionCoefficients (fun e => ft4GraphLift next.graph e (false, false)) (ε, x)))
          hu_e).continuousAt.eventually_ne hdet_unp0
        filter_upwards [hds, hdu] with ε hdsε hduε
        have hinvA : (A_n ε x)⁻¹ = trialUnpack (trialNineDirectionCoefficients (fun e => ft4GraphLift next.graph e (false, false)) (ε, x)) :=
          Matrix.inv_eq_right_inv (Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hduε))
        rw [hinvA]
        have htr_u : ∀ u : Fin 10 → ℂ, (∑ a₁ : Index, ∑ b₁ : Index, FixedTangent.metric a₁ b₁ * trialUnpack u a₁ b₁) = 2 * u 3 - 2 * u 5 :=
          fun u => by simp [Fintype.sum_prod_type, Fin.sum_univ_two, FixedTangent.metric, epsilonLower, trialUnpack, trialMetricSpinIndex]; ring
        rw [htr_u]
        have hmul : (trialNineDirectionSystem (fun e => ft4GraphLift next.graph e (false, false)) (ε, x)).mulVec
            (trialNineDirectionCoefficients (fun e => ft4GraphLift next.graph e (false, false)) (ε, x)) = nineTraceRhs := by
          unfold trialNineDirectionCoefficients
          rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hdsε), Matrix.one_mulVec]
        have hr9 := congrFun hmul 9
        have hrow9 : trialNineDirectionSystem (fun e => ft4GraphLift next.graph e (false, false)) (ε, x) 9 =
            ![0, 0, 0, 2, 0, -2, 0, 0, 0, 0] := rfl
        change dotProduct (trialNineDirectionSystem (fun e => ft4GraphLift next.graph e (false, false)) (ε, x) 9) _ = 4 at hr9
        rw [hrow9] at hr9
        have hd9 : ∀ u : Fin 10 → ℂ, dotProduct ![0, 0, 0, 2, 0, -2, 0, 0, 0, 0] u = 2 * u 3 - 2 * u 5 := fun u => by
          rw [dotProduct, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
            Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
            Fin.sum_univ_succ, Fin.sum_univ_one]
          change 0 * u 0 + (0 * u 1 + (0 * u 2 + (2 * u 3 + (0 * u 4 + ((-2) * u 5 +
            (0 * u 6 + (0 * u 7 + (0 * u 8 + 0 * u 9)))))))) = _
          ring
        rwa [hd9] at hr9
      exact ft14j_jetTrunc_congr N htr_ev
    have htr_diff : jetTrunc N (fun ε => ∑ a₁ : Index, ∑ b₁ : Index,
        FixedTangent.metric a₁ b₁ * ((A_n ε x)⁻¹ a₁ b₁ - (R.lift.auxMetric ε x)⁻¹ a₁ b₁)) = 0 := by
      have e : (fun ε => ∑ a₁ : Index, ∑ b₁ : Index,
            FixedTangent.metric a₁ b₁ * ((A_n ε x)⁻¹ a₁ b₁ - (R.lift.auxMetric ε x)⁻¹ a₁ b₁)) =
          fun ε => (∑ a₁ : Index, ∑ b₁ : Index, FixedTangent.metric a₁ b₁ * (A_n ε x)⁻¹ a₁ b₁) -
            (∑ a₁ : Index, ∑ b₁ : Index, FixedTangent.metric a₁ b₁ * (R.lift.auxMetric ε x)⁻¹ a₁ b₁) := funext fun ε => by
        simp only [mul_sub, Finset.sum_sub_distrib]
      have hA1 : AnalyticAt ℂ (fun ε => ∑ a₁ : Index, ∑ b₁ : Index, FixedTangent.metric a₁ b₁ * (A_n ε x)⁻¹ a₁ b₁) 0 :=
        Finset.analyticAt_fun_sum Finset.univ fun a₁ _ => Finset.analyticAt_fun_sum Finset.univ fun b₁ _ =>
          analyticAt_const.fun_mul (hAnI_e a₁ b₁)
      have hA2 : AnalyticAt ℂ (fun ε => ∑ a₁ : Index, ∑ b₁ : Index, FixedTangent.metric a₁ b₁ * (R.lift.auxMetric ε x)⁻¹ a₁ b₁) 0 :=
        Finset.analyticAt_fun_sum Finset.univ fun a₁ _ => Finset.analyticAt_fun_sum Finset.univ fun b₁ _ =>
          analyticAt_const.fun_mul (hARI_e a₁ b₁)
      exact (congrArg (jetTrunc N) e).trans
        ((ft14j_jetTrunc_sub N hA1 hA2).trans (by rw [htr_An, (hIncR.2.1 x hxR).2.1, sub_self]))
    have hnull_diff : ∀ j : Fin 9, jetTrunc N (fun ε => ∑ a₁ : Index, ∑ b₁ : Index,
        αn j ε a₁ * ((A_n ε x)⁻¹ a₁ b₁ - (R.lift.auxMetric ε x)⁻¹ a₁ b₁) * αn j ε b₁) = 0 := fun j => by
      have h1 : jetTrunc N (fun ε => ∑ a₁ : Index, ∑ b₁ : Index, αn j ε a₁ * (A_n ε x)⁻¹ a₁ b₁ * αn j ε b₁) = 0 := by
        have heik := congrArg (restriction N) (hGraph_n.2.2.2.2.2.2.2.2.1 (false, false) x hx _ (hgridN j))
        rw [C_6_jet_trunc_truncate N (N + 1) (Nat.le_succ N), map_zero] at heik
        have e : (fun ε => ∑ a₁ : Index, ∑ b₁ : Index, αn j ε a₁ * (A_n ε x)⁻¹ a₁ b₁ * αn j ε b₁) =
            fun ε => ft14LightStageEik (fun p' : MPt × K5Dir => ft4GraphLift next.graph ε (false, false) p'.1 p'.2)
              (A_n ε x)⁻¹ x ![(nineDirectionGrid (K := ℂ) j).1, (nineDirectionGrid (K := ℂ) j).2] := funext fun ε => by
          unfold ft14LightStageEik; refine Finset.sum_congr rfl fun a₁ _ => ?_
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b₁ _ => by dsimp only [αn, nineGraphCovectors]; ring
        rw [e]; exact heik
      have h2 : jetTrunc N (fun ε => ∑ a₁ : Index, ∑ b₁ : Index, αn j ε a₁ * (R.lift.auxMetric ε x)⁻¹ a₁ b₁ * αn j ε b₁) = 0 := by
        have hmem : (nineDirectionGrid (K := ℂ) j).1 ∈ ({-1, 0, 1} : Set ℂ) ∧
            (nineDirectionGrid (K := ℂ) j).2 ∈ ({-1, 0, 1} : Set ℂ) := by
          fin_cases j <;> simp [nineDirectionGrid]
        have hR0 := (hIncR.2.1 x hxR).2.2 _ _ hmem.1 hmem.2
        have eR : (fun ε => dotProduct (fun b => fderiv ℂ (fun y => R.lift.graph ε (false, false) y
              ![(nineDirectionGrid (K := ℂ) j).1, (nineDirectionGrid (K := ℂ) j).2]) x (Pi.single b 1))
            (((R.lift.auxMetric ε x)⁻¹).mulVec (fun b => fderiv ℂ (fun y => R.lift.graph ε (false, false) y
              ![(nineDirectionGrid (K := ℂ) j).1, (nineDirectionGrid (K := ℂ) j).2]) x (Pi.single b 1)))) =
            fun ε => ∑ a₁ : Index, ∑ b₁ : Index, αR j ε a₁ * (R.lift.auxMetric ε x)⁻¹ a₁ b₁ * αR j ε b₁ := funext fun ε => by
          simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
          refine Finset.sum_congr rfl fun a₁ _ => Finset.sum_congr rfl fun b₁ _ => by
            dsimp only [αR, nineGraphCovectors]; ring
        rw [eR] at hR0
        rw [← hR0,
          ft14j_jetTrunc_sum N Finset.univ _ fun a₁ _ => Finset.analyticAt_fun_sum Finset.univ fun b₁ _ =>
            ((hαn_A j a₁).fun_mul (hARI_e a₁ b₁)).fun_mul (hαn_A j b₁),
          ft14j_jetTrunc_sum N Finset.univ _ fun a₁ _ => Finset.analyticAt_fun_sum Finset.univ fun b₁ _ =>
            ((hαR_A j a₁).fun_mul (hARI_e a₁ b₁)).fun_mul (hαR_A j b₁)]
        refine Finset.sum_congr rfl fun a₁ _ => ?_
        rw [ft14j_jetTrunc_sum N Finset.univ _ fun b₁ _ => ((hαn_A j a₁).fun_mul (hARI_e a₁ b₁)).fun_mul (hαn_A j b₁),
          ft14j_jetTrunc_sum N Finset.univ _ fun b₁ _ => ((hαR_A j a₁).fun_mul (hARI_e a₁ b₁)).fun_mul (hαR_A j b₁)]
        refine Finset.sum_congr rfl fun b₁ _ => ?_
        rw [ft14j_jetTrunc_mul N ((hαn_A j a₁).fun_mul (hARI_e a₁ b₁)) (hαn_A j b₁),
          ft14j_jetTrunc_mul N (hαn_A j a₁) (hARI_e a₁ b₁),
          ft14j_jetTrunc_mul N ((hαR_A j a₁).fun_mul (hARI_e a₁ b₁)) (hαR_A j b₁),
          ft14j_jetTrunc_mul N (hαR_A j a₁) (hARI_e a₁ b₁), hα_eq j a₁, hα_eq j b₁]
      have es : (fun ε => ∑ a₁ : Index, ∑ b₁ : Index, αn j ε a₁ * ((A_n ε x)⁻¹ a₁ b₁ - (R.lift.auxMetric ε x)⁻¹ a₁ b₁) * αn j ε b₁) =
          fun ε => (∑ a₁ : Index, ∑ b₁ : Index, αn j ε a₁ * (A_n ε x)⁻¹ a₁ b₁ * αn j ε b₁) -
            (∑ a₁ : Index, ∑ b₁ : Index, αn j ε a₁ * (R.lift.auxMetric ε x)⁻¹ a₁ b₁ * αn j ε b₁) := funext fun ε => by
        simp only [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun a₁ _ => Finset.sum_congr rfl fun b₁ _ => by ring
      rw [es, ft14j_jetTrunc_sub N
        (Finset.analyticAt_fun_sum Finset.univ fun a₁ _ => Finset.analyticAt_fun_sum Finset.univ fun b₁ _ =>
          ((hαn_A j a₁).fun_mul (hAnI_e a₁ b₁)).fun_mul (hαn_A j b₁))
        (Finset.analyticAt_fun_sum Finset.univ fun a₁ _ => Finset.analyticAt_fun_sum Finset.univ fun b₁ _ =>
          ((hαn_A j a₁).fun_mul (hARI_e a₁ b₁)).fun_mul (hαn_A j b₁)), h1, h2, sub_self]
    have hAI_eq := s6_auxInv_eq_of_nine_null hAnI_e hARI_e hαn_A hαn0 hAnI_sym hARI_sym htr_diff hnull_diff
    -- Invert `(A_n ε x)⁻¹ ≡ (R.lift.auxMetric ε x)⁻¹` back to `A_n ε x ≡ R.lift.auxMetric ε x`!
    have hAnI_det : ((A_n 0 x)⁻¹).det ≠ 0 := by
      intro h0; have hd := congrArg Matrix.det (Matrix.mul_nonsing_inv (A_n 0 x) (isUnit_iff_ne_zero.2 hAn_det))
      rw [Matrix.det_mul, h0, mul_zero, Matrix.det_one] at hd; exact zero_ne_one hd
    have hARI_det : ((R.lift.auxMetric 0 x)⁻¹).det ≠ 0 := by
      intro h0; have hd := congrArg Matrix.det (Matrix.mul_nonsing_inv (R.lift.auxMetric 0 x) (isUnit_iff_ne_zero.2 hAR_det))
      rw [Matrix.det_mul, h0, mul_zero, Matrix.det_one] at hd; exact zero_ne_one hd
    have hA_eq : ∀ a₁ b₁, jetTrunc N (fun ε => A_n ε x a₁ b₁) = jetTrunc N (fun ε => R.lift.auxMetric ε x a₁ b₁) := fun a₁ b₁ => by
      have hinv2 := s6_jetTrunc_mat_inv_congr N (fun ε => (A_n ε x)⁻¹) (fun ε => (R.lift.auxMetric ε x)⁻¹)
        hAnI_e hARI_e hAnI_det hARI_det hAI_eq a₁ b₁
      have hev1 : (fun ε => ((A_n ε x)⁻¹)⁻¹ a₁ b₁) =ᶠ[𝓝 (0 : ℂ)] fun ε => A_n ε x a₁ b₁ :=
        ((AnalyticMatrixInverse.analyticAt_det (fun ε => A_n ε x) hAn_e).continuousAt.eventually_ne hAn_det).mono fun ε hε =>
          congrFun (congrFun (Matrix.inv_eq_right_inv (Matrix.nonsing_inv_mul (A_n ε x) (isUnit_iff_ne_zero.2 hε))) a₁) b₁
      have hev2 : (fun ε => ((R.lift.auxMetric ε x)⁻¹)⁻¹ a₁ b₁) =ᶠ[𝓝 (0 : ℂ)] fun ε => R.lift.auxMetric ε x a₁ b₁ :=
        ((AnalyticMatrixInverse.analyticAt_det (fun ε => R.lift.auxMetric ε x) hAR_e).continuousAt.eventually_ne hAR_det).mono fun ε hε =>
          congrFun (congrFun (Matrix.inv_eq_right_inv (Matrix.nonsing_inv_mul (R.lift.auxMetric ε x) (isUnit_iff_ne_zero.2 hε))) a₁) b₁
      rwa [ft14j_jetTrunc_congr N hev1, ft14j_jetTrunc_congr N hev2] at hinv2
    -- Divide by `d^2` (since `d_pre ≡ R.lift.density` with residue `1 ≠ 0`)!
    have hd_pre_e : AnalyticAt ℂ (fun ε => d_pre ε x) 0 :=
      AnalyticAt.comp (g := fun p' : ℂ × MPt => d_pre p'.1 p'.2) (f := fun ε => (ε, x))
        (hd_pre_ana x hx) (analyticAt_id.prod analyticAt_const)
    have hd_R_e : AnalyticAt ℂ (fun ε => R.lift.density ε x) 0 :=
      AnalyticAt.comp (g := fun p' : ℂ × MPt => R.lift.density p'.1 p'.2) (f := fun ε => (ε, x))
        (hRawAnaR x hxR).1 (analyticAt_id.prod analyticAt_const)
    have hd_eq : jetTrunc N (fun ε => d_pre ε x) = jetTrunc N (fun ε => R.lift.density ε x) := by
      have h1 := congrArg (restriction N) (hDen_pre x hx).2.2
      rw [C_6_jet_trunc_truncate N (N + 1) (Nat.le_succ N), hRestr_den x hx, (hIncR.2.2.2.1 x hxR).1] at h1
      exact h1.symm
    have hd_R0 : R.lift.density 0 x ≠ 0 := by
      have hr := congrArg (residue N) hd_eq
      rw [C_6_jet_trunc_residue, C_6_jet_trunc_residue, hd_pre0 x hx] at hr
      rw [← hr]; exact one_ne_zero
    have hgR_e : ∀ a₁ b₁, AnalyticAt ℂ (fun ε => R.lift.rawMetric ε x a₁ b₁) 0 := fun a₁ b₁ =>
      AnalyticAt.comp (g := fun p' : ℂ × MPt => R.lift.rawMetric p'.1 p'.2 a₁ b₁) (f := fun ε => (ε, x))
        ((hRawAnaR x hxR).2 a₁ b₁) (analyticAt_id.prod analyticAt_const)
    intro a₁ b₁
    have hd_pre_sq : AnalyticAt ℂ (fun ε => d_pre ε x ^ 2) 0 := hd_pre_e.pow 2
    have hd_R_sq : AnalyticAt ℂ (fun ε => R.lift.density ε x ^ 2) 0 := hd_R_e.pow 2
    have hmul_eq : jetTrunc N (fun ε => d_pre ε x ^ 2) * jetTrunc N (fun ε => g_pre ε x a₁ b₁) =
        jetTrunc N (fun ε => R.lift.density ε x ^ 2) * jetTrunc N (fun ε => R.lift.rawMetric ε x a₁ b₁) := by
      have hL : jetTrunc N (fun ε => d_pre ε x ^ 2) * jetTrunc N (fun ε => g_pre ε x a₁ b₁) =
          jetTrunc N (fun ε => A_n ε x a₁ b₁) := by
        have hg_pre_e : AnalyticAt ℂ (fun ε => g_pre ε x a₁ b₁) 0 :=
          AnalyticAt.comp (g := fun p' : ℂ × MPt => g_pre p'.1 p'.2 a₁ b₁) (f := fun ε => (ε, x))
            (hg_pre_ana x hx a₁ b₁) (analyticAt_id.prod analyticAt_const)
        rw [← ft14j_jetTrunc_mul N hd_pre_sq hg_pre_e]
        refine ft14j_jetTrunc_congr N ?_
        filter_upwards [hd_pre_sq.continuousAt.eventually_ne
          (show d_pre 0 x ^ 2 ≠ 0 by rw [hd_pre0 x hx]; norm_num)] with ε hε
        change d_pre ε x ^ 2 * ((d_pre ε x ^ 2)⁻¹ * A_n ε x a₁ b₁) = A_n ε x a₁ b₁
        rw [← mul_assoc, mul_inv_cancel₀ hε, one_mul]
      have hR : jetTrunc N (fun ε => R.lift.density ε x ^ 2) * jetTrunc N (fun ε => R.lift.rawMetric ε x a₁ b₁) =
          jetTrunc N (fun ε => R.lift.auxMetric ε x a₁ b₁) := by
        rw [← ft14j_jetTrunc_mul N hd_R_sq (hgR_e a₁ b₁), ← (hIncR.2.2.2.1 x hxR).2 a₁ b₁]
      rw [hL, hR, hA_eq a₁ b₁]
    have hd2_eq : jetTrunc N (fun ε => d_pre ε x ^ 2) = jetTrunc N (fun ε => R.lift.density ε x ^ 2) := by
      have ep : (fun ε => d_pre ε x ^ 2) = fun ε => d_pre ε x * d_pre ε x := funext fun _ => pow_two _
      have eR : (fun ε => R.lift.density ε x ^ 2) = fun ε => R.lift.density ε x * R.lift.density ε x := funext fun _ => pow_two _
      rw [ep, eR, ft14j_jetTrunc_mul N hd_pre_e hd_pre_e, ft14j_jetTrunc_mul N hd_R_e hd_R_e, hd_eq]
    rw [hd2_eq] at hmul_eq
    have hinv : jetTrunc N (fun ε => (R.lift.density ε x ^ 2)⁻¹) *
        jetTrunc N (fun ε => R.lift.density ε x ^ 2) = 1 :=
      (mul_comm _ _).trans (ft14j_jetTrunc_inv_mul N hd_R_sq (pow_ne_zero 2 hd_R0)).2
    have hres := congrArg (jetTrunc N (fun ε => (R.lift.density ε x ^ 2)⁻¹) * ·) hmul_eq
    have hres' : (jetTrunc N (fun ε => (R.lift.density ε x ^ 2)⁻¹) *
          jetTrunc N (fun ε => R.lift.density ε x ^ 2)) * jetTrunc N (fun ε => g_pre ε x a₁ b₁) =
        (jetTrunc N (fun ε => (R.lift.density ε x ^ 2)⁻¹) *
          jetTrunc N (fun ε => R.lift.density ε x ^ 2)) * jetTrunc N (fun ε => R.lift.rawMetric ε x a₁ b₁) := by
      simpa only [mul_assoc] using hres
    rwa [hinv, one_mul, one_mul] at hres'
  -- 3. Conclusion (1): Order-`(N + 1)` Einstein equation on `ball 0 r_pt_n`!
  have hQuad := ft13_quadratic_conformal_shift (U := ball (0 : MPt) r_pt_n) isOpen_ball (N := N)
    (d₁ := d_pre) (A := A_n) c_corr hd_pre_ana hAn_ana hd_pre0 hAn0
  have hP0_next : ∀ x ∈ ball (0 : MPt) r_pt_n, ∀ b c : Index,
      jetTrunc (N + 1) (fun ε => generationTraceFreeSchouten (g_next ε) x b c) = 0 := fun x hx b c =>
    (hQuad.1 x hx b c).trans (hP0 x hx b c)
  have hΛ_next_0 : jetTrunc (N + 1) (fun ε => generationEinsteinTrace (g_next ε) 0) =
      jetTrunc (N + 1) (fun ε => ε * a.label p) := by
    -- Order `≤ N`: `g_pre ≡ R.lift.rawMetric` near `0`, and `R.lift.rawMetric` is Einstein with `ε * a.label p`!
    have hR0_det : (R.lift.rawMetric 0 0).det ≠ 0 := by
      have heq0 : R.lift.rawMetric 0 0 = FixedTangent.metric := by
        ext a₁ b₁
        have hr := congrArg (residue N) (hg_pre_eq_R.self_of_nhds a₁ b₁)
        rw [C_6_jet_trunc_residue, C_6_jet_trunc_residue, hg_pre0 0 (mem_ball_self hrpt_n)] at hr
        exact hr.symm
      rw [heq0]; exact s6_eta_det
    have hΛ_pre_eq_R : jetTrunc N (fun ε => generationEinsteinTrace (g_pre ε) 0) =
        jetTrunc N (fun ε => generationEinsteinTrace (R.lift.rawMetric ε) 0) :=
      s6_einsteinTrace_eq_of_metric_eq (hg_pre_ana 0 (mem_ball_self hrpt_n))
        (hInv.1.1.1.2.2.2.1 0 (mem_ball_self (hrpt_n.trans_le hrpt_nR))).2
        (by rw [hg_pre0 0 (mem_ball_self hrpt_n)]; exact s6_eta_det) hR0_det hg_pre_eq_R
    have hΛ_R_val : jetTrunc N (fun ε => generationEinsteinTrace (R.lift.rawMetric ε) 0) =
        jetTrunc N (fun ε => ε * a.label p) := by
      have hRicR := hInv.1.1.2.2.2.2.2.1 0 (mem_ball_self (hrpt_n.trans_le hrpt_nR))
      have hRawAna0 := (hInv.1.1.1.2.2.2.1 0 (mem_ball_self (hrpt_n.trans_le hrpt_nR))).2
      have hga : ∀ a₁ b₁, AnalyticAt ℂ (fun ε => R.lift.rawMetric ε 0 a₁ b₁) 0 := fun a₁ b₁ =>
        AnalyticAt.comp (g := fun p' : ℂ × MPt => R.lift.rawMetric p'.1 p'.2 a₁ b₁) (f := fun ε => (ε, (0 : MPt)))
          (hRawAna0 a₁ b₁) (analyticAt_id.prod analyticAt_const)
      have hia : ∀ a₁ b₁, AnalyticAt ℂ (fun ε => ordinaryMetricInverse (R.lift.rawMetric ε) 0 a₁ b₁) 0 := fun a₁ b₁ =>
        AnalyticMatrixInverse.analyticAt_inverse_component (fun ε => R.lift.rawMetric ε 0) hga hR0_det a₁ b₁
      have hra : ∀ a₁ b₁, AnalyticAt ℂ (fun ε => generationRicci (R.lift.rawMetric ε) 0 a₁ b₁) 0 := fun a₁ b₁ =>
        AnalyticAt.comp (g := fun p' : ℂ × MPt => generationRicci (R.lift.rawMetric p'.1) p'.2 a₁ b₁)
          (f := fun ε => (ε, (0 : MPt))) ((s6_ricci_trace_joint_analyticAt hRawAna0 hR0_det).1 a₁ b₁)
          (analyticAt_id.prod analyticAt_const)
      have hΛa : AnalyticAt ℂ (fun ε : ℂ => ε * a.label p) 0 := analyticAt_id.fun_mul analyticAt_const
      have hdet_ev : ∀ᶠ ε in 𝓝 (0 : ℂ), (R.lift.rawMetric ε 0).det ≠ 0 :=
        (AnalyticMatrixInverse.analyticAt_det (fun ε => R.lift.rawMetric ε 0) hga).continuousAt.eventually_ne hR0_det
      have hsym0 : ∀ᶠ ε in 𝓝 (0 : ℂ), ∀ a₁ b₁, R.lift.rawMetric ε 0 a₁ b₁ = R.lift.rawMetric ε 0 b₁ a₁ :=
        (continuousAt_id.prodMk (continuousAt_const : ContinuousAt (fun _ : ℂ => (0 : MPt)) 0)).eventually hInv.2.2.2.2.2.2.1
      have htr4 : (∑ a₁ : Index, ∑ b₁ : Index,
            jetTrunc N (fun ε => ordinaryMetricInverse (R.lift.rawMetric ε) 0 a₁ b₁) *
              jetTrunc N (fun ε => R.lift.rawMetric ε 0 a₁ b₁)) = algebraMap ℂ (JetAlgebra N) 4 := by
        have h1 : (∑ a₁ : Index, ∑ b₁ : Index,
              jetTrunc N (fun ε => ordinaryMetricInverse (R.lift.rawMetric ε) 0 a₁ b₁) *
                jetTrunc N (fun ε => R.lift.rawMetric ε 0 a₁ b₁)) =
            jetTrunc N (fun ε => ∑ a₁ : Index, ∑ b₁ : Index,
              ordinaryMetricInverse (R.lift.rawMetric ε) 0 a₁ b₁ * R.lift.rawMetric ε 0 a₁ b₁) := by
          rw [ft14j_jetTrunc_sum N Finset.univ _ fun a₁ _ => Finset.analyticAt_fun_sum Finset.univ fun b₁ _ => (hia a₁ b₁).fun_mul (hga a₁ b₁)]
          refine Finset.sum_congr rfl fun a₁ _ => ?_
          rw [ft14j_jetTrunc_sum N Finset.univ _ fun b₁ _ => (hia a₁ b₁).fun_mul (hga a₁ b₁)]
          exact Finset.sum_congr rfl fun b₁ _ => (ft14j_jetTrunc_mul N (hia a₁ b₁) (hga a₁ b₁)).symm
        rw [h1, ← ft14j_jetTrunc_const N 4]
        refine ft14j_jetTrunc_congr N ?_
        filter_upwards [hdet_ev, hsym0] with ε hεdet hεsym
        have hmul : (R.lift.rawMetric ε 0)⁻¹ * R.lift.rawMetric ε 0 = 1 :=
          Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hεdet)
        have hsum : (∑ a₁ : Index, ∑ b₁ : Index, ordinaryMetricInverse (R.lift.rawMetric ε) 0 a₁ b₁ * R.lift.rawMetric ε 0 a₁ b₁) =
            ∑ a₁ : Index, ((R.lift.rawMetric ε 0)⁻¹ * R.lift.rawMetric ε 0) a₁ a₁ := by
          refine Finset.sum_congr rfl fun a₁ _ => ?_; rw [Matrix.mul_apply]
          exact Finset.sum_congr rfl fun b₁ _ => by show (R.lift.rawMetric ε 0)⁻¹ a₁ b₁ * R.lift.rawMetric ε 0 a₁ b₁ = _; rw [hεsym a₁ b₁]
        change _ = (4 : ℂ); rw [hsum, hmul]; simp [Fintype.card_prod]
      unfold generationEinsteinTrace
      rw [ft14j_jetTrunc_div N (Finset.analyticAt_fun_sum Finset.univ fun a₁ _ => Finset.analyticAt_fun_sum Finset.univ fun b₁ _ => (hia a₁ b₁).fun_mul (hra a₁ b₁)) analyticAt_const (by norm_num),
        ft14j_jetTrunc_sum N Finset.univ _ fun a₁ _ => Finset.analyticAt_fun_sum Finset.univ fun b₁ _ => (hia a₁ b₁).fun_mul (hra a₁ b₁)]
      have hsum_eq : (∑ a₁ : Index, jetTrunc N (fun ε => ∑ b₁ : Index,
            ordinaryMetricInverse (R.lift.rawMetric ε) 0 a₁ b₁ * generationRicci (R.lift.rawMetric ε) 0 a₁ b₁)) =
          jetTrunc N (fun ε => ε * a.label p) * algebraMap ℂ (JetAlgebra N) 4 := by
        rw [← htr4, Finset.mul_sum]; refine Finset.sum_congr rfl fun a₁ _ => ?_
        rw [ft14j_jetTrunc_sum N Finset.univ _ fun b₁ _ => (hia a₁ b₁).fun_mul (hra a₁ b₁), Finset.mul_sum]
        refine Finset.sum_congr rfl fun b₁ _ => ?_
        rw [ft14j_jetTrunc_mul N (hia a₁ b₁) (hra a₁ b₁), hRicR a₁ b₁, ft14j_jetTrunc_mul N hΛa (hga a₁ b₁)]; ring
      rw [hsum_eq, ft14j_jetTrunc_const, mul_assoc, ← map_mul]
      have h4 : (4 : ℂ) * (4 : ℂ)⁻¹ = 1 := by norm_num
      rw [h4, map_one, mul_one]
    have hlow : jetTrunc N (fun ε => generationEinsteinTrace (g_next ε) 0) = jetTrunc N (fun ε => ε * a.label p) :=
      (hQuad.2 0 (mem_ball_self hrpt_n)).1.trans (hΛ_pre_eq_R.trans hΛ_R_val)
    -- Top order `N + 1`: `ampTaylorCoeff (Λ(g_next) 0) (N + 1) = if N = 0 then a.label p else 0`
    have htop : ampTaylorCoeff (fun ε => generationEinsteinTrace (g_next ε) 0) (N + 1) =
        ampTaylorCoeff (fun ε => ε * a.label p) (N + 1) := by
      have htr_nextA : AnalyticAt ℂ (fun ε => generationEinsteinTrace (g_next ε) 0) 0 :=
        AnalyticAt.comp (g := fun p' : ℂ × MPt => generationEinsteinTrace (g_next p'.1) p'.2)
          (f := fun ε => (ε, (0 : MPt)))
          (s6_ricci_trace_joint_analyticAt (hg_next_ana 0 (mem_ball_self hrpt_n))
            (by rw [hg_next0 0 (mem_ball_self hrpt_n)]; exact s6_eta_det)).2
          (analyticAt_id.prod analyticAt_const)
      have htr_preA : AnalyticAt ℂ (fun ε => generationEinsteinTrace (g_pre ε) 0) 0 :=
        AnalyticAt.comp (g := fun p' : ℂ × MPt => generationEinsteinTrace (g_pre p'.1) p'.2)
          (f := fun ε => (ε, (0 : MPt)))
          (s6_ricci_trace_joint_analyticAt (hg_pre_ana 0 (mem_ball_self hrpt_n))
            (by rw [hg_pre0 0 (mem_ball_self hrpt_n)]; exact s6_eta_det)).2
          (analyticAt_id.prod analyticAt_const)
      have hdiff := (hQuad.2 0 (mem_ball_self hrpt_n)).2
      have hsub : ampTaylorCoeff (fun ε => generationEinsteinTrace (g_next ε) 0 - generationEinsteinTrace (g_pre ε) 0) (N + 1) =
          ampTaylorCoeff (fun ε => generationEinsteinTrace (g_next ε) 0) (N + 1) -
            ampTaylorCoeff (fun ε => generationEinsteinTrace (g_pre ε) 0) (N + 1) := by
        have hj := ft14j_jetTrunc_sub (N + 1) htr_nextA htr_preA
        have hc := congrArg (fun x => jetCoeff (N + 1) x (N + 1)) hj
        rw [C_6_jet_coeff_trunc_formula, sub_eq_add_neg, (C_5_jet_coeff_basic (N + 1)).1,
          show -jetTrunc (N + 1) (fun ε => generationEinsteinTrace (g_pre ε) 0) =
            (-1 : ℂ) • jetTrunc (N + 1) (fun ε => generationEinsteinTrace (g_pre ε) 0) from by simp,
          (C_5_jet_coeff_basic (N + 1)).2.1, C_6_jet_coeff_trunc_formula, C_6_jet_coeff_trunc_formula] at hc
        simp only [le_rfl, ↓reduceIte] at hc; linear_combination hc
      have h12 : 12 * c_corr = (if N = 0 then a.label p else 0) -
          ampTaylorCoeff (fun ε => generationEinsteinTrace (g_pre ε) 0) (N + 1) := by
        dsimp only [c_corr]; ring
      have hlin : ampTaylorCoeff (fun ε : ℂ => ε * a.label p) (N + 1) = if N = 0 then a.label p else 0 := by
        cases N with
        | zero =>
          simp only [Nat.zero_add, ↓reduceIte, ampTaylorCoeff, Nat.factorial_one, Nat.cast_one, inv_one,
            one_smul, iteratedDeriv_one]
          have hd : HasDerivAt (fun ε : ℂ => ε * a.label p) (a.label p) 0 := by
            simpa only [id_eq, one_mul] using (hasDerivAt_id (0 : ℂ)).mul_const (a.label p)
          exact hd.deriv
        | succ m =>
          simp only [Nat.succ_ne_zero, ↓reduceIte, ampTaylorCoeff, smul_eq_mul]
          rw [iteratedDeriv_succ', iteratedDeriv_succ']
          have hd1 : deriv (fun ε : ℂ => ε * a.label p) = fun _ => a.label p :=
            funext fun ε => by simpa only [id_eq, one_mul] using ((hasDerivAt_id ε).mul_const (a.label p)).deriv
          have hd2 : deriv (fun _ : ℂ => a.label p) = fun _ => 0 := funext fun _ => deriv_const _ _
          rw [hd1, hd2, s6_iteratedDeriv_zero_fun m, mul_zero]
      have hdiff' : ampTaylorCoeff (fun ε => generationEinsteinTrace (g_next ε) 0 -
          generationEinsteinTrace (g_pre ε) 0) (N + 1) = 12 * c_corr := hdiff
      rw [hlin]; linear_combination -hsub + hdiff' + h12
    rw [ft14j_jetTrunc_eq_iff]
    intro k hk
    by_cases hkeq : k = N + 1
    · subst hkeq; exact htop
    · exact (ft14j_jetTrunc_eq_iff N _ _).1 hlow k (by omega)
  -- Bianchi propagation on `ball 0 r_pt_n`
  have hΛ_const := ft13_contracted_bianchi_const_trace hrpt_n (N := N + 1) (g := g_next)
    hg_next_ana hg_next0
    (fun _ _ => Filter.Eventually.of_forall fun p' a₁ b₁ => by
      change (d_next p'.1 p'.2 ^ 2)⁻¹ * A_n p'.1 p'.2 a₁ b₁ = (d_next p'.1 p'.2 ^ 2)⁻¹ * A_n p'.1 p'.2 b₁ a₁
      congr 1; exact ft14_trialMetricOfGraph_symm _ p'.1 p'.2 a₁ b₁)
    hP0_next
  have hEin : ∀ x ∈ ball (0 : MPt) r_pt_n, ∀ b c : Index,
      jetTrunc (N + 1) (fun ε => generationRicci (g_next ε) x b c) =
      jetTrunc (N + 1) (fun ε => (ε * a.label p) * g_next ε x b c) := fun x hx b c => by
    have hP := hP0_next x hx b c
    have hdetx : (g_next 0 x).det ≠ 0 := by rw [hg_next0 x hx]; exact s6_eta_det
    have hRicA : AnalyticAt ℂ (fun ε => generationRicci (g_next ε) x b c) 0 :=
      AnalyticAt.comp (g := fun p' : ℂ × MPt => generationRicci (g_next p'.1) p'.2 b c) (f := fun ε => (ε, x))
        ((s6_ricci_trace_joint_analyticAt (hg_next_ana x hx) hdetx).1 b c) (analyticAt_id.prod analyticAt_const)
    have hTrA : AnalyticAt ℂ (fun ε => generationEinsteinTrace (g_next ε) x) 0 :=
      AnalyticAt.comp (g := fun p' : ℂ × MPt => generationEinsteinTrace (g_next p'.1) p'.2) (f := fun ε => (ε, x))
        (s6_ricci_trace_joint_analyticAt (hg_next_ana x hx) hdetx).2 (analyticAt_id.prod analyticAt_const)
    have hgA : AnalyticAt ℂ (fun ε => g_next ε x b c) 0 :=
      AnalyticAt.comp (g := fun p' : ℂ × MPt => g_next p'.1 p'.2 b c) (f := fun ε => (ε, x))
        (hg_next_ana x hx b c) (analyticAt_id.prod analyticAt_const)
    unfold generationTraceFreeSchouten at hP
    rw [ft14j_jetTrunc_div (N + 1) (hRicA.fun_sub (hTrA.fun_mul hgA)) analyticAt_const (by norm_num),
      ft14j_jetTrunc_sub (N + 1) hRicA (hTrA.fun_mul hgA),
      ft14j_jetTrunc_mul (N + 1) hTrA hgA, hΛ_const x hx, hΛ_next_0] at hP
    have h2 : jetTrunc (N + 1) (fun ε => generationRicci (g_next ε) x b c) -
        jetTrunc (N + 1) (fun ε => ε * a.label p) * jetTrunc (N + 1) (fun ε => g_next ε x b c) = 0 := by
      have hm := congrArg (· * algebraMap ℂ (JetAlgebra (N + 1)) 2) hP
      rw [zero_mul, mul_assoc, ft14j_jetTrunc_const, ← map_mul] at hm
      have h21 : (2 : ℂ)⁻¹ * (2 : ℂ) = 1 := by norm_num
      rwa [h21, map_one, mul_one] at hm
    have hΛa_ein : AnalyticAt ℂ (fun ε : ℂ => ε * a.label p) 0 := analyticAt_id.fun_mul analyticAt_const
    rw [ft14j_jetTrunc_mul (N + 1) hΛa_ein hgA]
    exact sub_eq_zero.1 h2
  -- 4. Conclusion (2): Free records at order `N + 1`!
  -- Apply M2 `ft13_contact_to_metric_of_c1_series` + `ft13_conformal_record_invariance` + `ft13_linearized_record_shift`!
  let Δc : (m : ℕ) → D5C (m + 2) := fun m =>
    -d5L (m + 2) (Submodule.Quotient.mk (ft3TrialSchoutenOf N g_trial (m + 2)) : D5Q (m + 2)) +
      d5Iota (m + 2) ((if N = 0 then
        (generationPlus (a.input p) m, generationMinus (a.input p) m) else 0) -
        trialCoefficientRecord g_trial (N + 1) m)
  have hM2 := ft13_contact_to_metric_of_c1_series P hP R_guard hLift trial next H Δc
    he hrn1 (hrnt.trans_lt hrtG) hrpt_n hrdir
    (fun i j => by rw [hNxOv]; rfl)
    hGraph_t.1 hGraph_n.1
    (fun x hx σ τ p' hp' m => hGraph_t.2.2.2.2.1 x (ball_subset_ball hrpt_nt hx) σ τ p'
      ⟨⟨hp'.1.1.trans_le (min_le_left _ _), fun h => (inv_anti₀ (zero_lt_one.trans hrdir) (min_le_left _ _)).trans_lt (hp'.1.2 h)⟩,
       ⟨hp'.2.1.trans_le (min_le_left _ _), fun h => (inv_anti₀ (zero_lt_one.trans hrdir) (min_le_left _ _)).trans_lt (hp'.2.2 h)⟩⟩ m)
    (fun x hx σ τ p' hp' m => hGraph_n.2.2.2.2.1 x hx σ τ p'
      ⟨⟨hp'.1.1.trans_le (min_le_right _ _), fun h => (inv_anti₀ (zero_lt_one.trans hrdir) (min_le_right _ _)).trans_lt (hp'.1.2 h)⟩,
       ⟨hp'.2.1.trans_le (min_le_right _ _), fun h => (inv_anti₀ (zero_lt_one.trans hrdir) (min_le_right _ _)).trans_lt (hp'.2.2 h)⟩⟩ m)
    (fun i k => (hGraph_t.2.2.2.2.2.2.1 i k).mono (Set.prod_mono (ball_subset_ball hrpt_nt) (ball_subset_ball (min_le_left _ _))))
    (fun i k => (hGraph_n.2.2.2.2.2.2.1 i k).mono (Set.prod_mono Subset.rfl (ball_subset_ball (min_le_right _ _))))
    (fun i x hx q => hGraph_t.2.2.2.2.2.2.2.1 i x (ball_subset_ball hrpt_nt hx) q)
    (fun i x hx q => hGraph_n.2.2.2.2.2.2.2.1 i x hx q)
    (fun x hx i q hq => (hRestr_n x hx i q (ball_subset_ball (min_le_right _ _) hq)).trans
      (hRestr_t x (ball_subset_ball hrpt_nt hx) i q (ball_subset_ball (min_le_left _ _) hq)).symm)
    (fun i j z hz => by
      have hres := (ft14_stage_point_residue trial hP hGraph_t.1 hGraph_t.2.1 hrdir_t hGraph_t.2.2.2.2.2.1).2 i j z hz
      funext d; rw [← ft14j_jetLift_zero (N + 1)]; exact congrFun hres d)
    hRep.2.2.1 hShift hH_cg
    (fun i j hij w hw => by
      have hhs := hCorr.1 i j hij w hw
      have heq_t : next.logCoeff i j (N + 1) w - trial.logCoeff i j (N + 1) w = H i j w := by
        rw [hH_tsum i j w hw]; exact hhs.tsum_eq.symm
      rw [← heq_t]; exact hhs)
    (fun y hy q hq => hGraph_t.2.2.2.2.2.2.2.2.1 (false, false) y (ball_subset_ball hrpt_nt hy) q (ball_subset_ball (min_le_left _ _) hq))
    (fun y hy q hq => hGraph_n.2.2.2.2.2.2.2.2.1 (false, false) y hy q (ball_subset_ball (min_le_right _ _) hq))
  have hRec : ∀ r a₁ j : ℕ,
      jetTrunc (N + 1) (fun ε =>
        residuePlusComp r (germPlusRecord (ε * a.label p) (g_next ε) r) a₁ j) =
        parameter (N + 1) * algebraMap ℂ _ (residuePlusComp r (generationPlus (a.input p) r) a₁ j) ∧
      jetTrunc (N + 1) (fun ε =>
        residueMinusComp r (germMinusRecord (ε * a.label p) (g_next ε) r) a₁ j) =
        parameter (N + 1) * algebraMap ℂ _ (residueMinusComp r (generationMinus (a.input p) r) a₁ j) := by
    intro r
    -- Orders `≤ N`: `g_next ≡ R.lift.rawMetric` on a ball around `0` → `ft13_linearized_record_shift`!
    obtain ⟨ρ₀, hρ₀, hball_R⟩ := Metric.mem_nhds_iff.1
      (hg_pre_eq_R.and (isOpen_ball.mem_nhds (mem_ball_self hrpt_n)))
    have hg_next_eq_R : ∀ x ∈ ball (0 : MPt) ρ₀, ∀ a₁ b₁ : Index,
        jetTrunc N (fun ε => g_next ε x a₁ b₁) = jetTrunc N (fun ε => R.lift.rawMetric ε x a₁ b₁) := fun x hx a₁ b₁ => by
      have hpre := (hball_R hx).1 a₁ b₁
      have hxn : x ∈ ball (0 : MPt) r_pt_n := (hball_R hx).2
      rw [← hpre]
      have hd_pA : AnalyticAt ℂ (fun ε => d_pre ε x) 0 :=
        AnalyticAt.comp (g := fun p' : ℂ × MPt => d_pre p'.1 p'.2) (f := fun ε => (ε, x))
          (hd_pre_ana x hxn) (analyticAt_id.prod analyticAt_const)
      have hd_eqN : jetTrunc N (fun ε => d_next ε x) = jetTrunc N (fun ε => d_pre ε x) := by
        have hpow : AnalyticAt ℂ (fun ε : ℂ => ε ^ (N + 1)) 0 := analyticAt_id.pow (N + 1)
        rw [ft14j_jetTrunc_add N hd_pA (hpow.fun_mul analyticAt_const),
          ft14j_jetTrunc_mul N hpow analyticAt_const,
          s6_jetTrunc_pow_succ_eq_zero N, zero_mul, add_zero]
      have hd_nA : AnalyticAt ℂ (fun ε => d_next ε x) 0 :=
        AnalyticAt.comp (g := fun p' : ℂ × MPt => d_next p'.1 p'.2) (f := fun ε => (ε, x))
          (hd_next_ana x hxn) (analyticAt_id.prod analyticAt_const)
      have hAn_e : AnalyticAt ℂ (fun ε => A_n ε x a₁ b₁) 0 :=
        AnalyticAt.comp (g := fun p' : ℂ × MPt => A_n p'.1 p'.2 a₁ b₁) (f := fun ε => (ε, x))
          (hAn_ana x hxn a₁ b₁) (analyticAt_id.prod analyticAt_const)
      have hd2_eq : jetTrunc N (fun ε => d_next ε x ^ 2) = jetTrunc N (fun ε => d_pre ε x ^ 2) := by
        have e1 : (fun ε => d_next ε x ^ 2) = fun ε => d_next ε x * d_next ε x := funext fun _ => pow_two _
        have e2 : (fun ε => d_pre ε x ^ 2) = fun ε => d_pre ε x * d_pre ε x := funext fun _ => pow_two _
        rw [e1, e2, ft14j_jetTrunc_mul N hd_nA hd_nA, ft14j_jetTrunc_mul N hd_pA hd_pA, hd_eqN]
      have hd_n_sq : AnalyticAt ℂ (fun ε => d_next ε x ^ 2) 0 := hd_nA.pow 2
      have hd_p_sq : AnalyticAt ℂ (fun ε => d_pre ε x ^ 2) 0 := hd_pA.pow 2
      show jetTrunc N (fun ε => (d_next ε x ^ 2)⁻¹ * A_n ε x a₁ b₁) =
        jetTrunc N (fun ε => (d_pre ε x ^ 2)⁻¹ * A_n ε x a₁ b₁)
      rw [ft14j_jetTrunc_mul N (hd_n_sq.fun_inv (by rw [hd_next0 x hxn]; norm_num)) hAn_e,
        ft14j_jetTrunc_mul N (hd_p_sq.fun_inv (by rw [hd_pre0 x hxn]; norm_num)) hAn_e,
        ft14j_jetTrunc_inv_congr N hd_n_sq hd_p_sq (by rw [hd_next0 x hxn]; norm_num) hd2_eq]
    have hR0_flat : ∀ x ∈ ball (0 : MPt) ρ₀, R.lift.rawMetric 0 x = FixedTangent.metric := fun x hx => by
      ext a₁ b₁
      have hr := congrArg (residue N) (hg_next_eq_R x hx a₁ b₁)
      rw [C_6_jet_trunc_residue, C_6_jet_trunc_residue, hg_next0 x (hball_R hx).2] at hr
      exact hr.symm
    -- Pick the degree-`(r + 2)` Taylor polynomial of `g_next - R.lift.rawMetric` to apply `ft13_linearized_record_shift`
    let hRN_poly : D5Tensor := fun a₁ b₁ =>
      ctmHomTaylorPoly (fun y => ampTaylorCoeff (fun ε => g_next ε y a₁ b₁ - R.lift.rawMetric ε y a₁ b₁) (N + 1)) (r + 2)
    have hRec_low := ft13_linearized_record_shift (U := ball (0 : MPt) ρ₀) isOpen_ball (mem_ball_self hρ₀) (N := N)
      (g₁ := R.lift.rawMetric) (g₂ := g_next)
      (fun x hx => (hInv.1.1.1.2.2.2.1 x (ball_subset_ball hrpt_nR (hball_R hx).2)).2)
      (fun x hx => hg_next_ana x (hball_R hx).2)
      hR0_flat hg_next_eq_R
      (fun ε => ε * a.label p) (fun ε => ε * a.label p) r hRN_poly
      (fun a₁ b₁ x => by
        have hdiffA : AnalyticAt ℂ (fun p' : ℂ × MPt => g_next p'.1 p'.2 a₁ b₁ - R.lift.rawMetric p'.1 p'.2 a₁ b₁) (0, 0) :=
          (hg_next_ana 0 (mem_ball_self hrpt_n) a₁ b₁).fun_sub
            ((hInv.1.1.1.2.2.2.1 0 (mem_ball_self (hrpt_n.trans_le hrpt_nR))).2 a₁ b₁)
        obtain ⟨ρ1, hρ1, hb1⟩ := Metric.mem_nhds_iff.1 hdiffA.eventually_analyticAt
        have hon : AnalyticOnNhd ℂ (fun p' : ℂ × MPt => g_next p'.1 p'.2 a₁ b₁ - R.lift.rawMetric p'.1 p'.2 a₁ b₁)
            (ball (0 : ℂ) ρ1 ×ˢ ball (0 : MPt) ρ1) := fun q' hq' => by rw [ball_prod_same] at hq'; exact hb1 hq'
        have ha0 := (C_6_amp_coeff_spatial_deriv MPt (ball (0 : MPt) ρ1) ρ1 _ isOpen_ball hρ1 hon).1
          (N + 1) 0 (mem_ball_self hρ1)
        exact (ft13_homTaylorPoly_spec ha0 (r + 2)).2.1 x)
    -- Order `N + 1`: compare `(d_base, A_t)` (`g_trial`) vs `(d_next, A_n)` (`g_next`) via `ft13_conformal_record_invariance`!
    let δA : MPt → Matrix Index Index ℂ := fun x a₁ b₁ => ampTaylorCoeff (fun ε => A_n ε x a₁ b₁ - A_t ε x a₁ b₁) (N + 1)
    let δA_poly : D5Tensor := fun a₁ b₁ => ctmHomTaylorPoly (fun y => δA y a₁ b₁) (r + 2)
    let δd_poly : D5Poly := ctmHomTaylorPoly (fun y => ampTaylorCoeff (fun ε => d_next ε y - d_base ε y) (N + 1)) (r + 2)
    have hd_eq_base : ∀ x ∈ ball (0 : MPt) r_pt_n, jetTrunc N (fun ε => d_next ε x) = jetTrunc N (fun ε => d_base ε x) :=
      fun x hx => by
        have h1 : jetTrunc N (fun ε => d_pre ε x) = C.density x := by
          have hr := congrArg (restriction N) (hDen_pre x hx).2.2
          rw [C_6_jet_trunc_truncate N (N + 1) (Nat.le_succ N), hRestr_den x hx] at hr; exact hr.symm
        have h2 : jetTrunc N (fun ε => d_base ε x) = C.density x := by
          have hr := congrArg (restriction N) (hd_base_trunc x hx)
          rw [C_6_jet_trunc_truncate N (N + 1) (Nat.le_succ N), (C_5_jet_lift N).1] at hr
          exact hr
        have h3 : jetTrunc N (fun ε => d_next ε x) = jetTrunc N (fun ε => d_pre ε x) := by
          have hd_pA : AnalyticAt ℂ (fun ε => d_pre ε x) 0 :=
            AnalyticAt.comp (g := fun p' : ℂ × MPt => d_pre p'.1 p'.2) (f := fun ε => (ε, x))
              (hd_pre_ana x hx) (analyticAt_id.prod analyticAt_const)
          have hpow : AnalyticAt ℂ (fun ε : ℂ => ε ^ (N + 1)) 0 := analyticAt_id.pow (N + 1)
          rw [ft14j_jetTrunc_add N hd_pA (hpow.fun_mul analyticAt_const),
            ft14j_jetTrunc_mul N hpow analyticAt_const,
            s6_jetTrunc_pow_succ_eq_zero N, zero_mul, add_zero]
        exact h3.trans (h1.trans h2.symm)
    have hA_eq_trial : ∀ x ∈ ball (0 : MPt) r_pt_n, ∀ a₁ b₁ : Index,
        jetTrunc N (fun ε => A_n ε x a₁ b₁) = jetTrunc N (fun ε => A_t ε x a₁ b₁) := fun x hx a₁ b₁ => by
      have h0 := hEik_lin.1 x hx a₁ b₁
      have hAn_e : AnalyticAt ℂ (fun ε => A_n ε x a₁ b₁) 0 :=
        AnalyticAt.comp (g := fun p' : ℂ × MPt => A_n p'.1 p'.2 a₁ b₁) (f := fun ε => (ε, x))
          (hAn_ana x hx a₁ b₁) (analyticAt_id.prod analyticAt_const)
      have hAt_e : AnalyticAt ℂ (fun ε => A_t ε x a₁ b₁) 0 :=
        AnalyticAt.comp (g := fun p' : ℂ × MPt => A_t p'.1 p'.2 a₁ b₁) (f := fun ε => (ε, x))
          (hAt_ana x hx a₁ b₁) (analyticAt_id.prod analyticAt_const)
      rw [ft14j_jetTrunc_sub N hAn_e hAt_e] at h0
      exact sub_eq_zero.1 h0
    have hConf := ft13_conformal_record_invariance (U := ball (0 : MPt) r_pt_n) isOpen_ball (mem_ball_self hrpt_n)
      (N := N) (d₁ := d_base) (d₂ := d_next) (A₁ := A_t) (A₂ := A_n)
      hd_base_ana hd_next_ana hAt_ana hAn_ana hd_base0 hAt0 hd_eq_base hA_eq_trial
      (fun ε => generationEinsteinTrace (g_trial ε) 0) (fun ε => ε * a.label p) r δA_poly δd_poly
      (fun a₁ b₁ x => (ft13_homTaylorPoly_spec (hEik_lin.2.1 a₁ b₁ 0 (mem_ball_self hrpt_n)) (r + 2)).2.1 x)
      (fun x => by
        have hdiffA : AnalyticAt ℂ (fun p' : ℂ × MPt => d_next p'.1 p'.2 - d_base p'.1 p'.2) (0, 0) :=
          (hd_next_ana 0 (mem_ball_self hrpt_n)).fun_sub (hd_base_ana 0 (mem_ball_self hrpt_n))
        obtain ⟨ρ1, hρ1, hb1⟩ := Metric.mem_nhds_iff.1 hdiffA.eventually_analyticAt
        have hon : AnalyticOnNhd ℂ (fun p' : ℂ × MPt => d_next p'.1 p'.2 - d_base p'.1 p'.2)
            (ball (0 : ℂ) ρ1 ×ˢ ball (0 : MPt) ρ1) := fun q' hq' => by rw [ball_prod_same] at hq'; exact hb1 hq'
        have ha0 := (C_6_amp_coeff_spatial_deriv MPt (ball (0 : MPt) ρ1) ρ1 _ isOpen_ball hρ1 hon).1
          (N + 1) 0 (mem_ball_self hρ1)
        exact (ft13_homTaylorPoly_spec ha0 (r + 2)).2.1 x)
    -- Compute `d5RecordFun r δA_poly` via `hM2 r` + `C_5_symbol_correction`!
    obtain ⟨hmem, hclass⟩ := hM2 r
    have hsym := C_5_symbol_correction (r + 2) (by omega)
    have hRec_shift : d5RecordFun r δA_poly =
        (if N = 0 then (generationPlus (a.input p) r, generationMinus (a.input p) r) else 0) -
          trialCoefficientRecord g_trial (N + 1) r := by
      have h1 : d5Record (r + 2) (Submodule.Quotient.mk ⟨δA_poly, hmem⟩) = d5Record (r + 2) (Δc r) :=
        congrArg (d5Record (r + 2)) hclass
      rw [hsym.2.2.1 ⟨δA_poly, hmem⟩] at h1
      have h2 : d5Record (r + 2) (Δc r) =
          (if N = 0 then (generationPlus (a.input p) r, generationMinus (a.input p) r) else 0) -
            trialCoefficientRecord g_trial (N + 1) r :=
        (hsym.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 _ (hSchRead (r + 2) (by omega)).2 _).2.1
      exact h1.trans h2
    -- Compute `[ε^{N+1}]` of `germPlusRecord` / `germMinusRecord` of `g_next` and combine with orders `≤ N`!
    intro a₁ j
    have hR_rec := hInv.1.1.2.2.2.2.2.2 r a₁ j
    have hlin_param : ∀ (c : ℂ) (k : ℕ), k ≤ N + 1 →
        jetCoeff (N + 1) (parameter (N + 1) * algebraMap ℂ (JetAlgebra (N + 1)) c) k =
          if k = 1 then c else 0 := fun c k _hk => by
      rw [mul_comm, ← Algebra.smul_def, (C_5_jet_coeff_basic (N + 1)).2.1]
      have hp1 := (C_5_jet_coeff_basic (N + 1)).2.2.2.2.1 1 k (Nat.succ_le_succ (Nat.zero_le N))
      rw [pow_one] at hp1; rw [hp1]
      by_cases hk1 : k = 1 <;> simp [hk1]
    have hlow_coeff : ∀ (c : ℂ) (k : ℕ), k ≤ N →
        jetCoeff N (parameter N * algebraMap ℂ (JetAlgebra N) c) k = if k = 1 then c else 0 := fun c k hk => by
      rw [mul_comm, ← Algebra.smul_def, (C_5_jet_coeff_basic N).2.1]
      cases N with
      | zero =>
        have hk0 : k = 0 := Nat.eq_zero_of_le_zero hk
        subst hk0
        have hp0 : parameter 0 = 0 := by simpa only [Nat.zero_add, pow_one] using parameter_pow_succ 0
        rw [hp0, show (0 : JetAlgebra 0) = algebraMap ℂ (JetAlgebra 0) 0 from (map_zero _).symm,
          (C_5_jet_coeff_basic 0).2.2.2.1]; simp
      | succ m =>
        have hp1 := (C_5_jet_coeff_basic (m + 1)).2.2.2.2.1 1 k (Nat.succ_le_succ (Nat.zero_le m))
        rw [pow_one] at hp1; rw [hp1]
        by_cases hk1 : k = 1 <;> simp [hk1]
    have htrial_read : residuePlusComp r (trialCoefficientRecord g_trial (N + 1) r).1 a₁ j =
        trialPlusCoefficient g_trial (N + 1) r a₁ j ∧
        residueMinusComp r (trialCoefficientRecord g_trial (N + 1) r).2 a₁ j =
        trialMinusCoefficient g_trial (N + 1) r a₁ j := by
      constructor
      · by_cases h : a₁ ≤ r + 4 ∧ j ≤ r
        · simpa only [residuePlusComp, h, and_self, ↓reduceDIte, trialCoefficientRecord] using
            Spinor.mixedComponent_inverse ℂ (r + 4) r (fun ij => trialPlusCoefficient g_trial (N + 1) r ij.1 ij.2)
              ⟨a₁, Nat.lt_succ_of_le h.1⟩ ⟨j, Nat.lt_succ_of_le h.2⟩
        · simp [residuePlusComp, trialPlusCoefficient, h, ampTaylorCoeff]
      · by_cases h : a₁ ≤ r ∧ j ≤ r + 4
        · simpa only [residueMinusComp, h, and_self, ↓reduceDIte, trialCoefficientRecord] using
            Spinor.mixedComponent_inverse ℂ r (r + 4) (fun ij => trialMinusCoefficient g_trial (N + 1) r ij.1 ij.2)
              ⟨a₁, Nat.lt_succ_of_le h.1⟩ ⟨j, Nat.lt_succ_of_le h.2⟩
        · simp [residueMinusComp, trialMinusCoefficient, h, ampTaylorCoeff]
    -- Helper: `ampTaylorCoeff (f - g) (N + 1) = ampTaylorCoeff f (N + 1) - ampTaylorCoeff g (N + 1)` for analytic `f, g`
    have hcoeff_sub : ∀ {f₁ f₂ : ℂ → ℂ}, AnalyticAt ℂ f₁ 0 → AnalyticAt ℂ f₂ 0 →
        ampTaylorCoeff (fun ε => f₁ ε - f₂ ε) (N + 1) = ampTaylorCoeff f₁ (N + 1) - ampTaylorCoeff f₂ (N + 1) :=
      fun {f₁ f₂} hf₁ hf₂ => by
        have hj := ft14j_jetTrunc_sub (N + 1) hf₁ hf₂
        have hc := congrArg (fun x => jetCoeff (N + 1) x (N + 1)) hj
        rw [C_6_jet_coeff_trunc_formula, sub_eq_add_neg, (C_5_jet_coeff_basic (N + 1)).1,
          show -jetTrunc (N + 1) f₂ = (-1 : ℂ) • jetTrunc (N + 1) f₂ from by simp,
          (C_5_jet_coeff_basic (N + 1)).2.1, C_6_jet_coeff_trunc_formula, C_6_jet_coeff_trunc_formula] at hc
        simp only [le_rfl, ↓reduceIte] at hc
        linear_combination hc
    have hg_trial_ana : ∀ a₁ b₁ : Index, AnalyticAt ℂ (fun p' : ℂ × MPt => g_trial p'.1 p'.2 a₁ b₁) (0, 0) :=
      fun a₁ b₁ => by
        have hsq : AnalyticAt ℂ (fun p' : ℂ × MPt => d_base p'.1 p'.2 ^ 2) (0, 0) :=
          (hd_base_ana 0 (mem_ball_self hrpt_n)).pow 2
        exact (hsq.fun_inv (by rw [hd_base0 0 (mem_ball_self hrpt_n)]; norm_num)).fun_mul
          (hAt_ana 0 (mem_ball_self hrpt_n) a₁ b₁)
    have hg_trial0 : g_trial 0 0 = FixedTangent.metric := by
      ext c d; change (d_base 0 0 ^ 2)⁻¹ * A_t 0 0 c d = FixedTangent.metric c d
      rw [hd_base0 0 (mem_ball_self hrpt_n), hAt0 0 (mem_ball_self hrpt_n)]; simp
    have hΛ_trial_ana : AnalyticAt ℂ (fun ε => generationEinsteinTrace (g_trial ε) 0) 0 :=
      AnalyticAt.comp (g := fun p' : ℂ × MPt => generationEinsteinTrace (g_trial p'.1) p'.2)
        (f := fun ε => (ε, (0 : MPt)))
        (s6_ricci_trace_joint_analyticAt hg_trial_ana (by rw [hg_trial0]; exact s6_eta_det)).2
        (analyticAt_id.prod analyticAt_const)
    have hΛa_rec : AnalyticAt ℂ (fun ε : ℂ => ε * a.label p) 0 :=
      analyticAt_id.fun_mul analyticAt_const
    have hRecNextA := s6_germRecordComp_analyticAt (hg_next_ana 0 (mem_ball_self hrpt_n))
      (by rw [hg_next0 0 (mem_ball_self hrpt_n)]; exact s6_eta_det) hΛa_rec r a₁ j
    have hRecTrialA := s6_germRecordComp_analyticAt hg_trial_ana
      (by rw [hg_trial0]; exact s6_eta_det) hΛ_trial_ana r a₁ j
    constructor
    · apply (C_5_jet_coeff_basic (N + 1)).2.2.2.2.2; intro k hk
      rw [C_6_jet_coeff_trunc_formula, hlin_param _ k hk]; simp only [hk, ↓reduceIte]
      by_cases hkeq : k = N + 1
      · subst hkeq
        have hsh : ampTaylorCoeff (fun ε =>
            residuePlusComp r (germPlusRecord (ε * a.label p) (g_next ε) r) a₁ j -
            residuePlusComp r (germPlusRecord (generationEinsteinTrace (g_trial ε) 0) (g_trial ε) r) a₁ j) (N + 1) =
            residuePlusComp r (d5RecordFun r δA_poly).1 a₁ j := (hConf a₁ j).1.2
        have hsub := hcoeff_sub hRecNextA.1 hRecTrialA.1
        have hrec_p : residuePlusComp r (d5RecordFun r δA_poly).1 a₁ j =
            (if N = 0 then residuePlusComp r (generationPlus (a.input p) r) a₁ j else 0) -
              trialPlusCoefficient g_trial (N + 1) r a₁ j := by
          rw [hRec_shift, ← htrial_read.1]
          by_cases h : a₁ ≤ r + 4 ∧ j ≤ r
          · simp only [residuePlusComp, h, and_self, ↓reduceDIte, Prod.fst_sub, map_sub]
            cases N <;> simp
          · simp [residuePlusComp, h]
        have hval : ampTaylorCoeff (fun ε => residuePlusComp r (germPlusRecord (ε * a.label p) (g_next ε) r) a₁ j) (N + 1) =
            if N = 0 then residuePlusComp r (generationPlus (a.input p) r) a₁ j else 0 := by
          have ht : ampTaylorCoeff (fun ε => residuePlusComp r (germPlusRecord (generationEinsteinTrace (g_trial ε) 0) (g_trial ε) r) a₁ j) (N + 1) =
              trialPlusCoefficient g_trial (N + 1) r a₁ j := rfl
          linear_combination hsh - hsub + hrec_p + ht
        rw [hval]; cases N <;> simp
      · have hkN : k ≤ N := by omega
        have h1 := congrArg (fun x => jetCoeff N x k) ((hRec_low a₁ j).1.1.trans hR_rec.1)
        rw [C_6_jet_coeff_trunc_formula, hlow_coeff _ k hkN] at h1
        simpa only [hkN, ↓reduceIte] using h1
    · apply (C_5_jet_coeff_basic (N + 1)).2.2.2.2.2; intro k hk
      rw [C_6_jet_coeff_trunc_formula, hlin_param _ k hk]; simp only [hk, ↓reduceIte]
      by_cases hkeq : k = N + 1
      · subst hkeq
        have hsh : ampTaylorCoeff (fun ε =>
            residueMinusComp r (germMinusRecord (ε * a.label p) (g_next ε) r) a₁ j -
            residueMinusComp r (germMinusRecord (generationEinsteinTrace (g_trial ε) 0) (g_trial ε) r) a₁ j) (N + 1) =
            residueMinusComp r (d5RecordFun r δA_poly).2 a₁ j := (hConf a₁ j).2.2
        have hsub := hcoeff_sub hRecNextA.2 hRecTrialA.2
        have hrec_m : residueMinusComp r (d5RecordFun r δA_poly).2 a₁ j =
            (if N = 0 then residueMinusComp r (generationMinus (a.input p) r) a₁ j else 0) -
              trialMinusCoefficient g_trial (N + 1) r a₁ j := by
          rw [hRec_shift, ← htrial_read.2]
          by_cases h : a₁ ≤ r ∧ j ≤ r + 4
          · simp only [residueMinusComp, h, and_self, ↓reduceDIte, Prod.snd_sub, map_sub]
            cases N <;> simp
          · simp [residueMinusComp, h]
        have hval : ampTaylorCoeff (fun ε => residueMinusComp r (germMinusRecord (ε * a.label p) (g_next ε) r) a₁ j) (N + 1) =
            if N = 0 then residueMinusComp r (generationMinus (a.input p) r) a₁ j else 0 := by
          have ht : ampTaylorCoeff (fun ε => residueMinusComp r (germMinusRecord (generationEinsteinTrace (g_trial ε) 0) (g_trial ε) r) a₁ j) (N + 1) =
              trialMinusCoefficient g_trial (N + 1) r a₁ j := rfl
          linear_combination hsh - hsub + hrec_m + ht
        rw [hval]; cases N <;> simp
      · have hkN : k ≤ N := by omega
        have h1 := congrArg (fun x => jetCoeff N x k) ((hRec_low a₁ j).2.1.trans hR_rec.2)
        rw [C_6_jet_coeff_trunc_formula, hlow_coeff _ k hkN] at h1
        simpa only [hkN, ↓reduceIte] using h1
  -- 5. Conclusion (3): Marked Gram at `x = 0` via `hMarkedGram : FT13MarkedGramSpec`!
  have hGram : ∀ a₁ b₁ : Index,
      jetTrunc (N + 1) (fun ε => g_next ε 0 a₁ b₁) = metricOver (JetAlgebra (N + 1)) a₁ b₁ := by
    have hMG := hMarkedGram next hP hGraph_n hCorr.2.2.2.2.1 hNorm4_n
    have hd_next0_eq : ∀ ε : ℂ, d_next ε 0 = d_pre ε 0 := fun ε => by
      dsimp only [d_next]
      have hm0 : metricPair FixedTangent.metric (0 : MPt) (0 : MPt) = 0 := by simp [metricPair]
      rw [hm0, mul_zero, mul_zero, add_zero]
    have hd_pre0_jt : jetTrunc (N + 1) (fun ε => d_pre ε 0) = 1 := by
      rw [← (hDen_pre 0 (mem_ball_self hrpt_n)).2.2]
      change den_pre 0 = 1
      rw [hDen0, hInv.1.1.2.2.2.2.1]
      exact s6_jetCoeffLift_one N
    have hd_pA : AnalyticAt ℂ (fun ε => d_pre ε 0) 0 :=
      AnalyticAt.comp (g := fun p' : ℂ × MPt => d_pre p'.1 p'.2) (f := fun ε => (ε, (0 : MPt)))
        (hd_pre_ana 0 (mem_ball_self hrpt_n)) (analyticAt_id.prod analyticAt_const)
    have hd_p_sq : AnalyticAt ℂ (fun ε => d_pre ε 0 ^ 2) 0 := hd_pA.pow 2
    have hAn0_e : ∀ a₁ b₁, AnalyticAt ℂ (fun ε => A_n ε 0 a₁ b₁) 0 := fun a₁ b₁ =>
      AnalyticAt.comp (g := fun p' : ℂ × MPt => A_n p'.1 p'.2 a₁ b₁) (f := fun ε => (ε, (0 : MPt)))
        (hAn_ana 0 (mem_ball_self hrpt_n) a₁ b₁) (analyticAt_id.prod analyticAt_const)
    have hd2_1 : jetTrunc (N + 1) (fun ε => (d_pre ε 0 ^ 2)⁻¹) = 1 := by
      have h1 : jetTrunc (N + 1) (fun ε => d_pre ε 0 ^ 2) = 1 := by
        have e : (fun ε => d_pre ε 0 ^ 2) = fun ε => d_pre ε 0 * d_pre ε 0 := funext fun _ => pow_two _
        rw [e, ft14j_jetTrunc_mul (N + 1) hd_pA hd_pA, hd_pre0_jt, mul_one]
      have hi := ft14j_jetTrunc_inv_congr (N + 1) hd_p_sq analyticAt_const
        (by rw [hd_pre0 0 (mem_ball_self hrpt_n)]; norm_num) (h1.trans (ft14j_jetTrunc_one (N + 1)).symm)
      simpa only [inv_one, ft14j_jetTrunc_one] using hi
    intro a₁ b₁
    have e : (fun ε => g_next ε 0 a₁ b₁) = fun ε => (d_pre ε 0 ^ 2)⁻¹ * A_n ε 0 a₁ b₁ := funext fun ε => by
      change (d_next ε 0 ^ 2)⁻¹ * A_n ε 0 a₁ b₁ = _; rw [hd_next0_eq ε]
    rw [e, ft14j_jetTrunc_mul (N + 1) (hd_p_sq.fun_inv (by rw [hd_pre0 0 (mem_ball_self hrpt_n)]; norm_num))
      (hAn0_e a₁ b₁), hd2_1, one_mul]
    exact hMG a₁ b₁
  exact ⟨hEin, hRec, hGram⟩

@[expose] public section

theorem S_5_ft14_step_s6_unconditional_v1_v1
    (h_1 : T_5_jet_coeff_basic)
    (h_2 : T_5_jet_lift)
    (h_3 : T_5_poly_pderiv_hom)
    (h_4 : T_5_symbol_correction)
    (h_5 : T_6_amp_coeff_spatial_deriv)
    (h_6 : T_6_jet_coeff_trunc_formula)
    (h_7 : T_6_jet_trunc_lift)
    (h_8 : T_6_jet_trunc_residue)
    (h_9 : T_6_jet_trunc_truncate)
    (h_10 : T_holo_osgood)
    (h_11 : T_5_ft5_nine_density_v1)
    (h_12 : T_5_ft14_step_jet_calculus_v1)
    (h_13 : T_5_ft14_fixed_presentation_v1)
    (h_14 : T_5_ft13_marked_gram_coboundary_v1)
    (h_15 : T_5_ft13_linearized_curvature_v1)
    (h_16 : T_5_ft13_eikonal_linearize_v1)
    (h_17 : T_5_ft13_contact_to_metric_v1) :
    T_5_ft14_step_s6_unconditional_v1 := by
  have : FT14StepS6Hyp T_5_jet_coeff_basic := ⟨h_1⟩
  have : FT14StepS6Hyp T_5_jet_lift := ⟨h_2⟩
  have : FT14StepS6Hyp T_5_poly_pderiv_hom := ⟨h_3⟩
  have : FT14StepS6Hyp T_5_symbol_correction := ⟨h_4⟩
  have : FT14StepS6Hyp T_6_amp_coeff_spatial_deriv := ⟨h_5⟩
  have : FT14StepS6Hyp T_6_jet_coeff_trunc_formula := ⟨h_6⟩
  have : FT14StepS6Hyp T_6_jet_trunc_lift := ⟨h_7⟩
  have : FT14StepS6Hyp T_6_jet_trunc_residue := ⟨h_8⟩
  have : FT14StepS6Hyp T_6_jet_trunc_truncate := ⟨h_9⟩
  have : FT14StepS6Hyp T_holo_osgood := ⟨h_10⟩
  have : FT14StepS6Hyp T_5_ft5_nine_density_v1 := ⟨h_11⟩
  have : FT14StepS6Hyp T_5_ft14_step_jet_calculus_v1 := ⟨h_12⟩
  have : FT14StepS6Hyp T_5_ft14_fixed_presentation_v1 := ⟨h_13⟩
  have : FT14StepS6Hyp T_5_ft13_marked_gram_coboundary_v1 := ⟨h_14⟩
  have : FT14StepS6Hyp T_5_ft13_linearized_curvature_v1 := ⟨h_15⟩
  have : FT14StepS6Hyp T_5_ft13_eikonal_linearize_v1 := ⟨h_16⟩
  have : FT14StepS6Hyp T_5_ft13_contact_to_metric_v1 := ⟨h_17⟩
  have hMG : FT13MarkedGramSpec := by
    intro N P S r_pt r_dir ρ₀ hP hGraph hCG hNorm4
    exact (ft13_marked_gram_of_cubic_gauge S hP hGraph hCG hNorm4).2
  have hGen : ∀ {k : ℕ} (P : GenerationPresentation) (R_guard : ℝ≥0) (a : GenerationInput k),
      IsGenerationPresentation P →
      (∀ lower : C1HomogeneousPartial,
        P.liftCorrection = (appendixCGuardedC1Presentation P lower R_guard).liftCorrection) →
      FT14StepS6MetricSupply P (R_guard : ℝ) a := fun P R_guard a hP hLift =>
    ft13_stepS6MetricSupply_of_markedGram P R_guard a hP (hLift C_5_poly_pderiv_hom) hMG
  refine ⟨hGen, fun a _ => ?_⟩
  have h3 : ((3 : ℝ≥0) : ℝ) = (3 : ℝ) := by norm_num
  have hS6 := hGen ft14MainPresentation 3 a ft14_mainPresentation_s4_inputs.1 ft14_mainPresentation_s4_inputs.2.2.2.1
  rwa [h3] at hS6

end

end ProjectiveTwistorEinsteinGerms.Cards

end
