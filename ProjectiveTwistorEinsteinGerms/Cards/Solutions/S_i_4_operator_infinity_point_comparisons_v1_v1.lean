module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_i_4_operator_infinity_point_comparisons_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_f_1_local_model_and_finite_descent_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_f_3_fixed_quantization_and_sky_points_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_f_6_analytic_descent_and_finite_comp_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_f_7_finite_comparison_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_1_mixed_bracket_nonclosure
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_1_obstruction_nonzero
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_2_mixed_einstein_defect_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_5_fixed_source_projection_obstruction_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_3_1_residue_correspondence
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_i_3_projective_infinity_tractor_equivalence_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_i_3_spin_local_twistor_algebra_and_lorentz_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_i_1_preadmission_reduction_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_5_trial_clock_correction_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_5_d9_executed_finite_trial_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_weighted_h1_equiv
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_9_fixed_rule_uniform_transcript_v2
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_3_fixed_shared_normalized_three_edges_v2
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_3_family_moving_three_edges_jets_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_d_1_passive_base_complete_family_and_classifying_v3
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_g_3_moving_modules_and_framing_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_rooted_comparison_assembly_and_id_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_rooted_op_intertwiner_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_rooted_faithfulness_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_real_structure_transport_v1
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NormNum

/-!
# Proof of Theorem I.4 (`S_i_4_operator_infinity_point_comparisons_v1_v1`)

Couples the 24 closed F/G/H/I/D.1/3.1/5/9.1–9.5 theorems (without importing `T_9_10_*` or `T_2_4_*`)
to prove the hardened `T_i_4_operator_infinity_point_comparisons_v1` with zero `S_extra_defs`,
zero warnings, and strictly `[propext, Classical.choice, Quot.sound]`.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology BigOperators Matrix TensorProduct

private theorem i4_analyticAt_apply {n : ℕ} (k : Fin n) (x : Fin n → ℂ) :
    AnalyticAt ℂ (fun y : Fin n → ℂ => y k) x :=
  (ContinuousLinearMap.proj (R := ℂ) k).analyticAt x

private theorem i4_p95NegWitness_analyticOnNhd :
    AnalyticOnNhd ℂ p95NegWitness {y : P9Base | y 2 ≠ 0} := by
  intro y hy
  exact ((i4_analyticAt_apply 0 y).pow 4).div (i4_analyticAt_apply 2 y) hy

private theorem i4_p9PosChart_analyticAt (x : P9Pt) : AnalyticAt ℂ p9PosChart x := by
  let L : P9Pt →ₗ[ℂ] P9Base :=
    { toFun := p9PosChart
      map_add' := fun u v => by ext i; fin_cases i <;> rfl
      map_smul' := fun c u => by ext i; fin_cases i <;> rfl }
  exact L.toContinuousLinearMap.analyticAt x

private theorem i4_hPlus_analyticOnNhd (U : Set P9Pt) (hUsub : U ⊆ p9Overlap) :
    AnalyticOnNhd ℂ (p9PosLift p95NegWitness) U := by
  intro x hx
  have hx4 : (p9PosChart x) 2 ≠ 0 := (hUsub hx).2
  have hDF : ∀ i : Fin 3, AnalyticAt ℂ (p9BaseD i p95NegWitness) (p9PosChart x) := fun i => by
    have hEv : AnalyticAt ℂ (fun L : P9Base →L[ℂ] ℂ => L (Pi.single i 1))
        (fderiv ℂ p95NegWitness (p9PosChart x)) :=
      (ContinuousLinearMap.apply ℂ ℂ (Pi.single i (1 : ℂ) : P9Base)).analyticAt _
    exact hEv.comp (i4_p95NegWitness_analyticOnNhd.fderiv (p9PosChart x) hx4)
  exact ((hDF 1).comp (i4_p9PosChart_analyticAt x)).sub
    ((i4_analyticAt_apply 2 x).mul ((hDF 0).comp (i4_p9PosChart_analyticAt x)))

private theorem i4_hMinus_analyticOnNhd
    (hEq : ∀ x ∈ p9Overlap, p9NegLift p95NegWitness x = -4 * x 4 * p95A x ^ 3 / x 2)
    (U : Set P9Pt) (hU : IsOpen U) (hUsub : U ⊆ p9Overlap) :
    AnalyticOnNhd ℂ (p9NegLift p95NegWitness) U := by
  intro x hx
  have hA : AnalyticAt ℂ p95A x :=
    ((i4_analyticAt_apply 0 x).add ((i4_analyticAt_apply 2 x).mul (i4_analyticAt_apply 1 x))).add
      ((i4_analyticAt_apply 4 x).mul (i4_analyticAt_apply 3 x))
  have hRat : AnalyticAt ℂ (fun y : P9Pt => -4 * y 4 * p95A y ^ 3 / y 2) x :=
    (((analyticAt_const.mul (i4_analyticAt_apply 4 x)).mul (hA.pow 3)).div
      (i4_analyticAt_apply 2 x) (hUsub hx).1)
  exact hRat.congr (Filter.eventuallyEq_of_mem (hU.mem_nhds hx) (fun y hy => (hEq y (hUsub hy)).symm))

private theorem i4_f1NegDualMode_p95 : f1NegDualMode p95NegArray 0 0 0 = p95NegWitness := by
  funext y
  simp [f1NegDualMode, p95NegArray, p95NegWitness]
  norm_num

private theorem i4_f1NegPartialSum_p95 (q : F1PhasePt) :
    f1NegSourcePartialSum p95NegArray 0 q = f1NegSourceMode p95NegArray 0 0 0 q := by
  simp [f1NegSourcePartialSum, Finset.sum_range_succ, f1NegSourceMode, p95NegArray]

private theorem i4_phaseToContact_overlap_mem {q : F1PhasePt}
    (hq0 : q ∈ f1ConicSector) (hqov : f1PhaseToContact q ∈ p9Overlap) :
    q ∈ {r : F1PhasePt | r.2 0 ≠ 0 ∧ r.2 1 ≠ 0} := by
  refine ⟨hq0, ?_⟩
  have hq2 : q.2 1 / q.2 0 ≠ 0 := by simpa [f1PhaseToContact] using hqov.1
  intro h0
  simp [h0] at hq2

/-! ### Helpers for D1: Genuine `N = 3` Pure Skew-Lift Moyal Discrepancy -/

private theorem i4_f1ConicSector_isOpen : IsOpen f1ConicSector :=
  isOpen_ne_fun ((continuous_apply 0).comp continuous_snd) continuous_const

private theorem i4_f1ConicSector_isConic : f1IsConic f1ConicSector := by
  intro q hq c hc
  exact mul_ne_zero hc hq

private theorem i4_analyticOnNhd_congr {f g : F1PhasePt → ℂ}
    (hf : AnalyticOnNhd ℂ f f1ConicSector) (hfg : ∀ q ∈ f1ConicSector, f q = g q) :
    AnalyticOnNhd ℂ g f1ConicSector :=
  fun q hq => (hf q hq).congr (Filter.eventuallyEq_of_mem (i4_f1ConicSector_isOpen.mem_nhds hq) hfg)

private theorem i4_f1DY_congr {f g : F1PhasePt → ℂ} (i : Fin 3)
    (hfg : ∀ q ∈ f1ConicSector, f q = g q) :
    ∀ q ∈ f1ConicSector, f1DY i f q = f1DY i g q := by
  intro q hq
  have hEv : f =ᶠ[𝓝 q] g := Filter.eventuallyEq_of_mem (i4_f1ConicSector_isOpen.mem_nhds hq) hfg
  simp [f1DY, hEv.fderiv_eq]

private theorem i4_f1DP_congr {f g : F1PhasePt → ℂ} (i : Fin 3)
    (hfg : ∀ q ∈ f1ConicSector, f q = g q) :
    ∀ q ∈ f1ConicSector, f1DP i f q = f1DP i g q := by
  intro q hq
  have hEv : f =ᶠ[𝓝 q] g := Filter.eventuallyEq_of_mem (i4_f1ConicSector_isOpen.mem_nhds hq) hfg
  simp [f1DP, hEv.fderiv_eq]

private theorem i4_f1DY_iter_congr {f g : F1PhasePt → ℂ} (i : Fin 3) (k : ℕ)
    (hfg : ∀ q ∈ f1ConicSector, f q = g q) :
    ∀ q ∈ f1ConicSector, (f1DY i)^[k] f q = (f1DY i)^[k] g q := by
  induction k with
  | zero => exact hfg
  | succ k ih =>
    intro q hq
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact i4_f1DY_congr i ih q hq

private theorem i4_f1DP_iter_congr {f g : F1PhasePt → ℂ} (i : Fin 3) (k : ℕ)
    (hfg : ∀ q ∈ f1ConicSector, f q = g q) :
    ∀ q ∈ f1ConicSector, (f1DP i)^[k] f q = (f1DP i)^[k] g q := by
  induction k with
  | zero => exact hfg
  | succ k ih =>
    intro q hq
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact i4_f1DP_congr i ih q hq

private theorem i4_f1IterY_congr {f g : F1PhasePt → ℂ} (α : Fin 3 → ℕ)
    (hfg : ∀ q ∈ f1ConicSector, f q = g q) :
    ∀ q ∈ f1ConicSector, f1IterY α f q = f1IterY α g q := by
  unfold f1IterY
  exact i4_f1DY_iter_congr 2 (α 2) (i4_f1DY_iter_congr 1 (α 1) (i4_f1DY_iter_congr 0 (α 0) hfg))

private theorem i4_f1IterP_congr {f g : F1PhasePt → ℂ} (α : Fin 3 → ℕ)
    (hfg : ∀ q ∈ f1ConicSector, f q = g q) :
    ∀ q ∈ f1ConicSector, f1IterP α f q = f1IterP α g q := by
  unfold f1IterP
  exact i4_f1DP_iter_congr 2 (α 2) (i4_f1DP_iter_congr 1 (α 1) (i4_f1DP_iter_congr 0 (α 0) hfg))

private theorem i4_f1DY_zero (i : Fin 3) :
    ∀ q ∈ f1ConicSector, f1DY i (fun _ => (0 : ℂ)) q = 0 := by
  intro q _; simp [f1DY]

private theorem i4_f1DP_zero (i : Fin 3) :
    ∀ q ∈ f1ConicSector, f1DP i (fun _ => (0 : ℂ)) q = 0 := by
  intro q _; simp [f1DP]

private theorem i4_f1DY_iter_zero (i : Fin 3) (k : ℕ) :
    ∀ q ∈ f1ConicSector, (f1DY i)^[k] (fun _ => (0 : ℂ)) q = 0 := by
  induction k with
  | zero => intro q _; rfl
  | succ k ih =>
    intro q hq
    rw [Function.iterate_succ_apply', i4_f1DY_congr i ih q hq]
    exact i4_f1DY_zero i q hq

private theorem i4_f1DP_iter_zero (i : Fin 3) (k : ℕ) :
    ∀ q ∈ f1ConicSector, (f1DP i)^[k] (fun _ => (0 : ℂ)) q = 0 := by
  induction k with
  | zero => intro q _; rfl
  | succ k ih =>
    intro q hq
    rw [Function.iterate_succ_apply', i4_f1DP_congr i ih q hq]
    exact i4_f1DP_zero i q hq

private theorem i4_f1IterY_zero (α : Fin 3 → ℕ) :
    ∀ q ∈ f1ConicSector, f1IterY α (fun _ => (0 : ℂ)) q = 0 := by
  intro q hq
  unfold f1IterY
  rw [i4_f1DY_iter_congr 2 (α 2) (i4_f1DY_iter_congr 1 (α 1) (i4_f1DY_iter_zero 0 (α 0))) q hq]
  rw [i4_f1DY_iter_congr 2 (α 2) (i4_f1DY_iter_zero 1 (α 1)) q hq]
  exact i4_f1DY_iter_zero 2 (α 2) q hq

private theorem i4_f1IterP_zero (α : Fin 3 → ℕ) :
    ∀ q ∈ f1ConicSector, f1IterP α (fun _ => (0 : ℂ)) q = 0 := by
  intro q hq
  unfold f1IterP
  rw [i4_f1DP_iter_congr 2 (α 2) (i4_f1DP_iter_congr 1 (α 1) (i4_f1DP_iter_zero 0 (α 0))) q hq]
  rw [i4_f1DP_iter_congr 2 (α 2) (i4_f1DP_iter_zero 1 (α 1)) q hq]
  exact i4_f1DP_iter_zero 2 (α 2) q hq

private theorem i4_f1DY_analytic (i : Fin 3) {f : F1PhasePt → ℂ}
    (hf : AnalyticOnNhd ℂ f f1ConicSector) :
    AnalyticOnNhd ℂ (f1DY i f) f1ConicSector := by
  intro q hq
  exact ((ContinuousLinearMap.apply ℂ ℂ (Pi.single i (1 : ℂ), (0 : F1Coord))).analyticAt _).comp
    (hf.fderiv q hq)

private theorem i4_f1DP_analytic (i : Fin 3) {f : F1PhasePt → ℂ}
    (hf : AnalyticOnNhd ℂ f f1ConicSector) :
    AnalyticOnNhd ℂ (f1DP i f) f1ConicSector := by
  intro q hq
  exact ((ContinuousLinearMap.apply ℂ ℂ ((0 : F1Coord), Pi.single i (1 : ℂ))).analyticAt _).comp
    (hf.fderiv q hq)

private theorem i4_f1DY_iter_analytic (i : Fin 3) (k : ℕ) {f : F1PhasePt → ℂ}
    (hf : AnalyticOnNhd ℂ f f1ConicSector) :
    AnalyticOnNhd ℂ ((f1DY i)^[k] f) f1ConicSector := by
  induction k with
  | zero => exact hf
  | succ k ih =>
    rw [Function.iterate_succ']
    exact i4_f1DY_analytic i ih

private theorem i4_f1DP_iter_analytic (i : Fin 3) (k : ℕ) {f : F1PhasePt → ℂ}
    (hf : AnalyticOnNhd ℂ f f1ConicSector) :
    AnalyticOnNhd ℂ ((f1DP i)^[k] f) f1ConicSector := by
  induction k with
  | zero => exact hf
  | succ k ih =>
    rw [Function.iterate_succ']
    exact i4_f1DP_analytic i ih

private theorem i4_f1IterY_add (α : Fin 3 → ℕ) {f g : F1PhasePt → ℂ}
    (hf : AnalyticOnNhd ℂ f f1ConicSector) (hg : AnalyticOnNhd ℂ g f1ConicSector) :
    ∀ q ∈ f1ConicSector, f1IterY α (fun w => f w + g w) q = f1IterY α f q + f1IterY α g q := by
  have step : ∀ (i : Fin 3) (k : ℕ) {u v : F1PhasePt → ℂ},
      AnalyticOnNhd ℂ u f1ConicSector → AnalyticOnNhd ℂ v f1ConicSector →
      ∀ q ∈ f1ConicSector, (f1DY i)^[k] (fun w => u w + v w) q = (f1DY i)^[k] u q + (f1DY i)^[k] v q := by
    intro i k u v hu hv
    induction k with
    | zero => intro q _; rfl
    | succ k ih =>
      intro q hq
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_succ_apply']
      rw [i4_f1DY_congr i ih q hq]
      have h1 := ((i4_f1DY_iter_analytic i k hu) q hq).differentiableAt.hasFDerivAt
      have h2 := ((i4_f1DY_iter_analytic i k hv) q hq).differentiableAt.hasFDerivAt
      have h12 : HasFDerivAt (fun w => (f1DY i)^[k] u w + (f1DY i)^[k] v w)
          (fderiv ℂ ((f1DY i)^[k] u) q + fderiv ℂ ((f1DY i)^[k] v) q) q := h1.add h2
      simp [f1DY, h12.fderiv]
  intro q hq
  unfold f1IterY
  have h0 := step 0 (α 0) hf hg
  have h1 := step 1 (α 1) (i4_f1DY_iter_analytic 0 (α 0) hf) (i4_f1DY_iter_analytic 0 (α 0) hg)
  have h2 := step 2 (α 2) (i4_f1DY_iter_analytic 1 (α 1) (i4_f1DY_iter_analytic 0 (α 0) hf))
    (i4_f1DY_iter_analytic 1 (α 1) (i4_f1DY_iter_analytic 0 (α 0) hg))
  rw [i4_f1DY_iter_congr 2 (α 2) (i4_f1DY_iter_congr 1 (α 1) h0) q hq]
  rw [i4_f1DY_iter_congr 2 (α 2) h1 q hq]
  exact h2 q hq

private theorem i4_f1IterP_add (α : Fin 3 → ℕ) {f g : F1PhasePt → ℂ}
    (hf : AnalyticOnNhd ℂ f f1ConicSector) (hg : AnalyticOnNhd ℂ g f1ConicSector) :
    ∀ q ∈ f1ConicSector, f1IterP α (fun w => f w + g w) q = f1IterP α f q + f1IterP α g q := by
  have step : ∀ (i : Fin 3) (k : ℕ) {u v : F1PhasePt → ℂ},
      AnalyticOnNhd ℂ u f1ConicSector → AnalyticOnNhd ℂ v f1ConicSector →
      ∀ q ∈ f1ConicSector, (f1DP i)^[k] (fun w => u w + v w) q = (f1DP i)^[k] u q + (f1DP i)^[k] v q := by
    intro i k u v hu hv
    induction k with
    | zero => intro q _; rfl
    | succ k ih =>
      intro q hq
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_succ_apply']
      rw [i4_f1DP_congr i ih q hq]
      have h1 := ((i4_f1DP_iter_analytic i k hu) q hq).differentiableAt.hasFDerivAt
      have h2 := ((i4_f1DP_iter_analytic i k hv) q hq).differentiableAt.hasFDerivAt
      have h12 : HasFDerivAt (fun w => (f1DP i)^[k] u w + (f1DP i)^[k] v w)
          (fderiv ℂ ((f1DP i)^[k] u) q + fderiv ℂ ((f1DP i)^[k] v) q) q := h1.add h2
      simp [f1DP, h12.fderiv]
  intro q hq
  unfold f1IterP
  have h0 := step 0 (α 0) hf hg
  have h1 := step 1 (α 1) (i4_f1DP_iter_analytic 0 (α 0) hf) (i4_f1DP_iter_analytic 0 (α 0) hg)
  have h2 := step 2 (α 2) (i4_f1DP_iter_analytic 1 (α 1) (i4_f1DP_iter_analytic 0 (α 0) hf))
    (i4_f1DP_iter_analytic 1 (α 1) (i4_f1DP_iter_analytic 0 (α 0) hg))
  rw [i4_f1DP_iter_congr 2 (α 2) (i4_f1DP_iter_congr 1 (α 1) h0) q hq]
  rw [i4_f1DP_iter_congr 2 (α 2) h1 q hq]
  exact h2 q hq

private theorem i4_f1IterY_smul (α : Fin 3 → ℕ) (c : ℂ) {f : F1PhasePt → ℂ}
    (hf : AnalyticOnNhd ℂ f f1ConicSector) :
    ∀ q ∈ f1ConicSector, f1IterY α (fun w => c * f w) q = c * f1IterY α f q := by
  have step : ∀ (i : Fin 3) (k : ℕ) {u : F1PhasePt → ℂ},
      AnalyticOnNhd ℂ u f1ConicSector →
      ∀ q ∈ f1ConicSector, (f1DY i)^[k] (fun w => c * u w) q = c * (f1DY i)^[k] u q := by
    intro i k u hu
    induction k with
    | zero => intro q _; rfl
    | succ k ih =>
      intro q hq
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      rw [i4_f1DY_congr i ih q hq]
      have h1 := ((i4_f1DY_iter_analytic i k hu) q hq).differentiableAt.hasFDerivAt
      simp [f1DY, (h1.const_mul c).fderiv]
  intro q hq
  unfold f1IterY
  have h0 := step 0 (α 0) hf
  have h1 := step 1 (α 1) (i4_f1DY_iter_analytic 0 (α 0) hf)
  have h2 := step 2 (α 2) (i4_f1DY_iter_analytic 1 (α 1) (i4_f1DY_iter_analytic 0 (α 0) hf))
  rw [i4_f1DY_iter_congr 2 (α 2) (i4_f1DY_iter_congr 1 (α 1) h0) q hq]
  rw [i4_f1DY_iter_congr 2 (α 2) h1 q hq]
  exact h2 q hq

private theorem i4_f1IterP_smul (α : Fin 3 → ℕ) (c : ℂ) {f : F1PhasePt → ℂ}
    (hf : AnalyticOnNhd ℂ f f1ConicSector) :
    ∀ q ∈ f1ConicSector, f1IterP α (fun w => c * f w) q = c * f1IterP α f q := by
  have step : ∀ (i : Fin 3) (k : ℕ) {u : F1PhasePt → ℂ},
      AnalyticOnNhd ℂ u f1ConicSector →
      ∀ q ∈ f1ConicSector, (f1DP i)^[k] (fun w => c * u w) q = c * (f1DP i)^[k] u q := by
    intro i k u hu
    induction k with
    | zero => intro q _; rfl
    | succ k ih =>
      intro q hq
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      rw [i4_f1DP_congr i ih q hq]
      have h1 := ((i4_f1DP_iter_analytic i k hu) q hq).differentiableAt.hasFDerivAt
      simp [f1DP, (h1.const_mul c).fderiv]
  intro q hq
  unfold f1IterP
  have h0 := step 0 (α 0) hf
  have h1 := step 1 (α 1) (i4_f1DP_iter_analytic 0 (α 0) hf)
  have h2 := step 2 (α 2) (i4_f1DP_iter_analytic 1 (α 1) (i4_f1DP_iter_analytic 0 (α 0) hf))
  rw [i4_f1DP_iter_congr 2 (α 2) (i4_f1DP_iter_congr 1 (α 1) h0) q hq]
  rw [i4_f1DP_iter_congr 2 (α 2) h1 q hq]
  exact h2 q hq

private theorem i4_hasFDerivAt_pow {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : E → ℂ} {f' : E →L[ℂ] ℂ} {x : E} (hf : HasFDerivAt f f' x) :
    ∀ k : ℕ, HasFDerivAt (fun y => f y ^ k) ((((k : ℂ) * f x ^ (k - 1)) : ℂ) • f') x
  | 0 => by
    have h0 : HasFDerivAt (fun _ : E => (1 : ℂ)) (0 : E →L[ℂ] ℂ) x := hasFDerivAt_const (1 : ℂ) x
    convert h0 using 1
    · funext y; simp
    · ext v; simp
  | k + 1 => by
    have ih := i4_hasFDerivAt_pow hf k
    have hmul : HasFDerivAt (fun y => f y ^ k * f y)
        (f x ^ k • f' + f x • ((((k : ℂ) * f x ^ (k - 1)) : ℂ) • f')) x := ih.mul hf
    convert hmul using 1
    · funext y; exact pow_succ (f y) k
    · ext v
      cases k with
      | zero => simp
      | succ m =>
        simp [pow_succ]
        ring

private theorem i4_hasFDerivAt_monom (c : ℂ) (a b n : ℕ) (q : F1PhasePt) (hq : q ∈ f1ConicSector) :
    let hy0' : F1PhasePt →L[ℂ] ℂ := (ContinuousLinearMap.proj (R := ℂ) (0 : Fin 3)).comp (ContinuousLinearMap.fst ℂ F1Coord F1Coord)
    let hp0' : F1PhasePt →L[ℂ] ℂ := (ContinuousLinearMap.proj (R := ℂ) (0 : Fin 3)).comp (ContinuousLinearMap.snd ℂ F1Coord F1Coord)
    let hp1' : F1PhasePt →L[ℂ] ℂ := (ContinuousLinearMap.proj (R := ℂ) (1 : Fin 3)).comp (ContinuousLinearMap.snd ℂ F1Coord F1Coord)
    HasFDerivAt (fun w : F1PhasePt => c * (w.1 0) ^ a * (w.2 1) ^ b / (w.2 0) ^ n)
      (((c * (q.1 0) ^ a * (q.2 1) ^ b) • (-(((q.2 0) ^ n) ^ 2)⁻¹ • (((n : ℂ) * (q.2 0) ^ (n - 1)) • hp0'))) +
       (((q.2 0) ^ n)⁻¹ • ((c * (q.1 0) ^ a) • (((b : ℂ) * (q.2 1) ^ (b - 1)) • hp1') +
         ((q.2 1) ^ b) • (c • (((a : ℂ) * (q.1 0) ^ (a - 1)) • hy0'))))) q := by
  intro hy0' hp0' hp1'
  have hy0 : HasFDerivAt (fun w : F1PhasePt => w.1 0) hy0' q := hy0'.hasFDerivAt
  have hp0 : HasFDerivAt (fun w : F1PhasePt => w.2 0) hp0' q := hp0'.hasFDerivAt
  have hp1 : HasFDerivAt (fun w : F1PhasePt => w.2 1) hp1' q := hp1'.hasFDerivAt
  have hnum : HasFDerivAt (fun w : F1PhasePt => c * (w.1 0) ^ a * (w.2 1) ^ b)
      ((c * (q.1 0) ^ a) • (((b : ℂ) * (q.2 1) ^ (b - 1)) • hp1') +
       ((q.2 1) ^ b) • (c • (((a : ℂ) * (q.1 0) ^ (a - 1)) • hy0'))) q :=
    ((i4_hasFDerivAt_pow hy0 a).const_mul c).mul (i4_hasFDerivAt_pow hp1 b)
  have hinv : HasFDerivAt (fun w : F1PhasePt => ((w.2 0) ^ n)⁻¹)
      (-(((q.2 0) ^ n) ^ 2)⁻¹ • (((n : ℂ) * (q.2 0) ^ (n - 1)) • hp0')) q := by
    have h1 := (hasDerivAt_inv (pow_ne_zero n hq)).comp_hasFDerivAt q (i4_hasFDerivAt_pow hp0 n)
    simpa only [Function.comp_def, neg_smul] using h1
  have hmul : HasFDerivAt (fun w : F1PhasePt => (c * (w.1 0) ^ a * (w.2 1) ^ b) * ((w.2 0) ^ n)⁻¹)
      (((c * (q.1 0) ^ a * (q.2 1) ^ b) • (-(((q.2 0) ^ n) ^ 2)⁻¹ • (((n : ℂ) * (q.2 0) ^ (n - 1)) • hp0'))) +
       (((q.2 0) ^ n)⁻¹ • ((c * (q.1 0) ^ a) • (((b : ℂ) * (q.2 1) ^ (b - 1)) • hp1') +
         ((q.2 1) ^ b) • (c • (((a : ℂ) * (q.1 0) ^ (a - 1)) • hy0'))))) q := hnum.mul hinv
  simpa only [div_eq_mul_inv] using hmul

private theorem i4_monom_analytic (c : ℂ) (a b n : ℕ) :
    AnalyticOnNhd ℂ (fun q : F1PhasePt => c * (q.1 0) ^ a * (q.2 1) ^ b / (q.2 0) ^ n) f1ConicSector := by
  intro q hq
  have hy0 : AnalyticAt ℂ (fun w : F1PhasePt => w.1 0) q :=
    ((ContinuousLinearMap.proj (R := ℂ) (0 : Fin 3)).comp (ContinuousLinearMap.fst ℂ F1Coord F1Coord)).analyticAt q
  have hp0 : AnalyticAt ℂ (fun w : F1PhasePt => w.2 0) q :=
    ((ContinuousLinearMap.proj (R := ℂ) (0 : Fin 3)).comp (ContinuousLinearMap.snd ℂ F1Coord F1Coord)).analyticAt q
  have hp1 : AnalyticAt ℂ (fun w : F1PhasePt => w.2 1) q :=
    ((ContinuousLinearMap.proj (R := ℂ) (1 : Fin 3)).comp (ContinuousLinearMap.snd ℂ F1Coord F1Coord)).analyticAt q
  exact ((analyticAt_const.mul (hy0.pow a)).mul (hp1.pow b)).div (hp0.pow n) (pow_ne_zero n hq)

private theorem i4_f1DY0_monom (c : ℂ) (a b n : ℕ) :
    ∀ q ∈ f1ConicSector,
      f1DY 0 (fun w : F1PhasePt => c * (w.1 0) ^ a * (w.2 1) ^ b / (w.2 0) ^ n) q =
        (c * (a : ℂ)) * (q.1 0) ^ (a - 1) * (q.2 1) ^ b / (q.2 0) ^ n := by
  intro q hq
  have hD := i4_hasFDerivAt_monom c a b n q hq
  rw [f1DY, hD.fderiv]
  simp [div_eq_mul_inv]
  ring

private theorem i4_f1DY_other_monom (c : ℂ) (a b n : ℕ) {i : Fin 3} (hi : i ≠ 0) :
    ∀ q ∈ f1ConicSector,
      f1DY i (fun w : F1PhasePt => c * (w.1 0) ^ a * (w.2 1) ^ b / (w.2 0) ^ n) q = 0 := by
  intro q hq
  have hD := i4_hasFDerivAt_monom c a b n q hq
  rw [f1DY, hD.fderiv]
  simp [Pi.single_eq_of_ne hi.symm]

private theorem i4_f1DP0_monom (c : ℂ) (a b n : ℕ) :
    ∀ q ∈ f1ConicSector,
      f1DP 0 (fun w : F1PhasePt => c * (w.1 0) ^ a * (w.2 1) ^ b / (w.2 0) ^ n) q =
        (-(c * (n : ℂ))) * (q.1 0) ^ a * (q.2 1) ^ b / (q.2 0) ^ (n + 1) := by
  intro q hq
  have hD := i4_hasFDerivAt_monom c a b n q hq
  rw [f1DP, hD.fderiv]
  simp
  cases n with
  | zero => simp
  | succ m =>
    have hq0 : q.2 0 ≠ 0 := hq
    simp only [Nat.add_sub_cancel, pow_succ]
    field_simp [hq0]

private theorem i4_f1DY0_iter_monom (c : ℂ) (a b n : ℕ) :
    ∀ k : ℕ, ∀ q ∈ f1ConicSector,
      (f1DY 0)^[k] (fun w : F1PhasePt => c * (w.1 0) ^ a * (w.2 1) ^ b / (w.2 0) ^ n) q =
        (c * ∏ i ∈ Finset.range k, ((a - i : ℕ) : ℂ)) * (q.1 0) ^ (a - k) * (q.2 1) ^ b / (q.2 0) ^ n
  | 0 => by intro q _; simp
  | k + 1 => by
    intro q hq
    rw [Function.iterate_succ_apply', i4_f1DY_congr 0 (i4_f1DY0_iter_monom c a b n k) q hq]
    rw [i4_f1DY0_monom _ (a - k) b n q hq, Finset.prod_range_succ, Nat.sub_sub]
    ring

private theorem i4_f1DP0_iter_monom (c : ℂ) (a b n : ℕ) :
    ∀ k : ℕ, ∀ q ∈ f1ConicSector,
      (f1DP 0)^[k] (fun w : F1PhasePt => c * (w.1 0) ^ a * (w.2 1) ^ b / (w.2 0) ^ n) q =
        (c * (-1 : ℂ) ^ k * ∏ i ∈ Finset.range k, ((n + i : ℕ) : ℂ)) * (q.1 0) ^ a * (q.2 1) ^ b / (q.2 0) ^ (n + k)
  | 0 => by intro q _; simp
  | k + 1 => by
    intro q hq
    rw [Function.iterate_succ_apply', i4_f1DP_congr 0 (i4_f1DP0_iter_monom c a b n k) q hq]
    rw [i4_f1DP0_monom _ a b (n + k) q hq, Finset.prod_range_succ, pow_succ, show n + (k + 1) = n + k + 1 by omega]
    ring

private theorem i4_f1IterY_monom_ne (c : ℂ) (a b n : ℕ) (α : Fin 3 → ℕ)
    (hα : α 1 ≠ 0 ∨ α 2 ≠ 0) :
    ∀ q ∈ f1ConicSector,
      f1IterY α (fun w : F1PhasePt => c * (w.1 0) ^ a * (w.2 1) ^ b / (w.2 0) ^ n) q = 0 := by
  intro q hq
  unfold f1IterY
  rw [i4_f1DY_iter_congr 2 (α 2) (i4_f1DY_iter_congr 1 (α 1) (i4_f1DY0_iter_monom c a b n (α 0))) q hq]
  rcases hα with h1 | h2
  · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero h1
    have hzero1 : ∀ w ∈ f1ConicSector, (f1DY 1)^[α 1]
        (fun w : F1PhasePt => (c * ∏ i ∈ Finset.range (α 0), ((a - i : ℕ) : ℂ)) *
          (w.1 0) ^ (a - α 0) * (w.2 1) ^ b / (w.2 0) ^ n) w = 0 := by
      intro w hw
      rw [hk, Function.iterate_succ_apply]
      rw [i4_f1DY_iter_congr 1 k (i4_f1DY_other_monom _ _ _ _ (by decide)) w hw]
      exact i4_f1DY_iter_zero 1 k w hw
    rw [i4_f1DY_iter_congr 2 (α 2) hzero1 q hq]
    exact i4_f1DY_iter_zero 2 (α 2) q hq
  · cases h1 : α 1 with
    | zero =>
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero h2
      simp only [Function.iterate_zero, id_eq]
      rw [hk, Function.iterate_succ_apply]
      rw [i4_f1DY_iter_congr 2 k (i4_f1DY_other_monom _ _ _ _ (by decide)) q hq]
      exact i4_f1DY_iter_zero 2 k q hq
    | succ m =>
      have hzero1 : ∀ w ∈ f1ConicSector, (f1DY 1)^[m + 1]
          (fun w : F1PhasePt => (c * ∏ i ∈ Finset.range (α 0), ((a - i : ℕ) : ℂ)) *
            (w.1 0) ^ (a - α 0) * (w.2 1) ^ b / (w.2 0) ^ n) w = 0 := by
        intro w hw
        rw [Function.iterate_succ_apply]
        rw [i4_f1DY_iter_congr 1 m (i4_f1DY_other_monom _ _ _ _ (by decide)) w hw]
        exact i4_f1DY_iter_zero 1 m w hw
      rw [i4_f1DY_iter_congr 2 (α 2) hzero1 q hq]
      exact i4_f1DY_iter_zero 2 (α 2) q hq

private theorem i4_f1MultiSum_only0 (k : ℕ) (g : (Fin 3 → ℕ) → ℂ)
    (hg : ∀ α : Fin 3 → ℕ, (α 1 ≠ 0 ∨ α 2 ≠ 0) → g α = 0) :
    f1MultiSum k g = g ![k, 0, 0] := by
  unfold f1MultiSum
  rw [Finset.sum_eq_single k]
  · simp
  · intro a0 ha0 hne
    apply Finset.sum_eq_zero
    intro a1 ha1
    apply hg
    by_cases h1 : a1 = 0
    · right
      have hlt : a0 < k := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp ha0)) hne
      simp [h1]; omega
    · left; simpa using h1
  · intro hk; exfalso; exact hk (Finset.mem_range.mpr (Nat.lt_succ_self k))

private theorem i4_f1DropAdjoint_Q0_monom (c : ℂ) (a b n : ℕ) (hodd : (-1 : ℂ) ^ b / (-1 : ℂ) ^ n = -1)
    (k : ℕ) : ∀ q ∈ f1ConicSector,
      f1DropAdjoint (f1DropQ0 (fun w : F1PhasePt => c * (w.1 0) ^ a * (w.2 1) ^ b / (w.2 0) ^ n)) k q.1 q.2 =
        (((k.factorial : ℂ))⁻¹ * ((-c) * (∏ i ∈ Finset.range k, ((a - i : ℕ) : ℂ)) *
          (-1 : ℂ) ^ k * (∏ i ∈ Finset.range k, ((n + i : ℕ) : ℂ)))) *
          (q.1 0) ^ (a - k) * (q.2 1) ^ b / (q.2 0) ^ (n + k) := by
  intro q hq
  unfold f1DropAdjoint
  rw [Finset.sum_eq_single 0]
  · simp only [Nat.sub_zero]
    rw [i4_f1MultiSum_only0 k]
    · have hfact : f1MultiFact ![k, 0, 0] = k.factorial := by simp [f1MultiFact]
      rw [hfact]
      have hneg : ∀ w ∈ f1ConicSector,
          f1NegMom (f1Piece (f1DropQ0 (fun w : F1PhasePt => c * (w.1 0) ^ a * (w.2 1) ^ b / (w.2 0) ^ n)) 0) w =
            (-c) * (w.1 0) ^ a * (w.2 1) ^ b / (w.2 0) ^ n := by
        intro w _
        simp only [f1NegMom, f1Piece, f1DropQ0, ↓reduceIte, Pi.neg_apply]
        rw [neg_pow (w.2 1) b, neg_pow (w.2 0) n]
        calc c * w.1 0 ^ a * ((-1) ^ b * w.2 1 ^ b) / ((-1) ^ n * w.2 0 ^ n)
            = ((-1) ^ b / (-1) ^ n) * (c * w.1 0 ^ a * w.2 1 ^ b / w.2 0 ^ n) := by ring
          _ = (-1) * (c * w.1 0 ^ a * w.2 1 ^ b / w.2 0 ^ n) := by rw [hodd]
          _ = -c * w.1 0 ^ a * w.2 1 ^ b / w.2 0 ^ n := by ring
      have hY : ∀ w ∈ f1ConicSector,
          f1IterY ![k, 0, 0] (f1NegMom (f1Piece (f1DropQ0 (fun w : F1PhasePt => c * (w.1 0) ^ a * (w.2 1) ^ b / (w.2 0) ^ n)) 0)) w =
            ((-c) * ∏ i ∈ Finset.range k, ((a - i : ℕ) : ℂ)) * (w.1 0) ^ (a - k) * (w.2 1) ^ b / (w.2 0) ^ n := by
        intro w hw
        rw [i4_f1IterY_congr ![k, 0, 0] hneg w hw]
        simpa [f1IterY] using i4_f1DY0_iter_monom (-c) a b n k w hw
      rw [i4_f1IterP_congr ![k, 0, 0] hY q hq]
      have hP := i4_f1DP0_iter_monom ((-c) * ∏ i ∈ Finset.range k, ((a - i : ℕ) : ℂ)) (a - k) b n k q hq
      have hP' : f1IterP ![k, 0, 0]
          (fun w : F1PhasePt => ((-c) * ∏ i ∈ Finset.range k, ((a - i : ℕ) : ℂ)) *
            (w.1 0) ^ (a - k) * (w.2 1) ^ b / (w.2 0) ^ n) q =
          (((-c) * ∏ i ∈ Finset.range k, ((a - i : ℕ) : ℂ)) * (-1 : ℂ) ^ k *
            ∏ i ∈ Finset.range k, ((n + i : ℕ) : ℂ)) * (q.1 0) ^ (a - k) * (q.2 1) ^ b / (q.2 0) ^ (n + k) := by
        simpa [f1IterP] using hP
      rw [hP']
      ring
    · intro α hα
      have hneg : ∀ w ∈ f1ConicSector,
          f1NegMom (f1Piece (f1DropQ0 (fun w : F1PhasePt => c * (w.1 0) ^ a * (w.2 1) ^ b / (w.2 0) ^ n)) 0) w =
            (-c) * (w.1 0) ^ a * (w.2 1) ^ b / (w.2 0) ^ n := by
        intro w _
        simp only [f1NegMom, f1Piece, f1DropQ0, ↓reduceIte, Pi.neg_apply]
        rw [neg_pow (w.2 1) b, neg_pow (w.2 0) n]
        calc c * w.1 0 ^ a * ((-1) ^ b * w.2 1 ^ b) / ((-1) ^ n * w.2 0 ^ n)
            = ((-1) ^ b / (-1) ^ n) * (c * w.1 0 ^ a * w.2 1 ^ b / w.2 0 ^ n) := by ring
          _ = (-1) * (c * w.1 0 ^ a * w.2 1 ^ b / w.2 0 ^ n) := by rw [hodd]
          _ = -c * w.1 0 ^ a * w.2 1 ^ b / w.2 0 ^ n := by ring
      have hY0 : ∀ w ∈ f1ConicSector,
          f1IterY α (f1NegMom (f1Piece (f1DropQ0 (fun w : F1PhasePt => c * (w.1 0) ^ a * (w.2 1) ^ b / (w.2 0) ^ n)) 0)) w = 0 := by
        intro w hw
        rw [i4_f1IterY_congr α hneg w hw]
        exact i4_f1IterY_monom_ne (-c) a b n α hα w hw
      rw [i4_f1IterP_congr α hY0 q hq, i4_f1IterP_zero α q hq, mul_zero]
  · intro r _ hr
    have hz : ∀ α, f1IterP α (f1IterY α (f1NegMom (f1Piece (f1DropQ0 (fun w : F1PhasePt => c * (w.1 0) ^ a * (w.2 1) ^ b / (w.2 0) ^ n)) r))) q = 0 := by
      intro α
      have h0 : ∀ w ∈ f1ConicSector, f1NegMom (f1Piece (f1DropQ0 (fun w : F1PhasePt => c * (w.1 0) ^ a * (w.2 1) ^ b / (w.2 0) ^ n)) r) w = 0 := by
        intro w _; simp [f1NegMom, f1Piece, f1DropQ0, hr]
      rw [i4_f1IterP_congr α (fun w hw => (i4_f1IterY_congr α h0 w hw).trans (i4_f1IterY_zero α w hw)) q hq]
      exact i4_f1IterP_zero α q hq
    unfold f1MultiSum
    apply Finset.sum_eq_zero; intro a0 _; apply Finset.sum_eq_zero; intro a1 _
    dsimp only
    rw [Prod.mk.eta, hz, mul_zero]
  · intro h0; exfalso; exact h0 (Finset.mem_range.mpr (Nat.zero_lt_succ k))

private theorem i4_f1DropProd_Q0_monom (c₁ : ℂ) (a₁ b₁ n₁ : ℕ) (c₂ : ℂ) (a₂ b₂ n₂ : ℕ) (k : ℕ) :
    ∀ q ∈ f1ConicSector,
      f1DropProd
        (f1DropQ0 (fun w : F1PhasePt => c₁ * (w.1 0) ^ a₁ * (w.2 1) ^ b₁ / (w.2 0) ^ n₁))
        (f1DropQ0 (fun w : F1PhasePt => c₂ * (w.1 0) ^ a₂ * (w.2 1) ^ b₂ / (w.2 0) ^ n₂)) k q.1 q.2 =
      (((k.factorial : ℂ))⁻¹ *
        (c₁ * (-1 : ℂ) ^ k * ∏ i ∈ Finset.range k, ((n₁ + i : ℕ) : ℂ)) *
        (c₂ * ∏ i ∈ Finset.range k, ((a₂ - i : ℕ) : ℂ))) *
        (q.1 0) ^ (a₁ + (a₂ - k)) * (q.2 1) ^ (b₁ + b₂) / (q.2 0) ^ (n₁ + k + n₂) := by
  intro q hq
  unfold f1DropProd
  rw [Finset.sum_eq_single 0]
  · rw [Finset.sum_eq_single 0]
    · simp only [Nat.sub_zero]
      rw [i4_f1MultiSum_only0 k]
      · have hfact : f1MultiFact ![k, 0, 0] = k.factorial := by simp [f1MultiFact]
        rw [hfact]
        have hp1 : f1Piece (f1DropQ0 (fun w : F1PhasePt => c₁ * (w.1 0) ^ a₁ * (w.2 1) ^ b₁ / (w.2 0) ^ n₁)) 0 =
            fun w : F1PhasePt => c₁ * (w.1 0) ^ a₁ * (w.2 1) ^ b₁ / (w.2 0) ^ n₁ := by
          funext w; simp [f1Piece, f1DropQ0]
        have hp2 : f1Piece (f1DropQ0 (fun w : F1PhasePt => c₂ * (w.1 0) ^ a₂ * (w.2 1) ^ b₂ / (w.2 0) ^ n₂)) 0 =
            fun w : F1PhasePt => c₂ * (w.1 0) ^ a₂ * (w.2 1) ^ b₂ / (w.2 0) ^ n₂ := by
          funext w; simp [f1Piece, f1DropQ0]
        have hP : f1IterP ![k, 0, 0] (f1Piece (f1DropQ0 (fun w : F1PhasePt => c₁ * (w.1 0) ^ a₁ * (w.2 1) ^ b₁ / (w.2 0) ^ n₁)) 0) q =
            (c₁ * (-1 : ℂ) ^ k * ∏ i ∈ Finset.range k, ((n₁ + i : ℕ) : ℂ)) * (q.1 0) ^ a₁ * (q.2 1) ^ b₁ / (q.2 0) ^ (n₁ + k) := by
          rw [hp1]; simpa [f1IterP] using i4_f1DP0_iter_monom c₁ a₁ b₁ n₁ k q hq
        have hY : f1IterY ![k, 0, 0] (f1Piece (f1DropQ0 (fun w : F1PhasePt => c₂ * (w.1 0) ^ a₂ * (w.2 1) ^ b₂ / (w.2 0) ^ n₂)) 0) q =
            (c₂ * ∏ i ∈ Finset.range k, ((a₂ - i : ℕ) : ℂ)) * (q.1 0) ^ (a₂ - k) * (q.2 1) ^ b₂ / (q.2 0) ^ n₂ := by
          rw [hp2]; simpa [f1IterY] using i4_f1DY0_iter_monom c₂ a₂ b₂ n₂ k q hq
        rw [hP, hY, pow_add, pow_add, pow_add]
        ring
      · intro α hα
        have hp2 : f1Piece (f1DropQ0 (fun w : F1PhasePt => c₂ * (w.1 0) ^ a₂ * (w.2 1) ^ b₂ / (w.2 0) ^ n₂)) 0 =
            fun w : F1PhasePt => c₂ * (w.1 0) ^ a₂ * (w.2 1) ^ b₂ / (w.2 0) ^ n₂ := by
          funext w; simp [f1Piece, f1DropQ0]
        have hY0 : f1IterY α (f1Piece (f1DropQ0 (fun w : F1PhasePt => c₂ * (w.1 0) ^ a₂ * (w.2 1) ^ b₂ / (w.2 0) ^ n₂)) 0) q = 0 := by
          rw [hp2]; exact i4_f1IterY_monom_ne c₂ a₂ b₂ n₂ α hα q hq
        rw [hY0, mul_zero]
    · intro s _ hs
      unfold f1MultiSum
      apply Finset.sum_eq_zero; intro a0 _; apply Finset.sum_eq_zero; intro a1 _
      have h0 : ∀ w ∈ f1ConicSector, f1Piece (f1DropQ0 (fun w : F1PhasePt => c₂ * (w.1 0) ^ a₂ * (w.2 1) ^ b₂ / (w.2 0) ^ n₂)) s w = 0 := by
        intro w _; simp [f1Piece, f1DropQ0, hs]
      dsimp only
      rw [Prod.mk.eta, i4_f1IterY_congr _ h0 q hq, i4_f1IterY_zero _ q hq, mul_zero]
    · intro h0; exfalso; exact h0 (Finset.mem_range.mpr (Nat.zero_lt_succ _))
  · intro r _ hr
    apply Finset.sum_eq_zero; intro s _
    unfold f1MultiSum
    apply Finset.sum_eq_zero; intro a0 _; apply Finset.sum_eq_zero; intro a1 _
    have h0 : ∀ w ∈ f1ConicSector, f1Piece (f1DropQ0 (fun w : F1PhasePt => c₁ * (w.1 0) ^ a₁ * (w.2 1) ^ b₁ / (w.2 0) ^ n₁)) r w = 0 := by
      intro w _; simp [f1Piece, f1DropQ0, hr]
    dsimp only
    rw [Prod.mk.eta, i4_f1IterP_congr _ h0 q hq, i4_f1IterP_zero _ q hq, mul_zero, zero_mul]
  · intro h0; exfalso; exact h0 (Finset.mem_range.mpr (Nat.zero_lt_succ k))

private theorem i4_coeffPoly_param_pow {N k : ℕ} (hk : k ≤ N) :
    Amplitude.coefficientPolynomial N (Amplitude.parameter N ^ k) = Polynomial.X ^ k := by
  have hmk : Amplitude.parameter N ^ k = AdjoinRoot.mk (Amplitude.vanishingPolynomial N) (Polynomial.X ^ k) := by
    rw [map_pow]; rfl
  rw [hmk, Amplitude.coefficientPolynomial, AdjoinRoot.modByMonicHom_mk]
  rw [Polynomial.modByMonic_eq_self_iff (Amplitude.vanishingPolynomial_monic N)]
  simp only [Amplitude.vanishingPolynomial, Polynomial.degree_X_pow]
  exact_mod_cast Nat.lt_succ_of_le hk

private theorem i4_f1JetCoeff_ofCoeffs {N k : ℕ} (hk : k ≤ N) (c : ℕ → F1ZSym)
    (d : ℤ) (y p : F1Coord) :
    f1JetCoeff N k (f1JetOfCoeffs N c) d y p = c k d y p := by
  unfold f1JetCoeff f1JetOfCoeffs
  rw [map_sum, Polynomial.finsetSum_coeff]
  rw [Finset.sum_eq_single k]
  · rw [map_smul, i4_coeffPoly_param_pow hk, Polynomial.coeff_smul, Polynomial.coeff_X_pow_self, smul_eq_mul, mul_one]
  · intro j hj hne
    have hjle : j ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [map_smul, i4_coeffPoly_param_pow hjle, Polynomial.coeff_smul, Polynomial.coeff_X_pow]
    simp [hne.symm]
  · intro hmem; exfalso; exact hmem (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))

private theorem i4_f1JetCoeff_add (N k : ℕ) (P Q : F1JetSym N) (d : ℤ) (y p : F1Coord) :
    f1JetCoeff N k (f1JetAdd N P Q) d y p = f1JetCoeff N k P d y p + f1JetCoeff N k Q d y p := by
  simp [f1JetCoeff, f1JetAdd]

private theorem i4_f1JetCoeff_neg (N k : ℕ) (P : F1JetSym N) (d : ℤ) (y p : F1Coord) :
    f1JetCoeff N k (f1JetNeg N P) d y p = -f1JetCoeff N k P d y p := by
  simp [f1JetCoeff, f1JetNeg]

private theorem i4_f1JetCoeff_smul (N k : ℕ) (c : ℂ) (P : F1JetSym N) (d : ℤ) (y p : F1Coord) :
    f1JetCoeff N k (f1JetSmul N c P) d y p = c * f1JetCoeff N k P d y p := by
  simp [f1JetCoeff, f1JetSmul]

private theorem i4_f1Jet_eq_of_coeffs {N : ℕ} {U : Set F1PhasePt} {P Q : F1JetSym N}
    (h : ∀ k ≤ N, f1ZEqOn U (f1JetCoeff N k P) (f1JetCoeff N k Q)) :
    f1JetEqOn N U P Q := by
  intro d q hq
  have hpoly : Amplitude.coefficientPolynomial N (P d q.1 q.2) = Amplitude.coefficientPolynomial N (Q d q.1 q.2) := by
    ext k
    by_cases hk : k ≤ N
    · exact h k hk d q hq
    · have hlt : (N + 1 : ℕ) ≤ k := by omega
      have hP := Polynomial.coeff_eq_zero_of_degree_lt
        ((Amplitude.coefficientPolynomial_degree_lt N (P d q.1 q.2)).trans_le (by exact_mod_cast hlt))
      have hQ := Polynomial.coeff_eq_zero_of_degree_lt
        ((Amplitude.coefficientPolynomial_degree_lt N (Q d q.1 q.2)).trans_le (by exact_mod_cast hlt))
      rw [hP, hQ]
  have := congrArg (AdjoinRoot.mk (Amplitude.vanishingPolynomial N)) hpoly
  rwa [Amplitude.coefficientPolynomial_represents, Amplitude.coefficientPolynomial_represents] at this

private theorem i4_iteratedDeriv_affine (u v : ℂ) :
    (∀ k : ℕ, iteratedDeriv k (fun a : ℂ => u + a * v) 0 =
      if k = 0 then u else if k = 1 then v else 0) := by
  intro k
  cases k with
  | zero => simp [iteratedDeriv_zero]
  | succ k =>
    have hderiv : deriv (fun a : ℂ => u + a * v) = fun _ => v := by
      funext a
      have hd : HasDerivAt (fun x : ℂ => u + x * v) (0 + 1 * v) a :=
        (hasDerivAt_const a u).add ((hasDerivAt_id a).mul_const v)
      have hdeq := hd.deriv
      simpa only [zero_add, one_mul] using hdeq
    cases k with
    | zero =>
      simp [iteratedDeriv_one]
    | succ m =>
      have hstep : iteratedDeriv (m + 2) (fun a : ℂ => u + a * v) 0 =
          iteratedDeriv (m + 1) (fun _ : ℂ => v) 0 := by
        rw [iteratedDeriv_succ', hderiv]
      have hconst : ∀ j : ℕ, iteratedDeriv (j + 1) (fun _ : ℂ => v) 0 = 0 := by
        intro j
        induction j with
        | zero => simp [iteratedDeriv_one]
        | succ j ih =>
          rw [iteratedDeriv_succ']
          have hc : deriv (fun _ : ℂ => v) = fun _ => 0 := by
            funext x; exact deriv_const x v
          rw [hc]
          have hz : ∀ n : ℕ, iteratedDeriv n (fun _ : ℂ => (0 : ℂ)) 0 = 0 := by
            intro n
            induction n with
            | zero => simp
            | succ n ihn =>
              rw [iteratedDeriv_succ']
              have : deriv (fun _ : ℂ => (0 : ℂ)) = fun _ => 0 := by funext x; exact deriv_const x 0
              rw [this]; exact ihn
          exact hz (j + 1)
      simp [hstep, hconst]

private theorem i4_f1ZIsAnalytic_ofDrop {m : ℤ} {P : F1DropSym}
    (hP : f1DropIsAnalytic m f1ConicSector P) :
    f1ZIsAnalytic m f1ConicSector (f1OfDrop m P) := by
  refine ⟨fun d hd q _ => by simp [f1OfDrop, not_le.mpr hd], ?_⟩
  have hEq : f1ToDrop m (f1OfDrop m P) = P := by
    funext r y p
    simp only [f1ToDrop, f1OfDrop, sub_le_self_iff, Nat.cast_nonneg, ↓reduceIte]
    have : (m - (m - (r : ℤ))).toNat = r := by omega
    rw [this]
  rwa [hEq]

private theorem i4_f1ZIsAnalytic_one : f1ZIsAnalytic 0 f1ConicSector f1ZOne := by
  apply i4_f1ZIsAnalytic_ofDrop
  refine ⟨i4_f1ConicSector_isOpen, i4_f1ConicSector_isConic, ?_, ?_⟩
  · intro r
    cases r with
    | zero =>
      refine ⟨fun q _ => analyticAt_const, fun q _ c _ => by simp [f1Piece, f1DropOne]⟩
    | succ r =>
      refine ⟨fun q _ => analyticAt_const, fun q _ c _ => by simp [f1Piece, f1DropOne]⟩
  · intro K _ _
    refine ⟨1, 1, zero_le_one, zero_lt_one, fun r q _ => ?_⟩
    cases r with
    | zero => simp [f1DropOne]
    | succ r => simp [f1DropOne]

private theorem i4_f1ZIsAnalytic_add {m : ℤ} {P Q : F1ZSym}
    (hP : f1ZIsAnalytic m f1ConicSector P) (hQ : f1ZIsAnalytic m f1ConicSector Q) :
    f1ZIsAnalytic m f1ConicSector (f1ZAdd P Q) := by
  refine ⟨fun d hd q hq => by simp [f1ZAdd, hP.1 d hd q hq, hQ.1 d hd q hq],
    i4_f1ConicSector_isOpen, i4_f1ConicSector_isConic, ?_, ?_⟩
  · intro r
    refine ⟨(hP.2.2.2.1 r).1.add (hQ.2.2.2.1 r).1, fun q hq c hc => ?_⟩
    have h1 := (hP.2.2.2.1 r).2 q hq c hc
    have h2 := (hQ.2.2.2.1 r).2 q hq c hc
    simp only [f1Piece, f1ToDrop, f1ZAdd] at h1 h2 ⊢
    rw [h1, h2]
    ring
  · intro K hK hKsub
    obtain ⟨M₁, A₁, hM₁, hA₁, hB₁⟩ := hP.2.2.2.2 K hK hKsub
    obtain ⟨M₂, A₂, hM₂, hA₂, hB₂⟩ := hQ.2.2.2.2 K hK hKsub
    refine ⟨M₁ + M₂, max A₁ A₂, add_nonneg hM₁ hM₂, lt_max_of_lt_left hA₁, fun r q hq => ?_⟩
    have h1 := hB₁ r q hq
    have h2 := hB₂ r q hq
    have hpow1 : A₁ ^ r ≤ (max A₁ A₂) ^ r := pow_le_pow_left₀ hA₁.le (le_max_left _ _) r
    have hpow2 : A₂ ^ r ≤ (max A₁ A₂) ^ r := pow_le_pow_left₀ hA₂.le (le_max_right _ _) r
    calc ‖f1ToDrop m (f1ZAdd P Q) r q.1 q.2‖
        ≤ ‖f1ToDrop m P r q.1 q.2‖ + ‖f1ToDrop m Q r q.1 q.2‖ := norm_add_le _ _
      _ ≤ M₁ * A₁ ^ r * (r.factorial : ℝ) + M₂ * A₂ ^ r * (r.factorial : ℝ) := add_le_add h1 h2
      _ ≤ M₁ * (max A₁ A₂) ^ r * (r.factorial : ℝ) + M₂ * (max A₁ A₂) ^ r * (r.factorial : ℝ) := by
          gcongr
      _ = (M₁ + M₂) * (max A₁ A₂) ^ r * (r.factorial : ℝ) := by ring

private theorem i4_f1ZIsAnalytic_smul {m : ℤ} (c : ℂ) {P : F1ZSym}
    (hP : f1ZIsAnalytic m f1ConicSector P) :
    f1ZIsAnalytic m f1ConicSector (f1ZSmul c P) := by
  refine ⟨fun d hd q hq => by simp [f1ZSmul, hP.1 d hd q hq],
    i4_f1ConicSector_isOpen, i4_f1ConicSector_isConic, ?_, ?_⟩
  · intro r
    refine ⟨analyticOnNhd_const.mul (hP.2.2.2.1 r).1, fun q hq s hs => ?_⟩
    have h1 := (hP.2.2.2.1 r).2 q hq s hs
    simp only [f1Piece, f1ToDrop, f1ZSmul] at h1 ⊢
    rw [h1]
    ring
  · intro K hK hKsub
    obtain ⟨M, A, hM, hA, hB⟩ := hP.2.2.2.2 K hK hKsub
    refine ⟨‖c‖ * M, A, mul_nonneg (norm_nonneg c) hM, hA, fun r q hq => ?_⟩
    simp only [f1ToDrop, f1ZSmul, norm_mul]
    calc ‖c‖ * ‖P (m - r) q.1 q.2‖ ≤ ‖c‖ * (M * A ^ r * (r.factorial : ℝ)) := by
          gcongr; exact hB r q hq
      _ = ‖c‖ * M * A ^ r * (r.factorial : ℝ) := by ring

private theorem i4_f1ZProd_congr {m n : ℤ} {P P' Q Q' : F1ZSym}
    (hP : f1ZEqOn f1ConicSector P P') (hQ : f1ZEqOn f1ConicSector Q Q') :
    f1ZEqOn f1ConicSector (f1ZProd m n P Q) (f1ZProd m n P' Q') := by
  intro d q hq
  by_cases hd : d ≤ m + n <;> simp only [f1ZProd, f1OfDrop, hd, ↓reduceIte]
  unfold f1DropProd
  apply Finset.sum_congr rfl; intro r _
  apply Finset.sum_congr rfl; intro s _
  unfold f1MultiSum
  apply Finset.sum_congr rfl; intro a0 _
  apply Finset.sum_congr rfl; intro a1 _
  dsimp only
  rw [Prod.mk.eta,
      i4_f1IterP_congr (f := f1Piece (f1ToDrop m P) r) (g := f1Piece (f1ToDrop m P') r) _ (fun w hw => hP (m - r) w hw) q hq,
      i4_f1IterY_congr (f := f1Piece (f1ToDrop n Q) s) (g := f1Piece (f1ToDrop n Q') s) _ (fun w hw => hQ (n - s) w hw) q hq]

private theorem i4_f1ZProd_zero_left (m n : ℤ) (Q : F1ZSym) :
    f1ZEqOn f1ConicSector (f1ZProd m n f1ZZero Q) f1ZZero := by
  intro d q hq
  by_cases hd : d ≤ m + n <;> simp only [f1ZProd, f1OfDrop, f1ZZero, hd, ↓reduceIte]
  unfold f1DropProd
  apply Finset.sum_eq_zero; intro r _
  apply Finset.sum_eq_zero; intro s _
  unfold f1MultiSum
  apply Finset.sum_eq_zero; intro a0 _
  apply Finset.sum_eq_zero; intro a1 _
  dsimp only
  have h0 : ∀ w ∈ f1ConicSector, f1Piece (f1ToDrop m f1ZZero) r w = 0 := fun _ _ => rfl
  rw [Prod.mk.eta, i4_f1IterP_congr _ h0 q hq, i4_f1IterP_zero _ q hq, mul_zero, zero_mul]

private theorem i4_f1ZProd_zero_right (m n : ℤ) (P : F1ZSym) :
    f1ZEqOn f1ConicSector (f1ZProd m n P f1ZZero) f1ZZero := by
  intro d q hq
  by_cases hd : d ≤ m + n <;> simp only [f1ZProd, f1OfDrop, f1ZZero, hd, ↓reduceIte]
  unfold f1DropProd
  apply Finset.sum_eq_zero; intro r _
  apply Finset.sum_eq_zero; intro s _
  unfold f1MultiSum
  apply Finset.sum_eq_zero; intro a0 _
  apply Finset.sum_eq_zero; intro a1 _
  dsimp only
  have h0 : ∀ w ∈ f1ConicSector, f1Piece (f1ToDrop n f1ZZero) s w = 0 := fun _ _ => rfl
  rw [Prod.mk.eta, i4_f1IterY_congr _ h0 q hq, i4_f1IterY_zero _ q hq, mul_zero]

private theorem i4_f1ZProd_add_left {m n : ℤ} {P₁ P₂ : F1ZSym} (Q : F1ZSym)
    (hP₁ : f1ZIsAnalytic m f1ConicSector P₁) (hP₂ : f1ZIsAnalytic m f1ConicSector P₂) :
    f1ZEqOn f1ConicSector (f1ZProd m n (f1ZAdd P₁ P₂) Q) (f1ZAdd (f1ZProd m n P₁ Q) (f1ZProd m n P₂ Q)) := by
  intro d q hq
  by_cases hd : d ≤ m + n <;> simp only [f1ZProd, f1OfDrop, f1ZAdd, hd, ↓reduceIte, add_zero]
  unfold f1DropProd
  simp only [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro r _
  apply Finset.sum_congr rfl; intro s _
  unfold f1MultiSum
  simp only [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro a0 _
  apply Finset.sum_congr rfl; intro a1 _
  have hAdd := i4_f1IterP_add ![a0, a1, (m + n - d).toNat - r - s - a0 - a1]
    (hP₁.2.2.2.1 r).1 (hP₂.2.2.2.1 r).1 q hq
  have hPeq : f1Piece (f1ToDrop m (f1ZAdd P₁ P₂)) r =
      fun w => f1Piece (f1ToDrop m P₁) r w + f1Piece (f1ToDrop m P₂) r w := rfl
  rw [Prod.mk.eta, hPeq, hAdd]
  ring

private theorem i4_f1ZProd_add_right {m n : ℤ} (P : F1ZSym) {Q₁ Q₂ : F1ZSym}
    (hQ₁ : f1ZIsAnalytic n f1ConicSector Q₁) (hQ₂ : f1ZIsAnalytic n f1ConicSector Q₂) :
    f1ZEqOn f1ConicSector (f1ZProd m n P (f1ZAdd Q₁ Q₂)) (f1ZAdd (f1ZProd m n P Q₁) (f1ZProd m n P Q₂)) := by
  intro d q hq
  by_cases hd : d ≤ m + n <;> simp only [f1ZProd, f1OfDrop, f1ZAdd, hd, ↓reduceIte, add_zero]
  unfold f1DropProd
  simp only [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro r _
  apply Finset.sum_congr rfl; intro s _
  unfold f1MultiSum
  simp only [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro a0 _
  apply Finset.sum_congr rfl; intro a1 _
  have hAdd := i4_f1IterY_add ![a0, a1, (m + n - d).toNat - r - s - a0 - a1]
    (hQ₁.2.2.2.1 s).1 (hQ₂.2.2.2.1 s).1 q hq
  have hQeq : f1Piece (f1ToDrop n (f1ZAdd Q₁ Q₂)) s =
      fun w => f1Piece (f1ToDrop n Q₁) s w + f1Piece (f1ToDrop n Q₂) s w := rfl
  rw [Prod.mk.eta, hQeq, hAdd]
  ring

private theorem i4_f1ZProd_smul_left {m n : ℤ} (c : ℂ) {P : F1ZSym} (Q : F1ZSym)
    (hP : f1ZIsAnalytic m f1ConicSector P) :
    f1ZEqOn f1ConicSector (f1ZProd m n (f1ZSmul c P) Q) (f1ZSmul c (f1ZProd m n P Q)) := by
  intro d q hq
  by_cases hd : d ≤ m + n <;> simp only [f1ZProd, f1OfDrop, f1ZSmul, hd, ↓reduceIte, mul_zero]
  unfold f1DropProd
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro r _
  apply Finset.sum_congr rfl; intro s _
  unfold f1MultiSum
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro a0 _
  apply Finset.sum_congr rfl; intro a1 _
  have hS := i4_f1IterP_smul ![a0, a1, (m + n - d).toNat - r - s - a0 - a1] c (hP.2.2.2.1 r).1 q hq
  have hPeq : f1Piece (f1ToDrop m (f1ZSmul c P)) r =
      fun w => c * f1Piece (f1ToDrop m P) r w := rfl
  rw [Prod.mk.eta, hPeq, hS]
  ring

private theorem i4_f1ZProd_smul_right {m n : ℤ} (P : F1ZSym) (c : ℂ) {Q : F1ZSym}
    (hQ : f1ZIsAnalytic n f1ConicSector Q) :
    f1ZEqOn f1ConicSector (f1ZProd m n P (f1ZSmul c Q)) (f1ZSmul c (f1ZProd m n P Q)) := by
  intro d q hq
  by_cases hd : d ≤ m + n <;> simp only [f1ZProd, f1OfDrop, f1ZSmul, hd, ↓reduceIte, mul_zero]
  unfold f1DropProd
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro r _
  apply Finset.sum_congr rfl; intro s _
  unfold f1MultiSum
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro a0 _
  apply Finset.sum_congr rfl; intro a1 _
  have hS := i4_f1IterY_smul ![a0, a1, (m + n - d).toNat - r - s - a0 - a1] c (hQ.2.2.2.1 s).1 q hq
  have hQeq : f1Piece (f1ToDrop n (f1ZSmul c Q)) s =
      fun w => c * f1Piece (f1ToDrop n Q) s w := rfl
  rw [Prod.mk.eta, hQeq, hS]
  ring

/-! ### Helpers for D2: Monotonicity of `p1p1Domain` and `WKernelZ1` / `WConnects` Restriction -/

private theorem i4_p1p1Domain_mono {r₁ r₂ : ℝ} (hr₁ : 1 < r₁) (hle : r₁ ≤ r₂) (c₁ c₂ : Prop) :
    p1p1Domain r₁ c₁ c₂ ⊆ p1p1Domain r₂ c₁ c₂ := by
  intro p hp
  have hinv : r₂⁻¹ ≤ r₁⁻¹ := inv_anti₀ (by linarith) hle
  exact ⟨⟨hp.1.1.trans_le hle, fun h => hinv.trans_lt (hp.1.2 h)⟩,
    ⟨hp.2.1.trans_le hle, fun h => hinv.trans_lt (hp.2.2 h)⟩⟩

private theorem i4_WKernelZ1_mono {r₁ r₂ : ℝ} {m : ℕ} {c : WChart1}
    (hr₁ : 1 < r₁) (hle : r₁ ≤ r₂) (hc : WKernelZ1 r₂ m c) : WKernelZ1 r₁ m c :=
  ⟨fun e => ⟨fun s t => ((hc.1 e).1 s t).mono (i4_p1p1Domain_mono hr₁ hle _ _),
    fun s t u z hz => (hc.1 e).2 s t u z (i4_p1p1Domain_mono hr₁ hle _ _ hz)⟩,
   fun s t z hz => hc.2 s t z (i4_p1p1Domain_mono hr₁ hle _ _ hz)⟩

private theorem i4_WConnects_mono {r₁ r₂ : ℝ} {m : ℕ} {c : WChart1} {A : D5Tensor} {u : WChart0}
    (hr₁ : 1 < r₁) (hle : r₁ ≤ r₂) (hW : WConnects r₂ m c A u) : WConnects r₁ m c A u :=
  ⟨⟨fun e s => (hW.1.1 e s).mono (i4_p1p1Domain_mono hr₁ hle _ _),
    fun s z hz => hW.1.2 s z (i4_p1p1Domain_mono hr₁ hle _ _ hz)⟩,
   fun s t z hz => hW.2.1 s t z (i4_p1p1Domain_mono hr₁ hle _ _ hz),
   fun s z hz => hW.2.2 s z (i4_p1p1Domain_mono hr₁ hle _ _ hz)⟩

private theorem i4_f1JetCoeff_one (N k : ℕ) (hk : k ≤ N) :
    f1JetCoeff N k (f1JetOne N) = if k = 0 then f1ZOne else f1ZZero := by
  funext d y p
  exact i4_f1JetCoeff_ofCoeffs hk (fun j => if j = 0 then f1ZOne else f1ZZero) d y p

private theorem i4_d1_n3_moyal_discrepancy (hF1 : T_f_1_local_model_and_finite_descent_v1) :
    ∃ (H_an : ℂ → F1PhasePt → ℂ) (H_old : ℕ → F1PhasePt → ℂ),
      AnalyticOnNhd ℂ (fun x : ℂ × F1PhasePt => H_an x.1 x.2) (Metric.ball (0 : ℂ) 2 ×ˢ f1ConicSector) ∧
      (∀ a ∈ Metric.ball (0 : ℂ) 2, f1IsHomog 1 f1ConicSector (H_an a)) ∧
      (∀ r, 1 ≤ r → r ≤ 3 → AnalyticOnNhd ℂ (H_old r) f1ConicSector ∧ f1IsHomog 1 f1ConicSector (H_old r)) ∧
      let B_an := fun a => f1OfDrop 1 (f1SkewLift (H_an a))
      let B_old := f1JetOfCoeffs 3 fun r => if r = 0 then f1ZZero else f1OfDrop 1 (f1SkewLift (H_old r))
      let W := f4FiniteEquivUnit 3 (f4FiniteFundUnit 3 fun k d y p =>
        ((k.factorial : ℂ))⁻¹ * iteratedDeriv k (fun a => B_an a d y p) 0) B_old
      f1JetIsNormalizedUnit 3 f1ConicSector W ∧ f1JetIsUnitary 3 0 f1ConicSector W ∧
      ∃ q ∈ f1ConicSector, f1JetCoeff 3 3 W (-1) q.1 q.2 ≠ 0 := by
  rcases hF1 with ⟨hF1_prod, hF1_ord, _, hF1_skew, _, _, _, _, _, _, _⟩
  let H₀ : F1PhasePt → ℂ := fun q => (1 : ℂ) * (q.1 0) ^ 3 * (q.2 1) ^ 1 / (q.2 0) ^ 0
  let H₁ : F1PhasePt → ℂ := fun q => (1 : ℂ) * (q.1 0) ^ 0 * (q.2 1) ^ 2 / (q.2 0) ^ 1
  let H₃ : F1PhasePt → ℂ := fun q => (-(1 / 4 : ℂ)) * (q.1 0) ^ 2 * (q.2 1) ^ 3 / (q.2 0) ^ 2
  let H_an : ℂ → F1PhasePt → ℂ := fun a q => H₀ q + a * H₁ q
  let H_old : ℕ → F1PhasePt → ℂ := fun r q =>
    if r = 1 then H₀ q
    else if r = 2 then (1 / 2 : ℂ) * H₁ q
    else if r = 3 then H₃ q
    else 0
  have hH₀_an : AnalyticOnNhd ℂ H₀ f1ConicSector := i4_monom_analytic 1 3 1 0
  have hH₁_an : AnalyticOnNhd ℂ H₁ f1ConicSector := i4_monom_analytic 1 0 2 1
  have hH₃_an : AnalyticOnNhd ℂ H₃ f1ConicSector := i4_monom_analytic (-(1 / 4 : ℂ)) 2 3 2
  have hH₀_hom : f1IsHomog 1 f1ConicSector H₀ := by
    intro q _ c _; simp [H₀]; ring
  have hH₁_hom : f1IsHomog 1 f1ConicSector H₁ := by
    intro q hq c hc; simp [H₁, mul_pow]; field_simp [hc, hq]
  have hH₃_hom : f1IsHomog 1 f1ConicSector H₃ := by
    intro q hq c hc; simp [H₃, mul_pow]; field_simp [hc, hq]
  have hHan_an : AnalyticOnNhd ℂ (fun x : ℂ × F1PhasePt => H_an x.1 x.2)
      (Metric.ball (0 : ℂ) 2 ×ˢ f1ConicSector) := by
    intro x hx
    have h0 : AnalyticAt ℂ (fun z : ℂ × F1PhasePt => H₀ z.2) x :=
      (hH₀_an x.2 hx.2).comp ((ContinuousLinearMap.snd ℂ ℂ F1PhasePt).analyticAt x)
    have h1 : AnalyticAt ℂ (fun z : ℂ × F1PhasePt => H₁ z.2) x :=
      (hH₁_an x.2 hx.2).comp ((ContinuousLinearMap.snd ℂ ℂ F1PhasePt).analyticAt x)
    exact h0.add (((ContinuousLinearMap.fst ℂ ℂ F1PhasePt).analyticAt x).mul h1)
  have hHan_hom : ∀ a ∈ Metric.ball (0 : ℂ) 2, f1IsHomog 1 f1ConicSector (H_an a) := by
    intro a _ q hq c hc
    simp only [H_an, hH₀_hom q hq c hc, hH₁_hom q hq c hc]
    ring
  have hHold_prop : ∀ r, 1 ≤ r → r ≤ 3 → AnalyticOnNhd ℂ (H_old r) f1ConicSector ∧ f1IsHomog 1 f1ConicSector (H_old r) := by
    intro r hr1 hr3
    interval_cases r
    · exact ⟨hH₀_an, hH₀_hom⟩
    · refine ⟨analyticOnNhd_const.mul hH₁_an, fun q hq c hc => ?_⟩
      simp only [H_old, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte, hH₁_hom q hq c hc]
      ring
    · exact ⟨hH₃_an, hH₃_hom⟩
  refine ⟨H_an, H_old, hHan_an, hHan_hom, hHold_prop, ?_⟩
  -- Exact formulas for the pure skew lifts A = B(H₀), B = B(H₁), C = B(H₃) on f1ConicSector
  let A : F1ZSym := f1OfDrop 1 (f1SkewLift H₀)
  let B : F1ZSym := f1OfDrop 1 (f1SkewLift H₁)
  let C : F1ZSym := f1OfDrop 1 (f1SkewLift H₃)
  have hA_an : f1ZIsAnalytic 1 f1ConicSector A :=
    i4_f1ZIsAnalytic_ofDrop (hF1_skew f1ConicSector H₀ i4_f1ConicSector_isOpen i4_f1ConicSector_isConic hH₀_an hH₀_hom).1
  have hB_an : f1ZIsAnalytic 1 f1ConicSector B :=
    i4_f1ZIsAnalytic_ofDrop (hF1_skew f1ConicSector H₁ i4_f1ConicSector_isOpen i4_f1ConicSector_isConic hH₁_an hH₁_hom).1
  have hC_an : f1ZIsAnalytic 1 f1ConicSector C :=
    i4_f1ZIsAnalytic_ofDrop (hF1_skew f1ConicSector H₃ i4_f1ConicSector_isOpen i4_f1ConicSector_isConic hH₃_an hH₃_hom).1
  have hA_eq : f1ZEqOn f1ConicSector A (f1OfDrop 1 (f1DropQ0 H₀)) := by
    intro d q hq
    by_cases hd : d ≤ 1 <;> simp only [A, f1OfDrop, hd, ↓reduceIte]
    unfold f1SkewLift
    have hAdj := i4_f1DropAdjoint_Q0_monom 1 3 1 0 (by norm_num) (1 - d).toNat q hq
    rw [hAdj]
    cases hk : (1 - d).toNat with
    | zero => simp [f1DropQ0, H₀]; ring
    | succ m =>
      have hprod : (∏ i ∈ Finset.range (m + 1), ((0 + i : ℕ) : ℂ)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_range.mpr (Nat.zero_lt_succ m)) (by simp)
      rw [hprod]; simp [f1DropQ0]
  have hB_eq : f1ZEqOn f1ConicSector B (f1OfDrop 1 (f1DropQ0 H₁)) := by
    intro d q hq
    by_cases hd : d ≤ 1 <;> simp only [B, f1OfDrop, hd, ↓reduceIte]
    unfold f1SkewLift
    have hAdj := i4_f1DropAdjoint_Q0_monom 1 0 2 1 (by norm_num) (1 - d).toNat q hq
    rw [hAdj]
    cases hk : (1 - d).toNat with
    | zero => simp [f1DropQ0, H₁]; ring
    | succ m =>
      have hprod : (∏ i ∈ Finset.range (m + 1), ((0 - i : ℕ) : ℂ)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_range.mpr (Nat.zero_lt_succ m)) (by simp)
      rw [hprod]; simp [f1DropQ0]
  have hB2_eq : f1ZEqOn f1ConicSector (f1OfDrop 1 (f1SkewLift (H_old 2))) (f1ZSmul (1 / 2 : ℂ) B) := by
    intro d q hq
    have hEq2 : H_old 2 = fun w => (1 / 2 : ℂ) * (w.1 0) ^ 0 * (w.2 1) ^ 2 / (w.2 0) ^ 1 := by
      funext w; simp [H_old, H₁]; ring
    rw [hEq2, f1ZSmul, hB_eq d q hq]
    by_cases hd : d ≤ 1 <;> simp only [f1OfDrop, hd, ↓reduceIte, mul_zero]
    unfold f1SkewLift
    rw [i4_f1DropAdjoint_Q0_monom (1 / 2 : ℂ) 0 2 1 (by norm_num) (1 - d).toNat q hq]
    cases hk : (1 - d).toNat with
    | zero => simp [f1DropQ0, H₁]; ring
    | succ m =>
      have hprod : (∏ i ∈ Finset.range (m + 1), ((0 - i : ℕ) : ℂ)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_range.mpr (Nat.zero_lt_succ m)) (by simp)
      rw [hprod]; simp [f1DropQ0]
  -- Linearity of B_an a = A + a • B on f1ConicSector, giving exact Taylor coefficients b 0 = A, b 1 = B, b (k+2) = 0
  have hBan_lin : ∀ (a : ℂ) (d : ℤ) (q : F1PhasePt), q ∈ f1ConicSector →
      f1OfDrop 1 (f1SkewLift (H_an a)) d q.1 q.2 = A d q.1 q.2 + a * B d q.1 q.2 := by
    intro a d q hq
    rw [hA_eq d q hq, hB_eq d q hq]
    by_cases hd : d ≤ 1 <;> simp only [f1OfDrop, hd, ↓reduceIte, mul_zero, add_zero]
    unfold f1SkewLift
    have hAdj : f1DropAdjoint (f1DropQ0 (H_an a)) (1 - d).toNat q.1 q.2 =
        f1DropAdjoint (f1DropQ0 H₀) (1 - d).toNat q.1 q.2 +
        a * f1DropAdjoint (f1DropQ0 H₁) (1 - d).toNat q.1 q.2 := by
      unfold f1DropAdjoint
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro r _
      unfold f1MultiSum
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro a0 _
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro a1 _
      dsimp only
      rw [Prod.mk.eta]
      cases r with
      | zero =>
        have hNeg0 : AnalyticOnNhd ℂ (fun w : F1PhasePt => H₀ (w.1, -w.2)) f1ConicSector :=
          i4_analyticOnNhd_congr (i4_monom_analytic (-1) 3 1 0) (fun w _ => by simp [H₀])
        have hNeg1 : AnalyticOnNhd ℂ (fun w : F1PhasePt => H₁ (w.1, -w.2)) f1ConicSector :=
          i4_analyticOnNhd_congr (i4_monom_analytic (-1) 0 2 1) (fun w _ => by simp [H₁, div_neg, neg_div])
        have hY : ∀ w ∈ f1ConicSector,
            f1IterY ![a0, a1, (1 - d).toNat - 0 - a0 - a1]
              (f1NegMom (f1Piece (f1DropQ0 (H_an a)) 0)) w =
            f1IterY ![a0, a1, (1 - d).toNat - 0 - a0 - a1] (f1NegMom (f1Piece (f1DropQ0 H₀) 0)) w +
            a * f1IterY ![a0, a1, (1 - d).toNat - 0 - a0 - a1] (f1NegMom (f1Piece (f1DropQ0 H₁) 0)) w := by
          intro w hw
          have h1 := i4_f1IterY_add ![a0, a1, (1 - d).toNat - 0 - a0 - a1] hNeg0 ((analyticOnNhd_const (v := a)).mul hNeg1) w hw
          have h2 := i4_f1IterY_smul ![a0, a1, (1 - d).toNat - 0 - a0 - a1] a hNeg1 w hw
          have hfEq : f1NegMom (f1Piece (f1DropQ0 (H_an a)) 0) = fun u => H₀ (u.1, -u.2) + a * H₁ (u.1, -u.2) := by
            funext u; simp [f1NegMom, f1Piece, f1DropQ0, H_an]
          have hf0 : f1NegMom (f1Piece (f1DropQ0 H₀) 0) = fun u => H₀ (u.1, -u.2) := by
            funext u; simp [f1NegMom, f1Piece, f1DropQ0]
          have hf1 : f1NegMom (f1Piece (f1DropQ0 H₁) 0) = fun u => H₁ (u.1, -u.2) := by
            funext u; simp [f1NegMom, f1Piece, f1DropQ0]
          rw [hfEq, hf0, hf1, h1, h2]
        have hAnY0 : AnalyticOnNhd ℂ (f1IterY ![a0, a1, (1 - d).toNat - 0 - a0 - a1] (fun w => H₀ (w.1, -w.2))) f1ConicSector :=
          i4_f1DY_iter_analytic 2 _ (i4_f1DY_iter_analytic 1 _ (i4_f1DY_iter_analytic 0 _ hNeg0))
        have hAnY1 : AnalyticOnNhd ℂ (f1IterY ![a0, a1, (1 - d).toNat - 0 - a0 - a1] (fun w => H₁ (w.1, -w.2))) f1ConicSector :=
          i4_f1DY_iter_analytic 2 _ (i4_f1DY_iter_analytic 1 _ (i4_f1DY_iter_analytic 0 _ hNeg1))
        rw [i4_f1IterP_congr _ hY q hq]
        have hP1 := i4_f1IterP_add ![a0, a1, (1 - d).toNat - 0 - a0 - a1] hAnY0 ((analyticOnNhd_const (v := a)).mul hAnY1) q hq
        have hP2 := i4_f1IterP_smul ![a0, a1, (1 - d).toNat - 0 - a0 - a1] a hAnY1 q hq
        have hf0 : f1NegMom (f1Piece (f1DropQ0 H₀) 0) = fun u => H₀ (u.1, -u.2) := by
          funext u; simp [f1NegMom, f1Piece, f1DropQ0]
        have hf1 : f1NegMom (f1Piece (f1DropQ0 H₁) 0) = fun u => H₁ (u.1, -u.2) := by
          funext u; simp [f1NegMom, f1Piece, f1DropQ0]
        rw [hf0, hf1, hP1, hP2]; ring
      | succ r =>
        have hz : ∀ (F : F1PhasePt → ℂ),
            f1IterP ![a0, a1, (1 - d).toNat - (r + 1) - a0 - a1]
              (f1IterY ![a0, a1, (1 - d).toNat - (r + 1) - a0 - a1]
                (f1NegMom (f1Piece (f1DropQ0 F) (r + 1)))) q = 0 := by
          intro F
          have h0 : ∀ w ∈ f1ConicSector, f1NegMom (f1Piece (f1DropQ0 F) (r + 1)) w = 0 := by
            intro w _; simp [f1NegMom, f1Piece, f1DropQ0]
          rw [i4_f1IterP_congr _ (fun w hw => (i4_f1IterY_congr _ h0 w hw).trans (i4_f1IterY_zero _ w hw)) q hq]
          exact i4_f1IterP_zero _ q hq
        rw [hz, hz, hz]; ring
    rw [hAdj, i4_f1DropAdjoint_Q0_monom 1 3 1 0 (by norm_num) (1 - d).toNat q hq,
        i4_f1DropAdjoint_Q0_monom 1 0 2 1 (by norm_num) (1 - d).toNat q hq]
    cases hk : (1 - d).toNat with
    | zero => simp [f1DropQ0, H_an, H₀, H₁]; ring
    | succ m =>
      have hp0 : (∏ i ∈ Finset.range (m + 1), ((0 + i : ℕ) : ℂ)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_range.mpr (Nat.zero_lt_succ m)) (by simp)
      have hp1 : (∏ i ∈ Finset.range (m + 1), ((0 - i : ℕ) : ℂ)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_range.mpr (Nat.zero_lt_succ m)) (by simp)
      rw [hp0, hp1]; simp [f1DropQ0]
  let b : ℕ → F1ZSym := fun k d y p =>
    ((k.factorial : ℂ))⁻¹ * iteratedDeriv k (fun a => f1OfDrop 1 (f1SkewLift (H_an a)) d y p) 0
  have hb_eq : ∀ k, f1ZEqOn f1ConicSector (b k) (if k = 0 then A else if k = 1 then B else f1ZZero) := by
    intro k d q hq
    have hfun : (fun a => f1OfDrop 1 (f1SkewLift (H_an a)) d q.1 q.2) = fun a => A d q.1 q.2 + a * B d q.1 q.2 :=
      funext fun a => hBan_lin a d q hq
    simp only [b, hfun, i4_iteratedDeriv_affine]
    cases k with
    | zero => simp
    | succ k =>
      cases k with
      | zero => simp
      | succ m => simp [f1ZZero]
  -- Helper algebra for `f1ZProd` on `f1ConicSector` from `hF1_prod` + `hF1_ord`
  have hProdAn : ∀ {m n : ℤ} {P Q : F1ZSym},
      f1ZIsAnalytic m f1ConicSector P → f1ZIsAnalytic n f1ConicSector Q →
      f1ZIsAnalytic (m + n) f1ConicSector (f1ZProd m n P Q) := fun hP hQ =>
    i4_f1ZIsAnalytic_ofDrop (hF1_prod f1ConicSector _ _ 0 (f1ToDrop _ _) (f1ToDrop _ _) (f1ToDrop 0 f1ZOne)
      hP.2 hQ.2 i4_f1ZIsAnalytic_one.2).2.2.2
  have hProdOneL : ∀ {m : ℤ} {P : F1ZSym}, f1ZIsAnalytic m f1ConicSector P →
      f1ZEqOn f1ConicSector (f1ZProd 0 m f1ZOne P) P := by
    intro m P hP d q hq
    by_cases hd : d ≤ m
    · have h1 := (hF1_prod f1ConicSector m 0 0 (f1ToDrop m P) (f1ToDrop 0 f1ZOne) (f1ToDrop 0 f1ZOne)
        hP.2 i4_f1ZIsAnalytic_one.2 i4_f1ZIsAnalytic_one.2).1 (m - d).toNat q hq
      have hdrop : f1ToDrop 0 f1ZOne = f1DropOne := by
        funext r y p; simp [f1ToDrop, f1ZOne, f1OfDrop]
      have hsub : m - ((m - d).toNat : ℤ) = d := by omega
      simp only [f1ZProd, f1OfDrop, zero_add, hd, ↓reduceIte, hdrop]
      rw [h1]; dsimp only [f1ToDrop]; rw [hsub]
    · simp only [f1ZProd, f1OfDrop, zero_add, hd, ↓reduceIte]
      exact (hP.1 d (not_le.mp hd) q hq).symm
  have hProdOneR : ∀ {m : ℤ} {P : F1ZSym}, f1ZIsAnalytic m f1ConicSector P →
      f1ZEqOn f1ConicSector (f1ZProd m 0 P f1ZOne) P := by
    intro m P hP d q hq
    by_cases hd : d ≤ m
    · have h1 := (hF1_prod f1ConicSector m 0 0 (f1ToDrop m P) (f1ToDrop 0 f1ZOne) (f1ToDrop 0 f1ZOne)
        hP.2 i4_f1ZIsAnalytic_one.2 i4_f1ZIsAnalytic_one.2).2.1 (m - d).toNat q hq
      have hdrop : f1ToDrop 0 f1ZOne = f1DropOne := by
        funext r y p; simp [f1ToDrop, f1ZOne, f1OfDrop]
      have hsub : m - ((m - d).toNat : ℤ) = d := by omega
      simp only [f1ZProd, f1OfDrop, add_zero, hd, ↓reduceIte, hdrop]
      rw [h1]; dsimp only [f1ToDrop]; rw [hsub]
    · simp only [f1ZProd, f1OfDrop, add_zero, hd, ↓reduceIte]
      exact (hP.1 d (not_le.mp hd) q hq).symm
  have hProdOrd : ∀ {m m' n n' : ℤ} {P Q : F1ZSym}, m ≤ m' → n ≤ n' →
      f1ZIsAnalytic m f1ConicSector P → f1ZIsAnalytic n f1ConicSector Q →
      f1ZEqOn f1ConicSector (f1ZProd m' n' P Q) (f1ZProd m n P Q) := fun {m m' n n' P Q} hm hn hP hQ =>
    (hF1_ord f1ConicSector m m' n n' P Q hm hn hP hQ).1
  have hProdAssoc : ∀ {m n l : ℤ} {P Q R : F1ZSym},
      f1ZIsAnalytic m f1ConicSector P → f1ZIsAnalytic n f1ConicSector Q → f1ZIsAnalytic l f1ConicSector R →
      f1ZEqOn f1ConicSector (f1ZProd (m + n) l (f1ZProd m n P Q) R) (f1ZProd m (n + l) P (f1ZProd n l Q R)) := by
    intro m n l P Q R hP hQ hR d q hq
    unfold f1ZProd
    have hEq1 : f1ToDrop (m + n) (f1OfDrop (m + n) (f1DropProd (f1ToDrop m P) (f1ToDrop n Q))) =
        f1DropProd (f1ToDrop m P) (f1ToDrop n Q) := by
      funext r y p; simp only [f1ToDrop, f1OfDrop, sub_le_self_iff, Nat.cast_nonneg, ↓reduceIte]
      have : (m + n - (m + n - (r : ℤ))).toNat = r := by omega
      rw [this]
    have hEq2 : f1ToDrop (n + l) (f1OfDrop (n + l) (f1DropProd (f1ToDrop n Q) (f1ToDrop l R))) =
        f1DropProd (f1ToDrop n Q) (f1ToDrop l R) := by
      funext r y p; simp only [f1ToDrop, f1OfDrop, sub_le_self_iff, Nat.cast_nonneg, ↓reduceIte]
      have : (n + l - (n + l - (r : ℤ))).toNat = r := by omega
      rw [this]
    rw [hEq1, hEq2]
    unfold f1OfDrop
    rw [add_assoc]
    split_ifs with hd
    · exact (hF1_prod f1ConicSector m n l (f1ToDrop m P) (f1ToDrop n Q) (f1ToDrop l R)
        hP.2 hQ.2 hR.2).2.2.1 (m + (n + l) - d).toNat q hq
    · rfl
  have hAA_an : f1ZIsAnalytic 2 f1ConicSector (f1ZProd 1 1 A A) := hProdAn hA_an hA_an
  have hAB_an : f1ZIsAnalytic 2 f1ConicSector (f1ZProd 1 1 A B) := hProdAn hA_an hB_an
  have hBA_an : f1ZIsAnalytic 2 f1ConicSector (f1ZProd 1 1 B A) := hProdAn hB_an hA_an
  have hAAA_an : f1ZIsAnalytic 3 f1ConicSector (f1ZProd 1 2 A (f1ZProd 1 1 A A)) := hProdAn hA_an hAA_an
  have hB_an2 : f1ZIsAnalytic 2 f1ConicSector B :=
    ⟨fun d hd q hq => hB_an.1 d (by omega) q hq,
     (hF1_prod f1ConicSector 0 1 0 (f1ToDrop 0 f1ZOne) (f1ToDrop 1 B) (f1ToDrop 0 f1ZOne)
        i4_f1ZIsAnalytic_one.2 hB_an.2 i4_f1ZIsAnalytic_one.2).2.2.2 |> fun _ => by
      refine ⟨i4_f1ConicSector_isOpen, i4_f1ConicSector_isConic, ?_, ?_⟩
      · intro r
        cases r with
        | zero =>
          have hz : ∀ q ∈ f1ConicSector, f1Piece (f1ToDrop 2 B) 0 q = 0 := fun q hq =>
            hB_an.1 2 (by omega) q hq
          refine ⟨i4_analyticOnNhd_congr (analyticOnNhd_const (v := (0 : ℂ))) (fun q hq => (hz q hq).symm),
            fun q hq c hc => by rw [hz q hq, hz _ (i4_f1ConicSector_isConic q hq c hc), mul_zero]⟩
        | succ r =>
          have heq : f1Piece (f1ToDrop 2 B) (r + 1) = f1Piece (f1ToDrop 1 B) r := by
            funext q; simp only [f1Piece, f1ToDrop]; congr 1; omega
          rw [heq]
          have := hB_an.2.2.2.1 r
          refine ⟨this.1, fun q hq c hc => ?_⟩
          have h2 : (2 : ℤ) - ((r + 1 : ℕ) : ℤ) = (1 : ℤ) - (r : ℤ) := by omega
          rw [h2]; exact this.2 q hq c hc
      · intro K hK hKsub
        obtain ⟨M, A₀, hM, hA₀, hBd⟩ := hB_an.2.2.2.2 K hK hKsub
        refine ⟨M, max A₀ 1, hM, lt_max_of_lt_left hA₀, fun r q hq => ?_⟩
        cases r with
        | zero =>
          have hz : f1ToDrop 2 B 0 q.1 q.2 = 0 := hB_an.1 2 (by omega) q (hKsub hq)
          rw [hz, norm_zero]; positivity
        | succ r =>
          have heq : f1ToDrop 2 B (r + 1) q.1 q.2 = f1ToDrop 1 B r q.1 q.2 := by
            simp only [f1ToDrop]; congr 1; omega
          rw [heq]
          have h1 := hBd r q hq
          have hpow : A₀ ^ r ≤ (max A₀ 1) ^ (r + 1) := by
            calc A₀ ^ r ≤ (max A₀ 1) ^ r := pow_le_pow_left₀ hA₀.le (le_max_left _ _) r
              _ ≤ (max A₀ 1) ^ r * max A₀ 1 := le_mul_of_one_le_right (by positivity) (le_max_right _ _)
              _ = (max A₀ 1) ^ (r + 1) := by rw [pow_succ]
          have hfac : (r.factorial : ℝ) ≤ ((r + 1).factorial : ℝ) := by
            exact_mod_cast Nat.factorial_le (Nat.le_succ r)
          calc ‖f1ToDrop 1 B r q.1 q.2‖ ≤ M * A₀ ^ r * (r.factorial : ℝ) := h1
            _ ≤ M * (max A₀ 1) ^ (r + 1) * ((r + 1).factorial : ℝ) := by gcongr⟩
  -- Exact `ε^0, ε^1, ε^2, ε^3` coefficients of `U_an := f4FiniteFundUnit 3 b`
  let U_an := f4FiniteFundUnit 3 b
  have hU0 : f1ZEqOn f1ConicSector (f1JetCoeff 3 0 U_an) f1ZOne := by
    intro d q hq
    dsimp only [U_an, f4FiniteFundUnit, f4FiniteFundUnitAt]
    rw [i4_f1JetCoeff_ofCoeffs (by omega)]
    simp [f4FiniteFundCoeff, f1ZSmul]
  have hU1 : f1ZEqOn f1ConicSector (f1JetCoeff 3 1 U_an) A := by
    intro d q hq
    dsimp only [U_an, f4FiniteFundUnit, f4FiniteFundUnitAt]
    rw [i4_f1JetCoeff_ofCoeffs (by omega)]
    simp only [one_pow, f1ZSmul, one_mul, f4FiniteFundCoeff, Finset.sum_range_one, Nat.sub_zero,
      Nat.cast_zero, Nat.cast_one, zero_add, inv_one]
    rw [i4_f1ZProd_congr (hb_eq 0) (fun _ _ _ => rfl) d q hq]
    exact hProdOneR hA_an d q hq
  have hU2 : f1ZEqOn f1ConicSector (f1JetCoeff 3 2 U_an) (f1ZSmul (1 / 2 : ℂ) (f1ZAdd (f1ZProd 1 1 A A) B)) := by
    intro d q hq
    dsimp only [U_an, f4FiniteFundUnit, f4FiniteFundUnitAt]
    rw [i4_f1JetCoeff_ofCoeffs (by omega)]
    simp only [one_pow, f1ZSmul, one_mul, f1ZAdd]
    rw [f4FiniteFundCoeff]
    simp only [f1ZSmul, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.sub_zero, Nat.sub_self,
      Nat.cast_add, Nat.cast_zero, Nat.cast_one]
    have hc0 : f4FiniteFundCoeff b 0 = f1ZOne := by simp [f4FiniteFundCoeff]
    rw [hc0]
    have hc1 : f1ZEqOn f1ConicSector (f4FiniteFundCoeff b 1) A := by
      intro d' q' hq'
      simpa [U_an, f4FiniteFundUnit, f4FiniteFundUnitAt, i4_f1JetCoeff_ofCoeffs (show 1 ≤ 3 by omega), f1ZSmul]
        using hU1 d' q' hq'
    have ht0 : f1ZProd 1 1 (b 0) (f4FiniteFundCoeff b 1) d q.1 q.2 = f1ZProd 1 1 A A d q.1 q.2 :=
      i4_f1ZProd_congr (hb_eq 0) hc1 d q hq
    have ht1 : f1ZProd 1 0 (b 1) f1ZOne d q.1 q.2 = B d q.1 q.2 :=
      (i4_f1ZProd_congr (hb_eq 1) (fun _ _ _ => rfl) d q hq).trans (hProdOneR hB_an d q hq)
    rw [ht0, ht1]
    ring
  have hU3 : f1ZEqOn f1ConicSector (f1JetCoeff 3 3 U_an)
      (f1ZAdd (f1ZSmul (1 / 6 : ℂ) (f1ZProd 1 2 A (f1ZProd 1 1 A A)))
        (f1ZAdd (f1ZSmul (1 / 6 : ℂ) (f1ZProd 1 1 A B)) (f1ZSmul (1 / 3 : ℂ) (f1ZProd 1 1 B A)))) := by
    intro d q hq
    dsimp only [U_an, f4FiniteFundUnit, f4FiniteFundUnitAt]
    rw [i4_f1JetCoeff_ofCoeffs (by omega)]
    simp only [one_pow, f1ZSmul, one_mul, f1ZAdd]
    rw [f4FiniteFundCoeff]
    simp only [f1ZSmul, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.sub_zero, Nat.sub_self,
      show (2 : ℕ) - 1 = 1 by decide, Nat.cast_add, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat]
    have hc0 : f4FiniteFundCoeff b 0 = f1ZOne := by simp [f4FiniteFundCoeff]
    rw [hc0]
    have hc1 : f1ZEqOn f1ConicSector (f4FiniteFundCoeff b 1) A := by
      intro d' q' hq'
      simpa [U_an, f4FiniteFundUnit, f4FiniteFundUnitAt, i4_f1JetCoeff_ofCoeffs (show 1 ≤ 3 by omega), f1ZSmul]
        using hU1 d' q' hq'
    have hc2 : f1ZEqOn f1ConicSector (f4FiniteFundCoeff b 2) (f1ZSmul (1 / 2 : ℂ) (f1ZAdd (f1ZProd 1 1 A A) B)) := by
      intro d' q' hq'
      simpa [U_an, f4FiniteFundUnit, f4FiniteFundUnitAt, i4_f1JetCoeff_ofCoeffs (show 2 ≤ 3 by omega), f1ZSmul]
        using hU2 d' q' hq'
    have ht0 : f1ZProd 1 2 (b 0) (f4FiniteFundCoeff b 2) d q.1 q.2 =
        (1 / 2 : ℂ) * (f1ZProd 1 2 A (f1ZProd 1 1 A A) d q.1 q.2 + f1ZProd 1 1 A B d q.1 q.2) := by
      rw [i4_f1ZProd_congr (hb_eq 0) hc2 d q hq]
      simp only [↓reduceIte]
      rw [i4_f1ZProd_smul_right A (1 / 2 : ℂ) (i4_f1ZIsAnalytic_add hAA_an hB_an2) d q hq,
          f1ZSmul, i4_f1ZProd_add_right A hAA_an hB_an2 d q hq, f1ZAdd,
          hProdOrd le_rfl (by omega) hA_an hB_an d q hq]
    have ht1 : f1ZProd 1 1 (b 1) (f4FiniteFundCoeff b 1) d q.1 q.2 = f1ZProd 1 1 B A d q.1 q.2 :=
      i4_f1ZProd_congr (hb_eq 1) hc1 d q hq
    have ht2 : f1ZProd 1 0 (b 2) f1ZOne d q.1 q.2 = 0 :=
      (i4_f1ZProd_congr (hb_eq 2) (fun _ _ _ => rfl) d q hq).trans (i4_f1ZProd_zero_left 1 0 f1ZOne d q hq)
    rw [ht0, ht1, ht2]
    ring
  -- Exact `ε^0, ε^1, ε^2, ε^3` coefficients of `E_old := f1JetExp 3 (f1JetNeg 3 B_old)`
  let B_old := f1JetOfCoeffs 3 fun r => if r = 0 then f1ZZero else f1OfDrop 1 (f1SkewLift (H_old r))
  let M := f1JetNeg 3 B_old
  have hM0 : f1ZEqOn f1ConicSector (f1JetCoeff 3 0 M) f1ZZero := by
    intro d q hq; dsimp only [M, B_old]; rw [i4_f1JetCoeff_neg, i4_f1JetCoeff_ofCoeffs (by omega)]; simp [f1ZZero]
  have hM1 : f1ZEqOn f1ConicSector (f1JetCoeff 3 1 M) (f1ZSmul (-1) A) := by
    intro d q hq; dsimp only [M, B_old]; rw [i4_f1JetCoeff_neg, i4_f1JetCoeff_ofCoeffs (by omega)]; simp [H_old, A, f1ZSmul]
  have hM2 : f1ZEqOn f1ConicSector (f1JetCoeff 3 2 M) (f1ZSmul (-(1 / 2 : ℂ)) B) := by
    intro d q hq
    dsimp only [M, B_old]
    rw [i4_f1JetCoeff_neg, i4_f1JetCoeff_ofCoeffs (by omega)]
    simp only [show (2 : ℕ) ≠ 0 by decide, ↓reduceIte, hB2_eq d q hq, f1ZSmul]
    ring
  have hM3 : f1ZEqOn f1ConicSector (f1JetCoeff 3 3 M) (f1ZSmul (-1) C) := by
    intro d q hq
    dsimp only [M, B_old]
    rw [i4_f1JetCoeff_neg, i4_f1JetCoeff_ofCoeffs (by omega)]
    simp [H_old, C, f1ZSmul]
  have hPow1 : ∀ k ≤ 3, f1ZEqOn f1ConicSector (f1JetCoeff 3 k (f1JetPow 3 1 M 1)) (f1JetCoeff 3 k M) := by
    intro k hk d q hq
    simp only [f1JetPow, f1JetProd, i4_f1JetCoeff_ofCoeffs hk, Nat.cast_zero, zero_mul]
    rw [Finset.sum_eq_single k]
    · simp only [Nat.sub_self, i4_f1JetCoeff_one 3 0 (Nat.zero_le 3), ↓reduceIte]
      interval_cases k
      · exact (i4_f1ZProd_congr hM0 (fun _ _ _ => rfl) d q hq).trans
          ((i4_f1ZProd_zero_left 1 0 f1ZOne d q hq).trans (hM0 d q hq).symm)
      · exact (i4_f1ZProd_congr hM1 (fun _ _ _ => rfl) d q hq).trans
          ((hProdOneR (i4_f1ZIsAnalytic_smul (-1) hA_an) d q hq).trans (hM1 d q hq).symm)
      · exact (i4_f1ZProd_congr hM2 (fun _ _ _ => rfl) d q hq).trans
          ((hProdOneR (i4_f1ZIsAnalytic_smul (-(1 / 2 : ℂ)) hB_an) d q hq).trans (hM2 d q hq).symm)
      · exact (i4_f1ZProd_congr hM3 (fun _ _ _ => rfl) d q hq).trans
          ((hProdOneR (i4_f1ZIsAnalytic_smul (-1) hC_an) d q hq).trans (hM3 d q hq).symm)
    · intro a ha hne
      have hne0 : k - a ≠ 0 := by have := Finset.mem_range.mp ha; omega
      simp only [i4_f1JetCoeff_one 3 (k - a) (by omega), hne0, ↓reduceIte]
      exact i4_f1ZProd_zero_right 1 0 _ d q hq
    · intro hmem; exfalso; exact hmem (Finset.mem_range.mpr (Nat.lt_succ_self k))
  have hEqTrans : ∀ {P Q R : F1ZSym}, f1ZEqOn f1ConicSector P Q → f1ZEqOn f1ConicSector Q R →
      f1ZEqOn f1ConicSector P R := fun h1 h2 d q hq => (h1 d q hq).trans (h2 d q hq)
  have hPow2_0 : f1ZEqOn f1ConicSector (f1JetCoeff 3 0 (f1JetPow 3 1 M 2)) f1ZZero := by
    intro d q hq
    rw [f1JetPow]
    simp only [f1JetProd, i4_f1JetCoeff_ofCoeffs (Nat.zero_le 3), zero_add, Finset.sum_range_one, Nat.sub_zero,
      Nat.cast_one, one_mul]
    exact (i4_f1ZProd_congr hM0 (fun _ _ _ => rfl) d q hq).trans (i4_f1ZProd_zero_left 1 1 _ d q hq)
  have hPow2_1 : f1ZEqOn f1ConicSector (f1JetCoeff 3 1 (f1JetPow 3 1 M 2)) f1ZZero := by
    intro d q hq
    rw [f1JetPow]
    simp only [f1JetProd, i4_f1JetCoeff_ofCoeffs (show 1 ≤ 3 by omega), Finset.sum_range_succ,
      Finset.sum_range_zero, zero_add, Nat.sub_zero, Nat.sub_self, Nat.cast_one, one_mul]
    rw [(i4_f1ZProd_congr hM0 (fun _ _ _ => rfl) d q hq).trans (i4_f1ZProd_zero_left 1 1 _ d q hq),
        (i4_f1ZProd_congr (fun _ _ _ => rfl) (hEqTrans (hPow1 0 (by omega)) hM0) d q hq).trans
          (i4_f1ZProd_zero_right 1 1 _ d q hq)]
    simp [f1ZZero]
  have hPow2_2 : f1ZEqOn f1ConicSector (f1JetCoeff 3 2 (f1JetPow 3 1 M 2)) (f1ZProd 1 1 A A) := by
    intro d q hq
    rw [f1JetPow]
    simp only [f1JetProd, i4_f1JetCoeff_ofCoeffs (show 2 ≤ 3 by omega), Finset.sum_range_succ,
      Finset.sum_range_zero, zero_add, Nat.sub_zero, Nat.sub_self, show (2 : ℕ) - 1 = 1 by decide,
      Nat.cast_one, one_mul]
    rw [(i4_f1ZProd_congr hM0 (fun _ _ _ => rfl) d q hq).trans (i4_f1ZProd_zero_left 1 1 _ d q hq),
        (i4_f1ZProd_congr (fun _ _ _ => rfl) (hEqTrans (hPow1 0 (by omega)) hM0) d q hq).trans
          (i4_f1ZProd_zero_right 1 1 _ d q hq)]
    have h11 : f1ZProd 1 1 (f1JetCoeff 3 1 M) (f1JetCoeff 3 1 (f1JetPow 3 1 M 1)) d q.1 q.2 = f1ZProd 1 1 A A d q.1 q.2 := by
      rw [i4_f1ZProd_congr hM1 (hEqTrans (hPow1 1 (by omega)) hM1) d q hq,
          i4_f1ZProd_smul_left (-1) _ hA_an d q hq, f1ZSmul,
          i4_f1ZProd_smul_right A (-1) hA_an d q hq, f1ZSmul]
      ring
    rw [h11]; simp [f1ZZero]
  have hPow2_3 : f1ZEqOn f1ConicSector (f1JetCoeff 3 3 (f1JetPow 3 1 M 2))
      (f1ZSmul (1 / 2 : ℂ) (f1ZAdd (f1ZProd 1 1 A B) (f1ZProd 1 1 B A))) := by
    intro d q hq
    rw [f1JetPow]
    simp only [f1JetProd, i4_f1JetCoeff_ofCoeffs (show 3 ≤ 3 by omega), Finset.sum_range_succ,
      Finset.sum_range_zero, zero_add, Nat.sub_zero, Nat.sub_self, show (3 : ℕ) - 1 = 2 by decide,
      show (3 : ℕ) - 2 = 1 by decide, Nat.cast_one, one_mul]
    rw [(i4_f1ZProd_congr hM0 (fun _ _ _ => rfl) d q hq).trans (i4_f1ZProd_zero_left 1 1 _ d q hq),
        (i4_f1ZProd_congr (fun _ _ _ => rfl) (hEqTrans (hPow1 0 (by omega)) hM0) d q hq).trans
          (i4_f1ZProd_zero_right 1 1 _ d q hq)]
    have h12 : f1ZProd 1 1 (f1JetCoeff 3 1 M) (f1JetCoeff 3 2 (f1JetPow 3 1 M 1)) d q.1 q.2 =
        (1 / 2 : ℂ) * f1ZProd 1 1 A B d q.1 q.2 := by
      rw [i4_f1ZProd_congr hM1 (hEqTrans (hPow1 2 (by omega)) hM2) d q hq,
          i4_f1ZProd_smul_left (-1) _ hA_an d q hq, f1ZSmul,
          i4_f1ZProd_smul_right A (-(1 / 2 : ℂ)) hB_an d q hq, f1ZSmul]
      ring
    have h21 : f1ZProd 1 1 (f1JetCoeff 3 2 M) (f1JetCoeff 3 1 (f1JetPow 3 1 M 1)) d q.1 q.2 =
        (1 / 2 : ℂ) * f1ZProd 1 1 B A d q.1 q.2 := by
      rw [i4_f1ZProd_congr hM2 (hEqTrans (hPow1 1 (by omega)) hM1) d q hq,
          i4_f1ZProd_smul_left (-(1 / 2 : ℂ)) _ hB_an d q hq, f1ZSmul,
          i4_f1ZProd_smul_right B (-1) hA_an d q hq, f1ZSmul]
      ring
    rw [h12, h21]; simp [f1ZSmul, f1ZAdd, f1ZZero]; ring
  have hPow3_0 : f1ZEqOn f1ConicSector (f1JetCoeff 3 0 (f1JetPow 3 1 M 3)) f1ZZero := by
    intro d q hq
    rw [f1JetPow]
    simp only [f1JetProd, i4_f1JetCoeff_ofCoeffs (Nat.zero_le 3), zero_add, Finset.sum_range_one, Nat.sub_zero]
    exact (i4_f1ZProd_congr hM0 (fun _ _ _ => rfl) d q hq).trans (i4_f1ZProd_zero_left 1 _ _ d q hq)
  have hPow3_1 : f1ZEqOn f1ConicSector (f1JetCoeff 3 1 (f1JetPow 3 1 M 3)) f1ZZero := by
    intro d q hq
    rw [f1JetPow]
    simp only [f1JetProd, i4_f1JetCoeff_ofCoeffs (show 1 ≤ 3 by omega), Finset.sum_range_succ,
      Finset.sum_range_zero, zero_add, Nat.sub_zero, Nat.sub_self, show ((2 : ℕ) : ℤ) * 1 = 2 by decide]
    rw [(i4_f1ZProd_congr hM0 (fun _ _ _ => rfl) d q hq).trans (i4_f1ZProd_zero_left 1 2 _ d q hq),
        (i4_f1ZProd_congr (fun _ _ _ => rfl) hPow2_0 d q hq).trans (i4_f1ZProd_zero_right 1 2 _ d q hq)]
    simp [f1ZZero]
  have hPow3_2 : f1ZEqOn f1ConicSector (f1JetCoeff 3 2 (f1JetPow 3 1 M 3)) f1ZZero := by
    intro d q hq
    rw [f1JetPow]
    simp only [f1JetProd, i4_f1JetCoeff_ofCoeffs (show 2 ≤ 3 by omega), Finset.sum_range_succ,
      Finset.sum_range_zero, zero_add, Nat.sub_zero, Nat.sub_self, show (2 : ℕ) - 1 = 1 by decide,
      show ((2 : ℕ) : ℤ) * 1 = 2 by decide]
    rw [(i4_f1ZProd_congr hM0 (fun _ _ _ => rfl) d q hq).trans (i4_f1ZProd_zero_left 1 2 _ d q hq),
        (i4_f1ZProd_congr (fun _ _ _ => rfl) hPow2_1 d q hq).trans (i4_f1ZProd_zero_right 1 2 _ d q hq),
        (i4_f1ZProd_congr (fun _ _ _ => rfl) hPow2_0 d q hq).trans (i4_f1ZProd_zero_right 1 2 _ d q hq)]
    simp [f1ZZero]
  have hPow3_3 : f1ZEqOn f1ConicSector (f1JetCoeff 3 3 (f1JetPow 3 1 M 3))
      (f1ZSmul (-1) (f1ZProd 1 2 A (f1ZProd 1 1 A A))) := by
    intro d q hq
    rw [f1JetPow]
    simp only [f1JetProd, i4_f1JetCoeff_ofCoeffs (show 3 ≤ 3 by omega), Finset.sum_range_succ,
      Finset.sum_range_zero, zero_add, Nat.sub_zero, Nat.sub_self, show (3 : ℕ) - 1 = 2 by decide,
      show (3 : ℕ) - 2 = 1 by decide, show ((2 : ℕ) : ℤ) * 1 = 2 by decide]
    rw [(i4_f1ZProd_congr hM0 (fun _ _ _ => rfl) d q hq).trans (i4_f1ZProd_zero_left 1 2 _ d q hq),
        (i4_f1ZProd_congr (fun _ _ _ => rfl) hPow2_1 d q hq).trans (i4_f1ZProd_zero_right 1 2 _ d q hq),
        (i4_f1ZProd_congr (fun _ _ _ => rfl) hPow2_0 d q hq).trans (i4_f1ZProd_zero_right 1 2 _ d q hq)]
    have h12 : f1ZProd 1 2 (f1JetCoeff 3 1 M) (f1JetCoeff 3 2 (f1JetPow 3 1 M 2)) d q.1 q.2 =
        -(f1ZProd 1 2 A (f1ZProd 1 1 A A) d q.1 q.2) := by
      rw [i4_f1ZProd_congr hM1 hPow2_2 d q hq, i4_f1ZProd_smul_left (-1) _ hA_an d q hq, f1ZSmul]
      ring
    rw [h12]; simp [f1ZSmul, f1ZZero]
  let E_old := f1JetExp 3 M
  have hExpCoeff : ∀ k d y p, f1JetCoeff 3 k E_old d y p =
      ∑ j ∈ Finset.range 4, ((j.factorial : ℂ))⁻¹ * f1JetCoeff 3 k (f1JetPow 3 1 M j) d y p := by
    intro k d y p
    unfold f1JetCoeff E_old f1JetExp
    rw [map_sum, Polynomial.finsetSum_coeff]
    apply Finset.sum_congr rfl; intro j _
    rw [map_smul, Polynomial.coeff_smul, smul_eq_mul]
  have hE0 : f1ZEqOn f1ConicSector (f1JetCoeff 3 0 E_old) f1ZOne := by
    intro d q hq
    rw [hExpCoeff, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    rw [hPow1 0 (by omega) d q hq, hM0 d q hq, hPow2_0 d q hq, hPow3_0 d q hq]
    simp [f1JetPow, i4_f1JetCoeff_one 3 0 (Nat.zero_le 3), f1ZZero]
  have hE1 : f1ZEqOn f1ConicSector (f1JetCoeff 3 1 E_old) (f1ZSmul (-1) A) := by
    intro d q hq
    rw [hExpCoeff, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    rw [hPow1 1 (by omega) d q hq, hM1 d q hq, hPow2_1 d q hq, hPow3_1 d q hq]
    simp [f1JetPow, i4_f1JetCoeff_one 3 1 (by omega), f1ZZero, f1ZSmul]
  have hE2 : f1ZEqOn f1ConicSector (f1JetCoeff 3 2 E_old)
      (f1ZAdd (f1ZSmul (-(1 / 2 : ℂ)) B) (f1ZSmul (1 / 2 : ℂ) (f1ZProd 1 1 A A))) := by
    intro d q hq
    rw [hExpCoeff, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    rw [hPow1 2 (by omega) d q hq, hM2 d q hq, hPow2_2 d q hq, hPow3_2 d q hq]
    simp only [f1JetPow, i4_f1JetCoeff_one 3 2 (by omega), show (2 : ℕ) ≠ 0 by decide,
      ↓reduceIte, f1ZZero, f1ZSmul, f1ZAdd, Nat.factorial_zero, Nat.factorial_one,
      show (2 : ℕ).factorial = 2 by decide, show (3 : ℕ).factorial = 6 by decide, Nat.cast_one, Nat.cast_ofNat]
    ring
  have hE3 : f1ZEqOn f1ConicSector (f1JetCoeff 3 3 E_old)
      (f1ZAdd (f1ZSmul (-1) C)
        (f1ZAdd (f1ZSmul (1 / 4 : ℂ) (f1ZAdd (f1ZProd 1 1 A B) (f1ZProd 1 1 B A)))
          (f1ZSmul (-(1 / 6 : ℂ)) (f1ZProd 1 2 A (f1ZProd 1 1 A A))))) := by
    intro d q hq
    rw [hExpCoeff, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    rw [hPow1 3 (by omega) d q hq, hM3 d q hq, hPow2_3 d q hq, hPow3_3 d q hq]
    simp only [f1JetPow, i4_f1JetCoeff_one 3 3 (by omega), show (3 : ℕ) ≠ 0 by decide,
      ↓reduceIte, f1ZZero, f1ZSmul, f1ZAdd, Nat.factorial_zero, Nat.factorial_one,
      show (2 : ℕ).factorial = 2 by decide, show (3 : ℕ).factorial = 6 by decide, Nat.cast_one, Nat.cast_ofNat]
    ring
  -- Now compute all 4 amplitude coefficients of `W = f4FiniteEquivUnit 3 U_an B_old = U_an ∘ E_old`
  let W := f4FiniteEquivUnit 3 U_an B_old
  let W3 : F1ZSym := f1OfDrop (-1) (f1DropQ0 (fun q : F1PhasePt => (1 / 4 : ℂ) * (q.1 0) ^ 0 * (q.2 1) ^ 3 / (q.2 0) ^ 4))
  have hE_def : f1JetExp 3 (f1JetNeg 3 B_old) = E_old := rfl
  have hW0 : f1ZEqOn f1ConicSector (f1JetCoeff 3 0 W) f1ZOne := by
    intro d q hq
    simp only [W, f4FiniteEquivUnit, f1JetProd, i4_f1JetCoeff_ofCoeffs (Nat.zero_le 3),
      zero_add, Finset.sum_range_one, Nat.sub_zero, Nat.cast_ofNat, hE_def]
    exact (i4_f1ZProd_congr hU0 hE0 d q hq).trans
      ((hProdOrd (show (0 : ℤ) ≤ 3 by omega) (show (0 : ℤ) ≤ 3 by omega)
        i4_f1ZIsAnalytic_one i4_f1ZIsAnalytic_one d q hq).trans
        (hProdOneL i4_f1ZIsAnalytic_one d q hq))
  have hW1 : f1ZEqOn f1ConicSector (f1JetCoeff 3 1 W) f1ZZero := by
    intro d q hq
    simp only [W, f4FiniteEquivUnit, f1JetProd, i4_f1JetCoeff_ofCoeffs (show 1 ≤ 3 by omega),
      Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.sub_zero, Nat.sub_self,
      Nat.cast_ofNat, hE_def]
    have ht0 : f1ZProd 3 3 (f1JetCoeff 3 0 U_an) (f1JetCoeff 3 1 E_old) d q.1 q.2 = -A d q.1 q.2 := by
      rw [i4_f1ZProd_congr hU0 hE1 d q hq,
          hProdOrd (by omega) (by omega) i4_f1ZIsAnalytic_one (i4_f1ZIsAnalytic_smul (-1) hA_an) d q hq,
          hProdOneL (i4_f1ZIsAnalytic_smul (-1) hA_an) d q hq, f1ZSmul]
      ring
    have ht1 : f1ZProd 3 3 (f1JetCoeff 3 1 U_an) (f1JetCoeff 3 0 E_old) d q.1 q.2 = A d q.1 q.2 := by
      rw [i4_f1ZProd_congr hU1 hE0 d q hq,
          hProdOrd (by omega) (by omega) hA_an i4_f1ZIsAnalytic_one d q hq,
          hProdOneR hA_an d q hq]
    rw [ht0, ht1]; simp [f1ZZero]
  have hW2 : f1ZEqOn f1ConicSector (f1JetCoeff 3 2 W) f1ZZero := by
    intro d q hq
    simp only [W, f4FiniteEquivUnit, f1JetProd, i4_f1JetCoeff_ofCoeffs (show 2 ≤ 3 by omega),
      Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.sub_zero, Nat.sub_self,
      show (2 : ℕ) - 1 = 1 by decide, Nat.cast_ofNat, hE_def]
    have hE2_an := i4_f1ZIsAnalytic_add (i4_f1ZIsAnalytic_smul (-(1 / 2 : ℂ)) hB_an2)
      (i4_f1ZIsAnalytic_smul (1 / 2 : ℂ) hAA_an)
    have hU2_an := i4_f1ZIsAnalytic_smul (1 / 2 : ℂ) (i4_f1ZIsAnalytic_add hAA_an hB_an2)
    have ht0 : f1ZProd 3 3 (f1JetCoeff 3 0 U_an) (f1JetCoeff 3 2 E_old) d q.1 q.2 =
        -(1 / 2 : ℂ) * B d q.1 q.2 + (1 / 2 : ℂ) * f1ZProd 1 1 A A d q.1 q.2 := by
      rw [i4_f1ZProd_congr hU0 hE2 d q hq,
          hProdOrd (by omega) (by omega) i4_f1ZIsAnalytic_one hE2_an d q hq,
          hProdOneL hE2_an d q hq, f1ZAdd, f1ZSmul, f1ZSmul]
    have ht1 : f1ZProd 3 3 (f1JetCoeff 3 1 U_an) (f1JetCoeff 3 1 E_old) d q.1 q.2 =
        -f1ZProd 1 1 A A d q.1 q.2 := by
      rw [i4_f1ZProd_congr hU1 hE1 d q hq,
          hProdOrd (by omega) (by omega) hA_an (i4_f1ZIsAnalytic_smul (-1) hA_an) d q hq,
          i4_f1ZProd_smul_right A (-1) hA_an d q hq, f1ZSmul]
      ring
    have ht2 : f1ZProd 3 3 (f1JetCoeff 3 2 U_an) (f1JetCoeff 3 0 E_old) d q.1 q.2 =
        (1 / 2 : ℂ) * (f1ZProd 1 1 A A d q.1 q.2 + B d q.1 q.2) := by
      rw [i4_f1ZProd_congr hU2 hE0 d q hq,
          hProdOrd (by omega) (by omega) hU2_an i4_f1ZIsAnalytic_one d q hq,
          hProdOneR hU2_an d q hq, f1ZSmul, f1ZAdd]
    rw [ht0, ht1, ht2]; simp only [f1ZZero]; ring
  have hW3 : f1ZEqOn f1ConicSector (f1JetCoeff 3 3 W) W3 := by
    intro d q hq
    simp only [W, f4FiniteEquivUnit, f1JetProd, i4_f1JetCoeff_ofCoeffs (show 3 ≤ 3 by omega),
      Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.sub_zero, Nat.sub_self,
      show (3 : ℕ) - 1 = 2 by decide, show (3 : ℕ) - 2 = 1 by decide, Nat.cast_ofNat, hE_def]
    have hE2_an := i4_f1ZIsAnalytic_add (i4_f1ZIsAnalytic_smul (-(1 / 2 : ℂ)) hB_an2)
      (i4_f1ZIsAnalytic_smul (1 / 2 : ℂ) hAA_an)
    have hU2_an := i4_f1ZIsAnalytic_smul (1 / 2 : ℂ) (i4_f1ZIsAnalytic_add hAA_an hB_an2)
    have hC_an3 : f1ZIsAnalytic 3 f1ConicSector C :=
      ⟨fun d' hd' q' hq' => hC_an.1 d' (by omega) q' hq', by
        refine ⟨i4_f1ConicSector_isOpen, i4_f1ConicSector_isConic, ?_, ?_⟩
        · intro r
          rcases r with _ | _ | r
          · have hz : ∀ w ∈ f1ConicSector, f1Piece (f1ToDrop 3 C) 0 w = 0 := fun w hw => hC_an.1 3 (by omega) w hw
            exact ⟨i4_analyticOnNhd_congr (analyticOnNhd_const (v := (0 : ℂ))) (fun w hw => (hz w hw).symm),
              fun w hw c hc => by rw [hz w hw, hz _ (i4_f1ConicSector_isConic w hw c hc), mul_zero]⟩
          · have hz : ∀ w ∈ f1ConicSector, f1Piece (f1ToDrop 3 C) 1 w = 0 := fun w hw => hC_an.1 2 (by omega) w hw
            exact ⟨i4_analyticOnNhd_congr (analyticOnNhd_const (v := (0 : ℂ))) (fun w hw => (hz w hw).symm),
              fun w hw c hc => by rw [hz w hw, hz _ (i4_f1ConicSector_isConic w hw c hc), mul_zero]⟩
          · have heq : f1Piece (f1ToDrop 3 C) (r + 2) = f1Piece (f1ToDrop 1 C) r := by
              funext w; simp only [f1Piece, f1ToDrop]; congr 1; omega
            rw [heq]
            have := hC_an.2.2.2.1 r
            refine ⟨this.1, fun w hw c hc => ?_⟩
            have h3 : (3 : ℤ) - ((r + 2 : ℕ) : ℤ) = (1 : ℤ) - (r : ℤ) := by omega
            rw [h3]; exact this.2 w hw c hc
        · intro K hK hKsub
          obtain ⟨M₀, A₀, hM₀, hA₀, hBd⟩ := hC_an.2.2.2.2 K hK hKsub
          refine ⟨M₀, max A₀ 1, hM₀, lt_max_of_lt_left hA₀, fun r w hw => ?_⟩
          rcases r with _ | _ | r
          · have hz0 : f1ToDrop 3 C 0 w.1 w.2 = 0 := hC_an.1 3 (by omega) w (hKsub hw)
            rw [hz0, norm_zero]; positivity
          · have hz1 : f1ToDrop 3 C (0 + 1) w.1 w.2 = 0 := hC_an.1 2 (by omega) w (hKsub hw)
            rw [hz1, norm_zero]; positivity
          · have heq : f1ToDrop 3 C (r + 2) w.1 w.2 = f1ToDrop 1 C r w.1 w.2 := by
              simp only [f1ToDrop]; congr 1; omega
            rw [heq]
            have h1 := hBd r w hw
            have hpow : A₀ ^ r ≤ (max A₀ 1) ^ (r + 2) := by
              calc A₀ ^ r ≤ (max A₀ 1) ^ r := pow_le_pow_left₀ hA₀.le (le_max_left _ _) r
                _ ≤ (max A₀ 1) ^ r * max A₀ 1 := le_mul_of_one_le_right (by positivity) (le_max_right _ _)
                _ ≤ (max A₀ 1) ^ r * max A₀ 1 * max A₀ 1 := le_mul_of_one_le_right (by positivity) (le_max_right _ _)
                _ = (max A₀ 1) ^ (r + 2) := by rw [pow_succ, pow_succ]
            have hfac : (r.factorial : ℝ) ≤ ((r + 2).factorial : ℝ) := by
              exact_mod_cast Nat.factorial_le (by omega)
            calc ‖f1ToDrop 1 C r w.1 w.2‖ ≤ M₀ * A₀ ^ r * (r.factorial : ℝ) := h1
              _ ≤ M₀ * (max A₀ 1) ^ (r + 2) * ((r + 2).factorial : ℝ) := by gcongr⟩
    have hAB_an3 : f1ZIsAnalytic 3 f1ConicSector (f1ZProd 1 1 A B) := by
      have := hProdOrd (show (1 : ℤ) ≤ 1 from le_rfl) (show (1 : ℤ) ≤ 2 from by omega) hA_an hB_an
      -- directly from hProdAn hA_an hB_an2
      have hA1B2 := hProdAn hA_an hB_an2
      refine ⟨fun d' hd' w hw => (this d' w hw).symm.trans (hA1B2.1 d' hd' w hw),
        i4_f1ConicSector_isOpen, i4_f1ConicSector_isConic, ?_, ?_⟩
      · intro r
        have heq : ∀ w ∈ f1ConicSector, f1Piece (f1ToDrop 3 (f1ZProd 1 1 A B)) r w =
            f1Piece (f1ToDrop 3 (f1ZProd 1 2 A B)) r w := fun w hw => (this (3 - r) w hw).symm
        exact ⟨i4_analyticOnNhd_congr (hA1B2.2.2.2.1 r).1 (fun w hw => (heq w hw).symm), fun w hw c hc => by
          rw [heq w hw, heq _ (i4_f1ConicSector_isConic w hw c hc)]; exact (hA1B2.2.2.2.1 r).2 w hw c hc⟩
      · intro K hK hKsub
        obtain ⟨M₀, A₀, hM₀, hA₀, hBd⟩ := hA1B2.2.2.2.2 K hK hKsub
        exact ⟨M₀, A₀, hM₀, hA₀, fun r w hw => by
          rw [show f1ToDrop 3 (f1ZProd 1 1 A B) r w.1 w.2 = f1ToDrop 3 (f1ZProd 1 2 A B) r w.1 w.2 from
            (this (3 - r) w (hKsub hw)).symm]
          exact hBd r w hw⟩
    have hBA_an3 : f1ZIsAnalytic 3 f1ConicSector (f1ZProd 1 1 B A) := by
      have := hProdOrd (show (1 : ℤ) ≤ 2 from by omega) (show (1 : ℤ) ≤ 1 from le_rfl) hB_an hA_an
      have hB2A1 := hProdAn hB_an2 hA_an
      refine ⟨fun d' hd' w hw => (this d' w hw).symm.trans (hB2A1.1 d' hd' w hw),
        i4_f1ConicSector_isOpen, i4_f1ConicSector_isConic, ?_, ?_⟩
      · intro r
        have heq : ∀ w ∈ f1ConicSector, f1Piece (f1ToDrop 3 (f1ZProd 1 1 B A)) r w =
            f1Piece (f1ToDrop 3 (f1ZProd 2 1 B A)) r w := fun w hw => (this (3 - r) w hw).symm
        exact ⟨i4_analyticOnNhd_congr (hB2A1.2.2.2.1 r).1 (fun w hw => (heq w hw).symm), fun w hw c hc => by
          rw [heq w hw, heq _ (i4_f1ConicSector_isConic w hw c hc)]; exact (hB2A1.2.2.2.1 r).2 w hw c hc⟩
      · intro K hK hKsub
        obtain ⟨M₀, A₀, hM₀, hA₀, hBd⟩ := hB2A1.2.2.2.2 K hK hKsub
        exact ⟨M₀, A₀, hM₀, hA₀, fun r w hw => by
          rw [show f1ToDrop 3 (f1ZProd 1 1 B A) r w.1 w.2 = f1ToDrop 3 (f1ZProd 2 1 B A) r w.1 w.2 from
            (this (3 - r) w (hKsub hw)).symm]
          exact hBd r w hw⟩
    have hE3_an := i4_f1ZIsAnalytic_add (i4_f1ZIsAnalytic_smul (-1) hC_an3)
      (i4_f1ZIsAnalytic_add (i4_f1ZIsAnalytic_smul (1 / 4 : ℂ) (i4_f1ZIsAnalytic_add hAB_an3 hBA_an3))
        (i4_f1ZIsAnalytic_smul (-(1 / 6 : ℂ)) hAAA_an))
    have hU3_an := i4_f1ZIsAnalytic_add (i4_f1ZIsAnalytic_smul (1 / 6 : ℂ) hAAA_an)
      (i4_f1ZIsAnalytic_add (i4_f1ZIsAnalytic_smul (1 / 6 : ℂ) hAB_an3)
        (i4_f1ZIsAnalytic_smul (1 / 3 : ℂ) hBA_an3))
    have ht0 : f1ZProd 3 3 (f1JetCoeff 3 0 U_an) (f1JetCoeff 3 3 E_old) d q.1 q.2 =
        -C d q.1 q.2 + (1 / 4 : ℂ) * (f1ZProd 1 1 A B d q.1 q.2 + f1ZProd 1 1 B A d q.1 q.2) -
        (1 / 6 : ℂ) * f1ZProd 1 2 A (f1ZProd 1 1 A A) d q.1 q.2 := by
      rw [i4_f1ZProd_congr hU0 hE3 d q hq,
          hProdOrd (by omega) le_rfl i4_f1ZIsAnalytic_one hE3_an d q hq,
          hProdOneL hE3_an d q hq]
      simp only [f1ZAdd, f1ZSmul]; ring
    have ht1 : f1ZProd 3 3 (f1JetCoeff 3 1 U_an) (f1JetCoeff 3 2 E_old) d q.1 q.2 =
        -(1 / 2 : ℂ) * f1ZProd 1 1 A B d q.1 q.2 + (1 / 2 : ℂ) * f1ZProd 1 2 A (f1ZProd 1 1 A A) d q.1 q.2 := by
      rw [i4_f1ZProd_congr hU1 hE2 d q hq,
          hProdOrd (by omega) (by omega) hA_an hE2_an d q hq,
          i4_f1ZProd_add_right A (i4_f1ZIsAnalytic_smul (-(1 / 2 : ℂ)) hB_an2)
            (i4_f1ZIsAnalytic_smul (1 / 2 : ℂ) hAA_an) d q hq, f1ZAdd,
          i4_f1ZProd_smul_right A (-(1 / 2 : ℂ)) hB_an2 d q hq,
          i4_f1ZProd_smul_right A (1 / 2 : ℂ) hAA_an d q hq, f1ZSmul, f1ZSmul,
          hProdOrd le_rfl (by omega) hA_an hB_an d q hq]
    have ht2 : f1ZProd 3 3 (f1JetCoeff 3 2 U_an) (f1JetCoeff 3 1 E_old) d q.1 q.2 =
        -(1 / 2 : ℂ) * f1ZProd 1 2 A (f1ZProd 1 1 A A) d q.1 q.2 - (1 / 2 : ℂ) * f1ZProd 1 1 B A d q.1 q.2 := by
      rw [i4_f1ZProd_congr hU2 hE1 d q hq,
          hProdOrd (by omega) (by omega) hU2_an (i4_f1ZIsAnalytic_smul (-1) hA_an) d q hq,
          i4_f1ZProd_smul_left (1 / 2 : ℂ) _ (i4_f1ZIsAnalytic_add hAA_an hB_an2) d q hq, f1ZSmul,
          i4_f1ZProd_smul_right _ (-1) hA_an d q hq, f1ZSmul,
          i4_f1ZProd_add_left A hAA_an hB_an2 d q hq, f1ZAdd,
          show f1ZProd 2 1 (f1ZProd 1 1 A A) A d q.1 q.2 = f1ZProd 1 2 A (f1ZProd 1 1 A A) d q.1 q.2 from
            hProdAssoc hA_an hA_an hA_an d q hq,
          hProdOrd (by omega) le_rfl hB_an hA_an d q hq]
      ring
    have ht3 : f1ZProd 3 3 (f1JetCoeff 3 3 U_an) (f1JetCoeff 3 0 E_old) d q.1 q.2 =
        (1 / 6 : ℂ) * f1ZProd 1 2 A (f1ZProd 1 1 A A) d q.1 q.2 +
        (1 / 6 : ℂ) * f1ZProd 1 1 A B d q.1 q.2 + (1 / 3 : ℂ) * f1ZProd 1 1 B A d q.1 q.2 := by
      rw [i4_f1ZProd_congr hU3 hE0 d q hq,
          hProdOrd le_rfl (by omega) hU3_an i4_f1ZIsAnalytic_one d q hq,
          hProdOneR hU3_an d q hq]
      simp only [f1ZAdd, f1ZSmul]; ring
    rw [ht0, ht1, ht2, ht3]
    have hSum :
        (-C d q.1 q.2 + (1 / 4 : ℂ) * (f1ZProd 1 1 A B d q.1 q.2 + f1ZProd 1 1 B A d q.1 q.2) -
          (1 / 6 : ℂ) * f1ZProd 1 2 A (f1ZProd 1 1 A A) d q.1 q.2) +
        (-(1 / 2 : ℂ) * f1ZProd 1 1 A B d q.1 q.2 + (1 / 2 : ℂ) * f1ZProd 1 2 A (f1ZProd 1 1 A A) d q.1 q.2) +
        (-(1 / 2 : ℂ) * f1ZProd 1 2 A (f1ZProd 1 1 A A) d q.1 q.2 - (1 / 2 : ℂ) * f1ZProd 1 1 B A d q.1 q.2) +
        ((1 / 6 : ℂ) * f1ZProd 1 2 A (f1ZProd 1 1 A A) d q.1 q.2 +
          (1 / 6 : ℂ) * f1ZProd 1 1 A B d q.1 q.2 + (1 / 3 : ℂ) * f1ZProd 1 1 B A d q.1 q.2) =
        (1 / 12 : ℂ) * (f1ZProd 1 1 B A d q.1 q.2 - f1ZProd 1 1 A B d q.1 q.2) - C d q.1 q.2 := by ring
    rw [hSum]
    -- Evaluate `(1/12) * ([B, A]) - C` explicitly at every degree `d : ℤ`!
    rw [i4_f1ZProd_congr hB_eq hA_eq d q hq, i4_f1ZProd_congr hA_eq hB_eq d q hq]
    have hToOf1 : ∀ P : F1DropSym, f1ToDrop 1 (f1OfDrop 1 P) = P := by
      intro P; funext r y p
      simp only [f1ToDrop, f1OfDrop, sub_le_self_iff, Nat.cast_nonneg, ↓reduceIte]
      have : (1 - (1 - (r : ℤ))).toNat = r := by omega
      rw [this]
    have hBA_drop : ∀ k, f1DropProd (f1ToDrop 1 (f1OfDrop 1 (f1DropQ0 H₁))) (f1ToDrop 1 (f1OfDrop 1 (f1DropQ0 H₀))) k q.1 q.2 =
        f1DropProd (f1DropQ0 H₁) (f1DropQ0 H₀) k q.1 q.2 := fun k => by
      rw [hToOf1, hToOf1]
    have hAB_drop : ∀ k, f1DropProd (f1ToDrop 1 (f1OfDrop 1 (f1DropQ0 H₀))) (f1ToDrop 1 (f1OfDrop 1 (f1DropQ0 H₁))) k q.1 q.2 =
        f1DropProd (f1DropQ0 H₀) (f1DropQ0 H₁) k q.1 q.2 := fun k => by
      rw [hToOf1, hToOf1]
    by_cases hd2 : 2 < d
    · have hnot2 : ¬ d ≤ 2 := by omega
      have hnot1 : ¬ d ≤ 1 := by omega
      have hnotm1 : ¬ d ≤ -1 := by omega
      simp [f1ZProd, f1OfDrop, C, W3, hnot2, hnot1, hnotm1]
    · by_cases hdm1 : d < -1
      · -- d ≤ -2: `(2 - d).toNat ≥ 4`, `(1 - d).toNat ≥ 3`, all pieces vanish!
        have hBA0 : f1ZProd 1 1 (f1OfDrop 1 (f1DropQ0 H₁)) (f1OfDrop 1 (f1DropQ0 H₀)) d q.1 q.2 = 0 := by
          simp only [f1ZProd, f1OfDrop, show d ≤ 1 + 1 by omega, ↓reduceIte, hBA_drop]
          rw [i4_f1DropProd_Q0_monom 1 0 2 1 1 3 1 0 _ q hq]
          have h3in : 3 ∈ Finset.range (1 + 1 - d).toNat := Finset.mem_range.mpr (by omega)
          have hprod : (∏ i ∈ Finset.range (1 + 1 - d).toNat, ((3 - i : ℕ) : ℂ)) = 0 :=
            Finset.prod_eq_zero h3in (by simp)
          rw [hprod]; ring
        have hAB0 : f1ZProd 1 1 (f1OfDrop 1 (f1DropQ0 H₀)) (f1OfDrop 1 (f1DropQ0 H₁)) d q.1 q.2 = 0 := by
          simp only [f1ZProd, f1OfDrop, show d ≤ 1 + 1 by omega, ↓reduceIte, hAB_drop]
          rw [i4_f1DropProd_Q0_monom 1 3 1 0 1 0 2 1 _ q hq]
          have h0in : 0 ∈ Finset.range (1 + 1 - d).toNat := Finset.mem_range.mpr (by omega)
          rw [Finset.prod_eq_zero h0in (by simp)]; ring
        have hC0 : C d q.1 q.2 = 0 := by
          simp only [C, f1OfDrop, show d ≤ 1 by omega, ↓reduceIte, f1SkewLift]
          rw [i4_f1DropAdjoint_Q0_monom (-(1 / 4 : ℂ)) 2 3 2 (by norm_num) _ q hq]
          have h2in : 2 ∈ Finset.range (1 - d).toNat := Finset.mem_range.mpr (by omega)
          have hne0 : (1 - d).toNat ≠ 0 := by omega
          rw [Finset.prod_eq_zero h2in (by simp)]
          simp [f1DropQ0, hne0]
        have hW30 : W3 d q.1 q.2 = 0 := by
          simp only [W3, f1OfDrop, show d ≤ -1 by omega, ↓reduceIte, f1DropQ0, show (-1 - d).toNat ≠ 0 by omega, ↓reduceIte]
        rw [hBA0, hAB0, hC0, hW30]; ring
      · -- d ∈ {-1, 0, 1, 2}: check each of the 4 integers!
        have hcases : d = 2 ∨ d = 1 ∨ d = 0 ∨ d = -1 := by omega
        rcases hcases with rfl | rfl | rfl | rfl
        · simp only [f1ZProd, f1OfDrop, C, W3, show (2 : ℤ) ≤ 1 + 1 by decide, show ¬ (2 : ℤ) ≤ 1 by decide,
            show ¬ (2 : ℤ) ≤ -1 by decide, ↓reduceIte, hBA_drop, hAB_drop]
          rw [i4_f1DropProd_Q0_monom 1 0 2 1 1 3 1 0 _ q hq,
              i4_f1DropProd_Q0_monom 1 3 1 0 1 0 2 1 _ q hq]
          simp
        · simp only [f1ZProd, f1OfDrop, C, W3, show (1 : ℤ) ≤ 1 + 1 by decide, show (1 : ℤ) ≤ 1 by decide,
            show ¬ (1 : ℤ) ≤ -1 by decide, ↓reduceIte, hBA_drop, hAB_drop, f1SkewLift]
          rw [i4_f1DropProd_Q0_monom 1 0 2 1 1 3 1 0 _ q hq,
              i4_f1DropProd_Q0_monom 1 3 1 0 1 0 2 1 _ q hq,
              i4_f1DropAdjoint_Q0_monom (-(1 / 4 : ℂ)) 2 3 2 (by norm_num) _ q hq]
          simp [f1DropQ0, H₃]; ring
        · simp only [f1ZProd, f1OfDrop, C, W3, show (0 : ℤ) ≤ 1 + 1 by decide, show (0 : ℤ) ≤ 1 by decide,
            show ¬ (0 : ℤ) ≤ -1 by decide, ↓reduceIte, hBA_drop, hAB_drop, f1SkewLift]
          rw [i4_f1DropProd_Q0_monom 1 0 2 1 1 3 1 0 _ q hq,
              i4_f1DropProd_Q0_monom 1 3 1 0 1 0 2 1 _ q hq,
              i4_f1DropAdjoint_Q0_monom (-(1 / 4 : ℂ)) 2 3 2 (by norm_num) _ q hq]
          simp [f1DropQ0, Finset.prod_range_succ]; ring
        · simp only [f1ZProd, f1OfDrop, C, W3, show (-1 : ℤ) ≤ 1 + 1 by decide, show (-1 : ℤ) ≤ 1 by decide,
            show (-1 : ℤ) ≤ -1 by decide, ↓reduceIte, hBA_drop, hAB_drop, f1SkewLift]
          rw [i4_f1DropProd_Q0_monom 1 0 2 1 1 3 1 0 _ q hq,
              i4_f1DropProd_Q0_monom 1 3 1 0 1 0 2 1 _ q hq,
              i4_f1DropAdjoint_Q0_monom (-(1 / 4 : ℂ)) 2 3 2 (by norm_num) _ q hq]
          simp [f1DropQ0, Finset.prod_range_succ, Nat.factorial]; ring
  -- Assemble `W = 1 + ε³ W3` on `f1ConicSector`, giving normalized unit, unitarity, and nonzero `W_{-1}`!
  have hW_jet : f1JetEqOn 3 f1ConicSector W
      (f1JetOfCoeffs 3 fun k => if k = 0 then f1ZOne else if k = 3 then W3 else f1ZZero) := by
    apply i4_f1Jet_eq_of_coeffs
    intro k hk
    interval_cases k
    · intro d q hq; rw [hW0 d q hq, i4_f1JetCoeff_ofCoeffs (by omega)]; simp
    · intro d q hq; rw [hW1 d q hq, i4_f1JetCoeff_ofCoeffs (by omega)]; simp
    · intro d q hq; rw [hW2 d q hq, i4_f1JetCoeff_ofCoeffs (by omega)]; simp
    · intro d q hq; rw [hW3 d q hq, i4_f1JetCoeff_ofCoeffs (by omega)]; simp
  have hW3_an : f1ZIsAnalytic 0 f1ConicSector W3 := by
    refine ⟨fun d hd q _ => by simp [W3, f1OfDrop, show ¬ d ≤ -1 by omega],
      i4_f1ConicSector_isOpen, i4_f1ConicSector_isConic, ?_, ?_⟩
    · intro r
      rcases r with _ | _ | r
      · have hz : ∀ q : F1PhasePt, f1Piece (f1ToDrop 0 W3) 0 q = 0 := fun q => by simp [f1Piece, f1ToDrop, W3, f1OfDrop]
        exact ⟨i4_analyticOnNhd_congr (analyticOnNhd_const (v := (0 : ℂ))) (fun q _ => (hz q).symm),
          fun q _ c _ => by simp [hz]⟩
      · have heq : f1Piece (f1ToDrop 0 W3) 1 = fun q : F1PhasePt => (1 / 4 : ℂ) * (q.1 0) ^ 0 * (q.2 1) ^ 3 / (q.2 0) ^ 4 := by
          funext q; simp [f1Piece, f1ToDrop, W3, f1OfDrop, f1DropQ0]
        rw [heq]
        refine ⟨i4_monom_analytic (1 / 4 : ℂ) 0 3 4, fun q hq c hc => ?_⟩
        simp only [pow_zero, mul_one, Pi.smul_apply, smul_eq_mul, mul_pow,
          Nat.cast_one, zero_add, zero_sub, zpow_neg_one]
        field_simp [hc, hq]
      · have hz : ∀ q : F1PhasePt, f1Piece (f1ToDrop 0 W3) (r + 2) q = 0 := fun q => by
          simp only [f1Piece, f1ToDrop, W3, f1OfDrop, f1DropQ0]
          have h1 : (0 : ℤ) - ((r + 2 : ℕ) : ℤ) ≤ -1 := by omega
          have h2 : (-1 - ((0 : ℤ) - ((r + 2 : ℕ) : ℤ))).toNat ≠ 0 := by omega
          simp only [h1, h2, ↓reduceIte]
        exact ⟨i4_analyticOnNhd_congr (analyticOnNhd_const (v := (0 : ℂ))) (fun q _ => (hz q).symm),
          fun q _ c _ => by simp [hz]⟩
    · intro K hK hKsub
      obtain ⟨M₀, hM₀⟩ := hK.exists_bound_of_continuousOn ((i4_monom_analytic (1 / 4 : ℂ) 0 3 4).continuousOn.mono hKsub)
      refine ⟨max M₀ 0, 1, le_max_right _ _, zero_lt_one, fun r q hq => ?_⟩
      rcases r with _ | _ | r
      · simp [f1ToDrop, W3, f1OfDrop]
      · have heq : f1ToDrop 0 W3 1 q.1 q.2 = (1 / 4 : ℂ) * (q.1 0) ^ 0 * (q.2 1) ^ 3 / (q.2 0) ^ 4 := by
          simp [f1ToDrop, W3, f1OfDrop, f1DropQ0]
        rw [heq]
        have := hM₀ q hq
        simpa using this.trans (le_max_left M₀ 0)
      · have hz : f1ToDrop 0 W3 (r + 2) q.1 q.2 = 0 := by
          simp only [f1ToDrop, W3, f1OfDrop, f1DropQ0]
          have h1 : (0 : ℤ) - ((r + 2 : ℕ) : ℤ) ≤ -1 := by omega
          have h2 : (-1 - ((0 : ℤ) - ((r + 2 : ℕ) : ℤ))).toNat ≠ 0 := by omega
          simp only [h1, h2, ↓reduceIte]
        rw [hz, norm_zero]; positivity
  have hW3_adj : f1ZEqOn f1ConicSector (f1ZAdjoint 0 W3) (f1ZSmul (-1) W3) := by
    intro d q hq
    unfold f1ZAdjoint f1OfDrop
    split_ifs with hd
    · unfold f1DropAdjoint
      have hterm : ∀ r, r ≠ 1 → f1MultiSum ((0 - d).toNat - r)
          (fun α => ((f1MultiFact α : ℂ))⁻¹ * f1IterP α (f1IterY α (f1NegMom (f1Piece (f1ToDrop 0 W3) r))) q) = 0 := by
        intro r hr
        unfold f1MultiSum
        apply Finset.sum_eq_zero; intro a0 _; apply Finset.sum_eq_zero; intro a1 _
        have h0 : ∀ w ∈ f1ConicSector, f1NegMom (f1Piece (f1ToDrop 0 W3) r) w = 0 := by
          intro w _
          simp only [f1NegMom, f1Piece, f1ToDrop, W3, f1OfDrop, f1DropQ0]
          split_ifs with h1 h2
          · exfalso; omega
          · rfl
          · rfl
        dsimp only
        rw [i4_f1IterP_congr _ (fun w hw => (i4_f1IterY_congr _ h0 w hw).trans (i4_f1IterY_zero _ w hw)) q hq,
            i4_f1IterP_zero _ q hq, mul_zero]
      by_cases h1 : 1 ∈ Finset.range ((0 - d).toNat + 1)
      · rw [Finset.sum_eq_single 1 (fun r _ hr => hterm r hr) (fun hc => absurd h1 hc)]
        have hneg1 : ∀ w ∈ f1ConicSector, f1NegMom (f1Piece (f1ToDrop 0 W3) 1) w =
            (-(1 / 4 : ℂ)) * (w.1 0) ^ 0 * (w.2 1) ^ 3 / (w.2 0) ^ 4 := by
          intro w _; simp [f1NegMom, f1Piece, f1ToDrop, W3, f1OfDrop, f1DropQ0]; ring
        cases hsub : (0 - d).toNat - 1 with
        | zero =>
          have hd1 : d = -1 := by
            have := Finset.mem_range.mp h1; omega
          subst hd1
          simp only [f1MultiSum, zero_add, Finset.range_one, Finset.sum_singleton, Nat.sub_zero, f1MultiFact,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
            Nat.factorial_zero, mul_one, Nat.cast_one, inv_one, one_mul, f1IterP, f1IterY, Function.iterate_zero, id_eq]
          rw [hneg1 q hq]
          simp [f1ZSmul, W3, f1OfDrop, f1DropQ0]; ring
        | succ m =>
          have hdlt : d < -1 := by have := Finset.mem_range.mp h1; omega
          have hzero : f1MultiSum (m + 1) (fun α => ((f1MultiFact α : ℂ))⁻¹ *
              f1IterP α (f1IterY α (f1NegMom (f1Piece (f1ToDrop 0 W3) 1))) q) = 0 := by
            rw [i4_f1MultiSum_only0 (m + 1)]
            · have hY : ∀ w ∈ f1ConicSector, f1IterY ![m + 1, 0, 0] (f1NegMom (f1Piece (f1ToDrop 0 W3) 1)) w = 0 := by
                intro w hw
                rw [i4_f1IterY_congr ![m + 1, 0, 0] hneg1 w hw]
                have hY' := i4_f1DY0_iter_monom (-(1 / 4 : ℂ)) 0 3 4 (m + 1) w hw
                have hp0 : (∏ i ∈ Finset.range (m + 1), ((0 - i : ℕ) : ℂ)) = 0 :=
                  Finset.prod_eq_zero (Finset.mem_range.mpr (Nat.zero_lt_succ m)) (by simp)
                rw [hp0] at hY'; simpa [f1IterY] using hY'
              rw [i4_f1IterP_congr _ hY q hq, i4_f1IterP_zero _ q hq, mul_zero]
            · intro α hα
              have hY : ∀ w ∈ f1ConicSector, f1IterY α (f1NegMom (f1Piece (f1ToDrop 0 W3) 1)) w = 0 := fun w hw =>
                (i4_f1IterY_congr α hneg1 w hw).trans (i4_f1IterY_monom_ne (-(1 / 4 : ℂ)) 0 3 4 α hα w hw)
              rw [i4_f1IterP_congr _ hY q hq, i4_f1IterP_zero _ q hq, mul_zero]
          rw [hzero]
          simp [f1ZSmul, W3, f1OfDrop, f1DropQ0, show d ≤ -1 by omega, show (-1 - d).toNat ≠ 0 by omega]
      · rw [Finset.sum_eq_zero (fun r hr => hterm r (fun h => h1 (by subst h; exact hr)))]
        have hd0 : d = 0 := by
          have := mt Finset.mem_range.mpr h1; omega
        subst hd0
        simp [f1ZSmul, W3, f1OfDrop]
    · simp [f1ZSmul, W3, f1OfDrop, show ¬ d ≤ -1 by omega]
  have hOne_adj : f1ZEqOn f1ConicSector (f1ZAdjoint 0 f1ZOne) f1ZOne := by
    intro d q hq
    unfold f1ZAdjoint f1OfDrop
    split_ifs with hd
    · unfold f1DropAdjoint
      rw [Finset.sum_eq_single 0]
      · cases h0 : (0 - d).toNat with
        | zero =>
          have hd0 : d = 0 := by omega
          subst hd0
          simp [f1MultiSum, f1MultiFact, f1IterP, f1IterY, f1NegMom, f1Piece, f1ToDrop, f1ZOne, f1OfDrop, f1DropOne]
        | succ m =>
          have hdlt : d < 0 := by omega
          have hzero : f1MultiSum (m + 1) (fun α => ((f1MultiFact α : ℂ))⁻¹ *
              f1IterP α (f1IterY α (f1NegMom (f1Piece (f1ToDrop 0 f1ZOne) 0))) q) = 0 := by
            have h1 : ∀ w ∈ f1ConicSector, f1NegMom (f1Piece (f1ToDrop 0 f1ZOne) 0) w =
                (1 : ℂ) * (w.1 0) ^ 0 * (w.2 1) ^ 0 / (w.2 0) ^ 0 := fun w _ => by
              simp [f1NegMom, f1Piece, f1ToDrop, f1ZOne, f1OfDrop, f1DropOne]
            rw [i4_f1MultiSum_only0 (m + 1)]
            · have hY : ∀ w ∈ f1ConicSector, f1IterY ![m + 1, 0, 0] (f1NegMom (f1Piece (f1ToDrop 0 f1ZOne) 0)) w = 0 := by
                intro w hw
                rw [i4_f1IterY_congr _ h1 w hw]
                have hY' := i4_f1DY0_iter_monom 1 0 0 0 (m + 1) w hw
                have hp0 : (∏ i ∈ Finset.range (m + 1), ((0 - i : ℕ) : ℂ)) = 0 :=
                  Finset.prod_eq_zero (Finset.mem_range.mpr (Nat.zero_lt_succ m)) (by simp)
                rw [hp0] at hY'; simpa [f1IterY] using hY'
              rw [i4_f1IterP_congr _ hY q hq, i4_f1IterP_zero _ q hq, mul_zero]
            · intro α hα
              have hY : ∀ w ∈ f1ConicSector, f1IterY α (f1NegMom (f1Piece (f1ToDrop 0 f1ZOne) 0)) w = 0 := fun w hw =>
                (i4_f1IterY_congr α h1 w hw).trans (i4_f1IterY_monom_ne 1 0 0 0 α hα w hw)
              rw [i4_f1IterP_congr _ hY q hq, i4_f1IterP_zero _ q hq, mul_zero]
          simp only [Nat.sub_zero]
          rw [Prod.mk.eta, hzero]
          simp [f1ZOne, f1OfDrop, f1DropOne, hd]; exact hdlt
      · intro r _ hr
        unfold f1MultiSum
        apply Finset.sum_eq_zero; intro a0 _; apply Finset.sum_eq_zero; intro a1 _
        have h0 : ∀ w ∈ f1ConicSector, f1NegMom (f1Piece (f1ToDrop 0 f1ZOne) r) w = 0 := by
          intro w _; simp [f1NegMom, f1Piece, f1ToDrop, f1ZOne, f1OfDrop, f1DropOne, hr]
        dsimp only; rw [Prod.mk.eta]
        rw [i4_f1IterP_congr _ (fun w hw => (i4_f1IterY_congr _ h0 w hw).trans (i4_f1IterY_zero _ w hw)) q hq,
            i4_f1IterP_zero _ q hq, mul_zero]
      · intro hc; exfalso; exact hc (Finset.mem_range.mpr (Nat.zero_lt_succ _))
    · simp [f1ZOne, f1OfDrop, hd]
  have hZero_adj : f1ZEqOn f1ConicSector (f1ZAdjoint 0 f1ZZero) f1ZZero := by
    intro d q hq
    unfold f1ZAdjoint f1OfDrop
    split_ifs with hd
    · unfold f1DropAdjoint
      apply Finset.sum_eq_zero; intro r _
      unfold f1MultiSum
      apply Finset.sum_eq_zero; intro a0 _; apply Finset.sum_eq_zero; intro a1 _
      have h0 : ∀ w ∈ f1ConicSector, f1NegMom (f1Piece (f1ToDrop 0 f1ZZero) r) w = 0 := fun _ _ => rfl
      dsimp only; rw [Prod.mk.eta]
      rw [i4_f1IterP_congr _ (fun w hw => (i4_f1IterY_congr _ h0 w hw).trans (i4_f1IterY_zero _ w hw)) q hq,
          i4_f1IterP_zero _ q hq, mul_zero]
    · rfl
  have hWadj_k : ∀ k ≤ 3, f1ZEqOn f1ConicSector (f1JetCoeff 3 k (f1JetAdjoint 3 0 W))
      (if k = 0 then f1ZOne else if k = 3 then f1ZSmul (-1) W3 else f1ZZero) := by
    intro k hk d q hq
    rw [f1JetAdjoint, i4_f1JetCoeff_ofCoeffs hk]
    have hAdjCongr : ∀ {P Q : F1ZSym}, f1ZEqOn f1ConicSector P Q →
        f1ZAdjoint 0 P d q.1 q.2 = f1ZAdjoint 0 Q d q.1 q.2 := by
      intro P Q hPQ
      unfold f1ZAdjoint f1OfDrop
      split_ifs with hd
      · unfold f1DropAdjoint
        apply Finset.sum_congr rfl; intro r _
        unfold f1MultiSum
        apply Finset.sum_congr rfl; intro a0 _; apply Finset.sum_congr rfl; intro a1 _
        have hNeg : ∀ w ∈ f1ConicSector, f1NegMom (f1Piece (f1ToDrop 0 P) r) w =
            f1NegMom (f1Piece (f1ToDrop 0 Q) r) w := fun w hw => hPQ (0 - r) (w.1, -w.2) (neg_ne_zero.mpr hw)
        dsimp only; rw [Prod.mk.eta, i4_f1IterP_congr _ (i4_f1IterY_congr _ hNeg) q hq]
      · rfl
    interval_cases k
    · exact (hAdjCongr hW0).trans (hOne_adj d q hq)
    · exact (hAdjCongr hW1).trans (hZero_adj d q hq)
    · exact (hAdjCongr hW2).trans (hZero_adj d q hq)
    · exact (hAdjCongr hW3).trans (hW3_adj d q hq)
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · intro d hd q hq
    change W d q.1 q.2 = 0
    rw [hW_jet d q hq]
    unfold f1JetOfCoeffs
    apply Finset.sum_eq_zero; intro k _
    dsimp only
    split_ifs
    · simp [f1ZOne, f1OfDrop, not_le.mpr hd]
    · simp [W3, f1OfDrop, show ¬ d ≤ -1 by omega]
    · simp [f1ZZero]
  · intro q hq
    change W 0 q.1 q.2 = 1
    rw [hW_jet 0 q hq]
    simp [f1JetOfCoeffs, Finset.sum_range_succ, f1ZOne, f1OfDrop, f1DropOne, W3, f1ZZero]
  · apply i4_f1Jet_eq_of_coeffs
    intro k hk d q hq
    simp only [f1JetProd, i4_f1JetCoeff_ofCoeffs hk, i4_f1JetCoeff_one 3 k hk]
    interval_cases k
    · simp only [zero_add, Finset.sum_range_one, Nat.sub_zero, ↓reduceIte]
      exact (i4_f1ZProd_congr (hWadj_k 0 (by omega)) hW0 d q hq).trans (hProdOneL i4_f1ZIsAnalytic_one d q hq)
    · simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.sub_zero, Nat.sub_self,
        show (1 : ℕ) ≠ 0 by decide, ↓reduceIte]
      rw [(i4_f1ZProd_congr (hWadj_k 0 (by omega)) hW1 d q hq).trans (i4_f1ZProd_zero_right 0 0 _ d q hq),
          (i4_f1ZProd_congr (hWadj_k 1 (by omega)) hW0 d q hq).trans (i4_f1ZProd_zero_left 0 0 _ d q hq)]
      simp [f1ZZero]
    · simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.sub_zero, Nat.sub_self,
        show (2 : ℕ) - 1 = 1 by decide, show (2 : ℕ) ≠ 0 by decide, ↓reduceIte]
      rw [(i4_f1ZProd_congr (hWadj_k 0 (by omega)) hW2 d q hq).trans (i4_f1ZProd_zero_right 0 0 _ d q hq),
          (i4_f1ZProd_congr (hWadj_k 1 (by omega)) hW1 d q hq).trans (i4_f1ZProd_zero_right 0 0 _ d q hq),
          (i4_f1ZProd_congr (hWadj_k 2 (by omega)) hW0 d q hq).trans (i4_f1ZProd_zero_left 0 0 _ d q hq)]
      simp [f1ZZero]
    · simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.sub_zero, Nat.sub_self,
        show (3 : ℕ) - 1 = 2 by decide, show (3 : ℕ) - 2 = 1 by decide, show (3 : ℕ) ≠ 0 by decide, ↓reduceIte]
      rw [(i4_f1ZProd_congr (hWadj_k 0 (by omega)) hW3 d q hq).trans (hProdOneL hW3_an d q hq),
          (i4_f1ZProd_congr (hWadj_k 1 (by omega)) hW2 d q hq).trans (i4_f1ZProd_zero_right 0 0 _ d q hq),
          (i4_f1ZProd_congr (hWadj_k 2 (by omega)) hW1 d q hq).trans (i4_f1ZProd_zero_right 0 0 _ d q hq),
          (i4_f1ZProd_congr (hWadj_k 3 (by omega)) hW0 d q hq).trans (hProdOneR (i4_f1ZIsAnalytic_smul (-1) hW3_an) d q hq)]
      simp [f1ZSmul, f1ZZero]
  · apply i4_f1Jet_eq_of_coeffs
    intro k hk d q hq
    simp only [f1JetProd, i4_f1JetCoeff_ofCoeffs hk, i4_f1JetCoeff_one 3 k hk]
    interval_cases k
    · simp only [zero_add, Finset.sum_range_one, Nat.sub_zero, ↓reduceIte]
      exact (i4_f1ZProd_congr hW0 (hWadj_k 0 (by omega)) d q hq).trans (hProdOneL i4_f1ZIsAnalytic_one d q hq)
    · simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.sub_zero, Nat.sub_self,
        show (1 : ℕ) ≠ 0 by decide, ↓reduceIte]
      rw [(i4_f1ZProd_congr hW0 (hWadj_k 1 (by omega)) d q hq).trans (i4_f1ZProd_zero_right 0 0 _ d q hq),
          (i4_f1ZProd_congr hW1 (hWadj_k 0 (by omega)) d q hq).trans (i4_f1ZProd_zero_left 0 0 _ d q hq)]
      simp [f1ZZero]
    · simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.sub_zero, Nat.sub_self,
        show (2 : ℕ) - 1 = 1 by decide, show (2 : ℕ) ≠ 0 by decide, ↓reduceIte]
      rw [(i4_f1ZProd_congr hW0 (hWadj_k 2 (by omega)) d q hq).trans (i4_f1ZProd_zero_right 0 0 _ d q hq),
          (i4_f1ZProd_congr hW1 (hWadj_k 1 (by omega)) d q hq).trans (i4_f1ZProd_zero_right 0 0 _ d q hq),
          (i4_f1ZProd_congr hW2 (hWadj_k 0 (by omega)) d q hq).trans (i4_f1ZProd_zero_left 0 0 _ d q hq)]
      simp [f1ZZero]
    · simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.sub_zero, Nat.sub_self,
        show (3 : ℕ) - 1 = 2 by decide, show (3 : ℕ) - 2 = 1 by decide, show (3 : ℕ) ≠ 0 by decide, ↓reduceIte]
      rw [(i4_f1ZProd_congr hW0 (hWadj_k 3 (by omega)) d q hq).trans (hProdOneL (i4_f1ZIsAnalytic_smul (-1) hW3_an) d q hq),
          (i4_f1ZProd_congr hW1 (hWadj_k 2 (by omega)) d q hq).trans (i4_f1ZProd_zero_right 0 0 _ d q hq),
          (i4_f1ZProd_congr hW2 (hWadj_k 1 (by omega)) d q hq).trans (i4_f1ZProd_zero_right 0 0 _ d q hq),
          (i4_f1ZProd_congr hW3 (hWadj_k 0 (by omega)) d q hq).trans (hProdOneR hW3_an d q hq)]
      simp [f1ZSmul, f1ZZero]
  · refine ⟨(0, ![1, 1, 0]), by simp [f1ConicSector], ?_⟩
    change f1JetCoeff 3 3 W (-1) (0 : F1Coord) ![1, 1, 0] ≠ 0
    rw [hW3 (-1) (0, ![1, 1, 0]) (by simp [f1ConicSector])]
    simp [W3, f1OfDrop, f1DropQ0]

theorem S_i_4_operator_infinity_point_comparisons_v1_v1
    (hF1 : T_f_1_local_model_and_finite_descent_v1)
    (hF3 : T_f_3_fixed_quantization_and_sky_points_v1)
    (hF6 : T_f_6_analytic_descent_and_finite_comp_v1)
    (hF7 : T_f_7_finite_comparison_v1)
    (h91 : T_9_1_mixed_bracket_nonclosure)
    (h91nz : T_9_1_obstruction_nonzero)
    (h92 : T_9_2_mixed_einstein_defect_v1)
    (h95 : T_9_5_fixed_source_projection_obstruction_v1)
    (h31 : T_3_1_residue_correspondence)
    (hI3b : T_i_3_projective_infinity_tractor_equivalence_v1)
    (hI3a : T_i_3_spin_local_twistor_algebra_and_lorentz_v1)
    (hI1 : T_i_1_preadmission_reduction_v1)
    (hH5Clk : T_h_5_trial_clock_correction_v1)
    (hH5D9 : T_h_5_d9_executed_finite_trial_v1)
    (hWH1 : T_5_weighted_h1_equiv)
    (h59 : T_5_9_fixed_rule_uniform_transcript_v2)
    (hH3Fix : T_h_3_fixed_shared_normalized_three_edges_v2)
    (hH3Fam : T_h_3_family_moving_three_edges_jets_v1)
    (hD1 : T_d_1_passive_base_complete_family_and_classifying_v3)
    (hG3 : T_g_3_moving_modules_and_framing_v1)
    (hH4Asm : T_h_4c2c_rooted_comparison_assembly_and_id_v1)
    (hH4Int : T_h_4c2c_rooted_op_intertwiner_v1)
    (hH4Faith : T_h_4c2c_rooted_faithfulness_v1)
    (hH4Real : T_h_4c2d_real_structure_transport_v1) :
    T_i_4_operator_infinity_point_comparisons_v1 := by
  have ⟨_, _, _, _, _, hF1_pos, hF1_neg, hF1_ex, hF1_comm, hF1_fin, _⟩ := hF1
  rcases hF3 with ⟨_, _, hF3_uniq, _, _, _, _, hF3_locsys, hF3_ds⟩
  rcases hF6 with ⟨hF6_desc, _, _, _, _, _⟩
  rcases hF7 with ⟨hF7_fund, _, _⟩
  rcases h91 with ⟨h91_noncl, _, _⟩
  rcases h92 with ⟨h92_gen, h92_waves, h92_obs, h92_rep⟩
  rcases h95 with ⟨_, h95_pos, h95_arr, h95_neg⟩
  rcases h31 with ⟨⟨h31_p_ex, h31_p_uniq, h31_p_conv⟩, ⟨h31_m_ex, h31_m_uniq, h31_m_conv⟩⟩
  rcases hI3b with ⟨⟨hI3b_op, hI3b_lamuniq, hI3b_fwd, _, _⟩, ⟨hI3b_conv, hI3b_rt, _⟩, ⟨_, hI3b_null⟩,
    ⟨hI3b_flat, hI3b_flatsep, _⟩, _, ⟨hI3b_nat, hI3b_inner⟩⟩
  rcases hI3a with ⟨⟨_, _, _, _, _, _, hI3a_conn⟩, ⟨hI3a_inf, hI3a_pf, hI3a_zero, hI3a_ring, _⟩,
    ⟨_, _, _, hI3a_extinf, _, _, hI3a_trans⟩,
    ⟨_, _, _, hI3a_spin_inj, _, _, _, hI3a_spin_inf, hI3a_spin_cm1, hI3a_spin_cne, _, _⟩,
    ⟨_, hI3a_lor_pos, hI3a_lor_u1, hI3a_lor_cel, hI3a_lor_mom, _, _, hI3a_lor_herm,
      hI3a_lor_phys, _, hI3a_lor_cent⟩⟩
  rcases hI1 with ⟨hI1_def, hI1_iff, _, _, ⟨_, _, hI1_dualwit⟩⟩
  rcases hH5D9 with ⟨hH5D9_mat, hH5D9_def, _, hH5D9_exec, _⟩
  rcases hH3Fam with ⟨_, _, hH3Fam_cov⟩
  rcases hD1 with ⟨hD1_const, hD1_str, hD1_pol, hD1_cech_inc, hD1_grid⟩
  rcases hG3 with ⟨_, _, ⟨_, _, _, ⟨_, hG3_schur⟩⟩, ⟨_, _, _, _, hG3_wit, _⟩, ⟨_, hG3_g4, _, hG3_g4cnt⟩⟩
  rcases hH4Asm with ⟨hH4Asm_root, hH4Asm_id⟩
  rcases hH4Int with ⟨hH4Int_op, hH4Int_uniq, ⟨hH4Int_refl, hH4Int_symm, hH4Int_trans⟩⟩
  rcases hH4Real with ⟨_, ⟨hH4Real_op, _, _⟩, hH4Real_mod, ⟨hH4Real_uniq, hH4Real_spin⟩⟩
  refine ⟨?_, ?_, ?_⟩
  -- =========================================================================
  -- ASSERTION 1
  -- =========================================================================
  · refine ⟨?_, ?_, ?_⟩
    · -- (1a) Helicity operator primitive + coupled F_{-6} = 24/ζ witness
      have hHomNegEx : ∀ q ∈ ({r : F1PhasePt | r.2 0 ≠ 0 ∧ r.2 1 ≠ 0} : Set F1PhasePt),
          f1HomLift (p9NegLift p95NegWitness) q = f1NegExampleSym q := by
        intro q hq
        have h1 := (hF1_neg p95NegArray 0 0 0 le_rfl (by omega)).2 q hq
        rw [i4_f1NegDualMode_p95] at h1
        have h2 : f1NegSourcePartialSum p95NegArray 0 q = f1NegExampleSym q := hF1_ex.1 q hq
        rw [i4_f1NegPartialSum_p95] at h2
        exact h1.symm.trans h2
      refine ⟨?_, hF1_neg, hF1_comm, ?_⟩
      · intro V F hV hF
        obtain ⟨h1, h2, h3, _, h5⟩ := hF1_pos V F hV hF
        exact ⟨h1, h2, h3, h5, fun W hW hMap => (h95_pos W V F hW hV hMap hF).2⟩
      · refine ⟨h95_arr.1, h95_arr.2.1, h95_arr.2.2,
          ⟨fun q hq => ⟨hF1_ex.1 q hq, hHomNegEx q hq⟩, hF1_ex.2.1, hF1_ex.2.2.2⟩, ?_⟩
        intro U hU hUne hUsub
        obtain ⟨hPlusMem, hMinusMem, hNotSum⟩ := h91_noncl U hU hUne hUsub
        have hVopen : IsOpen {y : P9Base | y 2 ≠ 0} :=
          isOpen_ne_fun (continuous_apply 2) continuous_const
        have hMapU : MapsTo p9PosChart U {y : P9Base | y 2 ≠ 0} := fun x hx => (hUsub hx).2
        have hProjPlus : IsP95PrProjectible U (p81ContactVector (p9PosLift p95NegWitness)) :=
          (h95_pos U _ p95NegWitness hU hVopen hMapU i4_p95NegWitness_analyticOnNhd).2
        have hNotProj := h95_neg.2.2.2.2.2 U hU hUne hUsub
        have hAnPlus : AnalyticOnNhd ℂ (p9PosLift p95NegWitness) U := i4_hPlus_analyticOnNhd U hUsub
        have hAnMinus : AnalyticOnNhd ℂ (p9NegLift p95NegWitness) U :=
          i4_hMinus_analyticOnNhd (fun x hx => (h95_neg.1 x hx).1) U hU hUsub
        refine ⟨hPlusMem, hMinusMem, hNotSum, h91nz U hU hUne hUsub, hProjPlus,
          hNotProj.1, hNotProj.2, fun q hq0 hqU => ?_⟩
        exact ⟨hHomNegEx q (i4_phaseToContact_overlap_mem hq0 (hUsub hqU)),
          hF1_comm U (p9PosLift p95NegWitness) (p9NegLift p95NegWitness) hU hAnPlus hAnMinus q hq0 hqU⟩
    · -- (1b) Mixed Einstein defect & repair (Prop 9.2) and bilateral residue records (Thm 3.1)
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · intro R _ _ t s f q
        obtain ⟨_, hMul, _, hDet, _, _, _, _, hRic, hScal⟩ := h92_gen R t s f q
        obtain ⟨hRic1, _, _, _, hRm1, hRic2, _, _, hRp2, _⟩ := h92_waves R t s f q
        exact ⟨hMul, hDet, hScal, hRic, hRic1, hRic2, hRm1, hRp2⟩
      · obtain ⟨_, _, hTS, _, _, ⟨hSTF, _⟩, hDiv, hNotH, hQ5⟩ := h92_obs
        obtain ⟨hTr, hDivR, _, _, ⟨hMulR, _, hDetR, hRicR, hScalR⟩⟩ := h92_rep
        exact ⟨hTS, hSTF, hDiv, hNotH, hQ5, hTr, hDivR, hMulR, hDetR, hRicR, hScalR⟩
      · exact ⟨h31_p_ex, fun U hU => ⟨h31_p_conv U hU, fun U' hU' => h31_p_uniq U U' hU hU'⟩,
          h31_m_ex, fun U hU => ⟨h31_m_conv U hU, fun U' hU' => h31_m_uniq U U' hU hU'⟩⟩
    · -- (1c) Finite & analytic nonlinear operator gluing (F.1, F.6, F.7 + genuine N=3 Moyal witness) & §F.4 uniqueness
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · intro ι U O O3 O4 φ0 E0 Hlog hRef hH hH0 hHdiag hCoc N
        obtain ⟨hFinN, hTrN⟩ := hF1_fin ι U O O3 O4 φ0 E0 Hlog hRef hH hH0 hHdiag hCoc
        exact ⟨(hFinN N).1, (hFinN N).2.1, (hTrN N).2.2⟩
      · intro ι E _ _ _ _ R_a Ω_μ isFwd U O_big O_src_big O_src O_mid O_tgt O_par O O3_par O3 O4
          φ0 E0 H Φ Ψ hFam
        obtain ⟨_, _, ⟨h1in, hDesc⟩, hU1, _⟩ :=
          hF6_desc ι E R_a Ω_μ isFwd U O_big O_src_big O_src O_mid O_tgt O_par O O3_par O3 O4
            φ0 E0 H Φ Ψ hFam
        exact ⟨h1in, hDesc, hU1⟩
      · intro N R_a U B hR hUsub hB hAdj
        obtain ⟨_, _, _, _, hUnit, hMag, _⟩ := hF7_fund N R_a U B hR hUsub hB hAdj
        exact ⟨hUnit, hMag⟩
      · exact i4_d1_n3_moyal_discrepancy hF1
      · intro U ψ hU hCon hSub hLoc
        obtain ⟨P, hP1, hP2, hP3, hP4, _, hP6, _, hP8⟩ := hF3_uniq U ψ hU hCon hSub hLoc
        exact ⟨P, hP1, hP2, hP3, hP4, hP6, hP8⟩
  -- =========================================================================
  -- ASSERTION 2
  -- =========================================================================
  · refine ⟨?_, ?_, ?_⟩
    · -- (2a) Coupled forward chain on any `IsIndependentOperatorObjectV2 Λ O` + hoisted unconditional rank-4 algebra & curved spin transport
      refine ⟨?_, ?_, ?_, hI3a_trans, ?_, ⟨hI3a_spin_inj, hI3a_spin_cm1, hI3a_spin_cne⟩⟩
      · intro Λ ι O hO
        obtain ⟨hI2, hPt⟩ := hI3b_op Λ ι O hO
        have hAff : IsCalibratedAffineObject Λ (opToCalibratedAffine O) := hI2.2
        obtain ⟨gE, hRec, hUniq, hEin, hTr⟩ := hI3b_fwd Λ ι (opToCalibratedAffine O) hAff
        have hInf := hI3a_inf (Λ / 6)
        have hMu0 : i3SolderMat (trMu (trI Λ)) = 0 := by
          ext a b
          fin_cases a <;> fin_cases b <;> simp [i3SolderMat, trMu, trI, trVec, trIdx]
        have hTrI : i3ExteriorSquareOfTractor (trI Λ) = i3InfinityCov (Λ / 6) := by
          have h1 : i3ExteriorSquareOfTractor (trI Λ) = i3ExteriorSquareMap 1 0 (-(Λ / 6)) := by
            simp only [i3ExteriorSquareOfTractor, hMu0]
            simp [trI, trVec, neg_div]
          exact h1.trans hInf.1
        refine ⟨hI2, hPt, fun Λ' hΛ' => (hI3b_lamuniq Λ' Λ ι (opToCalibratedAffine O) hΛ' hAff),
          ⟨gE, hRec, hUniq, hEin, fun ω hω hω0 => ?_⟩⟩
        obtain ⟨hCal, hTF, hLam, hResc, hSc⟩ := hTr ω hω hω0
        refine ⟨hCal, hTF, hLam, hResc, ?_⟩
        filter_upwards [hSc] with x hx
        exact ⟨hx, by rw [hx, hTrI]⟩
      · intro Λ
        have hInf := hI3a_inf (Λ / 6)
        have hExt := hI3a_extinf.2 Λ
        refine ⟨hInf.2.2.2.1, hInf.2.2.2.2.1, hI3a_pf Λ, hInf.2.2.2.2.2.2.2.2.1,
          hExt.1, hExt.2.1, ?_, ?_, fun g => hI3a_spin_inf g (Λ / 6)⟩
        · intro hΛne
          have hcne : Λ / 6 ≠ 0 := div_ne_zero hΛne (by norm_num)
          exact ⟨(hInf.2.2.2.2.2.2.2.2.2.2.2 hcne).1, (hInf.2.2.2.2.2.2.2.2.2.2.2 hcne).2.1⟩
        · intro hΛ0
          subst hΛ0
          rw [zero_div]
          exact ⟨hI3a_zero.2.2.1, hI3a_zero.2.2.2.1, hI3a_zero.2.2.2.2.1⟩
      · intro g inv x hx hSym hAn hInv a Λ v μ dμ σ dσ ρ dρ
        have hc := hI3a_conn g inv x hx hSym hAn hInv a
        exact ⟨hc.2.2.2.1 (Λ / 6) σ dσ ρ dρ v μ dμ, (hc.2.2.2.2 Λ (i3SolderMat v)).2⟩
      · intro R _ _ c
        have hr := hI3a_ring R c
        exact ⟨hr.2.1, hr.2.2.2.1, hr.2.2.2.2.1⟩
    · -- (2b) Converse, round-trip, null parallelism, flat 12C test, rooted & inner naturality
      refine ⟨?_, hI3b_rt, hI3b_null, ⟨?_, ?_⟩, ?_, ?_⟩
      · intro Λ e0 beta0 gAux I hI
        obtain ⟨hEv, hEin, hEx⟩ := hI3b_conv Λ e0 beta0 gAux I hI
        refine ⟨?_, hEin, hEx⟩
        filter_upwards [hEv] with x hx
        exact ⟨hx.2.2.1, hx.2.2.2.1, hx.2.2.2.2⟩
      · intro C
        have hF := hI3b_flat C
        exact ⟨hF.1, hF.2.1, hF.2.2.2.2.2.2.2.2.2.2.2.1, hF.2.2.2.2.2.2.2.2.2.2.2.2.1,
          hF.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
      · intro C₁ C₂ hne
        have hS := hI3b_flatsep C₁ C₂ hne
        exact ⟨hS.1, hS.2.1, hS.2.2.2⟩
      · intro Λ κ κ' hFinκ' O₂ S₂ g₂ hO₂ hRec₂ hS₂ hS₂rec hN₂ ρ₂ E₂ φ₂ ψ₂ hAdm
        obtain ⟨ρ₂', hρ₂'pos, hρ₂'le, hBody⟩ :=
          hI3b_nat Λ κ κ' hFinκ' O₂ S₂ g₂ hO₂ hRec₂ hS₂ hS₂rec hN₂ ρ₂ E₂ φ₂ ψ₂ hAdm
        refine ⟨ρ₂', hρ₂'pos, hρ₂'le, fun ι α β _ _ O₁ g₁ hO₁ hRec₁ ρ' hρ'pos hρ'le comp rs rt Cs Ct hComp => ?_⟩
        have hR := hBody ι α β O₁ g₁ hO₁ hRec₁ ρ' hρ'pos hρ'le comp Cs Ct hComp
        exact ⟨hR.1, hR.2.1, hR.2.2.1⟩
      · intro ι κ O₁ O₂ c₁ c₂ P hNorm
        obtain ⟨_, hAffGerm, hSpinEq, hMatEq, W_op, hW_op, hW_sky, hAct⟩ :=
          hI3b_inner ι κ O₁ O₂ c₁ c₂ P hNorm
        exact ⟨hAffGerm, hSpinEq, hMatEq, W_op, hW_sky,
          fun i j => ⟨(hW_op i j).1, (hW_op i j).2.1, (hW_op i j).2.2.1⟩, hAct⟩
    · -- (2c) Lemma I.1 reduction defect DIRECTLY COUPLED to Prop H.5 clock & D.9 correction on the SAME radius (Defect D2 & M3 fix)
      refine ⟨?_, ⟨hI1_iff, ?_⟩, ?_⟩
      · intro k P a E N p hStage
        have hClk := hH5Clk P a E N p hStage
        have hExec := hH5D9_exec hStage
        refine ⟨?_, fun i j z hz => ⟨(hClk.1 i j z hz).2.2.2.1, (hClk.1 i j z hz).2.2.2.2⟩, hExec, ?_⟩
        · intro ε i j z
          have hMat := hH5D9_mat (E.trial N p) (E.trialReadout N p) ε i j z
          refine ⟨hMat.1, hMat.2, fun hNZi hNZj => ?_⟩
          let L := (strictTrialRebundle (E.trial N p) (E.trialReadout N p)).lift
          let phi := h5TrialPointMap L ε i j
          let si := h5TrialState L ε j
          let sj := h5TrialState L ε i
          let B := finiteSourceOpticalMatrix L ε i j
          have hDefEq : pI1TrialDefect phi si sj B z = finiteSourceOpticalDefect L ε i j z :=
            hH5D9_def L ε i j z hNZi hNZj
          have hI1d := hI1_def ℂ P9Pt P9Pt phi si sj B z
          refine ⟨hDefEq, hI1d.2.2.2.1, ?_, ?_⟩
          · rw [← hDefEq]
            exact hI1d.2.2.2.2
          · intro c hDet
            rw [← hDefEq]
            exact hI1_iff ℂ P9Pt P9Pt phi si sj B (fun _ => c) z hDet
        · obtain ⟨r₁, hr₁, hEq₁, _⟩ := hClk.2
          obtain ⟨r₂, hr₂, hEq₂, hEx₂, hCorr₂⟩ := hExec
          let r : ℝ := min r₁ r₂
          have hr : 1 < r := lt_min hr₁ hr₂
          have hle₁ : r ≤ r₁ := min_le_left _ _
          have hle₂ : r ≤ r₂ := min_le_right _ _
          let C := E.trial N p
          let R := E.trialReadout N p
          let R' := strictTrialRebundle C R
          have hClkEq : ∀ m, h5TrialClockCochain C R r m = trialActualDefectCochain N R' m := by
            intro m
            funext s t q
            by_cases hq : q ∈ p1p1Overlap r s t
            · have hq₁ : q ∈ p1p1Overlap r₁ s t := i4_p1p1Domain_mono hr hle₁ _ _ hq
              have h1 := congrFun (congrFun (congrFun (hEq₁ m).1 s) t) q
              simpa [h5TrialClockCochain, hq, hq₁] using h1
            · simp [h5TrialClockCochain, hq, R']
          have hD9Eq : ∀ m, h5D9Cochain C R r m = trialActualDefectCochain N R' m := by
            intro m
            funext s t q
            by_cases hq : q ∈ p1p1Overlap r s t
            · have hq₂ : q ∈ p1p1Overlap r₂ s t := i4_p1p1Domain_mono hr hle₂ _ _ hq
              have h2 := congrFun (congrFun (congrFun (hEq₂ m) s) t) q
              simpa [h5D9Cochain, hq, hq₂] using h2
            · simp [h5D9Cochain, hq, R']
          have hEqBoth : ∀ m, h5TrialClockCochain C R r m = trialActualDefectCochain N R' m ∧
              h5TrialClockCochain C R r m = h5D9Cochain C R r m := fun m =>
            ⟨hClkEq m, (hClkEq m).trans (hD9Eq m).symm⟩
          have hCochSame : ∀ m, h5TrialClockCochain C R r m = h5D9Cochain C R r₂ m := fun m =>
            (hClkEq m).trans (hEq₂ m).symm
          refine ⟨r, hr, hEqBoth, ?_, ?_⟩
          · intro n
            obtain ⟨hr₂n, E₂, hConn₂, hW₂, hCls₂, _, _⟩ := hEx₂ n
            obtain ⟨E_iso, hConn, _⟩ := hWH1 r n hr
            have hr_n : WKernelZ1 r (n + 2) (h5TrialClockCochain C R r (n + 2)) := by
              rw [hCochSame (n + 2)]
              exact i4_WKernelZ1_mono hr hle₂ hr₂n
            have hW_n : WConnects r (n + 2) (h5TrialClockCochain C R r (n + 2))
                (ft3TrialSchoutenOf N R.lift.rawMetric (n + 2)).1
                (wTrialPrimitive (ft3TrialSchoutenOf N R.lift.rawMetric (n + 2)).1) := by
              rw [hCochSame (n + 2)]
              exact i4_WConnects_mono hr hle₂ hW₂
            refine ⟨hr_n, E_iso, hConn, ?_⟩
            have h1 := hConn ⟨h5TrialClockCochain C R r (n + 2), hr_n⟩
              (ft3TrialSchoutenOf N R.lift.rawMetric (n + 2))
              (wTrialPrimitive (ft3TrialSchoutenOf N R.lift.rawMetric (n + 2)).1) hW_n
            have h2 := hConn₂ ⟨h5D9Cochain C R r₂ (n + 2), hr₂n⟩
              (ft3TrialSchoutenOf N R.lift.rawMetric (n + 2))
              (wTrialPrimitive (ft3TrialSchoutenOf N R.lift.rawMetric (n + 2)).1) hW₂
            exact h1.trans (h2.symm.trans hCls₂)
          · intro E_iso hConn hr_r i j hInd z hz
            let hr₂_all : ∀ n : ℕ, WKernelZ1 r₂ (n + 2) (h5D9Cochain C R r₂ (n + 2)) :=
              fun n => Classical.choose (hEx₂ n)
            let E₂_all : ∀ n : ℕ, WWeightedH1 r₂ (n + 2) ≃ₗ[ℂ] D5Q (n + 2) :=
              fun n => Classical.choose (Classical.choose_spec (hEx₂ n))
            have hConn₂_all : ∀ (n : ℕ) (r₀ : wKernelCocycles r₂ (n + 2)) (A : d5SymTF n) (u : WChart0),
                WConnects r₂ (n + 2) r₀ A.1 u → E₂_all n (Submodule.Quotient.mk r₀) = Submodule.Quotient.mk A :=
              fun n => (Classical.choose_spec (Classical.choose_spec (hEx₂ n))).1
            have hSum₂ := hCorr₂ E₂_all hConn₂_all hr₂_all i j hInd z hz
            have hEqCls : ∀ n : ℕ, E_iso n (Submodule.Quotient.mk (⟨h5TrialClockCochain (E.trial N p) (E.trialReadout N p) r (n + 2), hr_r n⟩ :
                wKernelCocycles r (n + 2))) =
                E₂_all n (Submodule.Quotient.mk (⟨h5D9Cochain (E.trial N p) (E.trialReadout N p) r₂ (n + 2), hr₂_all n⟩ :
                wKernelCocycles r₂ (n + 2))) := by
              intro n
              have hspec := Classical.choose_spec (Classical.choose_spec (hEx₂ n))
              have hW_n : WConnects r (n + 2) (h5TrialClockCochain C R r (n + 2))
                  (ft3TrialSchoutenOf N R.lift.rawMetric (n + 2)).1
                  (wTrialPrimitive (ft3TrialSchoutenOf N R.lift.rawMetric (n + 2)).1) := by
                rw [hCochSame (n + 2)]
                exact i4_WConnects_mono hr hle₂ hspec.2.1
              have h1 := hConn n ⟨h5TrialClockCochain C R r (n + 2), hr_r n⟩
                (ft3TrialSchoutenOf N R.lift.rawMetric (n + 2))
                (wTrialPrimitive (ft3TrialSchoutenOf N R.lift.rawMetric (n + 2)).1) hW_n
              have h2 := hConn₂_all n ⟨h5D9Cochain C R r₂ (n + 2), hr₂_all n⟩
                (ft3TrialSchoutenOf N R.lift.rawMetric (n + 2))
                (wTrialPrimitive (ft3TrialSchoutenOf N R.lift.rawMetric (n + 2)).1) hspec.2.1
              exact h1.trans h2.symm
            have hFunEq :
                (fun n : ℕ =>
                  P.liftCorrection (n + 2)
                    (-d5L (n + 2)
                          ((E₂_all n) (Submodule.Quotient.mk (⟨h5D9Cochain (E.trial N p) (E.trialReadout N p) r₂ (n + 2), hr₂_all n⟩ : wKernelCocycles r₂ (n + 2)))) +
                      (d5Iota (n + 2))
                        ((if N = 0 then (generationPlus (a.input p) (n + 2 - 2), generationMinus (a.input p) (n + 2 - 2)) else 0) -
                          (E.stage (N + 1) p).trialRecord (n + 2)))
                    i j z) =
                (fun n : ℕ =>
                  P.liftCorrection (n + 2)
                    (-d5L (n + 2)
                          ((E_iso n) (Submodule.Quotient.mk (⟨h5TrialClockCochain (E.trial N p) (E.trialReadout N p) r (n + 2), hr_r n⟩ : wKernelCocycles r (n + 2)))) +
                      (d5Iota (n + 2))
                        ((if N = 0 then (generationPlus (a.input p) (n + 2 - 2), generationMinus (a.input p) (n + 2 - 2)) else 0) -
                          (E.stage (N + 1) p).trialRecord (n + 2)))
                    i j z) := by
              funext n
              rw [hEqCls n]
            exact hFunEq ▸ hSum₂
      · obtain ⟨B, h1, h2, h3, _, _, h6⟩ := hI1_dualwit
        exact ⟨B, h1, h2, h3, h6⟩
      · obtain ⟨P, hP, hFam⟩ := h59
        refine ⟨P, hP, ?_, ?_⟩
        · intro k a ha
          obtain ⟨E, U, hUopen, hRet, hClSub, _, hUnif, _, _, _, hNC⟩ := hFam a ha
          exact ⟨E, U, hUopen, hRet, subset_closure.trans hClSub, hUnif, fun p hp N => hH5D9_exec (hNC p hp N)⟩
        · intro Λ a ha
          have hSingle : IsGenerationInput (singleGenerationInput Λ a) :=
            ⟨isOpen_univ, isCompact_singleton, Set.singleton_nonempty _, Set.subset_univ _, fun _ _ => ha, Or.inl rfl⟩
          obtain ⟨E, U, _, hRet, _, _, hUnif, _, _, _, hNC⟩ := hFam (singleGenerationInput Λ a) hSingle
          exact ⟨E, hUnif, fun N => hH5D9_exec (hNC 0 (hRet rfl) N)⟩
  -- =========================================================================
  -- ASSERTION 3
  -- =========================================================================
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · -- (3a) Coupled on `IsIndependentOperatorObjectV2 Lam O`: H.3 shared 3-edge (M1 hardened) + saturated refinement + compact jets
      refine ⟨?_, ?_⟩
      · intro ι Lam O hO
        refine ⟨(hI3b_op Lam ι O hO).2, ?_, ?_⟩
        · obtain ⟨W₀, hW₀mem, hW₀open, hW₀body⟩ := hH3Fix O hO
          refine ⟨W₀, hW₀mem, hW₀open, fun x hx Rcal β u I hxR hIn hNz hMod R hR => ?_⟩
          obtain ⟨G, U, X, Parent, Q, F, FInv, Clock, frame, Ω, r, V, Vouter, χ, η, lam, J,
            Nphase, rPhase, _, Vflow0, Vflow1, Vflow2, VflowB, Astd, Cstd, Dstd,
            hΩopen, h0Ω, h1r, hrR, hVprop, hUXprop, hN0, hN1, hN2, hAstdOpen, h0Astd, hStdProp, hFlowProp, hMain⟩ :=
            hW₀body x hx Rcal β u I hxR hIn hNz hMod R hR
          have hNParent : ∀ a : Fin 3, Nphase a ⊆ Parent a := fun a => by
            obtain ⟨_, _, _, _, hIR, hRT, hTS, hSB, hBP, _⟩ := (Clock a).cert
            fin_cases a
            · exact hN0.trans (hTS.trans (hSB.trans hBP))
            · exact hN1.trans (hIR.trans (hRT.trans (hTS.trans (hSB.trans hBP))))
            · exact hN2.trans (hIR.trans (hRT.trans (hTS.trans (hSB.trans hBP))))
          refine ⟨G, U, X, Parent, Q, F, FInv, Clock, frame, Ω, r, V, Vouter, χ, η, lam, J, Nphase, rPhase,
            Vflow0, Vflow1, Vflow2, VflowB, Astd, Cstd, Dstd,
            hΩopen, h0Ω, h1r, hrR, ?_, hN0, hN1, hN2, hAstdOpen, h0Astd, hStdProp, ?_, ?_⟩
          · intro a
            obtain ⟨hVo, h0V, hVVout, hVouto⟩ := hVprop a
            obtain ⟨hUo, hUc, hUsec, hpU, hXo, hXc, hXO, hParU, hrP, hNo, hNc, hpN, hTube⟩ := hUXprop a
            exact ⟨hVo, h0V, hVVout, hVouto, hUo, hUc, hUsec, hpU, hXo, hXc, hXO, hParU,
              hrP, hNo, hNc, hpN, hNParent a, (hNParent a).trans hParU, hTube⟩
          · intro a b hab
            obtain ⟨hV0, h0V0, hVsub, hV2sub, _, _, _, _, _, hFlow⟩ := hFlowProp a b hab
            exact ⟨hV0, h0V0, hVsub, hV2sub, fun μ hμ => (hFlow μ hμ).1⟩
          · intro t ht μ hμ
            have hM := hMain t ht μ hμ
            refine ⟨hM.1, hM.2.1, hM.2.2.2.2.2.1, hM.2.2.2.2.2.2.1, hM.2.2.2.2.2.2.2.2.2.1, ?_,
              hM.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
            intro a b hab
            obtain ⟨_, _, _, _, _, _, hRoot, _, hAn, _, _, hAct, _⟩ :=
              hM.2.2.2.2.2.2.2.2.2.2.2.2.1 a b hab
            exact ⟨hRoot, hAn, hAct⟩
        · intro _ rho E phi psi hArr
          exact hH4Asm_id Lam ι O rho E phi psi hO hArr
      · intro E _ _ D_t K_param W_op W_mod m F_op G_op F_mod G_mod ι Ω_chart
          hDt hK hWop hWcon hWmod hΩopen hKsub hLoc
        obtain ⟨s, h1, h2, h3, _, _, _, hJetOp, _, _, _, hGevMod, hJetMod⟩ :=
          hH3Fam_cov E D_t K_param W_op W_mod m F_op G_op F_mod G_mod ι Ω_chart
            hDt hK hWop hWcon hWmod hΩopen hKsub hLoc
        refine ⟨s, h1, h2, h3, ?_, ?_, ?_⟩
        · intro d N p hp
          have hJ := hJetOp d N p hp
          exact ⟨hJ.1, fun n hn => (hJ.2 n hn).2⟩
        · intro Kt KW hKt hKtsub hKW hKWsub
          exact (hGevMod Kt KW hKt hKtsub hKW hKWsub).1
        · intro r N p hp
          have hJ := hJetMod r N p hp
          exact ⟨hJ.1, fun n hn => (hJ.2 n hn).2⟩
    · -- (3b) Complete 4D physical point family, Segre quadric, fiberwise constancy, 4D straightening, Čech cohomology & incidence ranks, 4-grid
      refine ⟨?_, hD1_const, ?_, hD1_cech_inc, ?_⟩
      · intro ι seed pol
        obtain ⟨hH0, hEquiv, hPt⟩ := hD1_pol seed pol
        refine ⟨hH0, hEquiv, fun a b z A hIn => ?_⟩
        obtain ⟨hSurj, hKerNe, hKer, hJetVan, out, hOutSurj, hOutEq, identify, hIdEq, _⟩ := hPt a b z A hIn
        exact ⟨hSurj, hKerNe, hKer, hJetVan, out, hOutSurj, hOutEq, identify, hIdEq⟩
      · intro F Y_tot d S₀ p e b s hS₀ h0 hSec hFib hb0 hAn hSurj
        obtain ⟨π, U_S, U_tot, Ψ, ΨInv, hπAn, _, hπEq, _, hUSopen, h0US, hUtotOpen, h0Utot, hSub,
          hΨAn, hΨInvAn, _, _, hLeft, hRight, _, _, _⟩ :=
          hD1_str d S₀ p e b s hS₀ h0 hSec hFib hb0 hAn hSurj
        exact ⟨π, U_S, U_tot, Ψ, ΨInv, hπAn, hπEq, hUSopen, h0US, hUtotOpen, h0Utot, hSub,
          hΨAn, hΨInvAn, hLeft, hRight⟩
      · intro d rho0 rho1 zeta0 zeta1 G M hr hz hM evalGrid hAn hFD
        obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hUniq⟩ :=
          hD1_grid d rho0 rho1 zeta0 zeta1 G M hr hz hM hAn hFD
        exact hUniq
    · -- (3c) Complete-sky cone `𝒬̂`, Schur lemma, unitary-associator module descent, whole-parameter framing
      refine ⟨⟨hF3_locsys.2.2.2.1, hF3_locsys.2.2.2.2.2.2.2, hF3_ds.2⟩, hG3_schur, ?_, ?_, hG3_g4cnt⟩
      · obtain ⟨C, φij, φjk, φik, τij, τjk, τik, h1, h2, h3, _, h5, h6, h7, h8, h9, _, h11, h12, h13⟩ := hG3_wit
        exact ⟨C, φij, φjk, φik, τij, τjk, τik, h1, h2, h3, h5, h6, h7, h8, h9, h12, h11, h13⟩
      · intro E_S _ _ S hS
        have hG4 := hG3_g4 E_S S hS
        exact ⟨hG4.2.1, hG4.2.2.2.2.2.1⟩
    · -- (3d) Unconditional rooted comparison assembly + intertwiner/counit uniqueness/equivalence + same-atlas faithfulness (Defect D3 fix)
      refine ⟨hH4Asm_root, ?_, hH4Faith.1⟩
      intro Lam ι κ α₁ β₁ α₂ β₂ _ _ _ _ O₁ O₂ rho2 E2 phi2 psi2 c1 c2 rs1 rt1 rs2 rt2 Cs1 Ct1 Cs2 Ct2
        hO1 hO2 hR1 hR2
      have hT1an : ∀ i1 i2 j1 j2, f1ZIsAnalytic 0 (opCompDov O₁ O₂ c1.affHom i1 i2 j1 j2) (c1.TOp i1 i2 j1 j2) :=
        fun i1 i2 j1 j2 => (hR1.2.2.2.2.2.1 i1 i2 j1 j2).1
      have hT2an : ∀ i1 i2 j1 j2, f1ZIsAnalytic 0 (opCompDov O₁ O₂ c2.affHom i1 i2 j1 j2) (c2.TOp i1 i2 j1 j2) :=
        fun i1 i2 j1 j2 => (hR2.2.2.2.2.2.1 i1 i2 j1 j2).1
      have hF1an : ∀ i j W_src W_tgt, OpCompModPair O₁ O₂ c1.affHom i j W_src W_tgt →
          ∀ d v, opModIsAnalytic d W_src v → opModIsAnalytic d W_tgt (c1.FMod i j v) :=
        fun i j W_src W_tgt hP => ((hR1.2.2.2.2.2.2.2.1 i j).1 W_src W_tgt hP).2.2.2
      have hF2an : ∀ i j W_src W_tgt, OpCompModPair O₁ O₂ c2.affHom i j W_src W_tgt →
          ∀ d v, opModIsAnalytic d W_src v → opModIsAnalytic d W_tgt (c2.FMod i j v) :=
        fun i j W_src W_tgt hP => ((hR2.2.2.2.2.2.2.2.1 i j).1 W_src W_tgt hP).2.2.2
      have hSky2c1 : ∀ (ab1' ab2' : Bool) (z' : ℂ × ℂ) (j : κ),
          AtlasInChart O₂.OY (O₂.Q (c1.affHom.base 0) ab1' ab2' z') j → ∀ t' : ℂ, t' ≠ 0 →
            f1ContactToPhase (atlasCoord O₂.phiY (O₂.Q (c1.affHom.base 0) ab1' ab2' z') j) t' ∈ O₂.UOp j :=
        fun ab1' ab2' z' j hIn => (hR1.2.2.2.1 ab1' ab2' z' j hIn).2
      refine ⟨hH4Int_refl c1 hO1 hO2 hR1.1 hR1.2.1 hSky2c1 hR1.2.2.2.2.1 hT1an hF1an,
        fun hEq => hH4Int_symm c1 c2 hO1 hO2 hR1.1 hR2.1 hR1.2.1 hR1.2.2.2.2.1 hT1an hT2an hF1an hF2an hEq,
        ?_, ?_, ?_⟩
      · intro α₃ β₃ _ _ c3 rs3 rt3 Cs3 Ct3 hR3 hEq12 hEq23
        have hT3an : ∀ i1 i2 j1 j2, f1ZIsAnalytic 0 (opCompDov O₁ O₂ c3.affHom i1 i2 j1 j2) (c3.TOp i1 i2 j1 j2) :=
          fun i1 i2 j1 j2 => (hR3.2.2.2.2.2.1 i1 i2 j1 j2).1
        exact hH4Int_trans c1 c2 c3 hO1 hO2 hR1.1 hR2.1 hR3.1 hR1.2.1 hR2.2.2.1 hR2.2.2.2.1
          hR1.2.2.2.2.1 hT1an hT2an hT3an hF1an hF2an hEq12 hEq23
      · intro hGerm
        obtain ⟨W_op, P, hW, hSky, hP, hOv⟩ :=
          hH4Int_op c1 c2 hO1 hO2 hR1.1 hR2.1 hSky2c1 hR1.2.2.2.2.1 hR2.2.2.2.2.1
            hR1.2.2.2.2.2.1 hR2.2.2.2.2.2.1 hGerm
        refine ⟨W_op, P, hSky, fun i j => ?_, hOv⟩
        exact ⟨(hW i j).1, (hW i j).2.1, (hW i j).2.2.1, (hP i j).1, (hP i j).2.1,
          (hP i j).2.2.1, (hP i j).2.2.2.1, (hP i j).2.2.2.2⟩
      · intro P P' hNP hNP'
        obtain ⟨W_eq, hW, hSky⟩ := hH4Int_uniq c1 c2 P P' hO1 hO2 hR1.1 hR1.2.2.2.2.1 hNP hNP'
        exact ⟨W_eq, hSky, fun i j => ⟨(hW i j).1, (hW i j).2.1, (hW i j).2.2.1, (hW i j).2.2.2⟩⟩
    · -- (3e) Coupled Lorentz sky `S²`, phase-scaled fibers, and operator/module real-structure transport
      refine ⟨⟨fun P => ⟨hI3a_lor_pos P, fun hP => ⟨(hI3a_lor_cel P hP).1, (hI3a_lor_cel P hP).2,
          hI3a_lor_phys P hP⟩⟩,
        hI3a_lor_u1, hI3a_lor_mom, hI3a_lor_herm, fun A => (hH4Real_spin A).1, hI3a_lor_cent.1,
        fun π hπ => ⟨(hI3a_lor_cent.2 π hπ).1, (hI3a_lor_cent.2 π hπ).2.2⟩⟩, ?_, ?_⟩
      · intro ι κ O1 O2 i ci j cj U1 U1c U2 U2c W1 W1c W2 W2c ΦJ1 ΦJ1c Φk ΦkInv ΦkcInv
          J1 J1_c k kInv k_c k_cInv Z1 U_c V j1 j1_c F FInv F_c F_cInv
          hO1 hO2 hL1 hL1c hL2 hL2c hMapJ1c hMapk hJ1 hJ1c hk hkInv hkcInv hZ1 hUc hV
          hSq1 hKc hK hSemi1 hSemi1c hSemiF hSemiFInv hSemiFc hSemiFcInv hModSq1 hModFc hModF
        obtain ⟨hZ2, hOpSq⟩ := hH4Real_op U1 U1c U2 ΦJ1 ΦJ1c Φk ΦkInv J1 J1_c k kInv k_c k_cInv
          Z1 U_c V hMapJ1c hMapk hJ1 hJ1c hk hkInv hZ1 hUc hV hSq1 hKc hK
        obtain ⟨hS2, hS2c, hModSq2⟩ := hH4Real_mod O1 O2 i ci j cj U1 U1c U2 U2c W1 W1c W2 W2c
          ΦJ1 ΦJ1c Φk ΦkInv ΦkcInv J1 J1_c k kInv k_c k_cInv Z1 U_c V j1 j1_c F FInv F_c F_cInv
          hO1 hO2 hL1 hL1c hL2 hL2c hJ1 hJ1c hk hkInv hkcInv hZ1 hUc hV
          hSemi1 hSemi1c hSemiF hSemiFInv hSemiFc hSemiFcInv hModSq1 hModFc hModF
        exact ⟨hZ2, hOpSq, hS2, hS2c, hModSq2⟩
      · intro κ O2 j cj U2 U2c W2 W2c ΦJ2 ΦJ2c J2 J2_c J2' J2'_c Z2 Z2' P P_c j2 j2_c j2' j2'_c
          hO2 hL2 hL2c hMap hJ2 hJ2c hZ2 hZ2' hP hPc hSq hSq' hRel hRelc hS2 hS2c hMSq hMRel hMRelc
        obtain ⟨_, hZeq, hMSq', hRoot⟩ := hH4Real_uniq O2 j cj U2 U2c W2 W2c ΦJ2 ΦJ2c
          J2 J2_c J2' J2'_c Z2 Z2' P P_c j2 j2_c j2' j2'_c
          hO2 hL2 hL2c hMap hJ2 hJ2c hZ2 hZ2' hP hPc hSq hSq' hRel hRelc hS2 hS2c hMSq hMRel hMRelc
        exact ⟨hZeq, hMSq', hRoot⟩

end ProjectiveTwistorEinsteinGerms.Cards

end
