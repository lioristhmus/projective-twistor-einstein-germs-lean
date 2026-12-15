module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_5_source_obstruction_six_modes_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_4_normal_tractor_prolongation_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_ft13_linearized_curvature_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_ft14_step_jet_calculus_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_ft3_trial_schouten_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_5_actual_defect_to_schouten_class_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_weighted_overlap
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_5_trial_clock_correction_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_5_d9_executed_finite_trial_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_i_1_preadmission_reduction_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_3_contact_local_optical_obstruction_v1
public import ProjectiveTwistorEinsteinGerms.Analysis.ActualCoordinateCalculus
public import ProjectiveTwistorEinsteinGerms.Analysis.AnalyticMatrixInverse
public import ProjectiveTwistorEinsteinGerms.Analysis.DirectionalDerivatives
public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.LinearCombination

/-!
# Proof of Proposition J.5 (`S_j_5_source_obstruction_six_modes_v1_v1`)

Proves `T_j_5_source_obstruction_six_modes_v1` (manuscript L5240–5266) by combining:
1. Flat-space `Hess_0` kernel classification (`T_9_3_contact_local_optical_obstruction_v1` Clause 6
   + analytic identity principle on connected open neighborhoods of `0`) and exact flat tractor
   prolongation / numerical variation calculations (`Δ q = 8`, `δλ = 12 γ`);
2. Arbitrary order-`N + 1` six-mode and quadratic conformal scale responses (`T_5_ft13` Clause 3);
3. Actual flat-residue §5 trial stage evaluation of the J.1 normal-tractor defect at provisional
   density `σ = 1` (`T_5_4` Clause 4, `T_5_ft14_step_jet_calculus_v1`, `T_5_ft3_trial_schouten_v1`)
   and its non-circular identification with the D.9 adapted mismatch `(G_i ∘ Φ_{ij})⁻¹ r_{ij}
   = e_1 - T_{ij} e_1`, clock mismatch, and `o_m` / `L_m` correction (`T_5_5`, `T_h_5_trial_clock_correction_v1`,
   `T_h_5_d9_executed_finite_trial_v1`, `T_i_1_preadmission_reduction_v1`).
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields CoordinateCurvature Amplitude Metric Filter Set
open ActualMetricCovariantSlotCommutator
  (ordinaryMetricInverse analyticAt_connection connection_torsion_free)
open ActualCoordinateCalculus
open ActualSpinTaylor (coordPartial_eq_fderiv)
open scoped Topology BigOperators

/-! ### Section 1: Flat Metric Helpers and Six-Mode Calculus -/

private abbrev j5FlatM : MetricField := fun _ => FixedTangent.metric

private theorem j5_metric_inv : FixedTangent.metric⁻¹ = FixedTangent.metric :=
  Matrix.inv_eq_left_inv FixedTangent.metric_mul_self

private theorem j5_metric_det_ne_zero : FixedTangent.metric.det ≠ 0 := by
  intro h
  have h1 : (FixedTangent.metric * FixedTangent.metric).det = 1 := by
    rw [FixedTangent.metric_mul_self, Matrix.det_one]
  rw [Matrix.det_mul, h, zero_mul] at h1
  exact zero_ne_one h1

private theorem j5_flat_coordPartial_const (c : ℂ) (x : Point) (a : Index) :
    coordPartial a (fun _ => c) x = 0 := by
  rw [coordPartial_eq_fderiv _ x (differentiableAt_const c) a,
    (hasFDerivAt_const (𝕜 := ℂ) c x).fderiv]
  rfl

private theorem j5_flat_connection (x : Point) (a b m : Index) :
    connection j5FlatM (ordinaryMetricInverse j5FlatM) x a b m = 0 := by
  have hmf : ∀ i p q, metricFirst j5FlatM x i p q = 0 := fun i p q =>
    j5_flat_coordPartial_const (FixedTangent.metric p q) x i
  simp [connection, lowerConnection, hmf, Matrix.mulVec, dotProduct]

private theorem j5_flat_christoffelAction (x v μ : Point) :
    christoffelAction j5FlatM x v μ = 0 := by
  funext m
  simp [christoffelAction, j5_flat_connection]

private theorem j5_flat_normalSchouten (x : Point) (a b : Index) :
    normalSchouten j5FlatM x a b = 0 := by
  have hrc : ∀ p q r s, raisedCurvature j5FlatM (ordinaryMetricInverse j5FlatM) x p q r s = 0 := by
    intro p q r s
    simp [raisedCurvature, j5_flat_coordPartial_const, j5_flat_connection]
  have hcurv : ∀ p q r s, curvature j5FlatM (ordinaryMetricInverse j5FlatM) x p q r s = 0 := by
    intro p q r s; simp [curvature, hrc]
  have hric : ∀ p q, WaveMetricGeometry.ricci j5FlatM (ordinaryMetricInverse j5FlatM) x p q = 0 := by
    intro p q; simp [WaveMetricGeometry.ricci, hcurv]
  have hscal : WaveMetricGeometry.scalarCurvature j5FlatM (ordinaryMetricInverse j5FlatM) x = 0 := by
    simp [WaveMetricGeometry.scalarCurvature, hric]
  simp [normalSchouten, WaveMetricGeometry.schouten, hric, hscal]

private theorem j5_flat_normalSchoutenSharp (x : Point) :
    normalSchoutenSharp j5FlatM x = 0 := by
  ext a b
  simp [normalSchoutenSharp, Matrix.mul_apply, j5_flat_normalSchouten]

private theorem j5_flat_normalSchoutenTrace (x : Point) :
    normalSchoutenTrace j5FlatM x = 0 := by
  simp [normalSchoutenTrace, j5_flat_normalSchoutenSharp]

private theorem j5_metricPair_symm (u v : Point) :
    metricPair FixedTangent.metric u v = metricPair FixedTangent.metric v u := by
  simp only [metricPair, Matrix.mulVec, dotProduct, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [FixedTangent.metric_symmetric a b]; ring

private theorem j5_metricPair_eta_sharp (v : Point) (b : MPt →L[ℂ] ℂ) :
    metricPair FixedTangent.metric v (j5FlatSharp b) = b v := by
  unfold metricPair j5FlatSharp
  rw [FixedTangent.metricInverse_eq_metric, Matrix.mulVec_mulVec, FixedTangent.metric_mul_self,
    Matrix.one_mulVec, dotProduct]
  rw [clm_apply_coordinate_sum b v]
  refine Finset.sum_congr rfl fun a _ => mul_comm _ _

private theorem j5_hasFDerivAt_flatQuad (x : MPt) :
    HasFDerivAt j5FlatQuad
      (∑ i : Index, ∑ j : Index,
        (2 * FixedTangent.metric i j * x j) •
          ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Index => ℂ) i) x := by
  have hq : j5FlatQuad = fun y : MPt => ∑ i : Index, ∑ j : Index,
      FixedTangent.metric i j * y i * y j := by
    funext y
    simp only [j5FlatQuad, metricPair, Matrix.mulVec, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [hq]
  have h1 := HasFDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) =>
    HasFDerivAt.fun_sum fun j (_ : j ∈ Finset.univ) =>
      ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Index => ℂ) i).hasFDerivAt.const_mul
        (FixedTangent.metric i j)).fun_mul
        (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Index => ℂ) j).hasFDerivAt (x := x)
  have hder : (∑ i : Index, ∑ j : Index,
        (2 * FixedTangent.metric i j * x j) •
          ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Index => ℂ) i) =
      ∑ i : Index, ∑ j : Index,
        ((FixedTangent.metric i j * x i) •
            ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Index => ℂ) j +
          x j • (FixedTangent.metric i j •
            ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Index => ℂ) i)) := by
    ext v
    simp only [sum_apply, smul_apply, add_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
    have hswap : (∑ i : Index, ∑ j : Index, FixedTangent.metric i j * x i * v j) =
        ∑ i : Index, ∑ j : Index, FixedTangent.metric i j * x j * v i := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
        rw [FixedTangent.metric_symmetric j i]
    calc ∑ i : Index, ∑ j : Index, 2 * FixedTangent.metric i j * x j * v i
        = (∑ i : Index, ∑ j : Index, FixedTangent.metric i j * x j * v i) +
          (∑ i : Index, ∑ j : Index, FixedTangent.metric i j * x i * v j) := by
            rw [hswap, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun i _ => by
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun j _ => by ring
      _ = ∑ i : Index, ∑ j : Index,
            (FixedTangent.metric i j * x i * v j + x j * (FixedTangent.metric i j * v i)) := by
            rw [add_comm, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun i _ => by
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun j _ => by ring
  rw [hder]
  exact h1

private theorem j5_analyticAt_flatQuad (x : MPt) : AnalyticAt ℂ j5FlatQuad x := by
  have hq : j5FlatQuad = fun y : MPt => ∑ i : Index, ∑ j : Index,
      FixedTangent.metric i j * y i * y j := by
    funext y
    simp only [j5FlatQuad, metricPair, Matrix.mulVec, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [hq]
  exact Finset.analyticAt_fun_sum Finset.univ fun i _ =>
    Finset.analyticAt_fun_sum Finset.univ fun j _ =>
      (analyticAt_const.fun_mul
        ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Index => ℂ) i).analyticAt x)).fun_mul
        ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Index => ℂ) j).analyticAt x)

private theorem j5_analyticAt_flatScaleMode (a : ℂ) (b : MPt →L[ℂ] ℂ) (γ : ℂ) (x : MPt) :
    AnalyticAt ℂ (j5FlatScaleMode a b γ) x :=
  (analyticAt_const.fun_add (b.analyticAt x)).fun_add
    (analyticAt_const.fun_mul (j5_analyticAt_flatQuad x))

private theorem j5_analyticAt_flatQuad_snd (ε : ℂ) (x : MPt) :
    AnalyticAt ℂ (fun p : ℂ × MPt => j5FlatQuad p.2) (ε, x) := by
  have hq : (fun p : ℂ × MPt => j5FlatQuad p.2) = fun p : ℂ × MPt =>
      ∑ i : Index, ∑ j : Index, FixedTangent.metric i j * p.2 i * p.2 j := by
    funext p
    simp only [j5FlatQuad, metricPair, Matrix.mulVec, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [hq]
  refine Finset.analyticAt_fun_sum _ fun i _ => Finset.analyticAt_fun_sum _ fun j _ => ?_
  have hcoord : ∀ k : Index, AnalyticAt ℂ (fun p : ℂ × MPt => p.2 k) (ε, x) := fun k =>
    ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Index => ℂ) k).comp
      (ContinuousLinearMap.snd ℂ ℂ MPt)).analyticAt (ε, x)
  exact (analyticAt_const.fun_mul (hcoord i)).fun_mul (hcoord j)

private theorem j5_analyticAt_flatScaleMode_snd (a : ℂ) (b : MPt →L[ℂ] ℂ) (γ : ℂ)
    (ε : ℂ) (x : MPt) :
    AnalyticAt ℂ (fun p : ℂ × MPt => j5FlatScaleMode a b γ p.2) (ε, x) :=
  (analyticAt_const.fun_add ((b.comp (ContinuousLinearMap.snd ℂ ℂ MPt)).analyticAt (ε, x))).fun_add
    (analyticAt_const.fun_mul (j5_analyticAt_flatQuad_snd ε x))

private theorem j5_fderiv_flatQuad (x v : MPt) :
    fderiv ℂ j5FlatQuad x v = 2 * metricPair FixedTangent.metric x v := by
  rw [(j5_hasFDerivAt_flatQuad x).fderiv]
  simp only [sum_apply, smul_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul, metricPair, Matrix.mulVec, dotProduct,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  rw [FixedTangent.metric_symmetric i j]; ring

private theorem j5_fderiv_flatScaleMode (a : ℂ) (b : MPt →L[ℂ] ℂ) (γ : ℂ) (x v : MPt) :
    fderiv ℂ (j5FlatScaleMode a b γ) x v =
      b v + 2 * γ * metricPair FixedTangent.metric x v := by
  have hd : HasFDerivAt (j5FlatScaleMode a b γ)
      (b + γ • (fderiv ℂ j5FlatQuad x)) x := by
    have hq := (j5_hasFDerivAt_flatQuad x)
    rw [← hq.fderiv] at hq
    have h1 := ((hasFDerivAt_const (𝕜 := ℂ) a x).fun_add b.hasFDerivAt).fun_add (hq.const_mul γ)
    rw [zero_add] at h1
    exact h1
  rw [hd.fderiv]
  simp [j5_fderiv_flatQuad]
  ring

private theorem j5_grad_flatQuad (x : MPt) :
    normalGradient j5FlatM j5FlatQuad x = (2 : ℂ) • x := by
  unfold normalGradient
  change FixedTangent.metric⁻¹.mulVec (fun i => fderiv ℂ j5FlatQuad x (Pi.single i 1)) = _
  rw [j5_metric_inv]
  have hf : (fun i => fderiv ℂ j5FlatQuad x (Pi.single i 1)) =
      (2 : ℂ) • FixedTangent.metric.mulVec x := by
    funext i
    rw [j5_fderiv_flatQuad]
    simp only [Pi.smul_apply, smul_eq_mul, metricPair, Matrix.mulVec, dotProduct]
    have h1 : (∑ j : Index, x j * ∑ k : Index, FixedTangent.metric j k * (Pi.single i (1 : ℂ) : MPt) k) =
        ∑ j : Index, FixedTangent.metric i j * x j := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_eq_single i]
      · simp [FixedTangent.metric_symmetric j i, mul_comm]
      · intro k _ hki; simp [Pi.single_eq_of_ne hki]
      · intro hm; exact absurd (Finset.mem_univ i) hm
    rw [h1]
  rw [hf, Matrix.mulVec_smul, Matrix.mulVec_mulVec, FixedTangent.metric_mul_self, Matrix.one_mulVec]

private theorem j5_grad_flatScaleMode (a : ℂ) (b : MPt →L[ℂ] ℂ) (γ : ℂ) (x : MPt) :
    normalGradient j5FlatM (j5FlatScaleMode a b γ) x = j5FlatSharp b + (2 * γ) • x := by
  unfold normalGradient j5FlatSharp
  change FixedTangent.metric⁻¹.mulVec
      (fun i => fderiv ℂ (j5FlatScaleMode a b γ) x (Pi.single i 1)) = _
  rw [j5_metric_inv, FixedTangent.metricInverse_eq_metric]
  have hf : (fun i => fderiv ℂ (j5FlatScaleMode a b γ) x (Pi.single i 1)) =
      (fun i => b (Pi.single i 1)) + γ • (fun i => fderiv ℂ j5FlatQuad x (Pi.single i 1)) := by
    funext i
    simp [j5_fderiv_flatScaleMode, j5_fderiv_flatQuad]; ring
  rw [hf, Matrix.mulVec_add, Matrix.mulVec_smul]
  have hq := j5_grad_flatQuad x
  unfold normalGradient at hq
  change FixedTangent.metric⁻¹.mulVec (fun i => fderiv ℂ j5FlatQuad x (Pi.single i 1)) = (2 : ℂ) • x at hq
  rw [j5_metric_inv] at hq
  rw [hq, smul_smul]; ring_nf

private theorem j5_laplacian_flatQuad (x : MPt) :
    normalLaplacian j5FlatM j5FlatQuad x = 8 := by
  unfold normalLaplacian normalCovariantDerivative
  have hgr : normalGradient j5FlatM j5FlatQuad = fun y : MPt => (2 : ℂ) • y :=
    funext j5_grad_flatQuad
  have hfd : fderiv ℂ (fun y : MPt => (2 : ℂ) • y) x =
      (2 : ℂ) • ContinuousLinearMap.id ℂ MPt :=
    ((hasFDerivAt_id (𝕜 := ℂ) x).const_smul (2 : ℂ)).fderiv
  simp_rw [hgr, j5_flat_christoffelAction, add_zero, hfd]
  simp only [smul_apply, ContinuousLinearMap.id_apply, Pi.smul_apply,
    Pi.single_eq_same, smul_eq_mul, mul_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  change (Fintype.card (Fin 2 × Fin 2) : ℂ) * 2 = 8
  rw [Fintype.card_prod, Fintype.card_fin]
  norm_num

private theorem j5_laplacian_flatScaleMode (a : ℂ) (b : MPt →L[ℂ] ℂ) (γ : ℂ) (x : MPt) :
    normalLaplacian j5FlatM (j5FlatScaleMode a b γ) x = 8 * γ := by
  unfold normalLaplacian normalCovariantDerivative
  have hgr : normalGradient j5FlatM (j5FlatScaleMode a b γ) =
      fun y : MPt => j5FlatSharp b + (2 * γ) • y :=
    funext (j5_grad_flatScaleMode a b γ)
  have hfd : fderiv ℂ (fun y : MPt => j5FlatSharp b + (2 * γ) • y) x =
      (2 * γ) • ContinuousLinearMap.id ℂ MPt := by
    have h := (hasFDerivAt_const (𝕜 := ℂ) (j5FlatSharp b) x).fun_add
      ((hasFDerivAt_id (𝕜 := ℂ) x).const_smul (2 * γ))
    simpa using h.fderiv
  simp_rw [hgr, j5_flat_christoffelAction, add_zero, hfd]
  simp only [smul_apply, ContinuousLinearMap.id_apply, Pi.smul_apply,
    Pi.single_eq_same, smul_eq_mul, mul_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  change (Fintype.card (Fin 2 × Fin 2) : ℂ) * (2 * γ) = 8 * γ
  rw [Fintype.card_prod, Fintype.card_fin]
  norm_num; ring

private theorem j5_prolongation_flatScaleMode (a : ℂ) (b : MPt →L[ℂ] ℂ) (γ : ℂ) (x : MPt) :
    normalProlongationI j5FlatM (j5FlatScaleMode a b γ) x =
      trVec (j5FlatScaleMode a b γ x) (j5FlatSharp b + (2 * γ) • x) (-2 * γ) := by
  unfold normalProlongationI normalProlongationRho
  rw [j5_grad_flatScaleMode, j5_laplacian_flatScaleMode, j5_flat_normalSchoutenTrace]
  congr 1; ring

private theorem j5_defect_flatScaleMode (a : ℂ) (b : MPt →L[ℂ] ℂ) (γ : ℂ) (x v : MPt) :
    j1NormalTractorDefect j5FlatM (j5FlatScaleMode a b γ) x v = 0 := by
  unfold j1NormalTractorDefect normalTractorD
  have hI : normalProlongationI j5FlatM (j5FlatScaleMode a b γ) =
      fun y => trVec (j5FlatScaleMode a b γ y) (j5FlatSharp b + (2 * γ) • y) (-2 * γ) :=
    funext (j5_prolongation_flatScaleMode a b γ)
  have htrMu : ∀ (σ : ℂ) (μ : Point) (ρ : ℂ), trMu (trVec σ μ ρ) = μ := fun σ μ ρ => by
    funext ⟨i, j⟩; fin_cases i <;> fin_cases j <;> rfl
  rw [hI]
  simp only [trVec, htrMu]
  have h0 : fderiv ℂ (fun y => j5FlatScaleMode a b γ y) x v -
      metricPair FixedTangent.metric v (j5FlatSharp b + (2 * γ) • x) = 0 := by
    rw [j5_fderiv_flatScaleMode]
    have hadd : metricPair FixedTangent.metric v (j5FlatSharp b + (2 * γ) • x) =
        metricPair FixedTangent.metric v (j5FlatSharp b) +
          (2 * γ) * metricPair FixedTangent.metric v x := by
      simp [metricPair, Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add, dotProduct_smul,
        smul_eq_mul]
    rw [hadd, j5_metricPair_eta_sharp, j5_metricPair_symm v x]; ring
  have hmu : normalCovariantDerivative j5FlatM (fun y => j5FlatSharp b + (2 * γ) • y) x v +
      j5FlatScaleMode a b γ x • (normalSchoutenSharp j5FlatM x).mulVec v + (-2 * γ) • v = 0 := by
    unfold normalCovariantDerivative
    have hfd : fderiv ℂ (fun y : MPt => j5FlatSharp b + (2 * γ) • y) x =
        (2 * γ) • ContinuousLinearMap.id ℂ MPt := by
      have h := (hasFDerivAt_const (𝕜 := ℂ) (j5FlatSharp b) x).fun_add
        ((hasFDerivAt_id (𝕜 := ℂ) x).const_smul (2 * γ))
      simpa using h.fderiv
    rw [hfd, j5_flat_christoffelAction, j5_flat_normalSchoutenSharp]
    funext i
    simp
  have h5 : fderiv ℂ (fun _ : MPt => -2 * γ) x v -
      metricPair (normalSchouten j5FlatM x) v (j5FlatSharp b + (2 * γ) • x) = 0 := by
    have hP0 : normalSchouten j5FlatM x = 0 := by ext i j; exact j5_flat_normalSchouten x i j
    rw [(hasFDerivAt_const (𝕜 := ℂ) (-2 * γ) x).fderiv, hP0]
    simp [metricPair]
  funext l
  fin_cases l <;> simp only [trVec]
  · exact h0
  · exact congrFun hmu (0, 0)
  · exact congrFun hmu (0, 1)
  · exact congrFun hmu (1, 0)
  · exact congrFun hmu (1, 1)
  · exact h5

private theorem j5_flatHess0_iff_p93 (f : MPt → ℂ) (x : MPt) (hf : AnalyticAt ℂ f x) (a b : Index) :
    j5FlatHess0 f x a b = 0 ↔
      p93SpaceD a (p93SpaceD b f) x = (1 / 4 : ℂ) * p93SpaceLap f x * FixedTangent.metric a b := by
  have hpd1 : ∀ y, AnalyticAt ℂ f y → ∀ c, coordPartial c f y = p93SpaceD c f y := fun y hy c =>
    coordPartial_eq_fderiv f y hy.differentiableAt c
  have hpd2 : ∀ p q, coordPartial p (coordPartial q f) x = p93SpaceD p (p93SpaceD q f) x := by
    intro p q
    have hev : coordPartial q f =ᶠ[𝓝 x] p93SpaceD q f :=
      hf.eventually_analyticAt.mono fun y hy => hpd1 y hy q
    rw [coordPartial_congr hev p]
    have hqA : AnalyticAt ℂ (p93SpaceD q f) x :=
      (analytic_coordPartial_at f x hf q).congr hev
    exact coordPartial_eq_fderiv (p93SpaceD q f) x hqA.differentiableAt p
  have hlap : normalLaplacian j5FlatM f x = p93SpaceLap f x := by
    unfold normalLaplacian normalCovariantDerivative p93SpaceLap
    have hgr_eq : ∀ y, normalGradient j5FlatM f y =
        FixedTangent.metricInverse.mulVec (fun c => p93SpaceD c f y) := fun y => by
      unfold normalGradient p93SpaceD
      change FixedTangent.metric⁻¹.mulVec _ = _
      rw [j5_metric_inv, FixedTangent.metricInverse_eq_metric]
    simp_rw [j5_flat_christoffelAction, add_zero]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hgr_ev : (fun y => normalGradient j5FlatM f y i) =ᶠ[𝓝 x]
        fun y => ∑ c : Index, FixedTangent.metricInverse i c * p93SpaceD c f y :=
      Filter.Eventually.of_forall fun y => by
        dsimp only; rw [hgr_eq y]; rfl
    have hqA : ∀ c, AnalyticAt ℂ (p93SpaceD c f) x := fun c =>
      (analytic_coordPartial_at f x hf c).congr
        (hf.eventually_analyticAt.mono fun y hy => hpd1 y hy c)
    have hgr_diff : DifferentiableAt ℂ (normalGradient j5FlatM f) x := by
      refine differentiableAt_pi.2 fun k => ?_
      have hev : (fun y => normalGradient j5FlatM f y k) =ᶠ[𝓝 x]
          fun y => ∑ c : Index, FixedTangent.metricInverse k c * p93SpaceD c f y :=
        Filter.Eventually.of_forall fun y => by dsimp only; rw [hgr_eq y]; rfl
      exact (Finset.analyticAt_fun_sum Finset.univ fun c _ =>
        analyticAt_const.fun_mul (hqA c)).differentiableAt.congr_of_eventuallyEq hev
    rw [← coordPartial_component (normalGradient j5FlatM f) x hgr_diff i i,
      coordPartial_congr hgr_ev i,
      coordPartial_finset_sum Finset.univ _ x
        (fun c _ => (analyticAt_const.fun_mul (hqA c)).differentiableAt) i]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [coordPartial_mul (fun _ => FixedTangent.metricInverse i c) (p93SpaceD c f) x
        (differentiableAt_const _) (hqA c).differentiableAt i,
      j5_flat_coordPartial_const, zero_mul, zero_add,
      coordPartial_eq_fderiv (p93SpaceD c f) x (hqA c).differentiableAt i]
    rfl
  unfold j5FlatHess0 normalTraceFreeHessianSchouten normalHessian
  simp_rw [j5_flat_connection, zero_mul, Finset.sum_const_zero, sub_zero,
    j5_flat_normalSchouten, zero_mul, add_zero, j5_flat_normalSchoutenTrace, hlap, hpd2]
  constructor <;> intro h <;> linear_combination h

private theorem j5_p93Model_eq_flatScaleMode (A : ℂ) (B : Index → ℂ) (C : ℂ) :
    p93OpticalModel A B C =
      j5FlatScaleMode A
        (∑ i : Index, B i • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Index => ℂ) i) C := by
  funext x
  simp only [p93OpticalModel, j5FlatScaleMode, j5FlatQuad, metricPair, Matrix.mulVec, dotProduct,
    sum_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

private theorem j5_flatScaleMode_zero (a : ℂ) (b : MPt →L[ℂ] ℂ) (γ : ℂ) :
    j5FlatScaleMode a b γ 0 = a := by
  simp [j5FlatScaleMode, j5FlatQuad, metricPair]

private theorem j5_fderiv_flatScaleMode_zero (a : ℂ) (b : MPt →L[ℂ] ℂ) (γ : ℂ) :
    fderiv ℂ (j5FlatScaleMode a b γ) 0 = b := by
  ext v
  simp [j5_fderiv_flatScaleMode, metricPair]

private theorem j5_lambda_flatScaleMode (a : ℂ) (b : MPt →L[ℂ] ℂ) (γ t : ℂ) :
    normalProlongationLambda j5FlatM (fun x => 1 + t * j5FlatScaleMode a b γ x) 0 =
      12 * γ * t +
        t ^ 2 * (12 * a * γ - 3 * metricPair FixedTangent.metric (j5FlatSharp b) (j5FlatSharp b)) := by
  have hfun : (fun x => 1 + t * j5FlatScaleMode a b γ x) =
      j5FlatScaleMode (1 + t * a) (t • b) (t * γ) := by
    funext x; simp [j5FlatScaleMode]; ring
  rw [hfun]
  unfold normalProlongationLambda normalProlongationRho
  rw [j5_flatScaleMode_zero, j5_grad_flatScaleMode, j5_laplacian_flatScaleMode,
    j5_flat_normalSchoutenTrace]
  have hsh : j5FlatSharp (t • b) = t • j5FlatSharp b := by
    funext i
    simp [j5FlatSharp, Matrix.mulVec, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by ring
  rw [smul_zero, add_zero, hsh]
  have hmp : metricPair FixedTangent.metric (t • j5FlatSharp b) (t • j5FlatSharp b) =
      t ^ 2 * metricPair FixedTangent.metric (j5FlatSharp b) (j5FlatSharp b) := by
    simp [metricPair, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]
    ring
  rw [hmp]
  ring

private theorem j5_deriv_lambda_flatScaleMode (a : ℂ) (b : MPt →L[ℂ] ℂ) (γ : ℂ) :
    deriv (fun t : ℂ =>
      normalProlongationLambda j5FlatM (fun x => 1 + t * j5FlatScaleMode a b γ x) 0) 0 = 12 * γ := by
  simp_rw [j5_lambda_flatScaleMode]
  set C : ℂ := 12 * a * γ - 3 * metricPair FixedTangent.metric (j5FlatSharp b) (j5FlatSharp b)
  have hd : HasDerivAt (fun t : ℂ => 12 * γ * t + t ^ 2 * C) (12 * γ) 0 := by
    have h1 := (hasDerivAt_id (0 : ℂ)).const_mul (12 * γ)
    have h2 := ((hasDerivAt_pow 2 (0 : ℂ)).mul_const C)
    simpa using h1.fun_add h2
  exact hd.deriv

private theorem j5_flatHess0_congr {f g : MPt → ℂ} {x : MPt}
    (h : f =ᶠ[𝓝 x] g) (a b : Index) :
    j5FlatHess0 f x a b = j5FlatHess0 g x a b := by
  have hcb : coordPartial b f =ᶠ[𝓝 x] coordPartial b g :=
    (eventually_eventually_nhds.2 h).mono fun y hy => coordPartial_congr hy b
  have h2 : coordPartial a (coordPartial b f) x = coordPartial a (coordPartial b g) x :=
    coordPartial_congr hcb a
  have hgr : normalGradient j5FlatM f =ᶠ[𝓝 x] normalGradient j5FlatM g :=
    (eventually_eventually_nhds.2 h).mono fun y hy => by
      unfold normalGradient
      rw [Filter.EventuallyEq.fderiv_eq hy]
  have hlap : normalLaplacian j5FlatM f x = normalLaplacian j5FlatM g x := by
    unfold normalLaplacian normalCovariantDerivative
    simp_rw [j5_flat_christoffelAction, add_zero, hgr.fderiv_eq]
  unfold j5FlatHess0 normalTraceFreeHessianSchouten normalHessian
  simp_rw [j5_flat_connection, zero_mul, Finset.sum_const_zero, sub_zero,
    j5_flat_normalSchouten, zero_mul, add_zero, j5_flat_normalSchoutenTrace, zero_mul, add_zero]
  rw [h2, hlap]

private theorem j5_flatHess0_flatScaleMode (a : ℂ) (b : MPt →L[ℂ] ℂ) (γ : ℂ)
    (x : MPt) (a₁ b₁ : Index) :
    j5FlatHess0 (j5FlatScaleMode a b γ) x a₁ b₁ = 0 := by
  have h1 : coordPartial b₁ (j5FlatScaleMode a b γ) =
      fun y : MPt => b (Pi.single b₁ 1) +
        (2 * γ) * ∑ j : Index, FixedTangent.metric j b₁ * y j := by
    funext y
    rw [coordPartial_eq_fderiv _ y (j5_analyticAt_flatScaleMode a b γ y).differentiableAt b₁,
      j5_fderiv_flatScaleMode]
    congr 1
    simp only [metricPair, Matrix.mulVec, dotProduct]
    have hm : (∑ j : Index, y j * ∑ k : Index, FixedTangent.metric j k * (Pi.single b₁ (1 : ℂ) : MPt) k) =
        ∑ j : Index, FixedTangent.metric j b₁ * y j := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_eq_single b₁]
      · simp [mul_comm]
      · intro k _ hkb; simp [Pi.single_eq_of_ne hkb]
      · intro hm; exact absurd (Finset.mem_univ b₁) hm
    rw [hm]
  have hlin : HasFDerivAt
      (fun y : MPt => b (Pi.single b₁ 1) + (2 * γ) * ∑ j : Index, FixedTangent.metric j b₁ * y j)
      ((2 * γ) • ∑ j : Index, FixedTangent.metric j b₁ •
        ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Index => ℂ) j) x := by
    have hs : HasFDerivAt (fun y : MPt => ∑ j : Index, FixedTangent.metric j b₁ * y j)
        (∑ j : Index, FixedTangent.metric j b₁ •
          ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Index => ℂ) j) x := by
      have h0 := HasFDerivAt.fun_sum fun j (_ : j ∈ Finset.univ) =>
        (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Index => ℂ) j).hasFDerivAt.const_mul
          (FixedTangent.metric j b₁) (x := x)
      simpa [smul_eq_mul] using h0
    have h2 := (hasFDerivAt_const (𝕜 := ℂ) (b (Pi.single b₁ 1)) x).fun_add (hs.const_mul (2 * γ))
    simpa using h2
  have h2 : coordPartial a₁ (coordPartial b₁ (j5FlatScaleMode a b γ)) x =
      2 * γ * FixedTangent.metric a₁ b₁ := by
    rw [h1, coordPartial_eq_fderiv _ x hlin.differentiableAt a₁, hlin.fderiv]
    simp only [smul_apply, sum_apply,
      ContinuousLinearMap.proj_apply, smul_eq_mul]
    rw [Finset.sum_eq_single a₁]
    · simp
    · intro j _ hja; simp [Pi.single_eq_of_ne hja]
    · intro hm; exact absurd (Finset.mem_univ a₁) hm
  unfold j5FlatHess0 normalTraceFreeHessianSchouten normalHessian
  simp_rw [j5_flat_connection, zero_mul, Finset.sum_const_zero, sub_zero,
    j5_flat_normalSchouten, zero_mul, add_zero, j5_flat_normalSchoutenTrace]
  rw [h2, j5_laplacian_flatScaleMode]
  ring

private theorem j5_analyticAt_iteratedDeriv {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) :
    ∀ n : ℕ, AnalyticAt ℂ (iteratedDeriv n f) 0
  | 0 => by simpa [iteratedDeriv_zero] using hf
  | n + 1 => by simpa [iteratedDeriv_succ] using (j5_analyticAt_iteratedDeriv hf n).deriv

private theorem j5_iteratedDeriv_add {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) :
    ∀ n : ℕ, iteratedDeriv n (fun z => f z + g z) =ᶠ[𝓝 (0 : ℂ)]
      fun z => iteratedDeriv n f z + iteratedDeriv n g z
  | 0 => Filter.Eventually.of_forall fun _ => by simp [iteratedDeriv_zero]
  | n + 1 => by
      have ih := j5_iteratedDeriv_add hf hg n
      have hfn := j5_analyticAt_iteratedDeriv hf n
      have hgn := j5_analyticAt_iteratedDeriv hg n
      filter_upwards [eventually_eventually_nhds.2 ih,
        hfn.eventually_analyticAt, hgn.eventually_analyticAt] with z hz hfz hgz
      rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_succ,
        Filter.EventuallyEq.deriv_eq hz]
      exact deriv_fun_add hfz.differentiableAt hgz.differentiableAt

private theorem j5_iteratedDeriv_const_mul (c : ℂ) {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) :
    ∀ n : ℕ, iteratedDeriv n (fun z => c * f z) =ᶠ[𝓝 (0 : ℂ)]
      fun z => c * iteratedDeriv n f z
  | 0 => Filter.Eventually.of_forall fun _ => by simp [iteratedDeriv_zero]
  | n + 1 => by
      have ih := j5_iteratedDeriv_const_mul c hf n
      have hfn := j5_analyticAt_iteratedDeriv hf n
      filter_upwards [eventually_eventually_nhds.2 ih, hfn.eventually_analyticAt] with z hz hfz
      rw [iteratedDeriv_succ, iteratedDeriv_succ, Filter.EventuallyEq.deriv_eq hz]
      exact deriv_const_mul c hfz.differentiableAt

private theorem j5_ampTaylorCoeff_congr {f g : ℂ → ℂ} (h : f =ᶠ[𝓝 (0 : ℂ)] g) (k : ℕ) :
    ampTaylorCoeff f k = ampTaylorCoeff g k := by
  simp only [ampTaylorCoeff]
  rw [h.iteratedDeriv_eq]

private theorem j5_ampTaylorCoeff_add {f g : ℂ → ℂ}
    (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) (k : ℕ) :
    ampTaylorCoeff (fun ε => f ε + g ε) k = ampTaylorCoeff f k + ampTaylorCoeff g k := by
  simp only [ampTaylorCoeff, smul_eq_mul]
  rw [(j5_iteratedDeriv_add hf hg k).self_of_nhds, mul_add]

private theorem j5_ampTaylorCoeff_const_mul (c : ℂ) {f : ℂ → ℂ}
    (hf : AnalyticAt ℂ f 0) (k : ℕ) :
    ampTaylorCoeff (fun ε => c * f ε) k = c * ampTaylorCoeff f k := by
  simp only [ampTaylorCoeff, smul_eq_mul]
  rw [(j5_iteratedDeriv_const_mul c hf k).self_of_nhds]
  ring

private theorem j5_ampTaylorCoeff_sub {f g : ℂ → ℂ}
    (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) (k : ℕ) :
    ampTaylorCoeff (fun ε => f ε - g ε) k = ampTaylorCoeff f k - ampTaylorCoeff g k := by
  have h1 : (fun ε => f ε - g ε) = fun ε => f ε + (-1 : ℂ) * g ε := funext fun ε => by ring
  rw [h1, j5_ampTaylorCoeff_add hf (analyticAt_const.fun_mul hg) k,
    j5_ampTaylorCoeff_const_mul (-1 : ℂ) hg k]
  ring

private theorem j5_ampTaylorCoeff_sum {ι : Type} (s : Finset ι) (F : ι → ℂ → ℂ)
    (hF : ∀ i ∈ s, AnalyticAt ℂ (F i) 0) (k : ℕ) :
    ampTaylorCoeff (fun ε => ∑ i ∈ s, F i ε) k = ∑ i ∈ s, ampTaylorCoeff (F i) k := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty, ampTaylorCoeff, smul_eq_mul]
      have h0 : iteratedDeriv k (fun _ : ℂ => (0 : ℂ)) 0 = 0 := by
        cases k with
        | zero => simp
        | succ m =>
            have hconst : iteratedDeriv m (fun _ : ℂ => (0 : ℂ)) = fun _ => 0 := by
              clear hF
              induction m with
              | zero => rfl
              | succ r ihr => funext z; rw [iteratedDeriv_succ, ihr]; exact deriv_const z 0
            rw [iteratedDeriv_succ, hconst]; exact deriv_const 0 0
      rw [h0, mul_zero]
  | @insert a t ha ih =>
      have hFa : AnalyticAt ℂ (F a) 0 := hF a (Finset.mem_insert_self a t)
      have hFt : ∀ i ∈ t, AnalyticAt ℂ (F i) 0 := fun i hi => hF i (Finset.mem_insert_of_mem hi)
      have hSum : AnalyticAt ℂ (fun ε => ∑ i ∈ t, F i ε) 0 :=
        Finset.analyticAt_fun_sum t fun i hi => hFt i hi
      simp_rw [Finset.sum_insert ha]
      rw [j5_ampTaylorCoeff_add hFa hSum k, ih hFt]

/-! ### Section 2: Voss-Weyl Ricci Symmetry, Joint Analyticity, and J.1 at `σ = 1` -/

private theorem j5_inv_symm {M : Matrix Index Index ℂ}
    (hsym : ∀ a b, M a b = M b a) (a b : Index) :
    M⁻¹ a b = M⁻¹ b a := by
  have hT : M.transpose = M := Matrix.ext fun i j => hsym j i
  have hinvT : (M⁻¹).transpose = M⁻¹ := by rw [Matrix.transpose_nonsing_inv, hT]
  exact congrArg (fun N : Matrix Index Index ℂ => N b a) hinvT

private theorem j5_mul_inv_entry {M : Matrix Index Index ℂ} (hdet : M.det ≠ 0) (a b : Index) :
    (∑ m : Index, M a m * M⁻¹ m b) = (1 : Matrix Index Index ℂ) a b :=
  congrArg (fun N : Matrix Index Index ℂ => N a b)
    (Matrix.mul_nonsing_inv M (isUnit_iff_ne_zero.2 hdet))

private theorem j5_inv_mul_entry {M : Matrix Index Index ℂ} (hdet : M.det ≠ 0) (a b : Index) :
    (∑ m : Index, M⁻¹ a m * M m b) = (1 : Matrix Index Index ℂ) a b :=
  congrArg (fun N : Matrix Index Index ℂ => N a b)
    (Matrix.nonsing_inv_mul M (isUnit_iff_ne_zero.2 hdet))

private theorem j5_coordPartial_const_mul (c : ℂ) {f : Point → ℂ} {x : Point}
    (hf : DifferentiableAt ℂ f x) (a : Index) :
    coordPartial a (fun y => c * f y) x = c * coordPartial a f x := by
  rw [coordPartial_mul (fun _ => c) f x (differentiableAt_const c) hf a,
    j5_flat_coordPartial_const, zero_mul, zero_add]

private theorem j5_coordPartial_matInv (g : MetricField) (x : Point)
    (hg : ∀ i j, AnalyticAt ℂ (fun y => g y i j) x) (hdet : (g x).det ≠ 0) (a i j : Index) :
    coordPartial a (fun y => (g y)⁻¹ i j) x =
      -∑ p : Index, ∑ q : Index, (g x)⁻¹ i p * metricFirst g x a p q * (g x)⁻¹ q j := by
  have hinvA : ∀ p q, AnalyticAt ℂ (fun y => (g y)⁻¹ p q) x :=
    fun p q => AnalyticMatrixInverse.analyticAt_inverse_component g hg hdet p q
  have hdet_ev : ∀ᶠ y in 𝓝 x, (g y).det ≠ 0 :=
    (AnalyticMatrixInverse.analyticAt_det g hg).continuousAt.eventually_ne hdet
  have hrow : ∀ p : Index,
      ∑ q : Index, (metricFirst g x a p q * (g x)⁻¹ q j +
        g x p q * coordPartial a (fun y => (g y)⁻¹ q j) x) = 0 := by
    intro p
    have hev : (fun y => ∑ q : Index, g y p q * (g y)⁻¹ q j) =ᶠ[𝓝 x]
        fun _ => (1 : Matrix Index Index ℂ) p j :=
      hdet_ev.mono fun y hy => j5_mul_inv_entry hy p j
    have h0 : coordPartial a (fun y => ∑ q : Index, g y p q * (g y)⁻¹ q j) x = 0 :=
      (coordPartial_congr hev a).trans (j5_flat_coordPartial_const _ x a)
    rw [coordPartial_finset_sum Finset.univ _ x
      (fun q _ => (hg p q).differentiableAt.fun_mul (hinvA q j).differentiableAt) a] at h0
    refine (Finset.sum_congr rfl fun q _ => ?_).symm.trans h0
    exact coordPartial_mul (fun y => g y p q) (fun y => (g y)⁻¹ q j) x
      (hg p q).differentiableAt (hinvA q j).differentiableAt a
  have hsum : ∑ p : Index, (g x)⁻¹ i p *
      (∑ q : Index, (metricFirst g x a p q * (g x)⁻¹ q j +
        g x p q * coordPartial a (fun y => (g y)⁻¹ q j) x)) = 0 := by
    simp_rw [hrow, mul_zero, Finset.sum_const_zero]
  have hsplit : ∑ p : Index, (g x)⁻¹ i p *
      (∑ q : Index, (metricFirst g x a p q * (g x)⁻¹ q j +
        g x p q * coordPartial a (fun y => (g y)⁻¹ q j) x)) =
      (∑ p : Index, ∑ q : Index, (g x)⁻¹ i p * metricFirst g x a p q * (g x)⁻¹ q j) +
      coordPartial a (fun y => (g y)⁻¹ i j) x := by
    have h1 : ∀ p : Index, (g x)⁻¹ i p *
        (∑ q : Index, (metricFirst g x a p q * (g x)⁻¹ q j +
          g x p q * coordPartial a (fun y => (g y)⁻¹ q j) x)) =
        (∑ q : Index, (g x)⁻¹ i p * metricFirst g x a p q * (g x)⁻¹ q j) +
        (∑ q : Index, ((g x)⁻¹ i p * g x p q) * coordPartial a (fun y => (g y)⁻¹ q j) x) := by
      intro p
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun q _ => by ring
    simp_rw [h1, Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul, j5_inv_mul_entry hdet, Matrix.one_apply]
    simp
  rw [hsplit] at hsum
  exact eq_neg_of_add_eq_zero_right hsum

private theorem j5_generationRicci_eq_trace_raisedCurvature (g : MetricField) (x : Point)
    (hdet : (g x).det ≠ 0) (b c : Index) :
    generationRicci g x b c =
      ∑ a : Index, raisedCurvature g (ordinaryMetricInverse g) x a b c a := by
  unfold generationRicci WaveMetricGeometry.ricci curvature
  calc ∑ a : Index, ∑ d : Index, ordinaryMetricInverse g x a d *
        ∑ m : Index, g x d m * raisedCurvature g (ordinaryMetricInverse g) x a b c m
      = ∑ a : Index, ∑ m : Index,
          (∑ d : Index, (g x)⁻¹ a d * g x d m) *
            raisedCurvature g (ordinaryMetricInverse g) x a b c m := by
        refine Finset.sum_congr rfl fun a _ => ?_
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun d _ => by
          change (g x)⁻¹ a d * (g x d m * raisedCurvature g (ordinaryMetricInverse g) x a b c m) = _
          ring
    _ = ∑ a : Index, raisedCurvature g (ordinaryMetricInverse g) x a b c a := by
        refine Finset.sum_congr rfl fun a _ => ?_
        simp_rw [j5_inv_mul_entry hdet, Matrix.one_apply, ite_mul, one_mul, zero_mul]
        simp

private theorem j5_generationRicci_symm (g : MetricField) (x : Point)
    (hg : ∀ i j, AnalyticAt ℂ (fun y => g y i j) x) (hdet : (g x).det ≠ 0)
    (hsym : ∀ᶠ y in 𝓝 x, ∀ i j, g y i j = g y j i) (b c : Index) :
    generationRicci g x b c = generationRicci g x c b := by
  rw [j5_generationRicci_eq_trace_raisedCurvature g x hdet b c,
    j5_generationRicci_eq_trace_raisedCurvature g x hdet c b]
  have hinvA : ∀ i j, AnalyticAt ℂ (fun y => (g y)⁻¹ i j) x :=
    fun i j => AnalyticMatrixInverse.analyticAt_inverse_component g hg hdet i j
  have hsym_ev : ∀ᶠ y in 𝓝 x, ∀ᶠ z in 𝓝 y, ∀ i j, g z i j = g z j i :=
    eventually_eventually_nhds.2 hsym
  have hconn_sym_ev : ∀ᶠ y in 𝓝 x, ∀ p q m,
      connection g (ordinaryMetricInverse g) y p q m =
        connection g (ordinaryMetricInverse g) y q p m :=
    hsym_ev.mono fun y hy p q m => connection_torsion_free g y hy p q m
  have hconn_sym : ∀ p q m,
      connection g (ordinaryMetricInverse g) x p q m =
        connection g (ordinaryMetricInverse g) x q p m :=
    hconn_sym_ev.self_of_nhds
  have htr_ev : ∀ d : Index, (fun y => ∑ a : Index, connection g (ordinaryMetricInverse g) y a d a) =ᶠ[𝓝 x]
      fun y => (1 / 2 : ℂ) * ∑ a : Index, ∑ n : Index, (g y)⁻¹ a n * metricFirst g y d a n := by
    intro d
    filter_upwards [hsym_ev] with y hy
    have hsy : ∀ i j, g y i j = g y j i := hy.self_of_nhds
    have hisy : ∀ i j, (g y)⁻¹ i j = (g y)⁻¹ j i := j5_inv_symm hsy
    have hmf : ∀ i p q, metricFirst g y i p q = metricFirst g y i q p := fun i p q =>
      coordPartial_congr (hy.mono fun z hz => hz p q) i
    have hzero : (∑ a : Index, ∑ n : Index, (g y)⁻¹ a n *
        (metricFirst g y a d n - metricFirst g y n a d)) = 0 := by
      have hswap : (∑ a : Index, ∑ n : Index, (g y)⁻¹ a n * metricFirst g y n a d) =
          ∑ a : Index, ∑ n : Index, (g y)⁻¹ a n * metricFirst g y a d n := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun a _ => ?_
        rw [hisy a n, hmf n a d]
      simp_rw [mul_sub, Finset.sum_sub_distrib, hswap, sub_self]
    have hexp : (∑ a : Index, connection g (ordinaryMetricInverse g) y a d a) =
        (1 / 2 : ℂ) * (∑ a : Index, ∑ n : Index, (g y)⁻¹ a n * metricFirst g y d a n) +
        (1 / 2 : ℂ) * (∑ a : Index, ∑ n : Index, (g y)⁻¹ a n *
          (metricFirst g y a d n - metricFirst g y n a d)) := by
      simp only [connection, Matrix.mulVec, dotProduct, lowerConnection, ordinaryMetricInverse]
      rw [← mul_add, ← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ => ?_
      change (g y)⁻¹ a n * ((metricFirst g y a d n + metricFirst g y d a n -
          metricFirst g y n a d) / 2) = _
      ring
    rw [hexp, hzero, mul_zero, add_zero]
  have hterm2_sym : (∑ a : Index, coordPartial b (fun y => connection g (ordinaryMetricInverse g) y a c a) x) =
      ∑ a : Index, coordPartial c (fun y => connection g (ordinaryMetricInverse g) y a b a) x := by
    have hcalc : ∀ p q : Index,
        (∑ a : Index, coordPartial p (fun y => connection g (ordinaryMetricInverse g) y a q a) x) =
        (1 / 2 : ℂ) * ((∑ a : Index, ∑ n : Index, (g x)⁻¹ a n *
            coordPartial p (coordPartial q (fun y => g y a n)) x) -
          (∑ a : Index, ∑ n : Index, ∑ r : Index, ∑ s : Index,
            (g x)⁻¹ a r * metricFirst g x p r s * (g x)⁻¹ s n * metricFirst g x q a n)) := by
      intro p q
      rw [← coordPartial_finset_sum Finset.univ _ x
        (fun a _ => (analyticAt_connection g x hg hdet a q a).differentiableAt) p]
      rw [coordPartial_congr (htr_ev q) p]
      have htermA : ∀ a n : Index, AnalyticAt ℂ (fun y => (g y)⁻¹ a n * metricFirst g y q a n) x :=
        fun a n => (hinvA a n).fun_mul (analytic_coordPartial_at (fun y => g y a n) x (hg a n) q)
      rw [j5_coordPartial_const_mul (1 / 2 : ℂ)
        (Finset.analyticAt_fun_sum Finset.univ fun a _ =>
          Finset.analyticAt_fun_sum Finset.univ fun n _ => htermA a n).differentiableAt p]
      congr 1
      rw [coordPartial_finset_sum Finset.univ _ x
        (fun a _ => (Finset.analyticAt_fun_sum Finset.univ fun n _ => htermA a n).differentiableAt) p]
      have hinner : ∀ a : Index,
          coordPartial p (fun y => ∑ n : Index, (g y)⁻¹ a n * metricFirst g y q a n) x =
          (∑ n : Index, (g x)⁻¹ a n * coordPartial p (coordPartial q (fun y => g y a n)) x) -
          (∑ n : Index, ∑ r : Index, ∑ s : Index,
            (g x)⁻¹ a r * metricFirst g x p r s * (g x)⁻¹ s n * metricFirst g x q a n) := by
        intro a
        rw [coordPartial_finset_sum Finset.univ _ x (fun n _ => (htermA a n).differentiableAt) p,
          ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun n _ => ?_
        rw [coordPartial_mul (fun y => (g y)⁻¹ a n) (fun y => metricFirst g y q a n) x
          (hinvA a n).differentiableAt
          (analytic_coordPartial_at (fun y => g y a n) x (hg a n) q).differentiableAt p,
          j5_coordPartial_matInv g x hg hdet p a n]
        have hsum_neg : -(∑ r : Index, ∑ s : Index, (g x)⁻¹ a r * metricFirst g x p r s * (g x)⁻¹ s n) *
              metricFirst g x q a n =
            -(∑ r : Index, ∑ s : Index,
              (g x)⁻¹ a r * metricFirst g x p r s * (g x)⁻¹ s n * metricFirst g x q a n) := by
          rw [neg_mul, Finset.sum_mul]
          congr 1
          refine Finset.sum_congr rfl fun r _ => by rw [Finset.sum_mul]
        rw [hsum_neg]
        change -(∑ r : Index, ∑ s : Index,
            (g x)⁻¹ a r * metricFirst g x p r s * (g x)⁻¹ s n * metricFirst g x q a n) +
          (g x)⁻¹ a n * coordPartial p (coordPartial q (fun y => g y a n)) x = _
        ring
      simp_rw [hinner, Finset.sum_sub_distrib]
    rw [hcalc b c, hcalc c b]
    congr 1
    have h1 : (∑ a : Index, ∑ n : Index, (g x)⁻¹ a n *
          coordPartial b (coordPartial c (fun y => g y a n)) x) =
        ∑ a : Index, ∑ n : Index, (g x)⁻¹ a n *
          coordPartial c (coordPartial b (fun y => g y a n)) x :=
      Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun n _ => by
        rw [coordPartial_commute (fun y => g y a n) x (hg a n) b c]
    have h2 : (∑ a : Index, ∑ n : Index, ∑ r : Index, ∑ s : Index,
          (g x)⁻¹ a r * metricFirst g x b r s * (g x)⁻¹ s n * metricFirst g x c a n) =
        ∑ a : Index, ∑ n : Index, ∑ r : Index, ∑ s : Index,
          (g x)⁻¹ a r * metricFirst g x c r s * (g x)⁻¹ s n * metricFirst g x b a n := by
      have hisx : ∀ i j, (g x)⁻¹ i j = (g x)⁻¹ j i := j5_inv_symm hsym.self_of_nhds
      calc _ = ∑ a : Index, ∑ r : Index, ∑ n : Index, ∑ s : Index,
              (g x)⁻¹ a r * metricFirst g x b r s * (g x)⁻¹ s n * metricFirst g x c a n :=
            Finset.sum_congr rfl fun a _ => Finset.sum_comm
        _ = ∑ r : Index, ∑ a : Index, ∑ n : Index, ∑ s : Index,
              (g x)⁻¹ a r * metricFirst g x b r s * (g x)⁻¹ s n * metricFirst g x c a n :=
            Finset.sum_comm
        _ = ∑ r : Index, ∑ a : Index, ∑ s : Index, ∑ n : Index,
              (g x)⁻¹ a r * metricFirst g x b r s * (g x)⁻¹ s n * metricFirst g x c a n :=
            Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun a _ => Finset.sum_comm
        _ = ∑ r : Index, ∑ s : Index, ∑ a : Index, ∑ n : Index,
              (g x)⁻¹ a r * metricFirst g x b r s * (g x)⁻¹ s n * metricFirst g x c a n :=
            Finset.sum_congr rfl fun r _ => Finset.sum_comm
        _ = ∑ r : Index, ∑ s : Index, ∑ a : Index, ∑ n : Index,
              (g x)⁻¹ r a * metricFirst g x c a n * (g x)⁻¹ n s * metricFirst g x b r s := by
            refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ =>
              Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun n _ => ?_
            rw [hisx a r, hisx s n]; ring
    rw [h1, h2]
  unfold raisedCurvature
  simp_rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have ht1 : (∑ a : Index, coordPartial a (fun y => connection g (ordinaryMetricInverse g) y b c a) x) =
      ∑ a : Index, coordPartial a (fun y => connection g (ordinaryMetricInverse g) y c b a) x :=
    Finset.sum_congr rfl fun a _ => coordPartial_congr (hconn_sym_ev.mono fun y hy => hy b c a) a
  have ht3 : (∑ a : Index, ∑ n : Index,
        connection g (ordinaryMetricInverse g) x a n a *
          connection g (ordinaryMetricInverse g) x b c n) =
      ∑ a : Index, ∑ n : Index,
        connection g (ordinaryMetricInverse g) x a n a *
          connection g (ordinaryMetricInverse g) x c b n :=
    Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun n _ => by rw [hconn_sym b c n]
  have ht4 : (∑ a : Index, ∑ n : Index,
        connection g (ordinaryMetricInverse g) x b n a *
          connection g (ordinaryMetricInverse g) x a c n) =
      ∑ a : Index, ∑ n : Index,
        connection g (ordinaryMetricInverse g) x c n a *
          connection g (ordinaryMetricInverse g) x a b n := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun a _ => ?_
    rw [hconn_sym a c n, hconn_sym b n a]; ring
  rw [ht1, hterm2_sym, ht3, ht4]

private theorem j5_normalSchouten_symm (g : MetricField) (x : Point)
    (hg : ∀ i j, AnalyticAt ℂ (fun y => g y i j) x) (hdet : (g x).det ≠ 0)
    (hsym : ∀ᶠ y in 𝓝 x, ∀ i j, g y i j = g y j i) (b c : Index) :
    normalSchouten g x b c = normalSchouten g x c b := by
  simp only [normalSchouten, Matrix.of_apply, WaveMetricGeometry.schouten]
  have hr : WaveMetricGeometry.ricci g (ordinaryMetricInverse g) x b c =
      WaveMetricGeometry.ricci g (ordinaryMetricInverse g) x c b :=
    j5_generationRicci_symm g x hg hdet hsym b c
  rw [hr, hsym.self_of_nhds b c]

private theorem j5_coordPartial_joint_eq_fderiv {F : ℂ × MPt → ℂ} {p : ℂ × MPt}
    (hF : AnalyticAt ℂ F p) (a : Index) :
    coordPartial a (fun y => F (p.1, y)) p.2 = fderiv ℂ F p ((0 : ℂ), Pi.single a (1 : ℂ)) := by
  have he : ∀ t : ℂ, p + t • ((0 : ℂ), Pi.single a (1 : ℂ)) = (p.1, shift p.2 a t) := by
    intro t
    refine Prod.ext (by simp) ?_
    funext j
    by_cases hj : j = a
    · subst hj; simp [shift]
    · simp [shift, hj]
  simpa only [he, coordPartial, DirectionalDerivatives.directional] using
    DirectionalDerivatives.line_deriv_eq_directional hF ((0 : ℂ), Pi.single a (1 : ℂ))

private theorem j5_analyticAt_joint_coordPartial {F : ℂ × MPt → ℂ} {p : ℂ × MPt}
    (hF : AnalyticAt ℂ F p) (a : Index) :
    AnalyticAt ℂ (fun q : ℂ × MPt => coordPartial a (fun y => F (q.1, y)) q.2) p := by
  have hdir : AnalyticAt ℂ
      (fun q : ℂ × MPt => fderiv ℂ F q ((0 : ℂ), Pi.single a (1 : ℂ))) p :=
    DirectionalDerivatives.analyticAt_directional hF ((0 : ℂ), Pi.single a (1 : ℂ))
  refine hdir.congr ?_
  filter_upwards [hF.eventually_analyticAt] with q hq
  exact (j5_coordPartial_joint_eq_fderiv hq a).symm

private theorem j5_analyticAt_joint_curv (g : ℂ → MetricField) (x : MPt)
    (hg : ∀ i j, AnalyticAt ℂ (fun p : ℂ × MPt => g p.1 p.2 i j) (0, x))
    (hdet : (g 0 x).det ≠ 0) :
    (∀ i j, AnalyticAt ℂ (fun p : ℂ × MPt => generationTraceFreeSchouten (g p.1) p.2 i j) (0, x)) ∧
    AnalyticAt ℂ (fun p : ℂ × MPt => generationEinsteinTrace (g p.1) p.2) (0, x) := by
  have hinv : ∀ i j, AnalyticAt ℂ (fun p : ℂ × MPt => (g p.1 p.2)⁻¹ i j) (0, x) :=
    fun i j => AnalyticMatrixInverse.analyticAt_inverse_component
      (fun p : ℂ × MPt => g p.1 p.2) hg hdet i j
  have hmf : ∀ a i j, AnalyticAt ℂ (fun p : ℂ × MPt => metricFirst (g p.1) p.2 a i j) (0, x) :=
    fun a i j => j5_analyticAt_joint_coordPartial (hg i j) a
  have hconn : ∀ a b m,
      AnalyticAt ℂ (fun p : ℂ × MPt => connection (g p.1) (ordinaryMetricInverse (g p.1)) p.2 a b m)
        (0, x) := by
    intro a b m
    unfold connection
    simp only [Matrix.mulVec, dotProduct, lowerConnection, ordinaryMetricInverse]
    exact Finset.analyticAt_fun_sum Finset.univ fun n _ =>
      (hinv m n).fun_mul ((((hmf a b n).fun_add (hmf b a n)).fun_sub (hmf n a b)).div_const)
  have hrc : ∀ p q r s,
      AnalyticAt ℂ
        (fun w : ℂ × MPt => raisedCurvature (g w.1) (ordinaryMetricInverse (g w.1)) w.2 p q r s)
        (0, x) := by
    intro p q r s
    unfold raisedCurvature
    exact ((j5_analyticAt_joint_coordPartial (hconn q r s) p).fun_sub
      (j5_analyticAt_joint_coordPartial (hconn p r s) q)).fun_add
      (Finset.analyticAt_fun_sum Finset.univ fun n _ =>
        ((hconn p n s).fun_mul (hconn q r n)).fun_sub ((hconn q n s).fun_mul (hconn p r n)))
  have hric : ∀ b c, AnalyticAt ℂ (fun w : ℂ × MPt => generationRicci (g w.1) w.2 b c) (0, x) := by
    intro b c
    unfold generationRicci WaveMetricGeometry.ricci curvature
    exact Finset.analyticAt_fun_sum Finset.univ fun a _ =>
      Finset.analyticAt_fun_sum Finset.univ fun d _ =>
        (hinv a d).fun_mul (Finset.analyticAt_fun_sum Finset.univ fun m _ =>
          (hg d m).fun_mul (hrc a b c m))
  have hET : AnalyticAt ℂ (fun w : ℂ × MPt => generationEinsteinTrace (g w.1) w.2) (0, x) := by
    unfold generationEinsteinTrace
    exact (Finset.analyticAt_fun_sum Finset.univ fun a _ =>
      Finset.analyticAt_fun_sum Finset.univ fun b _ => (hinv a b).fun_mul (hric a b)).div_const
  refine ⟨fun b c => ?_, hET⟩
  unfold generationTraceFreeSchouten
  exact ((hric b c).fun_sub (hET.fun_mul (hg b c))).div_const

private theorem j5_defect_sigma_one (h54 : T_5_4_normal_tractor_prolongation_v1)
    (g : MetricField) (x : Point)
    (hg : ∀ i j, AnalyticAt ℂ (fun y => g y i j) x) (hdet : (g x).det ≠ 0)
    (hsym : ∀ᶠ y in 𝓝 x, ∀ i j, g y i j = g y j i) (a₁ b₁ : Index) :
    j1NormalTractorDefect g (fun _ => 1) x (Pi.single a₁ 1) 0 = 0 ∧
    j1LowerMu (g x) (j1NormalTractorDefect g (fun _ => 1) x (Pi.single a₁ 1)) b₁ =
      generationTraceFreeSchouten g x a₁ b₁ ∧
    j1NormalTractorDefect g (fun _ => 1) x (Pi.single a₁ 1) 5 =
      -(1 / 4 : ℂ) * coordPartial a₁ (normalSchoutenTrace g) x := by
  have htr0 : ∀ (σ : ℂ) (μ : Point) (ρ : ℂ), trVec σ μ ρ 0 = σ := fun _ _ _ => rfl
  have htr5 : ∀ (σ : ℂ) (μ : Point) (ρ : ℂ), trVec σ μ ρ 5 = ρ := fun _ _ _ => rfl
  have htrMu : ∀ (σ : ℂ) (μ : Point) (ρ : ℂ), trMu (trVec σ μ ρ) = μ := fun σ μ ρ => by
    funext ⟨i, j⟩; fin_cases i <;> fin_cases j <;> rfl
  have hgrad1 : ∀ y, normalGradient g (fun _ => 1) y = 0 := fun y => by
    unfold normalGradient
    have hfd : fderiv ℂ (fun _ : Point => (1 : ℂ)) y = 0 := (hasFDerivAt_const (𝕜 := ℂ) (1 : ℂ) y).fderiv
    funext m
    simp [hfd, Matrix.mulVec, dotProduct]
  have hlap1 : ∀ y, normalLaplacian g (fun _ => 1) y = 0 := fun y => by
    unfold normalLaplacian normalCovariantDerivative
    have hgr0 : normalGradient g (fun _ => 1) = fun _ => 0 := funext hgrad1
    rw [hgr0]
    simp [(hasFDerivAt_const (𝕜 := ℂ) (0 : Point) y).fderiv, christoffelAction]
  have hrho1 : normalProlongationRho g (fun _ => 1) = fun y => -normalSchoutenTrace g y / 4 := by
    funext y
    unfold normalProlongationRho
    rw [hlap1 y]; ring
  have hI1 : normalProlongationI g (fun _ => 1) =
      fun y => trVec 1 0 (-normalSchoutenTrace g y / 4) := by
    funext y
    unfold normalProlongationI
    rw [hgrad1 y, hrho1]
  have hTF_eq : ∀ p q : Index, generationTraceFreeSchouten g x p q =
      normalSchouten g x p q - (normalSchoutenTrace g x / 4) * g x p q := by
    intro p q
    have h4 := h54.2.2.2.1 g (fun _ => 1) x hg hdet hsym analyticAt_const one_ne_zero p q
    have hresc : normalRescaledMetric g (fun _ => (1 : ℂ)⁻¹) = g := by
      funext y; simp [normalRescaledMetric]
    rw [hresc, inv_one, one_mul] at h4
    rw [h4]
    unfold normalTraceFreeHessianSchouten normalHessian
    have hpd0 : ∀ c, coordPartial c (fun _ : Point => (1 : ℂ)) = fun _ => 0 := fun c =>
      funext fun y => j5_flat_coordPartial_const 1 y c
    simp [hpd0, j5_flat_coordPartial_const, hlap1]
  have hSch_sym : normalSchouten g x b₁ a₁ = normalSchouten g x a₁ b₁ :=
    j5_normalSchouten_symm g x hg hdet hsym b₁ a₁
  refine ⟨?_, ?_, ?_⟩
  · unfold j1NormalTractorDefect normalTractorD
    rw [hI1]
    simp only [htr0, htrMu]
    rw [(hasFDerivAt_const (𝕜 := ℂ) (1 : ℂ) x).fderiv]
    simp [metricPair]
  · unfold j1LowerMu j1NormalTractorDefect normalTractorD
    rw [hI1]
    simp only [htr0, htr5, htrMu]
    have hcov0 : normalCovariantDerivative g (fun _ => 0) x (Pi.single a₁ 1) = 0 := by
      unfold normalCovariantDerivative
      funext m
      simp [(hasFDerivAt_const (𝕜 := ℂ) (0 : Point) x).fderiv, christoffelAction]
    rw [hcov0, zero_add, one_smul, Matrix.mulVec_add, Matrix.mulVec_smul,
      normalSchoutenSharp, Matrix.mulVec_mulVec, ← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv (g x) (isUnit_iff_ne_zero.2 hdet), Matrix.one_mul]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct]
    have h1 : (∑ j : Index, normalSchouten g x b₁ j * (Pi.single a₁ (1 : ℂ) : Point) j) =
        normalSchouten g x b₁ a₁ := by
      rw [Finset.sum_eq_single a₁]
      · simp
      · intro r _ hra; simp [Pi.single_eq_of_ne hra]
      · intro hm; exact absurd (Finset.mem_univ a₁) hm
    have h2 : (∑ j : Index, g x b₁ j * (Pi.single a₁ (1 : ℂ) : Point) j) = g x b₁ a₁ := by
      rw [Finset.sum_eq_single a₁]
      · simp
      · intro r _ hra; simp [Pi.single_eq_of_ne hra]
      · intro hm; exact absurd (Finset.mem_univ a₁) hm
    rw [h1, h2, hSch_sym, hsym.self_of_nhds b₁ a₁, hTF_eq a₁ b₁]
    ring
  · unfold j1NormalTractorDefect normalTractorD
    rw [hI1]
    simp only [htr5, htrMu, metricPair, Matrix.mulVec_zero, dotProduct_zero, sub_zero]
    have hJ_an : AnalyticAt ℂ (normalSchoutenTrace g) x := by
      have hinv := fun p q => AnalyticMatrixInverse.analyticAt_inverse_component g hg hdet p q
      have hconn := fun p q r => analyticAt_connection g x hg hdet p q r
      have hrc : ∀ p q r s, AnalyticAt ℂ (fun y => raisedCurvature g (ordinaryMetricInverse g) y p q r s) x := by
        intro p q r s
        unfold raisedCurvature
        exact ((analytic_coordPartial_at _ x (hconn q r s) p).fun_sub
          (analytic_coordPartial_at _ x (hconn p r s) q)).fun_add
          (Finset.analyticAt_fun_sum Finset.univ fun n _ =>
            ((hconn p n s).fun_mul (hconn q r n)).fun_sub ((hconn q n s).fun_mul (hconn p r n)))
      have hric : ∀ p q, AnalyticAt ℂ (fun y => WaveMetricGeometry.ricci g (ordinaryMetricInverse g) y p q) x := by
        intro p q
        unfold WaveMetricGeometry.ricci curvature
        exact Finset.analyticAt_fun_sum Finset.univ fun a _ =>
          Finset.analyticAt_fun_sum Finset.univ fun d _ =>
            (hinv a d).fun_mul (Finset.analyticAt_fun_sum Finset.univ fun m _ =>
              (hg d m).fun_mul (hrc a p q m))
      have hscal : AnalyticAt ℂ (fun y => WaveMetricGeometry.scalarCurvature g (ordinaryMetricInverse g) y) x :=
        Finset.analyticAt_fun_sum Finset.univ fun p _ =>
          Finset.analyticAt_fun_sum Finset.univ fun q _ => (hinv p q).fun_mul (hric p q)
      have hP : ∀ p q, AnalyticAt ℂ (fun y => normalSchouten g y p q) x := fun p q => by
        simp only [normalSchouten, Matrix.of_apply, WaveMetricGeometry.schouten]
        exact ((hric p q).fun_sub ((hscal.div_const).fun_mul (hg p q))).div_const
      exact Finset.analyticAt_fun_sum Finset.univ fun i _ =>
        Finset.analyticAt_fun_sum Finset.univ fun d _ => (hinv i d).fun_mul (hP d i)
    have hfun : (fun y => -normalSchoutenTrace g y / 4) =
        fun y => (-(1 / 4 : ℂ)) * normalSchoutenTrace g y := funext fun y => by ring
    rw [hfun, ← coordPartial_eq_fderiv _ x (analyticAt_const.fun_mul hJ_an).differentiableAt a₁,
      coordPartial_mul (fun _ => -(1 / 4 : ℂ)) (normalSchoutenTrace g) x
        (differentiableAt_const _) hJ_an.differentiableAt a₁,
      j5_flat_coordPartial_const, zero_mul, zero_add]

/-! ### Section 3: Non-Circular Trial Stage Units and Overlap Helpers -/

private theorem j5_trialValue_ne {N : ℕ} {trial : GenerationStage (N + 1)}
    {R : SourceStageReadout} (han : IsAnalyticSourceReadout trial R)
    (j : K5Chart) (w : ℂ → P9Pt) (hw : ContinuousAt w 0)
    (hw0 : w 0 ∈ readoutRayBase trial R j)
    (hσ : R.lift.density 0 (R.lift.rayPoint 0 j (w 0) 0) = 1) :
    ∀ᶠ ε in 𝓝 (0 : ℂ), finiteSourceState R.lift ε j (w ε) 0 ≠ 0 := by
  have ha := han.2.2.2.2.1 j (w 0) hw0
  have hpath : ContinuousAt (fun ε : ℂ => (ε, w ε, (0 : ℂ))) 0 :=
    continuousAt_id.prodMk (hw.prodMk continuousAt_const)
  have hRay : ContinuousAt (fun ε => R.lift.rayPoint ε j (w ε) 0) 0 :=
    continuousAt_pi.2 fun a => (ha.1 a).continuousAt.comp_of_eq hpath rfl
  change ∀ᶠ ε in 𝓝 (0 : ℂ), R.lift.density ε (R.lift.rayPoint ε j (w ε) 0) ≠ 0
  have hDen : ContinuousAt (fun ε => R.lift.density ε (R.lift.rayPoint ε j (w ε) 0)) 0 :=
    ha.2.continuousAt.comp_of_eq (continuousAt_id.prodMk hRay) rfl
  exact hDen.eventually_ne (by rw [hσ]; exact one_ne_zero)

private theorem j5_trialUnits_of_canonical (hJC : T_5_ft14_step_jet_calculus_v1)
    {N : ℕ} {P : GenerationPresentation} {trial : GenerationStage (N + 1)}
    {R : SourceStageReadout} {r_pt r_dir ρ₀ r : ℝ} {d : ℂ → MPt → ℂ}
    (h55 : HasSec5StageTrialTheorem55Hyp P trial R r_pt r_dir ρ₀ r d)
    (i j : K5Chart) (z : P9Pt) (hz : z ∈ trial.overlap i j) :
    H5TrialUnits (strictTrialRebundle trial R).lift i j z := by
  obtain ⟨-, hGraph, -, -, hflat, hCan, -, -, -⟩ := h55
  have hraw := hCan.2.2.2.2.2.2.2.1
  have hStage := hCan.2.2.2.2.2.2.2.2.2.1
  have han := hCan.2.2.2.2.2.2.2.2.2.2.1
  have hρ₀ := hGraph.2.2.2.2.2.2.2.2.2.1
  let φ : ℂ → P9Pt := fun ε => ft4PolyTransition trial.point ε i j z
  have hzChart : z ∈ trial.chart i := (hGraph.1.2.1 i j).2 hz
  have hzBase : z ∈ readoutRayBase trial R i := Or.inl (Or.inl hzChart)
  have hwBase : φ 0 ∈ readoutRayBase trial R j := by
    right
    rw [Set.mem_iUnion]
    refine ⟨i, z, hz, ?_⟩
    rw [hraw]
    rfl
  have hφ : ContinuousAt φ 0 := by
    apply continuousAt_pi.2
    intro q
    have h := (hStage.2.2.2.2 i j z hz q).1
    rw [hraw] at h
    exact h.continuousAt.comp_of_eq
      (continuousAt_id.prodMk (continuousAt_const : ContinuousAt (fun _ : ℂ => z) 0)) rfl
  have hres : (fun q => residue (N + 1) (trial.point i j z q)) = φ 0 :=
    funext fun q => (hJC.1.1 (N + 1) (trial.point i j z q)).symm
  have hwChart : φ 0 ∈ trial.chart j := by
    rw [← hres]
    exact (hGraph.1.2.1 j i).2 (hGraph.1.2.2.2.2.2.1 i j z hz).1
  have hroot (I : K5Chart) (u : P9Pt) (hu : u ∈ trial.chart I) :
      R.lift.density 0 (R.lift.rayPoint 0 I u 0) = 1 := by
    rw [hCan.2.2.2.2.1]
    exact hflat _ (hJC.2.2.2.2.2.2.2.2.1 trial d ft14LightConstBundle R
      hGraph hCan hu (mem_ball_self hρ₀)).2
  have hs := j5_trialValue_ne han i (fun _ => z) continuousAt_const hzBase (hroot i z hzChart)
  have ht := j5_trialValue_ne han j φ hφ hwBase (hroot j (φ 0) hwChart)
  exact hs.and ht

private theorem j5_spatialHomogeneous_congr (m : ℕ) {f g : MPt → ℂ}
    (h : f =ᶠ[𝓝 (0 : MPt)] g) :
    trialSpatialHomogeneous m f = trialSpatialHomogeneous m g := by
  unfold trialSpatialHomogeneous
  by_cases hf : AnalyticAt ℂ f 0
  · have hg : AnalyticAt ℂ g 0 := hf.congr h
    rw [dite_eq_left hf, dite_eq_left hg, ActualSpinTaylor.taylor_germ_eq f g hf hg h]
  · have hg : ¬AnalyticAt ℂ g 0 := fun hg => hf (hg.congr h.symm)
    rw [dite_eq_right hf, dite_eq_right hg]

private theorem j5_fderiv_ft2FlatScalar (c : K5Chart) (x : MPt) (q : K5Dir) :
    fderiv ℂ (ft2FlatScalar c x) q (Pi.single 0 1) =
      x (p1Other c.2, p1Hat c.1) + q 1 * x (p1Other c.2, p1Other c.1) ∧
    fderiv ℂ (ft2FlatScalar c x) q (Pi.single 1 1) =
      x (p1Hat c.2, p1Other c.1) + q 0 * x (p1Other c.2, p1Other c.1) := by
  let x00 := x (p1Hat c.2, p1Hat c.1)
  let x10 := x (p1Other c.2, p1Hat c.1)
  let x01 := x (p1Hat c.2, p1Other c.1)
  let x11 := x (p1Other c.2, p1Other c.1)
  let p0 : K5Dir →L[ℂ] ℂ := ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) 0
  let p1 : K5Dir →L[ℂ] ℂ := ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) 1
  have hp0 : HasFDerivAt (fun v : K5Dir => v 0) p0 q := p0.hasFDerivAt
  have hp1 : HasFDerivAt (fun v : K5Dir => v 1) p1 q := p1.hasFDerivAt
  have h1 : HasFDerivAt (fun v : K5Dir => x00 + v 0 * x10) (x10 • p0) q := by
    have h := (hp0.mul_const x10).const_add x00
    simpa only [smul_eq_mul, mul_comm] using h
  have h2 : HasFDerivAt (fun v : K5Dir => v 1 * x01) (x01 • p1) q := by
    have h := hp1.mul_const x01
    simpa only [smul_eq_mul, mul_comm] using h
  have h3 : HasFDerivAt (fun v : K5Dir => v 0 * v 1 * x11)
      (x11 • (q 0 • p1 + q 1 • p0)) q :=
    (hp0.mul hp1).mul_const x11
  have htot : HasFDerivAt (ft2FlatScalar c x)
      ((x10 • p0 + x01 • p1) + x11 • (q 0 • p1 + q 1 • p0)) q := by
    show HasFDerivAt (fun v : K5Dir => (x00 + v 0 * x10 + v 1 * x01) + v 0 * v 1 * x11) _ q
    exact (h1.add h2).add h3
  rw [htot.fderiv]
  constructor
  · simp only [p0, p1, add_apply, smul_apply,
      ContinuousLinearMap.proj_apply, Pi.single_eq_same,
      Pi.single_eq_of_ne (show (1 : Fin 2) ≠ 0 by decide), smul_eq_mul]
    ring
  · simp only [p0, p1, add_apply, smul_apply,
      ContinuousLinearMap.proj_apply, Pi.single_eq_same,
      Pi.single_eq_of_ne (show (0 : Fin 2) ≠ 1 by decide), smul_eq_mul]
    ring

private theorem j5_trialFlatSkyPoint_explicit (s : P1P1Chart) (p : ℂ × ℂ) (x : MPt) :
    let j := trialK5Chart s
    trialFlatSkyPoint s p x =
      ![x (p1Hat j.2, p1Hat j.1) - p.2 * x (p1Hat j.2, p1Other j.1),
        x (p1Other j.2, p1Hat j.1) - p.2 * x (p1Other j.2, p1Other j.1),
        -p.1,
        -(x (p1Hat j.2, p1Other j.1) - p.1 * x (p1Other j.2, p1Other j.1)),
        -p.2] := by
  intro j
  obtain ⟨hf0, hf1⟩ := j5_fderiv_ft2FlatScalar j x ![-p.1, -p.2]
  funext k
  fin_cases k
  · simp [trialFlatSkyPoint, k5Jet1, ft2FlatScalar, j, hf0]; ring
  · simp [trialFlatSkyPoint, k5Jet1, j, hf0]; ring
  · simp [trialFlatSkyPoint, k5Jet1]
  · simp [trialFlatSkyPoint, k5Jet1, j, hf1]; ring
  · simp [trialFlatSkyPoint, k5Jet1]

private theorem j5_trialFlatSkyPoint_zero (s : P1P1Chart) (p : ℂ × ℂ) :
    trialFlatSkyPoint s p 0 = ![0, 0, -p.1, 0, -p.2] := by
  rw [j5_trialFlatSkyPoint_explicit]
  funext k; fin_cases k <;> simp

private theorem j5_trialFlatSkyPoint_continuous (s : P1P1Chart) (p : ℂ × ℂ) :
    Continuous (trialFlatSkyPoint s p) := by
  rw [continuous_pi_iff]
  intro k
  let j := trialK5Chart s
  have heq : (fun x : MPt => trialFlatSkyPoint s p x k) =
      fun x : MPt =>
        (![x (p1Hat j.2, p1Hat j.1) - p.2 * x (p1Hat j.2, p1Other j.1),
          x (p1Other j.2, p1Hat j.1) - p.2 * x (p1Other j.2, p1Other j.1),
          -p.1,
          -(x (p1Hat j.2, p1Other j.1) - p.1 * x (p1Other j.2, p1Other j.1)),
          -p.2] : P9Pt) k := funext fun x => congrFun (j5_trialFlatSkyPoint_explicit s p x) k
  rw [heq]
  fin_cases k
  · exact (continuous_apply (p1Hat j.2, p1Hat j.1)).sub
      (continuous_const.mul (continuous_apply (p1Hat j.2, p1Other j.1)))
  · exact (continuous_apply (p1Other j.2, p1Hat j.1)).sub
      (continuous_const.mul (continuous_apply (p1Other j.2, p1Other j.1)))
  · exact continuous_const
  · exact ((continuous_apply (p1Hat j.2, p1Other j.1)).sub
      (continuous_const.mul (continuous_apply (p1Other j.2, p1Other j.1)))).neg
  · exact continuous_const

private theorem j5_zeroSky_in_overlap (hOv : T_5_weighted_overlap)
    {N : ℕ} {trial : GenerationStage (N + 1)} {R δ : ℝ}
    (hFin : IsFiniteContactStage trial) (hR : 1 < R) (hδ : 0 < δ)
    (htube : ∀ c : K5Chart, k5Tube δ R ⊆ trial.chart c)
    (s t : P1P1Chart) {p : ℂ × ℂ} (hp : p ∈ p1p1Overlap R s t) :
    trialFlatSkyPoint t (p1p1Coord s t p) 0 ∈ trial.overlap (trialK5Chart t) (trialK5Chart s) := by
  obtain ⟨hp_dom, hpt_dom, h1, h2, -⟩ := hOv R s t p hR hp
  let pt := p1p1Coord s t p
  let z := trialFlatSkyPoint t pt 0
  have hz : z = ![0, 0, -pt.1, 0, -pt.2] := j5_trialFlatSkyPoint_zero t pt
  have h_tube (q : ℂ × ℂ) (hq : q ∈ p1p1ChartDomain R) :
      (![0, 0, -q.1, 0, -q.2] : P9Pt) ∈ k5Tube δ R := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simpa using hδ
    · simpa using hδ
    · simpa using hδ
    · simpa [norm_neg] using hq.1.1
    · simpa [norm_neg] using hq.2.1
  have hz_ov : z ∈ k5Overlap (trialK5Chart t) (trialK5Chart s) := by
    rw [hz]
    refine ⟨fun hne => ?_, fun hne => ?_⟩
    · have hs2 : s.2 ≠ t.2 := fun h => hne (by simp [trialK5Chart, h])
      simp [pt, p1p1Coord, p1FactorCoord, hs2, h2 hs2]
    · have hs1 : s.1 ≠ t.1 := fun h => hne (by simp [trialK5Chart, h])
      simp [pt, p1p1Coord, p1FactorCoord, hs1, h1 hs1]
  have htarget : k5Transition (trialK5Chart t) (trialK5Chart s) z =
      (![0, 0, -p.1, 0, -p.2] : P9Pt) := by
    rw [hz]
    rcases s with ⟨s₁, s₂⟩
    rcases t with ⟨t₁, t₂⟩
    cases s₁ <;> cases s₂ <;> cases t₁ <;> cases t₂ <;>
      funext k <;> fin_cases k <;>
      simp [pt, p1p1Coord, p1FactorCoord, trialK5Chart, k5Transition, k5FlipPi, k5FlipKappa]
  exact hFin.2.2.2.1 _ _ z (htube _ (hz ▸ h_tube pt hpt_dom))
    (by rw [hz]; exact ⟨rfl, rfl, rfl⟩) hz_ov (htube _ (htarget ▸ h_tube p hp_dom))

/-! ### Section 4: Main Theorem (`S_j_5_source_obstruction_six_modes_v1_v1`) -/

theorem S_j_5_source_obstruction_six_modes_v1_v1
    (h54 : T_5_4_normal_tractor_prolongation_v1)
    (hFT13 : T_5_ft13_linearized_curvature_v1)
    (hJC : T_5_ft14_step_jet_calculus_v1)
    (hFT3 : T_5_ft3_trial_schouten_v1)
    (h55thm : T_5_5_actual_defect_to_schouten_class_v1)
    (hOv : T_5_weighted_overlap)
    (hClock : T_h_5_trial_clock_correction_v1)
    (hD9 : T_h_5_d9_executed_finite_trial_v1)
    (hI1 : T_i_1_preadmission_reduction_v1)
    (h93 : T_9_3_contact_local_optical_obstruction_v1) :
    T_j_5_source_obstruction_six_modes_v1 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · -- (1a) Flat-space kernel of Hess_0 f = 0 on any connected open neighborhood U of 0
    intro U f hU hConn h0 hf
    constructor
    · intro hH
      obtain ⟨R, hR, hsub⟩ := Metric.isOpen_iff.1 hU 0 h0
      have hOpt : IsP93FlatOpticalSection (Metric.ball (0 : MPt) R) f :=
        ⟨hf.mono hsub, fun x hx a b => (j5_flatHess0_iff_p93 f x (hf x (hsub hx)) a b).1 (hH x (hsub hx) a b)⟩
      obtain ⟨A, B, C, hBall⟩ := h93.2.2.2.2.2.1.1 R f hR hOpt
      let bL : MPt →L[ℂ] ℂ :=
        ∑ i : Index, B i • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Index => ℂ) i
      have hev : f =ᶠ[𝓝 (0 : MPt)] j5FlatScaleMode A bL C :=
        Filter.eventually_of_mem (Metric.ball_mem_nhds 0 hR) fun x hx => by
          rw [hBall x hx, j5_p93Model_eq_flatScaleMode]
      have hEqOn : Set.EqOn f (j5FlatScaleMode A bL C) U :=
        AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq
          hf (fun x _ => j5_analyticAt_flatScaleMode A bL C x) hConn.isPreconnected h0 hev
      exact ⟨A, bL, C, fun x hx => hEqOn hx⟩
    · rintro ⟨a, b, γ, hEq⟩ x hx a₁ b₁
      have hev : f =ᶠ[𝓝 x] j5FlatScaleMode a b γ :=
        Filter.eventually_of_mem (hU.mem_nhds hx) hEq
      rw [j5_flatHess0_congr hev a₁ b₁]
      exact j5_flatHess0_flatScaleMode a b γ x a₁ b₁
  · -- (1b) Uniqueness of (a, b, γ) on any open neighborhood U of 0
    intro U a₁ a₂ b₁ b₂ γ₁ γ₂ hU h0 hEq
    have ha : a₁ = a₂ := by
      have h := hEq 0 h0
      simpa [j5_flatScaleMode_zero] using h
    have hev : j5FlatScaleMode a₁ b₁ γ₁ =ᶠ[𝓝 (0 : MPt)] j5FlatScaleMode a₂ b₂ γ₂ :=
      Filter.eventually_of_mem (hU.mem_nhds h0) hEq
    have hb : b₁ = b₂ := by
      have h : fderiv ℂ (j5FlatScaleMode a₁ b₁ γ₁) 0 = fderiv ℂ (j5FlatScaleMode a₂ b₂ γ₂) 0 :=
        hev.fderiv_eq
      rwa [j5_fderiv_flatScaleMode_zero, j5_fderiv_flatScaleMode_zero] at h
    have hγ : γ₁ = γ₂ := by
      obtain ⟨R, hR, hsub⟩ := Metric.isOpen_iff.1 hU 0 h0
      let v : MPt := Pi.single (0, 0) (1 : ℂ) + Pi.single (1, 1) (1 : ℂ)
      have hv_norm : ‖v‖ ≤ 1 := by
        rw [pi_norm_le_iff_of_nonneg (by positivity)]
        rintro ⟨p, q⟩
        fin_cases p <;> fin_cases q <;> simp [v]
      let r : ℂ := ((R / 2 : ℝ) : ℂ)
      have hrv_mem : r • v ∈ U := by
        apply hsub
        rw [Metric.mem_ball, dist_zero_right, norm_smul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (by linarith)]
        calc (R / 2) * ‖v‖ ≤ (R / 2) * 1 := mul_le_mul_of_nonneg_left hv_norm (by linarith)
          _ < R := by linarith
      have hquad_v : j5FlatQuad v = 2 := by
        simp only [j5FlatQuad, metricPair, Matrix.mulVec, dotProduct]
        simp_rw [Fintype.sum_prod_type]
        simp [v, Fin.sum_univ_two, FixedTangent.metric, FixedTangent.epsilonLower]
        norm_num
      have hquad_rv : j5FlatQuad (r • v) = r ^ 2 * 2 := by
        have hscale : j5FlatQuad (r • v) = r ^ 2 * j5FlatQuad v := by
          simp [j5FlatQuad, metricPair, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct,
            smul_eq_mul]
          ring
        rw [hscale, hquad_v]
      have hpt := hEq (r • v) hrv_mem
      simp only [j5FlatScaleMode, ha, hb, hquad_rv] at hpt
      have hr_ne : r ≠ 0 := Complex.ofReal_ne_zero.2 (by linarith)
      have hmul : (γ₁ - γ₂) * (r ^ 2 * 2) = 0 := by linear_combination hpt
      have hnz : r ^ 2 * 2 ≠ 0 := mul_ne_zero (pow_ne_zero 2 hr_ne) (by norm_num)
      exact sub_eq_zero.1 ((mul_eq_zero.1 hmul).resolve_right hnz)
    exact ⟨ha, hb, hγ⟩
  · -- (1c) Δ_η q = 8
    exact j5_laplacian_flatQuad
  · -- (1d) Flat Laplacian, prolongation, and parallelism of j5FlatScaleMode
    intro a b γ x
    exact ⟨j5_laplacian_flatScaleMode a b γ x,
      j5_prolongation_flatScaleMode a b γ x,
      j5_defect_flatScaleMode a b γ x⟩
  · -- (1e) Flat tractor initial value at 0 and δλ = 12 γ
    intro a b γ
    refine ⟨?_, j5_lambda_flatScaleMode a b γ, j5_deriv_lambda_flatScaleMode a b γ⟩
    rw [j5_prolongation_flatScaleMode, j5_flatScaleMode_zero, smul_zero, add_zero]
    rfl
  · -- (1f) Unique six-mode determination from (a₀, b₀, dLam)
    intro a₀ b₀ dLam
    refine ⟨(a₀, b₀, dLam / 12), ?_, ?_⟩
    · refine ⟨j5_flatScaleMode_zero a₀ b₀ (dLam / 12),
        j5_fderiv_flatScaleMode_zero a₀ b₀ (dLam / 12), ?_⟩
      rw [j5_deriv_lambda_flatScaleMode]
      ring
    · rintro ⟨a, b, γ⟩ ⟨ha, hb, hLam⟩
      rw [j5_flatScaleMode_zero] at ha
      rw [j5_fderiv_flatScaleMode_zero] at hb
      rw [j5_deriv_lambda_flatScaleMode] at hLam
      refine Prod.ext ha (Prod.ext hb ?_)
      linear_combination hLam / 12
  · -- (2a) Order-(N + 1) six-mode scale response
    intro U hU N d₁ A a b γ hd₁ hA hd₁0 hA0 d₂ g₁ g₂
    have hPure := hFT13.2.2.1 hU (N := N) hd₁ (fun x _ => j5_analyticAt_flatScaleMode a b γ x) hA hd₁0 hA0
    have hd₂ : ∀ x ∈ U, AnalyticAt ℂ (fun p : ℂ × MPt => d₂ p.1 p.2) (0, x) := fun x hx =>
      (hd₁ x hx).fun_add
        (((analyticAt_fst (𝕜 := ℂ) (p := ((0 : ℂ), x))).pow (N + 1)).fun_mul
          (j5_analyticAt_flatScaleMode_snd a b γ 0 x))
    have hd₂0 : ∀ x ∈ U, d₂ 0 x = 1 := fun x hx => by
      simp [d₂, hd₁0 x hx]
    have hg₁ : ∀ x ∈ U, ∀ i j, AnalyticAt ℂ (fun p : ℂ × MPt => g₁ p.1 p.2 i j) (0, x) := by
      intro x hx i j
      exact (((hd₁ x hx).pow 2).fun_inv (by simp [hd₁0 x hx])).fun_mul (hA x hx i j)
    have hg₂ : ∀ x ∈ U, ∀ i j, AnalyticAt ℂ (fun p : ℂ × MPt => g₂ p.1 p.2 i j) (0, x) := by
      intro x hx i j
      exact (((hd₂ x hx).pow 2).fun_inv (by simp [hd₂0 x hx])).fun_mul (hA x hx i j)
    have hg₁0 : ∀ x ∈ U, g₁ 0 x = FixedTangent.metric := fun x hx => by
      simp [g₁, hd₁0 x hx, hA0 x hx]
    have hg₂0 : ∀ x ∈ U, g₂ 0 x = FixedTangent.metric := fun x hx => by
      simp [g₂, hd₂0 x hx, hA0 x hx]
    have hlap_eq : ∀ x : MPt,
        (∑ p : Index, ∑ q : Index,
          FixedTangent.metricInverse p q *
            coordPartial p (coordPartial q (j5FlatScaleMode a b γ)) x) = 8 * γ := by
      intro x
      have h1 := j5_flatHess0_iff_p93 (j5FlatScaleMode a b γ) x (j5_analyticAt_flatScaleMode a b γ x)
      have hpd : ∀ p q, coordPartial p (coordPartial q (j5FlatScaleMode a b γ)) x =
          2 * γ * FixedTangent.metric p q := by
        intro p q
        have hh := j5_flatHess0_flatScaleMode a b γ x p q
        unfold j5FlatHess0 normalTraceFreeHessianSchouten normalHessian at hh
        simp_rw [j5_flat_connection, zero_mul, Finset.sum_const_zero, sub_zero,
          j5_flat_normalSchouten, zero_mul, add_zero, j5_flat_normalSchoutenTrace,
          j5_laplacian_flatScaleMode] at hh
        linear_combination hh
      simp_rw [hpd, FixedTangent.metricInverse_eq_metric]
      have htr : (∑ p : Index, ∑ q : Index, FixedTangent.metric p q * FixedTangent.metric p q) = 4 := by
        have hm : ∀ p : Index, (∑ q : Index, FixedTangent.metric p q * FixedTangent.metric p q) = 1 := by
          intro p
          have hsq := congrFun (congrFun FixedTangent.metric_mul_self p) p
          simp only [Matrix.mul_apply, Matrix.one_apply_eq] at hsq
          calc ∑ q : Index, FixedTangent.metric p q * FixedTangent.metric p q
              = ∑ q : Index, FixedTangent.metric p q * FixedTangent.metric q p :=
                Finset.sum_congr rfl fun q _ => by rw [FixedTangent.metric_symmetric p q]
            _ = 1 := hsq
        simp_rw [hm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
        change (Fintype.card (Fin 2 × Fin 2) : ℂ) = 4
        rw [Fintype.card_prod, Fintype.card_fin]; norm_num
      calc ∑ p : Index, ∑ q : Index, FixedTangent.metric p q * (2 * γ * FixedTangent.metric p q)
          = (2 * γ) * ∑ p : Index, ∑ q : Index, FixedTangent.metric p q * FixedTangent.metric p q := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun p _ => by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun q _ => by ring
        _ = (2 * γ) * 4 := by rw [htr]
        _ = 8 * γ := by ring
    refine ⟨?_, ?_⟩
    · intro x hx i j
      obtain ⟨hN, hdiff⟩ := hPure.1 x hx i j
      have hcurv1 := (j5_analyticAt_joint_curv g₁ x (hg₁ x hx) (by rw [hg₁0 x hx]; exact j5_metric_det_ne_zero)).1 i j
      have hcurv2 := (j5_analyticAt_joint_curv g₂ x (hg₂ x hx) (by rw [hg₂0 x hx]; exact j5_metric_det_ne_zero)).1 i j
      have hAn1 : AnalyticAt ℂ (fun ε => generationTraceFreeSchouten (g₁ ε) x i j) 0 :=
        hcurv1.comp (f := fun ε : ℂ => (ε, x)) (analyticAt_id.prod analyticAt_const)
      have hAn2 : AnalyticAt ℂ (fun ε => generationTraceFreeSchouten (g₂ ε) x i j) 0 :=
        hcurv2.comp (f := fun ε : ℂ => (ε, x)) (analyticAt_id.prod analyticAt_const)
      have hpd : coordPartial i (coordPartial j (j5FlatScaleMode a b γ)) x =
          2 * γ * FixedTangent.metric i j := by
        have hh := j5_flatHess0_flatScaleMode a b γ x i j
        unfold j5FlatHess0 normalTraceFreeHessianSchouten normalHessian at hh
        simp_rw [j5_flat_connection, zero_mul, Finset.sum_const_zero, sub_zero,
          j5_flat_normalSchouten, zero_mul, add_zero, j5_flat_normalSchoutenTrace,
          j5_laplacian_flatScaleMode] at hh
        linear_combination hh
      rw [hpd, hlap_eq x] at hdiff
      have hdiff0 : ampTaylorCoeff (fun ε =>
          generationTraceFreeSchouten (g₂ ε) x i j - generationTraceFreeSchouten (g₁ ε) x i j) (N + 1) = 0 := by
        rw [hdiff]; ring
      rw [j5_ampTaylorCoeff_sub hAn2 hAn1 (N + 1), sub_eq_zero] at hdiff0
      rw [hJC.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (N + 1)]
      intro k hk
      rcases Nat.lt_or_eq_of_le hk with hlt | rfl
      · exact (hJC.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1 N _ _).1 hN k (Nat.lt_succ_iff.1 hlt)
      · exact hdiff0
    · intro x hx
      obtain ⟨hN, hdiff⟩ := hPure.2 x hx
      refine ⟨hN, ?_⟩
      rw [hdiff, hlap_eq x]
      ring
  · -- (2b) Hitting any prescribed target coefficient lamTarget at x = 0 without dividing by Λ
    intro U hU h0 N d₁ A lamTarget hd₁ hA hd₁0 hA0 g₁ lamStar γ d₂ g₂
    have hQ := hFT13.2.2.2.1 hU (N := N) γ hd₁ hA hd₁0 hA0
    have hd₂ : AnalyticAt ℂ (fun p : ℂ × MPt => d₂ p.1 p.2) (0, 0) :=
      (hd₁ 0 h0).fun_add
        (((analyticAt_fst (𝕜 := ℂ) (p := ((0 : ℂ), (0 : MPt)))).pow (N + 1)).fun_mul
          (analyticAt_const.fun_mul (j5_analyticAt_flatQuad_snd 0 0)))
    have hd₂0 : d₂ 0 0 = 1 := by simp [d₂, hd₁0 0 h0]
    have hg₁ : ∀ i j, AnalyticAt ℂ (fun p : ℂ × MPt => g₁ p.1 p.2 i j) (0, 0) := fun i j =>
      (((hd₁ 0 h0).pow 2).fun_inv (by simp [hd₁0 0 h0])).fun_mul (hA 0 h0 i j)
    have hg₂ : ∀ i j, AnalyticAt ℂ (fun p : ℂ × MPt => g₂ p.1 p.2 i j) (0, 0) := fun i j =>
      ((hd₂.pow 2).fun_inv (by simp [hd₂0])).fun_mul (hA 0 h0 i j)
    have hAn1 : AnalyticAt ℂ (fun ε => generationEinsteinTrace (g₁ ε) 0) 0 :=
      (j5_analyticAt_joint_curv g₁ 0 hg₁ (by simp [g₁, hd₁0 0 h0, hA0 0 h0, j5_metric_det_ne_zero])).2.comp
        (f := fun ε : ℂ => (ε, (0 : MPt))) (analyticAt_id.prod analyticAt_const)
    have hAn2 : AnalyticAt ℂ (fun ε => generationEinsteinTrace (g₂ ε) 0) 0 :=
      (j5_analyticAt_joint_curv g₂ 0 hg₂ (by simp [g₂, hd₂0, hA0 0 h0, j5_metric_det_ne_zero])).2.comp
        (f := fun ε : ℂ => (ε, (0 : MPt))) (analyticAt_id.prod analyticAt_const)
    refine ⟨hQ.1, ?_⟩
    have hshift : ampTaylorCoeff (fun ε => generationEinsteinTrace (g₂ ε) 0 - generationEinsteinTrace (g₁ ε) 0) (N + 1) =
        12 * γ := (hQ.2 0 h0).2
    rw [j5_ampTaylorCoeff_sub hAn2 hAn1 (N + 1)] at hshift
    dsimp only [γ, lamStar] at hshift ⊢
    linear_combination hshift
  · -- (3) Actual flat-residue §5 trial stage
    intro k P a E N p hTrial C R R' L g_trial
    have ⟨r_pt, r_dir, ρ₀, R_rad, d_trial, h55, hOpt, hClass, hCorr⟩ := hTrial
    have ⟨hP, hGraph, hLog, hDen, hFlatD, hCan, hSch0, hR_gt1, hTube⟩ := h55
    have hStage := hCan.2.2.2.2.2.2.2.2.2.1
    have hRawSym : ∀ ε x a₁ b₁, g_trial ε x a₁ b₁ = g_trial ε x b₁ a₁ :=
      hCan.2.2.2.2.2.2.2.2.2.2.2.1
    have hRawFlat : ∀ x ∈ Metric.ball (0 : MPt) r_pt, g_trial 0 x = FixedTangent.metric :=
      fun x hx => hCan.2.2.2.2.2.2.2.2.2.2.2.2.1 x hx (by rw [hFlatD x hx]; norm_num)
    have hr_pt : 0 < r_pt := hGraph.2.2.1
    have hg_an : ∀ x ∈ Metric.ball (0 : MPt) r_pt, ∀ i j,
        AnalyticAt ℂ (fun q : ℂ × MPt => g_trial q.1 q.2 i j) (0, x) := by
      intro x hx i j
      have hxR : x ∈ Metric.ball (0 : MPt) R.pointRadius := by rwa [hCan.1]
      exact (hStage.2.2.2.1 x hxR).2 i j
    refine ⟨?_, ?_, ?_⟩
    · -- (3a) Exact J.1 normal-tractor defect on g_trial with σ = 1
      refine ⟨r_pt, hr_pt, ?_, ?_, ?_⟩
      · intro x hx
        have hdet0 : (g_trial 0 x).det ≠ 0 := by
          rw [hRawFlat x hx]; exact j5_metric_det_ne_zero
        have hdet_an : AnalyticAt ℂ (fun ε : ℂ => (g_trial ε x).det) 0 :=
          (AnalyticMatrixInverse.analyticAt_det (fun q : ℂ × MPt => g_trial q.1 q.2)
            (hg_an x hx)).comp (f := fun ε : ℂ => (ε, x)) (analyticAt_id.prod analyticAt_const)
        have hdet_ev : ∀ᶠ ε in 𝓝 (0 : ℂ), (g_trial ε x).det ≠ 0 :=
          hdet_an.continuousAt.eventually_ne hdet0
        have han_ev : ∀ᶠ ε in 𝓝 (0 : ℂ), ∀ i j, AnalyticAt ℂ (fun y => g_trial ε y i j) x := by
          have hall : ∀ i j, ∀ᶠ ε in 𝓝 (0 : ℂ), AnalyticAt ℂ (fun y => g_trial ε y i j) x := by
            intro i j
            have hmem : ∀ᶠ q : ℂ × MPt in 𝓝 (0, x),
                AnalyticAt ℂ (fun p : ℂ × MPt => g_trial p.1 p.2 i j) q :=
              (hg_an x hx i j).eventually_analyticAt
            have hε : ∀ᶠ ε in 𝓝 (0 : ℂ),
                AnalyticAt ℂ (fun p : ℂ × MPt => g_trial p.1 p.2 i j) (ε, x) :=
              (continuousAt_id.prodMk continuousAt_const).eventually hmem
            exact hε.mono fun ε hε => hε.comp (analyticAt_const.prod analyticAt_id)
          exact Filter.eventually_all.2 fun i => Filter.eventually_all.2 fun j => hall i j
        filter_upwards [hdet_ev, han_ev] with ε hdetε hanε a₁ b₁
        exact j5_defect_sigma_one h54 (g_trial ε) x hanε hdetε
          (Filter.Eventually.of_forall fun y i j => hRawSym ε y i j) a₁ b₁
      · -- Raised middle slot [ε^(N+1)] = η^{mb} [ε^(N+1)] P^{trial,∘}_{ab}
        filter_upwards [Metric.ball_mem_nhds 0 hr_pt, hSch0] with x hx hSchx a₁ m
        have hdet0 : (g_trial 0 x).det ≠ 0 := by
          rw [hRawFlat x hx]; exact j5_metric_det_ne_zero
        have hdet_an : AnalyticAt ℂ (fun ε : ℂ => (g_trial ε x).det) 0 :=
          (AnalyticMatrixInverse.analyticAt_det (fun q : ℂ × MPt => g_trial q.1 q.2)
            (hg_an x hx)).comp (f := fun ε : ℂ => (ε, x)) (analyticAt_id.prod analyticAt_const)
        have hdet_ev : ∀ᶠ ε in 𝓝 (0 : ℂ), (g_trial ε x).det ≠ 0 :=
          hdet_an.continuousAt.eventually_ne hdet0
        have han_ev : ∀ᶠ ε in 𝓝 (0 : ℂ), ∀ i j, AnalyticAt ℂ (fun y => g_trial ε y i j) x := by
          refine Filter.eventually_all.2 fun i => Filter.eventually_all.2 fun j => ?_
          exact ((continuousAt_id.prodMk continuousAt_const).eventually
            (hg_an x hx i j).eventually_analyticAt).mono fun ε hε =>
              hε.comp (analyticAt_const.prod analyticAt_id)
        have hmu_ev : (fun ε => trMu (j1NormalTractorDefect (g_trial ε) (fun _ => 1) x (Pi.single a₁ 1)) m) =ᶠ[𝓝 (0 : ℂ)]
            fun ε => ∑ b : Index,
              (FixedTangent.metricInverse m b * generationTraceFreeSchouten (g_trial ε) x a₁ b +
                ((g_trial ε x)⁻¹ m b - FixedTangent.metricInverse m b) *
                  generationTraceFreeSchouten (g_trial ε) x a₁ b) := by
          filter_upwards [hdet_ev, han_ev] with ε hdetε hanε
          have hlow : ∀ b, j1LowerMu (g_trial ε x)
              (j1NormalTractorDefect (g_trial ε) (fun _ => 1) x (Pi.single a₁ 1)) b =
              generationTraceFreeSchouten (g_trial ε) x a₁ b := fun b =>
            (j5_defect_sigma_one h54 (g_trial ε) x hanε hdetε
              (Filter.Eventually.of_forall fun y i j => hRawSym ε y i j) a₁ b).2.1
          have hinv_mu : (g_trial ε x)⁻¹.mulVec
              (j1LowerMu (g_trial ε x) (j1NormalTractorDefect (g_trial ε) (fun _ => 1) x (Pi.single a₁ 1))) =
              trMu (j1NormalTractorDefect (g_trial ε) (fun _ => 1) x (Pi.single a₁ 1)) := by
            unfold j1LowerMu
            rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hdetε),
              Matrix.one_mulVec]
          rw [← hinv_mu]
          simp only [Matrix.mulVec, dotProduct]
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [hlow b]; ring
        have hinv_an : ∀ b, AnalyticAt ℂ (fun ε => (g_trial ε x)⁻¹ m b) 0 := fun b =>
          (AnalyticMatrixInverse.analyticAt_inverse_component
            (fun q : ℂ × MPt => g_trial q.1 q.2) (hg_an x hx) hdet0 m b).comp
            (f := fun ε : ℂ => (ε, x)) (analyticAt_id.prod analyticAt_const)
        have hP_an : ∀ b, AnalyticAt ℂ (fun ε => generationTraceFreeSchouten (g_trial ε) x a₁ b) 0 := fun b =>
          ((j5_analyticAt_joint_curv g_trial x (hg_an x hx) hdet0).1 a₁ b).comp
            (f := fun ε : ℂ => (ε, x)) (analyticAt_id.prod analyticAt_const)
        rw [j5_ampTaylorCoeff_congr hmu_ev (N + 1),
          j5_ampTaylorCoeff_sum Finset.univ _ (fun b _ =>
            (analyticAt_const.fun_mul (hP_an b)).fun_add
              (((hinv_an b).fun_sub analyticAt_const).fun_mul (hP_an b))) (N + 1)]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [j5_ampTaylorCoeff_add (analyticAt_const.fun_mul (hP_an b))
            (((hinv_an b).fun_sub analyticAt_const).fun_mul (hP_an b)) (N + 1),
          j5_ampTaylorCoeff_const_mul _ (hP_an b) (N + 1)]
        have h0_inv : (g_trial 0 x)⁻¹ m b - FixedTangent.metricInverse m b = 0 := by
          rw [hRawFlat x hx, j5_metric_inv, FixedTangent.metricInverse_eq_metric, sub_self]
        have hprod0 : jetTrunc (N + 1)
            (fun ε => ((g_trial ε x)⁻¹ m b - FixedTangent.metricInverse m b) *
              generationTraceFreeSchouten (g_trial ε) x a₁ b) = 0 :=
          hJC.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 N
            ((hinv_an b).fun_sub analyticAt_const) (hP_an b) h0_inv (hSchx a₁ b)
        have hcoeff0 : ampTaylorCoeff
            (fun ε => ((g_trial ε x)⁻¹ m b - FixedTangent.metricInverse m b) *
              generationTraceFreeSchouten (g_trial ε) x a₁ b) (N + 1) = 0 :=
          (hJC.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (N + 1) _).1 hprod0 (N + 1) le_rfl
        rw [hcoeff0, add_zero]
      · -- Spatial Taylor readout of A_m = ft3TrialSchoutenOf N g_trial (n + 2)
        have hFT3_out := hFT3 N
          { C with cauchy := fun i z q => jetTrunc (N + 1) (fun ε => finiteSourceState R.lift ε i z q) }
          R hStage hSch0
          (Filter.Eventually.of_forall fun q a₁ b₁ => hRawSym q.1 q.2 a₁ b₁)
          (Filter.eventually_of_mem (Metric.ball_mem_nhds 0 hr_pt) hRawFlat)
        have hdet00 : (g_trial 0 0).det ≠ 0 := by
          rw [hRawFlat 0 (Metric.mem_ball_self hr_pt)]; exact j5_metric_det_ne_zero
        have hnhds0 : ∀ᶠ q : ℂ × MPt in 𝓝 ((0 : ℂ), (0 : MPt)),
            (∀ i j, AnalyticAt ℂ (fun p : ℂ × MPt => g_trial p.1 p.2 i j) q) ∧
            (g_trial q.1 q.2).det ≠ 0 := by
          have ha : ∀ᶠ q : ℂ × MPt in 𝓝 ((0 : ℂ), (0 : MPt)),
              ∀ i j, AnalyticAt ℂ (fun p : ℂ × MPt => g_trial p.1 p.2 i j) q :=
            Filter.eventually_all.2 fun i => Filter.eventually_all.2 fun j =>
              (hg_an 0 (Metric.mem_ball_self hr_pt) i j).eventually_analyticAt
          have hd : ∀ᶠ q : ℂ × MPt in 𝓝 ((0 : ℂ), (0 : MPt)), (g_trial q.1 q.2).det ≠ 0 :=
            (AnalyticMatrixInverse.analyticAt_det (fun p : ℂ × MPt => g_trial p.1 p.2)
              (hg_an 0 (Metric.mem_ball_self hr_pt))).continuousAt.eventually_ne hdet00
          exact ha.and hd
        obtain ⟨δ, hδ, hBall0⟩ := Metric.mem_nhds_iff.1 hnhds0
        intro n A_m a₁ b₁ v
        have hread := (hFT3_out (n + 2) (by omega)).1 a₁ b₁ v
        rw [hread]
        refine j5_ampTaylorCoeff_congr ?_ (N + 1)
        refine Filter.eventually_of_mem (Metric.ball_mem_nhds (0 : ℂ) hδ) fun ε hε => ?_
        refine j5_ampTaylorCoeff_congr ?_ n
        have hcont : ContinuousAt (fun t : ℂ => t • v) 0 :=
          continuousAt_id.smul continuousAt_const
        have ht0 : ∀ᶠ t in 𝓝 (0 : ℂ), t • v ∈ Metric.ball (0 : MPt) δ :=
          hcont.eventually_mem (by rw [zero_smul]; exact Metric.ball_mem_nhds (0 : MPt) hδ)
        filter_upwards [ht0] with t ht
        have hpair : (ε, t • v) ∈ Metric.ball ((0 : ℂ), (0 : MPt)) δ := by
          rw [Metric.mem_ball, Prod.dist_eq]
          exact max_lt (Metric.mem_ball.1 hε) (Metric.mem_ball.1 ht)
        obtain ⟨han_pt, hdet_pt⟩ := hBall0 hpair
        exact (j5_defect_sigma_one h54 (g_trial ε) (t • v)
          (fun i j => (han_pt i j).comp (analyticAt_const.prod analyticAt_id))
          hdet_pt (Filter.Eventually.of_forall fun y i j => hRawSym ε y i j) a₁ b₁).2.1.symm
    · -- (3b) D.9 target-minus-source mismatch & clock mismatch on every overlap
      intro i j z hz
      have hun := j5_trialUnits_of_canonical hJC h55 i j z hz
      refine ⟨?_, ((hClock P a E N p hTrial).1 i j z hz).2.2.2.2⟩
      filter_upwards [hun] with ε hε
      have hI1_pt := hI1.1 ℂ P9Pt P9Pt
        (h5TrialPointMap L ε i j) (h5TrialState L ε j) (h5TrialState L ε i)
        (finiteSourceOpticalMatrix L ε i j) z
      exact ⟨hD9.2.1 L ε i j z hε.1 hε.2, hI1_pt.2.2.1, hI1_pt.2.2.2.1⟩
    · -- (3c) Common radius R_rad, cochain equalities, Hessian quotient class, o_m/L_m, and H5D9CorrectionAt
      have hD9eq : ∀ m, h5D9Cochain C R R_rad m = trialActualDefectCochain N R' m :=
        hD9.2.2.1 h55
      have hClkEq : ∀ m, h5TrialClockCochain C R R_rad m = trialActualDefectCochain N R' m := by
        intro m
        funext s t q
        by_cases hq : q ∈ p1p1Overlap R_rad s t
        · simp only [h5TrialClockCochain, ite_eq_left hq]
          apply j5_spatialHomogeneous_congr
          obtain ⟨δ, hδ, hT⟩ := hTube
          have hz := j5_zeroSky_in_overlap hOv hGraph.1 hR_gt1 hδ hT s t hq
          have hNear := (j5_trialFlatSkyPoint_continuous t (p1p1Coord s t q)).continuousAt.eventually_mem
            ((hGraph.1.2.1 (trialK5Chart t) (trialK5Chart s)).1.mem_nhds hz)
          filter_upwards [hNear] with x hx
          have he := ((hClock P a E N p hTrial).1 (trialK5Chart t) (trialK5Chart s)
            (trialFlatSkyPoint t (p1p1Coord s t q) x) hx).2.2.2.2
          change (-1 / 2 : ℂ) * ampTaylorCoeff
              (fun ε => h5TrialClockMismatch C R ε (trialK5Chart t) (trialK5Chart s)
                (trialFlatSkyPoint t (p1p1Coord s t q) x) 0) (N + 1) +
            (ft2Sign (trialK5Chart s) * x (wPivot s)) *
              ((-1 / 2 : ℂ) * ampTaylorCoeff
                (fun ε => h5TrialClockMismatch C R ε (trialK5Chart t) (trialK5Chart s)
                  (trialFlatSkyPoint t (p1p1Coord s t q) x) 1) (N + 1)) =
            trialActualDefectAtOrder N R' (trialK5Chart t) (trialK5Chart s)
              (trialFlatSkyPoint t (p1p1Coord s t q) x) 0 +
            (ft2Sign (trialK5Chart s) * x (wPivot s)) *
              trialActualDefectAtOrder N R' (trialK5Chart t) (trialK5Chart s)
                (trialFlatSkyPoint t (p1p1Coord s t q) x) 1
          rw [(he 0).2, (he 1).2]
        · simp only [h5TrialClockCochain, ite_eq_right hq]
          rfl
      have h55out := (h55thm.1 C d_trial R hP hGraph hLog hDen hFlatD hCan hSch0 hR_gt1 hTube).2
      refine ⟨R_rad, hR_gt1, fun m => ⟨hClkEq m, (hClkEq m).trans (hD9eq m).symm⟩, ?_, ?_⟩
      · intro n
        obtain ⟨_, hr_t, E_iso, hE_iso, hConn, hClsEq, hSymD, hInv, _⟩ := h55out n
        obtain ⟨hr_nc, hE_nc⟩ := hClass n
        have hOpEq : E_iso (Submodule.Quotient.mk (⟨trialActualDefectCochain N R' (n + 2), hr_t⟩ :
            wKernelCocycles R_rad (n + 2))) = (E.stage (N + 1) p).opticalClass (n + 2) :=
          (hE_nc E_iso hE_iso).1
        have hEqn : h5D9Cochain C R R_rad (n + 2) = trialActualDefectCochain N R' (n + 2) :=
          hD9eq (n + 2)
        have hEqSub : (⟨h5D9Cochain C R R_rad (n + 2), hEqn.symm ▸ hr_t⟩ :
            wKernelCocycles R_rad (n + 2)) = ⟨trialActualDefectCochain N R' (n + 2), hr_t⟩ :=
          Subtype.ext hEqn
        refine ⟨hEqn.symm ▸ hr_t, E_iso, hE_iso, ?_, ?_, ?_, ?_, ?_⟩
        · simpa [hEqn] using hConn
        · rw [hEqSub]; exact hClsEq
        · rw [hEqSub]; exact hOpEq
        · rw [hEqSub]; exact hSymD
        · intro Z
          have hz := hInv Z
          rw [hEqSub]
          exact ⟨hz.1, hz.2.1, hz.2.2.1⟩
      · have hFun : h5D9Cochain C R R_rad = trialActualDefectCochain N R' := funext hD9eq
        rw [hFun]
        exact hCorr

end ProjectiveTwistorEinsteinGerms.Cards

end
