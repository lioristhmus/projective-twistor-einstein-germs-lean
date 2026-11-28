module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_9_family_base_and_pt_step_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_tractor_const_data
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_tractor_linear
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_1_flat_transition_analytic_at
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_4_strict_step_tractor_affine_v2
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_7_strict_contact_multiplier_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_flat_charts_cocycle
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_flat_charts_contact
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_ft13_zero_seed_class_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_ft14_base_stage_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_ft14_light_stage_readout_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_ft14_step_jet_calculus_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_ft14_step_moser_graph_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_ft14_step_s1_unconditional_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_ft14_step_s4_of_zero_seed_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_ft14_step_s5_unconditional_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_ft14_step_s6_unconditional_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_ft14_step_tractor_affine_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_ft14_trial_schouten_zero_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_ft3_trial_schouten_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_ft5_nine_density_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_ideal_calculus
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_jet_coeff_basic
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_jet_lift
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_trunc_lift
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_trunc_residue
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_trunc_truncate
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_osgood
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Ring

/-!
# Proof of Block I-A Card A8a (`S_5_9_family_base_and_pt_step_v1_v1`)

Constructs:
1. The explicit `p`-uniform V2 bounded flat base stage `(strictFlatStageV2 0, strictFlatReadoutV2 (a.label p))`
   satisfying `IsFamilyUniformStageData P a a.base (1/16) 2 1 2 1` and `IsSec5BaseStage`;
2. The pointwise V2 strict single step for any `IsP59RepairPresentation P` and `p ∈ a.base`,
   using the general-presentation unconditional S-1, S-4, S-5, S-6, Moser, and V2 tractor cards,
   with zero Cartan witness `W` dependencies.
-/

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Matrix Filter Set
open scoped Topology BigOperators

private class P59BPHyp (P : Prop) : Prop where
  out : P

private abbrev C_4_2_tractor_const_data [h : P59BPHyp T_4_2_tractor_const_data] : T_4_2_tractor_const_data := h.out
private abbrev C_4_2_tractor_linear [h : P59BPHyp T_4_2_tractor_linear] : T_4_2_tractor_linear := h.out
private abbrev C_5_1_flat_transition_analytic_at [h : P59BPHyp T_5_1_flat_transition_analytic_at] : T_5_1_flat_transition_analytic_at := h.out
private abbrev C_5_4_strict_step_tractor_affine_v2 [h : P59BPHyp T_5_4_strict_step_tractor_affine_v2] : T_5_4_strict_step_tractor_affine_v2 := h.out
private abbrev C_5_7_strict_contact_multiplier_v1 [h : P59BPHyp T_5_7_strict_contact_multiplier_v1] : T_5_7_strict_contact_multiplier_v1 := h.out
private abbrev C_5_flat_charts_cocycle [h : P59BPHyp T_5_flat_charts_cocycle] : T_5_flat_charts_cocycle := h.out
private abbrev C_5_flat_charts_contact [h : P59BPHyp T_5_flat_charts_contact] : T_5_flat_charts_contact := h.out
private abbrev C_5_ft13_zero_seed_class_v1 [h : P59BPHyp T_5_ft13_zero_seed_class_v1] : T_5_ft13_zero_seed_class_v1 := h.out
private abbrev C_5_ft14_base_stage_v1 [h : P59BPHyp T_5_ft14_base_stage_v1] : T_5_ft14_base_stage_v1 := h.out
private abbrev C_5_ft14_light_stage_readout_v1 [h : P59BPHyp T_5_ft14_light_stage_readout_v1] : T_5_ft14_light_stage_readout_v1 := h.out
private abbrev C_5_ft14_step_jet_calculus_v1 [h : P59BPHyp T_5_ft14_step_jet_calculus_v1] : T_5_ft14_step_jet_calculus_v1 := h.out
private abbrev C_5_ft14_step_moser_graph_v1 [h : P59BPHyp T_5_ft14_step_moser_graph_v1] : T_5_ft14_step_moser_graph_v1 := h.out
private abbrev C_5_ft14_step_s1_unconditional_v1 [h : P59BPHyp T_5_ft14_step_s1_unconditional_v1] : T_5_ft14_step_s1_unconditional_v1 := h.out
private abbrev C_5_ft14_step_s4_of_zero_seed_v1 [h : P59BPHyp T_5_ft14_step_s4_of_zero_seed_v1] : T_5_ft14_step_s4_of_zero_seed_v1 := h.out
private abbrev C_5_ft14_step_s5_unconditional_v1 [h : P59BPHyp T_5_ft14_step_s5_unconditional_v1] : T_5_ft14_step_s5_unconditional_v1 := h.out
private abbrev C_5_ft14_step_s6_unconditional_v1 [h : P59BPHyp T_5_ft14_step_s6_unconditional_v1] : T_5_ft14_step_s6_unconditional_v1 := h.out
private abbrev C_5_ft14_step_tractor_affine_v1 [h : P59BPHyp T_5_ft14_step_tractor_affine_v1] : T_5_ft14_step_tractor_affine_v1 := h.out
private abbrev C_5_ft14_trial_schouten_zero_v1 [h : P59BPHyp T_5_ft14_trial_schouten_zero_v1] : T_5_ft14_trial_schouten_zero_v1 := h.out
private abbrev C_5_ft3_trial_schouten_v1 [h : P59BPHyp T_5_ft3_trial_schouten_v1] : T_5_ft3_trial_schouten_v1 := h.out
private abbrev C_5_ft5_nine_density_v1 [h : P59BPHyp T_5_ft5_nine_density_v1] : T_5_ft5_nine_density_v1 := h.out
private abbrev C_5_ideal_calculus [h : P59BPHyp T_5_ideal_calculus] : T_5_ideal_calculus := h.out
private abbrev C_5_jet_coeff_basic [h : P59BPHyp T_5_jet_coeff_basic] : T_5_jet_coeff_basic := h.out
private abbrev C_5_jet_lift [h : P59BPHyp T_5_jet_lift] : T_5_jet_lift := h.out
private abbrev C_6_jet_trunc_lift [h : P59BPHyp T_6_jet_trunc_lift] : T_6_jet_trunc_lift := h.out
private abbrev C_6_jet_trunc_residue [h : P59BPHyp T_6_jet_trunc_residue] : T_6_jet_trunc_residue := h.out
private abbrev C_6_jet_trunc_truncate [h : P59BPHyp T_6_jet_trunc_truncate] : T_6_jet_trunc_truncate := h.out
private abbrev C_holo_osgood [h : P59BPHyp T_holo_osgood] : T_holo_osgood := h.out

/-! ## Section 2: Explicit flat-case standard tractor bundle and parallel transport -/

/-- The flat standard tractor connection action `u ↦ trConn lam η 0 k u` (zero Christoffels). -/
private def strictFlatConnVec (lam : ℂ) (k : Point) (u : Fin 6 → ℂ) : Fin 6 → ℂ :=
  trVec (-metricPair FixedTangent.metric k (trMu u))
    (((lam / 6) * u 0 + u 5) • k)
    (-(lam / 6) * metricPair FixedTangent.metric k (trMu u))

/-- The 6×6 matrix of `strictFlatConnVec lam k` in the standard basis of `ℂ⁶`. -/
private def strictFlatConnMat (lam : ℂ) (k : Point) : Matrix (Fin 6) (Fin 6) ℂ :=
  Matrix.of fun l m => strictFlatConnVec lam k (Pi.single m 1) l

/-- Exact parallel transport `exp(-t A) = 1 - t A + (t^2 / 2) A^2` of the flat standard tractor
connection along a null line with velocity `k` (where `A^3 = 0`). -/
private def strictFlatTractorTransport (lam : ℂ) (k : Point) (t : ℂ) : Matrix (Fin 6) (Fin 6) ℂ :=
  1 - t • strictFlatConnMat lam k +
    (t ^ 2 / 2) • (strictFlatConnMat lam k * strictFlatConnMat lam k)

/-- The flat ray tuple equipped with the true contact multiplier `k5Multiplier`, canonical flat
tractor metric `trFormMatAt metric`, canonical section `trI (ε * Λ)`, affine ray `(trX, trTheta k)`,
and exact flat standard tractor parallel transport. -/
private def strictFlatRaw (Λ ε : ℂ) : RayTuple K5Chart :=
  (fun _ => Set.univ, k5Overlap, k5Transition, fun _ z => k5AlphaCLM z, k5Multiplier,
    fun _ _ _ _ => ((false, false), 0),
    fun i j z => strictFlatTractorTransport (ε * Λ) (ft2RayDir i z) (ft2HitTime i j z),
    fun _ _ => trFormMatAt FixedTangent.metric,
    fun _ _ => trI (ε * Λ),
    fun _ _ => trX,
    fun i z => trTheta (ft2RayDir i z))

/-- The flat readout with the strict canonical standard tractor bundle. -/
private def strictFlatReadout (Λ : ℂ) : SourceStageReadout where
  pointRadius := 1
  directionRadius := 2
  lift := { ft2Lift with raw := strictFlatRaw Λ }
  rayDomain := fun _ _ => Set.univ

/-- The flat contact stage at arbitrary jet order `N`. -/
private def strictFlatStage (N : ℕ) : GenerationStage N where
  chart := fun _ => Set.univ
  overlap := k5Overlap
  point := fun i j z d => algebraMap ℂ _ (k5Transition i j z d)
  graph := fun i x q => algebraMap ℂ _ (ft2FlatScalar i x q)
  logCoeff := 0
  trialCauchy := fun _ _ => ![1, 0]
  cauchy := fun _ _ => ![1, 0]
  density := 1
  trialDefect := 0
  trialSchouten := 0
  opticalClass := 0
  trialRecord := 0
  scalarBeforeConstantCorrection := 0
  densityBeforeConstantCorrection := 1

/-! ## Section 3: Algebraic and analytic properties of the flat tractor transport -/

private theorem strictFlat_residue_jetTrunc0 (f : ℂ → ℂ) :
    residue 0 (jetTrunc 0 f) = f 0 := by
  have h0 : jetTrunc 0 f = algebraMap ℂ (JetAlgebra 0) (f 0) := by
    unfold jetTrunc jetTruncPoly ampTaylorCoeff
    simp [AdjoinRoot.algebraMap_eq]
  rw [h0]
  exact (residue 0).commutes (f 0)

private theorem strictFlat_christoffel_zero (x v μ : Point) :
    christoffelAction (fun _ => FixedTangent.metric) x v μ = 0 := by
  funext m
  simp only [christoffelAction, Pi.zero_apply]
  refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
  have hc : connection (fun _ => FixedTangent.metric)
      (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (fun _ => FixedTangent.metric))
      x a b m = 0 := by
    simp [connection, metricFirst, CoordinateCurvature.lowerConnection, coordPartial]
    exact congrFun (Matrix.mulVec_zero _) m
  rw [hc, zero_mul, zero_mul]

private theorem strictFlat_trConn_eq (lam : ℂ) (x k : Point) (u : Fin 6 → ℂ) :
    trConn lam (fun _ => FixedTangent.metric) x k u = strictFlatConnVec lam k u := by
  unfold trConn strictFlatConnVec
  rw [strictFlat_christoffel_zero, zero_add]

private theorem strictFlat_connMat_mulVec [P59BPHyp T_4_2_tractor_linear] (lam : ℂ) (k : Point) (u : Fin 6 → ℂ) :
    (strictFlatConnMat lam k).mulVec u = strictFlatConnVec lam k u := by
  funext l
  rw [← strictFlat_trConn_eq lam 0 k u, C_4_2_tractor_linear.2.2.2.2.1]
  simp only [Matrix.mulVec, dotProduct, strictFlatConnMat, Matrix.of_apply]
  exact Finset.sum_congr rfl fun m _ => by rw [strictFlat_trConn_eq lam 0 k]

private theorem strictFlat_connMat_smul [P59BPHyp T_4_2_tractor_linear] (lam c : ℂ) (k : Point) :
    strictFlatConnMat lam (c • k) = c • strictFlatConnMat lam k := by
  ext l m
  simp only [strictFlatConnMat, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  rw [← strictFlat_trConn_eq lam 0 (c • k), ← strictFlat_trConn_eq lam 0 k,
    (C_4_2_tractor_linear.2.2.2.1 lam (fun _ => FixedTangent.metric) 0 k 0
      (Pi.single m 1) 0 c).2.2.2]
  rfl

private theorem strictFlat_connVec_zero [P59BPHyp T_4_2_tractor_linear] (lam : ℂ) (k : Point) :
    strictFlatConnVec lam k 0 = 0 := by
  rw [← strictFlat_connMat_mulVec, Matrix.mulVec_zero]

private theorem strictFlat_connVec_trI [P59BPHyp T_4_2_tractor_const_data] (lam : ℂ) (k : Point) :
    strictFlatConnVec lam k (trI lam) = 0 := by
  have h1 := C_4_2_tractor_const_data.1 1 (-lam / 6) 0
  unfold strictFlatConnVec trI
  rw [h1.1, h1.2.1, h1.2.2]
  have hmp : metricPair FixedTangent.metric k 0 = 0 := by simp [metricPair]
  have hsc : (lam / 6) * 1 + -lam / 6 = 0 := by ring
  rw [hmp, hsc, neg_zero, mul_zero, zero_smul]
  funext l
  unfold trVec
  split_ifs <;> rfl

private theorem strictFlat_connVec_trTheta [P59BPHyp T_4_2_tractor_const_data] (lam : ℂ) (k : Point)
    (hnull : metricPair FixedTangent.metric k k = 0) :
    strictFlatConnVec lam k (trTheta k) = 0 := by
  have h1 := C_4_2_tractor_const_data.1 0 0 k
  unfold strictFlatConnVec trTheta
  rw [h1.1, h1.2.1, h1.2.2, hnull]
  funext l
  unfold trVec
  split_ifs <;> simp

private theorem strictFlat_connVec_trX [P59BPHyp T_4_2_tractor_const_data] (lam : ℂ) (k : Point) :
    strictFlatConnVec lam k trX = trTheta k := by
  have h1 := C_4_2_tractor_const_data.1 0 1 0
  unfold strictFlatConnVec trX trTheta
  rw [h1.1, h1.2.1, h1.2.2]
  have hmp : metricPair FixedTangent.metric k 0 = 0 := by simp [metricPair]
  rw [hmp]
  simp

private theorem strictFlat_connMat_cube [P59BPHyp T_4_2_tractor_const_data] [P59BPHyp T_4_2_tractor_linear] (lam : ℂ) (k : Point)
    (hnull : metricPair FixedTangent.metric k k = 0) :
    strictFlatConnMat lam k * strictFlatConnMat lam k * strictFlatConnMat lam k = 0 := by
  have hvec : ∀ u : Fin 6 → ℂ,
      (strictFlatConnMat lam k).mulVec
        ((strictFlatConnMat lam k).mulVec ((strictFlatConnMat lam k).mulVec u)) = 0 := by
    intro u
    rw [strictFlat_connMat_mulVec, strictFlat_connMat_mulVec, strictFlat_connMat_mulVec]
    have h1 := C_4_2_tractor_const_data.1
      (-metricPair FixedTangent.metric k (trMu u))
      (-(lam / 6) * metricPair FixedTangent.metric k (trMu u))
      (((lam / 6) * u 0 + u 5) • k)
    have hmp1 : metricPair FixedTangent.metric k (((lam / 6) * u 0 + u 5) • k) = 0 := by
      simp only [metricPair, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]
      rw [show dotProduct k (FixedTangent.metric.mulVec k) = 0 from hnull, mul_zero]
    have hA2 : strictFlatConnVec lam k (strictFlatConnVec lam k u) =
        (-(lam / 3) * metricPair FixedTangent.metric k (trMu u)) • trTheta k := by
      unfold strictFlatConnVec
      rw [h1.1, h1.2.1, h1.2.2, hmp1]
      funext l
      simp only [Pi.smul_apply, smul_eq_mul, trTheta, trVec]
      split_ifs <;> ring
    rw [hA2, ← strictFlat_connMat_mulVec, Matrix.mulVec_smul, strictFlat_connMat_mulVec,
      strictFlat_connVec_trTheta lam k hnull, smul_zero]
  ext l m
  have h1 : (strictFlatConnMat lam k * strictFlatConnMat lam k * strictFlatConnMat lam k).mulVec
      (Pi.single m 1) l = 0 := by
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    exact congrFun (hvec (Pi.single m 1)) l
  simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using h1

private theorem strictFlat_connMat_skew [P59BPHyp T_4_2_tractor_const_data] [P59BPHyp T_4_2_tractor_linear] (lam : ℂ) (k : Point) :
    (strictFlatConnMat lam k).transpose * trFormMatAt FixedTangent.metric =
      -(trFormMatAt FixedTangent.metric * strictFlatConnMat lam k) := by
  have hbil : ∀ u v : Fin 6 → ℂ,
      trFormAt FixedTangent.metric (strictFlatConnVec lam k u) v +
        trFormAt FixedTangent.metric u (strictFlatConnVec lam k v) = 0 := by
    intro u v
    have hu := C_4_2_tractor_const_data.1
      (-metricPair FixedTangent.metric k (trMu u))
      (-(lam / 6) * metricPair FixedTangent.metric k (trMu u))
      (((lam / 6) * u 0 + u 5) • k)
    have hv := C_4_2_tractor_const_data.1
      (-metricPair FixedTangent.metric k (trMu v))
      (-(lam / 6) * metricPair FixedTangent.metric k (trMu v))
      (((lam / 6) * v 0 + v 5) • k)
    have hmp_l : ∀ (a : ℂ) (w : Point),
        metricPair FixedTangent.metric (a • k) w = a * metricPair FixedTangent.metric k w :=
      fun a w => by simp [metricPair, smul_dotProduct, smul_eq_mul]
    have hmp_r : ∀ (a : ℂ) (w : Point),
        metricPair FixedTangent.metric w (a • k) = a * metricPair FixedTangent.metric k w := by
      intro a w
      simp only [metricPair, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]
      congr 1
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => ?_
      rw [FixedTangent.metric_symmetric b c]; ring
    unfold trFormAt strictFlatConnVec
    rw [hu.1, hu.2.1, hu.2.2, hv.1, hv.2.1, hv.2.2, hmp_l, hmp_r]
    ring
  ext l m
  have h := hbil (Pi.single l 1) (Pi.single m 1)
  rw [← strictFlat_connMat_mulVec, ← strictFlat_connMat_mulVec,
    ← C_4_2_tractor_linear.2.1, ← C_4_2_tractor_linear.2.1] at h
  have h1 : bundleForm (trFormMatAt FixedTangent.metric)
      ((strictFlatConnMat lam k).mulVec (Pi.single l 1)) (Pi.single m 1) =
      ((strictFlatConnMat lam k).transpose * trFormMatAt FixedTangent.metric) l m := by
    simp only [bundleForm, dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.transpose_apply,
      Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have h2 : bundleForm (trFormMatAt FixedTangent.metric)
      (Pi.single l 1) ((strictFlatConnMat lam k).mulVec (Pi.single m 1)) =
      (trFormMatAt FixedTangent.metric * strictFlatConnMat lam k) l m := by
    simp only [bundleForm, dotProduct, Matrix.mulVec, Matrix.mul_apply,
      Pi.single_apply, ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [h1, h2] at h
  simp only [Matrix.neg_apply]
  linear_combination h

private theorem strictFlat_transport_preserves_H [P59BPHyp T_4_2_tractor_const_data] [P59BPHyp T_4_2_tractor_linear] (lam : ℂ) (k : Point) (t : ℂ)
    (hnull : metricPair FixedTangent.metric k k = 0) :
    (strictFlatTractorTransport lam k t).transpose * trFormMatAt FixedTangent.metric *
      strictFlatTractorTransport lam k t = trFormMatAt FixedTangent.metric := by
  unfold strictFlatTractorTransport
  set A := strictFlatConnMat lam k
  set H := trFormMatAt FixedTangent.metric
  have hA3 : A * A * A = 0 := strictFlat_connMat_cube lam k hnull
  have h3l : A * (A * A) = 0 := by rw [← Matrix.mul_assoc, hA3]
  have hA4 : A * A * (A * A) = 0 := by
    calc A * A * (A * A) = (A * A * A) * A := by simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hA3, Matrix.zero_mul]
  have hskew : A.transpose * H = -(H * A) := strictFlat_connMat_skew lam k
  have hskew2 : (A * A).transpose * H = H * (A * A) := by
    calc (A * A).transpose * H = A.transpose * (A.transpose * H) := by
          rw [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = A.transpose * (-(H * A)) := by rw [hskew]
      _ = -((A.transpose * H) * A) := by simp only [Matrix.mul_neg, Matrix.mul_assoc]
      _ = -(-(H * A) * A) := by rw [hskew]
      _ = H * (A * A) := by simp only [Matrix.neg_mul, neg_neg, Matrix.mul_assoc]
  have hLHS : (1 - t • A + (t ^ 2 / 2) • (A * A)).transpose * H =
      H * (1 + t • A + (t ^ 2 / 2) • (A * A)) := by
    simp only [Matrix.transpose_add, Matrix.transpose_sub, Matrix.transpose_one,
      Matrix.transpose_smul, Matrix.add_mul, Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul,
      hskew, hskew2, smul_neg, sub_neg_eq_add, Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul]
  rw [hLHS, Matrix.mul_assoc]
  have hprod : (1 + t • A + (t ^ 2 / 2) • (A * A)) *
      (1 - t • A + (t ^ 2 / 2) • (A * A)) = 1 := by
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_sub,
      Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul,
      hA3, h3l, hA4, smul_zero]
    ext a b
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.zero_apply, smul_eq_mul]
    ring
  rw [hprod, Matrix.mul_one]

private theorem strictFlat_transport_mul [P59BPHyp T_4_2_tractor_const_data] [P59BPHyp T_4_2_tractor_linear] (lam : ℂ) (k : Point) (s t : ℂ)
    (hnull : metricPair FixedTangent.metric k k = 0) :
    strictFlatTractorTransport lam k s * strictFlatTractorTransport lam k t =
      strictFlatTractorTransport lam k (s + t) := by
  unfold strictFlatTractorTransport
  set A := strictFlatConnMat lam k
  have hA3 : A * A * A = 0 := strictFlat_connMat_cube lam k hnull
  have h3l : A * (A * A) = 0 := by rw [← Matrix.mul_assoc, hA3]
  have hA4 : A * A * (A * A) = 0 := by
    calc A * A * (A * A) = (A * A * A) * A := by simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hA3, Matrix.zero_mul]
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub,
    Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul,
    hA3, h3l, hA4, smul_zero]
  ext a b
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.zero_apply, smul_eq_mul]
  ring

private theorem strictFlat_transport_smul [P59BPHyp T_4_2_tractor_linear] (lam c : ℂ) (k : Point) (t : ℂ) :
    strictFlatTractorTransport lam (c • k) t = strictFlatTractorTransport lam k (c * t) := by
  ext a b
  simp only [strictFlatTractorTransport, strictFlat_connMat_smul, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  ring

private theorem strictFlat_transport_trI [P59BPHyp T_4_2_tractor_const_data] [P59BPHyp T_4_2_tractor_linear] (lam : ℂ) (k : Point) (t : ℂ) :
    (strictFlatTractorTransport lam k t).mulVec (trI lam) = trI lam := by
  simp only [strictFlatTractorTransport, Matrix.add_mulVec, Matrix.sub_mulVec,
    Matrix.one_mulVec, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec,
    strictFlat_connMat_mulVec, strictFlat_connVec_trI, strictFlat_connVec_zero,
    smul_zero, sub_zero, add_zero]

private theorem strictFlat_transport_trTheta [P59BPHyp T_4_2_tractor_const_data] [P59BPHyp T_4_2_tractor_linear] (lam : ℂ) (k : Point) (t : ℂ)
    (hnull : metricPair FixedTangent.metric k k = 0) :
    (strictFlatTractorTransport lam k t).mulVec (trTheta k) = trTheta k := by
  simp only [strictFlatTractorTransport, Matrix.add_mulVec, Matrix.sub_mulVec,
    Matrix.one_mulVec, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec,
    strictFlat_connMat_mulVec, strictFlat_connVec_trTheta lam k hnull, strictFlat_connVec_zero,
    smul_zero, sub_zero, add_zero]

private theorem strictFlat_transport_trX [P59BPHyp T_4_2_tractor_const_data] [P59BPHyp T_4_2_tractor_linear] (lam : ℂ) (k : Point) (t : ℂ)
    (hnull : metricPair FixedTangent.metric k k = 0) :
    (strictFlatTractorTransport lam k t).mulVec trX = trX - t • trTheta k := by
  simp only [strictFlatTractorTransport, Matrix.add_mulVec, Matrix.sub_mulVec,
    Matrix.one_mulVec, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec,
    strictFlat_connMat_mulVec, strictFlat_connVec_trX,
    strictFlat_connVec_trTheta lam k hnull, smul_zero, add_zero]

private theorem strictFlat_transport_hasDerivAt [P59BPHyp T_4_2_tractor_const_data] [P59BPHyp T_4_2_tractor_linear] [P59BPHyp T_5_ft14_step_jet_calculus_v1] (lam : ℂ) (k : Point) (t : ℂ)
    (hnull : metricPair FixedTangent.metric k k = 0) (u : Fin 6 → ℂ) :
    HasDerivAt (fun s => (strictFlatTractorTransport lam k s).mulVec u)
      (-strictFlatConnVec lam k ((strictFlatTractorTransport lam k t).mulVec u)) t := by
  refine C_5_ft14_step_jet_calculus_v1.2.1.1 fun l => ?_
  set A := strictFlatConnMat lam k
  have hA3 : A * A * A = 0 := strictFlat_connMat_cube lam k hnull
  have hfun : (fun s => (strictFlatTractorTransport lam k s).mulVec u l) =
      fun s => u l - s * A.mulVec u l + (s ^ 2 / 2) * (A * A).mulVec u l := funext fun s => by
    change ((1 - s • A + (s ^ 2 / 2) • (A * A)).mulVec u) l = _
    simp only [Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
      Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  rw [hfun]
  have hd1 : HasDerivAt (fun s : ℂ => u l - s * A.mulVec u l) (-(A.mulVec u l)) t := by
    simpa only [one_mul] using ((hasDerivAt_id' t).mul_const (A.mulVec u l)).const_sub (u l)
  have hd2 : HasDerivAt (fun s : ℂ => (s ^ 2 / 2) * (A * A).mulVec u l)
      (t * (A * A).mulVec u l) t := by
    have hp : HasDerivAt (fun s : ℂ => s ^ 2 / 2) t t := by
      have h := (hasDerivAt_pow 2 t).div_const (2 : ℂ)
      convert h using 1
      ring
    exact hp.mul_const ((A * A).mulVec u l)
  have hval : (-strictFlatConnVec lam k ((strictFlatTractorTransport lam k t).mulVec u)) l =
      -(A.mulVec u l) + t * (A * A).mulVec u l := by
    rw [Pi.neg_apply, ← strictFlat_connMat_mulVec]
    change -(A.mulVec ((1 - t • A + (t ^ 2 / 2) • (A * A)).mulVec u) l) = _
    simp only [Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
      Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_mulVec,
      ← Matrix.mul_assoc, hA3, Matrix.zero_mulVec, smul_zero, add_zero,
      Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [hval]
  exact hd1.add hd2

private theorem strictFlat_ray_deriv (i : K5Chart) (z : P9Pt) (t : ℂ) :
    deriv (ft2RayPoint i z) t = ft2RayDir i z := by
  have h := ((hasDerivAt_id' t).smul_const (ft2RayDir i z)).const_add (ft2RayBase i z)
  rw [one_smul] at h
  exact h.deriv

private theorem strictFlat_rayDir_ne_zero [P59BPHyp T_4_2_tractor_const_data] (i : K5Chart) (z : P9Pt) :
    trTheta (ft2RayDir i z) ≠ 0 := by
  intro h0
  have hcomp := congrFun h0 (trIdx (p1Other i.2, p1Other i.1))
  have hmu : trMu (trTheta (ft2RayDir i z)) = ft2RayDir i z :=
    (C_4_2_tractor_const_data.1 0 0 (ft2RayDir i z)).2.2
  have hv : ft2RayDir i z (p1Other i.2, p1Other i.1) = 0 := by
    have := congrFun hmu (p1Other i.2, p1Other i.1)
    simpa [trMu, hcomp] using this.symm
  rcases i with ⟨_ | _, _ | _⟩ <;>
    simp [ft2RayDir, ft2Coord, ft2Sign, p1Hat, p1Other] at hv

private theorem strictFlat_hitTime_self [P59BPHyp T_5_flat_charts_cocycle] (i : K5Chart) (z : P9Pt) :
    ft2HitTime i i z = 0 := by
  have htr : k5Transition i i z = z := (C_5_flat_charts_cocycle.1 i z).2.1
  unfold ft2HitTime ft2RayPoint
  rw [htr, zero_smul, add_zero]
  rcases i with ⟨_ | _, _ | _⟩ <;> simp [ft2RayBase, ft2Coord, p1Hat, p1Other]

private theorem strictFlat_hitTime_cocycle [P59BPHyp T_5_flat_charts_cocycle] [P59BPHyp T_5_ft14_base_stage_v1] [P59BPHyp T_5_ft14_step_jet_calculus_v1] (i j l : K5Chart) (z : P9Pt)
    (hij : z ∈ k5Overlap i j) (hjl : k5Transition i j z ∈ k5Overlap j l) :
    ft2HitTime i l z =
      ft2HitTime i j z + k5Multiplier i j z * ft2HitTime j l (k5Transition i j z) := by
  have hil : z ∈ k5Overlap i l := (C_5_flat_charts_cocycle.2.2.1 i j l z hij hjl).1
  have hcomp : k5Transition j l (k5Transition i j z) = k5Transition i l z :=
    (C_5_flat_charts_cocycle.2.2.1 i j l z hij hjl).2.1
  have hdummyP : GenerationPresentation :=
    ⟨Equiv.refl _, fun _ w => w, fun _ w => w, fun _ _ => False,
      fun _ _ _ _ _ => 0, fun _ _ _ _ => 0⟩
  have hdummyA : OriginalInputRep :=
    ⟨⟨1, 1, fun _ => 0⟩, ⟨1, 1, fun _ => 0⟩⟩
  have hdummyIn : GenerationInput 0 :=
    ⟨Set.univ, {Fin.elim0}, fun _ => 0, fun _ => hdummyA, fun _ _ => 1, fun _ _ => 1⟩
  have hbase := C_5_ft14_base_stage_v1.1 hdummyP hdummyIn Fin.elim0
  have hland : ∀ a b : K5Chart, ∀ w ∈ k5Overlap a b,
      ft2RayPoint a w (ft2HitTime a b w) = ft2RayPoint b (k5Transition a b w) 0 := by
    intro a b w hw
    have hL := (hbase.1.1.1.2.2.1.2.2.2.2.2 a b w hw).2.2.2.2.1
    funext idx
    have heq := congrArg (residue 0) (hL idx)
    rw [strictFlat_residue_jetTrunc0, strictFlat_residue_jetTrunc0] at heq
    exact heq
  have h1 := hland i j z hij
  have h2 := hland j l (k5Transition i j z) hjl
  have h3 := hland i l z hil
  rw [hcomp] at h2
  have hmul : ft2RayDir j (k5Transition i j z) = k5Multiplier i j z • ft2RayDir i z :=
    C_5_ft14_step_jet_calculus_v1.2.2.2.2.2.1 i j z hij
  have hpt : ft2RayPoint i z (ft2HitTime i l z) =
      ft2RayPoint i z (ft2HitTime i j z +
        k5Multiplier i j z * ft2HitTime j l (k5Transition i j z)) := by
    calc ft2RayPoint i z (ft2HitTime i l z)
        = ft2RayPoint l (k5Transition i l z) 0 := h3
      _ = ft2RayPoint j (k5Transition i j z) (ft2HitTime j l (k5Transition i j z)) := h2.symm
      _ = ft2RayPoint j (k5Transition i j z) 0 +
            ft2HitTime j l (k5Transition i j z) • ft2RayDir j (k5Transition i j z) := by
            simp [ft2RayPoint]
      _ = ft2RayPoint i z (ft2HitTime i j z) +
            ft2HitTime j l (k5Transition i j z) • (k5Multiplier i j z • ft2RayDir i z) := by
            rw [← h1, hmul]
      _ = ft2RayPoint i z (ft2HitTime i j z +
            k5Multiplier i j z * ft2HitTime j l (k5Transition i j z)) := by
            simp only [ft2RayPoint, smul_smul, add_assoc, ← add_smul]
            congr 2; ring
  have hcoord := congrFun hpt (p1Other i.2, p1Other i.1)
  have hb0 : ft2RayBase i z (p1Other i.2, p1Other i.1) = 0 := by
    rcases i with ⟨_ | _, _ | _⟩ <;> simp [ft2RayBase, ft2Coord, p1Hat, p1Other]
  have hd0 : ft2RayDir i z (p1Other i.2, p1Other i.1) = ft2Sign i := by
    rcases i with ⟨_ | _, _ | _⟩ <;> simp [ft2RayDir, ft2Coord, ft2Sign, p1Hat, p1Other]
  have hs0 : ft2Sign i ≠ 0 := by rcases i with ⟨_ | _, _ | _⟩ <;> simp [ft2Sign]
  simp only [ft2RayPoint, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hb0, zero_add, hd0] at hcoord
  exact mul_right_cancel₀ hs0 hcoord

private theorem strictFlat_k5Overlap_open (i j : K5Chart) : IsOpen (k5Overlap i j) := by
  have part (p : Prop) (v : Fin 5) : IsOpen {z : P9Pt | p → z v ≠ 0} := by
    by_cases h : p
    · simpa only [h, true_implies] using
        (isOpen_ne_fun (continuous_apply v) continuous_const : IsOpen {z : P9Pt | z v ≠ 0})
    · simp [h]
  exact (part (i.1 ≠ j.1) 4).inter (part (i.2 ≠ j.2) 2)

private theorem strictFlat_k5Multiplier_analyticAt (i j : K5Chart) {z : P9Pt}
    (hz : z ∈ k5Overlap i j) :
    AnalyticAt ℂ (fun v : ℂ × P9Pt => k5Multiplier i j v.2) (0, z) := by
  have hp : ∀ m : Fin 5, AnalyticAt ℂ (fun v : ℂ × P9Pt => v.2 m) (0, z) := fun m =>
    AnalyticAt.comp (g := fun w : P9Pt => w m) (f := Prod.snd)
      ((ContinuousLinearMap.proj m : P9Pt →L[ℂ] ℂ).analyticAt z) analyticAt_snd
  unfold k5Multiplier
  refine AnalyticAt.fun_mul ?_ ?_
  · by_cases h1 : i.1 = j.1
    · simp only [h1, ↓reduceIte]; exact analyticAt_const
    · simp only [h1, ↓reduceIte]; exact (hp 4).fun_inv (hz.1 h1)
  · by_cases h2 : i.2 = j.2
    · simp only [h2, ↓reduceIte]; exact analyticAt_const
    · simp only [h2, ↓reduceIte]; exact (hp 2).fun_inv (hz.2 h2)

private theorem strictFlat_hitTime_analyticAt [P59BPHyp T_5_1_flat_transition_analytic_at] (i j : K5Chart) {z : P9Pt}
    (hz : z ∈ k5Overlap i j) :
    AnalyticAt ℂ (fun v : ℂ × P9Pt => ft2HitTime i j v.2) (0, z) := by
  have htr : AnalyticAt ℂ (k5Transition i j) z :=
    C_5_1_flat_transition_analytic_at i j (strictFlat_k5Overlap_open i j) subset_rfl z hz
  have hcoord : ∀ {a b c d : P9Pt → ℂ} {w : P9Pt},
      AnalyticAt ℂ a w → AnalyticAt ℂ b w → AnalyticAt ℂ c w → AnalyticAt ℂ d w →
      ∀ u : Index, AnalyticAt ℂ (fun y => ft2Coord j (a y) (b y) (c y) (d y) u) w := by
    intro a b c d w ha hb hc hd u
    unfold ft2Coord
    split_ifs <;> assumption
  have hbase : AnalyticAt ℂ (fun w : P9Pt => ft2RayBase j w (p1Other i.2, p1Other i.1))
      (k5Transition i j z) := by
    have hp : ∀ m : Fin 5, AnalyticAt ℂ (fun w : P9Pt => w m) (k5Transition i j z) := fun m =>
      (ContinuousLinearMap.proj m : P9Pt →L[ℂ] ℂ).analyticAt _
    unfold ft2RayBase
    exact hcoord ((hp 0).fun_add ((hp 4).fun_mul (hp 3))) (hp 1) (hp 3).fun_neg analyticAt_const _
  have heq : (fun v : ℂ × P9Pt => ft2HitTime i j v.2) =
      fun v => ft2Sign i * ft2RayBase j (k5Transition i j v.2) (p1Other i.2, p1Other i.1) := by
    funext v; unfold ft2HitTime ft2RayPoint; simp only [zero_smul, add_zero]
  rw [heq]
  exact analyticAt_const.fun_mul
    (AnalyticAt.comp (g := fun w => ft2RayBase j w (p1Other i.2, p1Other i.1))
      (f := fun v : ℂ × P9Pt => k5Transition i j v.2) hbase
      (AnalyticAt.comp (g := k5Transition i j) (f := Prod.snd) htr analyticAt_snd))

private theorem strictFlat_rayDir_analyticAt (i : K5Chart) (z : P9Pt) (a : Index) :
    AnalyticAt ℂ (fun v : ℂ × P9Pt => ft2RayDir i v.2 a) (0, z) := by
  have hp : ∀ m : Fin 5, AnalyticAt ℂ (fun v : ℂ × P9Pt => v.2 m) (0, z) := fun m =>
    AnalyticAt.comp (g := fun w : P9Pt => w m) (f := Prod.snd)
      ((ContinuousLinearMap.proj m : P9Pt →L[ℂ] ℂ).analyticAt z) analyticAt_snd
  have heq : (fun v : ℂ × P9Pt => ft2RayDir i v.2 a) =
      fun v => ft2Sign i * ft2Coord i (v.2 2 * v.2 4) (-v.2 4) (-v.2 2) 1 a := funext fun _ => by
    simp [ft2RayDir]
  rw [heq]
  refine analyticAt_const.fun_mul ?_
  unfold ft2Coord
  split_ifs
  · exact (hp 2).fun_mul (hp 4)
  · exact (hp 4).fun_neg
  · exact (hp 2).fun_neg
  · exact analyticAt_const

private theorem strictFlat_connMat_analyticAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {lam : E → ℂ} {k : E → Point} {p : E}
    (hlam : AnalyticAt ℂ lam p) (hk : ∀ a : Index, AnalyticAt ℂ (fun v => k v a) p)
    (l m : Fin 6) :
    AnalyticAt ℂ (fun v => strictFlatConnMat (lam v) (k v) l m) p := by
  have hmp : ∀ u : Fin 6 → ℂ,
      AnalyticAt ℂ (fun v => metricPair FixedTangent.metric (k v) (trMu u)) p := fun u => by
    have e : (fun v => metricPair FixedTangent.metric (k v) (trMu u)) =
        fun v => ∑ a : Index, k v a * FixedTangent.metric.mulVec (trMu u) a := funext fun v => rfl
    rw [e]
    exact Finset.analyticAt_fun_sum Finset.univ fun a _ => (hk a).fun_mul analyticAt_const
  unfold strictFlatConnMat strictFlatConnVec trVec
  simp only [Matrix.of_apply]
  split_ifs
  · exact (hmp (Pi.single m 1)).fun_neg
  · exact ((hlam.div_const).fun_neg).fun_mul (hmp (Pi.single m 1))
  · exact (((hlam.div_const).fun_mul analyticAt_const).fun_add analyticAt_const).fun_mul
      (hk (trUnIdx l))

private theorem strictFlat_transport_analyticAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {lam : E → ℂ} {k : E → Point} {t : E → ℂ} {p : E}
    (hlam : AnalyticAt ℂ lam p) (hk : ∀ a : Index, AnalyticAt ℂ (fun v => k v a) p)
    (ht : AnalyticAt ℂ t p) (a b : Fin 6) :
    AnalyticAt ℂ (fun v => strictFlatTractorTransport (lam v) (k v) (t v) a b) p := by
  have hA := fun l m => strictFlat_connMat_analyticAt hlam hk l m
  have hA2 : AnalyticAt ℂ (fun v => (strictFlatConnMat (lam v) (k v) *
      strictFlatConnMat (lam v) (k v)) a b) p :=
    Finset.analyticAt_fun_sum Finset.univ fun c _ => (hA a c).fun_mul (hA c b)
  have e : (fun v => strictFlatTractorTransport (lam v) (k v) (t v) a b) =
      fun v => (1 : Matrix (Fin 6) (Fin 6) ℂ) a b -
        t v * strictFlatConnMat (lam v) (k v) a b +
        (t v ^ 2 / 2) * (strictFlatConnMat (lam v) (k v) *
          strictFlatConnMat (lam v) (k v)) a b := funext fun _ => by
    simp [strictFlatTractorTransport]
  rw [e]
  exact (analyticAt_const.fun_sub (ht.fun_mul (hA a b))).fun_add
    (((ht.pow 2).div_const).fun_mul hA2)

/-! ## Section 4: Flat-case non-vacuity verification for all clauses of M1 and M2 -/

private theorem strictFlatReadout_density_eq (Λ ε : ℂ) (i : K5Chart) (z : P9Pt) :
    sourceRayDensity (strictFlatReadout Λ).lift ε i z = fun _ => 1 := rfl

private theorem strictFlatReadout_affineOffset (Λ ε : ℂ) (i : K5Chart) (z : P9Pt) (t : ℂ) :
    sourceReadoutAffineOffset (strictFlatReadout Λ) ε i z t = t := by
  simp [sourceReadoutAffineOffset, generationAffineDisplacement, sourceRayDensity,
    strictFlatReadout, ft2Lift, ft2Fund]

private theorem strictFlatReadout_affineOffset_eq (Λ ε : ℂ) (i : K5Chart) (z : P9Pt) :
    sourceReadoutAffineOffset (strictFlatReadout Λ) ε i z = fun t => t :=
  funext fun t => strictFlatReadout_affineOffset Λ ε i z t

private theorem strictFlatReadout_position (Λ ε : ℂ) (i : K5Chart) (z : P9Pt) (t : ℂ) :
    sourceReadoutPosition (strictFlatReadout Λ) ε i z t = trX + t • trTheta (ft2RayDir i z) := by
  simp only [sourceReadoutPosition, strictFlatReadout_affineOffset]
  rfl

private theorem strictFlatReadout_position_eq (Λ ε : ℂ) (i : K5Chart) (z : P9Pt) :
    sourceReadoutPosition (strictFlatReadout Λ) ε i z =
      fun s => trX + s • trTheta (ft2RayDir i z) :=
  funext fun s => strictFlatReadout_position Λ ε i z s

/-- M2 non-vacuity at arbitrary jet order `N` and arbitrary `Λ : ℂ`. -/
private theorem strictFlatReadout_contact_at_order [P59BPHyp T_5_flat_charts_cocycle] [P59BPHyp T_5_flat_charts_contact] [P59BPHyp T_5_ft14_step_jet_calculus_v1] (N : ℕ) (Λ : ℂ) :
    IsStrictSourceContactMultiplier (strictFlatStage N) (strictFlatReadout Λ) := by
  have hJetOne := C_5_ft14_step_jet_calculus_v1.1.2.2.2.2.1
  refine ⟨fun i j z hz => ⟨strictFlat_k5Multiplier_analyticAt i j hz, rfl⟩,
    fun i j z hz v => ?_, fun i z _ => ?_, fun i j l z hij _ hjl => ?_⟩
  · simp only [strictFlatReadout, strictFlatRaw]
    have hct := (C_5_flat_charts_contact.1 i j z hz).2 v
    simp_rw [hct]
  · simp only [strictFlatReadout, strictFlatRaw, (C_5_flat_charts_cocycle.1 i z).2.2, hJetOne]
  · simp only [strictFlatReadout, strictFlatRaw,
      (C_5_flat_charts_cocycle.2.2.1 i j l z hij hjl).2.2]

/-- M1 selected-tractor non-vacuity at arbitrary jet order `N` and arbitrary `Λ : ℂ`. -/
private theorem strictFlatReadout_selected_at_order [P59BPHyp T_4_2_tractor_const_data] [P59BPHyp T_4_2_tractor_linear] [P59BPHyp T_5_ft14_step_jet_calculus_v1] (N : ℕ) (Λ : ℂ) :
    IsStrictSourceSelectedTractor Λ (strictFlatStage N) (strictFlatReadout Λ) := by
  have hJetZero := C_5_ft14_step_jet_calculus_v1.1.2.2.2.1
  have hJetOne := C_5_ft14_step_jet_calculus_v1.1.2.2.2.2.1
  have hNull : ∀ i z, metricPair FixedTangent.metric (ft2RayDir i z) (ft2RayDir i z) = 0 :=
    C_5_ft14_step_jet_calculus_v1.2.2.2.2.1
  refine ⟨?_, ?_⟩
  · intro i z _
    have hI_pair : ∀ ε u, bundleForm (trFormMatAt FixedTangent.metric) (trI (ε * Λ)) u =
        trFormAt FixedTangent.metric (trI (ε * Λ)) u := fun ε u =>
      C_4_2_tractor_linear.2.1 FixedTangent.metric (trI (ε * Λ)) u
    have hIY : ∀ ε, bundleForm (trFormMatAt FixedTangent.metric) (trI (ε * Λ)) trX = 1 := by
      intro ε
      rw [hI_pair]
      have h1 := C_4_2_tractor_const_data.1 1 (-(ε * Λ) / 6) 0
      have h2 := C_4_2_tractor_const_data.1 0 1 0
      unfold trFormAt trI trX
      rw [h1.1, h1.2.1, h1.2.2, h2.1, h2.2.1, h2.2.2]
      simp [metricPair]
    have hIT : ∀ ε, bundleForm (trFormMatAt FixedTangent.metric) (trI (ε * Λ))
        (trTheta (ft2RayDir i z)) = 0 := by
      intro ε
      rw [hI_pair]
      have h1 := C_4_2_tractor_const_data.1 1 (-(ε * Λ) / 6) 0
      have h2 := C_4_2_tractor_const_data.1 0 0 (ft2RayDir i z)
      unfold trFormAt trI trTheta
      rw [h1.1, h1.2.1, h1.2.2, h2.1, h2.2.1, h2.2.2]
      simp [metricPair]
    have hII : ∀ ε, bundleForm (trFormMatAt FixedTangent.metric) (trI (ε * Λ)) (trI (ε * Λ)) =
        -(ε * Λ) / 3 := by
      intro ε
      rw [hI_pair]
      have h1 := C_4_2_tractor_const_data.1 1 (-(ε * Λ) / 6) 0
      unfold trFormAt trI
      rw [h1.1, h1.2.1, h1.2.2]
      simp only [metricPair, Matrix.mulVec_zero, dotProduct_zero, add_zero]
      ring
    have hIp : ∀ (ε t : ℂ), bundleForm (trFormMatAt FixedTangent.metric) (trI (ε * Λ))
        (trX + t • trTheta (ft2RayDir i z)) = 1 := by
      intro ε t
      rw [hI_pair,
        (C_4_2_tractor_linear.1 FixedTangent.metric trX (t • trTheta (ft2RayDir i z))
          (trI (ε * Λ)) 0).2.2.1,
        (C_4_2_tractor_linear.1 FixedTangent.metric (trTheta (ft2RayDir i z)) 0
          (trI (ε * Λ)) t).2.2.2,
        ← hI_pair, ← hI_pair, hIY, hIT, mul_zero, add_zero]
    have hdpos : ∀ (t : ℂ), deriv (fun s : ℂ => trX + s • trTheta (ft2RayDir i z)) t =
        trTheta (ft2RayDir i z) := fun t => by
      have h := ((hasDerivAt_id' t).smul_const (trTheta (ft2RayDir i z))).const_add trX
      rw [one_smul] at h
      exact h.deriv
    refine ⟨isOpen_univ, isPreconnected_univ, Set.mem_univ 0, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [strictFlatReadout_affineOffset, hJetZero]
    · simp [strictFlatReadout, strictFlatRaw, hIY, hJetOne]
    · simp [strictFlatReadout, strictFlatRaw, hIT, hJetZero]
    · simp [strictFlatReadout, strictFlatRaw, hII]
    · simp only [strictFlatReadout_position]
      simp [strictFlatStage, strictFlatReadout, strictFlatRaw, sourceRayDensity,
        ft2Lift, hIY, hJetOne]
    · simp only [strictFlatReadout_position]
      simp [strictFlatStage, strictFlatReadout, strictFlatRaw, sourceRayDensity,
        ft2Lift, hdpos, hIT, hJetZero]
    · intro t _
      refine ⟨analyticAt_const, fun q r => ?_, one_ne_zero, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · fin_cases q <;> fin_cases r
        · exact analyticAt_const
        · exact analyticAt_snd
        · exact analyticAt_const
        · exact analyticAt_const
      · have hdet : (ft2Fund t).det = 1 := by simp [ft2Fund, Matrix.det_fin_two_of]
        simp [strictFlatReadout, ft2Lift, hdet, hJetOne]
      · intro q
        have hstate : ∀ ε, finiteSourceState (strictFlatReadout Λ).lift ε i z = ![1, 0] := by
          intro ε; ext s; fin_cases s <;>
            simp [finiteSourceState, opticalCauchyJet, strictFlatReadout, ft2Lift, Function.comp_def]
        have hcau : ∀ ε, opticalCauchyJet (sourceRayDensity (strictFlatReadout Λ).lift ε i z) t =
            ![1, 0] := by
          intro ε; ext s; fin_cases s <;>
            simp [opticalCauchyJet, strictFlatReadout_density_eq]
        simp only [hstate, hcau]
        dsimp only [strictFlatReadout, ft2Lift]
        fin_cases q <;> simp [ft2Fund, Matrix.mulVec, dotProduct]
      · have hd : ∀ ε, deriv (sourceReadoutAffineOffset (strictFlatReadout Λ) ε i z) t = 1 := by
          intro ε; simp only [strictFlatReadout_affineOffset_eq, deriv_id'']
        simp only [hd]
        simp [sourceRayDensity, strictFlatReadout, ft2Lift]
      · simp only [strictFlatReadout_position]
        simp [strictFlatReadout, strictFlatRaw, sourceRayDensity, ft2Lift, hIp]
      · simp only [strictFlatReadout_position, strictFlatReadout_density_eq]
        simp [strictFlatReadout, strictFlatRaw, hdpos, hIT]
      · simp only [strictFlatReadout_position_eq]
        simp [strictFlatReadout, strictFlatRaw, hdpos, hIT, hJetZero]
  · intro i z _
    have hHsym : (trFormMatAt FixedTangent.metric).transpose = trFormMatAt FixedTangent.metric :=
      C_4_2_tractor_const_data.2.2.2.1 FixedTangent.metric (by
        ext a b; exact FixedTangent.metric_symmetric b a)
    have hmdet : FixedTangent.metric.det ≠ 0 := by
      have h := congrArg Matrix.det FixedTangent.metric_mul_self
      rw [Matrix.det_mul, Matrix.det_one] at h
      intro h0; rw [h0, zero_mul] at h; exact zero_ne_one h
    have hHdet : (trFormMatAt FixedTangent.metric).det ≠ 0 :=
      C_4_2_tractor_const_data.2.2.2.2.1 FixedTangent.metric hmdet
    have hYY : bundleForm (trFormMatAt FixedTangent.metric) trX trX = 0 := by
      rw [C_4_2_tractor_linear.2.1]
      have h1 := C_4_2_tractor_const_data.1 0 1 0
      unfold trFormAt trX; rw [h1.1, h1.2.1, h1.2.2]; simp [metricPair]
    have hYT : bundleForm (trFormMatAt FixedTangent.metric) trX (trTheta (ft2RayDir i z)) = 0 := by
      rw [C_4_2_tractor_linear.2.1]
      have h1 := C_4_2_tractor_const_data.1 0 1 0
      have h2 := C_4_2_tractor_const_data.1 0 0 (ft2RayDir i z)
      unfold trFormAt trX trTheta; rw [h1.1, h1.2.1, h1.2.2, h2.1, h2.2.1, h2.2.2]
      simp [metricPair]
    have hTT : bundleForm (trFormMatAt FixedTangent.metric)
        (trTheta (ft2RayDir i z)) (trTheta (ft2RayDir i z)) = 0 := by
      rw [C_4_2_tractor_linear.2.1]
      have h2 := C_4_2_tractor_const_data.1 0 0 (ft2RayDir i z)
      unfold trFormAt trTheta; rw [h2.1, h2.2.1, h2.2.2, hNull i z]; ring
    refine ⟨fun a b => by
      simp only [strictFlatReadout, strictFlatRaw]
      have he := congrFun (congrFun hHsym b) a
      simp only [Matrix.transpose_apply] at he
      rw [he],
      hHdet,
      by simp [strictFlatReadout, strictFlatRaw, hYY, hJetZero],
      by simp [strictFlatReadout, strictFlatRaw, hYT, hJetZero],
      strictFlat_rayDir_ne_zero i z,
      by simp [strictFlatReadout, strictFlatRaw, hTT, hJetZero],
      fun a b => rfl,
      fun q => rfl,
      fun q => rfl,
      fun q => by
        simp only [strictFlatReadout, strictFlatRaw, ft2Lift, one_pow, one_smul,
          strictFlat_ray_deriv]⟩

/-- M1 affine-overlap and parallel-transport non-vacuity at arbitrary `N` and `Λ : ℂ`. -/
private theorem strictFlatReadout_affine_at_order [P59BPHyp T_4_2_tractor_const_data] [P59BPHyp T_4_2_tractor_linear] [P59BPHyp T_5_flat_charts_cocycle] [P59BPHyp T_5_ft14_base_stage_v1] [P59BPHyp T_5_ft14_step_jet_calculus_v1] (N : ℕ) (Λ : ℂ) :
    IsStrictSourceAffineOverlap Λ (strictFlatStage N) (strictFlatReadout Λ) := by
  have hNull : ∀ i z, metricPair FixedTangent.metric (ft2RayDir i z) (ft2RayDir i z) = 0 :=
    C_5_ft14_step_jet_calculus_v1.2.2.2.2.1
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i j z hz
    refine ⟨by
        simp only [strictFlatReadout_affineOffset]
        simp [strictFlatReadout, strictFlatRaw, ft2Lift, sourceRayDensity,
          generationAffineDisplacement, ft2Fund],
      fun q => ⟨?_, ?_⟩⟩
    · simp only [strictFlatReadout_position]
      dsimp only [strictFlatReadout, strictFlatRaw, ft2Lift]
      have hact : ∀ ε,
          (strictFlatTractorTransport (ε * Λ) (ft2RayDir i z) (ft2HitTime i j z)).mulVec
            (trX + ft2HitTime i j z • trTheta (ft2RayDir i z)) = trX := fun ε => by
        rw [Matrix.mulVec_add, Matrix.mulVec_smul,
          strictFlat_transport_trX _ _ _ (hNull i z),
          strictFlat_transport_trTheta _ _ _ (hNull i z)]
        abel
      simp_rw [hact]
    · dsimp only [strictFlatReadout, strictFlatRaw, ft2Lift]
      have hmul : ft2RayDir j (k5Transition i j z) = k5Multiplier i j z • ft2RayDir i z :=
        C_5_ft14_step_jet_calculus_v1.2.2.2.2.2.1 i j z hz
      have hm0 : k5Multiplier i j z ≠ 0 := by
        unfold k5Multiplier
        refine mul_ne_zero ?_ ?_
        · by_cases h1 : i.1 = j.1
          · simp [h1]
          · simp only [h1, ↓reduceIte]; exact inv_ne_zero (hz.1 h1)
        · by_cases h2 : i.2 = j.2
          · simp [h2]
          · simp only [h2, ↓reduceIte]; exact inv_ne_zero (hz.2 h2)
      have hact : ∀ ε,
          (strictFlatTractorTransport (ε * Λ) (ft2RayDir i z) (ft2HitTime i j z)).mulVec
            (trTheta (ft2RayDir i z)) q =
          (k5Multiplier i j z)⁻¹ * trTheta (ft2RayDir j (k5Transition i j z)) q := by
        intro ε
        rw [strictFlat_transport_trTheta _ _ _ (hNull i z), hmul]
        have hth : trTheta (k5Multiplier i j z • ft2RayDir i z) q =
            k5Multiplier i j z * trTheta (ft2RayDir i z) q := by
          unfold trTheta trVec; split_ifs <;> simp
        rw [hth]
        field_simp [hm0]
      simp_rw [hact]
  · intro i j z _
    refine ⟨fun a b => by
        simp only [strictFlatReadout, strictFlatRaw,
          strictFlat_transport_preserves_H _ _ _ (hNull i z)],
      fun q => by
        simp only [strictFlatReadout, strictFlatRaw, strictFlat_transport_trI],
      ⟨fun ε t => strictFlatTractorTransport (ε * Λ) (ft2RayDir i z) t, ?_, fun a b => rfl⟩⟩
    refine ⟨fun t _ a b => strictFlat_transport_analyticAt
        (lam := fun p : ℂ × ℂ => p.1 * Λ) (k := fun _ : ℂ × ℂ => ft2RayDir i z)
        (t := fun p : ℂ × ℂ => p.2)
        (analyticAt_fst.fun_mul analyticAt_const) (fun _ => analyticAt_const) analyticAt_snd a b,
      Filter.Eventually.of_forall fun ε => by
        simp [strictFlatTractorTransport],
      fun t _ => Filter.Eventually.of_forall fun p u => by
        simp only [strictFlatReadout, ft2Lift, strictFlat_ray_deriv, strictFlat_trConn_eq]
        exact strictFlat_transport_hasDerivAt (p.1 * Λ) (ft2RayDir i z) p.2 (hNull i z) u⟩
  · intro i z _ a b
    simp only [strictFlatReadout, strictFlatRaw, strictFlat_hitTime_self,
      strictFlatTractorTransport, zero_smul, sub_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, zero_div, add_zero]
  · intro i j l z hij _ hjl a b
    dsimp only [strictFlatReadout, strictFlatRaw]
    have hmul : ft2RayDir j (k5Transition i j z) = k5Multiplier i j z • ft2RayDir i z :=
      C_5_ft14_step_jet_calculus_v1.2.2.2.2.2.1 i j z hij
    have hcoc : ∀ ε,
        strictFlatTractorTransport (ε * Λ) (ft2RayDir j (k5Transition i j z))
            (ft2HitTime j l (k5Transition i j z)) *
          strictFlatTractorTransport (ε * Λ) (ft2RayDir i z) (ft2HitTime i j z) =
        strictFlatTractorTransport (ε * Λ) (ft2RayDir i z) (ft2HitTime i l z) := fun ε => by
      rw [hmul, strictFlat_transport_smul, strictFlat_transport_mul _ _ _ _ (hNull i z),
        add_comm, ← strictFlat_hitTime_cocycle i j l z hij hjl]
    simp_rw [hcoc]

/-- Combined M1 + M2 non-vacuity at arbitrary jet order `N` and arbitrary `Λ : ℂ`. -/
private theorem strictFlatReadout_strict_at_order [P59BPHyp T_4_2_tractor_const_data] [P59BPHyp T_4_2_tractor_linear] [P59BPHyp T_5_flat_charts_cocycle] [P59BPHyp T_5_flat_charts_contact] [P59BPHyp T_5_ft14_base_stage_v1] [P59BPHyp T_5_ft14_step_jet_calculus_v1] (N : ℕ) (Λ : ℂ) :
    IsStrictSourceContactMultiplier (strictFlatStage N) (strictFlatReadout Λ) ∧
    IsStrictSourceSelectedTractor Λ (strictFlatStage N) (strictFlatReadout Λ) ∧
    IsStrictSourceAffineOverlap Λ (strictFlatStage N) (strictFlatReadout Λ) :=
  ⟨strictFlatReadout_contact_at_order N Λ,
   strictFlatReadout_selected_at_order N Λ,
   strictFlatReadout_affine_at_order N Λ⟩

/-- Non-vacuity of the full strict corrected source stage predicate at the flat base stage `N = 0`,
for arbitrary `Λ : ℂ` and arbitrary `a : OriginalInputRep`, together with amplitude analyticity
and marked readout metric. -/
private theorem strictFlatReadout_isStrictCorrectedSourceStage [P59BPHyp T_4_2_tractor_const_data] [P59BPHyp T_4_2_tractor_linear] [P59BPHyp T_5_1_flat_transition_analytic_at] [P59BPHyp T_5_flat_charts_cocycle] [P59BPHyp T_5_flat_charts_contact] [P59BPHyp T_5_ft14_base_stage_v1] [P59BPHyp T_5_ft14_step_jet_calculus_v1] (Λ : ℂ) (a : OriginalInputRep) :
    IsStrictCorrectedSourceStage Λ a ft2BaseStage (strictFlatReadout Λ) ∧
    IsAnalyticSourceReadout ft2BaseStage (strictFlatReadout Λ) ∧
    IsSec5ReadoutMarked 0 (strictFlatReadout Λ) := by
  let hdummyP : GenerationPresentation :=
    ⟨Equiv.refl _, fun _ w => w, fun _ w => w, fun _ _ => False,
      fun _ _ _ _ _ => 0, fun _ _ _ _ => 0⟩
  let hdummyIn : GenerationInput 0 :=
    ⟨Set.univ, {Fin.elim0}, fun _ => Λ, fun _ => a, fun _ _ => 1, fun _ _ => 1⟩
  have hbase := C_5_ft14_base_stage_v1.1 hdummyP hdummyIn Fin.elim0
  have hbaseCorr : IsCorrectedSourceStage Λ a ft2BaseStage ft2Readout := hbase.1.1
  have hbaseAn : IsAnalyticSourceReadout ft2BaseStage ft2Readout := C_5_ft14_base_stage_v1.2.2.1
  have hbaseMk : IsSec5ReadoutMarked 0 ft2Readout := C_5_ft14_base_stage_v1.2.1
  have hstrict0 := strictFlatReadout_strict_at_order 0 Λ
  have hstageEq : strictFlatStage 0 = ft2BaseStage := rfl
  rw [hstageEq] at hstrict0
  have hSR : IsSourceStageReadout ft2BaseStage (strictFlatReadout Λ) := hbaseCorr.1
  have hOpt : IsRawFiniteOpticalReadout ft2BaseStage (strictFlatReadout Λ).pointRadius
      (strictFlatReadout Λ).directionRadius (strictFlatReadout Λ).lift
      (strictFlatReadout Λ).rayDomain := by
    refine ⟨hbaseCorr.2.1.1, hbaseCorr.2.1.2.1, fun i j z _ q => ?_⟩
    have hdef : ∀ ε, finiteSourceOpticalDefect (strictFlatReadout Λ).lift ε i j z q = 0 := by
      intro ε
      have hstate : ∀ l w, finiteSourceState (strictFlatReadout Λ).lift ε l w = ![1, 0] := by
        intro l w; ext s; fin_cases s <;>
          simp [finiteSourceState, opticalCauchyJet, strictFlatReadout, ft2Lift, Function.comp_def]
      simp only [finiteSourceOpticalDefect, finiteSourceOpticalMatrix, hstate]
      dsimp only [strictFlatReadout, strictFlatRaw, ft2Lift]
      rw [← Matrix.mulVec_mulVec]
      fin_cases q <;> simp [ft2Fund, dotProduct]
    simp only [hdef, C_5_ft14_step_jet_calculus_v1.1.2.2.2.1]
  have hCorr : IsCorrectedSourceStage Λ a ft2BaseStage (strictFlatReadout Λ) :=
    ⟨hSR, hOpt, hstrict0.2.1.1, hstrict0.2.2.1,
      hbaseCorr.2.2.2.2.1, hbaseCorr.2.2.2.2.2.1, hbaseCorr.2.2.2.2.2.2⟩
  have hAn : IsAnalyticSourceReadout ft2BaseStage (strictFlatReadout Λ) := by
    refine ⟨hbaseAn.1, hbaseAn.2.1, hbaseAn.2.2.1, hbaseAn.2.2.2.1, hbaseAn.2.2.2.2.1,
      fun i j z hz => ⟨(hbaseAn.2.2.2.2.2.1 i j z hz).1,
        strictFlat_k5Multiplier_analyticAt i j hz,
        fun q r => strictFlat_transport_analyticAt
          (analyticAt_fst.fun_mul analyticAt_const)
          (strictFlat_rayDir_analyticAt i z)
          (strictFlat_hitTime_analyticAt i j hz) q r⟩,
      fun i z _ q => ⟨fun _ => analyticAt_const, ?_, analyticAt_const, ?_⟩⟩
    · simp only [strictFlatReadout, strictFlatRaw]
      unfold trI trVec
      split_ifs
      · exact analyticAt_const
      · exact (analyticAt_fst.fun_mul analyticAt_const).fun_neg.div_const
      · exact analyticAt_const
    · simp only [strictFlatReadout, strictFlatRaw]
      unfold trTheta trVec
      split_ifs
      · exact analyticAt_const
      · exact analyticAt_const
      · exact strictFlat_rayDir_analyticAt i z (trUnIdx q)
  exact ⟨⟨hCorr, hstrict0.1, hstrict0.2.1, hstrict0.2.2⟩, hAn, hbaseMk⟩

/-! ## Section 3: V2 forgetful lemmas and bounded flat base stage (`D_5_4_strict_source_tractor_v2`) -/

private theorem strictCorrectedSourceStageV2_to_v1 {N : ℕ} {Λ : ℂ} {a : OriginalInputRep}
    {C : GenerationStage N} {R : SourceStageReadout}
    (h : IsStrictCorrectedSourceStageV2 Λ a C R) :
    IsStrictCorrectedSourceStage Λ a C R :=
  ⟨h.1, h.2.1.1, h.2.2.1.1, h.2.2.2.1⟩

private theorem strictCorrectedSourceStageV2_to_legacy {N : ℕ} {Λ : ℂ} {a : OriginalInputRep}
    {C : GenerationStage N} {R : SourceStageReadout}
    (h : IsStrictCorrectedSourceStageV2 Λ a C R) :
    IsCorrectedSourceStage Λ a C R :=
  h.1

private theorem strictSec5ExecutionTranscriptV2_to_v1 {k : ℕ} {P : GenerationPresentation}
    {a : GenerationInput k} {E : Sec5ExecutionTranscript k}
    (h : HasStrictSec5ExecutionTranscriptV2 P a E) :
    HasStrictSec5ExecutionTranscript P a E :=
  ⟨h.1, fun p hp N =>
    ⟨strictCorrectedSourceStageV2_to_v1 (h.2 p hp N).1, (h.2 p hp N).2.1.1⟩⟩

private theorem fncTranscriptSupplyStrictAV2_to_v1 (h : FNCTranscriptSupplyStrictAV2) :
    FNCTranscriptSupplyStrictA := by
  obtain ⟨P, hP, hOps, hFam⟩ := h
  refine ⟨P, hP, hOps, fun k a ha => ?_⟩
  obtain ⟨E, hE, hAn, hMk⟩ := hFam k a ha
  exact ⟨E, strictSec5ExecutionTranscriptV2_to_v1 hE, hAn, hMk⟩


/-- Bounded flat contact stage at jet order `N` on the paired tube `k5Tube (1/16) 2`. -/
private def strictFlatStageV2 (N : ℕ) : GenerationStage N :=
  { strictFlatStage N with
    chart := fun _ => k5Tube (1 / 16 : ℝ) 2
    overlap := supplementTubeOverlap (1 / 16 : ℝ) 2 }

/-- Bounded flat canonical standard tractor readout on `Metric.ball (0 : ℂ) (3/16)` with
`pointRadius = 1` and `directionRadius = 2`, guaranteeing `ft2RayPoint i z t ∈ ball 0 1` for
all `z ∈ k5Tube (1/16) 2` and `t ∈ ball 0 (3/16)`. -/
private def strictFlatReadoutV2 (Λ : ℂ) : SourceStageReadout :=
  { strictFlatReadout Λ with
    rayDomain := fun _ _ => Metric.ball (0 : ℂ) (3 / 16 : ℝ) }

private theorem strictFlat_k5Tube_open (δ R : ℝ) : IsOpen (k5Tube δ R) := by
  have hlt : ∀ (q : Fin 5) (c : ℝ), IsOpen {z : P9Pt | ‖z q‖ < c} := fun q c =>
    isOpen_lt (continuous_norm.comp (continuous_apply q)) continuous_const
  exact (hlt 0 δ).inter ((hlt 1 δ).inter ((hlt 3 δ).inter ((hlt 2 R).inter (hlt 4 R))))

private theorem strictFlat_supplementTubeOverlap_open [P59BPHyp T_5_1_flat_transition_analytic_at] (δ R : ℝ) (i j : K5Chart) :
    IsOpen (supplementTubeOverlap δ R i j) := by
  rw [isOpen_iff_mem_nhds]
  intro z hz
  have h1 : k5Tube δ R ∈ 𝓝 z := (strictFlat_k5Tube_open δ R).mem_nhds hz.1
  have h2 : k5Overlap i j ∈ 𝓝 z := (strictFlat_k5Overlap_open i j).mem_nhds hz.2.1
  have hcont : ContinuousAt (k5Transition i j) z :=
    (C_5_1_flat_transition_analytic_at i j (strictFlat_k5Overlap_open i j) subset_rfl z hz.2.1).continuousAt
  have h3 : k5Transition i j ⁻¹' k5Tube δ R ∈ 𝓝 z :=
    hcont.preimage_mem_nhds ((strictFlat_k5Tube_open δ R).mem_nhds hz.2.2)
  exact Filter.mem_of_superset (Filter.inter_mem h1 (Filter.inter_mem h2 h3))
    fun _ hw => ⟨hw.1, hw.2.1, hw.2.2⟩

private theorem strictFlat_rayBase_norm_lt {i : K5Chart} {z : P9Pt}
    (hz : z ∈ k5Tube (1 / 16 : ℝ) 2) : ‖ft2RayBase i z‖ < 3 / 16 := by
  rw [pi_norm_lt_iff (by norm_num)]
  intro u
  unfold ft2RayBase ft2Coord
  split_ifs
  · calc ‖z 0 + z 4 * z 3‖ ≤ ‖z 0‖ + ‖z 4‖ * ‖z 3‖ := by
          simpa [norm_mul] using norm_add_le (z 0) (z 4 * z 3)
      _ < 3 / 16 := by nlinarith [hz.1, hz.2.2.1, hz.2.2.2.2, norm_nonneg (z 3), norm_nonneg (z 4)]
  · linarith [hz.2.1]
  · rw [norm_neg]; linarith [hz.2.2.1]
  · norm_num

private theorem strictFlat_rayDir_norm_lt {i : K5Chart} {z : P9Pt}
    (hz : z ∈ k5Tube (1 / 16 : ℝ) 2) : ‖ft2RayDir i z‖ < 4 := by
  have hsg : ‖ft2Sign i‖ = 1 := by unfold ft2Sign; split_ifs <;> norm_num
  rw [ft2RayDir, norm_smul, hsg, one_mul, pi_norm_lt_iff (by norm_num)]
  intro u
  unfold ft2Coord
  split_ifs
  · rw [norm_mul]; nlinarith [hz.2.2.2.1, hz.2.2.2.2, norm_nonneg (z 2), norm_nonneg (z 4)]
  · rw [norm_neg]; linarith [hz.2.2.2.2]
  · rw [norm_neg]; linarith [hz.2.2.2.1]
  · norm_num

private theorem strictFlat_hitTime_mem_ball {i j : K5Chart} {z : P9Pt}
    (hz : z ∈ supplementTubeOverlap (1 / 16 : ℝ) 2 i j) :
    ft2HitTime i j z ∈ Metric.ball (0 : ℂ) (3 / 16 : ℝ) := by
  have hsg : ‖ft2Sign i‖ = 1 := by unfold ft2Sign; split_ifs <;> norm_num
  rw [mem_ball_zero_iff, ft2HitTime, ft2RayPoint, zero_smul, add_zero, norm_mul, hsg, one_mul]
  exact (norm_le_pi_norm _ _).trans_lt (strictFlat_rayBase_norm_lt hz.2.2)

private theorem strictFlat_rayPoint_mem_ball {i : K5Chart} {z : P9Pt}
    (hz : z ∈ k5Tube (1 / 16 : ℝ) 2) {t : ℂ} (ht : t ∈ Metric.ball (0 : ℂ) (3 / 16 : ℝ)) :
    ft2RayPoint i z t ∈ Metric.ball (0 : MPt) 1 := by
  rw [mem_ball_zero_iff] at ht ⊢
  calc ‖ft2RayBase i z + t • ft2RayDir i z‖
      ≤ ‖ft2RayBase i z‖ + ‖t‖ * ‖ft2RayDir i z‖ := by
        simpa [norm_smul] using norm_add_le (ft2RayBase i z) (t • ft2RayDir i z)
    _ < 3 / 16 + (3 / 16) * 4 := by
        nlinarith [strictFlat_rayBase_norm_lt (i := i) hz, strictFlat_rayDir_norm_lt (i := i) hz, ht,
          norm_nonneg t, norm_nonneg (ft2RayDir i z)]
    _ < 1 := by norm_num

private theorem strictFlatStageV2_evalBase_subset (N : ℕ) (i : K5Chart) :
    readoutRayEvalBase (strictFlatStageV2 N) i ⊆ k5Tube (1 / 16 : ℝ) 2 := by
  rintro z (hz | hz)
  · exact hz
  · rw [Set.mem_iUnion] at hz
    obtain ⟨j, hj⟩ := hz
    exact hj.1

/-- `strictFlatStageV2 0` is a valid finite contact stage on the bounded tube `k5Tube (1/16) 2`. -/
private theorem strictFlatStageV2_isFiniteContactStage [P59BPHyp T_5_1_flat_transition_analytic_at] [P59BPHyp T_5_flat_charts_cocycle] [P59BPHyp T_5_ft14_base_stage_v1] : IsFiniteContactStage (strictFlatStageV2 0) := by
  let hdummyP : GenerationPresentation :=
    ⟨Equiv.refl _, fun _ w => w, fun _ w => w, fun _ _ => False,
      fun _ _ _ _ _ => 0, fun _ _ _ _ => 0⟩
  let hdummyIn : GenerationInput 0 :=
    ⟨Set.univ, {Fin.elim0}, fun _ => 0, fun _ => ((1, 2, fun _ => 0), (1, 2, fun _ => 0)),
      fun _ _ => 1, fun _ _ => 1⟩
  have hfin0 : IsFiniteContactStage ft2BaseStage :=
    (C_5_ft14_base_stage_v1.1 hdummyP hdummyIn Fin.elim0).1.2.1
  have hres_pt : ∀ i j z, (fun q => residue 0 ((strictFlatStageV2 0).point i j z q)) =
      k5Transition i j z := fun i j z => funext fun q => by
    change residue 0 (algebraMap ℂ (JetAlgebra 0) (k5Transition i j z q)) = k5Transition i j z q
    simpa using (residue 0).commutes (k5Transition i j z q)
  refine ⟨⟨1 / 16, 2, by norm_num, by norm_num, fun _ => Set.Subset.rfl⟩,
    fun i j => ⟨strictFlat_supplementTubeOverlap_open (1 / 16 : ℝ) 2 i j, fun _ hz => hz.1⟩,
    fun i => ⟨Set.ext fun z =>
      ⟨fun hz => hz.1, fun hz => ⟨hz, (C_5_flat_charts_cocycle.1 i z).1, by
        rw [(C_5_flat_charts_cocycle.1 i z).2.1]; exact hz⟩⟩,
      fun z _ q => (hfin0.2.2.1 i).2 z trivial q⟩,
    fun i j z hz _ hov htr => ⟨hz, hov, htr⟩,
    fun i j q l => (hfin0.2.2.2.2.1 i j q l).mono (fun _ hz => hz.2.1),
    fun i j z hz => ?_,
    fun i j l z hij hjl => ?_⟩
  · have hinv := C_5_flat_charts_cocycle.2.1 i j z hz.2.1
    refine ⟨?_, (hfin0.2.2.2.2.2.1 i j z hz.2.1).2⟩
    rw [hres_pt i j z]
    exact ⟨hz.2.2, hinv.1, by rw [hinv.2]; exact hz.1⟩
  · rw [hres_pt i j z] at hjl
    have hcoc := C_5_flat_charts_cocycle.2.2.1 i j l z hij.2.1 hjl.2.1
    refine ⟨⟨hij.1, hcoc.1, by rw [← hcoc.2.1]; exact hjl.2.2⟩,
      (hfin0.2.2.2.2.2.2 i j l z hij.2.1
        (by change (fun q => residue 0 ((strictFlatStageV2 0).point i j z q)) ∈ k5Overlap j l
            rw [hres_pt i j z]; exact hjl.2.1)).2⟩

/-- Combined V2 M1 + M2 non-vacuity on the bounded flat stage at arbitrary jet order `N` and `Λ : ℂ`. -/
private theorem strictFlatReadoutV2_strict_at_order [P59BPHyp T_4_2_tractor_const_data] [P59BPHyp T_4_2_tractor_linear] [P59BPHyp T_5_flat_charts_cocycle] [P59BPHyp T_5_flat_charts_contact] [P59BPHyp T_5_ft14_base_stage_v1] [P59BPHyp T_5_ft14_step_jet_calculus_v1] (N : ℕ) (Λ : ℂ) :
    IsStrictSourceContactMultiplierV2 (strictFlatStageV2 N) (strictFlatReadoutV2 Λ) ∧
    IsStrictSourceSelectedTractorV2 Λ (strictFlatStageV2 N) (strictFlatReadoutV2 Λ) ∧
    IsStrictSourceAffineOverlapV2 Λ (strictFlatStageV2 N) (strictFlatReadoutV2 Λ) := by
  have hNull : ∀ i z, metricPair FixedTangent.metric (ft2RayDir i z) (ft2RayDir i z) = 0 :=
    C_5_ft14_step_jet_calculus_v1.2.2.2.2.1
  have hv1 := strictFlatReadout_strict_at_order N Λ
  have hMult1 : IsStrictSourceContactMultiplier (strictFlatStageV2 N) (strictFlatReadoutV2 Λ) :=
    ⟨fun i j z hz => hv1.1.1 i j z hz.2.1,
     fun i j z hz v => hv1.1.2.1 i j z hz.2.1 v,
     fun i z _ => hv1.1.2.2.1 i z trivial,
     fun i j l z hij hil hjl => hv1.1.2.2.2 i j l z hij.2.1 hil.2.1 hjl.2.1⟩
  have hMult2 : IsStrictSourceContactMultiplierV2 (strictFlatStageV2 N) (strictFlatReadoutV2 Λ) :=
    ⟨hMult1, fun _ _ _ hz => hz.2.1, fun _ _ _ _ => rfl⟩
  have hSel1 : IsStrictSourceSelectedTractor Λ (strictFlatStageV2 N) (strictFlatReadoutV2 Λ) := by
    refine ⟨fun i z _ => ?_, fun i z _ => hv1.2.1.2 i z trivial⟩
    have h0 := hv1.2.1.1 i z trivial
    exact ⟨Metric.isOpen_ball, (convex_ball (0 : ℂ) (3 / 16 : ℝ)).isPreconnected,
      Metric.mem_ball_self (by norm_num),
      h0.2.2.2.1, h0.2.2.2.2.1, h0.2.2.2.2.2.1, h0.2.2.2.2.2.2.1,
      h0.2.2.2.2.2.2.2.1, h0.2.2.2.2.2.2.2.2.1,
      fun t _ => h0.2.2.2.2.2.2.2.2.2 t trivial⟩
  have hSel2 : IsStrictSourceSelectedTractorV2 Λ (strictFlatStageV2 N) (strictFlatReadoutV2 Λ) :=
    ⟨hSel1, fun i z hz t ht => strictFlat_rayPoint_mem_ball (strictFlatStageV2_evalBase_subset N i hz) ht⟩
  have hU_tr2 : ∀ i, ∀ z ∈ k5Tube (1 / 16 : ℝ) 2,
      IsSourceRayTractorTransportV2 Λ (strictFlatReadoutV2 Λ) i z
        (fun ε t => strictFlatTractorTransport (ε * Λ) (ft2RayDir i z) t) := fun i z hz => by
    refine ⟨Metric.isOpen_ball, (convex_ball (0 : ℂ) (3 / 16 : ℝ)).isPreconnected,
      Metric.mem_ball_self (by norm_num),
      fun t ht => strictFlat_rayPoint_mem_ball hz ht,
      fun t _ a b => strictFlat_transport_analyticAt
        (lam := fun p : ℂ × ℂ => p.1 * Λ) (k := fun _ : ℂ × ℂ => ft2RayDir i z)
        (t := fun p : ℂ × ℂ => p.2)
        (analyticAt_fst.fun_mul analyticAt_const) (fun _ => analyticAt_const) analyticAt_snd a b,
      Filter.Eventually.of_forall fun ε => by simp [strictFlatTractorTransport],
      fun t _ => Filter.Eventually.of_forall fun p u => by
        simp only [strictFlatReadoutV2, strictFlatReadout, ft2Lift, strictFlat_ray_deriv,
          strictFlat_trConn_eq]
        exact strictFlat_transport_hasDerivAt (p.1 * Λ) (ft2RayDir i z) p.2 (hNull i z) u⟩
  have hAff1 : IsStrictSourceAffineOverlap Λ (strictFlatStageV2 N) (strictFlatReadoutV2 Λ) :=
    ⟨fun i j z hz => hv1.2.2.1 i j z hz.2.1,
     fun i j z hz =>
       ⟨(hv1.2.2.2.1 i j z hz.2.1).1, (hv1.2.2.2.1 i j z hz.2.1).2.1,
        ⟨fun ε t => strictFlatTractorTransport (ε * Λ) (ft2RayDir i z) t,
         (hU_tr2 i z hz.1).2.2.2.2, fun _ _ => rfl⟩⟩,
     fun i z _ a b => hv1.2.2.2.2.1 i z trivial a b,
     fun i j l z hij hil hjl a b => hv1.2.2.2.2.2 i j l z hij.2.1 hil.2.1 hjl.2.1 a b⟩
  have hAff2 : IsStrictSourceAffineOverlapV2 Λ (strictFlatStageV2 N) (strictFlatReadoutV2 Λ) :=
    ⟨hAff1, fun i z hz =>
      ⟨fun ε t => strictFlatTractorTransport (ε * Λ) (ft2RayDir i z) t,
       hU_tr2 i z hz, fun _ _ _ _ => rfl⟩⟩
  exact ⟨hMult2, hSel2, hAff2⟩

/-- Non-vacuity of `IsStrictCorrectedSourceStageV2` at the bounded flat base stage `N = 0` for
arbitrary `Λ : ℂ` and `a : OriginalInputRep`, together with amplitude analyticity and marked
readout metric. -/
private theorem strictFlatReadoutV2_isStrictCorrectedSourceStageV2 [P59BPHyp T_4_2_tractor_const_data] [P59BPHyp T_4_2_tractor_linear] [P59BPHyp T_5_1_flat_transition_analytic_at] [P59BPHyp T_5_flat_charts_cocycle] [P59BPHyp T_5_flat_charts_contact] [P59BPHyp T_5_ft14_base_stage_v1] [P59BPHyp T_5_ft14_step_jet_calculus_v1] (Λ : ℂ) (a : OriginalInputRep) :
    IsStrictCorrectedSourceStageV2 Λ a (strictFlatStageV2 0) (strictFlatReadoutV2 Λ) ∧
    IsAnalyticSourceReadout (strictFlatStageV2 0) (strictFlatReadoutV2 Λ) ∧
    IsSec5ReadoutMarked 0 (strictFlatReadoutV2 Λ) := by
  obtain ⟨hSt1, hAn1, hMk1⟩ := strictFlatReadout_isStrictCorrectedSourceStage Λ a
  obtain ⟨hMult2, hSel2, hAff2⟩ := strictFlatReadoutV2_strict_at_order 0 Λ
  have hRaw1 := hSt1.1.1.2.2.1
  have hRaw2 : IsRawIncidenceOpticalReadout (strictFlatStageV2 0)
      (strictFlatReadoutV2 Λ).pointRadius (strictFlatReadoutV2 Λ).directionRadius
      (strictFlatReadoutV2 Λ).lift (strictFlatReadoutV2 Λ).rayDomain := by
    refine ⟨hRaw1.1, hRaw1.2.1,
      fun i j x hx q hq hj => hRaw1.2.2.1 i j x hx q hq hj.2.1,
      hRaw1.2.2.2.1,
      fun i z _ q => hRaw1.2.2.2.2.1 i z trivial q,
      fun i j z hz => ?_⟩
    have hr := hRaw1.2.2.2.2.2 i j z hz.2.1
    refine ⟨strictFlat_hitTime_mem_ball hz,
      (convex_ball (0 : ℂ) (3 / 16 : ℝ)).isPreconnected,
      fun t _ m => hr.2.2.1 t trivial m,
      fun t _ v => hr.2.2.2.1 t trivial v,
      hr.2.2.2.2.1,
      hr.2.2.2.2.2.mono fun ε hF =>
        ⟨Metric.isOpen_ball, Metric.mem_ball_self (by norm_num), hF.2.2.1,
         fun t _ => hF.2.2.2 t trivial⟩⟩
  have hSR2 : IsSourceStageReadout (strictFlatStageV2 0) (strictFlatReadoutV2 Λ) :=
    ⟨hSt1.1.1.1, hSt1.1.1.2.1, hRaw2, hSt1.1.1.2.2.2.1,
     fun i j z hz q => hSt1.1.1.2.2.2.2 i j z hz.2.1 q⟩
  have hOpt2 : IsRawFiniteOpticalReadout (strictFlatStageV2 0)
      (strictFlatReadoutV2 Λ).pointRadius (strictFlatReadoutV2 Λ).directionRadius
      (strictFlatReadoutV2 Λ).lift (strictFlatReadoutV2 Λ).rayDomain :=
    ⟨hRaw2, hSt1.1.2.1.2.1, fun i j z hz q => hSt1.1.2.1.2.2 i j z hz.2.1 q⟩
  have hCorr2 : IsCorrectedSourceStage Λ a (strictFlatStageV2 0) (strictFlatReadoutV2 Λ) :=
    ⟨hSR2, hOpt2, hSel2.1.1, hAff2.1.1,
     hSt1.1.2.2.2.2.1, hSt1.1.2.2.2.2.2.1, hSt1.1.2.2.2.2.2.2⟩
  have hAn2 : IsAnalyticSourceReadout (strictFlatStageV2 0) (strictFlatReadoutV2 Λ) :=
    ⟨hAn1.1,
     fun i j x hx q hq hj => hAn1.2.1 i j x hx q hq hj.2.1,
     hAn1.2.2.1,
     fun i z _ t _ => hAn1.2.2.2.1 i z (Or.inl trivial) t trivial,
     fun i z _ => hAn1.2.2.2.2.1 i z (Or.inl (Or.inl trivial)),
     fun i j z hz => hAn1.2.2.2.2.2.1 i j z hz.2.1,
     fun i z _ q => hAn1.2.2.2.2.2.2 i z trivial q⟩
  exact ⟨⟨hCorr2, hMult2, hSel2, hAff2⟩, hAn2, hMk1⟩

/-- The bounded flat stage `(strictFlatStageV2 0, strictFlatReadoutV2 (a.label p))` satisfies
`IsSec5BaseStage P a p` for any presentation `P`, input `a`, and parameter `p`. -/
private theorem strictFlatReadoutV2_isSec5BaseStage [P59BPHyp T_4_2_tractor_const_data] [P59BPHyp T_4_2_tractor_linear] [P59BPHyp T_5_1_flat_transition_analytic_at] [P59BPHyp T_5_flat_charts_cocycle] [P59BPHyp T_5_flat_charts_contact] [P59BPHyp T_5_ft14_base_stage_v1] [P59BPHyp T_5_ft14_step_jet_calculus_v1] [P59BPHyp T_5_ideal_calculus] {k : ℕ} (P : GenerationPresentation)
    (a : GenerationInput k) (p : GenerationParam k) :
    IsSec5BaseStage P a p (strictFlatStageV2 0) (strictFlatReadoutV2 (a.label p)) := by
  have hbase := C_5_ft14_base_stage_v1.1 P a p
  have hst := (strictFlatReadoutV2_isStrictCorrectedSourceStageV2 (a.label p) (a.input p)).1
  refine ⟨⟨hst.1, strictFlatStageV2_isFiniteContactStage,
      fun i j hind z hz q => hbase.1.2.2.1 i j hind z hz.2.1 q,
      fun i j n =>
        (C_5_ideal_calculus 5 k5NormalIdx (k5Overlap j i) (strictFlat_k5Overlap_open j i)).2.2.2.2.2.2.2.2.2.2.1
          3 _ _ (strictFlat_supplementTubeOverlap_open (1 / 16 : ℝ) 2 j i) (fun _ hz => hz.2.1)
          (hbase.1.2.2.2 i j n)⟩,
    fun _ _ _ _ _ => rfl, fun _ => rfl⟩

/-! ## Family-uniform `N = 0` V2 bounded flat base stage -/

private theorem p59_bp_flatScalar_diff {k : ℕ} (i : K5Chart) :
    Differentiable ℂ (fun v : GenerationParam k × MPt × K5Dir =>
      ft2FlatScalar i v.2.1 v.2.2) := by
  have hx : ∀ u : Index, Differentiable ℂ (fun v : GenerationParam k × MPt × K5Dir => v.2.1 u) :=
    fun u => (differentiable_apply u : Differentiable ℂ (fun x : MPt => x u)).comp
      (f := fun v : GenerationParam k × MPt × K5Dir => v.2.1)
      (differentiable_fst.comp (f := fun v : GenerationParam k × MPt × K5Dir => v.2) differentiable_snd)
  have hq : ∀ m : Fin 2, Differentiable ℂ (fun v : GenerationParam k × MPt × K5Dir => v.2.2 m) :=
    fun m => (differentiable_apply m : Differentiable ℂ (fun q : K5Dir => q m)).comp
      (f := fun v : GenerationParam k × MPt × K5Dir => v.2.2)
      (differentiable_snd.comp (f := fun v : GenerationParam k × MPt × K5Dir => v.2) differentiable_snd)
  unfold ft2FlatScalar
  exact (((hx _).add ((hq 0).mul (hx _))).add ((hq 1).mul (hx _))).add
    (((hq 0).mul (hq 1)).mul (hx _))

private theorem p59_bp_uniform_flat_base
    [P59BPHyp T_4_2_tractor_const_data]
    [P59BPHyp T_4_2_tractor_linear]
    [P59BPHyp T_5_1_flat_transition_analytic_at]
    [P59BPHyp T_5_flat_charts_cocycle]
    [P59BPHyp T_5_flat_charts_contact]
    [P59BPHyp T_5_ft14_base_stage_v1]
    [P59BPHyp T_5_ft14_step_jet_calculus_v1]
    [P59BPHyp T_5_ideal_calculus]
    [P59BPHyp T_5_jet_coeff_basic]
    {k : ℕ} {P : GenerationPresentation} {a : GenerationInput k}
    (_hP : IsP59RepairPresentation P) (hIn : IsGenerationInput a) :
    ∃ S₀ : GenerationParam k → GenerationStage 0 × SourceStageReadout,
      IsFamilyUniformStageData P a a.base (1 / 16 : ℝ) 2 1 2 1 S₀ ∧
      ∀ p ∈ a.base,
        IsSec5BaseStage P a p (S₀ p).1 (S₀ p).2 ∧
        IsFT14MoserStageInvariant P a p (S₀ p).1 (S₀ p).2 ∧
        IsStrictCorrectedSourceStageV2 (a.label p) (a.input p) (S₀ p).1 (S₀ p).2 := by
  let S₀ : GenerationParam k → GenerationStage 0 × SourceStageReadout := fun p =>
    (strictFlatStageV2 0, strictFlatReadoutV2 (a.label p))
  have hBaseAll : ∀ p : GenerationParam k,
      IsSec5BaseStage P a p (S₀ p).1 (S₀ p).2 ∧
      IsFT14MoserStageInvariant P a p (S₀ p).1 (S₀ p).2 ∧
      IsStrictCorrectedSourceStageV2 (a.label p) (a.input p) (S₀ p).1 (S₀ p).2 := fun p => by
    obtain ⟨hst, han, hmk⟩ := strictFlatReadoutV2_isStrictCorrectedSourceStageV2 (a.label p) (a.input p)
    have hb := strictFlatReadoutV2_isSec5BaseStage P a p
    refine ⟨hb, ⟨hb.1, fun i j z _ => funext fun q => ?_,
      Filter.Eventually.of_forall fun _ => map_one _,
      Filter.Eventually.of_forall fun x i q => ?_,
      Filter.Eventually.of_forall fun _ _ _ => rfl, han, hmk⟩, hst⟩
    · change residue 0 (algebraMap ℂ (JetAlgebra 0) (k5Transition i j z q)) = k5Transition i j z q
      simpa using (residue 0).commutes (k5Transition i j z q)
    · change residue 0 (algebraMap ℂ (JetAlgebra 0) (ft2FlatScalar i x q)) = ft2FlatScalar i x q
      simpa using (residue 0).commutes (ft2FlatScalar i x q)
  refine ⟨S₀, ?_, fun p _ => hBaseAll p⟩
  refine ⟨hIn.1, Subset.rfl, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    fun p _ => (hBaseAll p).2,
    fun _ _ => ⟨le_rfl, le_rfl⟩,
    fun _ _ => ⟨fun _ => Subset.rfl, fun _ _ => Subset.rfl⟩,
    fun h => absurd h (by omega),
    fun _ _ _ _ => ⟨map_one _, rfl⟩,
    fun _ _ x _ i q => by
      change residue 0 (algebraMap ℂ (JetAlgebra 0) (ft2FlatScalar i x q)) = ft2FlatScalar i x q
      simpa using (residue 0).commutes (ft2FlatScalar i x q),
    fun _ _ _ _ _ _ => rfl,
    fun _ _ _ _ => differentiableOn_const 0,
    fun i j q l hl => ?_,
    fun i l hl => ?_,
    fun l _ => by show DifferentiableOn ℂ (fun _ => jetCoeff 0 (1 : JetAlgebra 0) l) _; exact differentiableOn_const _,
    fun a₁ b₁ => analyticOnNhd_const,
    analyticOnNhd_const⟩
  · obtain rfl := Nat.eq_zero_of_le_zero hl
    have heq : (fun v : GenerationParam k × P9Pt =>
        jetCoeff 0 (algebraMap ℂ (JetAlgebra 0) (k5Transition i j v.2 q)) 0) =
        fun v => k5Transition i j v.2 q := funext fun v => by
      rw [(C_5_jet_coeff_basic 0).2.2.2.1]; simp
    show DifferentiableOn ℂ (fun v : GenerationParam k × P9Pt =>
      jetCoeff 0 (algebraMap ℂ (JetAlgebra 0) (k5Transition i j v.2 q)) 0)
      (a.base ×ˢ supplementTubeOverlap (1 / 16 : ℝ) 2 i j)
    rw [heq]
    have htr : DifferentiableOn ℂ (fun z : P9Pt => k5Transition i j z q) (k5Overlap i j) :=
      fun z hz => ((differentiable_apply q : Differentiable ℂ (fun w : P9Pt => w q)).differentiableAt.comp
        z (C_5_flat_charts_contact.1 i j z hz).1).differentiableWithinAt
    exact htr.comp differentiableOn_snd fun _ hv => hv.2.2.1
  · obtain rfl := Nat.eq_zero_of_le_zero hl
    have heq : (fun v : GenerationParam k × MPt × K5Dir =>
        jetCoeff 0 (algebraMap ℂ (JetAlgebra 0) (ft2FlatScalar i v.2.1 v.2.2)) 0) =
        fun v => ft2FlatScalar i v.2.1 v.2.2 := funext fun v => by
      rw [(C_5_jet_coeff_basic 0).2.2.2.1]; simp
    show DifferentiableOn ℂ (fun v : GenerationParam k × MPt × K5Dir =>
      jetCoeff 0 (algebraMap ℂ (JetAlgebra 0) (ft2FlatScalar i v.2.1 v.2.2)) 0)
      (a.base ×ˢ (ball (0 : MPt) 1 ×ˢ ball (0 : K5Dir) 2))
    rw [heq]
    exact (p59_bp_flatScalar_diff i).differentiableOn

/-! ### Section 1: Stage-shrinking, jet-algebra, and density-perturbation helpers -/

private theorem sft_lightConstBundle_analytic {M : ℕ} (C : GenerationStage M) :
    FT14LightBundleAnalytic C ft14LightConstBundle :=
  ⟨fun _ _ _ _ => ⟨analyticAt_const, fun _ _ => analyticAt_const⟩,
   fun _ _ _ _ => ⟨fun _ => analyticAt_const, analyticAt_const, analyticAt_const, analyticAt_const⟩⟩

private theorem sft_cubicGauge_mono [P59BPHyp T_5_ideal_calculus] {U V : Set P9Pt} (hU : IsOpen U) (hV : IsOpen V)
    (hsub : V ⊆ U) {f : P9Pt → ℂ} (hf : f ∈ k5CubicGauge U) :
    f ∈ k5CubicGauge V :=
  (C_5_ideal_calculus 5 k5NormalIdx U hU).2.2.2.2.2.2.2.2.2.2.1 3 f V hV hsub hf

private theorem sft_tube_sub {δ₁ δ₂ r₁ r₂ : ℝ} (hδ : δ₁ ≤ δ₂) (hr : r₁ ≤ r₂) :
    k5Tube δ₁ r₁ ⊆ k5Tube δ₂ r₂ := fun _ hz =>
  ⟨hz.1.trans_le hδ, hz.2.1.trans_le hδ, hz.2.2.1.trans_le hδ,
    hz.2.2.2.1.trans_le hr, hz.2.2.2.2.trans_le hr⟩

private theorem sft_overlap_sub {δ₁ δ₂ r₁ r₂ : ℝ} (hδ : δ₁ ≤ δ₂) (hr : r₁ ≤ r₂)
    (i j : K5Chart) :
    supplementTubeOverlap δ₁ r₁ i j ⊆ supplementTubeOverlap δ₂ r₂ i j := fun _ hz =>
  ⟨sft_tube_sub hδ hr hz.1, hz.2.1, sft_tube_sub hδ hr hz.2.2⟩

private theorem sft_stepRepair_shrink_next [P59BPHyp T_5_ideal_calculus] {k : ℕ} {P : GenerationPresentation} {a : GenerationInput k}
    {p : GenerationParam k} {N : ℕ} {previous : GenerationStage N}
    {O O' : Sec5StepOutput N}
    (h1 : Sec5StepRepair P a p previous O)
    (hzero : O'.zeroLift = O.zeroLift)
    (htrial : O'.trial = O.trial)
    (hdef : O'.next.trialDefect = O.next.trialDefect)
    (hopen_prev : ∀ i j, IsOpen (O.next.overlap i j))
    (hopen_new : ∀ i j, IsOpen (O'.next.overlap i j))
    (hch_sub : ∀ i, O'.next.chart i ⊆ O.next.chart i)
    (hov_sub : ∀ i j, O'.next.overlap i j ⊆ O.next.overlap i j) :
    Sec5StepRepair P a p previous O' := by
  obtain ⟨hunrep, hfin_t, hov_t, hrep_cg, hrep_coc, hlog_t, hpt_t, hch_t, hov_p, hch_p, hN0⟩ := h1
  obtain ⟨hu_sub, hu_log, hu_N0, hu_ind, hu_inv, hu_def⟩ := hunrep
  refine ⟨⟨fun i j => (hov_sub i j).trans (hzero ▸ hu_sub i j),
    fun i j hij z hz => hzero ▸ hu_log i j hij z (hov_sub j i hz),
    fun h0 => ⟨fun z hz => hzero ▸ (hu_N0 h0).1 z (hov_sub _ _ hz),
      fun z hz => hzero ▸ (hu_N0 h0).2 z (hov_sub _ _ hz)⟩,
    fun i j hij z hz q => hzero ▸ hu_ind i j hij z (hov_sub i j hz) q,
    fun i j z hz q => hzero ▸ hu_inv i j z (hov_sub i j hz) q,
    fun i j l x hx1 hx2 hx3 => by
      rw [hdef, hzero]
      exact hu_def i j l x (hov_sub i j hx1) (hov_sub i l hx2) (hov_sub j l hx3)⟩,
    htrial ▸ hfin_t,
    fun i j => (hov_sub i j).trans (htrial ▸ hov_t i j),
    fun i j => by
      rw [hdef]
      exact sft_cubicGauge_mono (hopen_prev j i) (hopen_new j i) (hov_sub j i) (hrep_cg i j),
    fun i j l z hz1 hz2 hw => by
      rw [hdef]
      exact hrep_coc i j l z (hov_sub i j hz1) (hov_sub i l hz2) (hov_sub j l hw),
    fun i j hij z hz => by
      rw [htrial, hzero, hdef]
      exact hlog_t i j hij z (hov_sub j i hz),
    fun i j hij z hz q => by
      rw [htrial] at hz ⊢
      exact hpt_t i j hij z hz q,
    fun i => (hch_sub i).trans (htrial ▸ hch_t i),
    fun i j => (hov_sub i j).trans (hov_p i j),
    fun i => (hch_sub i).trans (hch_p i),
    fun h0 i j hij => by
      rw [hzero]
      exact sft_cubicGauge_mono (hopen_prev j i) (hopen_new j i) (hov_sub j i)
        (hN0 h0 i j hij)⟩

private theorem sft_stepRepair_shrink_trial [P59BPHyp T_5_ideal_calculus] {k : ℕ} {P : GenerationPresentation}
    {a : GenerationInput k} {p : GenerationParam k} {N : ℕ} {previous : GenerationStage N}
    {zeroLift trial0 : GenerationStage (N + 1)}
    {D_trial : K5Chart → K5Chart → K5Chart → P9Pt → ℂ}
    {chart' : K5Chart → Set P9Pt} {overlap' : K5Chart → K5Chart → Set P9Pt}
    {g' : K5Chart → MPt → K5Dir → JetAlgebra (N + 1)}
    (h1 : Sec5StepRepair P a p previous
      ⟨{ trial0 with trialDefect := D_trial }, sec5JunkReadout, zeroLift, trial0,
        sec5JunkReadout, sec5JunkStage (N + 1), sec5JunkReadout⟩)
    (hfin' : IsFiniteContactStage { trial0 with chart := chart', overlap := overlap', graph := g' })
    (hch_sub : ∀ i, chart' i ⊆ trial0.chart i)
    (hov_sub : ∀ i j, overlap' i j ⊆ trial0.overlap i j) :
    let trial' : GenerationStage (N + 1) :=
      { trial0 with chart := chart', overlap := overlap', graph := g' }
    Sec5StepRepair P a p previous
      ⟨{ trial' with trialDefect := D_trial }, sec5JunkReadout, zeroLift, trial',
        sec5JunkReadout, sec5JunkStage (N + 1), sec5JunkReadout⟩ := by
  intro trial'
  obtain ⟨hunrep, hfin0, -, hrep_cg, hrep_coc, hlog_t, hpt_t, -, hov_p, hch_p, hN0⟩ := h1
  obtain ⟨hu_sub, hu_log, hu_N0, hu_ind, hu_inv, hu_def⟩ := hunrep
  refine ⟨⟨fun i j => (hov_sub i j).trans (hu_sub i j),
    fun i j hij z hz => hu_log i j hij z (hov_sub j i hz),
    fun h0 => ⟨fun z hz => (hu_N0 h0).1 z (hov_sub _ _ hz),
      fun z hz => (hu_N0 h0).2 z (hov_sub _ _ hz)⟩,
    fun i j hij z hz q => hu_ind i j hij z (hov_sub i j hz) q,
    fun i j z hz q => hu_inv i j z (hov_sub i j hz) q,
    fun i j l x hx1 hx2 hx3 => hu_def i j l x (hov_sub i j hx1) (hov_sub i l hx2) (hov_sub j l hx3)⟩,
    hfin',
    fun _ _ => Set.Subset.rfl,
    fun i j => sft_cubicGauge_mono (hfin0.2.1 j i).1 (hfin'.2.1 j i).1 (hov_sub j i) (hrep_cg i j),
    fun i j l z hz1 hz2 hw => hrep_coc i j l z (hov_sub i j hz1) (hov_sub i l hz2) (hov_sub j l hw),
    fun i j hij z hz => hlog_t i j hij z (hov_sub j i hz),
    fun i j hij z hz q => hpt_t i j hij z (hov_sub i j hz) q,
    fun _ => Set.Subset.rfl,
    fun i j => (hov_sub i j).trans (hov_p i j),
    fun i => (hch_sub i).trans (hch_p i),
    fun h0 i j hij =>
      sft_cubicGauge_mono (hfin0.2.1 j i).1 (hfin'.2.1 j i).1 (hov_sub j i) (hN0 h0 i j hij)⟩

private theorem sft_correctedAtlas_shrink_next [P59BPHyp T_5_ideal_calculus] {k : ℕ} {P : GenerationPresentation}
    {a : GenerationInput k} {p : GenerationParam k} {N : ℕ} {previous : GenerationStage N}
    {zeroLift trial next0 : GenerationStage (N + 1)}
    {sch : (m : ℕ) → d5SymTF (m - 2)} {rec : (m : ℕ) → D5W m}
    {chart' : K5Chart → Set P9Pt} {overlap' : K5Chart → K5Chart → Set P9Pt}
    {g' : K5Chart → MPt → K5Dir → JetAlgebra (N + 1)}
    (h4 : Sec5StepCorrectedAtlasCore P a p previous
      ⟨{ next0 with trialSchouten := sch, trialRecord := rec },
        sec5JunkReadout, zeroLift, trial, sec5JunkReadout,
        sec5JunkStage (N + 1), sec5JunkReadout⟩)
    (hfin' : IsFiniteContactStage { next0 with chart := chart', overlap := overlap', graph := g' })
    (hov_sub : ∀ i j, overlap' i j ⊆ next0.overlap i j) :
    let next' : GenerationStage (N + 1) :=
      { next0 with chart := chart', overlap := overlap', graph := g' }
    Sec5StepCorrectedAtlasCore P a p previous
      ⟨{ next' with trialSchouten := sch, trialRecord := rec },
        sec5JunkReadout, zeroLift, trial, sec5JunkReadout,
        sec5JunkStage (N + 1), sec5JunkReadout⟩ := by
  intro next'
  obtain ⟨hsum, hlow, hfin0, hpt, hcg, hseed⟩ := h4
  refine ⟨fun i j hij z hz => hsum i j hij z (hov_sub j i hz),
    fun i j hij z hz n hn => hlow i j hij z (hov_sub j i hz) n hn,
    hfin',
    fun i j hij z hz q => hpt i j hij z (hov_sub i j hz) q,
    fun i j n => sft_cubicGauge_mono (hfin0.2.1 j i).1 (hfin'.2.1 j i).1 (hov_sub j i) (hcg i j n),
    fun h0 => ⟨fun z hz => (hseed h0).1 z (hov_sub _ _ hz),
      fun z hz => (hseed h0).2 z (hov_sub _ _ hz)⟩⟩

private theorem sft_jetLift_eq_sum [P59BPHyp T_5_jet_coeff_basic] (M : ℕ) (a : JetAlgebra M) (ε : ℂ) :
    jetLift M a ε = ∑ l ∈ Finset.range (M + 1), jetCoeff M a l * ε ^ l := by
  refine Polynomial.eval_eq_sum_range' (p := coefficientPolynomial M a) (n := M + 1)
    (Nat.lt_add_one_iff.mpr ?_) ε
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  exact fun k hk => (C_5_jet_coeff_basic M).2.2.1 a k hk

private theorem sft_residue_jetCoeffLift (N : ℕ) (a : JetAlgebra N) :
    residue (N + 1) (jetCoeffLift N a) = residue N a := by
  unfold jetCoeffLift
  rw [residue_mk]
  have h := congrArg (residue N) (coefficientPolynomial_represents N a)
  rw [residue_mk] at h
  exact h

private theorem sft_jetCoeffLift_one [P59BPHyp T_5_jet_coeff_basic] [P59BPHyp T_5_jet_lift] (N : ℕ) :
    jetCoeffLift N (1 : JetAlgebra N) = 1 := by
  apply (C_5_jet_coeff_basic (N + 1)).2.2.2.2.2
  intro k _
  rw [(C_5_jet_lift N).2.1]
  have h1N : (1 : JetAlgebra N) = algebraMap ℂ (JetAlgebra N) 1 := (map_one _).symm
  have h1S : (1 : JetAlgebra (N + 1)) = algebraMap ℂ (JetAlgebra (N + 1)) 1 := (map_one _).symm
  rw [h1N, h1S, (C_5_jet_coeff_basic N).2.2.2.1, (C_5_jet_coeff_basic (N + 1)).2.2.2.1]

private theorem sft_jetTrunc_lift_succ_eq_restriction [P59BPHyp T_6_jet_trunc_lift] [P59BPHyp T_6_jet_trunc_truncate] (N : ℕ) (a : JetAlgebra (N + 1)) :
    jetTrunc N (fun ε => jetLift (N + 1) a ε) = restriction N a := by
  rw [← C_6_jet_trunc_truncate N (N + 1) (Nat.le_succ N),
    show (fun ε => jetLift (N + 1) a ε) = jetLift (N + 1) a from rfl,
    C_6_jet_trunc_lift (N + 1) a]

private theorem sft_residue_highestGenerator (N : ℕ) :
    residue (N + 1) (highestGenerator N) = 0 := by
  rw [highestGenerator, map_pow, residue_parameter, zero_pow (Nat.succ_ne_zero N)]

private theorem sft_density_zero_ne_zero_of_readout [P59BPHyp T_6_jet_trunc_residue] {M : ℕ} {C : GenerationStage M}
    {R : SourceStageReadout} (hSR : IsSourceStageReadout C R)
    {x : MPt} (hx : x ∈ ball (0 : MPt) R.pointRadius) : R.lift.density 0 x ≠ 0 := by
  obtain ⟨-, -, hRaw, -, -⟩ := hSR
  obtain ⟨-, hAux, -, hDen, -⟩ := hRaw
  have hDet : (R.lift.auxMetric 0 x).det ≠ 0 := (hAux x hx).1
  intro hd0
  have hzero : R.lift.auxMetric 0 x = 0 := by
    ext a b
    have hEq := congrArg (residue M) ((hDen x hx).2 a b)
    rw [C_6_jet_trunc_residue, C_6_jet_trunc_residue, hd0] at hEq
    simpa using hEq
  rw [hzero] at hDet
  exact hDet Matrix.det_zero

private theorem sft_polyLift_analyticAt [P59BPHyp T_5_jet_coeff_basic] [P59BPHyp T_holo_osgood] {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] {U : Set E} (hU : IsOpen U) {M : ℕ} (f : E → JetAlgebra M)
    (hf : JetHolomorphicOn M f U) {z : E} (hz : z ∈ U) :
    AnalyticAt ℂ (fun p : ℂ × E => jetLift M (f p.2) p.1) (0, z) := by
  have e : (fun p : ℂ × E => jetLift M (f p.2) p.1) =
      fun p => ∑ l ∈ Finset.range (M + 1), jetCoeff M (f p.2) l * p.1 ^ l :=
    funext fun p => sft_jetLift_eq_sum M (f p.2) p.1
  rw [e]
  refine Finset.analyticAt_fun_sum (f := fun l (p : ℂ × E) => jetCoeff M (f p.2) l * p.1 ^ l)
    (Finset.range (M + 1)) fun l _ => ?_
  have hc : AnalyticAt ℂ (fun w : E => jetCoeff M (f w) l) z :=
    C_holo_osgood E U (fun w => jetCoeff M (f w) l) hU (hf l) z hz
  have h1 : AnalyticAt ℂ (fun p : ℂ × E => jetCoeff M (f p.2) l) (0, z) :=
    AnalyticAt.comp (g := fun w : E => jetCoeff M (f w) l) (f := Prod.snd) hc analyticAt_snd
  exact h1.fun_mul (analyticAt_fst.pow l)

private theorem sft_grid_norm_le_one (j : Fin 9) :
    ‖(![(nineDirectionGrid (K := ℂ) j).1, (nineDirectionGrid (K := ℂ) j).2] : K5Dir)‖ ≤ 1 :=
  (pi_norm_le_iff_of_nonneg zero_le_one).2 fun m => by
    fin_cases j <;> fin_cases m <;> norm_num [nineDirectionGrid]

private theorem sft_trialDensityHyp [P59BPHyp T_5_ft14_step_jet_calculus_v1] [P59BPHyp T_5_ft5_nine_density_v1] [P59BPHyp T_6_jet_trunc_residue] {N : ℕ} (C : GenerationStage N) (R : SourceStageReadout)
    (trial : GenerationStage (N + 1)) {r_pt : ℝ}
    (hSR : IsSourceStageReadout C R) (hle : r_pt ≤ R.pointRadius) :
    FT14LightStageDensityHyp { trial with density := fun x => jetCoeffLift N (C.density x) }
      r_pt (ft4LiftedDensity C) := by
  intro x hx
  have hxR : x ∈ ball (0 : MPt) R.pointRadius := ball_subset_ball hle hx
  obtain ⟨hdA, hdT⟩ := C_5_ft5_nine_density_v1.2.2.2.2 hSR x hxR
  have hd0 : ft4LiftedDensity C 0 x = R.lift.density 0 x := by
    show jetLift (N + 1) (jetCoeffLift N (C.density x)) 0 = R.lift.density 0 x
    rw [C_5_ft14_step_jet_calculus_v1.1.1, sft_residue_jetCoeffLift]
    have hden := (hSR.2.2.1.2.2.2.1 x hxR).1
    have hres := congrArg (residue N) hden
    rwa [C_6_jet_trunc_residue] at hres
  refine ⟨hdA, ?_, hdT.symm⟩
  rw [hd0]
  exact sft_density_zero_ne_zero_of_readout hSR hxR

private theorem sft_jetTrunc_highest_mul [P59BPHyp T_5_ft14_step_jet_calculus_v1] [P59BPHyp T_5_jet_coeff_basic] [P59BPHyp T_6_jet_trunc_lift] (N : ℕ) {g : ℂ → ℂ} (hg : AnalyticAt ℂ g 0) :
    jetTrunc (N + 1) (fun ε => ε ^ (N + 1) * g ε) =
      highestGenerator N * algebraMap ℂ (JetAlgebra (N + 1)) (g 0) := by
  have hpow_lift : jetTrunc (N + 1) (fun ε : ℂ => ε ^ (N + 1)) = highestGenerator N := by
    have hlift : jetLift (N + 1) (highestGenerator N) = fun ε : ℂ => ε ^ (N + 1) := by
      funext ε
      rw [sft_jetLift_eq_sum]
      have hc : ∀ l : ℕ, jetCoeff (N + 1) (highestGenerator N) l = if l = N + 1 then 1 else 0 :=
        fun l => by
          rw [highestGenerator]
          exact (C_5_jet_coeff_basic (N + 1)).2.2.2.2.1 (N + 1) l le_rfl
      simp_rw [hc]
      rw [Finset.sum_eq_single (N + 1)]
      · simp
      · intro l _ hl; simp [hl]
      · intro hm; exact absurd (Finset.mem_range.2 (Nat.lt_succ_self (N + 1))) hm
    rw [← hlift, C_6_jet_trunc_lift]
  have hkill : highestGenerator N * parameter (N + 1) = 0 := by
    show parameter (N + 1) ^ (N + 1) * parameter (N + 1) = 0
    rw [← pow_succ]
    exact parameter_pow_succ (N + 1)
  have hpowA : AnalyticAt ℂ (fun ε : ℂ => ε ^ (N + 1)) 0 := analyticAt_id.pow (N + 1)
  have hmul := C_5_ft14_step_jet_calculus_v1.1.2.2.2.2.2.2.1 (N + 1) hpowA hg
  rw [hmul, hpow_lift]
  have hg_exp : jetTrunc (N + 1) g =
      ∑ l ∈ Finset.range (N + 2),
        algebraMap ℂ (JetAlgebra (N + 1)) (ampTaylorCoeff g l) * parameter (N + 1) ^ l := by
    unfold jetTrunc jetTruncPoly
    rw [map_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [map_mul, map_pow, AdjoinRoot.mk_C, AdjoinRoot.mk_X]
    rfl
  rw [hg_exp, Finset.mul_sum, Finset.sum_range_succ']
  have hrest : ∑ k ∈ Finset.range (N + 1),
      highestGenerator N *
        (algebraMap ℂ (JetAlgebra (N + 1)) (ampTaylorCoeff g (k + 1)) *
          parameter (N + 1) ^ (k + 1)) = 0 :=
    Finset.sum_eq_zero fun k _ => by
      calc highestGenerator N *
            (algebraMap ℂ (JetAlgebra (N + 1)) (ampTaylorCoeff g (k + 1)) *
              parameter (N + 1) ^ (k + 1))
          = (algebraMap ℂ (JetAlgebra (N + 1)) (ampTaylorCoeff g (k + 1)) *
              parameter (N + 1) ^ k) * (highestGenerator N * parameter (N + 1)) := by
              rw [pow_succ]; ring
        _ = 0 := by rw [hkill, mul_zero]
  rw [hrest, zero_add, pow_zero, mul_one]
  simp [ampTaylorCoeff]

private theorem sft_metricPair_line (x₀ k : MPt) (t : ℂ) :
    metricPair FixedTangent.metric (x₀ + t • k) (x₀ + t • k) =
      metricPair FixedTangent.metric x₀ x₀ +
        2 * metricPair FixedTangent.metric x₀ k * t +
        metricPair FixedTangent.metric k k * t ^ 2 := by
  have heq : ∀ u v : MPt, metricPair FixedTangent.metric u v =
      ∑ a : Index, ∑ b : Index, FixedTangent.metric a b * u a * v b := fun u v => by
    simp only [metricPair, dotProduct, Matrix.mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  rw [heq, heq, heq, heq]
  have hsplit : ∀ a b : Index,
      FixedTangent.metric a b * (x₀ + t • k) a * (x₀ + t • k) b =
        FixedTangent.metric a b * x₀ a * x₀ b +
          (FixedTangent.metric a b * x₀ a * k b + FixedTangent.metric a b * k a * x₀ b) * t +
          FixedTangent.metric a b * k a * k b * t ^ 2 := fun a b => by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.sum_mul]
  have hsym : (∑ a : Index, ∑ b : Index, FixedTangent.metric a b * k a * x₀ b) =
      ∑ a : Index, ∑ b : Index, FixedTangent.metric a b * x₀ a * k b := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [FixedTangent.metric_symmetric b a]; ring
  simp_rw [Finset.sum_add_distrib]
  rw [hsym]
  ring

private theorem sft_metricPair_analyticAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {x : E → MPt} {p : E} (hx : ∀ a : Index, AnalyticAt ℂ (fun v => x v a) p) :
    AnalyticAt ℂ (fun v => metricPair FixedTangent.metric (x v) (x v)) p := by
  have heq : (fun v => metricPair FixedTangent.metric (x v) (x v)) =
      fun v => ∑ a : Index, ∑ b : Index, FixedTangent.metric a b * x v a * x v b := funext fun v => by
    simp only [metricPair, dotProduct, Matrix.mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  rw [heq]
  exact Finset.analyticAt_fun_sum Finset.univ fun a _ =>
    Finset.analyticAt_fun_sum Finset.univ fun b _ =>
      (analyticAt_const.fun_mul (hx a)).fun_mul (hx b)

private theorem sft_nextDensityHyp [P59BPHyp T_5_ft14_step_jet_calculus_v1] [P59BPHyp T_5_jet_coeff_basic] [P59BPHyp T_6_jet_trunc_lift] {N : ℕ} (next : GenerationStage (N + 1))
    {r_pt : ℝ} (den_pre : MPt → JetAlgebra (N + 1)) (d_pre : ℂ → MPt → ℂ) (c_corr : ℂ)
    (hPre : FT14LightStageDensityHyp { next with density := den_pre } r_pt d_pre) :
    FT14LightStageDensityHyp
      { next with
        density := fun x =>
          den_pre x + highestGenerator N * algebraMap ℂ _
            (c_corr * metricPair FixedTangent.metric x x) }
      r_pt
      (fun ε x => d_pre ε x + ε ^ (N + 1) * (c_corr * metricPair FixedTangent.metric x x)) := by
  intro x hx
  obtain ⟨hdA, hd0, hdT⟩ := hPre x hx
  have hquadA : AnalyticAt ℂ (fun p : ℂ × MPt => c_corr * metricPair FixedTangent.metric p.2 p.2)
      (0, x) :=
    analyticAt_const.fun_mul (sft_metricPair_analyticAt fun b =>
      AnalyticAt.comp (g := fun y : MPt => y b) (f := Prod.snd)
        ((ContinuousLinearMap.proj b : MPt →L[ℂ] ℂ).analyticAt x) analyticAt_snd)
  have htermA : AnalyticAt ℂ (fun p : ℂ × MPt =>
      p.1 ^ (N + 1) * (c_corr * metricPair FixedTangent.metric p.2 p.2)) (0, x) :=
    (analyticAt_fst.pow (N + 1)).fun_mul hquadA
  refine ⟨hdA.fun_add htermA, ?_, ?_⟩
  · simp only [zero_pow (Nat.succ_ne_zero N), zero_mul, add_zero]
    exact hd0
  · have h1 : AnalyticAt ℂ (fun ε => d_pre ε x) 0 :=
      AnalyticAt.comp (g := fun p : ℂ × MPt => d_pre p.1 p.2) (f := fun ε : ℂ => (ε, x)) hdA
        (analyticAt_id.prod analyticAt_const)
    have h2 : AnalyticAt ℂ (fun ε =>
        ε ^ (N + 1) * (c_corr * metricPair FixedTangent.metric x x)) 0 :=
      (analyticAt_id.pow (N + 1)).fun_mul analyticAt_const
    show den_pre x + highestGenerator N * algebraMap ℂ _
        (c_corr * metricPair FixedTangent.metric x x) =
      jetTrunc (N + 1) (fun ε => d_pre ε x +
        ε ^ (N + 1) * (c_corr * metricPair FixedTangent.metric x x))
    rw [C_5_ft14_step_jet_calculus_v1.1.2.2.2.2.2.1 (N + 1) h1 h2,
      sft_jetTrunc_highest_mul N (g := fun _ => c_corr * metricPair FixedTangent.metric x x)
        analyticAt_const,
      ← hdT]

private theorem sft_canonicalReadout_change_density [P59BPHyp T_5_ft14_step_jet_calculus_v1] {N : ℕ} {P : GenerationPresentation}
    (next : GenerationStage (N + 1)) {r_pt r_dir ρ₀ : ℝ}
    (den_pre den_next : MPt → JetAlgebra (N + 1))
    (d_pre d_next : ℂ → MPt → ℂ) (B : FT14LightRawBundle) (R_base : SourceStageReadout)
    (hP : IsGenerationPresentation P)
    (hGraph : FT14LightStageGraphHyp P next r_pt r_dir ρ₀)
    (hDen_pre : FT14LightStageDensityHyp { next with density := den_pre } r_pt d_pre)
    (hCan : FT14CanonicalReadoutData { next with density := den_next } r_pt r_dir ρ₀ d_next B R_base) :
    let before0 : GenerationStage (N + 1) := { next with density := den_pre }
    let g_pre := ft5RawOfAux (fun e => ft4GraphLift next.graph e (false, false)) d_pre
    let K_base : SourceStageReadout :=
      { R_base with lift := { R_base.lift with density := d_pre, rawMetric := g_pre } }
    FT14CanonicalReadoutData before0 r_pt r_dir ρ₀ d_pre B K_base := by
  intro before0 g_pre K_base
  have hJC := C_5_ft14_step_jet_calculus_v1
  have hCan0 := hCan
  obtain ⟨hpr, hdr, hdom, hgr, _, haux, _, hraw, hrd, hSR, hAn, _, _, hhit0, hpt0, hfun⟩ := hCan
  obtain ⟨hr_pos, hd_gt, hInc, hAnRaw, hPt⟩ := hSR
  obtain ⟨hG, hNine, hAct, _, _, hRay⟩ := hInc
  obtain ⟨hAnG, hAnProj, hAnAux, hAnRay, hAnBase, hAnOv, hAnCh⟩ := hAn
  have hres_pt := hJC.2.2.2.1 next hP hGraph.1 hGraph.2.1 hGraph.2.2.2.1 hGraph.2.2.2.2.2.1
  refine ⟨hpr, hdr, hdom, hgr, rfl, haux, rfl, hraw, hrd, ?_, ?_, ?_, ?_, hhit0, hpt0, hfun⟩
  · refine ⟨hr_pos, hd_gt, ⟨hG, hNine, hAct, ?_, fun _ _ _ _ => rfl, hRay⟩, ?_, hPt⟩
    · intro x hx
      rw [hpr] at hx
      obtain ⟨hdA, hd0, hdT⟩ := hDen_pre x hx
      refine ⟨hdT, fun a b => ?_⟩
      have hd_ev : ∀ᶠ ε in 𝓝 (0 : ℂ), d_pre ε x ≠ 0 :=
        (AnalyticAt.comp (g := fun p : ℂ × MPt => d_pre p.1 p.2) (f := fun ε : ℂ => (ε, x)) hdA
          (analyticAt_id.prod analyticAt_const)).continuousAt.eventually_ne hd0
      refine hJC.1.2.1 (N + 1) (hd_ev.mono fun ε hε => ?_)
      show R_base.lift.auxMetric ε x a b = d_pre ε x ^ 2 * g_pre ε x a b
      rw [haux]
      dsimp only [g_pre, ft5RawOfAux, Matrix.smul_apply, smul_eq_mul]
      field_simp [hε]
    · intro x hx
      rw [hpr] at hx
      obtain ⟨hdA, hd0, _⟩ := hDen_pre x hx
      refine ⟨hdA, fun a b => ?_⟩
      have hauxA : AnalyticAt ℂ (fun p : ℂ × MPt =>
          trialMetricOfGraph (fun e => ft4GraphLift next.graph e (false, false)) p.1 p.2 a b)
          (0, x) := by
        rw [← haux]
        exact hAnAux x (by rw [hpr]; exact hx) a b
      exact ((hdA.pow 2).fun_inv (pow_ne_zero 2 hd0)).fun_mul hauxA
  · refine ⟨hAnG, hAnProj, hAnAux, hAnRay, fun i z hz => ⟨(hAnBase i z hz).1, ?_⟩, hAnOv, hAnCh⟩
    have hz_ch : z ∈ next.chart i := by
      rcases hz with (h1 | h1) | h2
      · exact h1
      · rw [Set.mem_iUnion] at h1
        obtain ⟨j, hj⟩ := h1
        exact (hGraph.1.2.1 i j).2 hj
      · rw [Set.mem_iUnion] at h2
        obtain ⟨j, w, hw, heq⟩ := h2
        rw [hraw] at heq
        have heq' : z = k5Transition j i w := heq.trans (hres_pt.2 j i w hw)
        have hres_w : (fun q => residue (N + 1) (next.point j i w q)) = k5Transition j i w := by
          rw [← hres_pt.2 j i w hw]
          funext q
          exact (hJC.1.1 (N + 1) _).symm
        have hmem : k5Transition j i w ∈ next.overlap i j := by
          rw [← hres_w]
          exact (hGraph.1.2.2.2.2.2.1 j i w hw).1
        rw [heq']
        exact (hGraph.1.2.1 i j).2 hmem
    have hpt_in : R_base.lift.rayPoint 0 i z 0 ∈ ball (0 : MPt) r_pt := by
      rw [hpt0 i z hz_ch]
      have hbd := (hGraph.2.2.2.2.2.2.2.2.2.2.1 i z hz_ch).2.2
      rw [mem_ball_zero_iff]
      have hρ₀ : 0 < ρ₀ := hGraph.2.2.2.2.2.2.2.2.2.1
      nlinarith [norm_nonneg (ft2RayDir i z)]
    exact (hDen_pre _ hpt_in).1
  · intro ε x a b
    dsimp only [K_base, g_pre, ft5RawOfAux, Matrix.smul_apply, smul_eq_mul]
    rw [hJC.2.2.1]
  · intro x hx hd1
    dsimp only [K_base, g_pre, ft5RawOfAux]
    rw [hd1, inv_one, one_smul, ← haux]
    exact hJC.2.2.2.2.2.2.1 { next with density := den_next } d_next B R_base hGraph hCan0 hx

private theorem sft_defect_invariant_etaQuad [P59BPHyp T_5_ft14_step_jet_calculus_v1] [P59BPHyp T_5_jet_coeff_basic] [P59BPHyp T_6_jet_trunc_lift] [P59BPHyp T_6_jet_trunc_residue] {N : ℕ} {P : GenerationPresentation}
    (next : GenerationStage (N + 1)) {r_pt r_dir ρ₀ : ℝ}
    (den_pre den_next : MPt → JetAlgebra (N + 1))
    (d_pre : ℂ → MPt → ℂ) (c_corr : ℂ)
    (R_base : SourceStageReadout)
    (B_pre B_next : FT14LightRawBundle)
    (hP : IsGenerationPresentation P)
    (hGraph : FT14LightStageGraphHyp P next r_pt r_dir ρ₀)
    (hDen_pre : FT14LightStageDensityHyp { next with density := den_pre } r_pt d_pre)
    (hCan : FT14CanonicalReadoutData { next with density := den_next } r_pt r_dir ρ₀
      (fun ε x => d_pre ε x + ε ^ (N + 1) * (c_corr * metricPair FixedTangent.metric x x))
      ft14LightConstBundle R_base)
    (hc_eq : B_next.c = B_pre.c)
    (hc_ana : ∀ i j, ∀ z ∈ next.overlap i j,
      AnalyticAt ℂ (fun v : ℂ × P9Pt => B_pre.c v.1 i j v.2) (0, z) ∧
      B_pre.c 0 i j z = k5Multiplier i j z)
    (hDef_pre :
      let K_base : SourceStageReadout :=
        { R_base with lift := { R_base.lift with
            density := d_pre,
            rawMetric := ft5RawOfAux (fun e => ft4GraphLift next.graph e (false, false)) d_pre } }
      let K := ft14LightRebundle B_pre (ft4PolyTransition next.point) K_base
      ∀ i j, ∀ z ∈ next.overlap i j, ∀ q : Fin 2,
        jetTrunc (N + 1) (fun ε => finiteSourceOpticalDefect K.lift ε i j z q) = 0) :
    let R_next := ft14LightRebundle B_next (ft4PolyTransition next.point) R_base
    ∀ i j, ∀ z ∈ next.overlap i j, ∀ q : Fin 2,
      jetTrunc (N + 1) (fun ε => finiteSourceOpticalDefect R_next.lift ε i j z q) = 0 := by
  intro R_next i j z hz q
  have hJC := C_5_ft14_step_jet_calculus_v1
  let d_next : ℂ → MPt → ℂ := fun ε x =>
    d_pre ε x + ε ^ (N + 1) * (c_corr * metricPair FixedTangent.metric x x)
  let K_base : SourceStageReadout :=
    { R_base with lift := { R_base.lift with
        density := d_pre,
        rawMetric := ft5RawOfAux (fun e => ft4GraphLift next.graph e (false, false)) d_pre } }
  let K := ft14LightRebundle B_pre (ft4PolyTransition next.point) K_base
  have hρ₀ : 0 < ρ₀ := hGraph.2.2.2.2.2.2.2.2.2.1
  have hz_ch : z ∈ next.chart i := (hGraph.1.2.1 i j).2 hz
  have hres_pt := hJC.2.2.2.1 next hP hGraph.1 hGraph.2.1 hGraph.2.2.2.1 hGraph.2.2.2.2.2.1
  have hw_k5 : z ∈ k5Overlap i j := hres_pt.1 i j z hz
  have hφ0 : ft4PolyTransition next.point 0 i j z = k5Transition i j z := hres_pt.2 i j z hz
  have hw_ch : k5Transition i j z ∈ next.chart j := by
    have hres_w : (fun m => residue (N + 1) (next.point i j z m)) = k5Transition i j z := by
      rw [← hφ0]
      funext m
      exact (hJC.1.1 (N + 1) _).symm
    have hmem : k5Transition i j z ∈ next.overlap j i := by
      rw [← hres_w]
      exact (hGraph.1.2.2.2.2.2.1 i j z hz).1
    exact (hGraph.1.2.1 j i).2 hmem
  have hw_base : ft4PolyTransition next.point 0 i j z ∈ readoutRayBase next R_base j := by
    right; rw [Set.mem_iUnion]; refine ⟨i, ?_⟩
    show ∃ w ∈ next.overlap i j, ft4PolyTransition next.point 0 i j z =
      match R_base.lift.raw 0 with | (_, _, φ, _, _, _, _, _, _, _, _) => φ i j w
    refine ⟨z, hz, ?_⟩
    simp only [hCan.2.2.2.2.2.2.2.1, ft14LightBundleRaw]
  have hφA : AnalyticAt ℂ (fun ε => ft4PolyTransition next.point ε i j z) 0 :=
    AnalyticAt.pi fun m => by
      have hpt := hCan.2.2.2.2.2.2.2.2.2.1.2.2.2.2 i j z hz m
      rw [hCan.2.2.2.2.2.2.2.1] at hpt
      exact AnalyticAt.comp (g := fun p : ℂ × P9Pt => ft4PolyTransition next.point p.1 i j p.2 m)
        (f := fun ε : ℂ => (ε, z)) hpt.1 (analyticAt_id.prod analyticAt_const)
  have hxiA : ∀ a : Index, AnalyticAt ℂ (fun v : ℂ × ℂ => R_base.lift.rayPoint v.1 i z v.2 a) (0, 0) :=
    fun a => (hCan.2.2.2.2.2.2.2.2.2.2.1.2.2.2.1 i z (Or.inl hz_ch) 0
      (by rw [hCan.2.2.1]; exact mem_ball_self hρ₀)).1 a
  have hxjA : ∀ a : Index, AnalyticAt ℂ (fun v : ℂ × ℂ =>
      R_base.lift.rayPoint v.1 j (ft4PolyTransition next.point v.1 i j z) v.2 a) (0, 0) := fun a =>
    AnalyticAt.comp (g := fun u : ℂ × P9Pt × ℂ => R_base.lift.rayPoint u.1 j u.2.1 u.2.2 a)
      (f := fun v : ℂ × ℂ => (v.1, ft4PolyTransition next.point v.1 i j z, v.2))
      ((hCan.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.1 j _ hw_base).1 a)
      (analyticAt_fst.prod ((AnalyticAt.comp (g := fun ε => ft4PolyTransition next.point ε i j z)
        (f := Prod.fst) hφA analyticAt_fst).prod analyticAt_snd))
  have hτA : AnalyticAt ℂ (fun ε => R_base.lift.hitTime ε i j z) 0 :=
    (hCan.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.1 i j z hz).1
  have hτ0 : R_base.lift.hitTime 0 i j z = ft2HitTime i j z :=
    hCan.2.2.2.2.2.2.2.2.2.2.2.2.2.1 i j z hz
  have hτ0_in : R_base.lift.hitTime 0 i j z ∈ ball (0 : ℂ) ρ₀ := by
    rw [hτ0, mem_ball_zero_iff]; exact hGraph.2.2.2.2.2.2.2.2.2.2.2 i j z hz
  have hFA : ∀ r s : Fin 2, AnalyticAt ℂ
      (fun ε => R_base.lift.fundamental ε i (R_base.lift.hitTime ε i j z) z r s) 0 := fun r s =>
    AnalyticAt.comp (g := fun v : ℂ × ℂ => R_base.lift.fundamental v.1 i v.2 z r s)
      (f := fun ε => (ε, R_base.lift.hitTime ε i j z))
      ((hCan.2.2.2.2.2.2.2.2.2.2.1.2.2.2.1 i z (Or.inl hz_ch) _
        (by rw [hCan.2.2.1]; exact hτ0_in)).2.2.1 r s) (analyticAt_id.prod hτA)
  have hcA : AnalyticAt ℂ (fun ε => B_pre.c ε i j z) 0 :=
    AnalyticAt.comp (g := fun v : ℂ × P9Pt => B_pre.c v.1 i j v.2) (f := fun ε : ℂ => (ε, z))
      (hc_ana i j z hz).1 (analyticAt_id.prod analyticAt_const)
  let f : MPt → ℂ := fun x => c_corr * metricPair FixedTangent.metric x x
  let L_f : RawSourceOpticalLift := { K.lift with density := fun _ x => f x }
  have hdef_split : (fun ε => finiteSourceOpticalDefect R_next.lift ε i j z q) =ᶠ[𝓝 (0 : ℂ)]
      fun ε => finiteSourceOpticalDefect K.lift ε i j z q +
        ε ^ (N + 1) * finiteSourceOpticalDefect L_f ε i j z q := by
    have hx0_i_in : R_base.lift.rayPoint 0 i z 0 ∈ ball (0 : MPt) r_pt :=
      (hJC.2.2.2.2.2.2.2.2.1 { next with density := den_next } d_next ft14LightConstBundle R_base
        hGraph hCan hz_ch (mem_ball_self hρ₀)).2
    have hx0_j_in : R_base.lift.rayPoint 0 j (ft4PolyTransition next.point 0 i j z) 0 ∈ ball (0 : MPt) r_pt := by
      rw [hφ0]
      exact (hJC.2.2.2.2.2.2.2.2.1 { next with density := den_next } d_next ft14LightConstBundle R_base
        hGraph hCan hw_ch (mem_ball_self hρ₀)).2
    have hxi_ev : ∀ᶠ ε in 𝓝 (0 : ℂ), AnalyticAt ℂ (R_base.lift.rayPoint ε i z) 0 :=
      ((continuousAt_id.prodMk (continuousAt_const : ContinuousAt (fun _ : ℂ => (0 : ℂ)) 0)).eventually
        (AnalyticAt.pi hxiA).eventually_analyticAt).mono fun ε hε =>
        AnalyticAt.comp (g := fun v : ℂ × ℂ => R_base.lift.rayPoint v.1 i z v.2)
          (f := fun t : ℂ => (ε, t)) hε (analyticAt_const.prod analyticAt_id)
    have hxj_ev : ∀ᶠ ε in 𝓝 (0 : ℂ), AnalyticAt ℂ
        (R_base.lift.rayPoint ε j (ft4PolyTransition next.point ε i j z)) 0 :=
      ((continuousAt_id.prodMk (continuousAt_const : ContinuousAt (fun _ : ℂ => (0 : ℂ)) 0)).eventually
        (AnalyticAt.pi hxjA).eventually_analyticAt).mono fun ε hε =>
        AnalyticAt.comp (g := fun v : ℂ × ℂ =>
            R_base.lift.rayPoint v.1 j (ft4PolyTransition next.point v.1 i j z) v.2)
          (f := fun t : ℂ => (ε, t)) hε (analyticAt_const.prod analyticAt_id)
    have hxi0_A : AnalyticAt ℂ (fun ε => R_base.lift.rayPoint ε i z 0) 0 :=
      AnalyticAt.comp (g := fun v : ℂ × ℂ => R_base.lift.rayPoint v.1 i z v.2)
        (f := fun ε : ℂ => (ε, (0 : ℂ))) (AnalyticAt.pi hxiA) (analyticAt_id.prod analyticAt_const)
    have hxj0_A : AnalyticAt ℂ (fun ε => R_base.lift.rayPoint ε j (ft4PolyTransition next.point ε i j z) 0) 0 :=
      AnalyticAt.comp (g := fun v : ℂ × ℂ =>
          R_base.lift.rayPoint v.1 j (ft4PolyTransition next.point v.1 i j z) v.2)
        (f := fun ε : ℂ => (ε, (0 : ℂ))) (AnalyticAt.pi hxjA) (analyticAt_id.prod analyticAt_const)
    have hdi_ev : ∀ᶠ ε in 𝓝 (0 : ℂ), AnalyticAt ℂ (d_pre ε) (R_base.lift.rayPoint ε i z 0) :=
      ((continuousAt_id.prodMk hxi0_A.continuousAt).eventually
        (hDen_pre _ hx0_i_in).1.eventually_analyticAt).mono fun ε hε =>
        AnalyticAt.comp (g := fun p : ℂ × MPt => d_pre p.1 p.2) (f := fun u : MPt => (ε, u)) hε
          (analyticAt_const.prod analyticAt_id)
    have hdj_ev : ∀ᶠ ε in 𝓝 (0 : ℂ), AnalyticAt ℂ (d_pre ε)
        (R_base.lift.rayPoint ε j (ft4PolyTransition next.point ε i j z) 0) :=
      ((continuousAt_id.prodMk hxj0_A.continuousAt).eventually
        (hDen_pre _ hx0_j_in).1.eventually_analyticAt).mono fun ε hε =>
        AnalyticAt.comp (g := fun p : ℂ × MPt => d_pre p.1 p.2) (f := fun u : MPt => (ε, u)) hε
          (analyticAt_const.prod analyticAt_id)
    filter_upwards [hxi_ev, hxj_ev, hdi_ev, hdj_ev] with ε hxiε hxjε hdiε hdjε
    have hf_diff : ∀ y : MPt, DifferentiableAt ℂ f y := fun y =>
      (analyticAt_const.fun_mul
        (sft_metricPair_analyticAt (fun a => (ContinuousLinearMap.proj a : MPt →L[ℂ] ℂ).analyticAt y))).differentiableAt
    have hst_split : ∀ (m : K5Chart) (w : P9Pt),
        DifferentiableAt ℂ (R_base.lift.rayPoint ε m w) 0 →
        DifferentiableAt ℂ (d_pre ε) (R_base.lift.rayPoint ε m w 0) →
        ∀ r : Fin 2, finiteSourceState R_next.lift ε m w r =
          finiteSourceState K.lift ε m w r + ε ^ (N + 1) * finiteSourceState L_f ε m w r := by
      intro m w hxw hdw r
      fin_cases r
      · change R_base.lift.density ε (R_base.lift.rayPoint ε m w 0) =
          d_pre ε (R_base.lift.rayPoint ε m w 0) + ε ^ (N + 1) * f (R_base.lift.rayPoint ε m w 0)
        rw [hCan.2.2.2.2.1]
      · change deriv (fun t => R_base.lift.density ε (R_base.lift.rayPoint ε m w t)) 0 =
          deriv (fun t => d_pre ε (R_base.lift.rayPoint ε m w t)) 0 +
          ε ^ (N + 1) * deriv (fun t => f (R_base.lift.rayPoint ε m w t)) 0
        have heq : (fun t => R_base.lift.density ε (R_base.lift.rayPoint ε m w t)) =
            fun t => d_pre ε (R_base.lift.rayPoint ε m w t) +
              ε ^ (N + 1) * f (R_base.lift.rayPoint ε m w t) := funext fun t => by
          rw [hCan.2.2.2.2.1]
        rw [heq]
        have hd1 : DifferentiableAt ℂ (fun t => d_pre ε (R_base.lift.rayPoint ε m w t)) 0 :=
          hdw.comp 0 hxw
        have hd2 : DifferentiableAt ℂ (fun t => f (R_base.lift.rayPoint ε m w t)) 0 :=
          (hf_diff _).comp 0 hxw
        have hda : HasDerivAt (fun t => d_pre ε (R_base.lift.rayPoint ε m w t) +
              ε ^ (N + 1) * f (R_base.lift.rayPoint ε m w t))
            (deriv (fun t => d_pre ε (R_base.lift.rayPoint ε m w t)) 0 +
              ε ^ (N + 1) * deriv (fun t => f (R_base.lift.rayPoint ε m w t)) 0) 0 :=
          hd1.hasDerivAt.add (hd2.hasDerivAt.const_mul (ε ^ (N + 1)))
        exact hda.deriv
    have hsi := hst_split i z hxiε.differentiableAt hdiε.differentiableAt
    have hsj := hst_split j (ft4PolyTransition next.point ε i j z) hxjε.differentiableAt hdjε.differentiableAt
    have hM_eq : finiteSourceOpticalMatrix R_next.lift ε i j z =
        finiteSourceOpticalMatrix K.lift ε i j z := by
      unfold finiteSourceOpticalMatrix
      change !![1, 0; 0, B_next.c ε i j z] *
          R_base.lift.fundamental ε i (R_base.lift.hitTime ε i j z) z =
        !![1, 0; 0, B_pre.c ε i j z] *
          R_base.lift.fundamental ε i (R_base.lift.hitTime ε i j z) z
      rw [hc_eq]
    have hML_eq : finiteSourceOpticalMatrix L_f ε i j z =
        finiteSourceOpticalMatrix K.lift ε i j z := rfl
    show finiteSourceState R_next.lift ε j (ft4PolyTransition next.point ε i j z) q -
        ((finiteSourceOpticalMatrix R_next.lift ε i j z).mulVec
          (finiteSourceState R_next.lift ε i z)) q =
      (finiteSourceState K.lift ε j (ft4PolyTransition next.point ε i j z) q -
        ((finiteSourceOpticalMatrix K.lift ε i j z).mulVec
          (finiteSourceState K.lift ε i z)) q) +
      ε ^ (N + 1) * (finiteSourceState L_f ε j (ft4PolyTransition next.point ε i j z) q -
        ((finiteSourceOpticalMatrix L_f ε i j z).mulVec
          (finiteSourceState L_f ε i z)) q)
    rw [hM_eq, hML_eq, hsj q]
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hsi 0, hsi 1]
    ring
  have hK_defA : AnalyticAt ℂ (fun ε => finiteSourceOpticalDefect K.lift ε i j z q) 0 := by
    have hx0_i_in : R_base.lift.rayPoint 0 i z 0 ∈ ball (0 : MPt) r_pt :=
      (hJC.2.2.2.2.2.2.2.2.1 { next with density := den_next } d_next ft14LightConstBundle R_base
        hGraph hCan hz_ch (mem_ball_self hρ₀)).2
    have hx0_j_in : R_base.lift.rayPoint 0 j (ft4PolyTransition next.point 0 i j z) 0 ∈ ball (0 : MPt) r_pt := by
      rw [hφ0]
      exact (hJC.2.2.2.2.2.2.2.2.1 { next with density := den_next } d_next ft14LightConstBundle R_base
        hGraph hCan hw_ch (mem_ball_self hρ₀)).2
    have hdi2 : AnalyticAt ℂ (fun v : ℂ × ℂ => d_pre v.1 (R_base.lift.rayPoint v.1 i z v.2)) (0, 0) :=
      AnalyticAt.comp (g := fun p : ℂ × MPt => d_pre p.1 p.2)
        (f := fun v : ℂ × ℂ => (v.1, R_base.lift.rayPoint v.1 i z v.2))
        (hDen_pre _ hx0_i_in).1 (analyticAt_fst.prod (AnalyticAt.pi hxiA))
    have hdj2 : AnalyticAt ℂ (fun v : ℂ × ℂ =>
        d_pre v.1 (R_base.lift.rayPoint v.1 j (ft4PolyTransition next.point v.1 i j z) v.2)) (0, 0) :=
      AnalyticAt.comp (g := fun p : ℂ × MPt => d_pre p.1 p.2)
        (f := fun v : ℂ × ℂ => (v.1, R_base.lift.rayPoint v.1 j (ft4PolyTransition next.point v.1 i j z) v.2))
        (hDen_pre _ hx0_j_in).1 (analyticAt_fst.prod (AnalyticAt.pi hxjA))
    have hsiA : ∀ r : Fin 2, AnalyticAt ℂ (fun ε => finiteSourceState K.lift ε i z r) 0 := fun r => by
      fin_cases r
      · exact AnalyticAt.comp (g := fun v : ℂ × ℂ => d_pre v.1 (R_base.lift.rayPoint v.1 i z v.2))
          (f := fun ε : ℂ => (ε, (0 : ℂ))) hdi2 (analyticAt_id.prod analyticAt_const)
      · exact AnalyticAt.comp
          (g := fun v : ℂ × ℂ => deriv (fun t => d_pre v.1 (R_base.lift.rayPoint v.1 i z t)) v.2)
          (f := fun ε : ℂ => (ε, (0 : ℂ))) (hJC.2.1.2.1 hdi2)
          (analyticAt_id.prod analyticAt_const)
    have hsjA : ∀ r : Fin 2, AnalyticAt ℂ
        (fun ε => finiteSourceState K.lift ε j (ft4PolyTransition next.point ε i j z) r) 0 := fun r => by
      fin_cases r
      · exact AnalyticAt.comp
          (g := fun v : ℂ × ℂ => d_pre v.1 (R_base.lift.rayPoint v.1 j (ft4PolyTransition next.point v.1 i j z) v.2))
          (f := fun ε : ℂ => (ε, (0 : ℂ))) hdj2 (analyticAt_id.prod analyticAt_const)
      · exact AnalyticAt.comp
          (g := fun v : ℂ × ℂ => deriv (fun t =>
            d_pre v.1 (R_base.lift.rayPoint v.1 j (ft4PolyTransition next.point v.1 i j z) t)) v.2)
          (f := fun ε : ℂ => (ε, (0 : ℂ))) (hJC.2.1.2.1 hdj2)
          (analyticAt_id.prod analyticAt_const)
    show AnalyticAt ℂ (fun ε => finiteSourceState K.lift ε j (ft4PolyTransition next.point ε i j z) q -
      ((!![1, 0; 0, B_pre.c ε i j z] * R_base.lift.fundamental ε i (R_base.lift.hitTime ε i j z) z).mulVec
        (finiteSourceState K.lift ε i z)) q) 0
    have hMA : ∀ r s : Fin 2, AnalyticAt ℂ
        (fun ε => (!![1, 0; 0, B_pre.c ε i j z] *
          R_base.lift.fundamental ε i (R_base.lift.hitTime ε i j z) z) r s) 0 := fun r s => by
      fin_cases r <;> fin_cases s
      · simpa [Matrix.mul_apply, Fin.sum_univ_two] using hFA 0 0
      · simpa [Matrix.mul_apply, Fin.sum_univ_two] using hFA 0 1
      · simpa [Matrix.mul_apply, Fin.sum_univ_two] using hcA.fun_mul (hFA 1 0)
      · simpa [Matrix.mul_apply, Fin.sum_univ_two] using hcA.fun_mul (hFA 1 1)
    exact (hsjA q).fun_sub (Finset.analyticAt_fun_sum Finset.univ fun s _ =>
      (hMA q s).fun_mul (hsiA s))
  have hLf_defA : AnalyticAt ℂ (fun ε => finiteSourceOpticalDefect L_f ε i j z q) 0 := by
    have hfi2 : AnalyticAt ℂ (fun v : ℂ × ℂ => f (R_base.lift.rayPoint v.1 i z v.2)) (0, 0) :=
      analyticAt_const.fun_mul (sft_metricPair_analyticAt hxiA)
    have hfj2 : AnalyticAt ℂ (fun v : ℂ × ℂ =>
        f (R_base.lift.rayPoint v.1 j (ft4PolyTransition next.point v.1 i j z) v.2)) (0, 0) :=
      analyticAt_const.fun_mul (sft_metricPair_analyticAt hxjA)
    have hsiA : ∀ r : Fin 2, AnalyticAt ℂ (fun ε => finiteSourceState L_f ε i z r) 0 := fun r => by
      fin_cases r
      · exact AnalyticAt.comp (g := fun v : ℂ × ℂ => f (R_base.lift.rayPoint v.1 i z v.2))
          (f := fun ε : ℂ => (ε, (0 : ℂ))) hfi2 (analyticAt_id.prod analyticAt_const)
      · exact AnalyticAt.comp
          (g := fun v : ℂ × ℂ => deriv (fun t => f (R_base.lift.rayPoint v.1 i z t)) v.2)
          (f := fun ε : ℂ => (ε, (0 : ℂ))) (hJC.2.1.2.1 hfi2)
          (analyticAt_id.prod analyticAt_const)
    have hsjA : ∀ r : Fin 2, AnalyticAt ℂ
        (fun ε => finiteSourceState L_f ε j (ft4PolyTransition next.point ε i j z) r) 0 := fun r => by
      fin_cases r
      · exact AnalyticAt.comp
          (g := fun v : ℂ × ℂ => f (R_base.lift.rayPoint v.1 j (ft4PolyTransition next.point v.1 i j z) v.2))
          (f := fun ε : ℂ => (ε, (0 : ℂ))) hfj2 (analyticAt_id.prod analyticAt_const)
      · exact AnalyticAt.comp
          (g := fun v : ℂ × ℂ => deriv (fun t =>
            f (R_base.lift.rayPoint v.1 j (ft4PolyTransition next.point v.1 i j z) t)) v.2)
          (f := fun ε : ℂ => (ε, (0 : ℂ))) (hJC.2.1.2.1 hfj2)
          (analyticAt_id.prod analyticAt_const)
    have hMA : ∀ r s : Fin 2, AnalyticAt ℂ
        (fun ε => (!![1, 0; 0, B_pre.c ε i j z] *
          R_base.lift.fundamental ε i (R_base.lift.hitTime ε i j z) z) r s) 0 := fun r s => by
      fin_cases r <;> fin_cases s
      · simpa [Matrix.mul_apply, Fin.sum_univ_two] using hFA 0 0
      · simpa [Matrix.mul_apply, Fin.sum_univ_two] using hFA 0 1
      · simpa [Matrix.mul_apply, Fin.sum_univ_two] using hcA.fun_mul (hFA 1 0)
      · simpa [Matrix.mul_apply, Fin.sum_univ_two] using hcA.fun_mul (hFA 1 1)
    show AnalyticAt ℂ (fun ε => finiteSourceState L_f ε j (ft4PolyTransition next.point ε i j z) q -
      ((!![1, 0; 0, B_pre.c ε i j z] * R_base.lift.fundamental ε i (R_base.lift.hitTime ε i j z) z).mulVec
        (finiteSourceState L_f ε i z)) q) 0
    exact (hsjA q).fun_sub (Finset.analyticAt_fun_sum Finset.univ fun s _ =>
      (hMA q s).fun_mul (hsiA s))
  have hLf_zero : finiteSourceOpticalDefect L_f 0 i j z q = 0 := by
    let x₀ : MPt := ft2RayBase i z
    let k : MPt := ft2RayDir i z
    let τ₀ : ℂ := ft2HitTime i j z
    have hnull : metricPair FixedTangent.metric k k = 0 := hJC.2.2.2.2.1 i z
    let A0 : ℂ := c_corr * metricPair FixedTangent.metric x₀ x₀
    let B0 : ℂ := 2 * c_corr * metricPair FixedTangent.metric x₀ k
    have hf_line : ∀ t : ℂ, f (x₀ + t • k) = A0 + B0 * t := fun t => by
      dsimp only [f, A0, B0]
      rw [sft_metricPair_line x₀ k t, hnull, zero_mul, add_zero]
      ring
    have hray_i_ev : (fun t => f (R_base.lift.rayPoint 0 i z t)) =ᶠ[𝓝 (0 : ℂ)] fun t => A0 + B0 * t :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds (mem_ball_self hρ₀)) fun t ht => by
        dsimp only
        rw [(hJC.2.2.2.2.2.2.2.2.1 { next with density := den_next } d_next ft14LightConstBundle R_base
          hGraph hCan hz_ch ht).1]
        exact hf_line t
    have hland0 : ft2RayBase j (k5Transition i j z) = x₀ + τ₀ • k := by
      have hl := (hCan.2.2.2.2.2.2.2.2.2.1.2.2.1.2.2.2.2.2 i j z hz).2.2.2.2.1
      funext a
      have hr := congrArg (residue (N + 1)) (hl a)
      rw [C_6_jet_trunc_residue, C_6_jet_trunc_residue, hCan.2.2.2.2.2.2.2.1] at hr
      have hL := (hJC.2.2.2.2.2.2.2.2.1 { next with density := den_next } d_next ft14LightConstBundle R_base
        hGraph hCan hz_ch hτ0_in).1
      have hR := (hJC.2.2.2.2.2.2.2.2.1 { next with density := den_next } d_next ft14LightConstBundle R_base
        hGraph hCan hw_ch (mem_ball_self hρ₀)).1
      change R_base.lift.rayPoint 0 i z (R_base.lift.hitTime 0 i j z) a =
        R_base.lift.rayPoint 0 j (ft4PolyTransition next.point 0 i j z) 0 a at hr
      rw [hφ0, hR, hL, hτ0] at hr
      simpa [ft2RayPoint, x₀, k, τ₀] using hr.symm
    have hdir_mul : ft2RayDir j (k5Transition i j z) = k5Multiplier i j z • k :=
      hJC.2.2.2.2.2.1 i j z hw_k5
    have hray_j_ev : (fun t => f (R_base.lift.rayPoint 0 j (ft4PolyTransition next.point 0 i j z) t)) =ᶠ[𝓝 (0 : ℂ)]
        fun t => A0 + B0 * (τ₀ + k5Multiplier i j z * t) :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds (mem_ball_self hρ₀)) fun t ht => by
        dsimp only
        rw [hφ0, (hJC.2.2.2.2.2.2.2.2.1 { next with density := den_next } d_next ft14LightConstBundle R_base
          hGraph hCan hw_ch ht).1]
        have hpt_eq : ft2RayPoint j (k5Transition i j z) t =
            x₀ + (τ₀ + k5Multiplier i j z * t) • k := by
          unfold ft2RayPoint
          rw [hland0, hdir_mul, smul_smul, add_assoc, ← add_smul, mul_comm]
        rw [hpt_eq]
        exact hf_line _
    have hF0 : R_base.lift.fundamental 0 i (R_base.lift.hitTime 0 i j z) z = !![1, τ₀; 0, 1] := by
      have h := hJC.2.2.2.2.2.2.2.2.2.2.2 { next with density := den_next } d_next
        ft14LightConstBundle R_base hGraph hCan hz_ch hτ0_in
      dsimp only [τ₀]
      rw [hτ0] at h ⊢
      exact h
    have hsi0 : finiteSourceState L_f 0 i z 0 = A0 := by
      show f (R_base.lift.rayPoint 0 i z 0) = A0
      have h := hray_i_ev.self_of_nhds
      simpa using h
    have hsi1 : finiteSourceState L_f 0 i z 1 = B0 := by
      show deriv (fun t => f (R_base.lift.rayPoint 0 i z t)) 0 = B0
      rw [hray_i_ev.deriv_eq]
      have hd : HasDerivAt (fun t : ℂ => A0 + B0 * t) B0 0 := by
        simpa using ((hasDerivAt_id (0 : ℂ)).const_mul B0).const_add A0
      exact hd.deriv
    have hsj0 : finiteSourceState L_f 0 j (ft4PolyTransition next.point 0 i j z) 0 = A0 + B0 * τ₀ := by
      show f (R_base.lift.rayPoint 0 j (ft4PolyTransition next.point 0 i j z) 0) = A0 + B0 * τ₀
      have h := hray_j_ev.self_of_nhds
      simpa using h
    have hsj1 : finiteSourceState L_f 0 j (ft4PolyTransition next.point 0 i j z) 1 =
        k5Multiplier i j z * B0 := by
      show deriv (fun t => f (R_base.lift.rayPoint 0 j (ft4PolyTransition next.point 0 i j z) t)) 0 = _
      rw [hray_j_ev.deriv_eq]
      have hd : HasDerivAt (fun t : ℂ => A0 + B0 * (τ₀ + k5Multiplier i j z * t))
          (B0 * k5Multiplier i j z) 0 := by
        have h1 := ((hasDerivAt_id (0 : ℂ)).const_mul (k5Multiplier i j z)).const_add τ₀
        simpa using (h1.const_mul B0).const_add A0
      rw [hd.deriv, mul_comm]
    show finiteSourceState L_f 0 j (ft4PolyTransition next.point 0 i j z) q -
      ((!![1, 0; 0, B_pre.c 0 i j z] * R_base.lift.fundamental 0 i (R_base.lift.hitTime 0 i j z) z).mulVec
        (finiteSourceState L_f 0 i z)) q = 0
    rw [hF0, (hc_ana i j z hz).2]
    fin_cases q
    · simp [Matrix.mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_two, hsj0, hsi0, hsi1,
        mul_comm B0 τ₀]
    · simp [Matrix.mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_two, hsj1, hsi0, hsi1]
  have hpowA : AnalyticAt ℂ (fun ε : ℂ => ε ^ (N + 1)) 0 := analyticAt_id.pow (N + 1)
  rw [hJC.1.2.1 (N + 1) hdef_split,
    hJC.1.2.2.2.2.2.1 (N + 1) hK_defA (hpowA.fun_mul hLf_defA),
    hDef_pre i j z hz q, zero_add, sft_jetTrunc_highest_mul N hLf_defA, hLf_zero, map_zero,
    mul_zero]

/-! ## Pointwise V2 strict single step for arbitrary `IsP59RepairPresentation P` -/

private theorem p59_bp_pointwise_step
    [P59BPHyp T_5_4_strict_step_tractor_affine_v2]
    [P59BPHyp T_5_7_strict_contact_multiplier_v1]
    [P59BPHyp T_5_ft13_zero_seed_class_v1]
    [P59BPHyp T_5_ft14_base_stage_v1]
    [P59BPHyp T_5_ft14_light_stage_readout_v1]
    [P59BPHyp T_5_ft14_step_jet_calculus_v1]
    [P59BPHyp T_5_ft14_step_moser_graph_v1]
    [P59BPHyp T_5_ft14_step_s1_unconditional_v1]
    [P59BPHyp T_5_ft14_step_s4_of_zero_seed_v1]
    [P59BPHyp T_5_ft14_step_s5_unconditional_v1]
    [P59BPHyp T_5_ft14_step_s6_unconditional_v1]
    [P59BPHyp T_5_ft14_step_tractor_affine_v1]
    [P59BPHyp T_5_ft14_trial_schouten_zero_v1]
    [P59BPHyp T_5_ft3_trial_schouten_v1]
    [P59BPHyp T_5_ft5_nine_density_v1]
    [P59BPHyp T_5_ideal_calculus]
    [P59BPHyp T_5_jet_coeff_basic]
    [P59BPHyp T_5_jet_lift]
    [P59BPHyp T_6_jet_trunc_lift]
    [P59BPHyp T_6_jet_trunc_residue]
    [P59BPHyp T_6_jet_trunc_truncate]
    [P59BPHyp T_holo_osgood]
    {k N : ℕ} {P : GenerationPresentation} {a : GenerationInput k} {p : GenerationParam k}
    {C : GenerationStage N} {R : SourceStageReadout}
    (hPR : IsP59RepairPresentation P) (hIn : IsGenerationInput a)
    (hp : p ∈ a.base) (hFullInv : IsFT14MoserStageInvariant P a p C R) :
    ∃ O : Sec5StepOutput N,
      IsSec5Step P a p C O ∧
      IsFT14MoserStageInvariant P a p O.next O.nextReadout ∧
      IsStrictCorrectedSourceStageV2 (a.label p) (a.input p) O.next O.nextReadout ∧
      IsAnalyticSourceReadout O.trial O.trialReadout ∧
      IsAnalyticSourceReadout O.beforeConstant O.beforeConstantReadout ∧
      IsStrictSourceContactMultiplierV2 O.beforeConstant O.beforeConstantReadout ∧
      (∀ i, O.beforeConstant.chart i = O.next.chart i) ∧
      (∀ i j, O.beforeConstant.overlap i j = O.next.overlap i j) := by
  classical
  have hP : IsGenerationPresentation P := hPR.1
  let R_guard : ℝ := (3 : ℝ)
  have hS1 : FT14StepS1Supply P R_guard a :=
    C_5_ft14_step_s1_unconditional_v1.1 ⟨hP, hPR.2.2.2.2.2.1⟩ 3 (by norm_num) a hIn
  have hS4 : FT14StepS4Supply P R_guard a :=
    C_5_ft14_step_s4_of_zero_seed_v1.2.1
      ⟨hP, hPR.2.1, hPR.2.2.1, hPR.2.2.2.1, hPR.2.2.2.2.1⟩ a hIn
      (C_5_ft13_zero_seed_class_v1 P 3 a hP hPR.2.2.1 hIn)
  have hS5 : FT14StepS5Supply P R_guard a :=
    C_5_ft14_step_s5_unconditional_v1.2.1
      ⟨hP, hPR.2.1, hPR.2.2.1, hPR.2.2.2.1, hPR.2.2.2.2.1⟩ a
  have hS6 : FT14StepS6MetricSupply P R_guard a :=
    C_5_ft14_step_s6_unconditional_v1.1 P 3 a hP hPR.2.2.2.1
  have hSch : FT3TrialSchoutenSupply := C_5_ft3_trial_schouten_v1
  have hSchouten : FT14TrialSchoutenZeroSpec := C_5_ft14_trial_schouten_zero_v1
  have hRead : FT14LightStageReadoutSpec := C_5_ft14_light_stage_readout_v1.1
  have hMoser : FT14StepMoserGraphSupply P := C_5_ft14_step_moser_graph_v1 P hP
  have hJC := C_5_ft14_step_jet_calculus_v1
  have ⟨hInvP, hFlatPtC, hFlatDenC, hFlatGC_all, hNorm4C, hAnC, hMkC⟩ := hFullInv
  have hrR : 0 < R.pointRadius := hInvP.1.1.1
  -- Step 1: S-1 repair + trial atlas on paired tube `(δ, r)`
  obtain ⟨δ, r, zeroLift, trial0, D_trial, hδ, hr1, hrG, hTrChart0, hTrOv0, hTrCG0, hD0, hRep0⟩ :=
    hS1 p hp N C R hFullInv
  have hRep0_save := hRep0
  obtain ⟨-, hfin_t0, -, -, -, hlog_t0, hpt_t0, -, hov_t0_prev, -, -⟩ := hRep0
  -- Step 2: Moser graph on `trial0`
  obtain ⟨δ', r_t, g_trial_fin, r_pt_t, r_dir_t, ρ₀_t, hδ', hδ'_le, hr_t1, hr_t_le, hle_t,
      hGraph_t, hRestr_t, hNorm4_t⟩ :=
    hMoser C R R.pointRadius hrR hInvP.1.1 hAnC hInvP.2.1 hInvP.2.2.1 hFlatPtC hFlatGC_all hNorm4C
      δ r trial0 hδ hr1 hTrChart0 hTrOv0 hov_t0_prev hfin_t0 hpt_t0
      (fun i j hij z hz t ht => (hlog_t0 i j hij z hz).2 t ht) hTrCG0
  let trial : GenerationStage (N + 1) :=
    { trial0 with
      chart := fun _ => k5Tube δ' r_t
      overlap := supplementTubeOverlap δ' r_t
      graph := g_trial_fin }
  have hTrCh_sub : ∀ i, trial.chart i ⊆ trial0.chart i := fun i => by
    show k5Tube δ' r_t ⊆ trial0.chart i
    rw [hTrChart0]
    exact sft_tube_sub hδ'_le hr_t_le
  have hTrOv_sub : ∀ i j, trial.overlap i j ⊆ trial0.overlap i j := fun i j => by
    show supplementTubeOverlap δ' r_t i j ⊆ trial0.overlap i j
    rw [hTrOv0]
    exact sft_overlap_sub hδ'_le hr_t_le i j
  have hTrCG : ∀ i j m, trial.logCoeff i j m ∈ k5CubicGauge (trial.overlap j i) :=
    fun i j m => sft_cubicGauge_mono (hfin_t0.2.1 j i).1 (hGraph_t.1.2.1 j i).1
      (hTrOv_sub j i) (hTrCG0 i j m)
  have hRep_trial : Sec5StepRepair P a p C
      ⟨{ trial with trialDefect := D_trial }, sec5JunkReadout, zeroLift, trial,
        sec5JunkReadout, sec5JunkStage (N + 1), sec5JunkReadout⟩ :=
    sft_stepRepair_shrink_trial hRep0_save hGraph_t.1 hTrCh_sub hTrOv_sub
  have hr_tG : r_t < R_guard := hr_t_le.trans_lt hrG
  have hov_t_prev : ∀ i j, trial.overlap i j ⊆ C.overlap i j :=
    fun i j => (hTrOv_sub i j).trans (hov_t0_prev i j)
  -- Step 3: Canonical trial readout `T` and trial Schouten data
  let trial0d : GenerationStage (N + 1) :=
    { trial with density := fun x => jetCoeffLift N (C.density x) }
  have hDen_t : FT14LightStageDensityHyp trial0d r_pt_t (ft4LiftedDensity C) :=
    sft_trialDensityHyp C R trial hInvP.1.1 hle_t
  obtain ⟨T, hT_can⟩ := hRead trial0d (ft4LiftedDensity C) ft14LightConstBundle hP hGraph_t
    hDen_t (sft_lightConstBundle_analytic trial0d)
  let g_trial := ft5RawOfAux (fun e => ft4GraphLift trial.graph e (false, false))
    (ft4LiftedDensity C)
  have hT_raw : T.lift.rawMetric = g_trial := hT_can.2.2.2.2.2.2.1
  have hT_sr : IsSourceStageReadout
      { trial0d with cauchy := fun i z q => jetTrunc (N + 1) (fun ε => finiteSourceState T.lift ε i z q) }
      T := hT_can.2.2.2.2.2.2.2.2.2.1
  have hT_an : IsAnalyticSourceReadout trial0d T := hT_can.2.2.2.2.2.2.2.2.2.2.1
  have hT_sym : ∀ ε x a₁ b₁, T.lift.rawMetric ε x a₁ b₁ = T.lift.rawMetric ε x b₁ a₁ :=
    hT_can.2.2.2.2.2.2.2.2.2.2.2.1
  have hT_flat : ∀ x ∈ ball (0 : MPt) r_pt_t, ft4LiftedDensity C 0 x ^ 2 = 1 →
      T.lift.rawMetric 0 x = FixedTangent.metric := hT_can.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hTrialSchoutenZero_g : ∀ᶠ x in 𝓝 (0 : MPt), ∀ a₁ b₁ : Index,
      jetTrunc N (fun ε => generationTraceFreeSchouten (g_trial ε) x a₁ b₁) = 0 := by
    have hr_pt_t : 0 < r_pt_t := hGraph_t.2.2.1
    have hr_dir_t : 1 < r_dir_t := hGraph_t.2.2.2.1
    have hhol_t := hGraph_t.2.2.2.2.2.2.1 (false, false)
    have hfA : ∀ j : Fin 9, AnalyticAt ℂ (fun q : ℂ × MPt =>
        ft4GraphLift trial.graph q.1 (false, false) q.2
          ![(nineDirectionGrid (K := ℂ) j).1,
            (nineDirectionGrid (K := ℂ) j).2]) (0, 0) := by
      intro j
      let qj : K5Dir :=
        ![(nineDirectionGrid (K := ℂ) j).1, (nineDirectionGrid (K := ℂ) j).2]
      have hqj : qj ∈ ball (0 : K5Dir) r_dir_t :=
        mem_ball_zero_iff.2 ((sft_grid_norm_le_one j).trans_lt hr_dir_t)
      have hfull : AnalyticAt ℂ (fun v : ℂ × MPt × K5Dir =>
          jetLift (N + 1) (trial.graph (false, false) v.2.1 v.2.2) v.1) (0, (0, qj)) :=
        sft_polyLift_analyticAt (isOpen_ball.prod isOpen_ball)
          (fun u : MPt × K5Dir => trial.graph (false, false) u.1 u.2) hhol_t
          (Set.mk_mem_prod (mem_ball_self hr_pt_t) hqj)
      exact AnalyticAt.comp
        (g := fun v : ℂ × MPt × K5Dir =>
          jetLift (N + 1) (trial.graph (false, false) v.2.1 v.2.2) v.1)
        (f := fun q : ℂ × MPt => (q.1, (q.2, qj))) hfull
        (analyticAt_fst.prod (analyticAt_snd.prod analyticAt_const))
    have hLiftTrunc : ∀ᶠ x in 𝓝 (0 : MPt), ∀ j : Fin 9,
        jetTrunc N (fun ε => ft4GraphLift trial.graph ε (false, false) x
          ![(nineDirectionGrid (K := ℂ) j).1,
            (nineDirectionGrid (K := ℂ) j).2]) =
        C.graph (false, false) x
          ![(nineDirectionGrid (K := ℂ) j).1,
            (nineDirectionGrid (K := ℂ) j).2] := by
      refine Filter.eventually_of_mem (isOpen_ball.mem_nhds (mem_ball_self hr_pt_t)) fun x hx j => ?_
      have hqj : (![(nineDirectionGrid (K := ℂ) j).1,
          (nineDirectionGrid (K := ℂ) j).2] : K5Dir) ∈ ball (0 : K5Dir) r_dir_t :=
        mem_ball_zero_iff.2 ((sft_grid_norm_le_one j).trans_lt hr_dir_t)
      show jetTrunc N (fun ε => jetLift (N + 1) (trial.graph (false, false) x _) ε) = _
      rw [sft_jetTrunc_lift_succ_eq_restriction]
      exact hRestr_t x hx (false, false) _ hqj
    have hFlatGC_ff : ∀ᶠ x in 𝓝 (0 : MPt), ∀ q : K5Dir,
        residue N (C.graph (false, false) x q) = ft2FlatScalar (false, false) x q :=
      hFlatGC_all.mono fun x hx q => hx (false, false) q
    exact hSchouten (a.label p) (a.input p) C R
      (fun e => ft4GraphLift trial.graph e (false, false))
      hInvP.1 hAnC hMkC.1 hFlatDenC hFlatGC_ff hfA hLiftTrunc
  have hTrialSchoutenZero : ∀ᶠ x in 𝓝 (0 : MPt), ∀ a₁ b₁ : Index,
      jetTrunc N (fun ε => generationTraceFreeSchouten (T.lift.rawMetric ε) x a₁ b₁) = 0 := by
    rw [hT_raw]; exact hTrialSchoutenZero_g
  have hTrialFlat : ∀ᶠ x in 𝓝 (0 : MPt), T.lift.rawMetric 0 x = FixedTangent.metric := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hGraph_t.2.2.1), hFlatDenC] with
      x hx hres1
    refine hT_flat x hx ?_
    show jetLift (N + 1) (jetCoeffLift N (C.density x)) 0 ^ 2 = 1
    rw [hJC.1.1, sft_residue_jetCoeffLift, hres1, one_pow]
  let trial1 : GenerationStage (N + 1) :=
    { trial0d with
      cauchy := fun i z q => jetTrunc (N + 1) (fun ε => finiteSourceState T.lift ε i z q) }
  have hTrialSchouten : ∀ m, 2 ≤ m →
      ft3TrialSchoutenReadout N g_trial m (ft3TrialSchoutenOf N g_trial m) ∧
      d5SymbolD m (Submodule.Quotient.mk (ft3TrialSchoutenOf N g_trial m) : D5Q m) = 0 := by
    have h := hSch N trial1 T hT_sr hTrialSchoutenZero
      (Filter.Eventually.of_forall fun q a₁ b₁ => hT_sym q.1 q.2 a₁ b₁) hTrialFlat
    rwa [hT_raw] at h
  have hTrialFlatPt : ∀ i j, ∀ w ∈ supplementTubeOverlap δ' r_t i j,
      (fun q => residue (N + 1) (trial.point i j w q)) = k5Transition i j w := by
    have hres := (hJC.2.2.2.1 trial hP hGraph_t.1 hGraph_t.2.1 hGraph_t.2.2.2.1
      hGraph_t.2.2.2.2.2.1).2
    intro i j w hw
    rw [← hres i j w hw]
    funext q
    exact (hJC.1.1 (N + 1) _).symm
  -- Step 4: S-4 corrected atlas on shrunk paired tube `(e, r_t)`
  obtain ⟨e, next0, H, he, he_le, hNextChart0, hNextOv0, hdef_eq, hH_cg0, hH_pt0, hH_sum0, hS4_core0⟩ :=
    hS4 p hp N C R hFullInv δ' r_t zeroLift trial D_trial r_pt_t r_dir_t ρ₀_t T
      hδ' hr_t1 hr_tG rfl rfl hTrCG hD0 hRep_trial hGraph_t hRestr_t hNorm4_t hTrialFlatPt
      hT_can hTrialSchoutenZero_g hTrialSchouten
  have hch_sub0 : ∀ i, next0.chart i ⊆ trial.chart i := fun i z hz => by
    rw [hNextChart0] at hz
    exact sft_tube_sub he_le le_rfl hz
  have hov_sub0 : ∀ i j, next0.overlap i j ⊆ trial.overlap i j := fun i j z hz => by
    rw [hNextOv0] at hz
    exact sft_overlap_sub he_le le_rfl i j hz
  have hov_n0_prev : ∀ i j, next0.overlap i j ⊆ C.overlap i j :=
    fun i j => (hov_sub0 i j).trans (hov_t_prev i j)
  have hS4_core0_save := hS4_core0
  obtain ⟨-, hlog_n0, hfin_n0, hpt_n0, hcg_n0, -⟩ := hS4_core0
  -- Step 5: Moser graph on `next0`
  obtain ⟨e', r_n, g_next_fin, r_pt_n, r_dir_n, ρ₀_n, he', he'_le, hr_n1, hr_n_le, hle_n,
      hGraph_n, hRestr_n, hNorm4_n⟩ :=
    hMoser C R r_pt_t hGraph_t.2.2.1 hInvP.1.1 hAnC hInvP.2.1 hInvP.2.2.1 hFlatPtC hFlatGC_all hNorm4C
      e r_t next0 he hr_t1 hNextChart0 hNextOv0 hov_n0_prev hfin_n0 hpt_n0 hlog_n0 hcg_n0
  let next : GenerationStage (N + 1) :=
    { next0 with
      chart := fun _ => k5Tube e' r_n
      overlap := supplementTubeOverlap e' r_n
      graph := g_next_fin }
  have hNextCh_sub0 : ∀ i, next.chart i ⊆ next0.chart i := fun i => by
    show k5Tube e' r_n ⊆ next0.chart i
    rw [hNextChart0]
    exact sft_tube_sub he'_le hr_n_le
  have hNextOv_sub0 : ∀ i j, next.overlap i j ⊆ next0.overlap i j := fun i j => by
    show supplementTubeOverlap e' r_n i j ⊆ next0.overlap i j
    rw [hNextOv0]
    exact sft_overlap_sub he'_le hr_n_le i j
  have hch_sub : ∀ i, next.chart i ⊆ trial.chart i :=
    fun i => (hNextCh_sub0 i).trans (hch_sub0 i)
  have hov_sub : ∀ i j, next.overlap i j ⊆ trial.overlap i j :=
    fun i j => (hNextOv_sub0 i j).trans (hov_sub0 i j)
  have he'_le_δ' : e' ≤ δ' := he'_le.trans he_le
  have hNextCG : ∀ i j m, next.logCoeff i j m ∈ k5CubicGauge (next.overlap j i) :=
    fun i j m => sft_cubicGauge_mono (hfin_n0.2.1 j i).1 (hGraph_n.1.2.1 j i).1
      (hNextOv_sub0 j i) (hcg_n0 i j m)
  have hH_cg : ∀ i j, H i j ∈ k5CubicGauge (next.overlap j i) := fun i j =>
    sft_cubicGauge_mono (hfin_n0.2.1 j i).1 (hGraph_n.1.2.1 j i).1
      (hNextOv_sub0 j i) (hH_cg0 i j)
  have hH_pt : ∀ i j, ∀ z ∈ next.overlap i j, ∀ d : Fin 5,
      next.point i j z d - trial.point i j z d =
        -(p81ContactVector (H i j) (k5Transition i j z) d) • highestGenerator N :=
    fun i j z hz d => hH_pt0 i j z (hNextOv_sub0 i j hz) d
  have hH_sum : ∀ i j, ∀ w ∈ next.overlap j i,
      H i j w = ∑' m : ℕ, P.liftCorrection (m + 2)
        (-d5L (m + 2) (Submodule.Quotient.mk (ft3TrialSchoutenOf N g_trial (m + 2)) : D5Q (m + 2)) +
          d5Iota (m + 2)
            ((if N = 0 then
              (generationPlus (a.input p) (m + 2 - 2), generationMinus (a.input p) (m + 2 - 2))
              else 0) - trialCoefficientRecord g_trial (N + 1) (m + 2 - 2))) i j w :=
    fun i j w hw => hH_sum0 i j w (hNextOv_sub0 j i hw)
  have hS4_core : Sec5StepCorrectedAtlasCore P a p C
      ⟨{ next with
          trialSchouten := ft3TrialSchoutenOf N g_trial,
          trialRecord := fun m => trialCoefficientRecord g_trial (N + 1) (m - 2) },
        sec5JunkReadout, zeroLift, trial, sec5JunkReadout,
        sec5JunkStage (N + 1), sec5JunkReadout⟩ :=
    sft_correctedAtlas_shrink_next hS4_core0_save hGraph_n.1 hNextOv_sub0
  have hRep_next : Sec5StepRepair P a p C
      ⟨next, sec5JunkReadout, zeroLift, trial, sec5JunkReadout,
        sec5JunkStage (N + 1), sec5JunkReadout⟩ :=
    sft_stepRepair_shrink_next hRep_trial rfl rfl hdef_eq
      (fun i j => (hGraph_t.1.2.1 i j).1) (fun i j => (hGraph_n.1.2.1 i j).1) hch_sub hov_sub
  -- Step 6: S-5 pre-constant density and Schouten vanishing
  obtain ⟨den_pre, d_pre, hDen_pre, hFlatDen_pre, hRestrDen_pre, hSchouten_pre, hDenPre0,
      hGradPre, hS5_def⟩ :=
    hS5 p hp N C R hFullInv δ' e' r_t r_n zeroLift trial next H r_pt_t r_dir_t ρ₀_t
      r_pt_n r_dir_n ρ₀_n T he' he'_le_δ' hr_n1 hr_n_le hr_tG hle_t hle_n rfl rfl rfl rfl
      hRep_next hGraph_t hRestr_t hNorm4_t hT_can hTrialSchoutenZero_g hTrialSchouten
      hH_cg hH_pt hH_sum hS4_core hGraph_n hRestr_n hNorm4_n
  -- Step 7: S-6 pure metric (Einstein + free records + marked Gram)
  obtain ⟨hRic_next, hRec_next, hGram_next⟩ :=
    hS6 p hp N C R hFullInv δ' e' r_t r_n zeroLift trial next H r_pt_t r_dir_t ρ₀_t
      r_pt_n r_dir_n ρ₀_n T den_pre d_pre he' he'_le_δ' hr_n1 hr_n_le hr_tG hle_t hle_n
      rfl rfl rfl rfl hRep_next hGraph_t hRestr_t hNorm4_t hT_can hTrialSchoutenZero_g
      hTrialSchouten hH_cg hH_pt hH_sum hS4_core hGraph_n hRestr_n hNorm4_n hDen_pre
      hFlatDen_pre hRestrDen_pre hSchouten_pre hDenPre0 hGradPre hS5_def
  -- Step 8: Pre-constant canonical readout `K` with Stage 2 strict contact multiplier
  let before0 : GenerationStage (N + 1) := { next with density := den_pre }
  obtain ⟨K0, hK0⟩ := hRead before0 d_pre ft14LightConstBundle hP hGraph_n hDen_pre
    (sft_lightConstBundle_analytic before0)
  obtain ⟨hc_pre, hStrictMult_K, hK_def⟩ :=
    C_5_7_strict_contact_multiplier_v1.2.2.2.2 next den_pre d_pre hP hGraph_n hNextCG
      hDen_pre hSchouten_pre K0 hK0
  let c_pre := strictContactMultiplier next
  let B_pre : FT14LightRawBundle := { ft14LightConstBundle with c := c_pre }
  have hBun_pre : FT14LightBundleAnalytic next B_pre :=
    ⟨fun i j z hz => ⟨(hc_pre i j z hz).1, fun _ _ => analyticAt_const⟩,
     (sft_lightConstBundle_analytic next).2⟩
  let K : SourceStageReadout := ft14LightRebundle B_pre (ft4PolyTransition next.point) K0
  let before1 : GenerationStage (N + 1) :=
    { before0 with
      cauchy := fun i z q => jetTrunc (N + 1) (fun ε => finiteSourceState K.lift ε i z q) }
  have hK0_phi : ∀ ε i j z,
      (match K0.lift.raw ε with | (_, _, ψ, _, _, _, _, _, _, _, _) => ψ i j z) =
        ft4PolyTransition next.point ε i j z := by
    intro ε i j z
    simp only [hK0.2.2.2.2.2.2.2.1, ft14LightBundleRaw]
    rfl
  have hK_reb := C_5_ft14_step_tractor_affine_v1.1 before1 K0 B_pre (ft4PolyTransition next.point)
    hK0.2.2.2.2.2.2.2.2.2.1 hK0.2.2.2.2.2.2.2.2.2.2.1 hK0_phi hBun_pre
  have hK_raw : K.lift.rawMetric =
      ft5RawOfAux (fun e => ft4GraphLift next.graph e (false, false)) d_pre :=
    hK0.2.2.2.2.2.2.1
  -- Step 9: Corrected next canonical readout `R_next` with Stage 2 + Stage 3B strict tractor bundle
  let g_pre := ft5RawOfAux (fun e => ft4GraphLift next.graph e (false, false)) d_pre
  let c_corr : ℂ :=
    ((if N = 0 then a.label p else 0) -
      ampTaylorCoeff (fun ε => generationEinsteinTrace (g_pre ε) 0) (N + 1)) / 12
  let den_next : MPt → JetAlgebra (N + 1) := fun x =>
    den_pre x + highestGenerator N * algebraMap ℂ _
      (c_corr * metricPair FixedTangent.metric x x)
  let d_next : ℂ → MPt → ℂ := fun ε x =>
    d_pre ε x + ε ^ (N + 1) * (c_corr * metricPair FixedTangent.metric x x)
  let g_next := ft5RawOfAux (fun e => ft4GraphLift next.graph e (false, false)) d_next
  let next0d : GenerationStage (N + 1) := { next with density := den_next }
  have hDen_next : FT14LightStageDensityHyp next0d r_pt_n d_next :=
    sft_nextDensityHyp next den_pre d_pre c_corr hDen_pre
  obtain ⟨R0, hR0⟩ := hRead next0d d_next ft14LightConstBundle hP hGraph_n hDen_next
    (sft_lightConstBundle_analytic next0d)
  let K_base : SourceStageReadout :=
    { R0 with lift := { R0.lift with density := d_pre, rawMetric := g_pre } }
  have hKb_can : FT14CanonicalReadoutData before0 r_pt_n r_dir_n ρ₀_n d_pre
      ft14LightConstBundle K_base :=
    sft_canonicalReadout_change_density next den_pre den_next d_pre d_next
      ft14LightConstBundle R0 hP hGraph_n hDen_pre hR0
  obtain ⟨hc_pre2, _, hKb_def⟩ :=
    C_5_7_strict_contact_multiplier_v1.2.2.2.2 next den_pre d_pre hP hGraph_n hNextCG
      hDen_pre hSchouten_pre K_base hKb_can
  let B_pre2 : FT14LightRawBundle := { ft14LightConstBundle with c := strictContactMultiplier next }
  have hres_n := hJC.2.2.2.1 next hP hGraph_n.1 hGraph_n.2.1 hGraph_n.2.2.2.1
    hGraph_n.2.2.2.2.2.1
  have hRic_R0 : ∀ x ∈ ball (0 : MPt) r_pt_n, ∀ b c' : Index,
      jetTrunc (N + 1) (fun ε => generationRicci (R0.lift.rawMetric ε) x b c') =
      jetTrunc (N + 1) (fun ε => (ε * a.label p) * R0.lift.rawMetric ε x b c') := by
    intro x hx b c'; rw [hR0.2.2.2.2.2.2.1]; exact hRic_next x hx b c'
  obtain ⟨B_next, hBc, -, hRn_sr, hRn_an, hRn_strictMult2, hRn_strictTr2, hRn_strictAff2⟩ :=
    C_5_4_strict_step_tractor_affine_v2 (a.label p) next0d d_next R0 hP hGraph_n hNextCG hDen_next hR0
      hRic_R0
  have hRn_def := sft_defect_invariant_etaQuad next den_pre den_next d_pre c_corr R0
    B_pre2 B_next hP hGraph_n hDen_pre hR0 hBc hc_pre2 hKb_def
  let R_next : SourceStageReadout :=
    ft14LightRebundle B_next (ft4PolyTransition next.point) R0
  let next1 : GenerationStage (N + 1) :=
    { next0d with
      cauchy := fun i z q =>
        jetTrunc (N + 1) (fun ε => finiteSourceState R_next.lift ε i z q) }
  have hRn_pr : R_next.pointRadius = r_pt_n := hR0.1
  have hRn_den : R_next.lift.density = d_next := hR0.2.2.2.2.1
  have hRn_raw : R_next.lift.rawMetric = g_next := hR0.2.2.2.2.2.2.1
  have hRn_sym : ∀ ε x a₁ b₁, R_next.lift.rawMetric ε x a₁ b₁ =
      R_next.lift.rawMetric ε x b₁ a₁ := hR0.2.2.2.2.2.2.2.2.2.2.2.1
  -- Step 10: Propagate Moser-normalized + strict V2 invariants and assemble full §5 step
  have hDenNext0 : den_next 0 = 1 := by
    have hm0 : metricPair FixedTangent.metric 0 0 = 0 := by simp [metricPair]
    have hC0 : C.density 0 = 1 := hInvP.1.2.2.2.2.1
    dsimp only [den_next]
    rw [hm0, mul_zero, map_zero, mul_zero, add_zero, hDenPre0, hC0, sft_jetCoeffLift_one]
  have hDNext0Trunc : jetTrunc (N + 1) (fun ε => R_next.lift.density ε 0) = 1 := by
    rw [hRn_den, ← (hDen_next 0 (mem_ball_self hGraph_n.2.2.1)).2.2]
    exact hDenNext0
  have hFlatPtNext : ∀ i j, ∀ z ∈ next1.overlap i j,
      (fun q => residue (N + 1) (next1.point i j z q)) = k5Transition i j z := by
    intro i j z hz
    rw [← hres_n.2 i j z hz]
    funext q
    exact (hJC.1.1 (N + 1) _).symm
  have hFlatDenNext : ∀ᶠ x in 𝓝 (0 : MPt), residue (N + 1) (den_next x) = 1 := by
    filter_upwards [hFlatDen_pre] with x hx
    dsimp only [den_next]
    rw [map_add, map_mul, sft_residue_highestGenerator, zero_mul, add_zero]
    exact hx
  have hFlatGNext : ∀ᶠ x in 𝓝 (0 : MPt), ∀ i : K5Chart, ∀ q : K5Dir,
      residue (N + 1) (next.graph i x q) = ft2FlatScalar i x q :=
    Filter.eventually_of_mem (isOpen_ball.mem_nhds (mem_ball_self hGraph_n.2.2.1)) fun x hx i q =>
      hGraph_n.2.2.2.2.2.2.2.1 i x hx q
  have hNorm4Next : ∀ᶠ x in 𝓝 (0 : MPt), ∀ a₁ b₁ : Bool,
      next.graph (false, false) x ![if a₁ then 1 else 0, if b₁ then 1 else 0] =
        algebraMap ℂ _ (ft2FlatScalar (false, false) x ![if a₁ then 1 else 0, if b₁ then 1 else 0]) :=
    Filter.eventually_of_mem (isOpen_ball.mem_nhds (mem_ball_self hGraph_n.2.2.1)) fun x hx =>
      hNorm4_n x hx
  let O0 : Sec5StepOutput N := ⟨next1, R_next, zeroLift, trial1, T, before1, K⟩
  have hR' : Sec5StepTrialReadout C O0 :=
    ⟨hT_sr, fun _ _ => rfl, hTrialSchoutenZero,
      Filter.Eventually.of_forall fun q a₁ b₁ => hT_sym q.1 q.2 a₁ b₁, hTrialFlat⟩
  have h4' : Sec5StepCorrectedAtlasCore P a p C (ft3FillTrialCurvature O0) := by
    dsimp only [Sec5StepCorrectedAtlasCore, ft3FillTrialCurvature, O0]
    rw [hT_raw]
    exact hS4_core
  have h5' : Sec5StepBeforeConstantCore C O0 :=
    ⟨hK_reb.1, fun _ _ => ⟨subset_rfl, fun _ _ _ => rfl⟩, fun _ _ _ => rfl, hK_def,
      hDenPre0, hGradPre⟩
  have hCorrNext : IsCorrectedSourceStage (a.label p) (a.input p) next1 R_next := by
    refine ⟨hRn_sr, ⟨hRn_sr.2.2.1, hDNext0Trunc, hRn_def⟩, hRn_strictTr2.1.1, hRn_strictAff2.1.1,
      hDenNext0, ?_, ?_⟩
    · intro x hx b c
      rw [hRn_pr] at hx
      rw [hRn_raw]
      exact hRic_next x hx b c
    · intro r' a₁ j
      rw [hRn_raw]
      exact hRec_next r' a₁ j
  have hMkNext : IsSec5ReadoutMarked (N + 1) R_next :=
    ⟨Filter.Eventually.of_forall fun q a₁ b₁ => hRn_sym q.1 q.2 a₁ b₁, fun a₁ b₁ => by
      rw [hRn_raw]
      exact hGram_next a₁ b₁⟩
  have h6' : Sec5StepConstantCorrectionCore a p O0 := by
    refine ⟨hCorrNext, fun x => ?_, hMkNext⟩
    show den_next x = den_pre x + highestGenerator N * algebraMap ℂ _
      (((if N = 0 then a.label p else 0) -
        ampTaylorCoeff (fun ε => generationEinsteinTrace (K.lift.rawMetric ε) 0) (N + 1)) /
        12 * metricPair FixedTangent.metric x x)
    rw [hK_raw]
  have h3' : Sec5StepTrialCurvatureCore (ft3FillTrialCurvature O0) :=
    C_5_ft14_base_stage_v1.2.2.2.2.2.2 hSch hR'
  obtain ⟨h1c, hRc, h3c, h4c, h5c, h6c⟩ :=
    C_5_ft14_base_stage_v1.2.2.2.2.2.1 (O := ft3FillTrialCurvature O0) hRep_next hR' h3' h4' h5' h6'
  obtain ⟨hFullStep, hFullMk⟩ :=
    C_5_ft14_base_stage_v1.2.2.2.2.1 h1c hRc h3c h4c h5c h6c
  let Ofin : Sec5StepOutput N :=
    ft3FillStoredFields C (ft3FillOpticalClass (ft3FillTrialCurvature O0))
  have hStrictNext2 : IsStrictCorrectedSourceStageV2 (a.label p) (a.input p) Ofin.next Ofin.nextReadout :=
    ⟨hCorrNext, hRn_strictMult2, hRn_strictTr2, hRn_strictAff2⟩
  have hStrictMult_K2 : IsStrictSourceContactMultiplierV2 Ofin.beforeConstant Ofin.beforeConstantReadout :=
    hStrictMult_K

  exact ⟨Ofin, hFullStep,
    ⟨hFullStep.1, hFlatPtNext, hFlatDenNext, hFlatGNext, hNorm4Next, hRn_an, hFullMk⟩,
    hStrictNext2, hT_an, hK_reb.2, hStrictMult_K2, fun _ => rfl, fun _ _ => rfl⟩

@[expose] public section

theorem S_5_9_family_base_and_pt_step_v1_v1
    (h_1 : T_4_2_tractor_const_data)
    (h_2 : T_4_2_tractor_linear)
    (h_3 : T_5_1_flat_transition_analytic_at)
    (h_4 : T_5_4_strict_step_tractor_affine_v2)
    (h_5 : T_5_7_strict_contact_multiplier_v1)
    (h_6 : T_5_flat_charts_cocycle)
    (h_7 : T_5_flat_charts_contact)
    (h_8 : T_5_ft13_zero_seed_class_v1)
    (h_9 : T_5_ft14_base_stage_v1)
    (h_10 : T_5_ft14_light_stage_readout_v1)
    (h_11 : T_5_ft14_step_jet_calculus_v1)
    (h_12 : T_5_ft14_step_moser_graph_v1)
    (h_13 : T_5_ft14_step_s1_unconditional_v1)
    (h_14 : T_5_ft14_step_s4_of_zero_seed_v1)
    (h_15 : T_5_ft14_step_s5_unconditional_v1)
    (h_16 : T_5_ft14_step_s6_unconditional_v1)
    (h_17 : T_5_ft14_step_tractor_affine_v1)
    (h_18 : T_5_ft14_trial_schouten_zero_v1)
    (h_19 : T_5_ft3_trial_schouten_v1)
    (h_20 : T_5_ft5_nine_density_v1)
    (h_21 : T_5_ideal_calculus)
    (h_22 : T_5_jet_coeff_basic)
    (h_23 : T_5_jet_lift)
    (h_24 : T_6_jet_trunc_lift)
    (h_25 : T_6_jet_trunc_residue)
    (h_26 : T_6_jet_trunc_truncate)
    (h_27 : T_holo_osgood) :
    T_5_9_family_base_and_pt_step_v1 := by
  have : P59BPHyp T_4_2_tractor_const_data := ⟨h_1⟩
  have : P59BPHyp T_4_2_tractor_linear := ⟨h_2⟩
  have : P59BPHyp T_5_1_flat_transition_analytic_at := ⟨h_3⟩
  have : P59BPHyp T_5_4_strict_step_tractor_affine_v2 := ⟨h_4⟩
  have : P59BPHyp T_5_7_strict_contact_multiplier_v1 := ⟨h_5⟩
  have : P59BPHyp T_5_flat_charts_cocycle := ⟨h_6⟩
  have : P59BPHyp T_5_flat_charts_contact := ⟨h_7⟩
  have : P59BPHyp T_5_ft13_zero_seed_class_v1 := ⟨h_8⟩
  have : P59BPHyp T_5_ft14_base_stage_v1 := ⟨h_9⟩
  have : P59BPHyp T_5_ft14_light_stage_readout_v1 := ⟨h_10⟩
  have : P59BPHyp T_5_ft14_step_jet_calculus_v1 := ⟨h_11⟩
  have : P59BPHyp T_5_ft14_step_moser_graph_v1 := ⟨h_12⟩
  have : P59BPHyp T_5_ft14_step_s1_unconditional_v1 := ⟨h_13⟩
  have : P59BPHyp T_5_ft14_step_s4_of_zero_seed_v1 := ⟨h_14⟩
  have : P59BPHyp T_5_ft14_step_s5_unconditional_v1 := ⟨h_15⟩
  have : P59BPHyp T_5_ft14_step_s6_unconditional_v1 := ⟨h_16⟩
  have : P59BPHyp T_5_ft14_step_tractor_affine_v1 := ⟨h_17⟩
  have : P59BPHyp T_5_ft14_trial_schouten_zero_v1 := ⟨h_18⟩
  have : P59BPHyp T_5_ft3_trial_schouten_v1 := ⟨h_19⟩
  have : P59BPHyp T_5_ft5_nine_density_v1 := ⟨h_20⟩
  have : P59BPHyp T_5_ideal_calculus := ⟨h_21⟩
  have : P59BPHyp T_5_jet_coeff_basic := ⟨h_22⟩
  have : P59BPHyp T_5_jet_lift := ⟨h_23⟩
  have : P59BPHyp T_6_jet_trunc_lift := ⟨h_24⟩
  have : P59BPHyp T_6_jet_trunc_residue := ⟨h_25⟩
  have : P59BPHyp T_6_jet_trunc_truncate := ⟨h_26⟩
  have : P59BPHyp T_holo_osgood := ⟨h_27⟩
  exact ⟨fun hP hIn => p59_bp_uniform_flat_base hP hIn,
    fun hP hIn hp hFull => p59_bp_pointwise_step hP hIn hp hFull⟩

end

end ProjectiveTwistorEinsteinGerms.Cards

end
