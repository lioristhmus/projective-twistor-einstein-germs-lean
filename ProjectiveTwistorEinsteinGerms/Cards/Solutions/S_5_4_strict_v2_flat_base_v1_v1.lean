module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_4_strict_v2_flat_base_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_tractor_const_data
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_tractor_linear
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_1_flat_transition_analytic_at
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_flat_charts_cocycle
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_flat_charts_contact
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_ft14_base_stage_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_ft14_step_jet_calculus_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_ideal_calculus
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Ring

/-!
# Proof of `T_5_4_strict_v2_flat_base_v1` (Section 5, v1)
-/

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Filter
open scoped Topology BigOperators

private class FlatBaseHyp (P : Prop) : Prop where
  out : P

private abbrev C_4_2_tractor_const_data [h : FlatBaseHyp T_4_2_tractor_const_data] : T_4_2_tractor_const_data := h.out
private abbrev C_4_2_tractor_linear [h : FlatBaseHyp T_4_2_tractor_linear] : T_4_2_tractor_linear := h.out
private abbrev C_5_1_flat_transition_analytic_at [h : FlatBaseHyp T_5_1_flat_transition_analytic_at] : T_5_1_flat_transition_analytic_at := h.out
private abbrev C_5_flat_charts_cocycle [h : FlatBaseHyp T_5_flat_charts_cocycle] : T_5_flat_charts_cocycle := h.out
private abbrev C_5_flat_charts_contact [h : FlatBaseHyp T_5_flat_charts_contact] : T_5_flat_charts_contact := h.out
private abbrev C_5_ft14_base_stage_v1 [h : FlatBaseHyp T_5_ft14_base_stage_v1] : T_5_ft14_base_stage_v1 := h.out
private abbrev C_5_ft14_step_jet_calculus_v1 [h : FlatBaseHyp T_5_ft14_step_jet_calculus_v1] : T_5_ft14_step_jet_calculus_v1 := h.out
private abbrev C_5_ideal_calculus [h : FlatBaseHyp T_5_ideal_calculus] : T_5_ideal_calculus := h.out

/-! ## Section 1: Forgetful lemmas (strict → legacy) -/

private theorem strictCorrectedSourceStage_to_legacy {N : ℕ} {Λ : ℂ} {a : OriginalInputRep}
    {C : GenerationStage N} {R : SourceStageReadout}
    (h : IsStrictCorrectedSourceStage Λ a C R) :
    IsCorrectedSourceStage Λ a C R :=
  h.1

private theorem strictSec5ExecutionTranscript_to_legacy {k : ℕ} {P : GenerationPresentation}
    {a : GenerationInput k} {E : Sec5ExecutionTranscript k}
    (h : HasStrictSec5ExecutionTranscript P a E) :
    HasSec5ExecutionTranscript P a E :=
  h.1

private theorem fncTranscriptSupplyStrictA_to_legacy (h : FNCTranscriptSupplyStrictA) :
    FNCTranscriptSupplyA := by
  obtain ⟨P, hP, hOps, hFam⟩ := h
  refine ⟨P, hP, hOps, fun k a ha => ?_⟩
  obtain ⟨E, hE, hAn, hMk⟩ := hFam k a ha
  exact ⟨E, hE.1, hAn, hMk⟩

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

private theorem strictFlat_connMat_mulVec [FlatBaseHyp T_4_2_tractor_linear] (lam : ℂ) (k : Point) (u : Fin 6 → ℂ) :
    (strictFlatConnMat lam k).mulVec u = strictFlatConnVec lam k u := by
  funext l
  rw [← strictFlat_trConn_eq lam 0 k u, C_4_2_tractor_linear.2.2.2.2.1]
  simp only [Matrix.mulVec, dotProduct, strictFlatConnMat, Matrix.of_apply]
  exact Finset.sum_congr rfl fun m _ => by rw [strictFlat_trConn_eq lam 0 k]

private theorem strictFlat_connMat_smul [FlatBaseHyp T_4_2_tractor_linear] (lam c : ℂ) (k : Point) :
    strictFlatConnMat lam (c • k) = c • strictFlatConnMat lam k := by
  ext l m
  simp only [strictFlatConnMat, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  rw [← strictFlat_trConn_eq lam 0 (c • k), ← strictFlat_trConn_eq lam 0 k,
    (C_4_2_tractor_linear.2.2.2.1 lam (fun _ => FixedTangent.metric) 0 k 0
      (Pi.single m 1) 0 c).2.2.2]
  rfl

private theorem strictFlat_connVec_zero [FlatBaseHyp T_4_2_tractor_linear] (lam : ℂ) (k : Point) :
    strictFlatConnVec lam k 0 = 0 := by
  rw [← strictFlat_connMat_mulVec, Matrix.mulVec_zero]

private theorem strictFlat_connVec_trI [FlatBaseHyp T_4_2_tractor_const_data] (lam : ℂ) (k : Point) :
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

private theorem strictFlat_connVec_trTheta [FlatBaseHyp T_4_2_tractor_const_data] (lam : ℂ) (k : Point)
    (hnull : metricPair FixedTangent.metric k k = 0) :
    strictFlatConnVec lam k (trTheta k) = 0 := by
  have h1 := C_4_2_tractor_const_data.1 0 0 k
  unfold strictFlatConnVec trTheta
  rw [h1.1, h1.2.1, h1.2.2, hnull]
  funext l
  unfold trVec
  split_ifs <;> simp

private theorem strictFlat_connVec_trX [FlatBaseHyp T_4_2_tractor_const_data] (lam : ℂ) (k : Point) :
    strictFlatConnVec lam k trX = trTheta k := by
  have h1 := C_4_2_tractor_const_data.1 0 1 0
  unfold strictFlatConnVec trX trTheta
  rw [h1.1, h1.2.1, h1.2.2]
  have hmp : metricPair FixedTangent.metric k 0 = 0 := by simp [metricPair]
  rw [hmp]
  simp

private theorem strictFlat_connMat_cube [FlatBaseHyp T_4_2_tractor_const_data] [FlatBaseHyp T_4_2_tractor_linear] (lam : ℂ) (k : Point)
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

private theorem strictFlat_connMat_skew [FlatBaseHyp T_4_2_tractor_const_data] [FlatBaseHyp T_4_2_tractor_linear] (lam : ℂ) (k : Point) :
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

private theorem strictFlat_transport_preserves_H [FlatBaseHyp T_4_2_tractor_const_data] [FlatBaseHyp T_4_2_tractor_linear] (lam : ℂ) (k : Point) (t : ℂ)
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

private theorem strictFlat_transport_mul [FlatBaseHyp T_4_2_tractor_const_data] [FlatBaseHyp T_4_2_tractor_linear] (lam : ℂ) (k : Point) (s t : ℂ)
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

private theorem strictFlat_transport_smul [FlatBaseHyp T_4_2_tractor_linear] (lam c : ℂ) (k : Point) (t : ℂ) :
    strictFlatTractorTransport lam (c • k) t = strictFlatTractorTransport lam k (c * t) := by
  ext a b
  simp only [strictFlatTractorTransport, strictFlat_connMat_smul, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  ring

private theorem strictFlat_transport_trI [FlatBaseHyp T_4_2_tractor_const_data] [FlatBaseHyp T_4_2_tractor_linear] (lam : ℂ) (k : Point) (t : ℂ) :
    (strictFlatTractorTransport lam k t).mulVec (trI lam) = trI lam := by
  simp only [strictFlatTractorTransport, Matrix.add_mulVec, Matrix.sub_mulVec,
    Matrix.one_mulVec, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec,
    strictFlat_connMat_mulVec, strictFlat_connVec_trI, strictFlat_connVec_zero,
    smul_zero, sub_zero, add_zero]

private theorem strictFlat_transport_trTheta [FlatBaseHyp T_4_2_tractor_const_data] [FlatBaseHyp T_4_2_tractor_linear] (lam : ℂ) (k : Point) (t : ℂ)
    (hnull : metricPair FixedTangent.metric k k = 0) :
    (strictFlatTractorTransport lam k t).mulVec (trTheta k) = trTheta k := by
  simp only [strictFlatTractorTransport, Matrix.add_mulVec, Matrix.sub_mulVec,
    Matrix.one_mulVec, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec,
    strictFlat_connMat_mulVec, strictFlat_connVec_trTheta lam k hnull, strictFlat_connVec_zero,
    smul_zero, sub_zero, add_zero]

private theorem strictFlat_transport_trX [FlatBaseHyp T_4_2_tractor_const_data] [FlatBaseHyp T_4_2_tractor_linear] (lam : ℂ) (k : Point) (t : ℂ)
    (hnull : metricPair FixedTangent.metric k k = 0) :
    (strictFlatTractorTransport lam k t).mulVec trX = trX - t • trTheta k := by
  simp only [strictFlatTractorTransport, Matrix.add_mulVec, Matrix.sub_mulVec,
    Matrix.one_mulVec, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec,
    strictFlat_connMat_mulVec, strictFlat_connVec_trX,
    strictFlat_connVec_trTheta lam k hnull, smul_zero, add_zero]

private theorem strictFlat_transport_hasDerivAt [FlatBaseHyp T_4_2_tractor_const_data] [FlatBaseHyp T_4_2_tractor_linear] [FlatBaseHyp T_5_ft14_step_jet_calculus_v1] (lam : ℂ) (k : Point) (t : ℂ)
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

private theorem strictFlat_rayDir_ne_zero [FlatBaseHyp T_4_2_tractor_const_data] (i : K5Chart) (z : P9Pt) :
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

private theorem strictFlat_hitTime_self [FlatBaseHyp T_5_flat_charts_cocycle] (i : K5Chart) (z : P9Pt) :
    ft2HitTime i i z = 0 := by
  have htr : k5Transition i i z = z := (C_5_flat_charts_cocycle.1 i z).2.1
  unfold ft2HitTime ft2RayPoint
  rw [htr, zero_smul, add_zero]
  rcases i with ⟨_ | _, _ | _⟩ <;> simp [ft2RayBase, ft2Coord, p1Hat, p1Other]

private theorem strictFlat_hitTime_cocycle [FlatBaseHyp T_5_flat_charts_cocycle] [FlatBaseHyp T_5_ft14_base_stage_v1] [FlatBaseHyp T_5_ft14_step_jet_calculus_v1] (i j l : K5Chart) (z : P9Pt)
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

private theorem strictFlat_hitTime_analyticAt [FlatBaseHyp T_5_1_flat_transition_analytic_at] (i j : K5Chart) {z : P9Pt}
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
private theorem strictFlatReadout_contact_at_order [FlatBaseHyp T_5_flat_charts_cocycle] [FlatBaseHyp T_5_flat_charts_contact] [FlatBaseHyp T_5_ft14_step_jet_calculus_v1] (N : ℕ) (Λ : ℂ) :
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
private theorem strictFlatReadout_selected_at_order [FlatBaseHyp T_4_2_tractor_const_data] [FlatBaseHyp T_4_2_tractor_linear] [FlatBaseHyp T_5_ft14_step_jet_calculus_v1] (N : ℕ) (Λ : ℂ) :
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
private theorem strictFlatReadout_affine_at_order [FlatBaseHyp T_4_2_tractor_const_data] [FlatBaseHyp T_4_2_tractor_linear] [FlatBaseHyp T_5_flat_charts_cocycle] [FlatBaseHyp T_5_ft14_base_stage_v1] [FlatBaseHyp T_5_ft14_step_jet_calculus_v1] (N : ℕ) (Λ : ℂ) :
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
private theorem strictFlatReadout_strict_at_order [FlatBaseHyp T_4_2_tractor_const_data] [FlatBaseHyp T_4_2_tractor_linear] [FlatBaseHyp T_5_flat_charts_cocycle] [FlatBaseHyp T_5_flat_charts_contact] [FlatBaseHyp T_5_ft14_base_stage_v1] [FlatBaseHyp T_5_ft14_step_jet_calculus_v1] (N : ℕ) (Λ : ℂ) :
    IsStrictSourceContactMultiplier (strictFlatStage N) (strictFlatReadout Λ) ∧
    IsStrictSourceSelectedTractor Λ (strictFlatStage N) (strictFlatReadout Λ) ∧
    IsStrictSourceAffineOverlap Λ (strictFlatStage N) (strictFlatReadout Λ) :=
  ⟨strictFlatReadout_contact_at_order N Λ,
   strictFlatReadout_selected_at_order N Λ,
   strictFlatReadout_affine_at_order N Λ⟩

/-- Non-vacuity of the full strict corrected source stage predicate at the flat base stage `N = 0`,
for arbitrary `Λ : ℂ` and arbitrary `a : OriginalInputRep`, together with amplitude analyticity
and marked readout metric. -/
private theorem strictFlatReadout_isStrictCorrectedSourceStage [FlatBaseHyp T_4_2_tractor_const_data] [FlatBaseHyp T_4_2_tractor_linear] [FlatBaseHyp T_5_1_flat_transition_analytic_at] [FlatBaseHyp T_5_flat_charts_cocycle] [FlatBaseHyp T_5_flat_charts_contact] [FlatBaseHyp T_5_ft14_base_stage_v1] [FlatBaseHyp T_5_ft14_step_jet_calculus_v1] (Λ : ℂ) (a : OriginalInputRep) :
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

private theorem fncTranscriptSupplyStrictAV2_to_legacy (h : FNCTranscriptSupplyStrictAV2) :
    FNCTranscriptSupplyA :=
  fncTranscriptSupplyStrictA_to_legacy (fncTranscriptSupplyStrictAV2_to_v1 h)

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

private theorem strictFlat_supplementTubeOverlap_open [FlatBaseHyp T_5_1_flat_transition_analytic_at] (δ R : ℝ) (i j : K5Chart) :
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
private theorem strictFlatStageV2_isFiniteContactStage [FlatBaseHyp T_5_1_flat_transition_analytic_at] [FlatBaseHyp T_5_flat_charts_cocycle] [FlatBaseHyp T_5_ft14_base_stage_v1] : IsFiniteContactStage (strictFlatStageV2 0) := by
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
private theorem strictFlatReadoutV2_strict_at_order [FlatBaseHyp T_4_2_tractor_const_data] [FlatBaseHyp T_4_2_tractor_linear] [FlatBaseHyp T_5_flat_charts_cocycle] [FlatBaseHyp T_5_flat_charts_contact] [FlatBaseHyp T_5_ft14_base_stage_v1] [FlatBaseHyp T_5_ft14_step_jet_calculus_v1] (N : ℕ) (Λ : ℂ) :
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
private theorem strictFlatReadoutV2_isStrictCorrectedSourceStageV2 [FlatBaseHyp T_4_2_tractor_const_data] [FlatBaseHyp T_4_2_tractor_linear] [FlatBaseHyp T_5_1_flat_transition_analytic_at] [FlatBaseHyp T_5_flat_charts_cocycle] [FlatBaseHyp T_5_flat_charts_contact] [FlatBaseHyp T_5_ft14_base_stage_v1] [FlatBaseHyp T_5_ft14_step_jet_calculus_v1] (Λ : ℂ) (a : OriginalInputRep) :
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
private theorem strictFlatReadoutV2_isSec5BaseStage [FlatBaseHyp T_4_2_tractor_const_data] [FlatBaseHyp T_4_2_tractor_linear] [FlatBaseHyp T_5_1_flat_transition_analytic_at] [FlatBaseHyp T_5_flat_charts_cocycle] [FlatBaseHyp T_5_flat_charts_contact] [FlatBaseHyp T_5_ft14_base_stage_v1] [FlatBaseHyp T_5_ft14_step_jet_calculus_v1] [FlatBaseHyp T_5_ideal_calculus] {k : ℕ} (P : GenerationPresentation)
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


private theorem strictFlat_v2_base_exists [FlatBaseHyp T_4_2_tractor_const_data] [FlatBaseHyp T_4_2_tractor_linear] [FlatBaseHyp T_5_1_flat_transition_analytic_at] [FlatBaseHyp T_5_flat_charts_cocycle] [FlatBaseHyp T_5_flat_charts_contact] [FlatBaseHyp T_5_ft14_base_stage_v1] [FlatBaseHyp T_5_ft14_step_jet_calculus_v1] [FlatBaseHyp T_5_ideal_calculus] {k : ℕ} (P : GenerationPresentation)
    (a : GenerationInput k) (p : GenerationParam k) :
    ∃ (C₀ : GenerationStage 0) (R₀ : SourceStageReadout),
      IsSec5BaseStage P a p C₀ R₀ ∧
      IsStrictCorrectedSourceStageV2 (a.label p) (a.input p) C₀ R₀ ∧
      IsAnalyticSourceReadout C₀ R₀ ∧
      IsSec5ReadoutMarked 0 R₀ ∧
      (∀ i j, ∀ z ∈ C₀.overlap i j,
        (fun q => residue 0 (C₀.point i j z q)) = k5Transition i j z) ∧
      (∀ᶠ x in 𝓝 (0 : MPt), residue 0 (C₀.density x) = 1) ∧
      (∀ᶠ x in 𝓝 (0 : MPt), ∀ i : K5Chart, ∀ q : K5Dir,
        residue 0 (C₀.graph i x q) = ft2FlatScalar i x q) ∧
      (∀ᶠ x in 𝓝 (0 : MPt), ∀ a₁ b₁ : Bool,
        C₀.graph (false, false) x ![if a₁ then 1 else 0, if b₁ then 1 else 0] =
          algebraMap ℂ _ (ft2FlatScalar (false, false) x ![if a₁ then 1 else 0, if b₁ then 1 else 0])) := by
  obtain ⟨hst, han, hmk⟩ := strictFlatReadoutV2_isStrictCorrectedSourceStageV2 (a.label p) (a.input p)
  refine ⟨strictFlatStageV2 0, strictFlatReadoutV2 (a.label p),
    strictFlatReadoutV2_isSec5BaseStage P a p, hst, han, hmk,
    fun i j z _ => funext fun q => ?_,
    Filter.Eventually.of_forall fun _ => map_one _,
    Filter.Eventually.of_forall fun x i q => ?_,
    Filter.Eventually.of_forall fun _ _ _ => rfl⟩
  · change residue 0 (algebraMap ℂ (JetAlgebra 0) (k5Transition i j z q)) = k5Transition i j z q
    simpa using (residue 0).commutes (k5Transition i j z q)
  · change residue 0 (algebraMap ℂ (JetAlgebra 0) (ft2FlatScalar i x q)) = ft2FlatScalar i x q
    simpa using (residue 0).commutes (ft2FlatScalar i x q)


@[expose] public section

theorem S_5_4_strict_v2_flat_base_v1_v1
    (h_1 : T_4_2_tractor_const_data)
    (h_2 : T_4_2_tractor_linear)
    (h_3 : T_5_1_flat_transition_analytic_at)
    (h_4 : T_5_flat_charts_cocycle)
    (h_5 : T_5_flat_charts_contact)
    (h_6 : T_5_ft14_base_stage_v1)
    (h_7 : T_5_ft14_step_jet_calculus_v1)
    (h_8 : T_5_ideal_calculus) :
    T_5_4_strict_v2_flat_base_v1 := by
  have : FlatBaseHyp T_4_2_tractor_const_data := ⟨h_1⟩
  have : FlatBaseHyp T_4_2_tractor_linear := ⟨h_2⟩
  have : FlatBaseHyp T_5_1_flat_transition_analytic_at := ⟨h_3⟩
  have : FlatBaseHyp T_5_flat_charts_cocycle := ⟨h_4⟩
  have : FlatBaseHyp T_5_flat_charts_contact := ⟨h_5⟩
  have : FlatBaseHyp T_5_ft14_base_stage_v1 := ⟨h_6⟩
  have : FlatBaseHyp T_5_ft14_step_jet_calculus_v1 := ⟨h_7⟩
  have : FlatBaseHyp T_5_ideal_calculus := ⟨h_8⟩
  exact ⟨strictCorrectedSourceStageV2_to_v1,
    strictCorrectedSourceStage_to_legacy,
    strictSec5ExecutionTranscriptV2_to_v1,
    strictSec5ExecutionTranscript_to_legacy,
    fncTranscriptSupplyStrictAV2_to_v1,
    fncTranscriptSupplyStrictA_to_legacy,
    fun N Λ => ⟨strictFlatStageV2 N, strictFlatReadoutV2 Λ, strictFlatReadoutV2_strict_at_order N Λ⟩,
    strictFlat_v2_base_exists⟩

end

end ProjectiveTwistorEinsteinGerms.Cards

end
