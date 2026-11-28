module

public import ProjectiveTwistorEinsteinGerms.Analysis.OriginalNativeCartanInverse

/-!
# Actual native theta and omega, and all tangent-direction anchors

The forward coframe is decoded with the original ten-slot equivalence. These
forms live on the ten-dimensional native chart; no quotient metric is asserted.
All directional derivatives below are actual Frechet derivatives in the
existing coordinate norm and at the original physical Record output radius.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.OriginalNativeCartanForms

open FixedTangent PlaneWaves SpinConnectionAlgebra FiniteCurvature
open ActualGroupedAnalyticRecordSpace OriginalCartanTransport DirectionalDerivatives
open OriginalNativeCartanChart OriginalNativeCartanCoframe OriginalNativeCartanInverse
open OriginalIndexSpinTenCoefficientBasisR1 OriginalRecordTenCoordinateRoundtripR1
open OriginalTenBasisScalarExtensionR1 OriginalActualDataJacobiR1 OriginalActualDataAnchorR1
open OriginalConstantBasisDataJacobiR1
open OriginalFlowPolynomialEvaluation
open OriginalFiniteWords OriginalFiniteWordCancellation
open scoped Topology BigOperators

/-- The original matrix entries, with the inherited finite product norm. -/
abbrev MatrixValues := Index → Index → ℂ

abbrev Object := Point × MatrixValues

/-- The literal original ten-object decoder, made continuous in finite dimension. -/
def decode : Column →L[ℂ] Object :=
  (tenObjectLinearR (R := ℂ) : Column →ₗ[ℂ] Object).toContinuousLinearMap

theorem decode_apply (u : Column) : decode u = tenObject u := rfl

def thetaProjection : Column →L[ℂ] Point :=
  (ContinuousLinearMap.fst ℂ Point MatrixValues).comp decode

def omegaProjection : Column →L[ℂ] MatrixValues :=
  (ContinuousLinearMap.snd ℂ Point MatrixValues).comp decode

variable {A R M : ℝ} {X₀ : Record R}

def theta (C : Chart A R M (fun i : Fin 10 => i) X₀) (x : Column) : Column →L[ℂ] Point :=
  thetaProjection.comp (coframe C x)

def omega (C : Chart A R M (fun i : Fin 10 => i) X₀) (x : Column) :
    Column →L[ℂ] MatrixValues := omegaProjection.comp (coframe C x)

theorem split_apply (C : Chart A R M (fun i : Fin 10 => i) X₀) (x v : Column) :
    (theta C x v, omega C x v) = tenObject (coframe C x v) := rfl

theorem split_roundtrip (C : Chart A R M (fun i : Fin 10 => i) X₀) (x v : Column) :
    tenCoordinates (theta C x v) (omega C x v) = coframe C x v := by
  exact tenCoordinates_tenObject (coframe C x v)

theorem omega_etaSkew (C : Chart A R M (fun i : Fin 10 => i) X₀) (x v : Column) :
    EtaSkew (omega C x v) := etaSkew_tenObject _

theorem theta_mark (C : Chart A R M (fun i : Fin 10 => i) X₀) :
    theta C 0 = thetaProjection := by
  ext v a
  change thetaProjection (coframe C 0 v) a = thetaProjection v a
  rw [coframe_mark]
  rfl

theorem omega_mark (C : Chart A R M (fun i : Fin 10 => i) X₀) :
    omega C 0 = omegaProjection := by
  ext v a b
  change omegaProjection (coframe C 0 v) a b = omegaProjection v a b
  rw [coframe_mark]
  rfl

theorem analyticAt_theta (C : Chart A R M (fun i : Fin 10 => i) X₀)
    (x : Column) (hx : x ∈ Metric.ball 0 C.radius) : AnalyticAt ℂ (theta C) x := by
  exact AnalyticAt.comp (f := coframe C)
    ((ContinuousLinearMap.compL ℂ Column Column Point thetaProjection).analyticAt (coframe C x))
    (analyticAt_coframe C x hx)

theorem analyticAt_omega (C : Chart A R M (fun i : Fin 10 => i) X₀)
    (x : Column) (hx : x ∈ Metric.ball 0 C.radius) : AnalyticAt ℂ (omega C) x := by
  exact AnalyticAt.comp (f := coframe C)
    ((ContinuousLinearMap.compL ℂ Column Column MatrixValues
      omegaProjection).analyticAt (coframe C x)) (analyticAt_coframe C x hx)

theorem split_frameColumn (C : Chart A R M (fun i : Fin 10 => i) X₀)
    (x : Column) (h : ‖1 - coframe C x‖ < (1 / 2 : ℝ)) (k : Fin 10) :
    (theta C x (frameColumn C x k), omega C x (frameColumn C x k)) = tenBasis k := by
  rw [split_apply, coframe_frameColumn C x h]
  rfl

/-- Finite coordinate expansion for genuine continuous linear maps. -/
theorem clm_coordinate_expansion {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    (L : Column →L[ℂ] F) (v : Column) :
    L v = ∑ i : Fin 10, v i • L (Pi.single i (1 : ℂ)) := by
  have hv : v = ∑ i : Fin 10, v i • Pi.single i (1 : ℂ) := by
    funext k
    simp [Pi.single_apply]
  calc
    L v = L (∑ i : Fin 10, v i • Pi.single i (1 : ℂ)) := congrArg L hv
    _ = _ := by simp only [map_sum, map_smul]

/-- The actual coordinate anchors imply the whole coframe anchor on ALL
polynomials and ALL tangent directions, with no extra differentiability input. -/
theorem anchor_coframe (C : Chart A R M (fun i : Fin 10 => i) X₀)
    (x : Column) (hx : x ∈ Metric.ball 0 C.radius) (v : Column) (p : RecordPolynomial) :
    directional v (fun y => evaluation (outputRadius C.plan) (C.U y) p) x =
      ∑ k : Fin 10, coframe C x v k * evaluation (outputRadius C.plan) (C.U x) (direction k p) := by
  have hv : directional v (fun y => evaluation (outputRadius C.plan) (C.U y) p) x =
      ∑ i : Fin 10, v i * directional (Pi.single i (1 : ℂ))
        (fun y => evaluation (outputRadius C.plan) (C.U y) p) x := by
    simpa only [directional, smul_eq_mul] using clm_coordinate_expansion
      (fderiv ℂ (fun y => evaluation (outputRadius C.plan) (C.U y) p) x) v
  rw [hv]
  calc
    _ = ∑ i : Fin 10, v i * (∑ k : Fin 10,
        C.columns x i k * evaluation (outputRadius C.plan) (C.U x) (direction k p)) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [C.anchor x hx i p]
    _ = ∑ k : Fin 10, (∑ i : Fin 10, C.columns x i k * v i) *
        evaluation (outputRadius C.plan) (C.U x) (direction k p) := by
      simp only [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro k _
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = _ := by simp only [coframe_apply]

/-- Each actual inverse column realizes exactly the original ten-label
derivation. The direction is evaluated at x, before taking the derivative. -/
theorem anchor_frameColumn (C : Chart A R M (fun i : Fin 10 => i) X₀)
    (x : Column) (hx : x ∈ Metric.ball 0 C.radius)
    (h : ‖1 - coframe C x‖ < (1 / 2 : ℝ)) (k : Fin 10) (p : RecordPolynomial) :
    directional (frameColumn C x k)
      (fun y => evaluation (outputRadius C.plan) (C.U y) p) x =
      evaluation (outputRadius C.plan) (C.U x) (direction k p) := by
  have hh := anchor_coframe C x hx (frameColumn C x k) p
  rw [coframe_frameColumn C x h k] at hh
  simpa [Pi.single_apply] using hh

/-- The original polynomial-valued linear anchor agrees with actualrho only
on embedded complex labels. This derives the needed finite evaluation formula
without assuming that actualrho is linear over the polynomial ring. -/
theorem evaluated_actualrho_tenObject (e : RecordPolynomial →ₐ[ℂ] ℂ)
    (u : Column) (p : RecordPolynomial) :
    e (actualrho (tenObject u) p) = ∑ k : Fin 10, u k * e (direction k p) := by
  have hb (k : Fin 10) : actualDataAnchorR (tenBasisR (R := RecordPolynomial) k) =
      actualrho (tenBasis k) := by
    rw [tenBasisR_algebraMap]
    exact actualDataAnchorR_complexEmbedding (tenBasis k)
  have hexp : actualrho (tenObject u) = ∑ k : Fin 10,
      algebraMap ℂ RecordPolynomial (u k) • actualrho (tenBasis k) := by
    calc
      _ = actualDataAnchorR (complexEmbedding (R := RecordPolynomial) (tenObject u)) :=
        (actualDataAnchorR_complexEmbedding (tenObject u)).symm
      _ = actualDataAnchorR (tenObjectR (fun k => algebraMap ℂ RecordPolynomial (u k))) := by
        rw [tenObjectR_algebraMap]
        rfl
      _ = _ := by
        rw [tenObjectR_eq_sum, map_sum]
        apply Finset.sum_congr rfl
        intro k _
        rw [map_smul, hb k]
  have hc (c : ℂ) : e (algebraMap ℂ RecordPolynomial c) = c := by
    simpa only [Algebra.algebraMap_self_apply] using e.commutes c
  rw [hexp]
  simp only [_root_.sum_apply, Derivation.smul_apply, smul_eq_mul, map_sum, map_mul,
    hc, direction]

/-- The original anchor equation in its literal theta/omega form, for every
original polynomial, with the SAME physical decoder. -/
theorem anchor_forms (C : Chart A R M (fun i : Fin 10 => i) X₀)
    (x : Column) (hx : x ∈ Metric.ball 0 C.radius) (v : Column) (p : RecordPolynomial) :
    directional v (fun y => evaluation (outputRadius C.plan) (C.U y) p) x =
      evaluation (outputRadius C.plan) (C.U x)
        (actualrho (theta C x v, omega C x v) p) := by
  change directional v (fun y => evaluation (outputRadius C.plan) (C.U y) p) x =
    evaluation (outputRadius C.plan) (C.U x) (actualrho (tenObject (coframe C x v)) p)
  exact (anchor_coframe C x hx v p).trans
    (evaluated_actualrho_tenObject _ (coframe C x v) p).symm

/-- Native forms and ALL polynomial anchors are constructed from the original
source inputs, together with the actual pointwise inverse domain. No frame,
solution, form, inverse or anchor witness is an additional premise. -/
theorem exists_original_ten_anchored_forms (R M : ℝ) (hR : 0 < R) (hM : 0 ≤ M)
    (X₀ : Record R) (hX₀ : ‖X₀‖ ≤ M) :
    ∃ C : Chart horizontalBudget R M (fun i : Fin 10 => i) X₀,
      Constructed C ∧ HasCoframe C ∧ coframe C 0 = 1 ∧
      ∃ r : ℝ, 0 < r ∧ r ≤ C.radius ∧
        AnalyticOnNhd ℂ (theta C) (Metric.ball 0 r) ∧
        AnalyticOnNhd ℂ (omega C) (Metric.ball 0 r) ∧
        AnalyticOnNhd ℂ (inverseCoframe C) (Metric.ball 0 r) ∧
        ∀ x ∈ Metric.ball (0 : Column) r,
          ‖1 - coframe C x‖ < (1 / 2 : ℝ) ∧
          coframe C x * inverseCoframe C x = 1 ∧
          inverseCoframe C x * coframe C x = 1 ∧ ‖inverseCoframe C x‖ ≤ 2 ∧
          (∀ (v : Column) (p : RecordPolynomial),
            directional v (fun y => evaluation (outputRadius C.plan) (C.U y) p) x =
              evaluation (outputRadius C.plan) (C.U x)
                (actualrho (theta C x v, omega C x v) p)) ∧
          (∀ (k : Fin 10) (p : RecordPolynomial), directional (frameColumn C x k)
            (fun y => evaluation (outputRadius C.plan) (C.U y) p) x =
              evaluation (outputRadius C.plan) (C.U x) (direction k p)) := by
  obtain ⟨C,hC,hcoframe,hmark,r,hr,hrC,hinv,hall⟩ :=
    exists_original_ten_invertible_coframe R M hR hM X₀ hX₀
  refine ⟨C,hC,hcoframe,hmark,r,hr,hrC,?_,?_,hinv,?_⟩
  · intro x hx
    exact analyticAt_theta C x (Metric.ball_subset_ball hrC hx)
  · intro x hx
    exact analyticAt_omega C x (Metric.ball_subset_ball hrC hx)
  · intro x hx
    obtain ⟨hsmall,hleft,hright,hbound⟩ := hall x hx
    exact ⟨hsmall,hleft,hright,hbound,
      fun v p => anchor_forms C x (Metric.ball_subset_ball hrC hx) v p,
      fun k p => anchor_frameColumn C x (Metric.ball_subset_ball hrC hx) hsmall k p⟩

end ProjectiveTwistorEinsteinGerms.OriginalNativeCartanForms
