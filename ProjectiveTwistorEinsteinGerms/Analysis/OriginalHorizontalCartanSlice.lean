module

public import ProjectiveTwistorEinsteinGerms.Analysis.OriginalNativeCartanStructure
public import ProjectiveTwistorEinsteinGerms.Analysis.AnalyticMarkedOperatorInverse

/-!
# The actual original horizontal four-slice

The embedding is the horizontal summand of the ORIGINAL ten-slot equivalence.
Restricted theta is inverted independently at its actual identity mark. The
physical Record decoder radius and the original Point/Pi norm are unchanged.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.OriginalHorizontalCartanSlice

open FixedTangent PlaneWaves SpinConnectionAlgebra ActualGroupedAnalyticRecordSpace
open OriginalCartanTransport OriginalNativeCartanChart OriginalNativeCartanCoframe
open OriginalNativeCartanInverse OriginalNativeCartanForms OriginalNativeCartanStructure
open OriginalIndexSpinTenCoefficientBasisR1 OriginalTracefreeSpinCoefficientBasisR1
open OriginalFlowPolynomialEvaluation OriginalFiniteWords OriginalFiniteWordCancellation
open scoped Topology BigOperators

def horizontalLinear : Point →ₗ[ℂ] Column where
  toFun v k := Sum.elim v (fun _ : Fin 3 ⊕ Fin 3 => (0 : ℂ)) (tenSlotEquiv.symm k)
  map_add' v w := by
    funext k
    cases h : tenSlotEquiv.symm k <;> simp [h]
  map_smul' c v := by
    funext k
    cases h : tenSlotEquiv.symm k <;> simp [h]

def embedding : Point →L[ℂ] Column := horizontalLinear.toContinuousLinearMap

theorem embedding_apply (v : Point) (k : Fin 10) : embedding v k =
    Sum.elim v (fun _ : Fin 3 ⊕ Fin 3 => (0 : ℂ)) (tenSlotEquiv.symm k) := rfl

theorem etaCoordinates_zero : etaCoordinates (0 : Matrix Index Index ℂ) = 0 := by
  funext s
  cases s with
  | inl i => fin_cases i <;> simp [etaCoordinates, coordinates, alpha, beta]
  | inr i => fin_cases i <;> simp [etaCoordinates, coordinates, alpha, beta]

theorem embedding_eq_tenCoordinates (v : Point) : embedding v = tenCoordinates v 0 := by
  funext k
  change Sum.elim v (fun _ : Fin 3 ⊕ Fin 3 => (0 : ℂ)) (tenSlotEquiv.symm k) =
    Sum.elim v (etaCoordinates 0) (tenSlotEquiv.symm k)
  rw [etaCoordinates_zero]
  rfl

theorem embedding_decode (v : Point) : tenObject (embedding v) = (v, 0) := by
  rw [embedding_eq_tenCoordinates]
  apply tenObject_tenCoordinates
  intro i j
  simp

theorem thetaProjection_embedding (v : Point) : thetaProjection (embedding v) = v :=
  congrArg Prod.fst (embedding_decode v)

theorem omegaProjection_embedding (v : Point) : omegaProjection (embedding v) = 0 :=
  congrArg Prod.snd (embedding_decode v)

theorem embedding_norm_le (v : Point) : ‖embedding v‖ ≤ ‖v‖ := by
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg v)).mpr
  intro k
  rw [embedding_apply]
  cases h : tenSlotEquiv.symm k with
  | inl a => simpa only [h, Sum.elim_inl] using norm_le_pi_norm v a
  | inr s => simpa only [h, Sum.elim_inr, norm_zero] using norm_nonneg v

theorem embedding_mem_ball (v : Point) (r : ℝ) (hv : v ∈ Metric.ball 0 r) :
    embedding v ∈ Metric.ball (0 : Column) r := by
  have hv' : ‖v‖ < r := by simpa only [Metric.mem_ball, dist_zero_right] using hv
  simpa only [Metric.mem_ball, dist_zero_right] using (embedding_norm_le v).trans_lt hv'

variable {A R M : ℝ} {X₀ : Record R}

def sliceTheta (C : Chart A R M (fun i : Fin 10 => i) X₀) (x : Point) : Point →L[ℂ] Point :=
  (theta C (embedding x)).comp embedding

def sliceOmega (C : Chart A R M (fun i : Fin 10 => i) X₀) (x : Point) :
    Point →L[ℂ] MatrixValues := (omega C (embedding x)).comp embedding

def sliceRecord (C : Chart A R M (fun i : Fin 10 => i) X₀) (x : Point) :
    Record (outputRadius C.plan) := C.U (embedding x)

theorem sliceTheta_mark (C : Chart A R M (fun i : Fin 10 => i) X₀) : sliceTheta C 0 = 1 := by
  ext v a
  change theta C (embedding 0) (embedding v) a = v a
  rw [map_zero, theta_mark]
  exact congrFun (thetaProjection_embedding v) a

theorem sliceOmega_mark (C : Chart A R M (fun i : Fin 10 => i) X₀) : sliceOmega C 0 = 0 := by
  ext v a b
  change omega C (embedding 0) (embedding v) a b = 0
  rw [map_zero, omega_mark]
  exact congrFun (congrFun (omegaProjection_embedding v) a) b

theorem analyticAt_sliceTheta (C : Chart A R M (fun i : Fin 10 => i) X₀)
    (x : Point) (hx : x ∈ Metric.ball 0 C.radius) : AnalyticAt ℂ (sliceTheta C) x := by
  have hθ : AnalyticAt ℂ (fun y : Point => theta C (embedding y)) x :=
    AnalyticAt.comp (f := embedding) (analyticAt_theta C _ (embedding_mem_ball x _ hx))
      (embedding.analyticAt x)
  exact AnalyticAt.comp (f := fun y : Point => theta C (embedding y))
    (((ContinuousLinearMap.compL ℂ Point Column Point).flip embedding).analyticAt
      (theta C (embedding x))) hθ

theorem analyticAt_sliceOmega (C : Chart A R M (fun i : Fin 10 => i) X₀)
    (x : Point) (hx : x ∈ Metric.ball 0 C.radius) : AnalyticAt ℂ (sliceOmega C) x := by
  have hω : AnalyticAt ℂ (fun y : Point => omega C (embedding y)) x :=
    AnalyticAt.comp (f := embedding) (analyticAt_omega C _ (embedding_mem_ball x _ hx))
      (embedding.analyticAt x)
  exact AnalyticAt.comp (f := fun y : Point => omega C (embedding y))
    (((ContinuousLinearMap.compL ℂ Point Column MatrixValues).flip embedding).analyticAt
      (omega C (embedding x))) hω

theorem analyticAt_sliceRecord (C : Chart A R M (fun i : Fin 10 => i) X₀)
    (x : Point) (hx : x ∈ Metric.ball 0 C.radius) : AnalyticAt ℂ (sliceRecord C) x := by
  exact AnalyticAt.comp (f := embedding) (C.analytic_record _ (embedding_mem_ball x _ hx))
    (embedding.analyticAt x)

def sliceInverse (C : Chart A R M (fun i : Fin 10 => i) X₀) (x : Point) : Point →L[ℂ] Point :=
  Ring.inverse (sliceTheta C x)

/-- A genuine inverse of the restricted four-dimensional coframe, constructed
from its own mark. This does not extract a block of the full ten-inverse. -/
theorem exists_slice_inverse (C : Chart A R M (fun i : Fin 10 => i) X₀) :
    ∃ r : ℝ, 0 < r ∧ r ≤ C.radius ∧
      AnalyticOnNhd ℂ (sliceInverse C) (Metric.ball 0 r) ∧
      ∀ x ∈ Metric.ball (0 : Point) r, ‖1 - sliceTheta C x‖ < (1 / 2 : ℝ) ∧
        sliceTheta C x * sliceInverse C x = 1 ∧ sliceInverse C x * sliceTheta C x = 1 ∧
        ‖sliceTheta C x‖ ≤ 2 ∧ ‖sliceInverse C x‖ ≤ 2 := by
  simpa only using! AnalyticMarkedOperatorInverse.exists_marked_inverse_ball
    (sliceTheta C) C.radius C.radius_pos (fun x hx => analyticAt_sliceTheta C x hx)
    (sliceTheta_mark C)

end ProjectiveTwistorEinsteinGerms.OriginalHorizontalCartanSlice
