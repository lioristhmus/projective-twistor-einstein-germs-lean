module

public import ProjectiveTwistorEinsteinGerms.Analysis.OriginalEvaluatedCartanBracket
public import ProjectiveTwistorEinsteinGerms.Analysis.OriginalNativeCartanForms

/-!
# The literal Cartan structure equations of the actual native chart

Exterior derivatives here are genuine Frechet derivatives evaluated on two
constant tangent vectors. A varying-field formula must retain its Lie bracket
term. Curvature is the original FULL evaluated curvature. Its direct value on
theta(u),theta(v) is the paper's half-wedge curvature expression.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.OriginalNativeCartanStructure

open FixedTangent PlaneWaves FiniteCurvature DirectionalDerivatives
open ActualGroupedAnalyticRecordSpace OriginalCartanTransport OriginalCartanCoframeDefect
open OriginalNativeCartanChart OriginalNativeCartanCoframe OriginalNativeCartanInverse
open OriginalNativeCartanForms OriginalEvaluatedCartanBracket
open OriginalFlowPolynomialEvaluation OriginalFiniteWords OriginalFiniteWordCancellation
open OriginalConstantBasisDataJacobiR1
open OriginalIndexSpinTenCoefficientBasisR1
open scoped Topology BigOperators

/-- Actual exterior derivative on constant coordinate tangent vectors. -/
def exterior {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    (a : Column → Column →L[ℂ] F) (x u v : Column) : F :=
  fderiv ℂ (fun y => a y v) x u - fderiv ℂ (fun y => a y u) x v

theorem fderiv_eval_const {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    (a : Column → Column →L[ℂ] F) (x u v : Column) (ha : AnalyticAt ℂ a x) :
    fderiv ℂ (fun y => a y v) x u = (fderiv ℂ a x u) v := by
  rw [fderiv_clm_apply ha.differentiableAt (differentiableAt_const v)]
  simp

theorem exterior_eq {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    (a : Column → Column →L[ℂ] F) (x u v : Column) (ha : AnalyticAt ℂ a x) :
    exterior a x u v = (fderiv ℂ a x u) v - (fderiv ℂ a x v) u := by
  rw [exterior, fderiv_eval_const a x u v ha, fderiv_eval_const a x v u ha]

def bracketCLM (e : RecordPolynomial →ₐ[ℂ] ℂ) : Column →L[ℂ] End :=
  ∑ i : Fin 10, (ContinuousLinearMap.proj i : Column →L[ℂ] ℂ).smulRight
    (coefficientOperator i e)

theorem bracketCLM_apply (e : RecordPolynomial →ₐ[ℂ] ℂ) (u v : Column) :
    bracketCLM e u v = coefficientBracket e u v := by
  funext k
  simp [bracketCLM, coefficientOperator_apply, coefficientBracket, Finset.mul_sum,
    mul_comm, mul_left_comm]

def transportedBracket (e : RecordPolynomial →ₐ[ℂ] ℂ) (T : End) : Column →L[ℂ] End :=
  ((ContinuousLinearMap.compL ℂ Column Column Column).flip T).comp ((bracketCLM e).comp T)

theorem transportedBracket_apply (e : RecordPolynomial →ₐ[ℂ] ℂ) (T : End)
    (u v : Column) : transportedBracket e T u v = coefficientBracket e (T u) (T v) :=
  bracketCLM_apply e (T u) (T v)

variable {A R M : ℝ} {X₀ : Record R}

theorem coframe_basis (C : Chart A R M (fun i : Fin 10 => i) X₀)
    (x : Column) (j : Fin 10) : coframe C x (Pi.single j (1 : ℂ)) = C.columns x j := by
  funext k
  simp [coframe_apply, Pi.single_apply]

theorem fderiv_coframe_basis_component (C : Chart A R M (fun i : Fin 10 => i) X₀)
    (x : Column) (hx : x ∈ Metric.ball 0 C.radius) (i j k : Fin 10) :
    (fderiv ℂ (coframe C) x (Pi.single i (1 : ℂ))) (Pi.single j (1 : ℂ)) k =
      directional (Pi.single i (1 : ℂ)) (fun y => C.columns y j k) x := by
  have heval := fderiv_eval_const (coframe C) x (Pi.single i (1 : ℂ))
    (Pi.single j (1 : ℂ)) (analyticAt_coframe C x hx)
  have hfun : (fun y => coframe C y (Pi.single j (1 : ℂ))) = fun y => C.columns y j := by
    funext y
    exact coframe_basis C y j
  rw [hfun] at heval
  have hj := analyticAt_pi_iff.mp (C.analytic_columns x hx) j
  have hp := congrArg (fun L : Column →L[ℂ] ℂ => L (Pi.single i (1 : ℂ)))
    (fderiv_apply hj.differentiableAt k)
  change directional (Pi.single i (1 : ℂ)) (fun y => C.columns y j k) x =
    (fderiv ℂ (fun y => C.columns y j) x (Pi.single i (1 : ℂ))) k at hp
  exact (congrArg (fun w : Column => w k) heval).symm.trans hp.symm

/-- The actual whole defect is a true continuous bilinear operator. -/
def defectOperator (C : Chart A R M (fun i : Fin 10 => i) X₀) (x : Column) :
    Column →L[ℂ] End :=
  fderiv ℂ (coframe C) x - (fderiv ℂ (coframe C) x).flip +
    transportedBracket (evaluation (outputRadius C.plan) (C.U x)) (coframe C x)

theorem defectOperator_apply (C : Chart A R M (fun i : Fin 10 => i) X₀)
    (x u v : Column) : defectOperator C x u v =
      (fderiv ℂ (coframe C) x u) v - (fderiv ℂ (coframe C) x v) u +
        coefficientBracket (evaluation (outputRadius C.plan) (C.U x))
          (coframe C x u) (coframe C x v) := by
  change (fderiv ℂ (coframe C) x u) v - (fderiv ℂ (coframe C) x v) u +
      transportedBracket (evaluation (outputRadius C.plan) (C.U x)) (coframe C x) u v = _
  rw [transportedBracket_apply]

theorem defectOperator_basis_zero (C : Chart A R M (fun i : Fin 10 => i) X₀)
    (hC : HasCoframe C) (x : Column) (hx : x ∈ Metric.ball 0 C.radius) (i j : Fin 10) :
    defectOperator C x (Pi.single i (1 : ℂ)) (Pi.single j (1 : ℂ)) = 0 := by
  rw [defectOperator_apply]
  funext k
  change (fderiv ℂ (coframe C) x (Pi.single i (1 : ℂ))) (Pi.single j (1 : ℂ)) k -
      (fderiv ℂ (coframe C) x (Pi.single j (1 : ℂ))) (Pi.single i (1 : ℂ)) k +
      coefficientBracket (evaluation (outputRadius C.plan) (C.U x))
        (coframe C x (Pi.single i (1 : ℂ))) (coframe C x (Pi.single j (1 : ℂ))) k = 0
  rw [fderiv_coframe_basis_component C x hx i j k,
    fderiv_coframe_basis_component C x hx j i k, coframe_basis, coframe_basis]
  exact congrFun (hC x hx i j) k

theorem defectOperator_zero (C : Chart A R M (fun i : Fin 10 => i) X₀)
    (hC : HasCoframe C) (x : Column) (hx : x ∈ Metric.ball 0 C.radius) :
    defectOperator C x = 0 := by
  have hb (i : Fin 10) : defectOperator C x (Pi.single i (1 : ℂ)) = 0 := by
    apply ContinuousLinearMap.ext
    intro v
    rw [clm_coordinate_expansion (defectOperator C x (Pi.single i (1 : ℂ))) v]
    simp only [defectOperator_basis_zero C hC x hx i, smul_zero, Finset.sum_const_zero,
      zero_apply]
  apply ContinuousLinearMap.ext
  intro u
  rw [clm_coordinate_expansion (defectOperator C x) u]
  simp only [hb, smul_zero, Finset.sum_const_zero, zero_apply]

theorem coframe_structure (C : Chart A R M (fun i : Fin 10 => i) X₀)
    (hC : HasCoframe C) (x : Column) (hx : x ∈ Metric.ball 0 C.radius) (u v : Column) :
    exterior (coframe C) x u v +
      coefficientBracket (evaluation (outputRadius C.plan) (C.U x))
        (coframe C x u) (coframe C x v) = 0 := by
  rw [exterior_eq (coframe C) x u v (analyticAt_coframe C x hx), ← defectOperator_apply]
  rw [defectOperator_zero C hC x hx]
  rfl

theorem exterior_projection {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    (L : Column →L[ℂ] F) (C : Chart A R M (fun i : Fin 10 => i) X₀)
    (x : Column) (hx : x ∈ Metric.ball 0 C.radius) (u v : Column) :
    exterior (fun y => L.comp (coframe C y)) x u v = L (exterior (coframe C) x u v) := by
  have hh (w : Column) : fderiv ℂ (fun y => L (coframe C y w)) x =
      L.comp (fderiv ℂ (fun y => coframe C y w) x) :=
    (L.hasFDerivAt.comp x ((analyticAt_coframe C x hx).differentiableAt.clm_apply
      (differentiableAt_const w)).hasFDerivAt).fderiv
  change fderiv ℂ (fun y => L (coframe C y v)) x u -
    fderiv ℂ (fun y => L (coframe C y u)) x v = _
  rw [hh v, hh u]
  exact (map_sub L _ _).symm

/-- Explicit conversion from the literal finite entry array to the original
matrix type. No matrix norm or value is changed by this typed identity. -/
def omegaMatrixProjection : Column →ₗ[ℂ] Matrix Index Index ℂ :=
  (Matrix.ofLinearEquiv ℂ : MatrixValues ≃ₗ[ℂ] Matrix Index Index ℂ).toLinearMap.comp
    omegaProjection.toLinearMap

def omegaMatrix (C : Chart A R M (fun i : Fin 10 => i) X₀) (x v : Column) :
    Matrix Index Index ℂ := Matrix.of (omega C x v)

theorem omegaMatrix_apply (C : Chart A R M (fun i : Fin 10 => i) X₀)
    (x v : Column) (i j : Index) : omegaMatrix C x v i j = omega C x v i j := rfl

/-- Literal dtheta + omega wedge theta = 0 on constant tangent vectors. -/
theorem torsion_equation (C : Chart A R M (fun i : Fin 10 => i) X₀)
    (hC : HasCoframe C) (x : Column) (hx : x ∈ Metric.ball 0 C.radius) (u v : Column) :
    exterior (theta C) x u v +
      (matrixAction (omegaMatrix C x u) (theta C x v) -
        matrixAction (omegaMatrix C x v) (theta C x u)) = 0 := by
  have hb : thetaProjection (coefficientBracket (evaluation (outputRadius C.plan) (C.U x))
      (coframe C x u) (coframe C x v)) =
      matrixAction (omegaMatrix C x u) (theta C x v) -
        matrixAction (omegaMatrix C x v) (theta C x u) :=
    congrArg Prod.fst (decode_coefficientBracket _ (coframe C x u) (coframe C x v))
  have hd : exterior (theta C) x u v = thetaProjection (exterior (coframe C) x u v) := by
    simpa only using! exterior_projection thetaProjection C x hx u v
  rw [hd, ← hb]
  simpa only [map_add, map_zero] using
    congrArg thetaProjection (coframe_structure C hC x hx u v)

/-- Literal d omega + omega wedge omega = R(theta(u),theta(v)); the direct
curvature value is the manuscript's half-wedge convention. -/
theorem curvature_equation (C : Chart A R M (fun i : Fin 10 => i) X₀)
    (hC : HasCoframe C) (x : Column) (hx : x ∈ Metric.ball 0 C.radius) (u v : Column) :
    Matrix.of (exterior (omega C) x u v) +
      matrixCommutator (omegaMatrix C x u) (omegaMatrix C x v) =
      tableCurvature (evaluatedCurvature (evaluation (outputRadius C.plan) (C.U x)))
        (theta C x u) (theta C x v) := by
  have hb : omegaMatrixProjection (coefficientBracket (evaluation (outputRadius C.plan) (C.U x))
      (coframe C x u) (coframe C x v)) =
      matrixCommutator (omegaMatrix C x u) (omegaMatrix C x v) -
        tableCurvature (evaluatedCurvature (evaluation (outputRadius C.plan) (C.U x)))
          (theta C x u) (theta C x v) :=
    congrArg Prod.snd (decode_coefficientBracket _ (coframe C x u) (coframe C x v))
  have hdRaw : exterior (omega C) x u v = omegaProjection (exterior (coframe C) x u v) := by
    simpa only using! exterior_projection omegaProjection C x hx u v
  have hd := congrArg (Matrix.of : MatrixValues → Matrix Index Index ℂ) hdRaw
  change Matrix.of (exterior (omega C) x u v) =
    omegaMatrixProjection (exterior (coframe C) x u v) at hd
  have he : Matrix.of (exterior (omega C) x u v) +
      (matrixCommutator (omegaMatrix C x u) (omegaMatrix C x v) -
        tableCurvature (evaluatedCurvature (evaluation (outputRadius C.plan) (C.U x)))
          (theta C x u) (theta C x v)) = 0 := by
    rw [hd, ← hb]
    simpa only [map_add, map_zero] using
      congrArg omegaMatrixProjection (coframe_structure C hC x hx u v)
  exact sub_eq_zero.mp (by simpa only [add_sub_assoc] using he)

/-- Both actual structure equations, on a specified native coordinate ball. -/
def HasStructure (C : Chart A R M (fun i : Fin 10 => i) X₀) (r : ℝ) : Prop :=
  ∀ x ∈ Metric.ball (0 : Column) r, ∀ u v : Column,
    (exterior (theta C) x u v + (matrixAction (omegaMatrix C x u) (theta C x v) -
      matrixAction (omegaMatrix C x v) (theta C x u)) = 0) ∧
    Matrix.of (exterior (omega C) x u v) +
      matrixCommutator (omegaMatrix C x u) (omegaMatrix C x v) =
      tableCurvature (evaluatedCurvature (evaluation (outputRadius C.plan) (C.U x)))
        (theta C x u) (theta C x v)

/-- Source-only actual Cartan realization at the structure-equation level.
Metric, quotient, Levi-Civita and bounded-family uniformity remain later gates. -/
theorem exists_original_native_Cartan (R M : ℝ) (hR : 0 < R) (hM : 0 ≤ M)
    (X₀ : Record R) (hX₀ : ‖X₀‖ ≤ M) :
    ∃ C : Chart horizontalBudget R M (fun i : Fin 10 => i) X₀,
      Constructed C ∧ HasCoframe C ∧ coframe C 0 = 1 ∧
      ∃ r : ℝ, 0 < r ∧ r ≤ C.radius ∧
        AnalyticOnNhd ℂ (theta C) (Metric.ball 0 r) ∧
        AnalyticOnNhd ℂ (omega C) (Metric.ball 0 r) ∧
        AnalyticOnNhd ℂ (inverseCoframe C) (Metric.ball 0 r) ∧
        (∀ x ∈ Metric.ball (0 : Column) r,
          ‖1 - coframe C x‖ < (1 / 2 : ℝ) ∧
          coframe C x * inverseCoframe C x = 1 ∧
          inverseCoframe C x * coframe C x = 1 ∧ ‖inverseCoframe C x‖ ≤ 2) ∧
        HasStructure C r ∧
        ∀ x ∈ Metric.ball (0 : Column) r, ∀ (v : Column) (p : RecordPolynomial),
          directional v (fun y => evaluation (outputRadius C.plan) (C.U y) p) x =
            evaluation (outputRadius C.plan) (C.U x) (OriginalActualDataJacobiR1.actualrho
              (theta C x v, omega C x v) p) := by
  obtain ⟨C,hC,hcoframe,hmark,r,hr,hrC,hθ,hω,hinv,hall⟩ :=
    exists_original_ten_anchored_forms R M hR hM X₀ hX₀
  refine ⟨C,hC,hcoframe,hmark,r,hr,hrC,hθ,hω,hinv,?_,?_,?_⟩
  · intro x hx
    obtain ⟨hsmall,hleft,hright,hbound,_⟩ := hall x hx
    exact ⟨hsmall,hleft,hright,hbound⟩
  · intro x hx u v
    exact ⟨torsion_equation C hcoframe x (Metric.ball_subset_ball hrC hx) u v,
      curvature_equation C hcoframe x (Metric.ball_subset_ball hrC hx) u v⟩
  · intro x hx v p
    exact anchor_forms C x (Metric.ball_subset_ball hrC hx) v p

end ProjectiveTwistorEinsteinGerms.OriginalNativeCartanStructure
