module

public import ProjectiveTwistorEinsteinGerms.Analysis.OriginalCartanCoframeDefect

/-!
# Direct decoding of the SAME original evaluated Cartan bracket

This is an identity in the original free ten-dimensional section module.
No faithfulness of its polynomial anchor is used. The curvature table retains
the FULL original curvature, output row e and input column c.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.OriginalEvaluatedCartanBracket

open FixedTangent PlaneWaves FiniteCurvature
open OriginalCartanTransport OriginalCartanCoframeDefect
open OriginalIndexSpinTenCoefficientBasisR1 OriginalRecordTenCoordinateDerivationR1
open OriginalRecordTenCoordinateRoundtripR1 OriginalTenBasisScalarExtensionR1
open OriginalConstantBasisDataJacobiR1 OriginalDataBracketBilinearityR1
open OriginalActualDataJacobiR1 OriginalActualCoefficientJacobiR1
open scoped BigOperators

def evalData (e : RecordPolynomial →ₐ[ℂ] ℂ) :
    CoefficientData RecordPolynomial →ₗ[ℂ] CoefficientData ℂ where
  toFun p := (fun i => e (p.1 i), fun i j => e (p.2 i j))
  map_add' p q := by
    apply Prod.ext
    · funext i
      exact map_add e _ _
    · funext i j
      exact map_add e _ _
  map_smul' c p := by
    apply Prod.ext
    · funext i
      exact e.toLinearMap.map_smul c (p.1 i)
    · funext i j
      exact e.toLinearMap.map_smul c (p.2 i j)

theorem evalData_smul (e : RecordPolynomial →ₐ[ℂ] ℂ)
    (c : RecordPolynomial) (p : CoefficientData RecordPolynomial) :
    evalData e (c • p) = e c • evalData e p := by
  apply Prod.ext
  · funext i
    exact map_mul e c (p.1 i)
  · funext i j
    exact map_mul e c (p.2 i j)

theorem evalData_embedding (e : RecordPolynomial →ₐ[ℂ] ℂ) (x : ComplexLabel) :
    evalData e (complexEmbedding (R := RecordPolynomial) x) = x := by
  apply Prod.ext
  · funext i
    change e (algebraMap ℂ RecordPolynomial (x.1 i)) = x.1 i
    simpa only [Algebra.algebraMap_self_apply] using e.commutes (x.1 i)
  · funext i j
    change e (algebraMap ℂ RecordPolynomial (x.2 i j)) = x.2 i j
    simpa only [Algebra.algebraMap_self_apply] using e.commutes (x.2 i j)

theorem evalData_tenObject (e : RecordPolynomial →ₐ[ℂ] ℂ)
    (u : Fin 10 → RecordPolynomial) :
    evalData e (tenObjectR u) = tenObject (fun k => e (u k)) := by
  have hb (k : Fin 10) : evalData e (tenBasisR (R := RecordPolynomial) k) = tenBasis k := by
    rw [tenBasisR_algebraMap]
    exact evalData_embedding e (tenBasis k)
  calc
    _ = ∑ k : Fin 10, e (u k) • tenBasis k := by
      rw [tenObjectR_eq_sum, map_sum]
      apply Finset.sum_congr rfl
      intro k _
      rw [evalData_smul, hb]
    _ = _ := (tenObjectR_eq_sum (R := ℂ) (fun k => e (u k))).symm

def evaluatedCurvature (e : RecordPolynomial →ₐ[ℂ] ℂ)
    (a b : Index) : Matrix Index Index ℂ := fun r c => e (actualT a b r c)

theorem evalData_dataBracket (e : RecordPolynomial →ₐ[ℂ] ℂ)
    (T : Index → Index → Matrix Index Index RecordPolynomial)
    (x y : CoefficientData RecordPolynomial) :
    evalData e (dataBracket T x y) =
      dataBracket (fun a b r c => e (T a b r c)) (evalData e x) (evalData e y) := by
  apply Prod.ext
  · funext i
    simp only [evalData, LinearMap.coe_mk, AddHom.coe_mk, dataBracket, matrixAction,
      Pi.sub_apply, map_sub, map_sum, map_mul]
  · funext i j
    change e (matrixCommutator x.2 y.2 i j - (tableCurvature T x.1 y.1) i j) =
      matrixCommutator (fun r c => e (x.2 r c)) (fun r c => e (y.2 r c)) i j -
        (tableCurvature (fun a b r c => e (T a b r c))
          (fun r => e (x.1 r)) (fun r => e (y.1 r))) i j
    simp only [matrixCommutator, tableCurvature, Matrix.sub_apply, Matrix.mul_apply',
      dotProduct, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, map_sub, map_sum, map_mul]
    rfl

/-- Decode the original coefficient definition itself, before any evaluation. -/
theorem decoded_coefficient_basis (i j : Fin 10) :
    tenObjectR (fun k => actualCoefficient i j k) =
      dataBracket actualT (complexEmbedding (tenBasis i)) (complexEmbedding (tenBasis j)) := by
  change tenObjectR (ambientCoordinatesR
    (dataBracket actualT (complexEmbedding (tenBasis i)) (complexEmbedding (tenBasis j))).1
    (dataBracket actualT (complexEmbedding (tenBasis i)) (complexEmbedding (tenBasis j))).2) = _
  exact tenObjectR_ambientCoordinatesR _ _ (inner_tenBasis_etaSkewR i j)

theorem evaluated_basis_bracket (e : RecordPolynomial →ₐ[ℂ] ℂ) (i j : Fin 10) :
    tenObject (fun k => e (actualCoefficient i j k)) =
      dataBracket (evaluatedCurvature e) (tenBasis i) (tenBasis j) := by
  have h := congrArg (evalData e) (decoded_coefficient_basis i j)
  rw [evalData_tenObject, evalData_dataBracket, evalData_embedding, evalData_embedding] at h
  exact h

theorem table_add_left (T : Index → Index → Matrix Index Index ℂ)
    (a b c : Point) : tableCurvature T (a + b) c =
      tableCurvature T a c + tableCurvature T b c := by
  change (∑ i, ∑ j, ((a i + b i) * c j) • T i j) =
    (∑ i, ∑ j, (a i * c j) • T i j) + (∑ i, ∑ j, (b i * c j) • T i j)
  simp only [add_mul, add_smul, Finset.sum_add_distrib]

theorem table_smul_left (T : Index → Index → Matrix Index Index ℂ)
    (r : ℂ) (a b : Point) : tableCurvature T (r • a) b = r • tableCurvature T a b := by
  change (∑ i, ∑ j, ((r * a i) * b j) • T i j) =
    r • (∑ i, ∑ j, (a i * b j) • T i j)
  simp only [Finset.smul_sum, smul_smul, mul_assoc]

theorem bracket_add_left (T : Index → Index → Matrix Index Index ℂ)
    (x y z : CoefficientData ℂ) : dataBracket T (x + y) z =
      dataBracket T x z + dataBracket T y z := by
  apply Prod.ext
  · change Matrix.mulVec (x.2 + y.2) z.1 - Matrix.mulVec z.2 (x.1 + y.1) =
      (Matrix.mulVec x.2 z.1 - Matrix.mulVec z.2 x.1) +
        (Matrix.mulVec y.2 z.1 - Matrix.mulVec z.2 y.1)
    rw [Matrix.add_mulVec, Matrix.mulVec_add]
    abel
  · change matrixCommutator (x.2 + y.2) z.2 - tableCurvature T (x.1 + y.1) z.1 =
      (matrixCommutator x.2 z.2 - tableCurvature T x.1 z.1) +
        (matrixCommutator y.2 z.2 - tableCurvature T y.1 z.1)
    rw [table_add_left]
    unfold matrixCommutator
    noncomm_ring

theorem bracket_smul_left (T : Index → Index → Matrix Index Index ℂ)
    (r : ℂ) (x y : CoefficientData ℂ) :
    dataBracket T (r • x) y = r • dataBracket T x y := by
  apply Prod.ext
  · change Matrix.mulVec (r • x.2) y.1 - Matrix.mulVec y.2 (r • x.1) =
      r • (Matrix.mulVec x.2 y.1 - Matrix.mulVec y.2 x.1)
    rw [Matrix.smul_mulVec, Matrix.mulVec_smul, smul_sub]
  · change matrixCommutator (r • x.2) y.2 - tableCurvature T (r • x.1) y.1 =
      r • (matrixCommutator x.2 y.2 - tableCurvature T x.1 y.1)
    rw [table_smul_left]
    simp only [matrixCommutator, Matrix.smul_mul, Matrix.mul_smul, smul_sub]

def bracketLeftLinear (T : Index → Index → Matrix Index Index ℂ)
    (y : CoefficientData ℂ) : CoefficientData ℂ →ₗ[ℂ] CoefficientData ℂ where
  toFun x := dataBracket T x y
  map_add' x z := bracket_add_left T x z y
  map_smul' r x := bracket_smul_left T r x y

def bracketRightLinear (T : Index → Index → Matrix Index Index ℂ)
    (x : CoefficientData ℂ) : CoefficientData ℂ →ₗ[ℂ] CoefficientData ℂ where
  toFun y := dataBracket T x y
  map_add' y z := dataBracket_add_right T x y z
  map_smul' r y := dataBracket_smul_right T r x y

theorem dataBracket_ten_expansion (T : Index → Index → Matrix Index Index ℂ)
    (u v : Column) :
    dataBracket T (tenObject u) (tenObject v) =
      ∑ i : Fin 10, ∑ j : Fin 10, (u i * v j) • dataBracket T (tenBasis i) (tenBasis j) := by
  have hu : tenObject u = ∑ i : Fin 10, u i • tenBasis i := tenObjectR_eq_sum u
  have hv : tenObject v = ∑ j : Fin 10, v j • tenBasis j := tenObjectR_eq_sum v
  calc
    _ = bracketLeftLinear T (tenObject v) (∑ i : Fin 10, u i • tenBasis i) := by rw [← hu]; rfl
    _ = ∑ i : Fin 10, u i • dataBracket T (tenBasis i) (tenObject v) := by
      rw [map_sum]
      simp only [map_smul]
      rfl
    _ = ∑ i : Fin 10, u i • (bracketRightLinear T (tenBasis i)
        (∑ j : Fin 10, v j • tenBasis j)) := by rw [← hv]; rfl
    _ = _ := by
      simp only [map_sum, map_smul, Finset.smul_sum, smul_smul]
      rfl

/-- The original evaluated structure bracket is exactly the original
horizontal/vertical data bracket, on arbitrary coefficient vectors. -/
theorem decode_coefficientBracket (e : RecordPolynomial →ₐ[ℂ] ℂ) (u v : Column) :
    tenObject (coefficientBracket e u v) =
      dataBracket (evaluatedCurvature e) (tenObject u) (tenObject v) := by
  have hcolumns : coefficientBracket e u v = ∑ i : Fin 10, ∑ j : Fin 10,
      (u i * v j) • (fun k => e (actualCoefficient i j k)) := by
    funext k
    simp only [coefficientBracket, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  calc
    _ = tenObjectLinearR (R := ℂ) (∑ i : Fin 10, ∑ j : Fin 10,
        (u i * v j) • (fun k => e (actualCoefficient i j k))) := by rw [← hcolumns]; rfl
    _ = ∑ i : Fin 10, ∑ j : Fin 10,
        (u i * v j) • tenObject (fun k => e (actualCoefficient i j k)) := by
      simp only [map_sum, map_smul]
      rfl
    _ = ∑ i : Fin 10, ∑ j : Fin 10,
        (u i * v j) • dataBracket (evaluatedCurvature e) (tenBasis i) (tenBasis j) := by
      simp_rw [evaluated_basis_bracket]
    _ = _ := (dataBracket_ten_expansion (evaluatedCurvature e) u v).symm

end ProjectiveTwistorEinsteinGerms.OriginalEvaluatedCartanBracket
