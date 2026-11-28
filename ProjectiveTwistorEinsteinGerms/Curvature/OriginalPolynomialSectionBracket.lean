module

public import ProjectiveTwistorEinsteinGerms.Curvature.OriginalPaperLieDerivations

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.OriginalPolynomialSectionBracket

open FixedTangent FiniteCurvature
open OriginalRecordHorizontalBracket
open OriginalRecordCurvatureTenCoordinateBridgeR1 OriginalRecordTenCoordinateRoundtripR1
open OriginalRecordTenCoordinateDerivationR1
open OriginalConstantBasisDataJacobiR1 OriginalActualDataJacobiR1
open OriginalIndexSpinTenCoefficientBasisR1 OriginalActualCoefficientJacobiR1
open scoped BigOperators

/-- The original FREE section module,not its possibly nonfaithful anchor image. -/
abbrev Section := Fin 10 → RecordPolynomial

def basisSection (i : Fin 10) : Section := Pi.single i 1

def anchor (u : Section) : Derivation ℂ RecordPolynomial RecordPolynomial :=
  ∑ i : Fin 10, u i • actualrho (tenBasis i)

theorem anchor_apply (u : Section) (P : RecordPolynomial) :
    anchor u P = ∑ i : Fin 10, u i * actualrho (tenBasis i) P := by
  simp only [anchor,_root_.sum_apply,Derivation.smul_apply,smul_eq_mul]

theorem anchor_add (u v : Section) : anchor (u+v) = anchor u+anchor v := by
  simp only [anchor,Pi.add_apply,add_smul,Finset.sum_add_distrib]

theorem anchor_smul (f : RecordPolynomial) (u : Section) : anchor (f • u) = f • anchor u := by
  simp only [anchor,Pi.smul_apply,smul_eq_mul,mul_smul,Finset.smul_sum]

theorem anchor_basis (i : Fin 10) : anchor (basisSection i) = actualrho (tenBasis i) := by
  ext P
  rw [anchor_apply]
  simp [basisSection,Pi.single_apply]

private theorem actualT_swap (i j : Index) : actualT j i = -actualT i j := by
  funext e c
  simp only [Matrix.neg_apply,actualT_apply]
  exact eq_neg_of_add_eq_zero_left (raised_curvature_first_swap i j c e)

private theorem table_swap (x y : Index → RecordPolynomial) :
    tableCurvature actualT y x = -tableCurvature actualT x y := by
  funext e c
  change (∑ i : Index, ∑ j : Index, y i*x j*actualT i j e c) =
    -(∑ i : Index, ∑ j : Index, x i*y j*actualT i j e c)
  calc
    _ = ∑ i : Index, ∑ j : Index, -(x i*y j*actualT i j e c) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      have h := congrArg (fun M => M e c) (actualT_swap i j)
      change actualT j i e c = -actualT i j e c at h
      rw [h]
      ring
    _ = _ := by simp only [Finset.sum_neg_distrib]

private theorem data_swap (x y : CoefficientData RecordPolynomial) :
    dataBracket actualT y x = -dataBracket actualT x y := by
  apply Prod.ext
  · change matrixAction y.2 x.1-matrixAction x.2 y.1 =
      -(matrixAction x.2 y.1-matrixAction y.2 x.1)
    abel
  · change (y.2*x.2-x.2*y.2)-tableCurvature actualT y.1 x.1 =
      -((x.2*y.2-y.2*x.2)-tableCurvature actualT x.1 y.1)
    rw [table_swap]
    abel

theorem coefficient_swap (i j k : Fin 10) : actualCoefficient j i k = -actualCoefficient i j k := by
  have h := congrArg (fun p => ambientCoordinatesLinearR p k)
    (data_swap (complexEmbedding (tenBasis i)) (complexEmbedding (tenBasis j)))
  simpa only [actualCoefficient,map_neg,Pi.neg_apply] using h

def coefficientPart (u v : Section) : Section := fun k =>
  ∑ i : Fin 10, ∑ j : Fin 10, u i*v j*actualCoefficient i j k

theorem coefficient_add_left (u v w : Section) :
    coefficientPart (u+v) w = coefficientPart u w+coefficientPart v w := by
  funext k
  simp only [coefficientPart,Pi.add_apply,add_mul,Finset.sum_add_distrib]

theorem coefficient_add_right (u v w : Section) :
    coefficientPart u (v+w) = coefficientPart u v+coefficientPart u w := by
  funext k
  simp only [coefficientPart,Pi.add_apply,mul_add,add_mul,Finset.sum_add_distrib]

theorem coefficient_smul_left (f : RecordPolynomial) (u v : Section) :
    coefficientPart (f • u) v = f • coefficientPart u v := by
  funext k
  simp only [coefficientPart,Pi.smul_apply,smul_eq_mul,mul_assoc,Finset.mul_sum]

theorem coefficient_smul_right (f : RecordPolynomial) (u v : Section) :
    coefficientPart u (f • v) = f • coefficientPart u v := by
  funext k
  simp only [coefficientPart,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem coefficient_skew (u v : Section) : coefficientPart v u = -coefficientPart u v := by
  funext k
  change (∑ i : Fin 10, ∑ j : Fin 10, v i*u j*actualCoefficient i j k) =
    -(∑ i : Fin 10, ∑ j : Fin 10, u i*v j*actualCoefficient i j k)
  calc
    _ = ∑ i : Fin 10, ∑ j : Fin 10, -(u i*v j*actualCoefficient i j k) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      rw [coefficient_swap i j k]
      ring
    _ = _ := by simp only [Finset.sum_neg_distrib]

theorem coefficient_basis (i j k : Fin 10) :
    coefficientPart (basisSection i) (basisSection j) k = actualCoefficient i j k := by
  simp [coefficientPart,basisSection,Pi.single_apply]

/-- The original structure coefficients AND derivatives of nonconstant
polynomial section coefficients;neither derivative term is suppressed. -/
def bracket (u v : Section) : Section := fun k =>
  anchor u (v k)-anchor v (u k)+coefficientPart u v k

theorem bracket_skew (u v : Section) : bracket v u = -bracket u v := by
  funext k
  simp only [bracket,Pi.neg_apply]
  rw [coefficient_skew u v]
  simp only [Pi.neg_apply]
  abel

theorem bracket_add_left (u v w : Section) : bracket (u+v) w = bracket u w+bracket v w := by
  funext k
  simp only [bracket,anchor_add,Derivation.add_apply,Pi.add_apply,map_add,coefficient_add_left]
  abel

theorem bracket_add_right (u v w : Section) : bracket u (v+w) = bracket u v+bracket u w := by
  funext k
  simp only [bracket,anchor_add,Derivation.add_apply,Pi.add_apply,map_add,coefficient_add_right]
  abel

/-- RecordPolynomial Leibniz,not RecordPolynomial bilinearity. -/
theorem bracket_smul_right (u v : Section) (f : RecordPolynomial) :
    bracket u (f • v) = f • bracket u v+(anchor u f) • v := by
  funext k
  simp only [bracket,anchor_smul,coefficient_smul_right,Pi.smul_apply,smul_eq_mul,
    Derivation.smul_apply,Derivation.leibniz,Pi.add_apply]
  ring

theorem bracket_smul_left (u v : Section) (f : RecordPolynomial) :
    bracket (f • u) v = f • bracket u v-(anchor v f) • u := by
  rw [bracket_skew,bracket_smul_right,bracket_skew]
  simp only [smul_neg,neg_add_rev,neg_neg,sub_eq_add_neg]
  abel

theorem bracket_neg_left (u v : Section) : bracket (-u) v = -bracket u v := by
  have h := bracket_smul_left u v (-1)
  simpa only [neg_one_smul,map_neg,Derivation.map_one_eq_zero,neg_zero,zero_smul,sub_zero] using h

theorem bracket_neg_right (u v : Section) : bracket u (-v) = -bracket u v := by
  have h := bracket_smul_right u v (-1)
  simpa only [neg_one_smul,map_neg,Derivation.map_one_eq_zero,neg_zero,zero_smul,add_zero] using h

theorem bracket_basis (i j : Fin 10) : bracket (basisSection i) (basisSection j) =
    fun k => actualCoefficient i j k := by
  funext k
  simp only [bracket,anchor_basis,coefficient_basis]
  have hz (D : Derivation ℂ RecordPolynomial RecordPolynomial) (q : Fin 10) :
      D (basisSection q k) = 0 := by
    by_cases h : k = q <;> simp [basisSection,h]
  rw [hz,hz,sub_self,zero_add]

end ProjectiveTwistorEinsteinGerms.OriginalPolynomialSectionBracket
