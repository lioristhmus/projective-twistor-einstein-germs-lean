module

public import ProjectiveTwistorEinsteinGerms.Curvature.OriginalPolynomialSectionBracket

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.OriginalPolynomialSectionAnchor

open FiniteCurvature OriginalIndexSpinTenCoefficientBasisR1
open OriginalActualDataJacobiR1 OriginalActualCoefficientJacobiR1 OriginalActualTenAnchorBracketR1
open OriginalPolynomialSectionBracket
open scoped BigOperators

theorem anchor_neg (u : Section) : anchor (-u) = -anchor u := by
  apply Derivation.ext
  intro P
  change anchor (-u) P = -(anchor u P)
  rw [anchor_apply,anchor_apply]
  simp only [Pi.neg_apply,neg_mul,Finset.sum_neg_distrib]

/-- The defect is tested on each ACTUAL polynomial,not on an anchor quotient. -/
def anchorDefect (u v : Section) (P : RecordPolynomial) : RecordPolynomial :=
  anchor (bracket u v) P-(anchor u (anchor v P)-anchor v (anchor u P))

theorem defect_swap (u v : Section) (P : RecordPolynomial) :
    anchorDefect v u P = -anchorDefect u v P := by
  unfold anchorDefect
  rw [bracket_skew u v,anchor_neg]
  simp only [Derivation.neg_apply]
  ring

theorem defect_add_right (u v w : Section) (P : RecordPolynomial) :
    anchorDefect u (v+w) P = anchorDefect u v P+anchorDefect u w P := by
  simp only [anchorDefect,bracket_add_right,anchor_add,Derivation.add_apply,map_add]
  ring

theorem defect_smul_right (u v : Section) (f P : RecordPolynomial) :
    anchorDefect u (f • v) P = f*anchorDefect u v P := by
  simp only [anchorDefect,bracket_smul_right,anchor_add,anchor_smul,Derivation.add_apply,
    Derivation.smul_apply,smul_eq_mul,Derivation.leibniz]
  ring

theorem defect_add_left (u v w : Section) (P : RecordPolynomial) :
    anchorDefect (u+v) w P = anchorDefect u w P+anchorDefect v w P := by
  calc
    _ = -anchorDefect w (u+v) P := defect_swap w (u+v) P
    _ = -(anchorDefect w u P+anchorDefect w v P) := by rw [defect_add_right]
    _ = _ := by rw [defect_swap u w,defect_swap v w]; ring

theorem defect_smul_left (u v : Section) (f P : RecordPolynomial) :
    anchorDefect (f • u) v P = f*anchorDefect u v P := by
  calc
    _ = -anchorDefect v (f • u) P := defect_swap v (f • u) P
    _ = -(f*anchorDefect v u P) := by rw [defect_smul_right]
    _ = _ := by rw [defect_swap u v]; ring

def defectLinearRight (u : Section) (P : RecordPolynomial) : Section →ₗ[RecordPolynomial] RecordPolynomial where
  toFun v := anchorDefect u v P
  map_add' v w := defect_add_right u v w P
  map_smul' f v := defect_smul_right u v f P

def defectLinearLeft (v : Section) (P : RecordPolynomial) : Section →ₗ[RecordPolynomial] RecordPolynomial where
  toFun u := anchorDefect u v P
  map_add' u w := defect_add_left u w v P
  map_smul' f u := defect_smul_left u v f P

theorem section_expansion (u : Section) : u = ∑ i : Fin 10, u i • basisSection i := by
  funext k
  simp [basisSection,Finset.sum_apply,Pi.smul_apply,Pi.single_apply]

theorem defect_basis (i j : Fin 10) (P : RecordPolynomial) :
    anchorDefect (basisSection i) (basisSection j) P = 0 := by
  unfold anchorDefect
  rw [bracket_basis,anchor_apply]
  simp only [anchor_basis]
  exact sub_eq_zero.mpr (actualCoefficient_anchor i j P).symm

/-- R-bilinearity of the defect,not anchor injectivity,extends the original
constant-basis identity to EVERY independent polynomial section coefficient. -/
theorem defect_zero (u v : Section) (P : RecordPolynomial) : anchorDefect u v P = 0 := by
  have hb (i : Fin 10) : anchorDefect (basisSection i) v P = 0 := by
    have h := congrArg (defectLinearRight (basisSection i) P) (section_expansion v)
    simp only [map_sum,map_smul,smul_eq_mul] at h
    change anchorDefect (basisSection i) v P =
      ∑ j : Fin 10, v j*anchorDefect (basisSection i) (basisSection j) P at h
    rw [h]
    simp only [defect_basis,mul_zero,Finset.sum_const_zero]
  have h := congrArg (defectLinearLeft v P) (section_expansion u)
  simp only [map_sum,map_smul,smul_eq_mul] at h
  change anchorDefect u v P = ∑ i : Fin 10, u i*anchorDefect (basisSection i) v P at h
  rw [h]
  simp only [hb,mul_zero,Finset.sum_const_zero]

/-- The SAME actual derivation anchor intertwines the explicit original FREE
section bracket on EVERY polynomial;no faithful-anchor premise is used. -/
theorem anchor_bracket (u v : Section) (P : RecordPolynomial) :
    anchor (bracket u v) P = anchor u (anchor v P)-anchor v (anchor u P) :=
  sub_eq_zero.mp (defect_zero u v P)

end ProjectiveTwistorEinsteinGerms.OriginalPolynomialSectionAnchor
