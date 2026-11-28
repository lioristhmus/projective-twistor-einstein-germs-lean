module

public import ProjectiveTwistorEinsteinGerms.Curvature.OriginalPolynomialSectionAnchor

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.OriginalPolynomialSectionJacobi

open FiniteCurvature OriginalIndexSpinTenCoefficientBasisR1
open OriginalActualDataJacobiR1 OriginalActualCoefficientJacobiR1
open OriginalPolynomialSectionBracket OriginalPolynomialSectionAnchor
open scoped BigOperators

def jacobiator (u v w : Section) : Section :=
  bracket u (bracket v w)-bracket (bracket u v) w-bracket v (bracket u w)

theorem jacobiator_cyclic_form (u v w : Section) : jacobiator u v w =
    bracket u (bracket v w)+bracket v (bracket w u)+bracket w (bracket u v) := by
  unfold jacobiator
  rw [bracket_skew w (bracket u v),bracket_skew w u,bracket_neg_right]
  abel

theorem jacobiator_rotate (u v w : Section) : jacobiator u v w = jacobiator v w u := by
  simp only [jacobiator_cyclic_form]
  abel

theorem jacobiator_add_third (u v w x : Section) :
    jacobiator u v (w+x) = jacobiator u v w+jacobiator u v x := by
  simp only [jacobiator,bracket_add_right]
  abel

/-- Exactly the anchor commutator cancels the extra derivative terms.
No Lie/Jacobi law on sections or faithful-anchor premise is used. -/
theorem jacobiator_smul_third (u v w : Section) (f : RecordPolynomial) :
    jacobiator u v (f • w) = f • jacobiator u v w := by
  unfold jacobiator
  simp only [bracket_smul_right,bracket_add_right]
  rw [anchor_bracket]
  simp only [sub_smul,smul_sub]
  abel

theorem jacobiator_add_first (u x v w : Section) :
    jacobiator (u+x) v w = jacobiator u v w+jacobiator x v w := by
  calc
    _ = jacobiator v w (u+x) := jacobiator_rotate (u+x) v w
    _ = jacobiator v w u+jacobiator v w x := jacobiator_add_third v w u x
    _ = _ := by rw [← jacobiator_rotate u v w,← jacobiator_rotate x v w]

theorem jacobiator_smul_first (u v w : Section) (f : RecordPolynomial) :
    jacobiator (f • u) v w = f • jacobiator u v w := by
  calc
    _ = jacobiator v w (f • u) := jacobiator_rotate (f • u) v w
    _ = f • jacobiator v w u := jacobiator_smul_third v w u f
    _ = _ := by rw [← jacobiator_rotate u v w]

theorem jacobiator_add_second (u v x w : Section) :
    jacobiator u (v+x) w = jacobiator u v w+jacobiator u x w := by
  calc
    _ = jacobiator w u (v+x) := (jacobiator_rotate w u (v+x)).symm
    _ = jacobiator w u v+jacobiator w u x := jacobiator_add_third w u v x
    _ = _ := by rw [jacobiator_rotate w u v,jacobiator_rotate w u x]

theorem jacobiator_smul_second (u v w : Section) (f : RecordPolynomial) :
    jacobiator u (f • v) w = f • jacobiator u v w := by
  calc
    _ = jacobiator w u (f • v) := (jacobiator_rotate w u (f • v)).symm
    _ = f • jacobiator w u v := jacobiator_smul_third w u v f
    _ = _ := by rw [jacobiator_rotate w u v]

def jacobiatorLinearThird (u v : Section) : Section →ₗ[RecordPolynomial] Section where
  toFun w := jacobiator u v w
  map_add' w x := jacobiator_add_third u v w x
  map_smul' f w := jacobiator_smul_third u v w f

def jacobiatorLinearSecond (u w : Section) : Section →ₗ[RecordPolynomial] Section where
  toFun v := jacobiator u v w
  map_add' v x := jacobiator_add_second u v x w
  map_smul' f v := jacobiator_smul_second u v w f

def jacobiatorLinearFirst (v w : Section) : Section →ₗ[RecordPolynomial] Section where
  toFun u := jacobiator u v w
  map_add' u x := jacobiator_add_first u x v w
  map_smul' f u := jacobiator_smul_first u v w f

theorem anchor_basis_value (u : Section) (i k : Fin 10) : anchor u (basisSection i k) = 0 := by
  by_cases h : k = i <;> simp [basisSection,h]

theorem bracket_basis_left_apply (i : Fin 10) (v : Section) (k : Fin 10) :
    bracket (basisSection i) v k = actualrho (tenBasis i) (v k)+
      ∑ q : Fin 10, v q*actualCoefficient i q k := by
  change anchor (basisSection i) (v k)-anchor v (basisSection i k)+
    coefficientPart (basisSection i) v k = _
  rw [anchor_basis,anchor_basis_value,sub_zero]
  apply congrArg (fun c : RecordPolynomial => actualrho (tenBasis i) (v k)+c)
  simp [coefficientPart,basisSection,Pi.single_apply]

/-- The actual coefficient Jacobi,with the SAME coefficients/anchor and signs. -/
theorem jacobiator_basis (i j l : Fin 10) :
    jacobiator (basisSection i) (basisSection j) (basisSection l) = 0 := by
  rw [jacobiator_cyclic_form]
  funext k
  simp only [Pi.add_apply,Pi.zero_apply,bracket_basis,bracket_basis_left_apply]
  have h := paper_coefficient_Jacobi i j l k
  simp only [Finset.sum_add_distrib] at h
  linear_combination h

/-- Genuine Jacobi on the ORIGINAL free sections,proved by R-trilinearity and
three explicit original basis expansions;not pulled back from the anchor image. -/
theorem jacobiator_zero (u v w : Section) : jacobiator u v w = 0 := by
  have hij (i j : Fin 10) : jacobiator (basisSection i) (basisSection j) w = 0 := by
    have h := congrArg (jacobiatorLinearThird (basisSection i) (basisSection j)) (section_expansion w)
    simp only [map_sum,map_smul] at h
    change jacobiator (basisSection i) (basisSection j) w =
      ∑ k : Fin 10, w k • jacobiator (basisSection i) (basisSection j) (basisSection k) at h
    rw [h]
    simp only [jacobiator_basis,smul_zero,Finset.sum_const_zero]
  have hi (i : Fin 10) : jacobiator (basisSection i) v w = 0 := by
    have h := congrArg (jacobiatorLinearSecond (basisSection i) w) (section_expansion v)
    simp only [map_sum,map_smul] at h
    change jacobiator (basisSection i) v w =
      ∑ j : Fin 10, v j • jacobiator (basisSection i) (basisSection j) w at h
    rw [h]
    simp only [hij,smul_zero,Finset.sum_const_zero]
  have h := congrArg (jacobiatorLinearFirst v w) (section_expansion u)
  simp only [map_sum,map_smul] at h
  change jacobiator u v w = ∑ i : Fin 10, u i • jacobiator (basisSection i) v w at h
  rw [h]
  simp only [hi,smul_zero,Finset.sum_const_zero]

theorem jacobi_identity (u v w : Section) :
    bracket u (bracket v w) = bracket (bracket u v) w+bracket v (bracket u w) := by
  apply sub_eq_zero.mp
  calc
    _ = jacobiator u v w := by unfold jacobiator; abel
    _ = 0 := jacobiator_zero u v w

theorem bracket_self (u : Section) : bracket u u = 0 := by
  have h2 : (2 : ℂ) • bracket u u = 0 := by
    rw [two_smul]
    exact add_eq_zero_iff_eq_neg.mpr (bracket_skew u u)
  exact (smul_eq_zero.mp h2).resolve_left (by norm_num)

theorem bracket_complex_smul_right (u v : Section) (a : ℂ) :
    bracket u (a • v) = a • bracket u v := by
  have hz : anchor u (algebraMap ℂ RecordPolynomial a) = 0 := (anchor u).map_algebraMap a
  have h := bracket_smul_right u v (algebraMap ℂ RecordPolynomial a)
  rw [hz,zero_smul,add_zero] at h
  simpa only [algebraMap_smul] using h

theorem bracket_complex_smul_left (u v : Section) (a : ℂ) :
    bracket (a • u) v = a • bracket u v := by
  have hz : anchor v (algebraMap ℂ RecordPolynomial a) = 0 := (anchor v).map_algebraMap a
  have h := bracket_smul_left u v (algebraMap ℂ RecordPolynomial a)
  rw [hz,zero_smul,sub_zero] at h
  simpa only [algebraMap_smul] using h

/-- All defining Lie-Rinehart laws on the original free R-module,with complex
Lie scalars and the SAME actual basis/coefficients/anchor. No law is an input. -/
def LieRinehartLaws : Prop :=
  (∀ u : Section, bracket u u = 0) ∧
  (∀ u v : Section, bracket v u = -bracket u v) ∧
  (∀ u v w : Section, bracket (u+v) w = bracket u w+bracket v w ∧
    bracket u (v+w) = bracket u v+bracket u w) ∧
  (∀ (a : ℂ) (u v : Section), bracket (a • u) v = a • bracket u v ∧
    bracket u (a • v) = a • bracket u v) ∧
  (∀ u v w : Section, bracket u (bracket v w) =
    bracket (bracket u v) w+bracket v (bracket u w)) ∧
  (∀ (f : RecordPolynomial) (u v : Section),
    bracket u (f • v) = f • bracket u v+(anchor u f) • v) ∧
  (∀ u v : Section, anchor (u+v) = anchor u+anchor v) ∧
  (∀ (f : RecordPolynomial) (u : Section), anchor (f • u) = f • anchor u) ∧
  (∀ (u v : Section) (P : RecordPolynomial),
    anchor (bracket u v) P = anchor u (anchor v P)-anchor v (anchor u P)) ∧
  (∀ i : Fin 10, anchor (basisSection i) = actualrho (tenBasis i)) ∧
  ∀ i j : Fin 10, bracket (basisSection i) (basisSection j) = fun k => actualCoefficient i j k

theorem original_free_polynomial_Lie_Rinehart : LieRinehartLaws :=
  ⟨bracket_self,bracket_skew,fun u v w => ⟨bracket_add_left u v w,bracket_add_right u v w⟩,
    fun a u v => ⟨bracket_complex_smul_left u v a,bracket_complex_smul_right u v a⟩,
    jacobi_identity,fun f u v => bracket_smul_right u v f,anchor_add,anchor_smul,
    anchor_bracket,anchor_basis,bracket_basis⟩

end ProjectiveTwistorEinsteinGerms.OriginalPolynomialSectionJacobi
