module

public import ProjectiveTwistorEinsteinGerms.Curvature.ActualConstraintJetOperator

/-!
# The actual vector constraint's pure normal two-jet block

The independent jet has the canonical multiindex slots of total degree at
most two.  Only the pure spatial-y1 second derivative is removed from the
right hand side.  Gaussian time, mixed derivatives, both negative connection
insertions and the same actual metric and inverse remain unchanged.
The quadratic test identifies the block only after the general actual
operator representation.  No analytic Cauchy existence is asserted.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.ActualConstraintJets

open FixedTangent PlaneWaves CoordinateFields CKConstraintNormal
open GaussianCoordinateResidual GaussianCoordinateConnection ActualConstraintPrincipal
open scoped BigOperators

theorem nonNormal_of_ne_normal {alpha : Full2Finite} (h : alpha ≠ normal2) :
    (alpha.1 0 : ℕ) < 2 := by
  by_contra hn
  have hs := alpha.2
  simp only [Fin.sum_univ_three] at hs
  have h0 : (alpha.1 0 : ℕ) = 2 := by omega
  have h1 : (alpha.1 1 : ℕ) = 0 := by omega
  have h2 : (alpha.1 2 : ℕ) = 0 := by omega
  apply h
  apply Subtype.ext
  funext i
  apply Fin.ext
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

theorem nonNormal_ne_normal (alpha : NonNormal2) : alpha.1 ≠ normal2 := by
  intro h
  have hlt := alpha.2
  rw [h] at hlt
  exact (by decide : ¬ ((normal2.1 0 : ℕ) < 2)) hlt

def normalPure (w : SpatialVector) : FullVectorJet := fun alpha =>
  if alpha = normal2 then w else 0

def insertNormal (w : SpatialVector) (J : VectorJet) : FullVectorJet := fun alpha =>
  if h : alpha = normal2 then w else J ⟨alpha, nonNormal_of_ne_normal h⟩

def restrictJet (J : FullVectorJet) : VectorJet := fun alpha => J alpha.1

def zeroNormal (J : VectorJet) : FullVectorJet := insertNormal 0 J

def Remainder (gamma : SpatialField) (x : Point) (J : VectorJet) : SpatialVector :=
  OpJet gamma x (zeroNormal J)

def normalSecond (X : VectorField) (x : Point) : SpatialVector := fun k =>
  spatialPartial 0 (spatialPartial 0 (fun y => X y k)) x

def nonNormalJet (X : VectorField) (x : Point) : VectorJet := restrictJet (jetEval2 X x)

def vectorNormalJetRhs (gamma : SpatialField) (x : Point) (J : VectorJet)
    (f : SpatialVector) : SpatialVector :=
  (vectorNormalInverse ((gamma x)⁻¹)).mulVec (f - Remainder gamma x J)

def raisedDivTensor (gamma : SpatialField) (T : Point → SpatialMatrix) (x : Point) : SpatialVector :=
  fun i => ∑ a, ∑ b, ∑ c, (gamma x)⁻¹ i a * (gamma x)⁻¹ b c * covariantTwo gamma T x b c a

def vectorConstraintRhs (gamma : SpatialField) (Sigma : Point → SpatialMatrix) (x : Point)
    (J : VectorJet) : SpatialVector :=
  vectorNormalJetRhs gamma x J (-raisedDivTensor gamma Sigma x)

theorem insertNormal_normal (w : SpatialVector) (J : VectorJet) :
    insertNormal w J normal2 = w := by
  simp [insertNormal]

theorem insertNormal_nonNormal (w : SpatialVector) (J : VectorJet) (alpha : NonNormal2) :
    insertNormal w J alpha.1 = J alpha := by
  simp [insertNormal, nonNormal_ne_normal alpha]

theorem insertNormal_restrict (J : FullVectorJet) : insertNormal (J normal2) (restrictJet J) = J := by
  funext alpha k
  by_cases h : alpha = normal2
  · subst alpha
    simp [insertNormal]
  · simp [insertNormal, restrictJet, h]

theorem insertNormal_eq_add (w : SpatialVector) (J : VectorJet) :
    insertNormal w J = normalPure w + zeroNormal J := by
  funext alpha k
  by_cases h : alpha = normal2 <;> simp [insertNormal, normalPure, zeroNormal, h]

theorem secondSlot_eq_normal (a b : SpatialIndex) :
    secondSlot a b = normal2 ↔ a = 0 ∧ b = 0 := by
  fin_cases a <;> fin_cases b <;> decide

theorem normalPure_zero (w : SpatialVector) : normalPure w zeroSlot = 0 := by
  have h : zeroSlot ≠ normal2 := by decide
  simp [normalPure, h]

theorem normalPure_first (w : SpatialVector) (a : SpatialIndex) : normalPure w (firstSlot a) = 0 := by
  have h : firstSlot a ≠ normal2 := by fin_cases a <;> decide
  simp [normalPure, h]

theorem normalPure_second (w : SpatialVector) (a b k : SpatialIndex) :
    normalPure w (secondSlot a b) k =
      (if a = 0 then 1 else 0) * (if b = 0 then 1 else 0) * w k := by
  by_cases ha : a = 0 <;> by_cases hb : b = 0 <;>
    simp [normalPure, secondSlot_eq_normal, ha, hb]

theorem LJet_add (gamma : SpatialField) (x : Point) (J K : FullVectorJet) (i j : SpatialIndex) :
    LJet gamma x (J + K) i j = LJet gamma x J i j + LJet gamma x K i j := by
  simp only [LJet, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  ring

theorem partialLJet_add (gamma : SpatialField) (x : Point) (J K : FullVectorJet)
    (b i j : SpatialIndex) :
    partialLJet gamma x (J + K) b i j = partialLJet gamma x J b i j + partialLJet gamma x K b i j := by
  simp only [partialLJet, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  ring

theorem OpJet_add (gamma : SpatialField) (x : Point) (J K : FullVectorJet) :
    OpJet gamma x (J + K) = OpJet gamma x J + OpJet gamma x K := by
  funext i
  change OpJet gamma x (J + K) i = OpJet gamma x J i + OpJet gamma x K i
  unfold OpJet
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro b _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro c _
  simp only [partialLJet_add, LJet_add, mul_add, Finset.sum_add_distrib]
  ring

theorem OpJet_normalPure (gamma : SpatialField) (x : Point) (w : SpatialVector)
    (hsym : ∀ y i j, gamma y i j = gamma y j i)
    (hgamma : ∀ i j, AnalyticAt ℂ (fun y => gamma y i j) x) (hdet : (gamma x).det ≠ 0) :
    OpJet gamma x (normalPure w) = (vectorNormal ((gamma x)⁻¹)).mulVec w := by
  have hq := analyticAt_normalQuadratic x w x
  calc
    _ = OpJet gamma x (jetEval2 (normalQuadratic x w) x) := by
      funext i
      unfold OpJet partialLJet LJet
      simp only [normalPure_zero, normalPure_first, normalPure_second,
        jetEval2_zero, jetEval2_first, jetEval2_second (normalQuadratic x w) x hq,
        normalQuadratic_zero, normalQuadratic_first_zero, normalQuadratic_second, Pi.zero_apply]
    _ = raisedDivL gamma (normalQuadratic x w) x :=
      (raisedDivL_eq_OpJet gamma (normalQuadratic x w) x hsym hgamma hdet hq).symm
    _ = _ := actual_vector_constraint_normal gamma x w hgamma hdet hsym

theorem OpJet_insertNormal (gamma : SpatialField) (x : Point) (w : SpatialVector) (J : VectorJet)
    (hsym : ∀ y i j, gamma y i j = gamma y j i)
    (hgamma : ∀ i j, AnalyticAt ℂ (fun y => gamma y i j) x) (hdet : (gamma x).det ≠ 0) :
    OpJet gamma x (insertNormal w J) =
      (vectorNormal ((gamma x)⁻¹)).mulVec w + Remainder gamma x J := by
  simp only [insertNormal_eq_add, OpJet_add, OpJet_normalPure gamma x w hsym hgamma hdet, Remainder]

theorem jetEval2_normalSecond (X : VectorField) (x : Point)
    (hX : ∀ k, AnalyticAt ℂ (fun y => X y k) x) :
    jetEval2 X x normal2 = normalSecond X x := by
  funext k
  exact jetEval2_second X x hX 0 0 k

theorem actual_raisedDivL_split (gamma : SpatialField) (X : VectorField) (x : Point)
    (hsym : ∀ y i j, gamma y i j = gamma y j i)
    (hgamma : ∀ i j, AnalyticAt ℂ (fun y => gamma y i j) x) (hdet : (gamma x).det ≠ 0)
    (hX : ∀ k, AnalyticAt ℂ (fun y => X y k) x) :
    raisedDivL gamma X x =
      (vectorNormal ((gamma x)⁻¹)).mulVec (normalSecond X x) +
        Remainder gamma x (nonNormalJet X x) := by
  calc
    _ = OpJet gamma x (jetEval2 X x) := raisedDivL_eq_OpJet gamma X x hsym hgamma hdet hX
    _ = OpJet gamma x (insertNormal (jetEval2 X x normal2) (restrictJet (jetEval2 X x))) :=
      congrArg (OpJet gamma x) (insertNormal_restrict (jetEval2 X x)).symm
    _ = _ := by
      simpa only [nonNormalJet, jetEval2_normalSecond X x hX] using
        OpJet_insertNormal gamma x (jetEval2 X x normal2) (restrictJet (jetEval2 X x)) hsym hgamma hdet

theorem vectorNormal_equation_iff (G : SpatialMatrix) (h0 : G 0 0 ≠ 0)
    (w r f : SpatialVector) :
    (vectorNormal G).mulVec w + r = f ↔
      w = (vectorNormalInverse G).mulVec (f - r) := by
  constructor
  · intro h
    have hp : (vectorNormal G).mulVec w = f - r := eq_sub_iff_add_eq.mpr h
    calc
      w = (vectorNormalInverse G).mulVec ((vectorNormal G).mulVec w) := by
        rw [Matrix.mulVec_mulVec, inverse_mul_vectorNormal G h0, Matrix.one_mulVec]
      _ = _ := by rw [hp]
  · intro h
    rw [h, Matrix.mulVec_mulVec, vectorNormal_mul_inverse G h0, Matrix.one_mulVec]
    exact sub_add_cancel f r

theorem actual_vector_normal_form (gamma : SpatialField) (X : VectorField) (x : Point)
    (hsym : ∀ y i j, gamma y i j = gamma y j i)
    (hgamma : ∀ i j, AnalyticAt ℂ (fun y => gamma y i j) x) (hdet : (gamma x).det ≠ 0)
    (h0 : (gamma x)⁻¹ 0 0 ≠ 0) (hX : ∀ k, AnalyticAt ℂ (fun y => X y k) x)
    (f : SpatialVector) :
    raisedDivL gamma X x = f ↔
      normalSecond X x = vectorNormalJetRhs gamma x (nonNormalJet X x) f := by
  rw [actual_raisedDivL_split gamma X x hsym hgamma hdet hX]
  exact vectorNormal_equation_iff ((gamma x)⁻¹) h0 _ _ f

theorem actual_vector_constraint_iff_normal_rhs (gamma : SpatialField) (Sigma : Point → SpatialMatrix)
    (X : VectorField) (x : Point) (hsym : ∀ y i j, gamma y i j = gamma y j i)
    (hgamma : ∀ i j, AnalyticAt ℂ (fun y => gamma y i j) x) (hdet : (gamma x).det ≠ 0)
    (h0 : (gamma x)⁻¹ 0 0 ≠ 0) (hX : ∀ k, AnalyticAt ℂ (fun y => X y k) x)
    (_hSigma : ∀ i j, AnalyticAt ℂ (fun y => Sigma y i j) x) :
    raisedDivL gamma X x = -raisedDivTensor gamma Sigma x ↔
      normalSecond X x = vectorConstraintRhs gamma Sigma x (nonNormalJet X x) :=
  actual_vector_normal_form gamma X x hsym hgamma hdet h0 hX (-raisedDivTensor gamma Sigma x)

end ProjectiveTwistorEinsteinGerms.ActualConstraintJets
