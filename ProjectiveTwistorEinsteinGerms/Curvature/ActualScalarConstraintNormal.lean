module

public import ProjectiveTwistorEinsteinGerms.Curvature.ActualConstraintNormalJet
public import ProjectiveTwistorEinsteinGerms.Curvature.GaussianSpatialEvolution

/-!
# The actual scalar A.1 constraint in independent normal-jet form

The scalar curvature is the inverse trace of the actual spatial Ricci tensor
of the same Gaussian spatial connection.  Q is the bilinear contraction of
the same Sigma plus the actual conformal Killing tensor of gamma-lowered X.
Only the pure spatial-y1 second phi derivative is removed from the RHS.
The independent X input also omits its pure normal second derivative.
This finite identity does not assert joint holomorphy or CK existence.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.ActualScalarConstraintNormal

open FixedTangent PlaneWaves CoordinateFields CKConstraintNormal
open GaussianCoordinateResidual GaussianCoordinateConnection ActualConstraintPrincipal ActualConstraintJets
open scoped BigOperators

abbrev FullScalarJet := Full2Finite → ℂ

def scalarJetEval2 (phi : Point → ℂ) (x : Point) (alpha : Full2Finite) : ℂ :=
  jetEval2 (fun y _ => phi y) x alpha 0

def scalarNormalSecond (phi : Point → ℂ) (x : Point) : ℂ :=
  spatialPartial 0 (spatialPartial 0 phi) x

def scalarPure (w : ℂ) : FullScalarJet := fun alpha => if alpha = normal2 then w else 0

def insertScalarNormal (w : ℂ) (J : ScalarJet) : FullScalarJet := fun alpha =>
  if h : alpha = normal2 then w else J ⟨alpha, nonNormal_of_ne_normal h⟩

def restrictScalarJet (J : FullScalarJet) : ScalarJet := fun alpha => J alpha.1

def zeroScalarNormal (J : ScalarJet) : FullScalarJet := insertScalarNormal 0 J

def scalarNonNormalJet (phi : Point → ℂ) (x : Point) : ScalarJet :=
  restrictScalarJet (scalarJetEval2 phi x)

def scalarValue (J : ScalarJet) : ℂ := zeroScalarNormal J zeroSlot

def spatialLaplacian (gamma : SpatialField) (phi : Point → ℂ) (x : Point) : ℂ :=
  ∑ a : SpatialIndex, ∑ b : SpatialIndex, (gamma x)⁻¹ a b *
    (spatialPartial a (spatialPartial b phi) x -
      ∑ l : SpatialIndex, connection3 gamma x a b l * spatialPartial l phi x)

def LaplacianJet (gamma : SpatialField) (x : Point) (J : FullScalarJet) : ℂ :=
  ∑ a : SpatialIndex, ∑ b : SpatialIndex, (gamma x)⁻¹ a b *
    (J (secondSlot a b) - ∑ l : SpatialIndex, connection3 gamma x a b l * J (firstSlot l))

def scalarTangential (gamma : SpatialField) (x : Point) (J : ScalarJet) : ℂ :=
  LaplacianJet gamma x (zeroScalarNormal J)

def spatialScalar (gamma : SpatialField) (x : Point) : ℂ :=
  ∑ i : SpatialIndex, ∑ j : SpatialIndex,
    (gamma x)⁻¹ i j * GaussianSpatialEvolution.spatialRic gamma x i j

def bilinearSquare (gamma : SpatialField) (x : Point) (T : SpatialMatrix) : ℂ :=
  ∑ i : SpatialIndex, ∑ j : SpatialIndex, ∑ k : SpatialIndex, ∑ l : SpatialIndex,
    (gamma x)⁻¹ i k * (gamma x)⁻¹ j l * T i j * T k l

def tensorJet (gamma : SpatialField) (Sigma : Point → SpatialMatrix) (x : Point)
    (JX : VectorJet) : SpatialMatrix := fun i j =>
  Sigma x i j + LJet gamma x (zeroNormal JX) i j

def QJet (gamma : SpatialField) (Sigma : Point → SpatialMatrix) (x : Point) (JX : VectorJet) : ℂ :=
  bilinearSquare gamma x (tensorJet gamma Sigma x JX)

def actualQ (gamma : SpatialField) (Sigma : Point → SpatialMatrix) (X : VectorField) (x : Point) : ℂ :=
  bilinearSquare gamma x (fun i j => Sigma x i j + conformalKilling gamma X x i j)

def scalarConstraint (gamma : SpatialField) (Sigma : Point → SpatialMatrix) (X : VectorField)
    (phi : Point → ℂ) (Lambda : ℂ) (x : Point) : ℂ :=
  spatialLaplacian gamma phi x - (1 / 8 : ℂ) * spatialScalar gamma x * phi x +
    (1 / 8 : ℂ) * actualQ gamma Sigma X x * (phi x ^ 7)⁻¹ +
      (1 / 4 : ℂ) * Lambda * phi x ^ 5

def scalarConstraintRhs (gamma : SpatialField) (Sigma : Point → SpatialMatrix) (Lambda : ℂ)
    (x : Point) (JX : VectorJet) (Jphi : ScalarJet) : ℂ :=
  scalarNormalRhs ((gamma x)⁻¹ 0 0) (spatialScalar gamma x) (QJet gamma Sigma x JX)
    Lambda (scalarValue Jphi) (scalarTangential gamma x Jphi)

theorem scalarJetEval2_zero (phi : Point → ℂ) (x : Point) : scalarJetEval2 phi x zeroSlot = phi x := rfl

theorem scalarJetEval2_first (phi : Point → ℂ) (x : Point) (a : SpatialIndex) :
    scalarJetEval2 phi x (firstSlot a) = spatialPartial a phi x :=
  jetEval2_first (fun y _ => phi y) x a 0

theorem scalarJetEval2_second (phi : Point → ℂ) (x : Point) (hphi : AnalyticAt ℂ phi x)
    (a b : SpatialIndex) :
    scalarJetEval2 phi x (secondSlot a b) = spatialPartial a (spatialPartial b phi) x :=
  jetEval2_second (fun y _ => phi y) x (fun _ => hphi) a b 0

theorem scalarJetEval2_normal (phi : Point → ℂ) (x : Point) (hphi : AnalyticAt ℂ phi x) :
    scalarJetEval2 phi x normal2 = scalarNormalSecond phi x :=
  scalarJetEval2_second phi x hphi 0 0

theorem insertScalarNormal_restrict (J : FullScalarJet) :
    insertScalarNormal (J normal2) (restrictScalarJet J) = J := by
  funext alpha
  by_cases h : alpha = normal2
  · subst alpha
    simp [insertScalarNormal]
  · simp [insertScalarNormal, restrictScalarJet, h]

theorem insertScalarNormal_eq_add (w : ℂ) (J : ScalarJet) :
    insertScalarNormal w J = scalarPure w + zeroScalarNormal J := by
  funext alpha
  by_cases h : alpha = normal2 <;> simp [insertScalarNormal, scalarPure, zeroScalarNormal, h]

theorem zeroScalarNormal_restrict_at (J : FullScalarJet) (alpha : Full2Finite) (h : alpha ≠ normal2) :
    zeroScalarNormal (restrictScalarJet J) alpha = J alpha := by
  simp [zeroScalarNormal, insertScalarNormal, restrictScalarJet, h]

theorem scalarValue_actual (phi : Point → ℂ) (x : Point) :
    scalarValue (scalarNonNormalJet phi x) = phi x := by
  have h : zeroSlot ≠ normal2 := by decide
  exact (zeroScalarNormal_restrict_at (scalarJetEval2 phi x) zeroSlot h).trans (scalarJetEval2_zero phi x)

theorem scalarValue_actual_ne_zero (phi : Point → ℂ) (x : Point) (hphi0 : phi x ≠ 0) :
    scalarValue (scalarNonNormalJet phi x) ≠ 0 := by
  rw [scalarValue_actual]
  exact hphi0

theorem scalarPure_first (w : ℂ) (a : SpatialIndex) : scalarPure w (firstSlot a) = 0 := by
  have h : firstSlot a ≠ normal2 := by fin_cases a <;> decide
  simp [scalarPure, h]

theorem scalarPure_second (w : ℂ) (a b : SpatialIndex) :
    scalarPure w (secondSlot a b) =
      (if a = 0 then 1 else 0) * (if b = 0 then 1 else 0) * w := by
  by_cases ha : a = 0 <;> by_cases hb : b = 0 <;>
    simp [scalarPure, secondSlot_eq_normal, ha, hb]

theorem spatialLaplacian_eq_jet (gamma : SpatialField) (phi : Point → ℂ) (x : Point)
    (hphi : AnalyticAt ℂ phi x) :
    spatialLaplacian gamma phi x = LaplacianJet gamma x (scalarJetEval2 phi x) := by
  unfold spatialLaplacian LaplacianJet
  simp_rw [scalarJetEval2_first, scalarJetEval2_second phi x hphi]

theorem LaplacianJet_add (gamma : SpatialField) (x : Point) (J K : FullScalarJet) :
    LaplacianJet gamma x (J + K) = LaplacianJet gamma x J + LaplacianJet gamma x K := by
  unfold LaplacianJet
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro b _
  simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  ring

theorem LaplacianJet_scalarPure (gamma : SpatialField) (x : Point) (w : ℂ) :
    LaplacianJet gamma x (scalarPure w) = (gamma x)⁻¹ 0 0 * w := by
  simp [LaplacianJet, scalarPure_first, scalarPure_second, mul_ite, ite_mul]

theorem LaplacianJet_insertNormal (gamma : SpatialField) (x : Point) (w : ℂ) (J : ScalarJet) :
    LaplacianJet gamma x (insertScalarNormal w J) =
      (gamma x)⁻¹ 0 0 * w + scalarTangential gamma x J := by
  simp only [insertScalarNormal_eq_add, LaplacianJet_add, LaplacianJet_scalarPure, scalarTangential]

theorem actual_scalarLaplacian_split (gamma : SpatialField) (phi : Point → ℂ) (x : Point)
    (hphi : AnalyticAt ℂ phi x) :
    spatialLaplacian gamma phi x = (gamma x)⁻¹ 0 0 * scalarNormalSecond phi x +
      scalarTangential gamma x (scalarNonNormalJet phi x) := by
  calc
    _ = LaplacianJet gamma x (scalarJetEval2 phi x) := spatialLaplacian_eq_jet gamma phi x hphi
    _ = LaplacianJet gamma x (insertScalarNormal (scalarJetEval2 phi x normal2)
        (restrictScalarJet (scalarJetEval2 phi x))) :=
      congrArg (LaplacianJet gamma x) (insertScalarNormal_restrict (scalarJetEval2 phi x)).symm
    _ = _ := by
      simpa only [scalarNonNormalJet, scalarJetEval2_normal phi x hphi] using
        LaplacianJet_insertNormal gamma x (scalarJetEval2 phi x normal2)
          (restrictScalarJet (scalarJetEval2 phi x))

theorem LJet_zeroNormal_restrict (gamma : SpatialField) (x : Point) (J : FullVectorJet)
    (i j : SpatialIndex) : LJet gamma x (zeroNormal (restrictJet J)) i j = LJet gamma x J i j := by
  have hzero : zeroNormal (restrictJet J) zeroSlot = J zeroSlot := by
    have h : zeroSlot ≠ normal2 := by decide
    simp [zeroNormal, insertNormal, restrictJet, h]
  have hfirst (a : SpatialIndex) : zeroNormal (restrictJet J) (firstSlot a) = J (firstSlot a) := by
    have h : firstSlot a ≠ normal2 := by fin_cases a <;> decide
    simp [zeroNormal, insertNormal, restrictJet, h]
  simp only [LJet, hzero, hfirst]

theorem conformalKilling_eq_nonNormal_LJet (gamma : SpatialField) (X : VectorField) (x : Point)
    (hgamma : ∀ i j, AnalyticAt ℂ (fun y => gamma y i j) x)
    (hX : ∀ k, AnalyticAt ℂ (fun y => X y k) x) (i j : SpatialIndex) :
    conformalKilling gamma X x i j = LJet gamma x (zeroNormal (nonNormalJet X x)) i j := by
  calc
    _ = LJet gamma x (jetEval2 X x) i j := conformalKilling_eq_LJet gamma X x hgamma hX i j
    _ = _ := (LJet_zeroNormal_restrict gamma x (jetEval2 X x) i j).symm

theorem tensorJet_eq_actual (gamma : SpatialField) (Sigma : Point → SpatialMatrix)
    (X : VectorField) (x : Point)
    (hgamma : ∀ i j, AnalyticAt ℂ (fun y => gamma y i j) x)
    (hX : ∀ k, AnalyticAt ℂ (fun y => X y k) x) :
    tensorJet gamma Sigma x (nonNormalJet X x) =
      (fun i j => Sigma x i j + conformalKilling gamma X x i j) := by
  funext i j
  exact congrArg (fun z : ℂ => Sigma x i j + z)
    (conformalKilling_eq_nonNormal_LJet gamma X x hgamma hX i j).symm

theorem QJet_eq_actualQ (gamma : SpatialField) (Sigma : Point → SpatialMatrix)
    (X : VectorField) (x : Point)
    (hgamma : ∀ i j, AnalyticAt ℂ (fun y => gamma y i j) x)
    (hX : ∀ k, AnalyticAt ℂ (fun y => X y k) x) :
    QJet gamma Sigma x (nonNormalJet X x) = actualQ gamma Sigma X x := by
  unfold QJet actualQ
  rw [tensorJet_eq_actual gamma Sigma X x hgamma hX]

theorem scalarConstraint_eq_potential (gamma : SpatialField) (Sigma : Point → SpatialMatrix)
    (X : VectorField) (phi : Point → ℂ) (Lambda : ℂ) (x : Point) :
    scalarConstraint gamma Sigma X phi Lambda x = spatialLaplacian gamma phi x +
      scalarPotential (spatialScalar gamma x) (actualQ gamma Sigma X x) Lambda (phi x) := by
  unfold scalarConstraint scalarPotential
  ring

theorem actual_scalar_constraint_iff_normal_rhs (gamma : SpatialField) (Sigma : Point → SpatialMatrix)
    (X : VectorField) (phi : Point → ℂ) (Lambda : ℂ) (x : Point)
    (_hsym : ∀ y i j, gamma y i j = gamma y j i)
    (hgamma : ∀ i j, AnalyticAt ℂ (fun y => gamma y i j) x) (_hdet : (gamma x).det ≠ 0)
    (h0 : (gamma x)⁻¹ 0 0 ≠ 0) (hX : ∀ k, AnalyticAt ℂ (fun y => X y k) x)
    (hphi : AnalyticAt ℂ phi x) (_hphi0 : phi x ≠ 0)
    (_hSigma : ∀ i j, AnalyticAt ℂ (fun y => Sigma y i j) x) :
    scalarConstraint gamma Sigma X phi Lambda x = 0 ↔
      scalarNormalSecond phi x = scalarConstraintRhs gamma Sigma Lambda x
        (nonNormalJet X x) (scalarNonNormalJet phi x) := by
  rw [scalarConstraint_eq_potential, actual_scalarLaplacian_split gamma phi x hphi]
  unfold scalarConstraintRhs
  rw [scalarValue_actual, QJet_eq_actualQ gamma Sigma X x hgamma hX]
  exact scalar_constraint_normal_form ((gamma x)⁻¹ 0 0) (spatialScalar gamma x)
    (actualQ gamma Sigma X x) Lambda (phi x)
    (scalarTangential gamma x (scalarNonNormalJet phi x)) (scalarNormalSecond phi x) h0

end ProjectiveTwistorEinsteinGerms.ActualScalarConstraintNormal
