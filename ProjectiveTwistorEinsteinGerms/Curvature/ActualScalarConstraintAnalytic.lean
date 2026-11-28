module

public import ProjectiveTwistorEinsteinGerms.Curvature.ActualScalarConstraintNormal
public import ProjectiveTwistorEinsteinGerms.Curvature.ActualConstraintNormalAnalytic
public import Mathlib.Analysis.Normed.Operator.LinearIsometry
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Convex.PathConnected
public import ProjectiveTwistorEinsteinGerms.Analysis.CKScalarMajorant
public import Mathlib.Tactic.FinCases

/-!
# Joint holomorphy of the actual scalar constraint's independent-jet RHS

Spatial Ricci, its inverse trace, the scalar Laplacian and Q are the actual
expressions of the same gamma, inverse, spatial LC and Sigma fields.  The
independent vector and scalar jets have only NonNormal2 slots; Lambda is an
undifferentiated complex coordinate.  The phi0 and G00 unit conditions are
retained.  No analytic coefficient witness or CK existence is assumed.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.ActualScalarConstraintNormal

open FixedTangent PlaneWaves CoordinateFields CKConstraintNormal
open GaussianCoordinateResidual GaussianCoordinateConnection ActualConstraintPrincipal ActualConstraintJets
open scoped BigOperators Topology
open Filter

abbrev ScalarRhsJoint (P : Type*) := (CoefficientBase P × ℂ) × (VectorJet × ScalarJet)

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℂ P]

def scalarBaseCLM : ScalarRhsJoint P →L[ℂ] CoefficientBase P :=
  (ContinuousLinearMap.fst ℂ (CoefficientBase P) ℂ).comp
    (ContinuousLinearMap.fst ℂ (CoefficientBase P × ℂ) (VectorJet × ScalarJet))

def scalarLambdaCLM : ScalarRhsJoint P →L[ℂ] ℂ :=
  (ContinuousLinearMap.snd ℂ (CoefficientBase P) ℂ).comp
    (ContinuousLinearMap.fst ℂ (CoefficientBase P × ℂ) (VectorJet × ScalarJet))

def scalarVectorJetCLM : ScalarRhsJoint P →L[ℂ] VectorJet :=
  (ContinuousLinearMap.fst ℂ VectorJet ScalarJet).comp
    (ContinuousLinearMap.snd ℂ (CoefficientBase P × ℂ) (VectorJet × ScalarJet))

def scalarPhiJetCLM : ScalarRhsJoint P →L[ℂ] ScalarJet :=
  (ContinuousLinearMap.snd ℂ VectorJet ScalarJet).comp
    (ContinuousLinearMap.snd ℂ (CoefficientBase P × ℂ) (VectorJet × ScalarJet))

def scalarVectorJointCLM : ScalarRhsJoint P →L[ℂ] NormalRhsJoint P :=
  (scalarBaseCLM (P := P)).prod (scalarVectorJetCLM (P := P))

theorem analyticAt_joint_spatialConnection (gamma : P → SpatialField) {u : CoefficientBase P}
    (hgamma : ∀ i j, AnalyticAt ℂ (fun v : CoefficientBase P => gamma v.1 v.2 i j) u)
    (hdet : (gamma u.1 u.2).det ≠ 0) (i j k : SpatialIndex) :
    AnalyticAt ℂ (fun v : CoefficientBase P =>
      GaussianSpatialEvolution.spatialConnection (gamma v.1) v.2 i j k) u :=
  analyticAt_joint_connection3 gamma hgamma hdet i j k

theorem analyticAt_joint_spatialRaisedCurvature (gamma : P → SpatialField) {u : CoefficientBase P}
    (hgamma : ∀ i j, AnalyticAt ℂ (fun v : CoefficientBase P => gamma v.1 v.2 i j) u)
    (hdet : (gamma u.1 u.2).det ≠ 0) (a b c d : SpatialIndex) :
    AnalyticAt ℂ (fun v : CoefficientBase P =>
      GaussianSpatialEvolution.spatialRaisedCurvature (gamma v.1) v.2 a b c d) u := by
  unfold GaussianSpatialEvolution.spatialRaisedCurvature
  apply ((analyticAt_joint_spatialPartial
    (analyticAt_joint_spatialConnection gamma hgamma hdet b c d) a).fun_sub
      (analyticAt_joint_spatialPartial
        (analyticAt_joint_spatialConnection gamma hgamma hdet a c d) b)).fun_add
  apply Finset.analyticAt_fun_sum
  intro n _
  exact ((analyticAt_joint_spatialConnection gamma hgamma hdet a n d).fun_mul
    (analyticAt_joint_spatialConnection gamma hgamma hdet b c n)).fun_sub
      ((analyticAt_joint_spatialConnection gamma hgamma hdet b n d).fun_mul
        (analyticAt_joint_spatialConnection gamma hgamma hdet a c n))

theorem analyticAt_joint_spatialRic (gamma : P → SpatialField) {u : CoefficientBase P}
    (hgamma : ∀ i j, AnalyticAt ℂ (fun v : CoefficientBase P => gamma v.1 v.2 i j) u)
    (hdet : (gamma u.1 u.2).det ≠ 0) (i j : SpatialIndex) :
    AnalyticAt ℂ (fun v : CoefficientBase P => GaussianSpatialEvolution.spatialRic (gamma v.1) v.2 i j) u := by
  unfold GaussianSpatialEvolution.spatialRic
  apply Finset.analyticAt_fun_sum
  intro a _
  exact analyticAt_joint_spatialRaisedCurvature gamma hgamma hdet a i j a

theorem analyticAt_joint_spatialScalar (gamma : P → SpatialField) {u : CoefficientBase P}
    (hgamma : ∀ i j, AnalyticAt ℂ (fun v : CoefficientBase P => gamma v.1 v.2 i j) u)
    (hdet : (gamma u.1 u.2).det ≠ 0) :
    AnalyticAt ℂ (fun v : CoefficientBase P => spatialScalar (gamma v.1) v.2) u := by
  unfold spatialScalar
  apply Finset.analyticAt_fun_sum
  intro i _
  apply Finset.analyticAt_fun_sum
  intro j _
  exact (analyticAt_joint_inverse gamma hgamma hdet i j).fun_mul
    (analyticAt_joint_spatialRic gamma hgamma hdet i j)

theorem analyticAt_joint_spatialLaplacian (gamma : P → SpatialField) (phi : P → Point → ℂ)
    {u : CoefficientBase P}
    (hgamma : ∀ i j, AnalyticAt ℂ (fun v : CoefficientBase P => gamma v.1 v.2 i j) u)
    (hdet : (gamma u.1 u.2).det ≠ 0)
    (hphi : AnalyticAt ℂ (fun v : CoefficientBase P => phi v.1 v.2) u) :
    AnalyticAt ℂ (fun v : CoefficientBase P => spatialLaplacian (gamma v.1) (phi v.1) v.2) u := by
  unfold spatialLaplacian
  apply Finset.analyticAt_fun_sum
  intro a _
  apply Finset.analyticAt_fun_sum
  intro b _
  apply (analyticAt_joint_inverse gamma hgamma hdet a b).fun_mul
  refine (analyticAt_joint_spatialPartial (analyticAt_joint_spatialPartial hphi b) a).fun_sub ?_
  apply Finset.analyticAt_fun_sum
  intro l _
  exact (analyticAt_joint_connection3 gamma hgamma hdet a b l).fun_mul
    (analyticAt_joint_spatialPartial hphi l)

theorem analyticAt_zeroScalarNormal_component (alpha : Full2Finite) (J : ScalarJet) :
    AnalyticAt ℂ (fun K : ScalarJet => zeroScalarNormal K alpha) J := by
  by_cases h : alpha = normal2
  · simpa only [zeroScalarNormal, insertScalarNormal, dite_eq_left h] using
      (analyticAt_const : AnalyticAt ℂ (fun _ : ScalarJet => (0 : ℂ)) J)
  · simpa only [zeroScalarNormal, insertScalarNormal, dite_eq_right h] using!
      ((ContinuousLinearMap.proj (⟨alpha, nonNormal_of_ne_normal h⟩ : NonNormal2) :
        ScalarJet →L[ℂ] ℂ).analyticAt J)

theorem analyticAt_joint_zeroScalarNormal_component (alpha : Full2Finite) (u : ScalarRhsJoint P) :
    AnalyticAt ℂ (fun v : ScalarRhsJoint P => zeroScalarNormal v.2.2 alpha) u :=
  (analyticAt_zeroScalarNormal_component alpha u.2.2).comp
    (f := scalarPhiJetCLM (P := P)) (scalarPhiJetCLM.analyticAt u)

theorem analyticAt_joint_scalarValue (u : ScalarRhsJoint P) :
    AnalyticAt ℂ (fun v : ScalarRhsJoint P => scalarValue v.2.2) u :=
  analyticAt_joint_zeroScalarNormal_component zeroSlot u

theorem analyticAt_joint_scalarTangential (gamma : P → SpatialField) {u : ScalarRhsJoint P}
    (hgamma : ∀ i j, AnalyticAt ℂ (fun v : CoefficientBase P => gamma v.1 v.2 i j) u.1.1)
    (hdet : (gamma u.1.1.1 u.1.1.2).det ≠ 0) :
    AnalyticAt ℂ (fun v : ScalarRhsJoint P => scalarTangential (gamma v.1.1.1) v.1.1.2 v.2.2) u := by
  unfold scalarTangential LaplacianJet
  apply Finset.analyticAt_fun_sum
  intro a _
  apply Finset.analyticAt_fun_sum
  intro b _
  apply ((analyticAt_joint_inverse gamma hgamma hdet a b).comp
    (f := scalarBaseCLM (P := P)) (scalarBaseCLM.analyticAt u)).fun_mul
  refine (analyticAt_joint_zeroScalarNormal_component (secondSlot a b) u).fun_sub ?_
  apply Finset.analyticAt_fun_sum
  intro l _
  exact ((analyticAt_joint_connection3 gamma hgamma hdet a b l).comp
    (f := scalarBaseCLM (P := P)) (scalarBaseCLM.analyticAt u)).fun_mul
      (analyticAt_joint_zeroScalarNormal_component (firstSlot l) u)

theorem analyticAt_joint_tensorJet (gamma : P → SpatialField) (Sigma : P → Point → SpatialMatrix)
    {u : ScalarRhsJoint P}
    (hgamma : ∀ i j, AnalyticAt ℂ (fun v : CoefficientBase P => gamma v.1 v.2 i j) u.1.1)
    (hdet : (gamma u.1.1.1 u.1.1.2).det ≠ 0)
    (hSigma : ∀ i j, AnalyticAt ℂ (fun v : CoefficientBase P => Sigma v.1 v.2 i j) u.1.1)
    (i j : SpatialIndex) :
    AnalyticAt ℂ (fun v : ScalarRhsJoint P =>
      tensorJet (gamma v.1.1.1) (Sigma v.1.1.1) v.1.1.2 v.2.1 i j) u := by
  exact ((hSigma i j).comp (f := scalarBaseCLM (P := P)) (scalarBaseCLM.analyticAt u)).fun_add
    ((analyticAt_joint_LJet gamma (u := scalarVectorJointCLM u) hgamma hdet i j).comp
      (f := scalarVectorJointCLM (P := P)) (scalarVectorJointCLM.analyticAt u))

theorem analyticAt_joint_QJet (gamma : P → SpatialField) (Sigma : P → Point → SpatialMatrix)
    {u : ScalarRhsJoint P}
    (hgamma : ∀ i j, AnalyticAt ℂ (fun v : CoefficientBase P => gamma v.1 v.2 i j) u.1.1)
    (hdet : (gamma u.1.1.1 u.1.1.2).det ≠ 0)
    (hSigma : ∀ i j, AnalyticAt ℂ (fun v : CoefficientBase P => Sigma v.1 v.2 i j) u.1.1) :
    AnalyticAt ℂ (fun v : ScalarRhsJoint P =>
      QJet (gamma v.1.1.1) (Sigma v.1.1.1) v.1.1.2 v.2.1) u := by
  unfold QJet bilinearSquare
  apply Finset.analyticAt_fun_sum
  intro i _
  apply Finset.analyticAt_fun_sum
  intro j _
  apply Finset.analyticAt_fun_sum
  intro k _
  apply Finset.analyticAt_fun_sum
  intro l _
  exact ((((analyticAt_joint_inverse gamma hgamma hdet i k).comp
    (f := scalarBaseCLM (P := P)) (scalarBaseCLM.analyticAt u)).fun_mul
      ((analyticAt_joint_inverse gamma hgamma hdet j l).comp
        (f := scalarBaseCLM (P := P)) (scalarBaseCLM.analyticAt u))).fun_mul
          (analyticAt_joint_tensorJet gamma Sigma hgamma hdet hSigma i j)).fun_mul
            (analyticAt_joint_tensorJet gamma Sigma hgamma hdet hSigma k l)

theorem analyticAt_joint_scalarConstraintRhs (gamma : P → SpatialField)
    (Sigma : P → Point → SpatialMatrix) {u : ScalarRhsJoint P}
    (_hsym : ∀ p y i j, gamma p y i j = gamma p y j i)
    (hgamma : ∀ i j, AnalyticAt ℂ (fun v : CoefficientBase P => gamma v.1 v.2 i j) u.1.1)
    (hdet : (gamma u.1.1.1 u.1.1.2).det ≠ 0)
    (h0 : (gamma u.1.1.1 u.1.1.2)⁻¹ 0 0 ≠ 0)
    (hSigma : ∀ i j, AnalyticAt ℂ (fun v : CoefficientBase P => Sigma v.1 v.2 i j) u.1.1)
    (hphi0 : scalarValue u.2.2 ≠ 0) :
    AnalyticAt ℂ (fun v : ScalarRhsJoint P =>
      scalarConstraintRhs (gamma v.1.1.1) (Sigma v.1.1.1) v.1.2 v.1.1.2 v.2.1 v.2.2) u := by
  exact analyticAt_scalarNormalRhs
    ((analyticAt_joint_inverse gamma hgamma hdet 0 0).comp
      (f := scalarBaseCLM (P := P)) (scalarBaseCLM.analyticAt u))
    ((analyticAt_joint_spatialScalar gamma hgamma hdet).comp
      (f := scalarBaseCLM (P := P)) (scalarBaseCLM.analyticAt u))
    (analyticAt_joint_QJet gamma Sigma hgamma hdet hSigma)
    (scalarLambdaCLM.analyticAt u) (analyticAt_joint_scalarValue u)
    (analyticAt_joint_scalarTangential gamma hgamma hdet) h0 hphi0

theorem eventually_scalar_rhs_units (gamma : P → SpatialField) {u : ScalarRhsJoint P}
    (hgamma : ∀ i j, AnalyticAt ℂ (fun v : CoefficientBase P => gamma v.1 v.2 i j) u.1.1)
    (hdet : (gamma u.1.1.1 u.1.1.2).det ≠ 0)
    (h0 : (gamma u.1.1.1 u.1.1.2)⁻¹ 0 0 ≠ 0) (hphi0 : scalarValue u.2.2 ≠ 0) :
    ∀ᶠ v in 𝓝 u, (gamma v.1.1.1 v.1.1.2).det ≠ 0 ∧
      (gamma v.1.1.1 v.1.1.2)⁻¹ 0 0 ≠ 0 ∧ scalarValue v.2.2 ≠ 0 := by
  have hb := eventually_joint_normal_units gamma hgamma hdet h0
  have ht : Tendsto (fun v : ScalarRhsJoint P => v.1.1) (𝓝 u) (𝓝 u.1.1) :=
    (scalarBaseCLM.analyticAt u).continuousAt.tendsto
  have hphi := (analyticAt_joint_scalarValue u).continuousAt.eventually_ne hphi0
  exact ((ht.eventually hb).and hphi).mono (fun _ hv => ⟨hv.1.1, hv.1.2, hv.2⟩)

end ProjectiveTwistorEinsteinGerms.ActualScalarConstraintNormal


namespace ProjectiveTwistorEinsteinGerms.ActualConstraintFirstOrderSystem

open FixedTangent PlaneWaves CoordinateFields CKConstraintNormal
open GaussianCoordinateResidual GaussianCoordinateConnection ActualConstraintPrincipal
open ActualConstraintJets ActualScalarConstraintNormal OrderedWaveJets
open scoped BigOperators Topology

abbrev Component := Sum SpatialIndex Unit
abbrev StateRow := Option SpatialIndex
abbrev State := StateRow → Component → ℂ
abbrev TangentDerivatives := Fin 2 → State
abbrev Payload := State × TangentDerivatives
abbrev Joint (P : Type*) := (CoefficientBase P × ℂ) × Payload

theorem state_component_count : Fintype.card (StateRow × Component) = 16 := by decide
theorem tangent_direction_count : Fintype.card (Fin 2) = 2 := by decide

def stateCoordinate (r : StateRow) (c : Component) : Payload →L[ℂ] ℂ :=
  (ContinuousLinearMap.proj c : (Component → ℂ) →L[ℂ] ℂ).comp
    ((ContinuousLinearMap.proj r : State →L[ℂ] (Component → ℂ)).comp
      (ContinuousLinearMap.fst ℂ State TangentDerivatives))

def tangentCoordinate (i : Fin 2) (r : StateRow) (c : Component) :
    Payload →L[ℂ] ℂ :=
  (ContinuousLinearMap.proj c : (Component → ℂ) →L[ℂ] ℂ).comp
    ((ContinuousLinearMap.proj r : State →L[ℂ] (Component → ℂ)).comp
      ((ContinuousLinearMap.proj i : TangentDerivatives →L[ℂ] State).comp
        (ContinuousLinearMap.snd ℂ State TangentDerivatives)))

def secondCoordinate (a b : SpatialIndex) (c : Component) : Payload →L[ℂ] ℂ :=
  Fin.cases
    (Fin.cases 0 (fun j : Fin 2 => tangentCoordinate j (some 0) c) b)
    (fun i : Fin 2 => tangentCoordinate i (some b) c) a

def jetCoordinate (alpha : Full2Finite) (c : Component) : Payload →L[ℂ] ℂ :=
  match derivativeWord alpha with
  | [] => stateCoordinate none c
  | [a] => stateCoordinate (some a) c
  | [a, b] => secondCoordinate a b c
  | _ => 0

def fullVectorJetCLM : Payload →L[ℂ] FullVectorJet :=
  ContinuousLinearMap.pi (fun alpha => ContinuousLinearMap.pi
    (fun k => jetCoordinate alpha (.inl k)))

def fullPhiJetCLM : Payload →L[ℂ] FullScalarJet :=
  ContinuousLinearMap.pi (fun alpha => jetCoordinate alpha (.inr ()))

def vectorJet (Z : Payload) : VectorJet := restrictJet (fullVectorJetCLM Z)
def phiJet (Z : Payload) : ScalarJet := restrictScalarJet (fullPhiJetCLM Z)

private theorem fullVector_zero (Z : Payload) (k : SpatialIndex) :
    fullVectorJetCLM Z zeroSlot k = Z.1 none (.inl k) := by
  simp [fullVectorJetCLM, jetCoordinate, derivativeWord_zero, stateCoordinate]

private theorem fullVector_first (Z : Payload) (a k : SpatialIndex) :
    fullVectorJetCLM Z (firstSlot a) k = Z.1 (some a) (.inl k) := by
  simp [fullVectorJetCLM, jetCoordinate, derivativeWord_first, stateCoordinate]

private theorem fullVector_normal (Z : Payload) : fullVectorJetCLM Z normal2 = 0 := by
  funext k
  simp [fullVectorJetCLM, jetCoordinate, normal2, derivativeWord_second, secondCoordinate]

private theorem fullPhi_zero (Z : Payload) :
    fullPhiJetCLM Z zeroSlot = Z.1 none (.inr ()) := by
  simp [fullPhiJetCLM, jetCoordinate, derivativeWord_zero, stateCoordinate]

private theorem fullPhi_first (Z : Payload) (a : SpatialIndex) :
    fullPhiJetCLM Z (firstSlot a) = Z.1 (some a) (.inr ()) := by
  simp [fullPhiJetCLM, jetCoordinate, derivativeWord_first, stateCoordinate]

private theorem fullPhi_normal (Z : Payload) : fullPhiJetCLM Z normal2 = 0 := by
  simp [fullPhiJetCLM, jetCoordinate, normal2, derivativeWord_second, secondCoordinate]

private theorem zeroNormal_vectorJet (Z : Payload) :
    zeroNormal (vectorJet Z) = fullVectorJetCLM Z := by
  funext alpha
  by_cases h : alpha = normal2
  · subst alpha
    simp [zeroNormal, insertNormal, fullVector_normal]
  · simp [zeroNormal, insertNormal, h, vectorJet, restrictJet]

private theorem zeroNormal_phiJet (Z : Payload) :
    zeroScalarNormal (phiJet Z) = fullPhiJetCLM Z := by
  funext alpha
  by_cases h : alpha = normal2
  · subst alpha
    simp [zeroScalarNormal, insertScalarNormal, fullPhi_normal]
  · simp [zeroScalarNormal, insertScalarNormal, h, phiJet, restrictScalarJet]

theorem phi_value (Z : Payload) : scalarValue (phiJet Z) = Z.1 none (.inr ()) := by
  unfold scalarValue
  rw [zeroNormal_phiJet, fullPhi_zero]

def normalRhs (gamma : SpatialField) (Sigma : Point → SpatialMatrix) (Lambda : ℂ)
    (x : Point) (Z : Payload) : Component → ℂ :=
  Sum.elim (vectorConstraintRhs gamma Sigma x (vectorJet Z))
    (fun _ => scalarConstraintRhs gamma Sigma Lambda x (vectorJet Z) (phiJet Z))

def rhs (gamma : SpatialField) (Sigma : Point → SpatialMatrix) (Lambda : ℂ)
    (x : Point) (Z : Payload) : State := fun row =>
  match row with
  | none => Z.1 (some 0)
  | some a => Fin.cases (normalRhs gamma Sigma Lambda x Z)
      (fun i : Fin 2 => Z.2 i (some 0)) a

/- The highest-part operator is constructed from the actual finite formulas. -/
def slotCLM (alpha : Full2Finite) (k : SpatialIndex) :
    FullVectorJet →L[ℂ] ℂ :=
  (ContinuousLinearMap.proj k : SpatialVector →L[ℂ] ℂ).comp
    (ContinuousLinearMap.proj alpha : FullVectorJet →L[ℂ] SpatialVector)

def LCLM (gamma : SpatialField) (x : Point) (i j : SpatialIndex) :
    FullVectorJet →L[ℂ] ℂ :=
  (∑ k : SpatialIndex, (L0 gamma x i j k • slotCLM zeroSlot k)) +
    ∑ a : SpatialIndex, (∑ k : SpatialIndex, (L1 gamma x i j a k • slotCLM (firstSlot a) k))

def partialLCLM (gamma : SpatialField) (x : Point) (b i j : SpatialIndex) :
    FullVectorJet →L[ℂ] ℂ :=
  (∑ k : SpatialIndex,
    (spatialPartial b (fun y => L0 gamma y i j k) x • slotCLM zeroSlot k +
      L0 gamma x i j k • slotCLM (firstSlot b) k)) +
    ∑ a : SpatialIndex, (∑ k : SpatialIndex,
      (spatialPartial b (fun y => L1 gamma y i j a k) x • slotCLM (firstSlot a) k +
        L1 gamma x i j a k • slotCLM (secondSlot b a) k))

def opCLM (gamma : SpatialField) (x : Point) (i : SpatialIndex) :
    FullVectorJet →L[ℂ] ℂ :=
  ∑ a : SpatialIndex, (∑ b : SpatialIndex, (∑ c : SpatialIndex,
    (((gamma x)⁻¹ i a * (gamma x)⁻¹ b c) •
      (partialLCLM gamma x b c a -
        (∑ k : SpatialIndex, (connection3 gamma x b c k • LCLM gamma x k a)) -
        (∑ k : SpatialIndex, (connection3 gamma x b a k • LCLM gamma x c k))))))

private theorem opCLM_apply (gamma : SpatialField) (x : Point) (i : SpatialIndex)
    (J : FullVectorJet) : opCLM gamma x i J = OpJet gamma x J i := by
  simp [opCLM, partialLCLM, LCLM, slotCLM, OpJet, partialLJet, LJet, smul_eq_mul,
    mul_add]

def lapCLM (gamma : SpatialField) (x : Point) : FullScalarJet →L[ℂ] ℂ :=
  ∑ a : SpatialIndex, (∑ b : SpatialIndex, ((gamma x)⁻¹ a b •
    ((ContinuousLinearMap.proj (secondSlot a b) : FullScalarJet →L[ℂ] ℂ) -
      (∑ k : SpatialIndex, (connection3 gamma x a b k •
        (ContinuousLinearMap.proj (firstSlot k) : FullScalarJet →L[ℂ] ℂ))))))

private theorem lapCLM_apply (gamma : SpatialField) (x : Point) (J : FullScalarJet) :
    lapCLM gamma x J = LaplacianJet gamma x J := by
  simp [lapCLM, LaplacianJet, smul_eq_mul]

def pureDerivativeCLM : TangentDerivatives →L[ℂ] Payload :=
  (0 : TangentDerivatives →L[ℂ] State).prod (ContinuousLinearMap.id ℂ TangentDerivatives)

def highestCLM (gamma : SpatialField) (x : Point) : TangentDerivatives →L[ℂ] State :=
  ContinuousLinearMap.pi (fun row => ContinuousLinearMap.pi (fun c =>
    match row with
    | none => (0 : TangentDerivatives →L[ℂ] ℂ)
    | some a => Fin.cases
        (Sum.elim
          (fun i => ∑ k : SpatialIndex, ((-(vectorNormalInverse ((gamma x)⁻¹) i k)) •
            ((opCLM gamma x k).comp (fullVectorJetCLM.comp pureDerivativeCLM))))
          (fun _ => (-((gamma x)⁻¹ 0 0)⁻¹) •
            ((lapCLM gamma x).comp (fullPhiJetCLM.comp pureDerivativeCLM))) c)
        (fun i : Fin 2 => (tangentCoordinate i (some 0) c).comp pureDerivativeCLM) a))

private theorem highest_none (gamma : SpatialField) (x : Point) (V : TangentDerivatives)
    (c : Component) : highestCLM gamma x V none c = 0 := by simp [highestCLM]

private theorem highest_vector (gamma : SpatialField) (x : Point) (V : TangentDerivatives)
    (i : SpatialIndex) : highestCLM gamma x V (some 0) (.inl i) =
      -((vectorNormalInverse ((gamma x)⁻¹)).mulVec (OpJet gamma x (fullVectorJetCLM (0, V)))) i := by
  simp [highestCLM, pureDerivativeCLM, opCLM_apply, Matrix.mulVec, dotProduct,
    neg_mul, Finset.sum_neg_distrib, smul_eq_mul]

private theorem highest_phi (gamma : SpatialField) (x : Point) (V : TangentDerivatives) :
    highestCLM gamma x V (some 0) (.inr ()) =
      -((gamma x)⁻¹ 0 0)⁻¹ * LaplacianJet gamma x (fullPhiJetCLM (0, V)) := by
  simp [highestCLM, pureDerivativeCLM, lapCLM_apply, smul_eq_mul]

private theorem highest_tangent (gamma : SpatialField) (x : Point) (V : TangentDerivatives)
    (i : Fin 2) (c : Component) : highestCLM gamma x V (some i.succ) c = V i (some 0) c := by
  simp [highestCLM, pureDerivativeCLM, tangentCoordinate]

private theorem vector_decomposition (U : State) (V : TangentDerivatives) :
    fullVectorJetCLM (U, V) = fullVectorJetCLM (U, 0) + fullVectorJetCLM (0, V) := by
  have h : (U, V) = (U, (0 : TangentDerivatives)) + ((0 : State), V) := by simp
  rw [h, map_add]

private theorem phi_decomposition (U : State) (V : TangentDerivatives) :
    fullPhiJetCLM (U, V) = fullPhiJetCLM (U, 0) + fullPhiJetCLM (0, V) := by
  have h : (U, V) = (U, (0 : TangentDerivatives)) + ((0 : State), V) := by simp
  rw [h, map_add]

private theorem Q_independent_of_tangent (gamma : SpatialField) (Sigma : Point → SpatialMatrix)
    (x : Point) (U : State) (V : TangentDerivatives) :
    QJet gamma Sigma x (vectorJet (U, V)) = QJet gamma Sigma x (vectorJet (U, 0)) := by
  unfold QJet tensorJet
  rw [zeroNormal_vectorJet, zeroNormal_vectorJet]
  simp only [LJet, fullVector_zero, fullVector_first]

/-- The actual highest tangential derivative dependence is affine, with a
computed complex continuous linear coefficient depending only on gamma,x. -/
theorem rhs_affine (gamma : SpatialField) (Sigma : Point → SpatialMatrix) (Lambda : ℂ)
    (x : Point) (U : State) (V : TangentDerivatives) :
    rhs gamma Sigma Lambda x (U, V) =
      rhs gamma Sigma Lambda x (U, 0) + highestCLM gamma x V := by
  funext row c
  cases row with
  | none => simp [rhs, highest_none]
  | some a =>
    revert c
    refine Fin.cases ?_ (fun i => ?_) a
    · intro c
      cases c with
      | inl k =>
        change vectorConstraintRhs gamma Sigma x (vectorJet (U, V)) k =
          vectorConstraintRhs gamma Sigma x (vectorJet (U, 0)) k +
            highestCLM gamma x V (some 0) (.inl k)
        rw [highest_vector]
        unfold vectorConstraintRhs vectorNormalJetRhs Remainder
        rw [zeroNormal_vectorJet, zeroNormal_vectorJet, vector_decomposition, OpJet_add]
        simp only [Matrix.mulVec, dotProduct, Pi.sub_apply, Pi.add_apply,
          mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
        ring
      | inr u =>
        cases u
        change scalarConstraintRhs gamma Sigma Lambda x (vectorJet (U, V)) (phiJet (U, V)) =
          scalarConstraintRhs gamma Sigma Lambda x (vectorJet (U, 0)) (phiJet (U, 0)) +
            highestCLM gamma x V (some 0) (.inr ())
        rw [highest_phi]
        unfold scalarConstraintRhs scalarTangential
        rw [zeroNormal_phiJet, zeroNormal_phiJet, phi_decomposition, LaplacianJet_add,
          Q_independent_of_tangent, phi_value, phi_value]
        unfold scalarNormalRhs
        ring
    · intro c
      simp [rhs, highest_tangent]

section Analytic

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℂ P]

private def vectorMap (v : Joint P) : NormalRhsJoint P := (v.1.1, vectorJet v.2)
private def scalarMap (v : Joint P) : ScalarRhsJoint P :=
  (v.1, (vectorJet v.2, phiJet v.2))

private theorem analytic_vectorMap (u : Joint P) : AnalyticAt ℂ (vectorMap (P := P)) u := by
  apply (analyticAt_fst.comp analyticAt_fst).prod
  apply AnalyticAt.pi
  intro alpha
  apply AnalyticAt.pi
  intro k
  exact ((jetCoordinate alpha.1 (.inl k)).analyticAt u.2).comp analyticAt_snd

private theorem analytic_scalarMap (u : Joint P) : AnalyticAt ℂ (scalarMap (P := P)) u := by
  apply analyticAt_fst.prod
  apply AnalyticAt.prod
  · apply AnalyticAt.pi
    intro alpha
    apply AnalyticAt.pi
    intro k
    exact ((jetCoordinate alpha.1 (.inl k)).analyticAt u.2).comp analyticAt_snd
  · apply AnalyticAt.pi
    intro alpha
    exact ((jetCoordinate alpha.1 (.inr ())).analyticAt u.2).comp analyticAt_snd

theorem analyticAt_rhs (gamma : P → SpatialField) (Sigma : P → Point → SpatialMatrix)
    (u : Joint P) (hsym : ∀ q y i j, gamma q y i j = gamma q y j i)
    (hgamma : ∀ i j, AnalyticAt ℂ (fun v : CoefficientBase P => gamma v.1 v.2 i j) u.1.1)
    (hdet : (gamma u.1.1.1 u.1.1.2).det ≠ 0)
    (h0 : (gamma u.1.1.1 u.1.1.2)⁻¹ 0 0 ≠ 0)
    (hSigma : ∀ i j, AnalyticAt ℂ (fun v : CoefficientBase P => Sigma v.1 v.2 i j) u.1.1)
    (hphi : u.2.1 none (.inr ()) ≠ 0) :
    AnalyticAt ℂ (fun v : Joint P => rhs (gamma v.1.1.1) (Sigma v.1.1.1) v.1.2 v.1.1.2 v.2) u := by
  apply AnalyticAt.pi
  intro row
  apply AnalyticAt.pi
  intro c
  cases row with
  | none => exact ((stateCoordinate (some 0) c).analyticAt u.2).comp analyticAt_snd
  | some a =>
    revert c
    refine Fin.cases ?_ (fun i => ?_) a
    · intro c
      cases c with
      | inl k =>
        exact (analyticAt_joint_vectorConstraintRhs_component gamma Sigma
          (u := vectorMap u) hgamma hdet h0 hSigma k).comp (analytic_vectorMap u)
      | inr z =>
        cases z
        have hp : scalarValue (scalarMap u).2.2 ≠ 0 := by simpa [scalarMap, phi_value] using hphi
        exact (analyticAt_joint_scalarConstraintRhs gamma Sigma (u := scalarMap u)
          hsym hgamma hdet h0 hSigma hp).comp (analytic_scalarMap u)
    · intro c
      exact ((tangentCoordinate i (some 0) c).analyticAt u.2).comp analyticAt_snd

end Analytic

/- Actual fields: the sixteen components are values plus all three actual first derivatives. -/
def value (X : VectorField) (phi : Point → ℂ) (x : Point) : Component → ℂ :=
  Sum.elim (X x) (fun _ => phi x)

def actualState (F : Point → Component → ℂ) (x : Point) : State := fun row =>
  match row with
  | none => F x
  | some a => fun c => spatialPartial a (fun y => F y c) x

def actualTangent (F : Point → Component → ℂ) (x : Point) : TangentDerivatives :=
  fun i row c => spatialPartial i.succ (fun y => actualState F y row c) x

def actualNormal (F : Point → Component → ℂ) (x : Point) : State :=
  fun row c => spatialPartial 0 (fun y => actualState F y row c) x

private theorem secondCoordinate_actual (F : Point → Component → ℂ) (x : Point)
    (hF : ∀ c, AnalyticAt ℂ (fun y => F y c) x) :
    ∀ a b : SpatialIndex, (a = 0 → b = 0 → False) → ∀ c : Component,
      secondCoordinate a b c (actualState F x, actualTangent F x) =
        spatialPartial a (spatialPartial b (fun y => F y c)) x := by
  intro a
  refine Fin.cases ?_ (fun i => ?_) a
  · intro b
    refine Fin.cases ?_ (fun j => ?_) b
    · intro h c
      exact False.elim (h rfl rfl)
    · intro _ c
      change spatialPartial j.succ (spatialPartial 0 (fun y => F y c)) x = _
      exact spatialPartial_commute (hF c) j.succ 0
  · intro b _ c
    rfl

private theorem jetCoordinate_actual (F : Point → Component → ℂ) (x : Point)
    (hF : ∀ c, AnalyticAt ℂ (fun y => F y c) x) (alpha : NonNormal2) (c : Component) :
    jetCoordinate alpha.1 c (actualState F x, actualTangent F x) =
      orderedPartial ((derivativeWord alpha.1).map (fun i => chartIndex i.succ))
        (fun y => F y c) x := by
  have hlen : (derivativeWord alpha.1).length ≤ 2 := by
    rw [derivativeWord_length]
    exact alpha.1.2
  have hc : (derivativeWord alpha.1).count 0 = (alpha.1.1 0 : ℕ) := by
    simp [derivativeWord, List.count_replicate]
  cases hw : derivativeWord alpha.1 with
  | nil => simp [jetCoordinate, hw, actualState, stateCoordinate, orderedPartial]
  | cons a w =>
    cases w with
    | nil => simp [jetCoordinate, hw, actualState, stateCoordinate, orderedPartial,
        spatialPartial, chartPartial]
    | cons b w =>
      cases w with
      | nil =>
        have hn : a = 0 → b = 0 → False := by
          intro ha hb
          subst a
          subst b
          have hlt := alpha.2
          rw [← hc, hw] at hlt
          norm_num at hlt
        have hs := secondCoordinate_actual F x hF a b hn c
        change secondCoordinate a b c (actualState F x, actualTangent F x) =
          coordPartial (chartIndex a.succ)
            (coordPartial (chartIndex b.succ) (fun y => F y c)) x at hs
        simpa only [jetCoordinate, hw, List.map_cons, List.map_nil, orderedPartial,
          chartPartial] using hs
      | cons d w =>
        simp only [hw, List.length_cons] at hlen
        omega

private theorem vectorJet_actual (X : VectorField) (phi : Point → ℂ) (x : Point)
    (hX : ∀ k, AnalyticAt ℂ (fun y => X y k) x) (hphi : AnalyticAt ℂ phi x) :
    vectorJet (actualState (value X phi) x, actualTangent (value X phi) x) = nonNormalJet X x := by
  have hf (c : Component) : AnalyticAt ℂ (fun y => value X phi y c) x := by
    cases c with
    | inl k => exact hX k
    | inr u => exact hphi
  funext alpha k
  change jetCoordinate alpha.1 (.inl k)
    (actualState (value X phi) x, actualTangent (value X phi) x) =
      orderedPartial ((derivativeWord alpha.1).map (fun i => chartIndex i.succ))
        (fun y => X y k) x
  exact jetCoordinate_actual (value X phi) x hf alpha (.inl k)

private theorem phiJet_actual (X : VectorField) (phi : Point → ℂ) (x : Point)
    (hX : ∀ k, AnalyticAt ℂ (fun y => X y k) x) (hphi : AnalyticAt ℂ phi x) :
    phiJet (actualState (value X phi) x, actualTangent (value X phi) x) = scalarNonNormalJet phi x := by
  have hf (c : Component) : AnalyticAt ℂ (fun y => value X phi y c) x := by
    cases c with
    | inl k => exact hX k
    | inr u => exact hphi
  funext alpha
  change jetCoordinate alpha.1 (.inr ())
    (actualState (value X phi) x, actualTangent (value X phi) x) =
      orderedPartial ((derivativeWord alpha.1).map (fun i => chartIndex i.succ)) phi x
  exact jetCoordinate_actual (value X phi) x hf alpha (.inr ())

/-- On the actual value/first-derivative state, the original two constraints
are equivalent to this concrete sixteen-component normal equation. -/
theorem actual_constraints_iff_first_order (gamma : SpatialField) (Sigma : Point → SpatialMatrix)
    (X : VectorField) (phi : Point → ℂ) (Lambda : ℂ) (x : Point)
    (hsym : ∀ y i j, gamma y i j = gamma y j i)
    (hgamma : ∀ i j, AnalyticAt ℂ (fun y => gamma y i j) x) (hdet : (gamma x).det ≠ 0)
    (h0 : (gamma x)⁻¹ 0 0 ≠ 0) (hX : ∀ k, AnalyticAt ℂ (fun y => X y k) x)
    (hphi : AnalyticAt ℂ phi x) (hphi0 : phi x ≠ 0)
    (hSigma : ∀ i j, AnalyticAt ℂ (fun y => Sigma y i j) x) :
    (raisedDivL gamma X x = -raisedDivTensor gamma Sigma x ∧
      scalarConstraint gamma Sigma X phi Lambda x = 0) ↔
      actualNormal (value X phi) x = rhs gamma Sigma Lambda x
        (actualState (value X phi) x, actualTangent (value X phi) x) := by
  rw [actual_vector_constraint_iff_normal_rhs gamma Sigma X x hsym hgamma hdet h0 hX hSigma,
    actual_scalar_constraint_iff_normal_rhs gamma Sigma X phi Lambda x
      hsym hgamma hdet h0 hX hphi hphi0 hSigma]
  have hv := vectorJet_actual X phi x hX hphi
  have hp := phiJet_actual X phi x hX hphi
  constructor
  · rintro ⟨hx, hf⟩
    funext row c
    cases row with
    | none => rfl
    | some a =>
      revert c
      refine Fin.cases ?_ (fun i => ?_) a
      · intro c
        cases c with
        | inl k =>
          change normalSecond X x k = vectorConstraintRhs gamma Sigma x _ k
          rw [hv, hx]
        | inr u =>
          cases u
          change scalarNormalSecond phi x = scalarConstraintRhs gamma Sigma Lambda x _ _
          rw [hv, hp, hf]
      · intro c
        change spatialPartial 0 (spatialPartial i.succ (fun y => value X phi y c)) x =
          spatialPartial i.succ (spatialPartial 0 (fun y => value X phi y c)) x
        apply spatialPartial_commute
        cases c with
        | inl k => exact hX k
        | inr u => exact hphi
  · intro h
    constructor
    · funext k
      have hk := congrFun (congrFun h (some 0)) (.inl k)
      change normalSecond X x k = vectorConstraintRhs gamma Sigma x _ k at hk
      simpa only [hv] using hk
    · have hk := congrFun (congrFun h (some 0)) (.inr ())
      change scalarNormalSecond phi x = scalarConstraintRhs gamma Sigma Lambda x _ _ at hk
      simpa only [hv, hp] using hk

/- Explicit CK chart: q and physical time t are parameters, z=y1 is normal,
and y:Fin2 indexes y2,y3. Point is not frozen as an undifferentiated parameter. -/
abbrev TangentPoint := Fin 2 → ℂ

def spatialChartCLM : (ℂ × TangentPoint) →L[ℂ] SpatialPoint :=
  ContinuousLinearMap.pi (fun a => Fin.cases
    (ContinuousLinearMap.fst ℂ ℂ TangentPoint)
    (fun i : Fin 2 => (ContinuousLinearMap.proj i : TangentPoint →L[ℂ] ℂ).comp
      (ContinuousLinearMap.snd ℂ ℂ TangentPoint)) a)

def ckPointCLM : (ℂ × (ℂ × TangentPoint)) →L[ℂ] Point :=
  gaussianPointCLM.comp ((ContinuousLinearMap.fst ℂ ℂ (ℂ × TangentPoint)).prod
    (spatialChartCLM.comp (ContinuousLinearMap.snd ℂ ℂ (ℂ × TangentPoint))))

def ckPoint (t z : ℂ) (y : TangentPoint) : Point := ckPointCLM (t, (z, y))

theorem ckPoint_coordinates (t z : ℂ) (y : TangentPoint) :
    ckPoint t z y (chartIndex 0) = t ∧
    ckPoint t z y (chartIndex (0 : SpatialIndex).succ) = z ∧
    ∀ a : Fin 2, ckPoint t z y (chartIndex a.succ.succ) = y a := by
  simp [ckPoint, ckPointCLM, spatialChartCLM, gaussianPointCLM]
  rfl

theorem ckPoint_normal_shift (t z s : ℂ) (y : TangentPoint) :
    ckPoint t (z + s) y = shift (ckPoint t z y) (chartIndex (0 : SpatialIndex).succ) s := by
  change slicePoint t (spatialChartCLM (z + s, y)) =
    shift (slicePoint t (spatialChartCLM (z, y))) (chartIndex (0 : SpatialIndex).succ) s
  rw [← slicePoint_spatial_shift]
  congr 1
  funext a
  refine Fin.cases ?_ (fun i => ?_) a
  · simp [spatialChartCLM]
  · simp [spatialChartCLM]

theorem ckPoint_tangent_shift (t z s : ℂ) (y : TangentPoint) (a : Fin 2) :
    ckPoint t z (fun b => y b + if b = a then s else 0) =
      shift (ckPoint t z y) (chartIndex a.succ.succ) s := by
  change slicePoint t (spatialChartCLM (z, fun b => y b + if b = a then s else 0)) =
    shift (slicePoint t (spatialChartCLM (z, y))) (chartIndex a.succ.succ) s
  rw [← slicePoint_spatial_shift]
  congr 1
  funext b
  refine Fin.cases ?_ (fun i => ?_) b
  · have hn : (0 : SpatialIndex) ≠ a.succ := (Fin.succ_ne_zero a).symm
    simp [spatialChartCLM, hn]
  · simp [spatialChartCLM]

theorem ck_normal_partial (F : Point → ℂ) (t z : ℂ) (y : TangentPoint) :
    deriv (fun s : ℂ => F (ckPoint t (z + s) y)) 0 =
      spatialPartial 0 F (ckPoint t z y) := by
  simp_rw [ckPoint_normal_shift]
  rfl

theorem ck_tangent_partial (F : Point → ℂ) (t z : ℂ) (y : TangentPoint) (a : Fin 2) :
    deriv (fun s : ℂ => F (ckPoint t z (fun b => y b + if b = a then s else 0))) 0 =
      spatialPartial a.succ F (ckPoint t z y) := by
  simp_rw [ckPoint_tangent_shift]
  rfl

abbrev CKBase (P : Type*) := (P × ℂ) × (ℂ × TangentPoint)
abbrev CKJoint (P : Type*) := (CKBase P × ℂ) × Payload

def chartMap {P : Type*} (v : CKJoint P) : Joint P :=
  (((v.1.1.1.1, ckPoint v.1.1.1.2 v.1.1.2.1 v.1.1.2.2), v.1.2), v.2)

section ChartAnalytic

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℂ P]

theorem analyticAt_chartMap (u : CKJoint P) : AnalyticAt ℂ (chartMap (P := P)) u := by
  have hb : AnalyticAt ℂ (fun v : CKJoint P => v.1.1) u :=
    analyticAt_fst.comp analyticAt_fst
  have hqt : AnalyticAt ℂ (fun v : CKJoint P => v.1.1.1) u := analyticAt_fst.comp hb
  have hq : AnalyticAt ℂ (fun v : CKJoint P => v.1.1.1.1) u := analyticAt_fst.comp hqt
  have ht : AnalyticAt ℂ (fun v : CKJoint P => v.1.1.1.2) u := analyticAt_snd.comp hqt
  have hzy : AnalyticAt ℂ (fun v : CKJoint P => v.1.1.2) u := analyticAt_snd.comp hb
  have hpoint := (ckPointCLM.analyticAt (u.1.1.1.2, u.1.1.2)).comp
    (f := fun v : CKJoint P => (v.1.1.1.2, v.1.1.2)) (ht.prod hzy)
  exact ((hq.prod hpoint).prod (analyticAt_snd.comp analyticAt_fst)).prod analyticAt_snd

/-- Joint analytic RHS in the actual CK chart. Only q,physical time and
Lambda are undifferentiated; z=y1 and y=(y2,y3) remain the CK variables. -/
theorem analyticAt_chart_rhs (gamma : P → SpatialField) (Sigma : P → Point → SpatialMatrix)
    (u : CKJoint P) (hsym : ∀ q y i j, gamma q y i j = gamma q y j i)
    (hgamma : ∀ i j, AnalyticAt ℂ (fun v : CoefficientBase P => gamma v.1 v.2 i j)
      (chartMap u).1.1)
    (hdet : (gamma (chartMap u).1.1.1 (chartMap u).1.1.2).det ≠ 0)
    (h0 : (gamma (chartMap u).1.1.1 (chartMap u).1.1.2)⁻¹ 0 0 ≠ 0)
    (hSigma : ∀ i j, AnalyticAt ℂ (fun v : CoefficientBase P => Sigma v.1 v.2 i j)
      (chartMap u).1.1)
    (hphi : u.2.1 none (.inr ()) ≠ 0) :
    AnalyticAt ℂ (fun v : CKJoint P => rhs (gamma v.1.1.1.1) (Sigma v.1.1.1.1)
      v.1.2 (ckPoint v.1.1.1.2 v.1.1.2.1 v.1.1.2.2) v.2) u :=
  (analyticAt_rhs gamma Sigma (chartMap u) hsym hgamma hdet h0 hSigma hphi).comp
    (analyticAt_chartMap u)

end ChartAnalytic

end ProjectiveTwistorEinsteinGerms.ActualConstraintFirstOrderSystem


namespace ProjectiveTwistorEinsteinGerms.ActualConstraintFiniteCKAdapter

open FixedTangent PlaneWaves CoordinateFields CKConstraintNormal
open GaussianCoordinateResidual GaussianCoordinateConnection ActualConstraintPrincipal
open ActualConstraintJets ActualScalarConstraintNormal ActualConstraintFirstOrderSystem
open scoped Topology

abbrev FiniteState := Fin 16 → ℂ
abbrev FiniteTangent := Fin 2 → FiniteState
abbrev FinitePayload := FiniteState × FiniteTangent
abbrev ProfileBase (P : Type*) := (P × ℂ) × TangentPoint
abbrev FiniteJoint (P : Type*) := (CKBase P × ℂ) × FinitePayload

/-- Value row first, followed by the y1,y2,y3 derivative rows. -/
def rowEquiv : StateRow ≃ Fin 4 where
  toFun r := match r with | none => 0 | some a => a.succ
  invFun := Fin.cases none some
  left_inv r := by cases r <;> rfl
  right_inv j := by
    refine Fin.cases ?_ (fun a => ?_) j <;> rfl

/-- Column order is phi,X1,X2,X3.  This is only a permutation of components. -/
def componentEquiv : Component ≃ Fin 4 where
  toFun c := match c with | .inl a => a.succ | .inr _ => 0
  invFun := Fin.cases (.inr ()) (fun a => .inl a)
  left_inv c := by
    cases c with
    | inl a => rfl
    | inr u => cases u; rfl
  right_inv j := by
    refine Fin.cases ?_ (fun a => ?_) j <;> rfl

def indexEquiv : (StateRow × Component) ≃ Fin 16 :=
  (rowEquiv.prodCongr componentEquiv).trans finProdFinEquiv

theorem indexEquiv_value (r : StateRow) (c : Component) :
    (indexEquiv (r, c)).val = (componentEquiv c).val + 4 * (rowEquiv r).val := rfl

def stateLinearEquiv : State ≃ₗ[ℂ] FiniteState where
  toFun U j := U (indexEquiv.symm j).1 (indexEquiv.symm j).2
  invFun u r c := u (indexEquiv (r, c))
  left_inv U := by
    funext r c
    change U (indexEquiv.symm (indexEquiv (r, c))).1
      (indexEquiv.symm (indexEquiv (r, c))).2 = U r c
    simp only [Equiv.symm_apply_apply]
  right_inv u := by
    funext j
    change u (indexEquiv (indexEquiv.symm j)) = u j
    rw [Equiv.apply_symm_apply]
  map_add' U V := by funext j; rfl
  map_smul' a U := by funext j; rfl

theorem encode_norm_le (U : State) : ‖stateLinearEquiv U‖ ≤ ‖U‖ := by
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg U)).mpr
  intro j
  exact (norm_le_pi_norm (U (indexEquiv.symm j).1) (indexEquiv.symm j).2).trans
    (norm_le_pi_norm U (indexEquiv.symm j).1)

theorem decode_norm_le (u : FiniteState) : ‖stateLinearEquiv.symm u‖ ≤ ‖u‖ := by
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg u)).mpr
  intro r
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg u)).mpr
  intro c
  exact norm_le_pi_norm u (indexEquiv (r, c))

/-- A literal linear isometry for the original nested Pi norm. -/
def stateIsometry : State ≃ₗᵢ[ℂ] FiniteState :=
  LinearIsometryEquiv.ofBounds stateLinearEquiv encode_norm_le decode_norm_le

theorem stateIsometry_apply_index (U : State) (r : StateRow) (c : Component) :
    stateIsometry U (indexEquiv (r, c)) = U r c := by
  change U (indexEquiv.symm (indexEquiv (r, c))).1
    (indexEquiv.symm (indexEquiv (r, c))).2 = U r c
  simp only [Equiv.symm_apply_apply]

def decodeStateCLM : FiniteState →L[ℂ] State :=
  stateIsometry.symm.toContinuousLinearEquiv.toContinuousLinearMap

def decodeTangentCLM : FiniteTangent →L[ℂ] TangentDerivatives :=
  ContinuousLinearMap.pi (fun i => decodeStateCLM.comp
    (ContinuousLinearMap.proj i : FiniteTangent →L[ℂ] FiniteState))

def decodePayloadCLM : FinitePayload →L[ℂ] Payload :=
  (decodeStateCLM.comp (ContinuousLinearMap.fst ℂ FiniteState FiniteTangent)).prod
    (decodeTangentCLM.comp (ContinuousLinearMap.snd ℂ FiniteState FiniteTangent))

def finiteRhs (gamma : SpatialField) (Sigma : Point → SpatialMatrix) (Lambda : ℂ)
    (x : Point) (W : FinitePayload) : FiniteState :=
  stateIsometry (rhs gamma Sigma Lambda x (decodePayloadCLM W))

def finiteHighestCLM (gamma : SpatialField) (x : Point) : FiniteTangent →L[ℂ] FiniteState :=
  stateIsometry.toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((highestCLM gamma x).comp decodeTangentCLM)

theorem finite_rhs_affine (gamma : SpatialField) (Sigma : Point → SpatialMatrix)
    (Lambda : ℂ) (x : Point) (u : FiniteState) (V : FiniteTangent) :
    finiteRhs gamma Sigma Lambda x (u, V) =
      finiteRhs gamma Sigma Lambda x (u, 0) + finiteHighestCLM gamma x V := by
  simp only [finiteRhs, decodePayloadCLM, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd']
  rw [rhs_affine, map_add, map_zero]
  rfl

section Profile

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℂ P]

def profileProjectionCLM : CKBase P →L[ℂ] ProfileBase P :=
  (ContinuousLinearMap.fst ℂ (P × ℂ) (ℂ × TangentPoint)).prod
    ((ContinuousLinearMap.snd ℂ ℂ TangentPoint).comp
      (ContinuousLinearMap.snd ℂ (P × ℂ) (ℂ × TangentPoint)))

def initialPoint (b : ProfileBase P) : CKBase P := (b.1, (0, b.2))

def normalDirection : CKBase P := (0, (1, 0))

def tangentDirection (i : Fin 2) : CKBase P := (0, (0, Pi.single i (1 : ℂ)))

def extendProfile (B : ProfileBase P → State) (v : CKBase P) : State := B (v.1, v.2.2)

def normalDerivative {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    (U : CKBase P → F) (v : CKBase P) : F := fderiv ℂ U v normalDirection

def tangentDerivative {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    (U : CKBase P → F) (v : CKBase P) : Fin 2 → F :=
  fun i => fderiv ℂ U v (tangentDirection i)

def chartCoefficientCLM : CKBase P →L[ℂ] CoefficientBase P :=
  ((ContinuousLinearMap.fst ℂ P ℂ).comp
    (ContinuousLinearMap.fst ℂ (P × ℂ) (ℂ × TangentPoint))).prod
    (ckPointCLM.comp
      (((ContinuousLinearMap.snd ℂ P ℂ).comp
        (ContinuousLinearMap.fst ℂ (P × ℂ) (ℂ × TangentPoint))).prod
          (ContinuousLinearMap.snd ℂ (P × ℂ) (ℂ × TangentPoint))))

def chartPullback (W : CoefficientBase P → State) (v : CKBase P) : State :=
  W (v.1.1, ckPoint v.1.2 v.2.1 v.2.2)

private theorem directional_entry (U : CKBase P → State) (v h : CKBase P)
    (hU : AnalyticAt ℂ U v) (r : StateRow) (c : Component) :
    fderiv ℂ U v h r c = deriv (fun s : ℂ => U (v + s • h) r c) 0 := by
  let e : State →L[ℂ] ℂ :=
    (ContinuousLinearMap.proj c : (Component → ℂ) →L[ℂ] ℂ).comp
      (ContinuousLinearMap.proj r : State →L[ℂ] (Component → ℂ))
  have hl : HasDerivAt (fun s : ℂ => v + s • h) h 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).smul_const h).const_add v
  have hu := hU.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℂ) hl (by simp)
  have he := e.hasFDerivAt.comp_hasDerivAt (0 : ℂ) hu
  exact he.deriv.symm

theorem chart_normal_derivative (W : CoefficientBase P → State) (v : CKBase P)
    (hW : AnalyticAt ℂ W (v.1.1, ckPoint v.1.2 v.2.1 v.2.2))
    (r : StateRow) (c : Component) :
    normalDerivative (chartPullback W) v r c =
      spatialPartial 0 (fun x => W (v.1.1, x) r c) (ckPoint v.1.2 v.2.1 v.2.2) := by
  have hc : AnalyticAt ℂ (chartPullback W) v := by
    have h := hW.comp (f := fun w : CKBase P => (w.1.1, ckPoint w.1.2 w.2.1 w.2.2))
      (chartCoefficientCLM.analyticAt v)
    have hfun : W ∘ (fun w : CKBase P => (w.1.1, ckPoint w.1.2 w.2.1 w.2.2)) =
        chartPullback W := by
      funext w
      rfl
    rw [hfun] at h
    exact h
  rw [normalDerivative, directional_entry _ v normalDirection hc r c]
  have hv (s : ℂ) : v + s • normalDirection = (v.1, (v.2.1 + s, v.2.2)) := by
    apply Prod.ext
    · simp [normalDirection]
    · apply Prod.ext <;> simp [normalDirection, smul_eq_mul]
  simp_rw [hv]
  exact ck_normal_partial (fun x => W (v.1.1, x) r c) v.1.2 v.2.1 v.2.2

theorem chart_tangent_derivative (W : CoefficientBase P → State) (v : CKBase P)
    (hW : AnalyticAt ℂ W (v.1.1, ckPoint v.1.2 v.2.1 v.2.2))
    (i : Fin 2) (r : StateRow) (c : Component) :
    tangentDerivative (chartPullback W) v i r c =
      spatialPartial i.succ (fun x => W (v.1.1, x) r c) (ckPoint v.1.2 v.2.1 v.2.2) := by
  have hc : AnalyticAt ℂ (chartPullback W) v := by
    have h := hW.comp (f := fun w : CKBase P => (w.1.1, ckPoint w.1.2 w.2.1 w.2.2))
      (chartCoefficientCLM.analyticAt v)
    have hfun : W ∘ (fun w : CKBase P => (w.1.1, ckPoint w.1.2 w.2.1 w.2.2)) =
        chartPullback W := by
      funext w
      rfl
    rw [hfun] at h
    exact h
  rw [tangentDerivative, directional_entry _ v (tangentDirection i) hc r c]
  have hv (s : ℂ) : v + s • tangentDirection i =
      (v.1, (v.2.1, fun j => v.2.2 j + if j = i then s else 0)) := by
    apply Prod.ext
    · simp [tangentDirection]
    · apply Prod.ext
      · simp [tangentDirection]
      · funext j
        by_cases hj : j = i <;> simp [tangentDirection, smul_eq_mul, hj]
  simp_rw [hv]
  exact ck_tangent_partial (fun x => W (v.1.1, x) r c) v.1.2 v.2.1 v.2.2 i

theorem analyticAt_extendProfile (B : ProfileBase P → State) (v : CKBase P)
    (hB : AnalyticAt ℂ B (v.1, v.2.2)) : AnalyticAt ℂ (extendProfile B) v :=
  hB.comp (f := fun w : CKBase P => (w.1, w.2.2)) (profileProjectionCLM.analyticAt v)

/-- The omitted normal coordinate is proved to have zero derivative. -/
theorem normalDerivative_extendProfile (B : ProfileBase P → State) (v : CKBase P)
    (hB : AnalyticAt ℂ B (v.1, v.2.2)) : normalDerivative (extendProfile B) v = 0 := by
  have hd := hB.differentiableAt.hasFDerivAt.comp v profileProjectionCLM.hasFDerivAt
  have hfun : B ∘ (profileProjectionCLM : CKBase P → ProfileBase P) = extendProfile B := by
    funext w
    rfl
  rw [hfun] at hd
  unfold normalDerivative
  rw [hd.fderiv]
  change (fderiv ℂ B (v.1, v.2.2)) (profileProjectionCLM normalDirection) = 0
  have hz : (profileProjectionCLM (P := P)) normalDirection = 0 := rfl
  rw [hz, map_zero]

def stateShift (B : ProfileBase P → State) (U : CKBase P → State) : CKBase P → State :=
  extendProfile B + U

theorem normalDerivative_stateShift (B : ProfileBase P → State) (U : CKBase P → State)
    (v : CKBase P) (hB : AnalyticAt ℂ B (v.1, v.2.2)) (hU : AnalyticAt ℂ U v) :
    normalDerivative (stateShift B U) v = normalDerivative U v := by
  unfold normalDerivative stateShift
  rw [fderiv_add (analyticAt_extendProfile B v hB).differentiableAt hU.differentiableAt]
  change normalDerivative (extendProfile B) v + normalDerivative U v = normalDerivative U v
  rw [normalDerivative_extendProfile B v hB, zero_add]

theorem tangentDerivative_stateShift (B : ProfileBase P → State) (U : CKBase P → State)
    (v : CKBase P) (hB : AnalyticAt ℂ B (v.1, v.2.2)) (hU : AnalyticAt ℂ U v) :
    tangentDerivative (stateShift B U) v =
      tangentDerivative (extendProfile B) v + tangentDerivative U v := by
  funext i
  unfold tangentDerivative stateShift
  rw [fderiv_add (analyticAt_extendProfile B v hB).differentiableAt hU.differentiableAt]
  rfl

def shiftedRhs (gamma : P → SpatialField) (Sigma : P → Point → SpatialMatrix)
    (Lambda : ℂ) (B : ProfileBase P → State) (v : CKBase P) (Z : Payload) : State :=
  rhs (gamma v.1.1) (Sigma v.1.1) Lambda (ckPoint v.1.2 v.2.1 v.2.2)
    (extendProfile B v + Z.1, tangentDerivative (extendProfile B) v + Z.2)

def Equation (gamma : P → SpatialField) (Sigma : P → Point → SpatialMatrix)
    (Lambda : ℂ) (U : CKBase P → State) (v : CKBase P) : Prop :=
  normalDerivative U v = rhs (gamma v.1.1) (Sigma v.1.1) Lambda
    (ckPoint v.1.2 v.2.1 v.2.2) (U v, tangentDerivative U v)

def PointEquation (gamma : P → SpatialField) (Sigma : P → Point → SpatialMatrix)
    (Lambda : ℂ) (W : CoefficientBase P → State) (v : CoefficientBase P) : Prop :=
  (fun r c => spatialPartial 0 (fun x => W (v.1, x) r c) v.2) =
    rhs (gamma v.1) (Sigma v.1) Lambda v.2
      (W v, fun i r c => spatialPartial i.succ (fun x => W (v.1, x) r c) v.2)

theorem point_equation_iff_chart (gamma : P → SpatialField)
    (Sigma : P → Point → SpatialMatrix) (Lambda : ℂ)
    (W : CoefficientBase P → State) (v : CKBase P)
    (hW : AnalyticAt ℂ W (v.1.1, ckPoint v.1.2 v.2.1 v.2.2)) :
    PointEquation gamma Sigma Lambda W (v.1.1, ckPoint v.1.2 v.2.1 v.2.2) ↔
      Equation gamma Sigma Lambda (chartPullback W) v := by
  have hn : normalDerivative (chartPullback W) v =
      fun r c => spatialPartial 0 (fun x => W (v.1.1, x) r c)
        (ckPoint v.1.2 v.2.1 v.2.2) := by
    funext r c
    exact chart_normal_derivative W v hW r c
  have ht : tangentDerivative (chartPullback W) v =
      fun i r c => spatialPartial i.succ (fun x => W (v.1.1, x) r c)
        (ckPoint v.1.2 v.2.1 v.2.2) := by
    funext i r c
    exact chart_tangent_derivative W v hW i r c
  unfold PointEquation Equation
  rw [hn, ht]
  rfl

theorem equation_stateShift_iff (gamma : P → SpatialField)
    (Sigma : P → Point → SpatialMatrix) (Lambda : ℂ)
    (B : ProfileBase P → State) (U : CKBase P → State) (v : CKBase P)
    (hB : AnalyticAt ℂ B (v.1, v.2.2)) (hU : AnalyticAt ℂ U v) :
    Equation gamma Sigma Lambda (stateShift B U) v ↔
      normalDerivative U v = shiftedRhs gamma Sigma Lambda B v (U v, tangentDerivative U v) := by
  unfold Equation
  rw [normalDerivative_stateShift B U v hB hU, tangentDerivative_stateShift B U v hB hU]
  rfl

omit [NormedAddCommGroup P] [NormedSpace ℂ P] in
theorem initial_profile_iff_zero (B : ProfileBase P → State) (U : CKBase P → State)
    (s : Set (ProfileBase P)) :
    (∀ b ∈ s, stateShift B U (initialPoint b) = B b) ↔
      ∀ b ∈ s, U (initialPoint b) = 0 := by
  constructor
  · intro h b hb
    have he := h b hb
    change B b + U (initialPoint b) = B b at he
    exact (add_eq_left).mp he
  · intro h b hb
    change B b + U (initialPoint b) = B b
    rw [h b hb, add_zero]

theorem shifted_rhs_affine (gamma : P → SpatialField) (Sigma : P → Point → SpatialMatrix)
    (Lambda : ℂ) (B : ProfileBase P → State) (v : CKBase P)
    (U : State) (V : TangentDerivatives) :
    shiftedRhs gamma Sigma Lambda B v (U, V) =
      shiftedRhs gamma Sigma Lambda B v (U, 0) +
        highestCLM (gamma v.1.1) (ckPoint v.1.2 v.2.1 v.2.2) V := by
  unfold shiftedRhs
  simp only [add_zero]
  rw [rhs_affine _ _ _ _ _ (tangentDerivative (extendProfile B) v + V),
    rhs_affine _ _ _ _ _ (tangentDerivative (extendProfile B) v), map_add]
  exact (add_assoc _ _ _).symm

def finiteShiftedRhs (gamma : P → SpatialField) (Sigma : P → Point → SpatialMatrix)
    (Lambda : ℂ) (B : ProfileBase P → State) (v : CKBase P)
    (W : FinitePayload) : FiniteState :=
  stateIsometry (shiftedRhs gamma Sigma Lambda B v (decodePayloadCLM W))

theorem finite_shifted_rhs_affine (gamma : P → SpatialField)
    (Sigma : P → Point → SpatialMatrix) (Lambda : ℂ) (B : ProfileBase P → State)
    (v : CKBase P) (u : FiniteState) (V : FiniteTangent) :
    finiteShiftedRhs gamma Sigma Lambda B v (u, V) =
      finiteShiftedRhs gamma Sigma Lambda B v (u, 0) +
        finiteHighestCLM (gamma v.1.1) (ckPoint v.1.2 v.2.1 v.2.2) V := by
  simp only [finiteShiftedRhs, decodePayloadCLM, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd']
  rw [shifted_rhs_affine, map_add, map_zero]
  rfl

private theorem decode_encoded_payload (U : State) (V : TangentDerivatives) :
    decodePayloadCLM (stateIsometry U, fun i => stateIsometry (V i)) = (U, V) := by
  apply Prod.ext
  · change stateIsometry.symm (stateIsometry U) = U
    exact stateIsometry.symm_apply_apply U
  · funext i
    change stateIsometry.symm (stateIsometry (V i)) = V i
    exact stateIsometry.symm_apply_apply (V i)

private theorem flatten_directional (U : CKBase P → State) (v h : CKBase P)
    (hU : AnalyticAt ℂ U v) :
    fderiv ℂ (fun w => stateIsometry (U w)) v h = stateIsometry (fderiv ℂ U v h) := by
  have hd := stateIsometry.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp v
    hU.differentiableAt.hasFDerivAt
  have hfun : stateIsometry.toContinuousLinearEquiv.toContinuousLinearMap ∘ U =
      (fun w => stateIsometry (U w)) := by
    funext w
    rfl
  rw [hfun] at hd
  rw [hd.fderiv]
  rfl

/-- The actual shifted CK equation in the literal sixteen-component coordinates. -/
theorem equation_iff_finite_shifted (gamma : P → SpatialField)
    (Sigma : P → Point → SpatialMatrix) (Lambda : ℂ)
    (B : ProfileBase P → State) (U : CKBase P → State) (v : CKBase P)
    (hB : AnalyticAt ℂ B (v.1, v.2.2)) (hU : AnalyticAt ℂ U v) :
    Equation gamma Sigma Lambda (stateShift B U) v ↔
      normalDerivative (fun w => stateIsometry (U w)) v =
        finiteShiftedRhs gamma Sigma Lambda B v
          (stateIsometry (U v), tangentDerivative (fun w => stateIsometry (U w)) v) := by
  rw [equation_stateShift_iff gamma Sigma Lambda B U v hB hU]
  have hn : normalDerivative (fun w => stateIsometry (U w)) v =
      stateIsometry (normalDerivative U v) := flatten_directional U v normalDirection hU
  have ht : tangentDerivative (fun w => stateIsometry (U w)) v =
      fun i => stateIsometry (tangentDerivative U v i) := by
    funext i
    exact flatten_directional U v (tangentDirection i) hU
  rw [hn, ht]
  unfold finiteShiftedRhs
  rw [decode_encoded_payload]
  exact stateIsometry.injective.eq_iff.symm

omit [NormedAddCommGroup P] [NormedSpace ℂ P] in
theorem initial_profile_iff_finite_zero (B : ProfileBase P → State)
    (U : CKBase P → State) (s : Set (ProfileBase P)) :
    (∀ b ∈ s, stateShift B U (initialPoint b) = B b) ↔
      ∀ b ∈ s, stateIsometry (U (initialPoint b)) = 0 := by
  rw [initial_profile_iff_zero]
  constructor
  · intro h b hb
    rw [h b hb, map_zero]
  · intro h b hb
    apply stateIsometry.injective
    rw [h b hb, map_zero]

private theorem analyticAt_tangent_profile (B : ProfileBase P → State) (v : CKBase P)
    (hB : AnalyticAt ℂ B (v.1, v.2.2)) :
    AnalyticAt ℂ (tangentDerivative (extendProfile B)) v := by
  apply AnalyticAt.pi
  intro i
  exact ((ContinuousLinearMap.apply ℂ State (tangentDirection i)).analyticAt
    (fderiv ℂ (extendProfile B) v)).comp (analyticAt_extendProfile B v hB).fderiv

/-- Actual analytic profile-shifted RHS, under the original metric and unit conditions. -/
theorem analyticAt_shifted_rhs (gamma : P → SpatialField) (Sigma : P → Point → SpatialMatrix)
    (B : ProfileBase P → State) (u : CKJoint P)
    (hB : AnalyticAt ℂ B (u.1.1.1, u.1.1.2.2))
    (hsym : ∀ q x i j, gamma q x i j = gamma q x j i)
    (hgamma : ∀ i j, AnalyticAt ℂ (fun v : CoefficientBase P => gamma v.1 v.2 i j)
      (chartMap u).1.1)
    (hdet : (gamma (chartMap u).1.1.1 (chartMap u).1.1.2).det ≠ 0)
    (h0 : (gamma (chartMap u).1.1.1 (chartMap u).1.1.2)⁻¹ 0 0 ≠ 0)
    (hSigma : ∀ i j, AnalyticAt ℂ (fun v : CoefficientBase P => Sigma v.1 v.2 i j)
      (chartMap u).1.1)
    (hphi : (extendProfile B u.1.1 + u.2.1) none (.inr ()) ≠ 0) :
    AnalyticAt ℂ (fun v : CKJoint P => shiftedRhs gamma Sigma v.1.2 B v.1.1 v.2) u := by
  let psi : CKJoint P → CKJoint P := fun v =>
    (v.1, (extendProfile B v.1.1 + v.2.1,
      tangentDerivative (extendProfile B) v.1.1 + v.2.2))
  have hb : AnalyticAt ℂ (fun v : CKJoint P => v.1.1) u :=
    analyticAt_fst.comp analyticAt_fst
  have he := (analyticAt_extendProfile B u.1.1 hB).comp
    (f := fun v : CKJoint P => v.1.1) hb
  have ht := (analyticAt_tangent_profile B u.1.1 hB).comp
    (f := fun v : CKJoint P => v.1.1) hb
  have hu : AnalyticAt ℂ (fun v : CKJoint P => v.2.1) u :=
    analyticAt_fst.comp analyticAt_snd
  have hv : AnalyticAt ℂ (fun v : CKJoint P => v.2.2) u :=
    analyticAt_snd.comp analyticAt_snd
  have hpsi : AnalyticAt ℂ psi u := analyticAt_fst.prod ((he.add hu).prod (ht.add hv))
  have hr := analyticAt_chart_rhs gamma Sigma (psi u) hsym hgamma hdet h0 hSigma hphi
  simpa only [psi, shiftedRhs, Function.comp_def] using hr.comp hpsi

def finiteJointCLM : FiniteJoint P →L[ℂ] CKJoint P :=
  (ContinuousLinearMap.fst ℂ (CKBase P × ℂ) FinitePayload).prod
    (decodePayloadCLM.comp (ContinuousLinearMap.snd ℂ (CKBase P × ℂ) FinitePayload))

theorem analyticAt_finite_shifted_rhs (gamma : P → SpatialField)
    (Sigma : P → Point → SpatialMatrix) (B : ProfileBase P → State) (u : FiniteJoint P)
    (hB : AnalyticAt ℂ B ((finiteJointCLM u).1.1.1, (finiteJointCLM u).1.1.2.2))
    (hsym : ∀ q x i j, gamma q x i j = gamma q x j i)
    (hgamma : ∀ i j, AnalyticAt ℂ (fun v : CoefficientBase P => gamma v.1 v.2 i j)
      (chartMap (finiteJointCLM u)).1.1)
    (hdet : (gamma (chartMap (finiteJointCLM u)).1.1.1
      (chartMap (finiteJointCLM u)).1.1.2).det ≠ 0)
    (h0 : (gamma (chartMap (finiteJointCLM u)).1.1.1
      (chartMap (finiteJointCLM u)).1.1.2)⁻¹ 0 0 ≠ 0)
    (hSigma : ∀ i j, AnalyticAt ℂ (fun v : CoefficientBase P => Sigma v.1 v.2 i j)
      (chartMap (finiteJointCLM u)).1.1)
    (hphi : (extendProfile B (finiteJointCLM u).1.1 + (finiteJointCLM u).2.1)
      none (.inr ()) ≠ 0) :
    AnalyticAt ℂ (fun v : FiniteJoint P =>
      finiteShiftedRhs gamma Sigma v.1.2 B v.1.1 v.2) u := by
  have hr := analyticAt_shifted_rhs gamma Sigma B (finiteJointCLM u)
    hB hsym hgamma hdet h0 hSigma hphi
  have hc := hr.comp (finiteJointCLM.analyticAt u)
  have he := (stateIsometry.toContinuousLinearEquiv.toContinuousLinearMap.analyticAt
    (shiftedRhs gamma Sigma u.1.2 B u.1.1 (decodePayloadCLM u.2))).comp
      (f := fun v : FiniteJoint P =>
        shiftedRhs gamma Sigma v.1.2 B v.1.1 (decodePayloadCLM v.2)) hc
  have hfun : (stateIsometry.toContinuousLinearEquiv.toContinuousLinearMap :
      State → FiniteState) ∘ (fun v : FiniteJoint P =>
        shiftedRhs gamma Sigma v.1.2 B v.1.1 (decodePayloadCLM v.2)) =
      (fun v : FiniteJoint P => finiteShiftedRhs gamma Sigma v.1.2 B v.1.1 v.2) := by
    funext v
    rfl
  rw [hfun] at he
  exact he

end Profile

end ProjectiveTwistorEinsteinGerms.ActualConstraintFiniteCKAdapter


namespace ProjectiveTwistorEinsteinGerms.ActualConstraintFirstOrderIntegrability

open FixedTangent PlaneWaves CoordinateFields CKConstraintNormal
open GaussianCoordinateResidual GaussianCoordinateConnection ActualConstraintPrincipal
open ActualConstraintJets ActualScalarConstraintNormal ActualConstraintFirstOrderSystem
open scoped Topology
open Filter

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℂ P]

def normalLine (x : Point) (z : ℂ) : Point :=
  fun a => if a = normalCoordinate then z else x a

theorem normalLine_coordinate (x : Point) (z : ℂ) :
    normalLine x z normalCoordinate = z := by simp [normalLine]

theorem normalLine_self (x : Point) : normalLine x (x normalCoordinate) = x := by
  funext a
  by_cases ha : a = normalCoordinate
  · subst a
    simp [normalLine]
  · simp [normalLine, ha]

theorem normalLine_add (x : Point) (z h : ℂ) :
    normalLine x (z + h) = shift (normalLine x z) normalCoordinate h := by
  funext a
  by_cases ha : a = normalCoordinate
  · subst a
    simp [normalLine, shift]
  · simp [normalLine, shift, ha]

private theorem normalLine_eq_shift (x : Point) (z : ℂ) :
    normalLine x z = shift x normalCoordinate (z - x normalCoordinate) := by
  calc
    _ = normalLine x (x normalCoordinate + (z - x normalCoordinate)) := by
      rw [show x normalCoordinate + (z - x normalCoordinate) = z by ring]
    _ = shift (normalLine x (x normalCoordinate)) normalCoordinate (z - x normalCoordinate) :=
      normalLine_add x _ _
    _ = _ := by rw [normalLine_self]

/-- This fibre varies only CK-normal y1; physical time and tangential y2,y3
are the same actual coordinates as in the original State16 chart. -/
theorem normalLine_ckPoint (t z w : ℂ) (y : TangentPoint) :
    normalLine (ckPoint t z y) w = ckPoint t w y := by
  rw [normalLine_eq_shift]
  simp only [normalCoordinate]
  rw [(ckPoint_coordinates t z y).2.1,
    ← ckPoint_normal_shift]
  rw [show z + (w - z) = w by ring]

omit [NormedSpace ℂ P] in
theorem normalLine_mem_common_ball (q₀ q : P) (x₀ x : Point) (r : ℝ)
    (hr : 0 < r) (hplane : x₀ normalCoordinate = 0)
    (hx : (q, x) ∈ Metric.ball (q₀, x₀) r)
    (z : ℂ) (hz : z ∈ Metric.ball (0 : ℂ) r) :
    (q, normalLine x z) ∈ Metric.ball (q₀, x₀) r := by
  have hp : dist q q₀ < r ∧ dist x x₀ < r := by
    simpa only [Metric.mem_ball, Prod.dist_eq, max_lt_iff] using hx
  have hcoord := (dist_pi_lt_iff hr).mp hp.2
  have hpoint : dist (normalLine x z) x₀ < r := by
    apply (dist_pi_lt_iff hr).mpr
    intro a
    by_cases ha : a = normalCoordinate
    · subst a
      simpa only [normalLine_coordinate, hplane, Metric.mem_ball] using hz
    · simpa only [normalLine, ha, ite_false] using hcoord a
  simpa only [Metric.mem_ball, Prod.dist_eq, max_lt_iff] using And.intro hp.1 hpoint

omit [NormedSpace ℂ P] in
private theorem normal_coordinate_mem_disk (q₀ q : P) (x₀ x : Point) (r : ℝ)
    (hr : 0 < r) (hplane : x₀ normalCoordinate = 0)
    (hx : (q, x) ∈ Metric.ball (q₀, x₀) r) :
    x normalCoordinate ∈ Metric.ball (0 : ℂ) r := by
  have hp : dist q q₀ < r ∧ dist x x₀ < r := by
    simpa only [Metric.mem_ball, Prod.dist_eq, max_lt_iff] using hx
  simpa only [Metric.mem_ball, hplane] using
    ((dist_pi_lt_iff hr).mp hp.2 normalCoordinate)

def lowerValue (U : CoefficientBase P → State) (q : P) (x : Point) : Component → ℂ :=
  U (q, x) none

def normalDerivative (U : CoefficientBase P → State) (v : CoefficientBase P) : State :=
  fun row c => spatialPartial 0 (fun y => U (v.1, y) row c) v.2

def tangentDerivative (U : CoefficientBase P → State) (v : CoefficientBase P) : TangentDerivatives :=
  fun a row c => spatialPartial a.succ (fun y => U (v.1, y) row c) v.2

def Equation (gamma : P → SpatialField) (Sigma : P → Point → SpatialMatrix)
    (Lambda : ℂ) (U : CoefficientBase P → State) (v : CoefficientBase P) : Prop :=
  normalDerivative U v = rhs (gamma v.1) (Sigma v.1) Lambda v.2 (U v, tangentDerivative U v)

def InitialCompatible (U : CoefficientBase P → State) (s : Set (CoefficientBase P)) : Prop :=
  ∀ v ∈ s, v.2 normalCoordinate = 0 → ∀ a : SpatialIndex, ∀ c : Component,
    U v (some a) c = spatialPartial a (fun y => lowerValue U v.1 y c) v.2

private def compatibility (U : CoefficientBase P → State) (q : P) (a : Fin 2)
    (c : Component) (x : Point) : ℂ :=
  U (q, x) (some a.succ) c - spatialPartial a.succ (fun y => lowerValue U q y c) x

omit [NormedAddCommGroup P] [NormedSpace ℂ P] in
private theorem normal_value_eq (gamma : P → SpatialField) (Sigma : P → Point → SpatialMatrix)
    (Lambda : ℂ) (U : CoefficientBase P → State) (v : CoefficientBase P)
    (he : Equation gamma Sigma Lambda U v) (c : Component) :
    spatialPartial 0 (fun y => lowerValue U v.1 y c) v.2 = U v (some 0) c := by
  have h := congrFun (congrFun he none) c
  exact h

omit [NormedAddCommGroup P] [NormedSpace ℂ P] in
private theorem tangent_value_eq (gamma : P → SpatialField) (Sigma : P → Point → SpatialMatrix)
    (Lambda : ℂ) (U : CoefficientBase P → State) (v : CoefficientBase P)
    (he : Equation gamma Sigma Lambda U v) (a : Fin 2) (c : Component) :
    spatialPartial 0 (fun y => U (v.1, y) (some a.succ) c) v.2 =
      spatialPartial a.succ (fun y => U (v.1, y) (some 0) c) v.2 := by
  have h := congrFun (congrFun he (some a.succ)) c
  exact h

private def entryCLM (row : StateRow) (c : Component) : State →L[ℂ] ℂ :=
  (ContinuousLinearMap.proj c : (Component → ℂ) →L[ℂ] ℂ).comp
    (ContinuousLinearMap.proj row : State →L[ℂ] (Component → ℂ))

private theorem analytic_entry {U : CoefficientBase P → State} {q : P} {x : Point}
    (hU : AnalyticAt ℂ U (q, x)) (row : StateRow) (c : Component) :
    AnalyticAt ℂ (fun y => U (q, y) row c) x :=
  (((entryCLM row c).analyticAt (U (q, x))).comp hU).comp
    (f := fun y : Point => (q, y)) (analyticAt_const.prod analyticAt_id)

private theorem line_hasDerivAt {F : Point → ℂ} {x : Point}
    (hF : AnalyticAt ℂ F x) (a : SpatialIndex) :
    HasDerivAt (fun h : ℂ => F (shift x (chartIndex a.succ) h))
      (spatialPartial a F x) 0 := by
  have hf' : AnalyticAt ℂ F (shift x (chartIndex a.succ) 0) := by
    simpa only [shift_zero] using hF
  exact (hf'.comp (FiniteWaveGeometry.analyticAt_shift x (chartIndex a.succ))).differentiableAt.hasDerivAt

private theorem partial_sub' {F G : Point → ℂ} {x : Point}
    (hF : AnalyticAt ℂ F x) (hG : AnalyticAt ℂ G x) (a : SpatialIndex) :
    spatialPartial a (fun y => F y - G y) x = spatialPartial a F x - spatialPartial a G x :=
  ((line_hasDerivAt hF a).fun_sub (line_hasDerivAt hG a)).deriv

private theorem analytic_compatibility {U : CoefficientBase P → State} {q : P} {x : Point}
    (hU : AnalyticAt ℂ U (q, x)) (a : Fin 2) (c : Component) :
    AnalyticAt ℂ (compatibility U q a c) x :=
  (analytic_entry hU (some a.succ) c).fun_sub (analytic_partial (analytic_entry hU none c) a.succ)

private theorem compatibility_normal_zero (gamma : P → SpatialField)
    (Sigma : P → Point → SpatialMatrix) (Lambda : ℂ) (U : CoefficientBase P → State)
    (q : P) (x : Point) (hU : AnalyticAt ℂ U (q, x))
    (he : ∀ᶠ y in 𝓝 x, Equation gamma Sigma Lambda U (q, y))
    (a : Fin 2) (c : Component) : spatialPartial 0 (compatibility U q a c) x = 0 := by
  have hn : (fun y => spatialPartial 0 (fun z => lowerValue U q z c) y) =ᶠ[𝓝 x]
      (fun y => U (q, y) (some 0) c) :=
    he.mono (fun y hy => normal_value_eq gamma Sigma Lambda U (q, y) hy c)
  have ht := tangent_value_eq gamma Sigma Lambda U (q, x) he.self_of_nhds a c
  have hu := analytic_entry hU none c
  unfold lowerValue at hn
  unfold compatibility lowerValue
  rw [partial_sub' (analytic_entry hU (some a.succ) c) (analytic_partial hu a.succ) 0,
    spatialPartial_commute hu 0 a.succ, partial_congr hn a.succ, ht, sub_self]

private theorem normalSlice_hasDerivAt {F : Point → ℂ} (x : Point) (z : ℂ)
    (hF : AnalyticAt ℂ F (normalLine x z)) :
    HasDerivAt (fun w : ℂ => F (normalLine x w))
      (spatialPartial 0 F (normalLine x z)) z := by
  have h := line_hasDerivAt hF 0
  have h' : HasDerivAt (fun h : ℂ => F (shift (normalLine x z) normalCoordinate h))
      (spatialPartial 0 F (normalLine x z)) ((fun w : ℂ => w - z) z) := by
    simpa only [sub_self, normalCoordinate] using h
  have hc := h'.comp (h := fun w : ℂ => w - z) z ((hasDerivAt_id z).sub_const z)
  simp only [Function.comp_def] at hc
  have he : (fun w : ℂ => F (shift (normalLine x z) normalCoordinate (w - z))) =
      (fun w : ℂ => F (normalLine x w)) := by
    funext w
    rw [← normalLine_add]
    rw [show z + (w - z) = w by ring]
  rw [he] at hc
  simpa only [mul_one] using hc

private theorem fixed_q_eventually_mem {q₀ q : P} {x₀ x : Point} {r : ℝ}
    (hv : (q, x) ∈ Metric.ball (q₀, x₀) r) :
    ∀ᶠ y in 𝓝 x, (q, y) ∈ Metric.ball (q₀, x₀) r := by
  have ha : AnalyticAt ℂ (fun y : Point => (q, y)) x := analyticAt_const.prod analyticAt_id
  exact ha.continuousAt.tendsto.eventually (Metric.isOpen_ball.mem_nhds hv)

private theorem compatibility_zero_on_ball (gamma : P → SpatialField)
    (Sigma : P → Point → SpatialMatrix) (Lambda : ℂ) (U : CoefficientBase P → State)
    (q₀ : P) (x₀ : Point) (r : ℝ) (hr : 0 < r) (hplane : x₀ normalCoordinate = 0)
    (hU : AnalyticOnNhd ℂ U (Metric.ball (q₀, x₀) r))
    (he : ∀ v ∈ Metric.ball (q₀, x₀) r, Equation gamma Sigma Lambda U v)
    (hi : InitialCompatible U (Metric.ball (q₀, x₀) r))
    (q : P) (x : Point) (hv : (q, x) ∈ Metric.ball (q₀, x₀) r)
    (a : Fin 2) (c : Component) : compatibility U q a c x = 0 := by
  have hmem (z : ℂ) (hz : z ∈ Metric.ball (0 : ℂ) r) :
      (q, normalLine x z) ∈ Metric.ball (q₀, x₀) r :=
    normalLine_mem_common_ball q₀ q x₀ x r hr hplane hv z hz
  have hd (z : ℂ) (hz : z ∈ Metric.ball (0 : ℂ) r) :
      HasDerivAt (fun w : ℂ => compatibility U q a c (normalLine x w)) 0 z := by
    have hpoint := hmem z hz
    have hevent : ∀ᶠ y in 𝓝 (normalLine x z), Equation gamma Sigma Lambda U (q, y) :=
      (fixed_q_eventually_mem hpoint).mono (fun y hy => he (q, y) hy)
    have hzero := compatibility_normal_zero gamma Sigma Lambda U q (normalLine x z)
      (hU (q, normalLine x z) hpoint) hevent a c
    simpa only [hzero] using normalSlice_hasDerivAt x z
      (analytic_compatibility (hU (q, normalLine x z) hpoint) a c)
  have hconst := Metric.isOpen_ball.is_const_of_deriv_eq_zero
    (convex_ball (0 : ℂ) r).isPreconnected
    (fun z hz => (hd z hz).differentiableAt.differentiableWithinAt)
    (fun z hz => (hd z hz).deriv)
    (normal_coordinate_mem_disk q₀ q x₀ x r hr hplane hv)
    (Metric.mem_ball_self hr)
  have hinitial := hi (q, normalLine x 0) (hmem 0 (Metric.mem_ball_self hr))
    (normalLine_coordinate x 0) a.succ c
  have hz : compatibility U q a c (normalLine x 0) = 0 := sub_eq_zero.mpr hinitial
  simpa only [normalLine_self, hz] using hconst

/-- Conditional integrability on the same common ball. Normal compatibility
comes from the value equation; tangential compatibility is propagated from
the initial plane using actual mixed partials and derivative-zero uniqueness. -/
theorem recover_actual_state (gamma : P → SpatialField) (Sigma : P → Point → SpatialMatrix)
    (Lambda : ℂ) (U : CoefficientBase P → State) (q₀ : P) (x₀ : Point) (r : ℝ)
    (hr : 0 < r) (hplane : x₀ normalCoordinate = 0)
    (hU : AnalyticOnNhd ℂ U (Metric.ball (q₀, x₀) r))
    (he : ∀ v ∈ Metric.ball (q₀, x₀) r, Equation gamma Sigma Lambda U v)
    (hi : InitialCompatible U (Metric.ball (q₀, x₀) r)) :
    ∀ v ∈ Metric.ball (q₀, x₀) r, U v = actualState (lowerValue U v.1) v.2 := by
  intro v hv
  funext row c
  cases row with
  | none => rfl
  | some a =>
    revert c
    refine Fin.cases ?_ (fun i => ?_) a
    · intro c
      exact (normal_value_eq gamma Sigma Lambda U v (he v hv) c).symm
    · intro c
      exact sub_eq_zero.mp
        (compatibility_zero_on_ball gamma Sigma Lambda U q₀ x₀ r hr hplane hU he hi
          v.1 v.2 hv i c)

def recoveredX (U : CoefficientBase P → State) (q : P) : VectorField :=
  fun x k => U (q, x) none (.inl k)

def recoveredPhi (U : CoefficientBase P → State) (q : P) : Point → ℂ :=
  fun x => U (q, x) none (.inr ())

omit [NormedAddCommGroup P] [NormedSpace ℂ P] in
private theorem recovered_value (U : CoefficientBase P → State) (q : P) :
    value (recoveredX U q) (recoveredPhi U q) = lowerValue U q := by
  funext x c
  cases c with
  | inl k => rfl
  | inr u => rfl

/-- The recovered actual X/phi satisfy the original vector/scalar constraints
where the original metric,normal and phi unit hypotheses hold. This does not
construct U or assume propagated compatibility/curl as an input field. -/
theorem original_constraints_of_first_order (gamma : P → SpatialField)
    (Sigma : P → Point → SpatialMatrix) (Lambda : ℂ) (U : CoefficientBase P → State)
    (q₀ : P) (x₀ : Point) (r : ℝ) (hr : 0 < r) (hplane : x₀ normalCoordinate = 0)
    (hU : AnalyticOnNhd ℂ U (Metric.ball (q₀, x₀) r))
    (he : ∀ v ∈ Metric.ball (q₀, x₀) r, Equation gamma Sigma Lambda U v)
    (hi : InitialCompatible U (Metric.ball (q₀, x₀) r))
    (q : P) (x : Point) (hv : (q, x) ∈ Metric.ball (q₀, x₀) r)
    (hsym : ∀ y i j, gamma q y i j = gamma q y j i)
    (hgamma : ∀ i j, AnalyticAt ℂ (fun y => gamma q y i j) x)
    (hdet : (gamma q x).det ≠ 0) (h0 : (gamma q x)⁻¹ 0 0 ≠ 0)
    (hSigma : ∀ i j, AnalyticAt ℂ (fun y => Sigma q y i j) x)
    (hphi0 : U (q, x) none (.inr ()) ≠ 0) :
    raisedDivL (gamma q) (recoveredX U q) x = -raisedDivTensor (gamma q) (Sigma q) x ∧
      scalarConstraint (gamma q) (Sigma q) (recoveredX U q) (recoveredPhi U q) Lambda x = 0 := by
  have hrec := recover_actual_state gamma Sigma Lambda U q₀ x₀ r hr hplane hU he hi
  have hnear : (fun y => U (q, y)) =ᶠ[𝓝 x] (actualState (lowerValue U q)) :=
    (fixed_q_eventually_mem hv).mono (fun y hy => hrec (q, y) hy)
  have hn : normalDerivative U (q, x) = actualNormal (lowerValue U q) x := by
    funext row c
    exact partial_congr (hnear.mono (fun y hy => congrFun (congrFun hy row) c)) 0
  have ht : tangentDerivative U (q, x) = actualTangent (lowerValue U q) x := by
    funext a row c
    exact partial_congr (hnear.mono (fun y hy => congrFun (congrFun hy row) c)) a.succ
  have heq := he (q, x) hv
  change normalDerivative U (q, x) = rhs (gamma q) (Sigma q) Lambda x
    (U (q, x), tangentDerivative U (q, x)) at heq
  rw [hn, ht, hrec (q, x) hv] at heq
  have hX (k : SpatialIndex) : AnalyticAt ℂ (fun y => recoveredX U q y k) x :=
    analytic_entry (hU (q, x) hv) none (.inl k)
  have hp : AnalyticAt ℂ (recoveredPhi U q) x :=
    analytic_entry (hU (q, x) hv) none (.inr ())
  apply (actual_constraints_iff_first_order (gamma q) (Sigma q)
    (recoveredX U q) (recoveredPhi U q) Lambda x hsym hgamma hdet h0 hX hp hphi0 hSigma).mpr
  simpa only [recovered_value] using heq

end ProjectiveTwistorEinsteinGerms.ActualConstraintFirstOrderIntegrability


namespace ProjectiveTwistorEinsteinGerms.ActualConstraintLocalSymmetryBridge

open FixedTangent PlaneWaves CoordinateFields CKConstraintNormal
open GaussianCoordinateResidual GaussianCoordinateConnection ActualConstraintPrincipal
open ActualConstraintJets ActualScalarConstraintNormal ActualConstraintFirstOrderSystem
open OrderedWaveJets
open scoped Topology BigOperators
open Filter

def symmetrize {P : Type*} (gamma : P → SpatialField) : P → SpatialField :=
  fun q x i j => (gamma q x i j + gamma q x j i) / (2 : ℂ)

theorem symmetrize_symmetric {P : Type*} (gamma : P → SpatialField)
    (q : P) (x : Point) (i j : SpatialIndex) :
    symmetrize gamma q x i j = symmetrize gamma q x j i := by
  unfold symmetrize
  ring

private theorem coordPartial_congr {f g : Point → ℂ} {x : Point}
    (h : f =ᶠ[𝓝 x] g) (a : Index) : coordPartial a f x = coordPartial a g x := by
  have ht : Tendsto (shift x a) (𝓝 (0 : ℂ)) (𝓝 x) := by
    simpa only [shift_zero] using
      (show ContinuousAt (shift x a) (0 : ℂ) from (continuous_shift x a).continuousAt).tendsto
  exact (h.comp_tendsto ht).deriv_eq

private theorem coordPartial_germ {f g : Point → ℂ} {x : Point}
    (h : f =ᶠ[𝓝 x] g) (a : Index) : coordPartial a f =ᶠ[𝓝 x] coordPartial a g := by
  filter_upwards [h.eventuallyEq_nhds] with y hy
  exact coordPartial_congr hy a

theorem orderedPartial_germ {f g : Point → ℂ} {x : Point}
    (h : f =ᶠ[𝓝 x] g) (w : List Index) :
    orderedPartial w f =ᶠ[𝓝 x] orderedPartial w g := by
  induction w with
  | nil => exact h
  | cons a w ih => exact coordPartial_germ ih a

/-- Actual background two-jets retain every original ordered spatial slot. -/
theorem metric_jetEval2_congr {gamma eta : SpatialField} {x : Point}
    (h : gamma =ᶠ[𝓝 x] eta) (i : SpatialIndex) :
    jetEval2 (fun y k => gamma y i k) x = jetEval2 (fun y k => eta y i k) x := by
  funext alpha k
  exact (orderedPartial_germ (h.mono (fun y hy => congrArg (fun A => A i k) hy))
    ((derivativeWord alpha).map (fun a => chartIndex a.succ))).eq_of_nhds

theorem inverse_germ {gamma eta : SpatialField} {x : Point}
    (h : gamma =ᶠ[𝓝 x] eta) :
    (fun y => (gamma y)⁻¹) =ᶠ[𝓝 x] (fun y => (eta y)⁻¹) :=
  h.mono (fun _ hy => congrArg (fun A : SpatialMatrix => A⁻¹) hy)

private theorem connection3_congr {gamma eta : SpatialField} {x : Point}
    (h : gamma =ᶠ[𝓝 x] eta) : connection3 gamma x = connection3 eta x := by
  have hv := h.eq_of_nhds
  have hd (a i j : SpatialIndex) :
      spatialPartial a (fun y => gamma y i j) x = spatialPartial a (fun y => eta y i j) x :=
    partial_congr (h.mono (fun y hy => congrArg (fun A => A i j) hy)) a
  funext i j k
  simp only [spatialPartial] at hd
  simp only [connection3, chartConnection_spatial_spatial_spatial, spatialLowerConnection,
    spatialFirst, hv, hd]

theorem connection3_germ {gamma eta : SpatialField} {x : Point}
    (h : gamma =ᶠ[𝓝 x] eta) :
    (fun y => connection3 gamma y) =ᶠ[𝓝 x] (fun y => connection3 eta y) := by
  filter_upwards [h.eventuallyEq_nhds] with y hy
  exact connection3_congr hy

private theorem L0_congr {gamma eta : SpatialField} {x : Point}
    (h : gamma =ᶠ[𝓝 x] eta) : L0 gamma x = L0 eta x := by
  have hv := h.eq_of_nhds
  have hc (a b c : SpatialIndex) : connection3 gamma x a b c = connection3 eta x a b c :=
    congrArg (fun C : SpatialIndex → SpatialIndex → SpatialIndex → ℂ => C a b c)
      (connection3_congr h)
  have hd (a i j : SpatialIndex) :
      spatialPartial a (fun y => gamma y i j) x = spatialPartial a (fun y => eta y i j) x :=
    partial_congr (h.mono (fun y hy => congrArg (fun A => A i j) hy)) a
  funext i j k
  simp only [L0, lowerCoefficient, traceCoefficient, hv, hc, hd]

private theorem L0_germ {gamma eta : SpatialField} {x : Point}
    (h : gamma =ᶠ[𝓝 x] eta) : (fun y => L0 gamma y) =ᶠ[𝓝 x] (fun y => L0 eta y) := by
  filter_upwards [h.eventuallyEq_nhds] with y hy
  exact L0_congr hy

private theorem L1_germ {gamma eta : SpatialField} {x : Point}
    (h : gamma =ᶠ[𝓝 x] eta) : (fun y => L1 gamma y) =ᶠ[𝓝 x] (fun y => L1 eta y) := by
  filter_upwards [h] with y hy
  funext i j a k
  simp only [L1, hy]

private theorem LJet_congr {gamma eta : SpatialField} {x : Point}
    (h : gamma =ᶠ[𝓝 x] eta) (J : FullVectorJet) :
    LJet gamma x J = LJet eta x J := by
  have h0 := L0_congr h
  have h1 := (L1_germ h).eq_of_nhds
  funext i j
  simp only [LJet, h0, h1]

private theorem OpJet_congr {gamma eta : SpatialField} {x : Point}
    (h : gamma =ᶠ[𝓝 x] eta) (J : FullVectorJet) : OpJet gamma x J = OpJet eta x J := by
  have hv := h.eq_of_nhds
  have hc (a b c : SpatialIndex) : connection3 gamma x a b c = connection3 eta x a b c :=
    congrArg (fun C : SpatialIndex → SpatialIndex → SpatialIndex → ℂ => C a b c)
      (connection3_congr h)
  have h0 := L0_congr h
  have h1 := (L1_germ h).eq_of_nhds
  have hd0 (b i j k : SpatialIndex) :
      spatialPartial b (fun y => L0 gamma y i j k) x =
        spatialPartial b (fun y => L0 eta y i j k) x :=
    partial_congr ((L0_germ h).mono (fun y hy => congrArg (fun A => A i j k) hy)) b
  have hd1 (b i j a k : SpatialIndex) :
      spatialPartial b (fun y => L1 gamma y i j a k) x =
        spatialPartial b (fun y => L1 eta y i j a k) x :=
    partial_congr ((L1_germ h).mono (fun y hy => congrArg (fun A => A i j a k) hy)) b
  funext i
  simp only [OpJet, partialLJet, LJet, hv, hc, h0, h1, hd0, hd1]

private theorem raisedDivTensor_congr {gamma eta : SpatialField} {x : Point}
    (h : gamma =ᶠ[𝓝 x] eta) (T : Point → SpatialMatrix) :
    raisedDivTensor gamma T x = raisedDivTensor eta T x := by
  have hv := h.eq_of_nhds
  have hc (a b c : SpatialIndex) : connection3 gamma x a b c = connection3 eta x a b c :=
    congrArg (fun C : SpatialIndex → SpatialIndex → SpatialIndex → ℂ => C a b c)
      (connection3_congr h)
  funext i
  simp only [raisedDivTensor, covariantTwo, hv, hc]

theorem vector_rhs_congr {gamma eta : SpatialField} {x : Point}
    (h : gamma =ᶠ[𝓝 x] eta) (Sigma : Point → SpatialMatrix) (J : VectorJet) :
    vectorConstraintRhs gamma Sigma x J = vectorConstraintRhs eta Sigma x J := by
  simp only [vectorConstraintRhs, vectorNormalJetRhs, Remainder, h.eq_of_nhds,
    OpJet_congr h, raisedDivTensor_congr h]

private theorem spatialCurvature_congr {gamma eta : SpatialField} {x : Point}
    (h : gamma =ᶠ[𝓝 x] eta) (a b c d : SpatialIndex) :
    GaussianSpatialEvolution.spatialRaisedCurvature gamma x a b c d =
      GaussianSpatialEvolution.spatialRaisedCurvature eta x a b c d := by
  have hc (a b c : SpatialIndex) : connection3 gamma x a b c = connection3 eta x a b c :=
    congrArg (fun C : SpatialIndex → SpatialIndex → SpatialIndex → ℂ => C a b c)
      (connection3_congr h)
  have hd (i j k l : SpatialIndex) :
      spatialPartial i (fun y => connection3 gamma y j k l) x =
        spatialPartial i (fun y => connection3 eta y j k l) x :=
    partial_congr ((connection3_germ h).mono
      (fun y hy => congrArg (fun A => A j k l) hy)) i
  change spatialPartial a (fun y => connection3 gamma y b c d) x -
      spatialPartial b (fun y => connection3 gamma y a c d) x +
      (∑ n : SpatialIndex, (connection3 gamma x a n d * connection3 gamma x b c n -
        connection3 gamma x b n d * connection3 gamma x a c n)) = _
  change _ = spatialPartial a (fun y => connection3 eta y b c d) x -
      spatialPartial b (fun y => connection3 eta y a c d) x +
      (∑ n : SpatialIndex, (connection3 eta x a n d * connection3 eta x b c n -
        connection3 eta x b n d * connection3 eta x a c n))
  rw [hd, hd]
  simp only [hc]

private theorem spatialRic_congr {gamma eta : SpatialField} {x : Point}
    (h : gamma =ᶠ[𝓝 x] eta) :
    GaussianSpatialEvolution.spatialRic gamma x = GaussianSpatialEvolution.spatialRic eta x := by
  funext i j
  unfold GaussianSpatialEvolution.spatialRic
  exact Finset.sum_congr rfl (fun a _ => spatialCurvature_congr h a i j a)

private theorem spatialScalar_congr {gamma eta : SpatialField} {x : Point}
    (h : gamma =ᶠ[𝓝 x] eta) : spatialScalar gamma x = spatialScalar eta x := by
  simp only [spatialScalar, h.eq_of_nhds, spatialRic_congr h]

theorem scalar_rhs_congr {gamma eta : SpatialField} {x : Point}
    (h : gamma =ᶠ[𝓝 x] eta) (Sigma : Point → SpatialMatrix) (Lambda : ℂ)
    (J : VectorJet) (K : ScalarJet) :
    scalarConstraintRhs gamma Sigma Lambda x J K =
      scalarConstraintRhs eta Sigma Lambda x J K := by
  have hv := h.eq_of_nhds
  have hc (a b c : SpatialIndex) : connection3 gamma x a b c = connection3 eta x a b c :=
    congrArg (fun C : SpatialIndex → SpatialIndex → SpatialIndex → ℂ => C a b c)
      (connection3_congr h)
  have hL := LJet_congr h (zeroNormal J)
  simp only [scalarConstraintRhs, scalarTangential, LaplacianJet, QJet, bilinearSquare,
    tensorJet, hv, hc, hL, spatialScalar_congr h]

/-- All independent state and tangential-derivative inputs share the same metric germ. -/
theorem rhs_congr {gamma eta : SpatialField} {x : Point}
    (h : gamma =ᶠ[𝓝 x] eta) (Sigma : Point → SpatialMatrix) (Lambda : ℂ) (Z : Payload) :
    rhs gamma Sigma Lambda x Z = rhs eta Sigma Lambda x Z := by
  funext row c
  cases row with
  | none => rfl
  | some a =>
    revert c
    refine Fin.cases ?_ (fun i => ?_) a
    · intro c
      cases c with
      | inl k => exact congrFun (vector_rhs_congr h Sigma (vectorJet Z)) k
      | inr u => cases u; exact scalar_rhs_congr h Sigma Lambda (vectorJet Z) (phiJet Z)
    · intro c
      rfl

section Joint

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℂ P]

omit [NormedSpace ℂ P] in
theorem symmetrize_germ (gamma : P → SpatialField) {u : CoefficientBase P}
    (hLocalSym : ∀ᶠ v in 𝓝 u, ∀ i j, gamma v.1 v.2 i j = gamma v.1 v.2 j i) :
    (fun v : CoefficientBase P => symmetrize gamma v.1 v.2) =ᶠ[𝓝 u]
      (fun v : CoefficientBase P => gamma v.1 v.2) := by
  filter_upwards [hLocalSym] with v hv
  funext i j
  unfold symmetrize
  rw [hv i j]
  ring

theorem analyticAt_symmetrize_component (gamma : P → SpatialField) {u : CoefficientBase P}
    (hgamma : ∀ i j, AnalyticAt ℂ (fun v : CoefficientBase P => gamma v.1 v.2 i j) u)
    (i j : SpatialIndex) :
    AnalyticAt ℂ (fun v : CoefficientBase P => symmetrize gamma v.1 v.2 i j) u :=
  ((hgamma i j).fun_add (hgamma j i)).div_const

private theorem joint_germ_slices {gamma eta : P → SpatialField} {u : CoefficientBase P}
    (h : (fun v : CoefficientBase P => gamma v.1 v.2) =ᶠ[𝓝 u]
      (fun v : CoefficientBase P => eta v.1 v.2)) :
    ∀ᶠ v in 𝓝 u, gamma v.1 =ᶠ[𝓝 v.2] eta v.1 := by
  filter_upwards [h.eventuallyEq_nhds] with v hv
  have ht : Tendsto (fun x : Point => (v.1, x)) (𝓝 v.2) (𝓝 v) :=
    (show AnalyticAt ℂ (fun x : Point => (v.1, x)) v.2 from
      analyticAt_const.prod analyticAt_id).continuousAt.tendsto
  exact hv.comp_tendsto ht

theorem joint_metric_jets_germ {gamma eta : P → SpatialField} {u : CoefficientBase P}
    (h : (fun v : CoefficientBase P => gamma v.1 v.2) =ᶠ[𝓝 u]
      (fun v : CoefficientBase P => eta v.1 v.2)) :
    ∀ᶠ v in 𝓝 u, ∀ i : SpatialIndex,
      jetEval2 (fun y k => gamma v.1 y i k) v.2 =
        jetEval2 (fun y k => eta v.1 y i k) v.2 := by
  filter_upwards [joint_germ_slices h] with v hv
  intro i
  exact metric_jetEval2_congr hv i

theorem joint_rhs_germ {gamma eta : P → SpatialField} {u : CoefficientBase P}
    (h : (fun v : CoefficientBase P => gamma v.1 v.2) =ᶠ[𝓝 u]
      (fun v : CoefficientBase P => eta v.1 v.2)) (Sigma : P → Point → SpatialMatrix) :
    ∀ᶠ v in 𝓝 u, ∀ (Lambda : ℂ) (Z : Payload),
      rhs (gamma v.1) (Sigma v.1) Lambda v.2 Z =
        rhs (eta v.1) (Sigma v.1) Lambda v.2 Z := by
  filter_upwards [joint_germ_slices h] with v hv
  intro Lambda Z
  exact rhs_congr hv (Sigma v.1) Lambda Z

/-- The existing scalar independent-jet analytic endpoint for a locally
symmetric family germ, with the conclusion on the original representative. -/
theorem analyticAt_scalar_rhs_of_localSymmetry (gamma : P → SpatialField)
    (Sigma : P → Point → SpatialMatrix) (u : ScalarRhsJoint P)
    (hLocalSym : ∀ᶠ v in 𝓝 u.1.1, ∀ i j, gamma v.1 v.2 i j = gamma v.1 v.2 j i)
    (hgamma : ∀ i j, AnalyticAt ℂ (fun v : CoefficientBase P => gamma v.1 v.2 i j) u.1.1)
    (hdet : (gamma u.1.1.1 u.1.1.2).det ≠ 0)
    (h0 : (gamma u.1.1.1 u.1.1.2)⁻¹ 0 0 ≠ 0)
    (hSigma : ∀ i j, AnalyticAt ℂ (fun v : CoefficientBase P => Sigma v.1 v.2 i j) u.1.1)
    (hphi : scalarValue u.2.2 ≠ 0) :
    AnalyticAt ℂ (fun v : ScalarRhsJoint P =>
      scalarConstraintRhs (gamma v.1.1.1) (Sigma v.1.1.1) v.1.2 v.1.1.2 v.2.1 v.2.2) u := by
  have he := symmetrize_germ gamma hLocalSym
  have he0 := he.eq_of_nhds
  have hd : (symmetrize gamma u.1.1.1 u.1.1.2).det ≠ 0 := by rw [he0]; exact hdet
  have hn : (symmetrize gamma u.1.1.1 u.1.1.2)⁻¹ 0 0 ≠ 0 := by rw [he0]; exact h0
  have ha := analyticAt_joint_scalarConstraintRhs (symmetrize gamma) Sigma (u := u)
    (symmetrize_symmetric gamma) (analyticAt_symmetrize_component gamma hgamma) hd hn hSigma hphi
  have ht : Tendsto (fun v : ScalarRhsJoint P => v.1.1) (𝓝 u) (𝓝 u.1.1) :=
    (scalarBaseCLM.analyticAt u).continuousAt.tendsto
  apply ha.congr
  filter_upwards [ht.eventually (joint_germ_slices he)] with v hv
  exact scalar_rhs_congr hv (Sigma v.1.1.1) v.1.2 v.2.1 v.2.2

/-- The original metric's actual RHS is jointly analytic from local family symmetry. -/
theorem analyticAt_rhs_of_localSymmetry (gamma : P → SpatialField)
    (Sigma : P → Point → SpatialMatrix) (u : Joint P)
    (hLocalSym : ∀ᶠ v in 𝓝 u.1.1, ∀ i j, gamma v.1 v.2 i j = gamma v.1 v.2 j i)
    (hgamma : ∀ i j, AnalyticAt ℂ (fun v : CoefficientBase P => gamma v.1 v.2 i j) u.1.1)
    (hdet : (gamma u.1.1.1 u.1.1.2).det ≠ 0)
    (h0 : (gamma u.1.1.1 u.1.1.2)⁻¹ 0 0 ≠ 0)
    (hSigma : ∀ i j, AnalyticAt ℂ (fun v : CoefficientBase P => Sigma v.1 v.2 i j) u.1.1)
    (hphi : u.2.1 none (.inr ()) ≠ 0) :
    AnalyticAt ℂ (fun v : Joint P => rhs (gamma v.1.1.1) (Sigma v.1.1.1)
      v.1.2 v.1.1.2 v.2) u := by
  have he := symmetrize_germ gamma hLocalSym
  have he0 := he.eq_of_nhds
  have hd : (symmetrize gamma u.1.1.1 u.1.1.2).det ≠ 0 := by rw [he0]; exact hdet
  have hn : (symmetrize gamma u.1.1.1 u.1.1.2)⁻¹ 0 0 ≠ 0 := by rw [he0]; exact h0
  have ha := analyticAt_rhs (symmetrize gamma) Sigma u (symmetrize_symmetric gamma)
    (analyticAt_symmetrize_component gamma hgamma) hd hn hSigma hphi
  have ht : Tendsto (fun v : Joint P => v.1.1) (𝓝 u) (𝓝 u.1.1) :=
    (show AnalyticAt ℂ (fun v : Joint P => v.1.1) u from
      analyticAt_fst.comp analyticAt_fst).continuousAt.tendsto
  apply ha.congr
  filter_upwards [ht.eventually (joint_rhs_germ he Sigma)] with v hv
  exact hv v.1.2 v.2

/-- A common original-norm ball retains both metrics' units, the actual phi
unit, and the state-uniform RHS identity.  The requested radius is only shrunk. -/
theorem exists_common_unit_ball (gamma : P → SpatialField) (Sigma : P → Point → SpatialMatrix)
    (u : Joint P) (rMax : ℝ) (hrMax : 0 < rMax)
    (hLocalSym : ∀ᶠ v in 𝓝 u.1.1, ∀ i j, gamma v.1 v.2 i j = gamma v.1 v.2 j i)
    (hgamma : ∀ i j, AnalyticAt ℂ (fun v : CoefficientBase P => gamma v.1 v.2 i j) u.1.1)
    (hdet : (gamma u.1.1.1 u.1.1.2).det ≠ 0)
    (h0 : (gamma u.1.1.1 u.1.1.2)⁻¹ 0 0 ≠ 0)
    (hphi : u.2.1 none (.inr ()) ≠ 0) :
    ∃ r : ℝ, 0 < r ∧ r ≤ rMax ∧ ∀ v ∈ Metric.ball u r,
      (gamma v.1.1.1 v.1.1.2).det ≠ 0 ∧
      (symmetrize gamma v.1.1.1 v.1.1.2).det ≠ 0 ∧
      (gamma v.1.1.1 v.1.1.2)⁻¹ 0 0 ≠ 0 ∧
      (symmetrize gamma v.1.1.1 v.1.1.2)⁻¹ 0 0 ≠ 0 ∧
      v.2.1 none (.inr ()) ≠ 0 ∧
      ∀ (Lambda : ℂ) (Z : Payload),
        rhs (gamma v.1.1.1) (Sigma v.1.1.1) Lambda v.1.1.2 Z =
          rhs (symmetrize gamma v.1.1.1) (Sigma v.1.1.1) Lambda v.1.1.2 Z := by
  have he := symmetrize_germ gamma hLocalSym
  have he0 := he.eq_of_nhds
  have hd : (symmetrize gamma u.1.1.1 u.1.1.2).det ≠ 0 := by rw [he0]; exact hdet
  have hn : (symmetrize gamma u.1.1.1 u.1.1.2)⁻¹ 0 0 ≠ 0 := by rw [he0]; exact h0
  have hu := eventually_joint_normal_units gamma hgamma hdet h0
  have hs := eventually_joint_normal_units (symmetrize gamma)
    (analyticAt_symmetrize_component gamma hgamma) hd hn
  have ht : Tendsto (fun v : Joint P => v.1.1) (𝓝 u) (𝓝 u.1.1) :=
    (show AnalyticAt ℂ (fun v : Joint P => v.1.1) u from
      analyticAt_fst.comp analyticAt_fst).continuousAt.tendsto
  let e : State →L[ℂ] ℂ :=
    (ContinuousLinearMap.proj (.inr ()) : (Component → ℂ) →L[ℂ] ℂ).comp
      (ContinuousLinearMap.proj none : State →L[ℂ] (Component → ℂ))
  have hp : ∀ᶠ v : Joint P in 𝓝 u, v.2.1 none (.inr ()) ≠ 0 := by
    have hi : AnalyticAt ℂ (fun v : Joint P => v.2.1) u :=
      analyticAt_fst.comp analyticAt_snd
    have ha := (e.analyticAt u.2.1).comp (f := fun v : Joint P => v.2.1) hi
    simpa only [e, Function.comp_def, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.proj_apply] using! ha.continuousAt.eventually_ne hphi
  have hg : ∀ᶠ v : Joint P in 𝓝 u,
      (gamma v.1.1.1 v.1.1.2).det ≠ 0 ∧
      (symmetrize gamma v.1.1.1 v.1.1.2).det ≠ 0 ∧
      (gamma v.1.1.1 v.1.1.2)⁻¹ 0 0 ≠ 0 ∧
      (symmetrize gamma v.1.1.1 v.1.1.2)⁻¹ 0 0 ≠ 0 ∧
      v.2.1 none (.inr ()) ≠ 0 ∧
      ∀ (Lambda : ℂ) (Z : Payload),
        rhs (gamma v.1.1.1) (Sigma v.1.1.1) Lambda v.1.1.2 Z =
          rhs (symmetrize gamma v.1.1.1) (Sigma v.1.1.1) Lambda v.1.1.2 Z := by
    filter_upwards [ht.eventually hu, ht.eventually hs, hp,
      ht.eventually (joint_rhs_germ he Sigma)] with v hv hs hp he
    exact ⟨hv.1, hs.1, hv.2, hs.2, hp, fun Lambda Z => (he Lambda Z).symm⟩
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp hg
  refine ⟨min r rMax, lt_min hr hrMax, min_le_right r rMax, ?_⟩
  intro v hv
  exact hball (Metric.ball_subset_ball (min_le_left r rMax) hv)

end Joint

end ProjectiveTwistorEinsteinGerms.ActualConstraintLocalSymmetryBridge


namespace ProjectiveTwistorEinsteinGerms.ActualConstraintLocalLHSBridge

open FixedTangent PlaneWaves CoordinateFields CKConstraintNormal
open GaussianCoordinateResidual GaussianCoordinateConnection ActualConstraintPrincipal
open ActualConstraintJets ActualScalarConstraintNormal ActualConstraintFirstOrderSystem
open ActualConstraintLocalSymmetryBridge
open scoped Topology BigOperators
open Filter

theorem lowerField_germ {gamma eta : SpatialField} {x : Point}
    (h : gamma =ᶠ[𝓝 x] eta) (X : VectorField) :
    lowerField gamma X =ᶠ[𝓝 x] lowerField eta X := by
  filter_upwards [h] with y hy
  funext j
  simp only [lowerField, hy]

private theorem covariantLower_congr {gamma eta : SpatialField} {Z W : VectorField} {x : Point}
    (h : gamma =ᶠ[𝓝 x] eta) (hZW : Z =ᶠ[𝓝 x] W) (i j : SpatialIndex) :
    covariantLower gamma Z x i j = covariantLower eta W x i j := by
  have hd := partial_congr (hZW.mono (fun y hy => congrFun hy j)) i
  have hc (a b c : SpatialIndex) : connection3 gamma x a b c = connection3 eta x a b c :=
    congrArg (fun C : SpatialIndex → SpatialIndex → SpatialIndex → ℂ => C a b c)
      ((connection3_germ h).eq_of_nhds)
  simp only [covariantLower, hd, hc, hZW.eq_of_nhds]

private theorem divergenceUpper_congr {gamma eta : SpatialField} {x : Point}
    (h : gamma =ᶠ[𝓝 x] eta) (X : VectorField) :
    divergenceUpper gamma X x = divergenceUpper eta X x := by
  have hc (a b c : SpatialIndex) : connection3 gamma x a b c = connection3 eta x a b c :=
    congrArg (fun C : SpatialIndex → SpatialIndex → SpatialIndex → ℂ => C a b c)
      ((connection3_germ h).eq_of_nhds)
  simp only [divergenceUpper, hc]

theorem conformalKilling_congr {gamma eta : SpatialField} {x : Point}
    (h : gamma =ᶠ[𝓝 x] eta) (X : VectorField) :
    conformalKilling gamma X x = conformalKilling eta X x := by
  have hl := lowerField_germ h X
  funext i j
  simp only [conformalKilling, covariantLower_congr h hl, divergenceUpper_congr h X,
    h.eq_of_nhds]

theorem conformalKilling_germ {gamma eta : SpatialField} {x : Point}
    (h : gamma =ᶠ[𝓝 x] eta) (X : VectorField) :
    conformalKilling gamma X =ᶠ[𝓝 x] conformalKilling eta X := by
  filter_upwards [h.eventuallyEq_nhds] with y hy
  exact conformalKilling_congr hy X

private theorem covariantTwo_congr {gamma eta : SpatialField}
    {T S : Point → SpatialMatrix} {x : Point}
    (h : gamma =ᶠ[𝓝 x] eta) (hTS : T =ᶠ[𝓝 x] S) (b c a : SpatialIndex) :
    covariantTwo gamma T x b c a = covariantTwo eta S x b c a := by
  have hd := partial_congr (hTS.mono (fun y hy => congrArg (fun A => A c a) hy)) b
  have hc (a b c : SpatialIndex) : connection3 gamma x a b c = connection3 eta x a b c :=
    congrArg (fun C : SpatialIndex → SpatialIndex → SpatialIndex → ℂ => C a b c)
      ((connection3_germ h).eq_of_nhds)
  simp only [covariantTwo, hd, hc, hTS.eq_of_nhds]

theorem raisedDivL_congr {gamma eta : SpatialField} {x : Point}
    (h : gamma =ᶠ[𝓝 x] eta) (X : VectorField) : raisedDivL gamma X x = raisedDivL eta X x := by
  have hL := conformalKilling_germ h X
  funext i
  simp only [raisedDivL, h.eq_of_nhds, covariantTwo_congr h hL]

theorem raisedDivTensor_congr {gamma eta : SpatialField} {x : Point}
    (h : gamma =ᶠ[𝓝 x] eta) (T : Point → SpatialMatrix) :
    raisedDivTensor gamma T x = raisedDivTensor eta T x := by
  have hc (a b c : SpatialIndex) : connection3 gamma x a b c = connection3 eta x a b c :=
    congrArg (fun C : SpatialIndex → SpatialIndex → SpatialIndex → ℂ => C a b c)
      ((connection3_germ h).eq_of_nhds)
  funext i
  simp only [raisedDivTensor, covariantTwo, h.eq_of_nhds, hc]

private theorem spatialCurvature_congr {gamma eta : SpatialField} {x : Point}
    (h : gamma =ᶠ[𝓝 x] eta) (a b c d : SpatialIndex) :
    GaussianSpatialEvolution.spatialRaisedCurvature gamma x a b c d =
      GaussianSpatialEvolution.spatialRaisedCurvature eta x a b c d := by
  have hc (a b c : SpatialIndex) : connection3 gamma x a b c = connection3 eta x a b c :=
    congrArg (fun C : SpatialIndex → SpatialIndex → SpatialIndex → ℂ => C a b c)
      ((connection3_germ h).eq_of_nhds)
  have hd (i j k l : SpatialIndex) :
      spatialPartial i (fun y => connection3 gamma y j k l) x =
        spatialPartial i (fun y => connection3 eta y j k l) x :=
    partial_congr ((connection3_germ h).mono
      (fun y hy => congrArg (fun A => A j k l) hy)) i
  change spatialPartial a (fun y => connection3 gamma y b c d) x -
      spatialPartial b (fun y => connection3 gamma y a c d) x +
      (∑ n : SpatialIndex, (connection3 gamma x a n d * connection3 gamma x b c n -
        connection3 gamma x b n d * connection3 gamma x a c n)) = _
  change _ = spatialPartial a (fun y => connection3 eta y b c d) x -
      spatialPartial b (fun y => connection3 eta y a c d) x +
      (∑ n : SpatialIndex, (connection3 eta x a n d * connection3 eta x b c n -
        connection3 eta x b n d * connection3 eta x a c n))
  rw [hd, hd]
  simp only [hc]

theorem spatialRic_congr {gamma eta : SpatialField} {x : Point}
    (h : gamma =ᶠ[𝓝 x] eta) :
    GaussianSpatialEvolution.spatialRic gamma x = GaussianSpatialEvolution.spatialRic eta x := by
  funext i j
  unfold GaussianSpatialEvolution.spatialRic
  exact Finset.sum_congr rfl (fun a _ => spatialCurvature_congr h a i j a)

private theorem spatialScalar_congr {gamma eta : SpatialField} {x : Point}
    (h : gamma =ᶠ[𝓝 x] eta) : spatialScalar gamma x = spatialScalar eta x := by
  simp only [spatialScalar, h.eq_of_nhds, spatialRic_congr h]

private theorem spatialLaplacian_congr {gamma eta : SpatialField} {x : Point}
    (h : gamma =ᶠ[𝓝 x] eta) (phi : Point → ℂ) :
    spatialLaplacian gamma phi x = spatialLaplacian eta phi x := by
  have hc (a b c : SpatialIndex) : connection3 gamma x a b c = connection3 eta x a b c :=
    congrArg (fun C : SpatialIndex → SpatialIndex → SpatialIndex → ℂ => C a b c)
      ((connection3_germ h).eq_of_nhds)
  simp only [spatialLaplacian, h.eq_of_nhds, hc]

theorem actualQ_congr {gamma eta : SpatialField} {x : Point}
    (h : gamma =ᶠ[𝓝 x] eta) (Sigma : Point → SpatialMatrix) (X : VectorField) :
    actualQ gamma Sigma X x = actualQ eta Sigma X x := by
  simp only [actualQ, bilinearSquare, h.eq_of_nhds, conformalKilling_congr h X]

theorem scalarConstraint_congr {gamma eta : SpatialField} {x : Point}
    (h : gamma =ᶠ[𝓝 x] eta) (Sigma : Point → SpatialMatrix) (X : VectorField)
    (phi : Point → ℂ) (Lambda : ℂ) :
    scalarConstraint gamma Sigma X phi Lambda x = scalarConstraint eta Sigma X phi Lambda x := by
  simp only [scalarConstraint, spatialLaplacian_congr h phi, spatialScalar_congr h,
    actualQ_congr h Sigma X]

/-- Actual LHS values, including the negative source divergence, are preserved. -/
theorem raw_constraint_values_congr {gamma eta : SpatialField} {x : Point}
    (h : gamma =ᶠ[𝓝 x] eta) (Sigma : Point → SpatialMatrix) (X : VectorField)
    (phi : Point → ℂ) (Lambda : ℂ) :
    raisedDivL gamma X x = raisedDivL eta X x ∧
      raisedDivTensor gamma Sigma x = raisedDivTensor eta Sigma x ∧
      scalarConstraint gamma Sigma X phi Lambda x = scalarConstraint eta Sigma X phi Lambda x :=
  ⟨raisedDivL_congr h X, raisedDivTensor_congr h Sigma, scalarConstraint_congr h Sigma X phi Lambda⟩

/-- The old point theorem, with global symmetry replaced by a local metric germ.
All analytic-data and ordinary unit assumptions are unchanged. -/
theorem actual_constraints_iff_first_order_of_localSymmetry (gamma : SpatialField)
    (Sigma : Point → SpatialMatrix) (X : VectorField) (phi : Point → ℂ)
    (Lambda : ℂ) (x : Point)
    (hLocalSym : ∀ᶠ y in 𝓝 x, ∀ i j, gamma y i j = gamma y j i)
    (hgamma : ∀ i j, AnalyticAt ℂ (fun y => gamma y i j) x) (hdet : (gamma x).det ≠ 0)
    (h0 : (gamma x)⁻¹ 0 0 ≠ 0) (hX : ∀ k, AnalyticAt ℂ (fun y => X y k) x)
    (hphi : AnalyticAt ℂ phi x) (hphi0 : phi x ≠ 0)
    (hSigma : ∀ i j, AnalyticAt ℂ (fun y => Sigma y i j) x) :
    (raisedDivL gamma X x = -raisedDivTensor gamma Sigma x ∧
      scalarConstraint gamma Sigma X phi Lambda x = 0) ↔
      actualNormal (value X phi) x = rhs gamma Sigma Lambda x
        (actualState (value X phi) x, actualTangent (value X phi) x) := by
  let G : SpatialField := symmetrize (fun _ : Unit => gamma) ()
  have hGsym : ∀ y i j, G y i j = G y j i := symmetrize_symmetric (fun _ : Unit => gamma) ()
  have he : G =ᶠ[𝓝 x] gamma := by
    filter_upwards [hLocalSym] with y hy
    funext i j
    change (gamma y i j + gamma y j i) / (2 : ℂ) = gamma y i j
    rw [hy i j]
    ring
  have hG (i j : SpatialIndex) : AnalyticAt ℂ (fun y => G y i j) x := by
    simpa only [G, symmetrize] using
      ((hgamma i j).fun_add (hgamma j i)).div_const (c := (2 : ℂ))
  have hd : (G x).det ≠ 0 := by rw [he.eq_of_nhds]; exact hdet
  have hn : (G x)⁻¹ 0 0 ≠ 0 := by rw [he.eq_of_nhds]; exact h0
  have hEq := actual_constraints_iff_first_order G Sigma X phi Lambda x
    hGsym hG hd hn hX hphi hphi0 hSigma
  have hL := raisedDivL_congr he X
  have hS := raisedDivTensor_congr he Sigma
  have hC := scalarConstraint_congr he Sigma X phi Lambda
  have hR := ActualConstraintLocalSymmetryBridge.rhs_congr he Sigma Lambda
    (actualState (value X phi) x, actualTangent (value X phi) x)
  simpa only [hL, hS, hC, hR] using hEq

section Joint

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℂ P]

private theorem joint_germ_slices {gamma eta : P → SpatialField} {u : CoefficientBase P}
    (h : (fun v : CoefficientBase P => gamma v.1 v.2) =ᶠ[𝓝 u]
      (fun v : CoefficientBase P => eta v.1 v.2)) :
    ∀ᶠ v in 𝓝 u, gamma v.1 =ᶠ[𝓝 v.2] eta v.1 := by
  filter_upwards [h.eventuallyEq_nhds] with v hv
  have ht : Tendsto (fun x : Point => (v.1, x)) (𝓝 v.2) (𝓝 v) :=
    (show AnalyticAt ℂ (fun x : Point => (v.1, x)) v.2 from
      analyticAt_const.prod analyticAt_id).continuousAt.tendsto
  exact hv.comp_tendsto ht

/-- One base neighborhood works for every actual field input; it is not an
intersection of neighborhoods chosen separately for each X or phi. -/
theorem joint_raw_constraint_values_germ {gamma eta : P → SpatialField} {u : CoefficientBase P}
    (h : (fun v : CoefficientBase P => gamma v.1 v.2) =ᶠ[𝓝 u]
      (fun v : CoefficientBase P => eta v.1 v.2)) :
    ∀ᶠ v in 𝓝 u, ∀ (Sigma : Point → SpatialMatrix) (X : VectorField)
      (phi : Point → ℂ) (Lambda : ℂ),
      raisedDivL (gamma v.1) X v.2 = raisedDivL (eta v.1) X v.2 ∧
        raisedDivTensor (gamma v.1) Sigma v.2 = raisedDivTensor (eta v.1) Sigma v.2 ∧
        scalarConstraint (gamma v.1) Sigma X phi Lambda v.2 =
          scalarConstraint (eta v.1) Sigma X phi Lambda v.2 := by
  filter_upwards [joint_germ_slices h] with v hv
  intro Sigma X phi Lambda
  exact raw_constraint_values_congr hv Sigma X phi Lambda

/-- A joint symmetry germ restricts to the old point-data assumptions without
claiming joint regularity from those point assumptions. -/
theorem actual_constraints_iff_first_order_of_jointLocalSymmetry
    (gamma : P → SpatialField) (Sigma : P → Point → SpatialMatrix)
    (X : P → VectorField) (phi : P → Point → ℂ) (Lambda : ℂ) (u : CoefficientBase P)
    (hLocalSym : ∀ᶠ v in 𝓝 u, ∀ i j, gamma v.1 v.2 i j = gamma v.1 v.2 j i)
    (hgamma : ∀ i j, AnalyticAt ℂ (fun y => gamma u.1 y i j) u.2)
    (hdet : (gamma u.1 u.2).det ≠ 0) (h0 : (gamma u.1 u.2)⁻¹ 0 0 ≠ 0)
    (hX : ∀ k, AnalyticAt ℂ (fun y => X u.1 y k) u.2)
    (hphi : AnalyticAt ℂ (phi u.1) u.2) (hphi0 : phi u.1 u.2 ≠ 0)
    (hSigma : ∀ i j, AnalyticAt ℂ (fun y => Sigma u.1 y i j) u.2) :
    (raisedDivL (gamma u.1) (X u.1) u.2 = -raisedDivTensor (gamma u.1) (Sigma u.1) u.2 ∧
      scalarConstraint (gamma u.1) (Sigma u.1) (X u.1) (phi u.1) Lambda u.2 = 0) ↔
      actualNormal (value (X u.1) (phi u.1)) u.2 = rhs (gamma u.1) (Sigma u.1) Lambda u.2
        (actualState (value (X u.1) (phi u.1)) u.2, actualTangent (value (X u.1) (phi u.1)) u.2) := by
  have ht : Tendsto (fun x : Point => (u.1, x)) (𝓝 u.2) (𝓝 u) :=
    (show AnalyticAt ℂ (fun x : Point => (u.1, x)) u.2 from
      analyticAt_const.prod analyticAt_id).continuousAt.tendsto
  exact actual_constraints_iff_first_order_of_localSymmetry (gamma u.1) (Sigma u.1)
    (X u.1) (phi u.1) Lambda u.2 (ht.eventually hLocalSym)
    hgamma hdet h0 hX hphi hphi0 hSigma

/-- A genuine common original-norm ball of units and local raw-constraint
equivalence, constructed from joint analytic data and joint local symmetry. -/
theorem exists_common_local_equivalence_ball (gamma : P → SpatialField)
    (Sigma : P → Point → SpatialMatrix) (X : P → VectorField) (phi : P → Point → ℂ)
    (Lambda : ℂ) (u : CoefficientBase P) (rMax : ℝ) (hrMax : 0 < rMax)
    (hLocalSym : ∀ᶠ v in 𝓝 u, ∀ i j, gamma v.1 v.2 i j = gamma v.1 v.2 j i)
    (hgamma : ∀ i j, AnalyticAt ℂ (fun v : CoefficientBase P => gamma v.1 v.2 i j) u)
    (hdet : (gamma u.1 u.2).det ≠ 0) (h0 : (gamma u.1 u.2)⁻¹ 0 0 ≠ 0)
    (hX : ∀ k, AnalyticAt ℂ (fun v : CoefficientBase P => X v.1 v.2 k) u)
    (hphi : AnalyticAt ℂ (fun v : CoefficientBase P => phi v.1 v.2) u)
    (hphi0 : phi u.1 u.2 ≠ 0)
    (hSigma : ∀ i j, AnalyticAt ℂ (fun v : CoefficientBase P => Sigma v.1 v.2 i j) u) :
    ∃ r : ℝ, 0 < r ∧ r ≤ rMax ∧ ∀ v ∈ Metric.ball u r,
      (gamma v.1 v.2).det ≠ 0 ∧ (symmetrize gamma v.1 v.2).det ≠ 0 ∧
      (gamma v.1 v.2)⁻¹ 0 0 ≠ 0 ∧ (symmetrize gamma v.1 v.2)⁻¹ 0 0 ≠ 0 ∧
      phi v.1 v.2 ≠ 0 ∧
      raisedDivL (symmetrize gamma v.1) (X v.1) v.2 = raisedDivL (gamma v.1) (X v.1) v.2 ∧
      raisedDivTensor (symmetrize gamma v.1) (Sigma v.1) v.2 =
        raisedDivTensor (gamma v.1) (Sigma v.1) v.2 ∧
      scalarConstraint (symmetrize gamma v.1) (Sigma v.1) (X v.1) (phi v.1) Lambda v.2 =
        scalarConstraint (gamma v.1) (Sigma v.1) (X v.1) (phi v.1) Lambda v.2 ∧
      (∀ (L : ℂ) (Z : Payload), rhs (symmetrize gamma v.1) (Sigma v.1) L v.2 Z =
        rhs (gamma v.1) (Sigma v.1) L v.2 Z) ∧
      ((raisedDivL (gamma v.1) (X v.1) v.2 = -raisedDivTensor (gamma v.1) (Sigma v.1) v.2 ∧
        scalarConstraint (gamma v.1) (Sigma v.1) (X v.1) (phi v.1) Lambda v.2 = 0) ↔
        actualNormal (value (X v.1) (phi v.1)) v.2 = rhs (gamma v.1) (Sigma v.1) Lambda v.2
          (actualState (value (X v.1) (phi v.1)) v.2,
            actualTangent (value (X v.1) (phi v.1)) v.2)) := by
  have he := symmetrize_germ gamma hLocalSym
  have he0 := he.eq_of_nhds
  have hd : (symmetrize gamma u.1 u.2).det ≠ 0 := by rw [he0]; exact hdet
  have hn : (symmetrize gamma u.1 u.2)⁻¹ 0 0 ≠ 0 := by rw [he0]; exact h0
  have hu := eventually_joint_normal_units gamma hgamma hdet h0
  have hs := eventually_joint_normal_units (symmetrize gamma)
    (analyticAt_symmetrize_component gamma hgamma) hd hn
  have hp := hphi.continuousAt.eventually_ne hphi0
  have hg : ∀ᶠ v in 𝓝 u, ∀ i j,
      AnalyticAt ℂ (fun w : CoefficientBase P => gamma w.1 w.2 i j) v :=
    eventually_all.2 (fun i => eventually_all.2 (fun j => (hgamma i j).eventually_analyticAt))
  have hx : ∀ᶠ v in 𝓝 u, ∀ k,
      AnalyticAt ℂ (fun w : CoefficientBase P => X w.1 w.2 k) v :=
    eventually_all.2 (fun k => (hX k).eventually_analyticAt)
  have ht : ∀ᶠ v in 𝓝 u, ∀ i j,
      AnalyticAt ℂ (fun w : CoefficientBase P => Sigma w.1 w.2 i j) v :=
    eventually_all.2 (fun i => eventually_all.2 (fun j => (hSigma i j).eventually_analyticAt))
  have hgood : ∀ᶠ v in 𝓝 u,
      (gamma v.1 v.2).det ≠ 0 ∧ (symmetrize gamma v.1 v.2).det ≠ 0 ∧
      (gamma v.1 v.2)⁻¹ 0 0 ≠ 0 ∧ (symmetrize gamma v.1 v.2)⁻¹ 0 0 ≠ 0 ∧
      phi v.1 v.2 ≠ 0 ∧
      raisedDivL (symmetrize gamma v.1) (X v.1) v.2 = raisedDivL (gamma v.1) (X v.1) v.2 ∧
      raisedDivTensor (symmetrize gamma v.1) (Sigma v.1) v.2 =
        raisedDivTensor (gamma v.1) (Sigma v.1) v.2 ∧
      scalarConstraint (symmetrize gamma v.1) (Sigma v.1) (X v.1) (phi v.1) Lambda v.2 =
        scalarConstraint (gamma v.1) (Sigma v.1) (X v.1) (phi v.1) Lambda v.2 ∧
      (∀ (L : ℂ) (Z : Payload), rhs (symmetrize gamma v.1) (Sigma v.1) L v.2 Z =
        rhs (gamma v.1) (Sigma v.1) L v.2 Z) ∧
      ((raisedDivL (gamma v.1) (X v.1) v.2 = -raisedDivTensor (gamma v.1) (Sigma v.1) v.2 ∧
        scalarConstraint (gamma v.1) (Sigma v.1) (X v.1) (phi v.1) Lambda v.2 = 0) ↔
        actualNormal (value (X v.1) (phi v.1)) v.2 = rhs (gamma v.1) (Sigma v.1) Lambda v.2
          (actualState (value (X v.1) (phi v.1)) v.2,
            actualTangent (value (X v.1) (phi v.1)) v.2)) := by
    filter_upwards [hu, hs, hp, hg, hx, ht, hphi.eventually_analyticAt,
      hLocalSym.eventually_nhds, joint_raw_constraint_values_germ he,
      ActualConstraintLocalSymmetryBridge.joint_rhs_germ he Sigma]
      with v hu hs hp hg hx ht hf hsym hraw hrhs
    have hi : AnalyticAt ℂ (fun x : Point => (v.1, x)) v.2 := analyticAt_const.prod analyticAt_id
    have hvalues := hraw (Sigma v.1) (X v.1) (phi v.1) Lambda
    have hgammaAt (i j : SpatialIndex) : AnalyticAt ℂ (fun y : Point => gamma v.1 y i j) v.2 := by
      have h := (hg i j).comp (f := fun y : Point => (v.1, y)) hi
      simpa only [Function.comp_def] using! h
    have hXAt (k : SpatialIndex) : AnalyticAt ℂ (fun y : Point => X v.1 y k) v.2 := by
      have h := (hx k).comp (f := fun y : Point => (v.1, y)) hi
      simpa only [Function.comp_def] using! h
    have hphiAt : AnalyticAt ℂ (phi v.1) v.2 := by
      have h := hf.comp (f := fun y : Point => (v.1, y)) hi
      simpa only [Function.comp_def] using! h
    have hSigmaAt (i j : SpatialIndex) : AnalyticAt ℂ (fun y : Point => Sigma v.1 y i j) v.2 := by
      have h := (ht i j).comp (f := fun y : Point => (v.1, y)) hi
      simpa only [Function.comp_def] using! h
    refine ⟨hu.1, hs.1, hu.2, hs.2, hp, hvalues.1, hvalues.2.1, hvalues.2.2, hrhs, ?_⟩
    exact actual_constraints_iff_first_order_of_jointLocalSymmetry gamma Sigma X phi Lambda v
      hsym hgammaAt hu.1 hu.2 hXAt hphiAt hp hSigmaAt
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp hgood
  refine ⟨min r rMax, lt_min hr hrMax, min_le_right r rMax, ?_⟩
  intro v hv
  exact hball (Metric.ball_subset_ball (min_le_left r rMax) hv)

/-- The actual fields supply the actual State16 value and tangential jets. -/
def actualJointMap (X : P → VectorField) (phi : P → Point → ℂ) (Lambda : ℂ)
    (v : CoefficientBase P) : Joint P :=
  ((v, Lambda), (actualState (value (X v.1) (phi v.1)) v.2,
    actualTangent (value (X v.1) (phi v.1)) v.2))

theorem analyticAt_actualJointMap (X : P → VectorField) (phi : P → Point → ℂ)
    (Lambda : ℂ) (u : CoefficientBase P)
    (hX : ∀ k, AnalyticAt ℂ (fun v : CoefficientBase P => X v.1 v.2 k) u)
    (hphi : AnalyticAt ℂ (fun v : CoefficientBase P => phi v.1 v.2) u) :
    AnalyticAt ℂ (actualJointMap X phi Lambda) u := by
  have hv (c : Component) :
      AnalyticAt ℂ (fun v : CoefficientBase P => value (X v.1) (phi v.1) v.2 c) u := by
    cases c with
    | inl k => exact hX k
    | inr t => cases t; exact hphi
  have hs (r : StateRow) (c : Component) :
      AnalyticAt ℂ (fun v : CoefficientBase P =>
        actualState (value (X v.1) (phi v.1)) v.2 r c) u := by
    cases r with
    | none => exact hv c
    | some a => exact analyticAt_joint_spatialPartial (hv c) a
  have hState : AnalyticAt ℂ (fun v : CoefficientBase P =>
      actualState (value (X v.1) (phi v.1)) v.2) u :=
    AnalyticAt.pi (fun r => AnalyticAt.pi (fun c => hs r c))
  have hTangent : AnalyticAt ℂ (fun v : CoefficientBase P =>
      actualTangent (value (X v.1) (phi v.1)) v.2) u := by
    apply AnalyticAt.pi
    intro i
    apply AnalyticAt.pi
    intro r
    apply AnalyticAt.pi
    intro c
    exact analyticAt_joint_spatialPartial (hs r c) i.succ
  exact (analyticAt_id.prod analyticAt_const).prod (hState.prod hTangent)

/-- The common raw-constraint ball also maps into a prescribed positive
State16 joint-domain ball, using the actual analytic jet map. -/
theorem exists_common_equivalence_ball_in_joint_domain (gamma : P → SpatialField)
    (Sigma : P → Point → SpatialMatrix) (X : P → VectorField) (phi : P → Point → ℂ)
    (Lambda : ℂ) (u : CoefficientBase P) (rMax rho : ℝ) (hrMax : 0 < rMax) (hrho : 0 < rho)
    (hLocalSym : ∀ᶠ v in 𝓝 u, ∀ i j, gamma v.1 v.2 i j = gamma v.1 v.2 j i)
    (hgamma : ∀ i j, AnalyticAt ℂ (fun v : CoefficientBase P => gamma v.1 v.2 i j) u)
    (hdet : (gamma u.1 u.2).det ≠ 0) (h0 : (gamma u.1 u.2)⁻¹ 0 0 ≠ 0)
    (hX : ∀ k, AnalyticAt ℂ (fun v : CoefficientBase P => X v.1 v.2 k) u)
    (hphi : AnalyticAt ℂ (fun v : CoefficientBase P => phi v.1 v.2) u)
    (hphi0 : phi u.1 u.2 ≠ 0)
    (hSigma : ∀ i j, AnalyticAt ℂ (fun v : CoefficientBase P => Sigma v.1 v.2 i j) u) :
    ∃ r : ℝ, 0 < r ∧ r ≤ rMax ∧ ∀ v ∈ Metric.ball u r,
      actualJointMap X phi Lambda v ∈ Metric.ball (actualJointMap X phi Lambda u) rho ∧
      (gamma v.1 v.2).det ≠ 0 ∧ (symmetrize gamma v.1 v.2).det ≠ 0 ∧
      (gamma v.1 v.2)⁻¹ 0 0 ≠ 0 ∧ (symmetrize gamma v.1 v.2)⁻¹ 0 0 ≠ 0 ∧
      phi v.1 v.2 ≠ 0 ∧
      raisedDivL (symmetrize gamma v.1) (X v.1) v.2 = raisedDivL (gamma v.1) (X v.1) v.2 ∧
      raisedDivTensor (symmetrize gamma v.1) (Sigma v.1) v.2 =
        raisedDivTensor (gamma v.1) (Sigma v.1) v.2 ∧
      scalarConstraint (symmetrize gamma v.1) (Sigma v.1) (X v.1) (phi v.1) Lambda v.2 =
        scalarConstraint (gamma v.1) (Sigma v.1) (X v.1) (phi v.1) Lambda v.2 ∧
      (∀ (L : ℂ) (Z : Payload), rhs (symmetrize gamma v.1) (Sigma v.1) L v.2 Z =
        rhs (gamma v.1) (Sigma v.1) L v.2 Z) ∧
      ((raisedDivL (gamma v.1) (X v.1) v.2 = -raisedDivTensor (gamma v.1) (Sigma v.1) v.2 ∧
        scalarConstraint (gamma v.1) (Sigma v.1) (X v.1) (phi v.1) Lambda v.2 = 0) ↔
        actualNormal (value (X v.1) (phi v.1)) v.2 = rhs (gamma v.1) (Sigma v.1) Lambda v.2
          (actualState (value (X v.1) (phi v.1)) v.2,
            actualTangent (value (X v.1) (phi v.1)) v.2)) := by
  obtain ⟨rA, hrA, hleA, hA⟩ := exists_common_local_equivalence_ball gamma Sigma X phi Lambda u
    rMax hrMax hLocalSym hgamma hdet h0 hX hphi hphi0 hSigma
  have hn : ∀ᶠ v in 𝓝 u,
      actualJointMap X phi Lambda v ∈ Metric.ball (actualJointMap X phi Lambda u) rho :=
    (analyticAt_actualJointMap X phi Lambda u hX hphi).continuousAt.tendsto.eventually
      (Metric.ball_mem_nhds (actualJointMap X phi Lambda u) hrho)
  obtain ⟨rB, hrB, hB⟩ := Metric.eventually_nhds_iff.mp hn
  refine ⟨min rA rB, lt_min hrA hrB, (min_le_left rA rB).trans hleA, ?_⟩
  intro v hv
  exact ⟨hB (Metric.ball_subset_ball (min_le_right rA rB) hv),
    hA v (Metric.ball_subset_ball (min_le_left rA rB) hv)⟩

end Joint

end ProjectiveTwistorEinsteinGerms.ActualConstraintLocalLHSBridge


namespace ProjectiveTwistorEinsteinGerms.ActualConstraintGradientLinearData

open FixedTangent PlaneWaves CoordinateFields CKConstraintNormal
open GaussianCoordinateResidual GaussianCoordinateConnection ActualConstraintPrincipal
open ActualConstraintJets ActualScalarConstraintNormal ActualConstraintFirstOrderSystem
open ActualConstraintFiniteCKAdapter
open scoped BigOperators Topology

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℂ P]

private abbrev Source (P : Type*) := (CKBase P × ℂ) × FiniteState

private def gradientBasis (a : Fin 2) (j : Fin 16) : FiniteTangent :=
  Pi.single a (Pi.single j (1 : ℂ))

/-- The same actual shifted RHS at zero gradient. Gaussian t and Lambda
remain source parameters;normal z and both tangent coordinates remain too. -/
def sourceF0 (gamma : P → SpatialField) (Sigma : P → Point → SpatialMatrix)
    (B : ProfileBase P → State) (s : (CKBase P × ℂ) × FiniteState) : FiniteState :=
  finiteShiftedRhs gamma Sigma s.1.2 B s.1.1 (s.2, 0)

/-- Literal basis columns of the computed actual highest-gradient CLM.
This function's domain has state/time/base parameters and NO gradient input. -/
def sourceA (gamma : P → SpatialField) (s : (CKBase P × ℂ) × FiniteState)
    (i j : Fin 16) (a : Fin 2) : ℂ :=
  finiteHighestCLM (gamma s.1.1.1.1)
    (ckPoint s.1.1.1.2 s.1.1.2.1 s.1.1.2.2)
    (Pi.single a (Pi.single j (1 : ℂ))) i

private theorem gradient_expansion (V : FiniteTangent) :
    V = ∑ a : Fin 2, ∑ j : Fin 16, V a j • gradientBasis a j := by
  classical
  funext a j
  simp only [Finset.sum_apply, Pi.smul_apply, gradientBasis, Pi.single_apply,
    smul_eq_mul]
  fin_cases a <;> simp [Pi.single_apply, mul_ite]

private theorem linear_columns (H : FiniteTangent →L[ℂ] FiniteState)
    (V : FiniteTangent) (i : Fin 16) :
    H V i = ∑ j : Fin 16, ∑ a : Fin 2, H (gradientBasis a j) i * V a j := by
  classical
  calc
    _ = H (∑ a : Fin 2, ∑ j : Fin 16, V a j • gradientBasis a j) i :=
      congrArg (fun W => H W i) (gradient_expansion V)
    _ = ∑ a : Fin 2, ∑ j : Fin 16, V a j * H (gradientBasis a j) i := by
      simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro a _
      exact mul_comm _ _

private theorem actual_affine_expansion
    (gamma : P → SpatialField) (Sigma : P → Point → SpatialMatrix)
    (B : ProfileBase P → State) (s : Source P) (V : FiniteTangent) (i : Fin 16) :
    finiteShiftedRhs gamma Sigma s.1.2 B s.1.1 (s.2, V) i =
      sourceF0 gamma Sigma B s i +
        ∑ j : Fin 16, ∑ a : Fin 2, sourceA gamma s i j a * V a j := by
  have h := congrArg (fun W : FiniteState => W i)
    (finite_shifted_rhs_affine gamma Sigma s.1.2 B s.1.1 s.2 V)
  calc
    _ = sourceF0 gamma Sigma B s i +
        finiteHighestCLM (gamma s.1.1.1.1)
          (ckPoint s.1.1.1.2 s.1.1.2.1 s.1.1.2.2) V i := by
      simpa only [sourceF0, Pi.add_apply] using h
    _ = _ := by
      simpa only [sourceA, gradientBasis] using congrArg (fun z => sourceF0 gamma Sigma B s i + z)
        (linear_columns (finiteHighestCLM (gamma s.1.1.1.1)
          (ckPoint s.1.1.1.2 s.1.1.2.1 s.1.1.2.2)) V i)

private theorem sourceA_difference
    (gamma : P → SpatialField) (Sigma : P → Point → SpatialMatrix)
    (B : ProfileBase P → State) (s : Source P) (i j : Fin 16) (a : Fin 2) :
    sourceA gamma s i j a =
      finiteShiftedRhs gamma Sigma s.1.2 B s.1.1 (s.2, gradientBasis a j) i -
        sourceF0 gamma Sigma B s i := by
  have h := congrArg (fun W : FiniteState => W i)
    (finite_shifted_rhs_affine gamma Sigma s.1.2 B s.1.1 s.2 (gradientBasis a j))
  have hs : finiteShiftedRhs gamma Sigma s.1.2 B s.1.1
      (s.2, gradientBasis a j) i = sourceF0 gamma Sigma B s i + sourceA gamma s i j a := by
    simpa only [sourceF0, sourceA, gradientBasis, Pi.add_apply] using h
  apply (eq_sub_iff_add_eq).2
  exact (add_comm _ _).trans hs.symm

private def gradientLift (V : FiniteTangent) (s : Source P) : FiniteJoint P :=
  (s.1, (s.2, V))

private def fixedGradient (gamma : P → SpatialField) (Sigma : P → Point → SpatialMatrix)
    (B : ProfileBase P → State) (V : FiniteTangent) (s : Source P) : FiniteState :=
  finiteShiftedRhs gamma Sigma s.1.2 B s.1.1 (s.2, V)

private theorem analytic_fixed_gradient
    (gamma : P → SpatialField) (Sigma : P → Point → SpatialMatrix)
    (B : ProfileBase P → State) (s : Source P) (V : FiniteTangent)
    (hB : AnalyticAt ℂ B (s.1.1.1, s.1.1.2.2))
    (hsym : ∀ q x i j, gamma q x i j = gamma q x j i)
    (hgamma : ∀ i j, AnalyticAt ℂ (fun v : CoefficientBase P => gamma v.1 v.2 i j)
      (chartCoefficientCLM s.1.1))
    (hdet : (gamma (chartCoefficientCLM s.1.1).1
      (chartCoefficientCLM s.1.1).2).det ≠ 0)
    (h0 : (gamma (chartCoefficientCLM s.1.1).1
      (chartCoefficientCLM s.1.1).2)⁻¹ 0 0 ≠ 0)
    (hSigma : ∀ i j, AnalyticAt ℂ (fun v : CoefficientBase P => Sigma v.1 v.2 i j)
      (chartCoefficientCLM s.1.1))
    (hphi : (extendProfile B s.1.1 + decodeStateCLM s.2) none (.inr ()) ≠ 0) :
    AnalyticAt ℂ (fixedGradient gamma Sigma B V) s := by
  have hbase : (finiteJointCLM (gradientLift V s)).1.1 = s.1.1 := rfl
  have hpoint : (chartMap (finiteJointCLM (gradientLift V s))).1.1 =
      chartCoefficientCLM s.1.1 := rfl
  have hstate : (finiteJointCLM (gradientLift V s)).2.1 = decodeStateCLM s.2 := rfl
  have hr := analyticAt_finite_shifted_rhs gamma Sigma B (gradientLift V s)
    (by simpa only [hbase] using hB) hsym
    (by simpa only [hpoint] using hgamma)
    (by simpa only [hpoint] using hdet)
    (by simpa only [hpoint] using h0)
    (by simpa only [hpoint] using hSigma)
    (by simpa only [hbase, hstate] using hphi)
  have hLift : AnalyticAt ℂ (gradientLift (P := P) V) s := by
    exact analyticAt_fst.prod (analyticAt_snd.prod analyticAt_const)
  simpa only [gradientLift, fixedGradient, Function.comp_def] using!
    hr.comp (f := gradientLift (P := P) V) hLift

/-- Literal F0/A reconstruct the actual full-gradient shifted RHS everywhere.
At the stated actual metric/profile/unit point they are analytic on their
gradient-free native source. Analyticity of an operator family is not input. -/
theorem actual_gradient_linear_data
    (gamma : P → SpatialField) (Sigma : P → Point → SpatialMatrix)
    (B : ProfileBase P → State) (s : (CKBase P × ℂ) × FiniteState)
    (hB : AnalyticAt ℂ B (s.1.1.1, s.1.1.2.2))
    (hsym : ∀ q x i j, gamma q x i j = gamma q x j i)
    (hgamma : ∀ i j, AnalyticAt ℂ (fun v : CoefficientBase P => gamma v.1 v.2 i j)
      (chartCoefficientCLM s.1.1))
    (hdet : (gamma (chartCoefficientCLM s.1.1).1
      (chartCoefficientCLM s.1.1).2).det ≠ 0)
    (h0 : (gamma (chartCoefficientCLM s.1.1).1
      (chartCoefficientCLM s.1.1).2)⁻¹ 0 0 ≠ 0)
    (hSigma : ∀ i j, AnalyticAt ℂ (fun v : CoefficientBase P => Sigma v.1 v.2 i j)
      (chartCoefficientCLM s.1.1))
    (hphi : (extendProfile B s.1.1 + decodeStateCLM s.2) none (.inr ()) ≠ 0) :
    (∀ (w : (CKBase P × ℂ) × FiniteState) (V : FiniteTangent) (i : Fin 16),
      finiteShiftedRhs gamma Sigma w.1.2 B w.1.1 (w.2, V) i =
        sourceF0 gamma Sigma B w i +
          ∑ j : Fin 16, ∑ a : Fin 2, sourceA gamma w i j a * V a j) ∧
    AnalyticAt ℂ (sourceF0 gamma Sigma B) s ∧
    ∀ i j a, AnalyticAt ℂ (fun w => sourceA gamma w i j a) s := by
  have hFixed (V : FiniteTangent) : AnalyticAt ℂ (fixedGradient gamma Sigma B V) s :=
    analytic_fixed_gradient gamma Sigma B s V hB hsym hgamma hdet h0 hSigma hphi
  have hF0 : AnalyticAt ℂ (sourceF0 gamma Sigma B) s := by
    have h := hFixed 0
    have hfun : fixedGradient gamma Sigma B 0 = sourceF0 gamma Sigma B := by
      funext w
      rfl
    rw [hfun] at h
    exact h
  refine ⟨actual_affine_expansion gamma Sigma B, hF0, ?_⟩
  intro i j a
  let L : FiniteState →L[ℂ] ℂ := ContinuousLinearMap.proj (R := ℂ) i
  have hE : AnalyticAt ℂ
      (fun w => fixedGradient gamma Sigma B (gradientBasis a j) w i) s := by
    simpa only [L, ContinuousLinearMap.proj_apply, Function.comp_def] using!
      (L.analyticAt (fixedGradient gamma Sigma B (gradientBasis a j) s)).comp
        (f := fixedGradient gamma Sigma B (gradientBasis a j)) (hFixed (gradientBasis a j))
  have hZ : AnalyticAt ℂ (fun w => sourceF0 gamma Sigma B w i) s := by
    simpa only [L, ContinuousLinearMap.proj_apply, Function.comp_def] using!
      (L.analyticAt (sourceF0 gamma Sigma B s)).comp
        (f := sourceF0 gamma Sigma B) hF0
  have hfun : (fun w : Source P => sourceA gamma w i j a) =
      (fun w => fixedGradient gamma Sigma B (gradientBasis a j) w i -
        sourceF0 gamma Sigma B w i) := by
    funext w
    exact sourceA_difference gamma Sigma B w i j a
  rw [hfun]
  simpa only [Pi.sub_apply] using! hE.sub hZ

/-- Constant candidate profile:X=0,phi=1,all three derivative rows zero.
Its identification with any particular paper datum is a separate check. -/
def unitProfile (P : Type*) : ProfileBase P → State := fun _ row c =>
  match row, c with
  | none, .inr _ => 1
  | _, _ => 0

theorem unitProfile_analytic_and_phi_unit (v : CKBase P) :
    AnalyticAt ℂ (unitProfile P) (v.1, v.2.2) ∧
    (extendProfile (unitProfile P) v + decodeStateCLM (0 : FiniteState))
      none (.inr ()) ≠ 0 := by
  constructor
  · exact analyticAt_const
  · simp [unitProfile, extendProfile, map_zero, Pi.add_apply]

end ProjectiveTwistorEinsteinGerms.ActualConstraintGradientLinearData


namespace ProjectiveTwistorEinsteinGerms.ActualConstraintFiniteParameterChart

open ActualConstraintFirstOrderSystem ActualConstraintFiniteCKAdapter
open ActualQuasilinearTaylorData FixedTangent PlaneWaves CoordinateFields
open scoped Topology

abbrev SourceIndex (q : Nat) := Option (Fin (q + 2) ⊕ Fin 2) ⊕ Fin 16
abbrev SourcePoint (q : Nat) := SourceIndex q → ℂ
abbrev ActualSource (q : Nat) := (CKBase (Fin q → ℂ) × ℂ) × FiniteState

/-- The two extra parameters are Gaussian time (0) and Lambda (1). -/
def parameterIndexEquiv (q : Nat) : Fin (q + 2) ≃ (Fin q ⊕ Fin 2) :=
  (finSumFinEquiv : Fin q ⊕ Fin 2 ≃ Fin (q + 2)).symm

def parameterSlot (q : Nat) (j : Fin q ⊕ Fin 2) : SourceIndex q :=
  Sum.inl (some (Sum.inl ((parameterIndexEquiv q).symm j)))

/-- Coordinate values of the actual gradient-free source tuple. -/
def sourceCoordinates (q : Nat) (v : ActualSource q) : SourcePoint q
  | Sum.inl none => v.1.1.2.1
  | Sum.inl (some (Sum.inl j)) =>
    match parameterIndexEquiv q j with
    | Sum.inl i => v.1.1.1.1 i
    | Sum.inr k => if k = 0 then v.1.1.1.2 else v.1.2
  | Sum.inl (some (Sum.inr a)) => v.1.1.2.2 a
  | Sum.inr i => v.2 i

def sourceInverse (q : Nat) (x : SourcePoint q) : ActualSource q :=
  let a : Fin q → ℂ := fun i => x (parameterSlot q (Sum.inl i))
  let t : ℂ := x (parameterSlot q (Sum.inr (0 : Fin 2)))
  let z : ℂ := x (Sum.inl none)
  let y : Fin 2 → ℂ := fun i => x (Sum.inl (some (Sum.inr i)))
  let Lambda : ℂ := x (parameterSlot q (Sum.inr (1 : Fin 2)))
  let u : FiniteState := fun i => x (Sum.inr i)
  ((((a, t), (z, y)), Lambda), u)

def sourceLinearEquiv (q : Nat) : ActualSource q ≃ₗ[ℂ] SourcePoint q where
  toFun := sourceCoordinates q
  invFun := sourceInverse q
  left_inv v := by
    apply Prod.ext
    · apply Prod.ext
      · apply Prod.ext
        · apply Prod.ext
          · funext i
            simp only [sourceInverse, sourceCoordinates, parameterSlot,
              Equiv.apply_symm_apply]
          · simp [sourceInverse, sourceCoordinates, parameterSlot]
        · apply Prod.ext <;> rfl
      · simp [sourceInverse, sourceCoordinates, parameterSlot]
    · rfl
  right_inv x := by
    funext s
    cases s with
    | inr i => rfl
    | inl s =>
      cases s with
      | none => rfl
      | some s =>
        cases s with
        | inr a => rfl
        | inl j =>
          cases h : parameterIndexEquiv q j with
          | inl i =>
            have hj : (parameterIndexEquiv q).symm (Sum.inl i) = j := by
              rw [← h, Equiv.symm_apply_apply]
            simp only [sourceCoordinates, sourceInverse, h, parameterSlot, hj]
          | inr k =>
            have hj : (parameterIndexEquiv q).symm (Sum.inr k) = j := by
              rw [← h, Equiv.symm_apply_apply]
            fin_cases k
            · change (parameterIndexEquiv q).symm (Sum.inr (0 : Fin 2)) = j at hj
              simpa [sourceCoordinates, sourceInverse, h, parameterSlot] using
                congrArg (fun l : Fin (q + 2) => x (Sum.inl (some (Sum.inl l)))) hj
            · change (parameterIndexEquiv q).symm (Sum.inr (1 : Fin 2)) = j at hj
              simpa [sourceCoordinates, sourceInverse, h, parameterSlot] using
                congrArg (fun l : Fin (q + 2) => x (Sum.inl (some (Sum.inl l)))) hj
  map_add' v w := by
    funext s
    cases s with
    | inr i => rfl
    | inl s =>
      cases s with
      | none => rfl
      | some s =>
        cases s with
        | inr a => rfl
        | inl j =>
          cases h : parameterIndexEquiv q j with
          | inl i => simp only [Pi.add_apply, sourceCoordinates, h]; rfl
          | inr k => fin_cases k <;> simp only [Pi.add_apply, sourceCoordinates, h] <;> rfl
  map_smul' c v := by
    funext s
    cases s with
    | inr i => rfl
    | inl s =>
      cases s with
      | none => rfl
      | some s =>
        cases s with
        | inr a => rfl
        | inl j =>
          cases h : parameterIndexEquiv q j with
          | inl i => simp only [Pi.smul_apply, RingHom.id_apply, sourceCoordinates, h]; rfl
          | inr k => fin_cases k <;>
              simp only [Pi.smul_apply, RingHom.id_apply, sourceCoordinates, h] <;> rfl

theorem sourceCoordinates_norm_le (q : Nat) (v : ActualSource q) :
    ‖sourceCoordinates q v‖ ≤ ‖v‖ := by
  have hb : ‖v.1.1‖ ≤ ‖v‖ := (norm_fst_le v.1).trans (norm_fst_le v)
  have hqt : ‖v.1.1.1‖ ≤ ‖v‖ := (norm_fst_le v.1.1).trans hb
  have hzy : ‖v.1.1.2‖ ≤ ‖v‖ := (norm_snd_le v.1.1).trans hb
  have hp : ‖v.1.1.1.1‖ ≤ ‖v‖ := (norm_fst_le v.1.1.1).trans hqt
  have ht : ‖v.1.1.1.2‖ ≤ ‖v‖ := (norm_snd_le v.1.1.1).trans hqt
  have hl : ‖v.1.2‖ ≤ ‖v‖ := (norm_snd_le v.1).trans (norm_fst_le v)
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg v)).mpr
  intro s
  cases s with
  | inr i => exact (norm_le_pi_norm v.2 i).trans (norm_snd_le v)
  | inl s =>
    cases s with
    | none => exact (norm_fst_le v.1.1.2).trans hzy
    | some s =>
      cases s with
      | inr a =>
        exact (norm_le_pi_norm v.1.1.2.2 a).trans ((norm_snd_le v.1.1.2).trans hzy)
      | inl j =>
        cases h : parameterIndexEquiv q j with
        | inl i =>
          simpa only [sourceCoordinates, h] using (norm_le_pi_norm v.1.1.1.1 i).trans hp
        | inr k =>
          fin_cases k
          · simpa [sourceCoordinates, h] using ht
          · simpa [sourceCoordinates, h] using hl

theorem sourceInverse_norm_le (q : Nat) (x : SourcePoint q) :
    ‖sourceInverse q x‖ ≤ ‖x‖ := by
  simp only [sourceInverse, Prod.norm_def]
  refine max_le (max_le (max_le (max_le ?_ ?_) (max_le ?_ ?_)) ?_) ?_
  · exact (pi_norm_le_iff_of_nonneg (norm_nonneg x)).mpr
      (fun i => norm_le_pi_norm x (parameterSlot q (Sum.inl i)))
  · exact norm_le_pi_norm x (parameterSlot q (Sum.inr (0 : Fin 2)))
  · exact norm_le_pi_norm x (Sum.inl none)
  · exact (pi_norm_le_iff_of_nonneg (norm_nonneg x)).mpr
      (fun a => norm_le_pi_norm x (Sum.inl (some (Sum.inr a))))
  · exact norm_le_pi_norm x (parameterSlot q (Sum.inr (1 : Fin 2)))
  · exact (pi_norm_le_iff_of_nonneg (norm_nonneg x)).mpr
      (fun i => norm_le_pi_norm x (Sum.inr i))

/-- Exactly the original nested product/Pi sup norms,with p=q+2. -/
def sourceIsometry (q : Nat) : ActualSource q ≃ₗᵢ[ℂ] SourcePoint q :=
  LinearIsometryEquiv.ofBounds (sourceLinearEquiv q)
    (sourceCoordinates_norm_le q) (sourceInverse_norm_le q)

/-- Pull the EXISTING generic CK Fin chart back to the same actual tuple. -/
def finiteSourcePoint (q : Nat) :
    (Fin (Fintype.card (SourceIndex q)) → ℂ) →L[ℂ] ActualSource q :=
  (sourceIsometry q).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (ActualQuasilinearTaylorData.sourcePoint (q + 2) 2 16)

theorem finiteSourcePoint_tuple_and_norm (q : Nat)
    (x : Fin (Fintype.card (SourceIndex q)) → ℂ) :
    sourceCoordinates q (finiteSourcePoint q x) =
      ActualQuasilinearTaylorData.sourcePoint (q + 2) 2 16 x ∧
    ‖finiteSourcePoint q x‖ = ‖x‖ := by
  constructor
  · change sourceIsometry q ((sourceIsometry q).symm
      (ActualQuasilinearTaylorData.sourcePoint (q + 2) 2 16 x)) = _
    exact (sourceIsometry q).apply_symm_apply _
  · change ‖(sourceIsometry q).symm
      (ActualQuasilinearTaylorData.sourcePoint (q + 2) 2 16 x)‖ = ‖x‖
    rw [(sourceIsometry q).symm.norm_map]
    exact ActualQuasilinearTaylorData.sourcePoint_norm (q + 2) 2 16 x

/-- Full payload retains its two-by-sixteen gradient block separately. -/
def fullLinearEquiv (q : Nat) : FiniteJoint (Fin q → ℂ) ≃ₗ[ℂ]
    (SourcePoint q × FiniteTangent) where
  toFun v := (sourceIsometry q (v.1, v.2.1), v.2.2)
  invFun w := (((sourceIsometry q).symm w.1).1,
    (((sourceIsometry q).symm w.1).2, w.2))
  left_inv v := by
    have h := (sourceIsometry q).symm_apply_apply (v.1, v.2.1)
    change (((sourceIsometry q).symm (sourceIsometry q (v.1, v.2.1))).1,
      (((sourceIsometry q).symm (sourceIsometry q (v.1, v.2.1))).2, v.2.2)) = v
    rw [h]
  right_inv w := by
    apply Prod.ext
    · exact (sourceIsometry q).apply_symm_apply w.1
    · rfl
  map_add' v w := by
    apply Prod.ext
    · exact map_add (sourceIsometry q) (v.1, v.2.1) (w.1, w.2.1)
    · rfl
  map_smul' c v := by
    apply Prod.ext
    · exact map_smul (sourceIsometry q) c (v.1, v.2.1)
    · rfl

theorem fullLinearEquiv_norm (q : Nat) (v : FiniteJoint (Fin q → ℂ)) :
    ‖fullLinearEquiv q v‖ = ‖v‖ := by
  change max ‖sourceIsometry q (v.1, v.2.1)‖ ‖v.2.2‖ =
    max ‖v.1‖ (max ‖v.2.1‖ ‖v.2.2‖)
  rw [(sourceIsometry q).norm_map, Prod.norm_def, max_assoc]

def fullIsometry (q : Nat) : FiniteJoint (Fin q → ℂ) ≃ₗᵢ[ℂ]
    (SourcePoint q × FiniteTangent) :=
  LinearIsometryEquiv.ofBounds (fullLinearEquiv q)
    (fun v => (fullLinearEquiv_norm q v).le)
    (fun w => by
      have h := fullLinearEquiv_norm q ((fullLinearEquiv q).symm w)
      rw [(fullLinearEquiv q).apply_symm_apply] at h
      exact h.symm.le)

def sourceProjection (q : Nat) : FiniteJoint (Fin q → ℂ) →L[ℂ] SourcePoint q :=
  (ContinuousLinearMap.fst ℂ (SourcePoint q) FiniteTangent).comp
    (fullIsometry q).toContinuousLinearEquiv.toContinuousLinearMap

def zeroGradientInjection (q : Nat) : SourcePoint q →L[ℂ] FiniteJoint (Fin q → ℂ) :=
  (fullIsometry q).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((ContinuousLinearMap.id ℂ (SourcePoint q)).prod 0)

theorem projection_injection_and_norms (q : Nat) (x : SourcePoint q)
    (v : FiniteJoint (Fin q → ℂ)) :
    sourceProjection q (zeroGradientInjection q x) = x ∧
    ‖zeroGradientInjection q x‖ = ‖x‖ ∧
    ‖sourceProjection q v‖ ≤ ‖v‖ ∧
    ‖v‖ = max ‖sourceProjection q v‖ ‖v.2.2‖ := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · change (fullIsometry q ((fullIsometry q).symm (x, 0))).1 = x
    rw [(fullIsometry q).apply_symm_apply]
  · change ‖(fullIsometry q).symm (x, 0)‖ = ‖x‖
    rw [(fullIsometry q).symm.norm_map, Prod.norm_def, norm_zero,
      max_eq_left (norm_nonneg x)]
  · exact (norm_fst_le (fullIsometry q v)).trans ((fullIsometry q).norm_map v).le
  · change ‖v‖ = max ‖(fullIsometry q v).1‖ ‖(fullIsometry q v).2‖
    exact ((fullIsometry q).norm_map v).symm

/-- Coordinate vectors map to the ORIGINAL CK/Gaussian/Lambda directions. -/
theorem inverse_coordinate_directions (q : Nat) :
    (sourceIsometry q).symm (Pi.single (Sum.inl none) (1 : ℂ)) =
      ((normalDirection (P := Fin q → ℂ), 0), 0) ∧
    (sourceIsometry q).symm
        (Pi.single (parameterSlot q (Sum.inr (0 : Fin 2))) (1 : ℂ)) =
      (((((0 : Fin q → ℂ), 1), 0), 0), 0) ∧
    (sourceIsometry q).symm
        (Pi.single (parameterSlot q (Sum.inr (1 : Fin 2))) (1 : ℂ)) =
      (((0 : CKBase (Fin q → ℂ)), 1), 0) ∧
    ∀ a : Fin 2, (sourceIsometry q).symm
        (Pi.single (Sum.inl (some (Sum.inr a))) (1 : ℂ)) =
      ((tangentDirection (P := Fin q → ℂ) a, 0), 0) := by
  classical
  refine ⟨?_, ?_, ?_, ?_⟩
  · change sourceInverse q (Pi.single (Sum.inl none) (1 : ℂ)) = _
    ext <;> simp [sourceInverse, parameterSlot, normalDirection]
  · change sourceInverse q
      (Pi.single (parameterSlot q (Sum.inr (0 : Fin 2))) (1 : ℂ)) = _
    ext <;> simp [sourceInverse, parameterSlot,
      (parameterIndexEquiv q).symm.injective.eq_iff]
  · change sourceInverse q
      (Pi.single (parameterSlot q (Sum.inr (1 : Fin 2))) (1 : ℂ)) = _
    ext <;> simp [sourceInverse, parameterSlot,
      (parameterIndexEquiv q).symm.injective.eq_iff]
  · intro a
    change sourceInverse q
      (Pi.single (Sum.inl (some (Sum.inr a))) (1 : ℂ)) = _
    ext <;> simp [sourceInverse, parameterSlot, tangentDirection, Pi.single_apply]

/-- Analyticity at the actual center gives a genuine zero-centered source
function for the generic CK input API. -/
theorem analyticAt_source_chart (q : Nat) (c : ActualSource q)
    (f : ActualSource q → ℂ) (hf : AnalyticAt ℂ f c) :
    AnalyticAt ℂ (fun x : SourcePoint q => f (c + (sourceIsometry q).symm x)) 0 := by
  let L : SourcePoint q →L[ℂ] ActualSource q :=
    (sourceIsometry q).symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hmap : AnalyticAt ℂ (fun x : SourcePoint q => c + L x) 0 :=
    analyticAt_const.add (L.analyticAt 0)
  have hz : c + L (0 : SourcePoint q) = c := by rw [map_zero, add_zero]
  have hcomp := hf.comp_of_eq hmap hz
  have hfun : (f ∘ fun x : SourcePoint q => c + L x) =
      (fun x => f (c + (sourceIsometry q).symm x)) := by
    funext x
    rfl
  rw [hfun] at hcomp
  exact hcomp

/-- Actual scalar functions and ordinary Frechet partials pull back along
the SAME centered chart. The case c=0 is the linear coordinate pullback. -/
theorem source_chart_fderiv (q : Nat) (c : ActualSource q) (f : ActualSource q → ℂ)
    (x h : SourcePoint q) (hf : AnalyticAt ℂ f (c + (sourceIsometry q).symm x)) :
    fderiv ℂ (fun y => f (c + (sourceIsometry q).symm y)) x h =
      fderiv ℂ f (c + (sourceIsometry q).symm x) ((sourceIsometry q).symm h) := by
  let L : SourcePoint q →L[ℂ] ActualSource q :=
    (sourceIsometry q).symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hL : HasFDerivAt (fun y : SourcePoint q => c + (sourceIsometry q).symm y)
      L x := L.hasFDerivAt.const_add c
  have hcomp : HasFDerivAt (fun y => f (c + (sourceIsometry q).symm y))
      ((fderiv ℂ f (c + (sourceIsometry q).symm x)).comp L) x :=
    hf.differentiableAt.hasFDerivAt.comp x hL
  have he := congrArg (fun D : SourcePoint q →L[ℂ] ℂ => D h) hcomp.fderiv
  change fderiv ℂ (fun y => f (c + (sourceIsometry q).symm y)) x h =
    fderiv ℂ f (c + (sourceIsometry q).symm x) ((sourceIsometry q).symm h) at he
  exact he

/-- Only the correction state and gradient are zero at this center. The
unshifted physical state is the profile B,not the zero correction. -/
def centerPoint (q : Nat) (q0 : Fin q → ℂ) (t0 z0 : ℂ)
    (y0 : Fin 2 → ℂ) (Lambda0 : ℂ) : FiniteJoint (Fin q → ℂ) :=
  ((((q0, t0), (z0, y0)), Lambda0), (0, 0))

def centeredLift (q : Nat) (c : FiniteJoint (Fin q → ℂ))
    (x : SourcePoint q × FiniteTangent) : FiniteJoint (Fin q → ℂ) :=
  c + (fullIsometry q).symm x

/-- Translation preserves distance to the center;it need not preserve norms. -/
theorem centeredLift_origin_and_dist (q : Nat) (c : FiniteJoint (Fin q → ℂ))
    (x : SourcePoint q × FiniteTangent) :
    centeredLift q c 0 = c ∧ dist (centeredLift q c x) c = ‖x‖ := by
  constructor
  · simp only [centeredLift, map_zero, add_zero]
  · simpa only [centeredLift, dist_eq_norm, add_sub_cancel_left] using
      (fullIsometry q).symm.norm_map x

/-- Explicit centered parameter/normal/tangent/state coordinates. Lambda is
the actual arbitrary Lambda0 plus its native parameter increment. -/
theorem centered_coordinates (q : Nat) (q0 : Fin q → ℂ) (t0 z0 : ℂ)
    (y0 : Fin 2 → ℂ) (Lambda0 : ℂ) (x : SourcePoint q) (V : FiniteTangent) :
    let v := centeredLift q (centerPoint q q0 t0 z0 y0 Lambda0) (x, V)
    (∀ i, v.1.1.1.1 i = q0 i + x (parameterSlot q (Sum.inl i))) ∧
    v.1.1.1.2 = t0 + x (parameterSlot q (Sum.inr (0 : Fin 2))) ∧
    v.1.2 = Lambda0 + x (parameterSlot q (Sum.inr (1 : Fin 2))) ∧
    v.1.1.2.1 = z0 + x (Sum.inl none) ∧
    (∀ a, v.1.1.2.2 a = y0 a + x (Sum.inl (some (Sum.inr a)))) ∧
    (∀ i, v.2.1 i = x (Sum.inr i)) ∧ v.2.2 = V := by
  refine ⟨(fun _ => rfl), rfl, rfl, rfl, (fun _ => rfl), ?_, ?_⟩
  · intro i
    change 0 + x (Sum.inr i) = x (Sum.inr i)
    exact zero_add _
  · change 0 + V = V
    exact zero_add _

/-- The actual metric/Sigma evaluation point and the profile/unit origin.
At the centered zero jet,the phi unit is the profile's value,not correction0. -/
theorem center_actual_point_and_phi (q : Nat) (q0 : Fin q → ℂ) (t0 z0 : ℂ)
    (y0 : Fin 2 → ℂ) (Lambda0 : ℂ)
    (B : ProfileBase (Fin q → ℂ) → State) :
    (chartMap (finiteJointCLM (centerPoint q q0 t0 z0 y0 Lambda0))).1.1 =
      (q0, ckPoint t0 z0 y0) ∧
    profileProjectionCLM (centerPoint q q0 t0 z0 y0 Lambda0).1.1 =
      ((q0, t0), y0) ∧
    (finiteJointCLM (centerPoint q q0 t0 z0 y0 Lambda0)).1.2 = Lambda0 ∧
    (extendProfile B (finiteJointCLM (centerPoint q q0 t0 z0 y0 Lambda0)).1.1 +
      (finiteJointCLM (centerPoint q q0 t0 z0 y0 Lambda0)).2.1) none (.inr ()) =
        B ((q0, t0), y0) none (.inr ()) := by
  refine ⟨rfl, rfl, rfl, ?_⟩
  change (B ((q0, t0), y0) + (decodePayloadCLM (0 : FinitePayload)).1)
    none (.inr ()) = B ((q0, t0), y0) none (.inr ())
  rw [map_zero]
  change (B ((q0, t0), y0) + (0 : State)) none (.inr ()) =
    B ((q0, t0), y0) none (.inr ())
  rw [add_zero]

end ProjectiveTwistorEinsteinGerms.ActualConstraintFiniteParameterChart


namespace ProjectiveTwistorEinsteinGerms.ActualConstraintPaperInitialProfile

open FixedTangent PlaneWaves CoordinateFields CKConstraintNormal
open GaussianCoordinateResidual GaussianCoordinateConnection ActualConstraintPrincipal
open ActualConstraintJets ActualScalarConstraintNormal ActualConstraintFirstOrderSystem
open ActualConstraintFirstOrderIntegrability ActualConstraintGradientLinearData
open scoped Topology
open Filter

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℂ P]

/-- The existing constant unitProfile's State value,independent of its base.
Values are X=0,phi=1 and every spatial first-derivative row is zero. -/
def unitState : State := unitProfile ℂ (((0 : ℂ), (0 : ℂ)), (0 : TangentPoint))

private theorem unitState_derivative_zero (a : SpatialIndex) (c : Component) :
    unitState (some a) c = 0 := by
  cases c <;> rfl

private theorem tangent_coordinate_ne_normal (a : Fin 2) :
    chartIndex a.succ.succ ≠ normalCoordinate := by
  intro h
  have hh : a.succ.succ = (0 : SpatialIndex).succ :=
    chartIndex.injective h
  exact (Fin.succ_ne_zero a) (Fin.succ_inj.mp hh)

private theorem tangent_shift_normal (x : Point) (a : Fin 2) (t : ℂ) :
    shift x (chartIndex a.succ.succ) t normalCoordinate = x normalCoordinate := by
  simp only [shift, ite_eq_right (Ne.symm (tangent_coordinate_ne_normal a)), add_zero]

private theorem lower_analytic {U : CoefficientBase P → State}
    {v : CoefficientBase P} (hU : AnalyticAt ℂ U v) (c : Component) :
    AnalyticAt ℂ (fun y => lowerValue U v.1 y c) v.2 := by
  let L : State →L[ℂ] ℂ :=
    (ContinuousLinearMap.proj (R := ℂ) c : (Component → ℂ) →L[ℂ] ℂ).comp
      (ContinuousLinearMap.proj (R := ℂ) none : State →L[ℂ] (Component → ℂ))
  have h := ((L.analyticAt (U v)).comp (f := U) hU).comp
    (f := fun y : Point => (v.1, y)) (analyticAt_const.prod analyticAt_id)
  simpa only [L, lowerValue, Function.comp_def, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply] using! h

private theorem tangent_line_mem_eventually {q₀ : P} {x₀ : Point} {r : ℝ}
    {v : CoefficientBase P} (hv : v ∈ Metric.ball (q₀, x₀) r) (a : Fin 2) :
    ∀ᶠ t : ℂ in 𝓝 0,
      (v.1, shift v.2 (chartIndex a.succ.succ) t) ∈ Metric.ball (q₀, x₀) r := by
  have hLine : AnalyticAt ℂ
      (fun t : ℂ => (v.1, shift v.2 (chartIndex a.succ.succ) t)) 0 :=
    analyticAt_const.prod (FiniteWaveGeometry.analyticAt_shift v.2 (chartIndex a.succ.succ))
  have ht : Tendsto (fun t : ℂ => (v.1, shift v.2 (chartIndex a.succ.succ) t))
      (𝓝 0) (𝓝 v) := by
    simpa only [shift_zero] using hLine.continuousAt.tendsto
  exact ht.eventually (Metric.isOpen_ball.mem_nhds hv)

private theorem tangent_partial_zero
    (U : CoefficientBase P → State) (q₀ : P) (x₀ : Point) (r : ℝ)
    (hU : AnalyticOnNhd ℂ U (Metric.ball (q₀, x₀) r))
    (hInitial : ∀ w ∈ Metric.ball (q₀, x₀) r,
      w.2 normalCoordinate = 0 → U w = unitState)
    (v : CoefficientBase P) (hv : v ∈ Metric.ball (q₀, x₀) r)
    (hn : v.2 normalCoordinate = 0) (a : Fin 2) (c : Component) :
    spatialPartial a.succ (fun y => lowerValue U v.1 y c) v.2 = 0 := by
  have hLineEq :
      (fun t : ℂ => lowerValue U v.1 (shift v.2 (chartIndex a.succ.succ) t) c)
        =ᶠ[𝓝 0] (fun _ => unitState none c) := by
    filter_upwards [tangent_line_mem_eventually hv a] with t ht
    have hNormal : shift v.2 (chartIndex a.succ.succ) t normalCoordinate = 0 :=
      (tangent_shift_normal v.2 a t).trans hn
    exact congrArg (fun W : State => W none c)
      (hInitial (v.1, shift v.2 (chartIndex a.succ.succ) t) ht hNormal)
  have hLower := lower_analytic (hU v hv) c
  have hLower' : AnalyticAt ℂ (fun y => lowerValue U v.1 y c)
      (shift v.2 (chartIndex a.succ.succ) 0) := by
    simpa only [shift_zero] using hLower
  have hDeriv : HasDerivAt
      (fun t : ℂ => lowerValue U v.1 (shift v.2 (chartIndex a.succ.succ) t) c)
      (spatialPartial a.succ (fun y => lowerValue U v.1 y c) v.2) 0 :=
    (hLower'.comp (FiniteWaveGeometry.analyticAt_shift v.2
      (chartIndex a.succ.succ))).differentiableAt.hasDerivAt
  have hLineDerivZero : deriv
      (fun t : ℂ => lowerValue U v.1 (shift v.2 (chartIndex a.succ.succ) t) c) 0 = 0 := by
    simpa only [deriv_const] using hLineEq.deriv_eq
  exact hDeriv.deriv.symm.trans hLineDerivZero

/-- The actual constant paper-profile data on the WHOLE initial plane in
the same open ball imply InitialCompatible. Normal rows use the actual
value-row PDE;tangent rows use only line germs that stay inside that plane. -/
theorem initialCompatible_of_unit_profile
    (gamma : P → SpatialField) (Sigma : P → Point → SpatialMatrix) (Lambda : ℂ)
    (U : CoefficientBase P → State) (q₀ : P) (x₀ : Point) (r : ℝ)
    (_hr : 0 < r) (_hplane : x₀ normalCoordinate = 0)
    (hU : AnalyticOnNhd ℂ U (Metric.ball (q₀, x₀) r))
    (hEquation : ∀ v ∈ Metric.ball (q₀, x₀) r, Equation gamma Sigma Lambda U v)
    (hInitial : ∀ v ∈ Metric.ball (q₀, x₀) r,
      v.2 normalCoordinate = 0 → U v = unitState) :
    InitialCompatible U (Metric.ball (q₀, x₀) r) := by
  intro v hv hn a c
  refine Fin.cases ?_ (fun b : Fin 2 => ?_) a
  · have h := congrFun (congrFun (hEquation v hv) none) c
    change spatialPartial 0 (fun y => lowerValue U v.1 y c) v.2 = U v (some 0) c at h
    exact h.symm
  · have hRow : U v (some b.succ) c = 0 :=
      (congrArg (fun W : State => W (some b.succ) c) (hInitial v hv hn)).trans
        (unitState_derivative_zero b.succ c)
    exact hRow.trans (tangent_partial_zero U q₀ x₀ r hU hInitial v hv hn b c).symm

end ProjectiveTwistorEinsteinGerms.ActualConstraintPaperInitialProfile


namespace ProjectiveTwistorEinsteinGerms.ActualConstraintAnalyticExistence

open FixedTangent PlaneWaves CoordinateFields CKConstraintNormal
open GaussianCoordinateResidual GaussianCoordinateConnection ActualConstraintPrincipal ActualConstraintJets
open ActualConstraintFirstOrderSystem ActualConstraintFiniteCKAdapter
open ActualConstraintGradientLinearData ActualConstraintFiniteParameterChart
open CKMajorizedSeriesAnalyticReconstruction
open scoped BigOperators Topology

abbrev NativePoint (q : Nat) := Fin (1 + (q + 2) + 2) → ℂ

def sourceOrigin (q : Nat) (q0 : Fin q → ℂ) (Lambda0 : ℂ) : ActualSource q :=
  ((((q0, 0), (0, 0)), Lambda0), 0)

theorem origin_coefficient_point (q : Nat) (q0 : Fin q → ℂ) (Lambda0 : ℂ) :
    chartCoefficientCLM (sourceOrigin q q0 Lambda0).1.1 = (q0, (0 : Point)) := by
  have hz : ckPoint 0 0 (0 : TangentPoint) = (0 : Point) := by
    change ckPointCLM (0 : ℂ × (ℂ × TangentPoint)) = 0
    exact map_zero _
  change (q0, ckPoint 0 0 (0 : TangentPoint)) = (q0, (0 : Point))
  rw [hz]

/-- No free analytic coefficients:these are the actual source functions,
translated by the same sourceOrigin and inverse original-Pi isometry. -/
def nativeF0 (q : Nat) (gamma : (Fin q → ℂ) → SpatialField)
    (Sigma : (Fin q → ℂ) → Point → SpatialMatrix)
    (q0 : Fin q → ℂ) (Lambda0 : ℂ) (i : Fin 16) (x : SourcePoint q) : ℂ :=
  sourceF0 gamma Sigma (unitProfile (Fin q → ℂ))
    (sourceOrigin q q0 Lambda0 + (sourceIsometry q).symm x) i

def nativeA (q : Nat) (gamma : (Fin q → ℂ) → SpatialField)
    (q0 : Fin q → ℂ) (Lambda0 : ℂ)
    (i j : Fin 16) (a : Fin 2) (x : SourcePoint q) : ℂ :=
  sourceA gamma (sourceOrigin q q0 Lambda0 + (sourceIsometry q).symm x) i j a

/-- Actual metric/Sigma analyticity and units at (q0,physical point0) give
the native source germs. The profile phi-unit is derived,not input. -/
theorem native_source_data (q : Nat)
    (gamma : (Fin q → ℂ) → SpatialField)
    (Sigma : (Fin q → ℂ) → Point → SpatialMatrix)
    (q0 : Fin q → ℂ) (Lambda0 : ℂ)
    (hsym : ∀ p x i j, gamma p x i j = gamma p x j i)
    (hgamma : ∀ i j, AnalyticAt ℂ
      (fun v : CoefficientBase (Fin q → ℂ) => gamma v.1 v.2 i j) (q0, 0))
    (hdet : (gamma q0 (0 : Point)).det ≠ 0)
    (h00 : (gamma q0 (0 : Point))⁻¹ 0 0 ≠ 0)
    (hSigma : ∀ i j, AnalyticAt ℂ
      (fun v : CoefficientBase (Fin q → ℂ) => Sigma v.1 v.2 i j) (q0, 0)) :
    (∀ i, AnalyticAt ℂ (nativeF0 q gamma Sigma q0 Lambda0 i) 0) ∧
    (∀ i j a, AnalyticAt ℂ (nativeA q gamma q0 Lambda0 i j a) 0) ∧
    (∀ (w : ActualSource q) (V : FiniteTangent) (i : Fin 16),
      finiteShiftedRhs gamma Sigma w.1.2 (unitProfile (Fin q → ℂ)) w.1.1 (w.2, V) i =
        sourceF0 gamma Sigma (unitProfile (Fin q → ℂ)) w i +
          ∑ j : Fin 16, ∑ a : Fin 2, sourceA gamma w i j a * V a j) := by
  have hProfile := unitProfile_analytic_and_phi_unit
    (P := Fin q → ℂ) (sourceOrigin q q0 Lambda0).1.1
  have hg : ∀ i j, AnalyticAt ℂ
      (fun v : CoefficientBase (Fin q → ℂ) => gamma v.1 v.2 i j)
      (chartCoefficientCLM (sourceOrigin q q0 Lambda0).1.1) := by
    intro i j
    simpa only [origin_coefficient_point] using hgamma i j
  have hd : (gamma (chartCoefficientCLM (sourceOrigin q q0 Lambda0).1.1).1
      (chartCoefficientCLM (sourceOrigin q q0 Lambda0).1.1).2).det ≠ 0 := by
    simpa only [origin_coefficient_point] using hdet
  have hG : (gamma (chartCoefficientCLM (sourceOrigin q q0 Lambda0).1.1).1
      (chartCoefficientCLM (sourceOrigin q q0 Lambda0).1.1).2)⁻¹ 0 0 ≠ 0 := by
    simpa only [origin_coefficient_point] using h00
  have hS : ∀ i j, AnalyticAt ℂ
      (fun v : CoefficientBase (Fin q → ℂ) => Sigma v.1 v.2 i j)
      (chartCoefficientCLM (sourceOrigin q q0 Lambda0).1.1) := by
    intro i j
    simpa only [origin_coefficient_point] using hSigma i j
  obtain ⟨hExpansion, hF, hA⟩ := actual_gradient_linear_data gamma Sigma
    (unitProfile (Fin q → ℂ)) (sourceOrigin q q0 Lambda0)
    hProfile.1 hsym hg hd hG hS hProfile.2
  refine ⟨?_, ?_, hExpansion⟩
  · intro i
    let L : FiniteState →L[ℂ] ℂ := ContinuousLinearMap.proj (R := ℂ) i
    have hf : AnalyticAt ℂ
        (fun w : ActualSource q => sourceF0 gamma Sigma (unitProfile (Fin q → ℂ)) w i)
        (sourceOrigin q q0 Lambda0) := by
      simpa only [L, ContinuousLinearMap.proj_apply, Function.comp_def] using!
        (L.analyticAt (sourceF0 gamma Sigma (unitProfile (Fin q → ℂ))
          (sourceOrigin q q0 Lambda0))).comp
          (f := sourceF0 gamma Sigma (unitProfile (Fin q → ℂ))) hF
    have h := analyticAt_source_chart q (sourceOrigin q q0 Lambda0) _ hf
    have hfun : (fun x : SourcePoint q =>
        sourceF0 gamma Sigma (unitProfile (Fin q → ℂ))
          (sourceOrigin q q0 Lambda0 + (sourceIsometry q).symm x) i) =
        nativeF0 q gamma Sigma q0 Lambda0 i := by
      funext x
      rfl
    rw [hfun] at h
    exact h
  · intro i j a
    have h := analyticAt_source_chart q (sourceOrigin q q0 Lambda0) _ (hA i j a)
    have hfun : (fun x : SourcePoint q =>
        sourceA gamma (sourceOrigin q q0 Lambda0 + (sourceIsometry q).symm x) i j a) =
        nativeA q gamma q0 Lambda0 i j a := by
      funext x
      rfl
    rw [hfun] at h
    exact h

/-- The actual q/Gaussian/spatial/Lambda base read from a native joint point.
The zero state used here is only a projection device;state is restored below. -/
def nativeActualBase (q : Nat) (q0 : Fin q → ℂ) (Lambda0 : ℂ)
    (x : NativePoint q) : CKBase (Fin q → ℂ) × ℂ :=
  (sourceOrigin q q0 Lambda0).1 +
    ((sourceIsometry q).symm
      (CKActualQuasilinearPDEGerm.sourceTuple (q + 2) 2 16
        (fun _ _ => (0 : ℂ)) x)).1

/-- Same actual source tuple for the same unknown values,not an input witness. -/
theorem native_source_tuple (q : Nat) (q0 : Fin q → ℂ) (Lambda0 : ℂ)
    (V : Fin 16 → NativePoint q → ℂ) (x : NativePoint q) :
    sourceOrigin q q0 Lambda0 + (sourceIsometry q).symm
      (CKActualQuasilinearPDEGerm.sourceTuple (q + 2) 2 16 V x) =
        (nativeActualBase q q0 Lambda0 x, fun i => V i x) := by
  apply Prod.ext
  · rfl
  · funext i
    change 0 + V i x = V i x
    exact zero_add _

theorem native_actual_base_normal_lambda (q : Nat) (q0 : Fin q → ℂ)
    (Lambda0 : ℂ) (x : NativePoint q) :
    (nativeActualBase q q0 Lambda0 x).1.2.1 =
      x ((jointIndexEquiv (q + 2) 2).symm none) ∧
    (nativeActualBase q q0 Lambda0 x).2 = Lambda0 +
      x ((jointIndexEquiv (q + 2) 2).symm
        (some (Sum.inl ((parameterIndexEquiv q).symm (Sum.inr (1 : Fin 2)))))) := by
  constructor
  · change 0 + x ((jointIndexEquiv (q + 2) 2).symm none) = _
    exact zero_add _
  · rfl

def nativeNormal (q : Nat) (V : Fin 16 → NativePoint q → ℂ)
    (x : NativePoint q) : FiniteState := fun i =>
  fderiv ℂ (V i) x (Pi.single ((jointIndexEquiv (q + 2) 2).symm none) (1 : ℂ))

def nativeTangent (q : Nat) (V : Fin 16 → NativePoint q → ℂ)
    (x : NativePoint q) : FiniteTangent := fun a j =>
  fderiv ℂ (V j) x
    (Pi.single ((jointIndexEquiv (q + 2) 2).symm (some (Sum.inr a))) (1 : ℂ))

/-- The same finite correction is decoded into the ORIGINAL State norm. -/
def stateRepresentative (q : Nat) (V : Fin 16 → NativePoint q → ℂ)
    (x : NativePoint q) : State :=
  unitProfile (Fin q → ℂ) 0 + decodeStateCLM (fun i => V i x)

/-- Native-stage actual existence from only the stated actual input units.
This does not assert the still separate CKBase/CoefficientBase pullback. -/
theorem exists_native_unit_profile_family (q : Nat)
    (gamma : (Fin q → ℂ) → SpatialField)
    (Sigma : (Fin q → ℂ) → Point → SpatialMatrix)
    (q0 : Fin q → ℂ) (Lambda0 : ℂ)
    (hsym : ∀ p x i j, gamma p x i j = gamma p x j i)
    (hgamma : ∀ i j, AnalyticAt ℂ
      (fun v : CoefficientBase (Fin q → ℂ) => gamma v.1 v.2 i j) (q0, 0))
    (hdet : (gamma q0 (0 : Point)).det ≠ 0)
    (h00 : (gamma q0 (0 : Point))⁻¹ 0 0 ≠ 0)
    (hSigma : ∀ i j, AnalyticAt ℂ
      (fun v : CoefficientBase (Fin q → ℂ) => Sigma v.1 v.2 i j) (q0, 0)) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∃ V : Fin 16 → NativePoint q → ℂ,
      AnalyticOnNhd ℂ (fun x i => V i x) (Metric.ball 0 ρ) ∧
      AnalyticOnNhd ℂ (stateRepresentative q V) (Metric.ball 0 ρ) ∧
      (∀ x : NativePoint q, ‖x‖ < ρ →
        x ((jointIndexEquiv (q + 2) 2).symm none) = 0 →
          stateRepresentative q V x = unitProfile (Fin q → ℂ) 0) ∧
      ∀ x : NativePoint q, ‖x‖ < ρ →
        nativeNormal q V x = finiteShiftedRhs gamma Sigma
          (nativeActualBase q q0 Lambda0 x).2 (unitProfile (Fin q → ℂ))
          (nativeActualBase q q0 Lambda0 x).1 (fun i => V i x, nativeTangent q V x) := by
  obtain ⟨hF0, hA, hExpansion⟩ :=
    native_source_data q gamma Sigma q0 Lambda0 hsym hgamma hdet h00 hSigma
  obtain ⟨ρ, hρ, V, hAn, hPlane, hPDE, _hUnique⟩ :=
    ActualQuasilinearAnalyticCK.exists_unique_zero_initial_analytic_germ
      (q + 2) 2 16 (nativeF0 q gamma Sigma q0 Lambda0)
      (nativeA q gamma q0 Lambda0) hF0 hA
  have hState : AnalyticOnNhd ℂ (stateRepresentative q V) (Metric.ball 0 ρ) := by
    intro x hx
    have hc := (decodeStateCLM.analyticAt (fun i => V i x)).comp
      (f := fun y : NativePoint q => fun i => V i y) (hAn x hx)
    simpa only [stateRepresentative, Function.comp_def, Pi.add_apply] using!
      (analyticAt_const.add hc)
  refine ⟨ρ, hρ, V, hAn, hState, ?_, ?_⟩
  · intro x hx hz
    have hv : (fun i => V i x) = (0 : FiniteState) := by
      funext i
      exact hPlane x hx hz i
    change unitProfile (Fin q → ℂ) 0 + decodeStateCLM (fun i => V i x) = _
    rw [hv, map_zero, add_zero]
  · intro x hx
    funext i
    have hp := hPDE x hx i
    change fderiv ℂ (V i) x
        (Pi.single ((jointIndexEquiv (q + 2) 2).symm none) (1 : ℂ)) =
      sourceF0 gamma Sigma (unitProfile (Fin q → ℂ))
        (sourceOrigin q q0 Lambda0 + (sourceIsometry q).symm
          (CKActualQuasilinearPDEGerm.sourceTuple (q + 2) 2 16 V x)) i +
        ∑ j : Fin 16, ∑ a : Fin 2,
          sourceA gamma (sourceOrigin q q0 Lambda0 + (sourceIsometry q).symm
            (CKActualQuasilinearPDEGerm.sourceTuple (q + 2) 2 16 V x)) i j a *
            nativeTangent q V x a j at hp
    rw [native_source_tuple] at hp
    have he := hExpansion (nativeActualBase q q0 Lambda0 x, fun j => V j x)
      (nativeTangent q V x) i
    exact hp.trans he.symm

end ProjectiveTwistorEinsteinGerms.ActualConstraintAnalyticExistence


namespace ProjectiveTwistorEinsteinGerms.ActualConstraintEquationTransfer

open FixedTangent PlaneWaves CoordinateFields CKConstraintNormal
open GaussianCoordinateResidual GaussianCoordinateConnection
open ActualConstraintPrincipal ActualConstraintJets
open ActualConstraintFirstOrderSystem ActualConstraintFiniteCKAdapter
open ActualConstraintGradientLinearData ActualConstraintFiniteParameterChart
open ActualConstraintAnalyticExistence CKMajorizedSeriesAnalyticReconstruction
open scoped Topology

abbrev ActualBase (q : Nat) := CKBase (Fin q → ℂ) × ℂ

/-- Only the state-free native base is inserted here. -/
def zeroStateCoordinates (q : Nat) : NativePoint q →L[ℂ] SourcePoint q :=
  ContinuousLinearMap.pi (fun s => match s with
    | Sum.inl c => ContinuousLinearMap.proj ((jointIndexEquiv (q + 2) 2).symm c)
    | Sum.inr _ => 0)

def baseCoordinatesCLM (q : Nat) : ActualBase q →L[ℂ] NativePoint q :=
  ContinuousLinearMap.pi (fun j =>
    (ContinuousLinearMap.proj (Sum.inl (jointIndexEquiv (q + 2) 2 j))).comp
      ((sourceIsometry q).toContinuousLinearEquiv.toContinuousLinearMap.comp
        ((ContinuousLinearMap.id ℂ (ActualBase q)).prod 0)))

def baseInverseCLM (q : Nat) : NativePoint q →L[ℂ] ActualBase q :=
  (ContinuousLinearMap.fst ℂ (ActualBase q) FiniteState).comp
    ((sourceIsometry q).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
      (zeroStateCoordinates q))

private theorem zero_state_norm (q : Nat) (x : NativePoint q) :
    ‖zeroStateCoordinates q x‖ = ‖x‖ := by
  apply le_antisymm
  · apply (pi_norm_le_iff_of_nonneg (norm_nonneg x)).mpr
    intro s
    cases s with
    | inl c => exact norm_le_pi_norm x ((jointIndexEquiv (q + 2) 2).symm c)
    | inr i => exact (norm_zero : ‖(0 : ℂ)‖ = 0).le.trans (norm_nonneg x)
  · apply (pi_norm_le_iff_of_nonneg (norm_nonneg (zeroStateCoordinates q x))).mpr
    intro j
    have h := norm_le_pi_norm (zeroStateCoordinates q x)
      (Sum.inl (jointIndexEquiv (q + 2) 2 j))
    simpa only [zeroStateCoordinates, ContinuousLinearMap.pi_apply,
      ContinuousLinearMap.proj_apply, Equiv.symm_apply_apply] using h

private theorem coordinates_source (q : Nat) (v : ActualBase q) :
    zeroStateCoordinates q (baseCoordinatesCLM q v) = sourceIsometry q (v, 0) := by
  funext s
  cases s with
  | inr i => rfl
  | inl c =>
    change sourceIsometry q (v, 0)
      (Sum.inl (jointIndexEquiv (q + 2) 2 ((jointIndexEquiv (q + 2) 2).symm c))) = _
    rw [Equiv.apply_symm_apply]

theorem base_left_inverse (q : Nat) (v : ActualBase q) :
    baseInverseCLM q (baseCoordinatesCLM q v) = v := by
  change ((sourceIsometry q).symm
    (zeroStateCoordinates q (baseCoordinatesCLM q v))).1 = v
  rw [coordinates_source, (sourceIsometry q).symm_apply_apply]

theorem base_right_inverse (q : Nat) (x : NativePoint q) :
    baseCoordinatesCLM q (baseInverseCLM q x) = x := by
  have hz : ((sourceIsometry q).symm (zeroStateCoordinates q x)).2 = 0 := by
    rfl
  have ht : (((sourceIsometry q).symm (zeroStateCoordinates q x)).1, 0) =
      (sourceIsometry q).symm (zeroStateCoordinates q x) := Prod.ext rfl hz.symm
  funext j
  change sourceIsometry q
    (((sourceIsometry q).symm (zeroStateCoordinates q x)).1, 0)
      (Sum.inl (jointIndexEquiv (q + 2) 2 j)) = x j
  rw [ht, (sourceIsometry q).apply_symm_apply]
  change x ((jointIndexEquiv (q + 2) 2).symm (jointIndexEquiv (q + 2) 2 j)) = x j
  rw [Equiv.symm_apply_apply]

def baseLinearEquiv (q : Nat) : ActualBase q ≃ₗ[ℂ] NativePoint q where
  toFun := baseCoordinatesCLM q
  invFun := baseInverseCLM q
  left_inv := base_left_inverse q
  right_inv := base_right_inverse q
  map_add' := map_add (baseCoordinatesCLM q)
  map_smul' := map_smul (baseCoordinatesCLM q)

theorem base_coordinates_norm (q : Nat) (v : ActualBase q) :
    ‖baseCoordinatesCLM q v‖ = ‖v‖ := by
  calc
    ‖baseCoordinatesCLM q v‖ = ‖zeroStateCoordinates q (baseCoordinatesCLM q v)‖ :=
      (zero_state_norm q _).symm
    _ = ‖sourceIsometry q (v, 0)‖ := congrArg norm (coordinates_source q v)
    _ = ‖v‖ := by
      rw [(sourceIsometry q).norm_map, Prod.norm_def, norm_zero,
        max_eq_left (norm_nonneg v)]

/-- The state-free q+5 dimensional chart, in the ORIGINAL maximum norm. -/
def baseIsometry (q : Nat) : ActualBase q ≃ₗᵢ[ℂ] NativePoint q :=
  LinearIsometryEquiv.ofBounds (baseLinearEquiv q)
    (fun v => (base_coordinates_norm q v).le)
    (fun x => by
      have h := base_coordinates_norm q ((baseLinearEquiv q).symm x)
      change ‖baseLinearEquiv q ((baseLinearEquiv q).symm x)‖ = _ at h
      rw [(baseLinearEquiv q).apply_symm_apply] at h
      exact h.symm.le)

private theorem zero_state_single (q : Nat)
    (c : Option (Fin (q + 2) ⊕ Fin 2)) :
    zeroStateCoordinates q (Pi.single ((jointIndexEquiv (q + 2) 2).symm c) (1 : ℂ)) =
      Pi.single (Sum.inl c) 1 := by
  classical
  funext s
  cases s with
  | inr i => simp [zeroStateCoordinates]
  | inl b =>
    simp [zeroStateCoordinates, Pi.single_apply,
      (jointIndexEquiv (q + 2) 2).symm.injective.eq_iff]

/-- In order: CK spatial normal, Gaussian time, Lambda, and both tangents. -/
theorem inverse_base_directions (q : Nat) :
    (baseIsometry q).symm
        (Pi.single ((jointIndexEquiv (q + 2) 2).symm none) (1 : ℂ)) =
      (normalDirection (P := Fin q → ℂ), 0) ∧
    (baseIsometry q).symm
        (Pi.single ((jointIndexEquiv (q + 2) 2).symm
          (some (Sum.inl ((parameterIndexEquiv q).symm (Sum.inr (0 : Fin 2)))))) 1) =
      ((((0 : Fin q → ℂ), 1), 0), 0) ∧
    (baseIsometry q).symm
        (Pi.single ((jointIndexEquiv (q + 2) 2).symm
          (some (Sum.inl ((parameterIndexEquiv q).symm (Sum.inr (1 : Fin 2)))))) 1) =
      ((0 : CKBase (Fin q → ℂ)), 1) ∧
    ∀ a : Fin 2, (baseIsometry q).symm
        (Pi.single ((jointIndexEquiv (q + 2) 2).symm (some (Sum.inr a))) 1) =
      (tangentDirection (P := Fin q → ℂ) a, 0) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · change ((sourceIsometry q).symm (zeroStateCoordinates q _)).1 = _
    rw [zero_state_single]
    exact congrArg Prod.fst (inverse_coordinate_directions q).1
  · change ((sourceIsometry q).symm (zeroStateCoordinates q _)).1 = _
    rw [zero_state_single]
    exact congrArg Prod.fst (inverse_coordinate_directions q).2.1
  · change ((sourceIsometry q).symm (zeroStateCoordinates q _)).1 = _
    rw [zero_state_single]
    exact congrArg Prod.fst (inverse_coordinate_directions q).2.2.1
  · intro a
    change ((sourceIsometry q).symm (zeroStateCoordinates q _)).1 = _
    rw [zero_state_single]
    exact congrArg Prod.fst ((inverse_coordinate_directions q).2.2.2 a)

def baseCenter (q : Nat) (q0 : Fin q → ℂ) (Lambda0 : ℂ) : ActualBase q :=
  (sourceOrigin q q0 Lambda0).1

def baseChart (q : Nat) (q0 : Fin q → ℂ) (Lambda0 : ℂ)
    (v : ActualBase q) : NativePoint q :=
  baseIsometry q (v - baseCenter q q0 Lambda0)

theorem native_base_chart_inverse (q : Nat) (q0 : Fin q → ℂ)
    (Lambda0 : ℂ) (v : ActualBase q) :
    nativeActualBase q q0 Lambda0 (baseChart q q0 Lambda0 v) = v ∧
    ‖baseChart q q0 Lambda0 v‖ = dist v (baseCenter q q0 Lambda0) := by
  constructor
  · change baseCenter q q0 Lambda0 +
      (baseIsometry q).symm (baseIsometry q (v - baseCenter q q0 Lambda0)) = v
    rw [(baseIsometry q).symm_apply_apply, add_comm, sub_add_cancel]
  · rw [baseChart, (baseIsometry q).norm_map, dist_eq_norm]

private theorem analytic_base_chart (q : Nat) (q0 : Fin q → ℂ)
    (Lambda0 : ℂ) (v : ActualBase q) :
    AnalyticAt ℂ (baseChart q q0 Lambda0) v := by
  exact ((baseIsometry q).toContinuousLinearEquiv.toContinuousLinearMap.analyticAt _).comp
    (f := fun w : ActualBase q => w - baseCenter q q0 Lambda0)
    (analyticAt_id.sub analyticAt_const)

/-- The SAME native correction, with no new choice of solution. -/
def finiteCorrection (q : Nat) (q0 : Fin q → ℂ) (Lambda0 : ℂ)
    (V : Fin 16 → NativePoint q → ℂ) (v : ActualBase q) : FiniteState :=
  fun i => V i (baseChart q q0 Lambda0 v)

def actualState (q : Nat) (q0 : Fin q → ℂ) (Lambda0 : ℂ)
    (V : Fin 16 → NativePoint q → ℂ) (v : ActualBase q) : State :=
  stateRepresentative q V (baseChart q q0 Lambda0 v)

/-- The affine chart's actual Fréchet derivative on a fixed-Lambda slice. -/
theorem fixed_lambda_fderiv (q : Nat) (q0 : Fin q → ℂ) (Lambda0 Lambda : ℂ)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    (W : NativePoint q → F) (v h : CKBase (Fin q → ℂ))
    (hW : AnalyticAt ℂ W (baseChart q q0 Lambda0 (v, Lambda))) :
    fderiv ℂ (fun w => W (baseChart q q0 Lambda0 (w, Lambda))) v h =
      fderiv ℂ W (baseChart q q0 Lambda0 (v, Lambda)) (baseIsometry q (h, 0)) := by
  let E : ActualBase q →L[ℂ] NativePoint q :=
    (baseIsometry q).toContinuousLinearEquiv.toContinuousLinearMap
  have hi : HasFDerivAt (fun w : CKBase (Fin q → ℂ) => (w, Lambda))
      ((ContinuousLinearMap.id ℂ (CKBase (Fin q → ℂ))).prod 0) v :=
    hasFDerivAt_prodMk_left v Lambda
  have hc : HasFDerivAt
      (fun w : CKBase (Fin q → ℂ) => baseChart q q0 Lambda0 (w, Lambda))
      (E.comp ((ContinuousLinearMap.id ℂ (CKBase (Fin q → ℂ))).prod 0)) v := by
    exact E.hasFDerivAt.comp v (hi.sub_const (baseCenter q q0 Lambda0))
  have hd := hW.differentiableAt.hasFDerivAt.comp v hc
  simp only [Function.comp_def] at hd
  rw [hd.fderiv]
  rfl

theorem finite_normal_tangent_transfer (q : Nat) (q0 : Fin q → ℂ)
    (Lambda0 Lambda : ℂ) (V : Fin 16 → NativePoint q → ℂ)
    (v : CKBase (Fin q → ℂ))
    (hV : AnalyticAt ℂ (fun x i => V i x) (baseChart q q0 Lambda0 (v, Lambda))) :
    normalDerivative (fun w => finiteCorrection q q0 Lambda0 V (w, Lambda)) v =
      nativeNormal q V (baseChart q q0 Lambda0 (v, Lambda)) ∧
    tangentDerivative (fun w => finiteCorrection q q0 Lambda0 V (w, Lambda)) v =
      nativeTangent q V (baseChart q q0 Lambda0 (v, Lambda)) := by
  let x := baseChart q q0 Lambda0 (v, Lambda)
  have hn : baseIsometry q (normalDirection (P := Fin q → ℂ), 0) =
      Pi.single ((jointIndexEquiv (q + 2) 2).symm none) (1 : ℂ) := by
    rw [← (inverse_base_directions q).1, (baseIsometry q).apply_symm_apply]
  have ht (a : Fin 2) : baseIsometry q (tangentDirection (P := Fin q → ℂ) a, 0) =
      Pi.single ((jointIndexEquiv (q + 2) 2).symm (some (Sum.inr a))) (1 : ℂ) := by
    rw [← (inverse_base_directions q).2.2.2 a, (baseIsometry q).apply_symm_apply]
  have hd (h : CKBase (Fin q → ℂ)) :
      fderiv ℂ (fun w => finiteCorrection q q0 Lambda0 V (w, Lambda)) v h =
        fderiv ℂ (fun y i => V i y) x (baseIsometry q (h, 0)) :=
    fixed_lambda_fderiv q q0 Lambda0 Lambda (fun y i => V i y) v h hV
  constructor
  · funext i
    change (fderiv ℂ (fun w => finiteCorrection q q0 Lambda0 V (w, Lambda)) v
      normalDirection) i = _
    rw [hd, hn]
    exact (congrArg (fun L => L
      (Pi.single ((jointIndexEquiv (q + 2) 2).symm none) (1 : ℂ)))
        (fderiv_apply hV.differentiableAt i)).symm
  · funext a i
    change (fderiv ℂ (fun w => finiteCorrection q q0 Lambda0 V (w, Lambda)) v
      (tangentDirection a)) i = _
    rw [hd, ht]
    exact (congrArg (fun L => L
      (Pi.single ((jointIndexEquiv (q + 2) 2).symm (some (Sum.inr a))) (1 : ℂ)))
        (fderiv_apply hV.differentiableAt i)).symm

private theorem state_slice_shift (q : Nat) (q0 : Fin q → ℂ)
    (Lambda0 Lambda : ℂ) (V : Fin 16 → NativePoint q → ℂ) :
    (fun w => actualState q q0 Lambda0 V (w, Lambda)) =
      stateShift (unitProfile (Fin q → ℂ))
        (fun w => decodeStateCLM (finiteCorrection q q0 Lambda0 V (w, Lambda))) := by
  funext w
  rfl

private theorem state_decode_encode (q : Nat) (q0 : Fin q → ℂ)
    (Lambda0 Lambda : ℂ) (V : Fin 16 → NativePoint q → ℂ) :
    (fun w => stateIsometry
      (decodeStateCLM (finiteCorrection q q0 Lambda0 V (w, Lambda)))) =
      (fun w => finiteCorrection q q0 Lambda0 V (w, Lambda)) := by
  funext w
  exact stateIsometry.apply_symm_apply _

/-- One native CK call, followed by actual calculus, gives the original
CKBase Equation. Lambda is retained as an analytic parameter of the family. -/
theorem exists_actual_base_unit_family (q : Nat)
    (gamma : (Fin q → ℂ) → SpatialField)
    (Sigma : (Fin q → ℂ) → Point → SpatialMatrix)
    (q0 : Fin q → ℂ) (Lambda0 : ℂ)
    (hsym : ∀ p x i j, gamma p x i j = gamma p x j i)
    (hgamma : ∀ i j, AnalyticAt ℂ
      (fun v : CoefficientBase (Fin q → ℂ) => gamma v.1 v.2 i j) (q0, 0))
    (hdet : (gamma q0 (0 : Point)).det ≠ 0)
    (h00 : (gamma q0 (0 : Point))⁻¹ 0 0 ≠ 0)
    (hSigma : ∀ i j, AnalyticAt ℂ
      (fun v : CoefficientBase (Fin q → ℂ) => Sigma v.1 v.2 i j) (q0, 0)) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∃ V : Fin 16 → NativePoint q → ℂ,
      AnalyticOnNhd ℂ (finiteCorrection q q0 Lambda0 V)
        (Metric.ball (baseCenter q q0 Lambda0) ρ) ∧
      AnalyticOnNhd ℂ (actualState q q0 Lambda0 V)
        (Metric.ball (baseCenter q q0 Lambda0) ρ) ∧
      (∀ v : ActualBase q, dist v (baseCenter q q0 Lambda0) < ρ → v.1.2.1 = 0 →
        actualState q q0 Lambda0 V v = unitProfile (Fin q → ℂ) 0) ∧
      ∀ v : ActualBase q, dist v (baseCenter q q0 Lambda0) < ρ →
        Equation gamma Sigma v.2 (fun w => actualState q q0 Lambda0 V (w, v.2)) v.1 := by
  obtain ⟨ρ, hρ, V, hV, hState, hPlane, hPDE⟩ :=
    exists_native_unit_profile_family q gamma Sigma q0 Lambda0
      hsym hgamma hdet h00 hSigma
  have hIn (v : ActualBase q) (hv : dist v (baseCenter q q0 Lambda0) < ρ) :
      baseChart q q0 Lambda0 v ∈ Metric.ball (0 : NativePoint q) ρ := by
    rw [Metric.mem_ball, dist_zero_right, (native_base_chart_inverse q q0 Lambda0 v).2]
    exact hv
  have hFin : AnalyticOnNhd ℂ (finiteCorrection q q0 Lambda0 V)
      (Metric.ball (baseCenter q q0 Lambda0) ρ) := by
    intro v hv
    exact (hV _ (hIn v hv)).comp (f := baseChart q q0 Lambda0)
      (analytic_base_chart q q0 Lambda0 v)
  have hSt : AnalyticOnNhd ℂ (actualState q q0 Lambda0 V)
      (Metric.ball (baseCenter q q0 Lambda0) ρ) := by
    intro v hv
    exact (hState _ (hIn v hv)).comp (f := baseChart q q0 Lambda0)
      (analytic_base_chart q q0 Lambda0 v)
  refine ⟨ρ, hρ, V, hFin, hSt, ?_, ?_⟩
  · intro v hv hz
    have hp := (native_actual_base_normal_lambda q q0 Lambda0
      (baseChart q q0 Lambda0 v)).1
    rw [(native_base_chart_inverse q q0 Lambda0 v).1] at hp
    exact hPlane _ (by
      rw [(native_base_chart_inverse q q0 Lambda0 v).2]
      exact hv) (hp.symm.trans hz)
  · intro v hv
    have hnht := finite_normal_tangent_transfer q q0 Lambda0 v.2 V v.1
      (hV _ (hIn v hv))
    have hp := hPDE (baseChart q q0 Lambda0 v) (by
      rw [(native_base_chart_inverse q q0 Lambda0 v).2]
      exact hv)
    rw [(native_base_chart_inverse q q0 Lambda0 v).1] at hp
    have hU : AnalyticAt ℂ
        (fun w => decodeStateCLM (finiteCorrection q q0 Lambda0 V (w, v.2))) v.1 := by
      have hi : AnalyticAt ℂ (fun w : CKBase (Fin q → ℂ) => (w, v.2)) v.1 :=
        analyticAt_id.prod analyticAt_const
      exact (decodeStateCLM.analyticAt _).comp
        (f := fun w => finiteCorrection q q0 Lambda0 V (w, v.2))
        ((hFin v hv).comp (f := fun w : CKBase (Fin q → ℂ) => (w, v.2)) hi)
    rw [state_slice_shift]
    apply (equation_iff_finite_shifted gamma Sigma v.2 (unitProfile (Fin q → ℂ))
      (fun w => decodeStateCLM (finiteCorrection q q0 Lambda0 V (w, v.2))) v.1
      ((unitProfile_analytic_and_phi_unit (P := Fin q → ℂ) v.1).1) hU).mpr
    have hValue : stateIsometry (decodeStateCLM (finiteCorrection q q0 Lambda0 V v)) =
        finiteCorrection q q0 Lambda0 V v := stateIsometry.apply_symm_apply _
    rw [state_decode_encode, hValue, hnht.1, hnht.2]
    exact hp

/-! The actual four-coordinate Point chart is a permutation, not a
replacement Euclidean norm. It is proved separately before restricting Lambda. -/

def pointInverseCLM : Point →L[ℂ] (ℂ × (ℂ × TangentPoint)) :=
  (ContinuousLinearMap.proj (chartIndex 0)).prod
    ((ContinuousLinearMap.proj normalCoordinate).prod
      (ContinuousLinearMap.pi (fun a : Fin 2 =>
        ContinuousLinearMap.proj (chartIndex a.succ.succ))))

theorem point_inverse_left (w : ℂ × (ℂ × TangentPoint)) :
    pointInverseCLM (ckPointCLM w) = w := by
  have h := ckPoint_coordinates w.1 w.2.1 w.2.2
  have h0 : (pointInverseCLM (ckPointCLM w)).1 = w.1 := h.1
  have hn : (pointInverseCLM (ckPointCLM w)).2.1 = w.2.1 := by
    change ckPoint w.1 w.2.1 w.2.2 (chartIndex (0 : SpatialIndex).succ) = w.2.1
    exact h.2.1
  have ht : (pointInverseCLM (ckPointCLM w)).2.2 = w.2.2 := funext h.2.2
  exact Prod.ext h0 (Prod.ext hn ht)

theorem point_inverse_right (x : Point) : ckPointCLM (pointInverseCLM x) = x := by
  have h := ckPoint_coordinates (x (chartIndex 0)) (x normalCoordinate)
    (fun a : Fin 2 => x (chartIndex a.succ.succ))
  funext i
  obtain ⟨j, rfl⟩ := chartIndex.surjective i
  fin_cases j
  · exact h.1
  · exact h.2.1
  · exact h.2.2 (0 : Fin 2)
  · exact h.2.2 (1 : Fin 2)

def pointLinearEquiv : (ℂ × (ℂ × TangentPoint)) ≃ₗ[ℂ] Point where
  toFun := ckPointCLM
  invFun := pointInverseCLM
  left_inv := point_inverse_left
  right_inv := point_inverse_right
  map_add' := map_add ckPointCLM
  map_smul' := map_smul ckPointCLM

theorem point_forward_norm_le (w : ℂ × (ℂ × TangentPoint)) :
    ‖ckPointCLM w‖ ≤ ‖w‖ := by
  have h := ckPoint_coordinates w.1 w.2.1 w.2.2
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg w)).mpr
  intro i
  obtain ⟨j, rfl⟩ := chartIndex.surjective i
  fin_cases j
  · change ‖ckPoint w.1 w.2.1 w.2.2 (chartIndex 0)‖ ≤ ‖w‖
    rw [h.1]; exact norm_fst_le w
  · change ‖ckPoint w.1 w.2.1 w.2.2 (chartIndex (0 : SpatialIndex).succ)‖ ≤ ‖w‖
    rw [h.2.1]; exact (norm_fst_le w.2).trans (norm_snd_le w)
  · change ‖ckPoint w.1 w.2.1 w.2.2 (chartIndex (0 : Fin 2).succ.succ)‖ ≤ ‖w‖
    rw [h.2.2 (0 : Fin 2)]
    exact (norm_le_pi_norm w.2.2 0).trans ((norm_snd_le w.2).trans (norm_snd_le w))
  · change ‖ckPoint w.1 w.2.1 w.2.2 (chartIndex (1 : Fin 2).succ.succ)‖ ≤ ‖w‖
    rw [h.2.2 (1 : Fin 2)]
    exact (norm_le_pi_norm w.2.2 1).trans ((norm_snd_le w.2).trans (norm_snd_le w))

theorem point_inverse_norm_le (x : Point) : ‖pointInverseCLM x‖ ≤ ‖x‖ := by
  change max ‖x (chartIndex 0)‖
    (max ‖x normalCoordinate‖ ‖fun a : Fin 2 => x (chartIndex a.succ.succ)‖) ≤ ‖x‖
  exact max_le (norm_le_pi_norm x _) (max_le (norm_le_pi_norm x _)
    ((pi_norm_le_iff_of_nonneg (norm_nonneg x)).mpr (fun a => norm_le_pi_norm x _)))

def pointIsometry : (ℂ × (ℂ × TangentPoint)) ≃ₗᵢ[ℂ] Point :=
  LinearIsometryEquiv.ofBounds pointLinearEquiv point_forward_norm_le point_inverse_norm_le

theorem point_inverse_directions :
    pointInverseCLM (Pi.single (chartIndex 0) (1 : ℂ)) = (1, 0) ∧
    pointInverseCLM (Pi.single normalCoordinate (1 : ℂ)) = (0, (1, 0)) ∧
    ∀ a : Fin 2, pointInverseCLM (Pi.single (chartIndex a.succ.succ) (1 : ℂ)) =
      (0, (0, Pi.single a 1)) := by
  classical
  have hn (a : Fin 2) : a.succ.succ ≠ (1 : Fin 4) := by fin_cases a <;> decide
  have hn' (a : Fin 2) : (1 : Fin 4) ≠ a.succ.succ := (hn a).symm
  refine ⟨?_, ?_, ?_⟩
  · ext <;> simp [pointInverseCLM, normalCoordinate, chartIndex.injective.eq_iff]
  · ext <;> simp [pointInverseCLM, normalCoordinate, chartIndex.injective.eq_iff, hn]
  · intro a
    ext <;> simp [pointInverseCLM, normalCoordinate, Pi.single_apply,
      chartIndex.injective.eq_iff, hn']

variable (P : Type*) [NormedAddCommGroup P] [NormedSpace ℂ P]

def coefficientLinearEquiv : CKBase P ≃ₗ[ℂ] CoefficientBase P where
  toFun := chartCoefficientCLM
  invFun v := ((v.1, (pointInverseCLM v.2).1), (pointInverseCLM v.2).2)
  left_inv v := by
    have h := point_inverse_left (v.1.2, v.2)
    change ((v.1.1, (pointInverseCLM (ckPointCLM (v.1.2, v.2))).1),
      (pointInverseCLM (ckPointCLM (v.1.2, v.2))).2) = v
    rw [h]
  right_inv v := Prod.ext rfl (point_inverse_right v.2)
  map_add' := map_add chartCoefficientCLM
  map_smul' := map_smul chartCoefficientCLM

theorem coefficient_norm (v : CKBase P) : ‖coefficientLinearEquiv P v‖ = ‖v‖ := by
  change max ‖v.1.1‖ ‖pointIsometry (v.1.2, v.2)‖ =
    max (max ‖v.1.1‖ ‖v.1.2‖) ‖v.2‖
  rw [pointIsometry.norm_map, Prod.norm_def, max_assoc]

/-- This chart is available for an arbitrary P, but the existence theorems
below apply ONLY to the explicitly finite P = Fin q -> complex. -/
def coefficientIsometry : CKBase P ≃ₗᵢ[ℂ] CoefficientBase P :=
  LinearIsometryEquiv.ofBounds (coefficientLinearEquiv P)
    (fun v => (coefficient_norm P v).le)
    (fun x => by
      have h := coefficient_norm P ((coefficientLinearEquiv P).symm x)
      rw [(coefficientLinearEquiv P).apply_symm_apply] at h
      exact h.symm.le)

variable {P}

def coefficientState (q : Nat) (q0 : Fin q → ℂ) (Lambda0 : ℂ)
    (V : Fin 16 → NativePoint q → ℂ) (v : CoefficientBase (Fin q → ℂ)) : State :=
  actualState q q0 Lambda0 V ((coefficientIsometry (Fin q → ℂ)).symm v, Lambda0)

theorem fixed_coefficient_distance (q : Nat) (q0 : Fin q → ℂ) (Lambda0 : ℂ)
    (v : CoefficientBase (Fin q → ℂ)) :
    dist (((coefficientIsometry (Fin q → ℂ)).symm v), Lambda0)
      (baseCenter q q0 Lambda0) = dist v (q0, (0 : Point)) := by
  have hz : (coefficientIsometry (Fin q → ℂ)).symm (q0, (0 : Point)) =
      (((q0, 0), (0, 0)) : CKBase (Fin q → ℂ)) := by
    rfl
  rw [dist_eq_norm, dist_eq_norm]
  change max ‖(coefficientIsometry (Fin q → ℂ)).symm v - ((q0, 0), (0, 0))‖
    ‖Lambda0 - Lambda0‖ = ‖v - (q0, (0 : Point))‖
  rw [sub_self, norm_zero, max_eq_left (norm_nonneg _), ← hz, ← map_sub,
    (coefficientIsometry (Fin q → ℂ)).symm.norm_map]

private theorem coefficient_state_pullback (q : Nat) (q0 : Fin q → ℂ) (Lambda0 : ℂ)
    (V : Fin 16 → NativePoint q → ℂ) :
    chartPullback (coefficientState q q0 Lambda0 V) =
      fun v => actualState q q0 Lambda0 V (v, Lambda0) := by
  funext v
  change actualState q q0 Lambda0 V
    ((coefficientIsometry (Fin q → ℂ)).symm
      (coefficientIsometry (Fin q → ℂ) v), Lambda0) = _
  rw [(coefficientIsometry (Fin q → ℂ)).symm_apply_apply]

/-- Actual analytic State existence on the SAME positive original-Pi ball
at (q0,physical point0), with arbitrary fixed Lambda0. This is a first-order
State equation; it does not assert the separate integrability conclusion. -/
theorem exists_actual_point_unit_family (q : Nat)
    (gamma : (Fin q → ℂ) → SpatialField)
    (Sigma : (Fin q → ℂ) → Point → SpatialMatrix)
    (q0 : Fin q → ℂ) (Lambda0 : ℂ)
    (hsym : ∀ p x i j, gamma p x i j = gamma p x j i)
    (hgamma : ∀ i j, AnalyticAt ℂ
      (fun v : CoefficientBase (Fin q → ℂ) => gamma v.1 v.2 i j) (q0, 0))
    (hdet : (gamma q0 (0 : Point)).det ≠ 0)
    (h00 : (gamma q0 (0 : Point))⁻¹ 0 0 ≠ 0)
    (hSigma : ∀ i j, AnalyticAt ℂ
      (fun v : CoefficientBase (Fin q → ℂ) => Sigma v.1 v.2 i j) (q0, 0)) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∃ V : Fin 16 → NativePoint q → ℂ,
      AnalyticOnNhd ℂ (coefficientState q q0 Lambda0 V)
        (Metric.ball (q0, (0 : Point)) ρ) ∧
      (∀ v : CoefficientBase (Fin q → ℂ), dist v (q0, (0 : Point)) < ρ →
        v.2 normalCoordinate = 0 →
          coefficientState q q0 Lambda0 V v = unitProfile (Fin q → ℂ) 0) ∧
      ∀ v : CoefficientBase (Fin q → ℂ), dist v (q0, (0 : Point)) < ρ →
        PointEquation gamma Sigma Lambda0 (coefficientState q q0 Lambda0 V) v := by
  obtain ⟨ρ, hρ, V, _hFin, hState, hPlane, hEq⟩ :=
    exists_actual_base_unit_family q gamma Sigma q0 Lambda0 hsym hgamma hdet h00 hSigma
  have hIn (v : CoefficientBase (Fin q → ℂ)) (hv : dist v (q0, (0 : Point)) < ρ) :
      (((coefficientIsometry (Fin q → ℂ)).symm v), Lambda0) ∈
        Metric.ball (baseCenter q q0 Lambda0) ρ := by
    rw [Metric.mem_ball, fixed_coefficient_distance]
    exact hv
  have hAn : AnalyticOnNhd ℂ (coefficientState q q0 Lambda0 V)
      (Metric.ball (q0, (0 : Point)) ρ) := by
    intro v hv
    have hmap : AnalyticAt ℂ
        (fun w : CoefficientBase (Fin q → ℂ) =>
          ((coefficientIsometry (Fin q → ℂ)).symm w, Lambda0)) v := by
      let L : CoefficientBase (Fin q → ℂ) →L[ℂ] CKBase (Fin q → ℂ) :=
        (coefficientIsometry (Fin q → ℂ)).symm.toContinuousLinearEquiv.toContinuousLinearMap
      have ha : AnalyticAt ℂ (fun w => (L w, Lambda0)) v :=
        (L.analyticAt v).prod analyticAt_const
      have hfun : (fun w => (L w, Lambda0)) =
          (fun w => ((coefficientIsometry (Fin q → ℂ)).symm w, Lambda0)) := by
        funext w
        rfl
      rw [hfun] at ha
      exact ha
    exact (hState _ (hIn v hv)).comp
      (f := fun w : CoefficientBase (Fin q → ℂ) =>
        ((coefficientIsometry (Fin q → ℂ)).symm w, Lambda0)) hmap
  refine ⟨ρ, hρ, V, hAn, ?_, ?_⟩
  · intro v hv hz
    apply hPlane _ (by rw [fixed_coefficient_distance]; exact hv)
    exact hz
  · intro v hv
    let b := (coefficientIsometry (Fin q → ℂ)).symm v
    have hb : (b.1.1, ckPoint b.1.2 b.2.1 b.2.2) = v :=
      (coefficientIsometry (Fin q → ℂ)).apply_symm_apply v
    have ha : AnalyticAt ℂ (coefficientState q q0 Lambda0 V)
        (b.1.1, ckPoint b.1.2 b.2.1 b.2.2) := by
      rw [hb]
      exact hAn v hv
    have he := hEq (b, Lambda0) (by
      change dist (((coefficientIsometry (Fin q → ℂ)).symm v), Lambda0)
        (baseCenter q q0 Lambda0) < ρ
      rw [fixed_coefficient_distance]
      exact hv)
    rw [← coefficient_state_pullback q q0 Lambda0 V] at he
    have hp := (point_equation_iff_chart gamma Sigma Lambda0
      (coefficientState q q0 Lambda0 V) b ha).mpr he
    simpa only [hb] using hp

end ProjectiveTwistorEinsteinGerms.ActualConstraintEquationTransfer


namespace ProjectiveTwistorEinsteinGerms.ActualConstraintSolution

open FixedTangent PlaneWaves CoordinateFields CKConstraintNormal
open GaussianCoordinateResidual GaussianCoordinateConnection
open ActualConstraintPrincipal
open ActualConstraintJets ActualScalarConstraintNormal ActualConstraintFirstOrderSystem
open ActualConstraintFirstOrderIntegrability
open ActualConstraintGradientLinearData ActualConstraintPaperInitialProfile
open ActualConstraintEquationTransfer
open scoped Topology
open Filter

private theorem analytic_state_entry
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℂ P]
    {U : ActualConstraintJets.CoefficientBase P → State} {v : ActualConstraintJets.CoefficientBase P}
    (hU : AnalyticAt ℂ U v) (row : StateRow) (c : Component) :
    AnalyticAt ℂ (fun w : ActualConstraintJets.CoefficientBase P => U w row c) v := by
  let L : State →L[ℂ] ℂ :=
    (ContinuousLinearMap.proj (R := ℂ) c : (Component → ℂ) →L[ℂ] ℂ).comp
      (ContinuousLinearMap.proj (R := ℂ) row : State →L[ℂ] (Component → ℂ))
  simpa only [L, Function.comp_def, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply] using!
    (L.analyticAt (U v)).comp (f := U) hU

/-- The original actual vector/scalar constraints, with the constant
X=0/phi=1 and zero-normal-derivative data on the whole initial plane.
Only actual coefficient germs, global metric symmetry, and seed units are
inputs. The same constructed State and a possibly smaller positive ball
are retained throughout. No conformal-data or Einstein conclusion is made. -/
theorem exists_actual_unit_profile_constraints (q : Nat)
    (gamma : (Fin q → ℂ) → GaussianCoordinateResidual.SpatialField)
    (Sigma : (Fin q → ℂ) → Point → SpatialMatrix)
    (q0 : Fin q → ℂ) (Lambda0 : ℂ)
    (hsym : ∀ p x i j, gamma p x i j = gamma p x j i)
    (hgamma : ∀ i j, AnalyticAt ℂ
      (fun v : ActualConstraintJets.CoefficientBase (Fin q → ℂ) => gamma v.1 v.2 i j) (q0, 0))
    (hdet : (gamma q0 (0 : Point)).det ≠ 0)
    (h00 : (gamma q0 (0 : Point))⁻¹ 0 0 ≠ 0)
    (hSigma : ∀ i j, AnalyticAt ℂ
      (fun v : ActualConstraintJets.CoefficientBase (Fin q → ℂ) => Sigma v.1 v.2 i j) (q0, 0)) :
    ∃ r : ℝ, 0 < r ∧ ∃ U : ActualConstraintJets.CoefficientBase (Fin q → ℂ) → State,
      AnalyticOnNhd ℂ U (Metric.ball (q0, (0 : Point)) r) ∧
      AnalyticOnNhd ℂ (fun v : ActualConstraintJets.CoefficientBase (Fin q → ℂ) =>
        recoveredX U v.1 v.2) (Metric.ball (q0, (0 : Point)) r) ∧
      AnalyticOnNhd ℂ (fun v : ActualConstraintJets.CoefficientBase (Fin q → ℂ) =>
        recoveredPhi U v.1 v.2) (Metric.ball (q0, (0 : Point)) r) ∧
      (∀ v ∈ Metric.ball (q0, (0 : Point)) r,
        Equation gamma Sigma Lambda0 U v) ∧
      InitialCompatible U (Metric.ball (q0, (0 : Point)) r) ∧
      (∀ v ∈ Metric.ball (q0, (0 : Point)) r,
        U v = ActualConstraintFirstOrderSystem.actualState (lowerValue U v.1) v.2) ∧
      (∀ v ∈ Metric.ball (q0, (0 : Point)) r,
        (∀ i j, AnalyticAt ℂ
          (fun w : ActualConstraintJets.CoefficientBase (Fin q → ℂ) => gamma w.1 w.2 i j) v) ∧
        (∀ i j, AnalyticAt ℂ
          (fun w : ActualConstraintJets.CoefficientBase (Fin q → ℂ) => Sigma w.1 w.2 i j) v) ∧
        (gamma v.1 v.2).det ≠ 0 ∧
        (gamma v.1 v.2)⁻¹ 0 0 ≠ 0 ∧
        recoveredPhi U v.1 v.2 ≠ 0 ∧
        raisedDivL (gamma v.1) (recoveredX U v.1) v.2 =
          -raisedDivTensor (gamma v.1) (Sigma v.1) v.2 ∧
        scalarConstraint (gamma v.1) (Sigma v.1) (recoveredX U v.1)
          (recoveredPhi U v.1) Lambda0 v.2 = 0) ∧
      (∀ v ∈ Metric.ball (q0, (0 : Point)) r,
        v.2 normalCoordinate = 0 →
        (∀ k : SpatialIndex, recoveredX U v.1 v.2 k = 0) ∧
        recoveredPhi U v.1 v.2 = 1 ∧
        (∀ k : SpatialIndex,
          spatialPartial 0 (fun y => recoveredX U v.1 y k) v.2 = 0) ∧
        spatialPartial 0 (recoveredPhi U v.1) v.2 = 0) := by
  obtain ⟨rho, hrho, V, hAn0, hPlane0, hPoint0⟩ :=
    exists_actual_point_unit_family q gamma Sigma q0 Lambda0
      hsym hgamma hdet h00 hSigma
  let U : ActualConstraintJets.CoefficientBase (Fin q → ℂ) → State :=
    coefficientState q q0 Lambda0 V
  have hUnit : unitProfile (Fin q → ℂ) 0 = unitState := by rfl
  have hCenter : U (q0, (0 : Point)) = unitState := by
    have h := hPlane0 (q0, (0 : Point)) (by simpa using hrho) (by rfl)
    exact h.trans hUnit
  have hPhiCenter : U (q0, (0 : Point)) none (.inr ()) ≠ 0 := by
    rw [hCenter]
    exact one_ne_zero
  have hUCenter : AnalyticAt ℂ U (q0, (0 : Point)) :=
    hAn0 (q0, (0 : Point)) (Metric.mem_ball_self hrho)
  have hPhiNear : ∀ᶠ v : ActualConstraintJets.CoefficientBase (Fin q → ℂ)
      in 𝓝 (q0, (0 : Point)), U v none (.inr ()) ≠ 0 :=
    (analytic_state_entry hUCenter none (.inr ())).continuousAt.eventually_ne hPhiCenter
  have hGammaNear : ∀ᶠ v : ActualConstraintJets.CoefficientBase (Fin q → ℂ)
      in 𝓝 (q0, (0 : Point)), ∀ i j, AnalyticAt ℂ
        (fun w : ActualConstraintJets.CoefficientBase (Fin q → ℂ) => gamma w.1 w.2 i j) v :=
    Filter.eventually_all.mpr (fun i => Filter.eventually_all.mpr
      (fun j => (hgamma i j).eventually_analyticAt))
  have hSigmaNear : ∀ᶠ v : ActualConstraintJets.CoefficientBase (Fin q → ℂ)
      in 𝓝 (q0, (0 : Point)), ∀ i j, AnalyticAt ℂ
        (fun w : ActualConstraintJets.CoefficientBase (Fin q → ℂ) => Sigma w.1 w.2 i j) v :=
    Filter.eventually_all.mpr (fun i => Filter.eventually_all.mpr
      (fun j => (hSigma i j).eventually_analyticAt))
  have hUnitsNear := eventually_joint_normal_units gamma hgamma hdet h00
  have hNear : ∀ᶠ v : ActualConstraintJets.CoefficientBase (Fin q → ℂ)
      in 𝓝 (q0, (0 : Point)),
      v ∈ Metric.ball (q0, (0 : Point)) rho ∧
      (∀ i j, AnalyticAt ℂ
        (fun w : ActualConstraintJets.CoefficientBase (Fin q → ℂ) => gamma w.1 w.2 i j) v) ∧
      (∀ i j, AnalyticAt ℂ
        (fun w : ActualConstraintJets.CoefficientBase (Fin q → ℂ) => Sigma w.1 w.2 i j) v) ∧
      (gamma v.1 v.2).det ≠ 0 ∧ (gamma v.1 v.2)⁻¹ 0 0 ≠ 0 ∧
      U v none (.inr ()) ≠ 0 := by
    filter_upwards [Metric.ball_mem_nhds (q0, (0 : Point)) hrho,
      hGammaNear, hSigmaNear, hUnitsNear, hPhiNear] with v hv hg hs hu hp
    exact ⟨hv, hg, hs, hu.1, hu.2, hp⟩
  obtain ⟨epsilon, hepsilon, hBall⟩ := Metric.mem_nhds_iff.mp hNear
  let r : ℝ := min rho epsilon
  have hr : 0 < r := lt_min hrho hepsilon
  have hSub : Metric.ball (q0, (0 : Point)) r ⊆
      Metric.ball (q0, (0 : Point)) epsilon := by
    intro v hv
    rw [Metric.mem_ball] at hv ⊢
    exact hv.trans_le (min_le_right rho epsilon)
  have hData (v : ActualConstraintJets.CoefficientBase (Fin q → ℂ))
      (hv : v ∈ Metric.ball (q0, (0 : Point)) r) := hBall (hSub hv)
  have hU : AnalyticOnNhd ℂ U (Metric.ball (q0, (0 : Point)) r) := by
    intro v hv
    exact hAn0 v (hData v hv).1
  have hEquation : ∀ v ∈ Metric.ball (q0, (0 : Point)) r,
      Equation gamma Sigma Lambda0 U v := by
    intro v hv
    have h := hPoint0 v (by simpa only [Metric.mem_ball] using (hData v hv).1)
    change Equation gamma Sigma Lambda0 U v at h
    exact h
  have hPlane : ∀ v ∈ Metric.ball (q0, (0 : Point)) r,
      v.2 normalCoordinate = 0 → U v = unitState := by
    intro v hv hz
    have h := hPlane0 v (by simpa only [Metric.mem_ball] using (hData v hv).1) hz
    exact h.trans hUnit
  have hi : InitialCompatible U (Metric.ball (q0, (0 : Point)) r) :=
    initialCompatible_of_unit_profile gamma Sigma Lambda0 U q0 (0 : Point) r
      hr (by rfl) hU hEquation hPlane
  have hRecover := recover_actual_state gamma Sigma Lambda0 U q0 (0 : Point) r
    hr (by rfl) hU hEquation hi
  have hXAn : AnalyticOnNhd ℂ
      (fun v : ActualConstraintJets.CoefficientBase (Fin q → ℂ) => recoveredX U v.1 v.2)
      (Metric.ball (q0, (0 : Point)) r) := by
    intro v hv
    apply AnalyticAt.pi
    intro k
    simpa only [recoveredX] using analytic_state_entry (hU v hv) none (.inl k)
  have hPhiAn : AnalyticOnNhd ℂ
      (fun v : ActualConstraintJets.CoefficientBase (Fin q → ℂ) => recoveredPhi U v.1 v.2)
      (Metric.ball (q0, (0 : Point)) r) := by
    intro v hv
    simpa only [recoveredPhi] using analytic_state_entry (hU v hv) none (.inr ())
  refine ⟨r, hr, U, hU, hXAn, hPhiAn, hEquation, hi, hRecover, ?_, ?_⟩
  · intro v hv
    obtain ⟨_hv0, hg, hs, hd, hn, hp⟩ := hData v hv
    have hgFixed (i j : SpatialIndex) :
        AnalyticAt ℂ (fun y => gamma v.1 y i j) v.2 :=
      (hg i j).comp (f := fun y : Point => (v.1, y))
        (analyticAt_const.prod analyticAt_id)
    have hsFixed (i j : SpatialIndex) :
        AnalyticAt ℂ (fun y => Sigma v.1 y i j) v.2 :=
      (hs i j).comp (f := fun y : Point => (v.1, y))
        (analyticAt_const.prod analyticAt_id)
    have hConstraints := original_constraints_of_first_order gamma Sigma Lambda0 U
      q0 (0 : Point) r hr (by rfl) hU hEquation hi v.1 v.2 hv
      (hsym v.1) hgFixed hd hn hsFixed hp
    refine ⟨hg, hs, hd, hn, ?_, hConstraints.1, hConstraints.2⟩
    simpa only [recoveredPhi] using hp
  · intro v hv hz
    have hInitial : U v = unitState := hPlane v hv hz
    have hNormalZero (c : Component) :
        spatialPartial 0 (fun y => lowerValue U v.1 y c) v.2 = 0 := by
      have hRec := congrArg (fun T : State => T (some (0 : SpatialIndex)) c)
        (hRecover v hv)
      have hRow : U v (some (0 : SpatialIndex)) c = 0 := by
        rw [hInitial]
        cases c <;> rfl
      change U v (some (0 : SpatialIndex)) c =
        spatialPartial 0 (fun y => lowerValue U v.1 y c) v.2 at hRec
      exact hRec.symm.trans hRow
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro k
      change U v none (.inl k) = 0
      rw [hInitial]
      rfl
    · change U v none (.inr ()) = 1
      rw [hInitial]
      rfl
    · intro k
      simpa only [recoveredX, lowerValue] using hNormalZero (.inl k)
    · change spatialPartial 0 (fun y => U (v.1, y) none (.inr ())) v.2 = 0
      simpa only [lowerValue] using hNormalZero (.inr ())

end ProjectiveTwistorEinsteinGerms.ActualConstraintSolution


namespace ProjectiveTwistorEinsteinGerms.ActualConstraintJointLambdaSolution

open FixedTangent PlaneWaves CoordinateFields CKConstraintNormal
open GaussianCoordinateResidual GaussianCoordinateConnection ActualConstraintPrincipal
open ActualConstraintJets ActualScalarConstraintNormal ActualConstraintFirstOrderSystem
open ActualConstraintFiniteCKAdapter ActualConstraintFirstOrderIntegrability
open ActualConstraintGradientLinearData ActualConstraintPaperInitialProfile
open ActualConstraintEquationTransfer ActualConstraintAnalyticExistence
open scoped Topology
open Filter

section Chart

variable (P : Type*) [NormedAddCommGroup P] [NormedSpace ℂ P]

/-- Reassociate the actual CKBase/Lambda variables as ((q,Lambda),Point).
The Point map is the existing actual four-coordinate isometric chart. -/
def jointCoefficientLinearEquiv : (CKBase P × ℂ) ≃ₗ[ℂ] CoefficientBase (P × ℂ) where
  toFun v := (((coefficientIsometry P v.1).1, v.2), (coefficientIsometry P v.1).2)
  invFun w := ((coefficientIsometry P).symm (w.1.1, w.2), w.1.2)
  left_inv v := by
    apply Prod.ext
    · exact (coefficientIsometry P).symm_apply_apply v.1
    · rfl
  right_inv w := by
    have h := (coefficientIsometry P).apply_symm_apply (w.1.1, w.2)
    change ((((coefficientIsometry P) ((coefficientIsometry P).symm (w.1.1, w.2))).1,
      w.1.2), ((coefficientIsometry P) ((coefficientIsometry P).symm (w.1.1, w.2))).2) = w
    rw [h]
  map_add' v w := by ext <;> simp [map_add]
  map_smul' a v := by ext <;> simp [map_smul]

theorem joint_coefficient_norm (v : CKBase P × ℂ) :
    ‖jointCoefficientLinearEquiv P v‖ = ‖v‖ := by
  change max (max ‖(coefficientIsometry P v.1).1‖ ‖v.2‖)
      ‖(coefficientIsometry P v.1).2‖ = max ‖v.1‖ ‖v.2‖
  rw [max_right_comm]
  change max ‖coefficientIsometry P v.1‖ ‖v.2‖ = max ‖v.1‖ ‖v.2‖
  rw [(coefficientIsometry P).norm_map]

/-- Original product/Pi maximum norms;no radius factor is introduced. -/
def jointCoefficientIsometry : (CKBase P × ℂ) ≃ₗᵢ[ℂ] CoefficientBase (P × ℂ) :=
  LinearIsometryEquiv.ofBounds (jointCoefficientLinearEquiv P)
    (fun v => (joint_coefficient_norm P v).le)
    (fun w => by
      have h := joint_coefficient_norm P ((jointCoefficientLinearEquiv P).symm w)
      rw [(jointCoefficientLinearEquiv P).apply_symm_apply] at h
      exact h.symm.le)

end Chart

/-- The SAME V,with Lambda as a genuine variable,not reset to Lambda0. -/
def jointState (q : Nat) (q0 : Fin q → ℂ) (Lambda0 : ℂ)
    (V : Fin 16 → NativePoint q → ℂ)
    (w : CoefficientBase ((Fin q → ℂ) × ℂ)) : State :=
  ActualConstraintEquationTransfer.actualState q q0 Lambda0 V
    ((jointCoefficientIsometry (Fin q → ℂ)).symm w)

private theorem joint_center (q : Nat) (q0 : Fin q → ℂ) (Lambda0 : ℂ) :
    jointCoefficientIsometry (Fin q → ℂ) (baseCenter q q0 Lambda0) =
      ((q0, Lambda0), (0 : Point)) := by
  have hz : ckPoint 0 0 (0 : TangentPoint) = (0 : Point) := by
    change ckPointCLM (0 : ℂ × (ℂ × TangentPoint)) = 0
    exact map_zero _
  change ((q0, Lambda0), ckPoint 0 0 (0 : TangentPoint)) = ((q0, Lambda0), (0 : Point))
  rw [hz]

private theorem joint_distance (q : Nat) (q0 : Fin q → ℂ) (Lambda0 : ℂ)
    (w : CoefficientBase ((Fin q → ℂ) × ℂ)) :
    dist ((jointCoefficientIsometry (Fin q → ℂ)).symm w) (baseCenter q q0 Lambda0) =
      dist w ((q0, Lambda0), (0 : Point)) := by
  have h := (jointCoefficientIsometry (Fin q → ℂ)).dist_map
    ((jointCoefficientIsometry (Fin q → ℂ)).symm w) (baseCenter q q0 Lambda0)
  rw [(jointCoefficientIsometry (Fin q → ℂ)).apply_symm_apply, joint_center] at h
  exact h.symm

private theorem joint_ball_iff {P : Type*} [NormedAddCommGroup P] [NormedSpace ℂ P]
    (q0 : P) (Lambda0 : ℂ) (r : ℝ) (w : CoefficientBase (P × ℂ)) :
    w ∈ Metric.ball ((q0, Lambda0), (0 : Point)) r ↔
      w.1.2 ∈ Metric.ball Lambda0 r ∧ (w.1.1, w.2) ∈ Metric.ball (q0, (0 : Point)) r := by
  simp only [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
  constructor
  · rintro ⟨⟨hq, hl⟩, hx⟩
    exact ⟨hl, hq, hx⟩
  · rintro ⟨hl, hq, hx⟩
    exact ⟨⟨hq, hl⟩, hx⟩

private def lambdaEmbed {P : Type*} (Lambda : ℂ) (v : CoefficientBase P) :
    CoefficientBase (P × ℂ) := ((v.1, Lambda), v.2)

private def lambdaSlice {P : Type*} (U : CoefficientBase (P × ℂ) → State) (Lambda : ℂ) :
    CoefficientBase P → State := fun v => U (lambdaEmbed Lambda v)

private theorem analytic_lambda_embed {P : Type*} [NormedAddCommGroup P] [NormedSpace ℂ P]
    (Lambda : ℂ) (v : CoefficientBase P) : AnalyticAt ℂ (lambdaEmbed (P := P) Lambda) v := by
  exact (analyticAt_fst.prod analyticAt_const).prod analyticAt_snd

private theorem slice_chart_pullback (q : Nat) (q0 : Fin q → ℂ) (Lambda0 Lambda : ℂ)
    (V : Fin 16 → NativePoint q → ℂ) :
    chartPullback (lambdaSlice (jointState q q0 Lambda0 V) Lambda) =
      fun v => ActualConstraintEquationTransfer.actualState q q0 Lambda0 V (v, Lambda) := by
  funext v
  change ActualConstraintEquationTransfer.actualState q q0 Lambda0 V
    ((jointCoefficientIsometry (Fin q → ℂ)).symm
      (jointCoefficientIsometry (Fin q → ℂ) (v, Lambda))) = _
  rw [(jointCoefficientIsometry (Fin q → ℂ)).symm_apply_apply]

private theorem analytic_state_entry {P : Type*} [NormedAddCommGroup P] [NormedSpace ℂ P]
    {U : CoefficientBase P → State} {v : CoefficientBase P}
    (hU : AnalyticAt ℂ U v) (row : StateRow) (c : Component) :
    AnalyticAt ℂ (fun w : CoefficientBase P => U w row c) v := by
  let L : State →L[ℂ] ℂ :=
    (ContinuousLinearMap.proj (R := ℂ) c : (Component → ℂ) →L[ℂ] ℂ).comp
      (ContinuousLinearMap.proj (R := ℂ) row : State →L[ℂ] (Component → ℂ))
  simpa only [L, Function.comp_def, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply] using!
    (L.analyticAt (U v)).comp (f := U) hU

/-- One ActualBase existence call gives SAME-V constraints jointly analytic
in (q,Lambda),on one actual positive ball. No per-Lambda choice of a solution,
compatibility witness,isometry witness or derivative witness is an input. -/
theorem exists_joint_lambda_unit_constraints (q : Nat)
    (gamma : (Fin q → ℂ) → SpatialField)
    (Sigma : (Fin q → ℂ) → Point → SpatialMatrix)
    (q0 : Fin q → ℂ) (Lambda0 : ℂ)
    (hsym : ∀ p x i j, gamma p x i j = gamma p x j i)
    (hgamma : ∀ i j, AnalyticAt ℂ
      (fun v : CoefficientBase (Fin q → ℂ) => gamma v.1 v.2 i j) (q0, 0))
    (hdet : (gamma q0 (0 : Point)).det ≠ 0)
    (h00 : (gamma q0 (0 : Point))⁻¹ 0 0 ≠ 0)
    (hSigma : ∀ i j, AnalyticAt ℂ
      (fun v : CoefficientBase (Fin q → ℂ) => Sigma v.1 v.2 i j) (q0, 0)) :
    ∃ r : ℝ, 0 < r ∧ ∃ V : Fin 16 → NativePoint q → ℂ,
      let U := jointState q q0 Lambda0 V;
      AnalyticOnNhd ℂ U (Metric.ball ((q0, Lambda0), (0 : Point)) r) ∧
      AnalyticOnNhd ℂ (fun w : CoefficientBase ((Fin q → ℂ) × ℂ) =>
        recoveredX U w.1 w.2) (Metric.ball ((q0, Lambda0), (0 : Point)) r) ∧
      AnalyticOnNhd ℂ (fun w : CoefficientBase ((Fin q → ℂ) × ℂ) =>
        recoveredPhi U w.1 w.2) (Metric.ball ((q0, Lambda0), (0 : Point)) r) ∧
      (∀ w ∈ Metric.ball ((q0, Lambda0), (0 : Point)) r,
        U w = ActualConstraintFirstOrderSystem.actualState (lowerValue U w.1) w.2) ∧
      (∀ w ∈ Metric.ball ((q0, Lambda0), (0 : Point)) r,
        (∀ i j, AnalyticAt ℂ (fun v : CoefficientBase ((Fin q → ℂ) × ℂ) =>
          gamma v.1.1 v.2 i j) w) ∧
        (∀ i j, AnalyticAt ℂ (fun v : CoefficientBase ((Fin q → ℂ) × ℂ) =>
          Sigma v.1.1 v.2 i j) w) ∧
        (gamma w.1.1 w.2).det ≠ 0 ∧ (gamma w.1.1 w.2)⁻¹ 0 0 ≠ 0 ∧
        recoveredPhi U w.1 w.2 ≠ 0 ∧
        raisedDivL (gamma w.1.1) (recoveredX U w.1) w.2 =
          -raisedDivTensor (gamma w.1.1) (Sigma w.1.1) w.2 ∧
        scalarConstraint (gamma w.1.1) (Sigma w.1.1) (recoveredX U w.1)
          (recoveredPhi U w.1) w.1.2 w.2 = 0) ∧
      (∀ w ∈ Metric.ball ((q0, Lambda0), (0 : Point)) r,
        w.2 normalCoordinate = 0 → U w = unitState ∧
        (∀ k : SpatialIndex, recoveredX U w.1 w.2 k = 0) ∧
        recoveredPhi U w.1 w.2 = 1 ∧
        (∀ k : SpatialIndex, spatialPartial 0 (fun y => recoveredX U w.1 y k) w.2 = 0) ∧
        spatialPartial 0 (recoveredPhi U w.1) w.2 = 0) := by
  obtain ⟨rho, hrho, V, _hFinite, hBaseState, hBasePlane, hBaseEquation⟩ :=
    exists_actual_base_unit_family q gamma Sigma q0 Lambda0 hsym hgamma hdet h00 hSigma
  let U := jointState q q0 Lambda0 V
  have hIn (w : CoefficientBase ((Fin q → ℂ) × ℂ))
      (hw : w ∈ Metric.ball ((q0, Lambda0), (0 : Point)) rho) :
      (jointCoefficientIsometry (Fin q → ℂ)).symm w ∈ Metric.ball (baseCenter q q0 Lambda0) rho := by
    simpa only [Metric.mem_ball, joint_distance] using hw
  have hUOld : AnalyticOnNhd ℂ U (Metric.ball ((q0, Lambda0), (0 : Point)) rho) := by
    intro w hw
    exact (hBaseState _ (hIn w hw)).comp
      (f := (jointCoefficientIsometry (Fin q → ℂ)).symm)
      ((jointCoefficientIsometry (Fin q → ℂ)).symm.toContinuousLinearEquiv.toContinuousLinearMap.analyticAt w)
  have hPlaneOld (w : CoefficientBase ((Fin q → ℂ) × ℂ))
      (hw : w ∈ Metric.ball ((q0, Lambda0), (0 : Point)) rho)
      (hn : w.2 normalCoordinate = 0) : U w = unitState := by
    have h := hBasePlane ((jointCoefficientIsometry (Fin q → ℂ)).symm w)
      (by simpa only [Metric.mem_ball] using hIn w hw) hn
    exact h.trans (by rfl)
  have hEquationOld (Lambda : ℂ) (v : CoefficientBase (Fin q → ℂ))
      (hw : lambdaEmbed Lambda v ∈ Metric.ball ((q0, Lambda0), (0 : Point)) rho) :
      ActualConstraintFirstOrderIntegrability.Equation gamma Sigma Lambda (lambdaSlice U Lambda) v := by
    let b := (coefficientIsometry (Fin q → ℂ)).symm v
    have hb : (b.1.1, ckPoint b.1.2 b.2.1 b.2.2) = v :=
      (coefficientIsometry (Fin q → ℂ)).apply_symm_apply v
    have he := hBaseEquation (b, Lambda) (by
      change dist ((jointCoefficientIsometry (Fin q → ℂ)).symm (lambdaEmbed Lambda v))
        (baseCenter q q0 Lambda0) < rho
      simpa only [Metric.mem_ball, joint_distance] using hw)
    have hSliceAt : AnalyticAt ℂ (lambdaSlice U Lambda) v :=
      (hUOld _ hw).comp (f := lambdaEmbed Lambda) (analytic_lambda_embed Lambda v)
    have ha : AnalyticAt ℂ (lambdaSlice U Lambda)
        (b.1.1, ckPoint b.1.2 b.2.1 b.2.2) := by rw [hb]; exact hSliceAt
    rw [← slice_chart_pullback q q0 Lambda0 Lambda V] at he
    have hp := (point_equation_iff_chart gamma Sigma Lambda (lambdaSlice U Lambda) b ha).mpr he
    have hpv : PointEquation gamma Sigma Lambda (lambdaSlice U Lambda) v := by
      simpa only [hb] using hp
    change ActualConstraintFirstOrderIntegrability.Equation gamma Sigma Lambda (lambdaSlice U Lambda) v at hpv
    exact hpv
  have hCenter : U ((q0, Lambda0), (0 : Point)) = unitState :=
    hPlaneOld _ (Metric.mem_ball_self hrho) (by rfl)
  have hPhiCenter : U ((q0, Lambda0), (0 : Point)) none (.inr ()) ≠ 0 := by
    rw [hCenter]
    exact one_ne_zero
  have hPhiNear : ∀ᶠ w : CoefficientBase ((Fin q → ℂ) × ℂ) in
      𝓝 ((q0, Lambda0), (0 : Point)), U w none (.inr ()) ≠ 0 :=
    (analytic_state_entry (hUOld _ (Metric.mem_ball_self hrho)) none (.inr ())).continuousAt.eventually_ne hPhiCenter
  have hDrop : AnalyticAt ℂ
      (fun w : CoefficientBase ((Fin q → ℂ) × ℂ) => (w.1.1, w.2))
      ((q0, Lambda0), (0 : Point)) :=
    (analyticAt_fst.comp analyticAt_fst).prod analyticAt_snd
  have hG (i j : SpatialIndex) : AnalyticAt ℂ
      (fun w : CoefficientBase ((Fin q → ℂ) × ℂ) => gamma w.1.1 w.2 i j)
      ((q0, Lambda0), (0 : Point)) := by
    have h := AnalyticAt.comp
      (g := fun v : CoefficientBase (Fin q → ℂ) => gamma v.1 v.2 i j)
      (f := fun w : CoefficientBase ((Fin q → ℂ) × ℂ) => (w.1.1, w.2))
      (hgamma i j) hDrop
    simpa only [Function.comp_def] using h
  have hS (i j : SpatialIndex) : AnalyticAt ℂ
      (fun w : CoefficientBase ((Fin q → ℂ) × ℂ) => Sigma w.1.1 w.2 i j)
      ((q0, Lambda0), (0 : Point)) := by
    have h := AnalyticAt.comp
      (g := fun v : CoefficientBase (Fin q → ℂ) => Sigma v.1 v.2 i j)
      (f := fun w : CoefficientBase ((Fin q → ℂ) × ℂ) => (w.1.1, w.2))
      (hSigma i j) hDrop
    simpa only [Function.comp_def] using h
  have hGN := Filter.eventually_all.mpr (fun i => Filter.eventually_all.mpr
    (fun j => (hG i j).eventually_analyticAt))
  have hSN := Filter.eventually_all.mpr (fun i => Filter.eventually_all.mpr
    (fun j => (hS i j).eventually_analyticAt))
  have hUnits := eventually_joint_normal_units
    (fun p : (Fin q → ℂ) × ℂ => gamma p.1) hG hdet h00
  have hNear : ∀ᶠ w : CoefficientBase ((Fin q → ℂ) × ℂ) in 𝓝 ((q0, Lambda0), (0 : Point)),
      w ∈ Metric.ball ((q0, Lambda0), (0 : Point)) rho ∧
      (∀ i j, AnalyticAt ℂ (fun v : CoefficientBase ((Fin q → ℂ) × ℂ) => gamma v.1.1 v.2 i j) w) ∧
      (∀ i j, AnalyticAt ℂ (fun v : CoefficientBase ((Fin q → ℂ) × ℂ) => Sigma v.1.1 v.2 i j) w) ∧
      (gamma w.1.1 w.2).det ≠ 0 ∧ (gamma w.1.1 w.2)⁻¹ 0 0 ≠ 0 ∧ U w none (.inr ()) ≠ 0 := by
    filter_upwards [Metric.ball_mem_nhds ((q0, Lambda0), (0 : Point)) hrho,
      hGN, hSN, hUnits, hPhiNear] with w hw hg hs hu hp
    exact ⟨hw, hg, hs, hu.1, hu.2, hp⟩
  obtain ⟨epsilon, hepsilon, hBall⟩ := Metric.mem_nhds_iff.mp hNear
  let r : ℝ := min rho epsilon
  have hr : 0 < r := lt_min hrho hepsilon
  have hData (w : CoefficientBase ((Fin q → ℂ) × ℂ))
      (hw : w ∈ Metric.ball ((q0, Lambda0), (0 : Point)) r) :=
    hBall (Metric.ball_subset_ball (min_le_right rho epsilon) hw)
  have hU : AnalyticOnNhd ℂ U (Metric.ball ((q0, Lambda0), (0 : Point)) r) :=
    fun w hw => hUOld w (hData w hw).1
  have hSlices (Lambda : ℂ) (hl : Lambda ∈ Metric.ball Lambda0 r) :
      AnalyticOnNhd ℂ (lambdaSlice U Lambda) (Metric.ball (q0, (0 : Point)) r) ∧
      (∀ v ∈ Metric.ball (q0, (0 : Point)) r,
        ActualConstraintFirstOrderIntegrability.Equation gamma Sigma Lambda (lambdaSlice U Lambda) v) ∧
      InitialCompatible (lambdaSlice U Lambda) (Metric.ball (q0, (0 : Point)) r) ∧
      ∀ v ∈ Metric.ball (q0, (0 : Point)) r,
        lambdaSlice U Lambda v = ActualConstraintFirstOrderSystem.actualState
          (lowerValue (lambdaSlice U Lambda) v.1) v.2 := by
    have hMem (v : CoefficientBase (Fin q → ℂ)) (hv : v ∈ Metric.ball (q0, (0 : Point)) r) :
        lambdaEmbed Lambda v ∈ Metric.ball ((q0, Lambda0), (0 : Point)) r :=
      (joint_ball_iff q0 Lambda0 r (lambdaEmbed Lambda v)).mpr ⟨hl, hv⟩
    have ha : AnalyticOnNhd ℂ (lambdaSlice U Lambda) (Metric.ball (q0, (0 : Point)) r) := by
      intro v hv
      exact (hU _ (hMem v hv)).comp (f := lambdaEmbed Lambda) (analytic_lambda_embed Lambda v)
    have he : ∀ v ∈ Metric.ball (q0, (0 : Point)) r,
        ActualConstraintFirstOrderIntegrability.Equation gamma Sigma Lambda (lambdaSlice U Lambda) v :=
      fun v hv => hEquationOld Lambda v (hData _ (hMem v hv)).1
    have hp : ∀ v ∈ Metric.ball (q0, (0 : Point)) r,
        v.2 normalCoordinate = 0 → lambdaSlice U Lambda v = unitState :=
      fun v hv hn => hPlaneOld _ (hData _ (hMem v hv)).1 hn
    have hi := initialCompatible_of_unit_profile gamma Sigma Lambda (lambdaSlice U Lambda)
      q0 (0 : Point) r hr (by rfl) ha he hp
    exact ⟨ha, he, hi, recover_actual_state gamma Sigma Lambda (lambdaSlice U Lambda)
      q0 (0 : Point) r hr (by rfl) ha he hi⟩
  have hRecover : ∀ w ∈ Metric.ball ((q0, Lambda0), (0 : Point)) r,
      U w = ActualConstraintFirstOrderSystem.actualState (lowerValue U w.1) w.2 := by
    intro w hw
    obtain ⟨hl, hv⟩ := (joint_ball_iff q0 Lambda0 r w).mp hw
    have h := (hSlices w.1.2 hl).2.2.2 (w.1.1, w.2) hv
    have hLower : lowerValue (lambdaSlice U w.1.2) w.1.1 = lowerValue U w.1 := by
      funext y c
      rfl
    change U w = ActualConstraintFirstOrderSystem.actualState
      (lowerValue (lambdaSlice U w.1.2) w.1.1) w.2 at h
    rw [hLower] at h
    exact h
  have hXAn : AnalyticOnNhd ℂ
      (fun w : CoefficientBase ((Fin q → ℂ) × ℂ) => recoveredX U w.1 w.2)
      (Metric.ball ((q0, Lambda0), (0 : Point)) r) := by
    intro w hw
    apply AnalyticAt.pi
    intro k
    simpa only [recoveredX] using analytic_state_entry (hU w hw) none (.inl k)
  have hPhiAn : AnalyticOnNhd ℂ
      (fun w : CoefficientBase ((Fin q → ℂ) × ℂ) => recoveredPhi U w.1 w.2)
      (Metric.ball ((q0, Lambda0), (0 : Point)) r) := by
    intro w hw
    simpa only [recoveredPhi] using analytic_state_entry (hU w hw) none (.inr ())
  refine ⟨r, hr, V, hU, hXAn, hPhiAn, hRecover, ?_, ?_⟩
  · intro w hw
    obtain ⟨_hwOld, hg, hs, hd, hn, hp⟩ := hData w hw
    obtain ⟨hl, hv⟩ := (joint_ball_iff q0 Lambda0 r w).mp hw
    obtain ⟨ha, he, hi, _hRec⟩ := hSlices w.1.2 hl
    have hgFixed (i j : SpatialIndex) : AnalyticAt ℂ (fun y => gamma w.1.1 y i j) w.2 :=
      (hg i j).comp (f := fun y : Point => (w.1, y)) (analyticAt_const.prod analyticAt_id)
    have hsFixed (i j : SpatialIndex) : AnalyticAt ℂ (fun y => Sigma w.1.1 y i j) w.2 :=
      (hs i j).comp (f := fun y : Point => (w.1, y)) (analyticAt_const.prod analyticAt_id)
    have hc := original_constraints_of_first_order gamma Sigma w.1.2 (lambdaSlice U w.1.2)
      q0 (0 : Point) r hr (by rfl) ha he hi w.1.1 w.2 hv
      (hsym w.1.1) hgFixed hd hn hsFixed hp
    have hXSlice : recoveredX (lambdaSlice U w.1.2) w.1.1 = recoveredX U w.1 := by
      funext y k
      rfl
    have hPhiSlice : recoveredPhi (lambdaSlice U w.1.2) w.1.1 = recoveredPhi U w.1 := by
      funext y
      rfl
    rw [hXSlice, hPhiSlice] at hc
    refine ⟨hg, hs, hd, hn, ?_, ?_, ?_⟩
    · simpa only [recoveredPhi] using hp
    · exact hc.1
    · exact hc.2
  · intro w hw hn
    have hInitial := hPlaneOld w (hData w hw).1 hn
    have hNormalZero (c : Component) :
        spatialPartial 0 (fun y => lowerValue U w.1 y c) w.2 = 0 := by
      have hRec := congrArg (fun T : State => T (some (0 : SpatialIndex)) c) (hRecover w hw)
      change U w (some (0 : SpatialIndex)) c =
        spatialPartial 0 (fun y => lowerValue U w.1 y c) w.2 at hRec
      have hRow : U w (some (0 : SpatialIndex)) c = 0 :=
        (congrArg (fun T : State => T (some (0 : SpatialIndex)) c) hInitial).trans
          (by cases c <;> rfl)
      exact hRec.symm.trans hRow
    refine ⟨hInitial, ?_, ?_, ?_, ?_⟩
    · intro k
      simpa only [recoveredX, unitState, unitProfile] using
        congrArg (fun T : State => T none (.inl k)) hInitial
    · simpa only [recoveredPhi, unitState, unitProfile] using
        congrArg (fun T : State => T none (.inr ())) hInitial
    · intro k
      simpa only [recoveredX, lowerValue] using hNormalZero (.inl k)
    · change spatialPartial 0 (fun y => U (w.1, y) none (.inr ())) w.2 = 0
      simpa only [lowerValue] using hNormalZero (.inr ())

end ProjectiveTwistorEinsteinGerms.ActualConstraintJointLambdaSolution
