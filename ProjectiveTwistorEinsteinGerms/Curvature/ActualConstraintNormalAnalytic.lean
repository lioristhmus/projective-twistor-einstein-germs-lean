module

public import ProjectiveTwistorEinsteinGerms.Curvature.ActualConstraintNormalJet

/-!
# Joint holomorphy of the actual vector constraint's independent-jet RHS

The known input is the componentwise joint holomorphy of the same gamma and
Sigma fields.  Inverse, spatial connection, their actual coordinate partials,
L0/L1, both covariant insertions and the source divergence are derived from
those inputs.  The independent unknown input has only NonNormal2 slots.
Gaussian time and additional parameters are retained, and the spatial slice
is an explicit continuous linear coordinate assembly.  No CK existence is
assumed or proved here.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.ActualConstraintJets

open FixedTangent PlaneWaves CoordinateFields CKConstraintNormal
open GaussianCoordinateResidual GaussianCoordinateConnection ActualConstraintPrincipal
open scoped BigOperators Topology
open Filter

abbrev CoefficientBase (P : Type*) := P × Point
abbrev NormalRhsJoint (P : Type*) := CoefficientBase P × VectorJet
abbrev SpatialPoint := SpatialIndex → ℂ

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℂ P]

theorem analyticAt_joint_spatialPartial {F : CoefficientBase P → ℂ} {u : CoefficientBase P}
    (hF : AnalyticAt ℂ F u) (i : SpatialIndex) :
    AnalyticAt ℂ (fun v : CoefficientBase P => spatialPartial i (fun y => F (v.1, y)) v.2) u := by
  simpa only [spatialPartial, chartPartial, MultiParameterNativeJets.coordinatePartial] using!
    MultiParameterNativeJets.analyticAt_coordinatePartial hF (chartIndex i.succ)

theorem analyticAt_joint_inverse (gamma : P → SpatialField) {u : CoefficientBase P}
    (hgamma : ∀ i j, AnalyticAt ℂ (fun v : CoefficientBase P => gamma v.1 v.2 i j) u)
    (hdet : (gamma u.1 u.2).det ≠ 0) (i j : SpatialIndex) :
    AnalyticAt ℂ (fun v : CoefficientBase P => (gamma v.1 v.2)⁻¹ i j) u :=
  AnalyticMatrixInverse.analyticAt_inverse_component (fun v : CoefficientBase P => gamma v.1 v.2)
    hgamma hdet i j

theorem analyticAt_joint_connection3 (gamma : P → SpatialField) {u : CoefficientBase P}
    (hgamma : ∀ i j, AnalyticAt ℂ (fun v : CoefficientBase P => gamma v.1 v.2 i j) u)
    (hdet : (gamma u.1 u.2).det ≠ 0) (i j k : SpatialIndex) :
    AnalyticAt ℂ (fun v : CoefficientBase P => connection3 (gamma v.1) v.2 i j k) u := by
  simp_rw [connection3, chartConnection_spatial_spatial_spatial]
  apply Finset.analyticAt_fun_sum
  intro l _
  apply (analyticAt_joint_inverse gamma hgamma hdet k l).fun_mul
  exact (((analyticAt_joint_spatialPartial (hgamma j l) i).fun_add
    (analyticAt_joint_spatialPartial (hgamma i l) j)).fun_sub
      (analyticAt_joint_spatialPartial (hgamma i j) l)).div_const

theorem analyticAt_joint_traceCoefficient (gamma : P → SpatialField) {u : CoefficientBase P}
    (hgamma : ∀ i j, AnalyticAt ℂ (fun v : CoefficientBase P => gamma v.1 v.2 i j) u)
    (hdet : (gamma u.1 u.2).det ≠ 0) (k : SpatialIndex) :
    AnalyticAt ℂ (fun v : CoefficientBase P => traceCoefficient (gamma v.1) v.2 k) u := by
  unfold traceCoefficient
  apply Finset.analyticAt_fun_sum
  intro l _
  exact analyticAt_joint_connection3 gamma hgamma hdet l k l

theorem analyticAt_joint_lowerCoefficient (gamma : P → SpatialField) {u : CoefficientBase P}
    (hgamma : ∀ i j, AnalyticAt ℂ (fun v : CoefficientBase P => gamma v.1 v.2 i j) u)
    (hdet : (gamma u.1 u.2).det ≠ 0) (i j k : SpatialIndex) :
    AnalyticAt ℂ (fun v : CoefficientBase P => lowerCoefficient (gamma v.1) v.2 i j k) u := by
  unfold lowerCoefficient
  apply (analyticAt_joint_spatialPartial (hgamma j k) i).fun_sub
  apply Finset.analyticAt_fun_sum
  intro l _
  exact (analyticAt_joint_connection3 gamma hgamma hdet i j l).fun_mul (hgamma l k)

theorem analyticAt_joint_L0 (gamma : P → SpatialField) {u : CoefficientBase P}
    (hgamma : ∀ i j, AnalyticAt ℂ (fun v : CoefficientBase P => gamma v.1 v.2 i j) u)
    (hdet : (gamma u.1 u.2).det ≠ 0) (i j k : SpatialIndex) :
    AnalyticAt ℂ (fun v : CoefficientBase P => L0 (gamma v.1) v.2 i j k) u :=
  ((analyticAt_joint_lowerCoefficient gamma hgamma hdet i j k).fun_add
    (analyticAt_joint_lowerCoefficient gamma hgamma hdet j i k)).fun_sub
      ((analyticAt_const.fun_mul (hgamma i j)).fun_mul
        (analyticAt_joint_traceCoefficient gamma hgamma hdet k))

theorem analyticAt_joint_L1 (gamma : P → SpatialField) {u : CoefficientBase P}
    (hgamma : ∀ i j, AnalyticAt ℂ (fun v : CoefficientBase P => gamma v.1 v.2 i j) u)
    (i j a k : SpatialIndex) :
    AnalyticAt ℂ (fun v : CoefficientBase P => L1 (gamma v.1) v.2 i j a k) u :=
  ((analyticAt_const.fun_mul (hgamma j k)).fun_add
    (analyticAt_const.fun_mul (hgamma i k))).fun_sub
      ((analyticAt_const.fun_mul (hgamma i j)).fun_mul analyticAt_const)

theorem analyticAt_joint_partialL0 (gamma : P → SpatialField) {u : CoefficientBase P}
    (hgamma : ∀ i j, AnalyticAt ℂ (fun v : CoefficientBase P => gamma v.1 v.2 i j) u)
    (hdet : (gamma u.1 u.2).det ≠ 0) (b i j k : SpatialIndex) :
    AnalyticAt ℂ (fun v : CoefficientBase P =>
      spatialPartial b (fun y => L0 (gamma v.1) y i j k) v.2) u :=
  analyticAt_joint_spatialPartial (analyticAt_joint_L0 gamma hgamma hdet i j k) b

theorem analyticAt_joint_partialL1 (gamma : P → SpatialField) {u : CoefficientBase P}
    (hgamma : ∀ i j, AnalyticAt ℂ (fun v : CoefficientBase P => gamma v.1 v.2 i j) u)
    (b i j a k : SpatialIndex) :
    AnalyticAt ℂ (fun v : CoefficientBase P =>
      spatialPartial b (fun y => L1 (gamma v.1) y i j a k) v.2) u :=
  analyticAt_joint_spatialPartial (analyticAt_joint_L1 gamma hgamma i j a k) b

theorem analyticAt_zeroNormal_component (alpha : Full2Finite) (k : SpatialIndex) (J : VectorJet) :
    AnalyticAt ℂ (fun K : VectorJet => zeroNormal K alpha k) J := by
  by_cases h : alpha = normal2
  · simpa only [zeroNormal, insertNormal, dite_eq_left h, Pi.zero_apply] using
      (analyticAt_const : AnalyticAt ℂ (fun _ : VectorJet => (0 : ℂ)) J)
  · simpa only [zeroNormal, insertNormal, dite_eq_right h] using!
      (((ContinuousLinearMap.proj k : SpatialVector →L[ℂ] ℂ).comp
        (ContinuousLinearMap.proj (⟨alpha, nonNormal_of_ne_normal h⟩ : NonNormal2) :
          VectorJet →L[ℂ] SpatialVector)).analyticAt J)

theorem analyticAt_joint_zeroNormal_component (alpha : Full2Finite) (k : SpatialIndex)
    (u : NormalRhsJoint P) :
    AnalyticAt ℂ (fun v : NormalRhsJoint P => zeroNormal v.2 alpha k) u :=
  (analyticAt_zeroNormal_component alpha k u.2).comp analyticAt_snd

theorem analyticAt_joint_LJet (gamma : P → SpatialField) {u : NormalRhsJoint P}
    (hgamma : ∀ i j, AnalyticAt ℂ (fun v : CoefficientBase P => gamma v.1 v.2 i j) u.1)
    (hdet : (gamma u.1.1 u.1.2).det ≠ 0) (i j : SpatialIndex) :
    AnalyticAt ℂ (fun v : NormalRhsJoint P =>
      LJet (gamma v.1.1) v.1.2 (zeroNormal v.2) i j) u := by
  unfold LJet
  apply AnalyticAt.fun_add
  · apply Finset.analyticAt_fun_sum
    intro k _
    exact ((analyticAt_joint_L0 gamma hgamma hdet i j k).comp analyticAt_fst).fun_mul
      (analyticAt_joint_zeroNormal_component zeroSlot k u)
  · apply Finset.analyticAt_fun_sum
    intro a _
    apply Finset.analyticAt_fun_sum
    intro k _
    exact ((analyticAt_joint_L1 gamma hgamma i j a k).comp analyticAt_fst).fun_mul
      (analyticAt_joint_zeroNormal_component (firstSlot a) k u)

theorem analyticAt_joint_partialLJet (gamma : P → SpatialField) {u : NormalRhsJoint P}
    (hgamma : ∀ i j, AnalyticAt ℂ (fun v : CoefficientBase P => gamma v.1 v.2 i j) u.1)
    (hdet : (gamma u.1.1 u.1.2).det ≠ 0) (b i j : SpatialIndex) :
    AnalyticAt ℂ (fun v : NormalRhsJoint P =>
      partialLJet (gamma v.1.1) v.1.2 (zeroNormal v.2) b i j) u := by
  unfold partialLJet
  apply AnalyticAt.fun_add
  · apply Finset.analyticAt_fun_sum
    intro k _
    exact (((analyticAt_joint_partialL0 gamma hgamma hdet b i j k).comp analyticAt_fst).fun_mul
      (analyticAt_joint_zeroNormal_component zeroSlot k u)).fun_add
        (((analyticAt_joint_L0 gamma hgamma hdet i j k).comp analyticAt_fst).fun_mul
          (analyticAt_joint_zeroNormal_component (firstSlot b) k u))
  · apply Finset.analyticAt_fun_sum
    intro a _
    apply Finset.analyticAt_fun_sum
    intro k _
    exact (((analyticAt_joint_partialL1 gamma hgamma b i j a k).comp analyticAt_fst).fun_mul
      (analyticAt_joint_zeroNormal_component (firstSlot a) k u)).fun_add
        (((analyticAt_joint_L1 gamma hgamma i j a k).comp analyticAt_fst).fun_mul
          (analyticAt_joint_zeroNormal_component (secondSlot b a) k u))

theorem analyticAt_joint_Remainder (gamma : P → SpatialField) {u : NormalRhsJoint P}
    (hgamma : ∀ i j, AnalyticAt ℂ (fun v : CoefficientBase P => gamma v.1 v.2 i j) u.1)
    (hdet : (gamma u.1.1 u.1.2).det ≠ 0) (i : SpatialIndex) :
    AnalyticAt ℂ (fun v : NormalRhsJoint P => Remainder (gamma v.1.1) v.1.2 v.2 i) u := by
  unfold Remainder OpJet
  apply Finset.analyticAt_fun_sum
  intro a _
  apply Finset.analyticAt_fun_sum
  intro b _
  apply Finset.analyticAt_fun_sum
  intro c _
  apply (((analyticAt_joint_inverse gamma hgamma hdet i a).comp analyticAt_fst).fun_mul
    ((analyticAt_joint_inverse gamma hgamma hdet b c).comp analyticAt_fst)).fun_mul
  refine ((analyticAt_joint_partialLJet gamma hgamma hdet b c a).fun_sub ?_).fun_sub ?_
  · apply Finset.analyticAt_fun_sum
    intro k _
    exact ((analyticAt_joint_connection3 gamma hgamma hdet b c k).comp analyticAt_fst).fun_mul
      (analyticAt_joint_LJet gamma hgamma hdet k a)
  · apply Finset.analyticAt_fun_sum
    intro k _
    exact ((analyticAt_joint_connection3 gamma hgamma hdet b a k).comp analyticAt_fst).fun_mul
      (analyticAt_joint_LJet gamma hgamma hdet c k)

theorem analyticAt_joint_raisedDivTensor (gamma : P → SpatialField)
    (Sigma : P → Point → SpatialMatrix) {u : CoefficientBase P}
    (hgamma : ∀ i j, AnalyticAt ℂ (fun v : CoefficientBase P => gamma v.1 v.2 i j) u)
    (hdet : (gamma u.1 u.2).det ≠ 0)
    (hSigma : ∀ i j, AnalyticAt ℂ (fun v : CoefficientBase P => Sigma v.1 v.2 i j) u)
    (i : SpatialIndex) :
    AnalyticAt ℂ (fun v : CoefficientBase P => raisedDivTensor (gamma v.1) (Sigma v.1) v.2 i) u := by
  unfold raisedDivTensor covariantTwo
  apply Finset.analyticAt_fun_sum
  intro a _
  apply Finset.analyticAt_fun_sum
  intro b _
  apply Finset.analyticAt_fun_sum
  intro c _
  apply ((analyticAt_joint_inverse gamma hgamma hdet i a).fun_mul
    (analyticAt_joint_inverse gamma hgamma hdet b c)).fun_mul
  refine ((analyticAt_joint_spatialPartial (hSigma c a) b).fun_sub ?_).fun_sub ?_
  · apply Finset.analyticAt_fun_sum
    intro k _
    exact (analyticAt_joint_connection3 gamma hgamma hdet b c k).fun_mul (hSigma k a)
  · apply Finset.analyticAt_fun_sum
    intro k _
    exact (analyticAt_joint_connection3 gamma hgamma hdet b a k).fun_mul (hSigma c k)

theorem analyticAt_joint_vectorNormalJetRhs (gamma : P → SpatialField)
    (f : CoefficientBase P → SpatialVector) {u : NormalRhsJoint P}
    (hgamma : ∀ i j, AnalyticAt ℂ (fun v : CoefficientBase P => gamma v.1 v.2 i j) u.1)
    (hdet : (gamma u.1.1 u.1.2).det ≠ 0) (h0 : (gamma u.1.1 u.1.2)⁻¹ 0 0 ≠ 0)
    (hf : ∀ k, AnalyticAt ℂ (fun v : CoefficientBase P => f v k) u.1) (i : SpatialIndex) :
    AnalyticAt ℂ (fun v : NormalRhsJoint P =>
      vectorNormalJetRhs (gamma v.1.1) v.1.2 v.2 (f v.1) i) u := by
  unfold vectorNormalJetRhs Matrix.mulVec dotProduct
  apply Finset.analyticAt_fun_sum
  intro k _
  exact ((analyticAt_vectorNormalInverse (fun a b => analyticAt_joint_inverse gamma hgamma hdet a b)
    h0 i k).comp analyticAt_fst).fun_mul
      (((hf k).comp analyticAt_fst).fun_sub (analyticAt_joint_Remainder gamma hgamma hdet k))

theorem analyticAt_joint_vectorConstraintRhs_component (gamma : P → SpatialField)
    (Sigma : P → Point → SpatialMatrix) {u : NormalRhsJoint P}
    (hgamma : ∀ i j, AnalyticAt ℂ (fun v : CoefficientBase P => gamma v.1 v.2 i j) u.1)
    (hdet : (gamma u.1.1 u.1.2).det ≠ 0) (h0 : (gamma u.1.1 u.1.2)⁻¹ 0 0 ≠ 0)
    (hSigma : ∀ i j, AnalyticAt ℂ (fun v : CoefficientBase P => Sigma v.1 v.2 i j) u.1)
    (i : SpatialIndex) :
    AnalyticAt ℂ (fun v : NormalRhsJoint P =>
      vectorConstraintRhs (gamma v.1.1) (Sigma v.1.1) v.1.2 v.2 i) u :=
  analyticAt_joint_vectorNormalJetRhs gamma
    (fun v : CoefficientBase P => -raisedDivTensor (gamma v.1) (Sigma v.1) v.2)
    hgamma hdet h0 (fun k => (analyticAt_joint_raisedDivTensor gamma Sigma hgamma hdet hSigma k).neg) i

theorem analyticAt_joint_vectorConstraintRhs (gamma : P → SpatialField)
    (Sigma : P → Point → SpatialMatrix) {u : NormalRhsJoint P}
    (_hsym : ∀ p y i j, gamma p y i j = gamma p y j i)
    (hgamma : ∀ i j, AnalyticAt ℂ (fun v : CoefficientBase P => gamma v.1 v.2 i j) u.1)
    (hdet : (gamma u.1.1 u.1.2).det ≠ 0) (h0 : (gamma u.1.1 u.1.2)⁻¹ 0 0 ≠ 0)
    (hSigma : ∀ i j, AnalyticAt ℂ (fun v : CoefficientBase P => Sigma v.1 v.2 i j) u.1) :
    AnalyticAt ℂ (fun v : NormalRhsJoint P =>
      vectorConstraintRhs (gamma v.1.1) (Sigma v.1.1) v.1.2 v.2) u :=
  AnalyticAt.pi (fun i => analyticAt_joint_vectorConstraintRhs_component gamma Sigma hgamma hdet h0 hSigma i)

theorem eventually_joint_normal_units (gamma : P → SpatialField) {u : CoefficientBase P}
    (hgamma : ∀ i j, AnalyticAt ℂ (fun v : CoefficientBase P => gamma v.1 v.2 i j) u)
    (hdet : (gamma u.1 u.2).det ≠ 0) (h0 : (gamma u.1 u.2)⁻¹ 0 0 ≠ 0) :
    ∀ᶠ v in 𝓝 u, (gamma v.1 v.2).det ≠ 0 ∧ (gamma v.1 v.2)⁻¹ 0 0 ≠ 0 := by
  have hd := AnalyticMatrixInverse.analyticAt_det (fun v : CoefficientBase P => gamma v.1 v.2) hgamma
  have hi := analyticAt_joint_inverse gamma hgamma hdet 0 0
  exact (hd.continuousAt.eventually_ne hdet).and (hi.continuousAt.eventually_ne h0)

def gaussianPointCLM : (ℂ × SpatialPoint) →L[ℂ] Point :=
  ContinuousLinearMap.pi (fun a : Index => Fin.cases
    (ContinuousLinearMap.fst ℂ ℂ SpatialPoint)
    (fun i : SpatialIndex => (ContinuousLinearMap.proj i : SpatialPoint →L[ℂ] ℂ).comp
      (ContinuousLinearMap.snd ℂ ℂ SpatialPoint)) (chartIndex.symm a))

def slicePoint (t : ℂ) (y : SpatialPoint) : Point := gaussianPointCLM (t, y)

theorem slicePoint_time (t : ℂ) (y : SpatialPoint) : slicePoint t y (chartIndex 0) = t := by
  simp [slicePoint, gaussianPointCLM]

theorem slicePoint_spatial (t : ℂ) (y : SpatialPoint) (i : SpatialIndex) :
    slicePoint t y (chartIndex i.succ) = y i := by
  simp [slicePoint, gaussianPointCLM]

theorem slicePoint_spatial_shift (t : ℂ) (y : SpatialPoint) (i : SpatialIndex) (s : ℂ) :
    slicePoint t (fun j => y j + if j = i then s else 0) =
      shift (slicePoint t y) (chartIndex i.succ) s := by
  funext a
  obtain ⟨b, rfl⟩ := chartIndex.surjective a
  refine Fin.cases ?_ (fun j => ?_) b
  · have h : chartIndex 0 ≠ chartIndex i.succ := by
      intro h
      exact (Fin.succ_ne_zero i) (chartIndex.injective h).symm
    simp only [shift, slicePoint_time, h, ite_false, add_zero]
  · by_cases hji : j = i
    · subst j
      simp [shift, slicePoint_spatial]
    · have h : chartIndex j.succ ≠ chartIndex i.succ := by
        intro h
        exact hji (Fin.succ_inj.mp (chartIndex.injective h))
      simp only [shift, slicePoint_spatial, hji, h, ite_false]

abbrev SliceRhsJoint (P : Type*) := (P × (ℂ × SpatialPoint)) × VectorJet

def sliceRhsMap (v : SliceRhsJoint P) : NormalRhsJoint P :=
  ((v.1.1, slicePoint v.1.2.1 v.1.2.2), v.2)

theorem analyticAt_sliceRhsMap (u : SliceRhsJoint P) : AnalyticAt ℂ (sliceRhsMap (P := P)) u := by
  have hb : AnalyticAt ℂ (fun v : SliceRhsJoint P => v.1) u :=
    (ContinuousLinearMap.fst ℂ (P × (ℂ × SpatialPoint)) VectorJet).analyticAt u
  have hp : AnalyticAt ℂ (fun v : SliceRhsJoint P => v.1.1) u :=
    ((ContinuousLinearMap.fst ℂ P (ℂ × SpatialPoint)).analyticAt u.1).comp hb
  have hty : AnalyticAt ℂ (fun v : SliceRhsJoint P => v.1.2) u :=
    ((ContinuousLinearMap.snd ℂ P (ℂ × SpatialPoint)).analyticAt u.1).comp hb
  have hj : AnalyticAt ℂ (fun v : SliceRhsJoint P => v.2) u :=
    (ContinuousLinearMap.snd ℂ (P × (ℂ × SpatialPoint)) VectorJet).analyticAt u
  exact (hp.prod ((gaussianPointCLM.analyticAt u.1.2).comp
    (f := fun v : SliceRhsJoint P => v.1.2) hty)).prod hj

theorem analyticAt_slice_vectorConstraintRhs (gamma : P → SpatialField)
    (Sigma : P → Point → SpatialMatrix) {u : SliceRhsJoint P}
    (hsym : ∀ p y i j, gamma p y i j = gamma p y j i)
    (hgamma : ∀ i j, AnalyticAt ℂ (fun v : CoefficientBase P => gamma v.1 v.2 i j)
      (u.1.1, slicePoint u.1.2.1 u.1.2.2))
    (hdet : (gamma u.1.1 (slicePoint u.1.2.1 u.1.2.2)).det ≠ 0)
    (h0 : (gamma u.1.1 (slicePoint u.1.2.1 u.1.2.2))⁻¹ 0 0 ≠ 0)
    (hSigma : ∀ i j, AnalyticAt ℂ (fun v : CoefficientBase P => Sigma v.1 v.2 i j)
      (u.1.1, slicePoint u.1.2.1 u.1.2.2)) :
    AnalyticAt ℂ (fun v : SliceRhsJoint P => vectorConstraintRhs (gamma v.1.1) (Sigma v.1.1)
      (slicePoint v.1.2.1 v.1.2.2) v.2) u :=
  (analyticAt_joint_vectorConstraintRhs gamma Sigma (u := sliceRhsMap u)
    hsym hgamma hdet h0 hSigma).comp (analyticAt_sliceRhsMap u)

end ProjectiveTwistorEinsteinGerms.ActualConstraintJets
