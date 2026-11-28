module

public import ProjectiveTwistorEinsteinGerms.Curvature.FiniteSpinCurvatureTailContraction
public import ProjectiveTwistorEinsteinGerms.Curvature.FiniteSpinArbitraryCurvatureReadout
public import ProjectiveTwistorEinsteinGerms.Spinor.FiniteSpinHighestProjectionNaturality

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.FiniteSpinAllJetProjection

open FixedTangent Spinor SpinConnectionAlgebra FullSpinGroup TensorCurvature HighestCurvature
open NestedFreeProjection FiniteBiTensorPullback FiniteSpinCurvatureTailContraction
open FiniteSpinArbitraryCurvatureReadout FiniteSpinHighestProjectionNaturality
open scoped BigOperators

/-- The ACTUAL all-slot Form action transported through the original inverse coordinates. -/
def jetPullback (g : Spin) (r : ℕ) : HighestCurvature.Jet r →ₗ[ℂ] HighestCurvature.Jet r :=
  (coordinateLinearEquiv r).toLinearMap.comp
    ((FiniteSpinNativeTensorAction.changedFrame g r).comp
      (coordinateLinearEquiv r).symm.toLinearMap)

theorem jetPullback_apply (g : Spin) (r : ℕ) (J : HighestCurvature.Jet r) :
    jetPullback g r J =
      components (FiniteSpinNativeTensorAction.changedFrame g r (tensor J)) := rfl

/-- ALL ordered derivative and four curvature slots before the original chiral contraction. -/
def jetBiArray (r : ℕ) (J : HighestCurvature.Jet r) :
    BiArray (TensorCurvature.Slots r) (TensorCurvature.Slots r) := fun u p =>
  J (fun i => (u (.inl i),p (.inl i)))
    (u (.inr 0),p (.inr 0)) (u (.inr 1),p (.inr 1))
    (u (.inr 2),p (.inr 2)) (u (.inr 3),p (.inr 3))

theorem jetBiArray_basis (r : ℕ) (J : HighestCurvature.Jet r)
    (u p : TensorCurvature.Slots r → SpinIndex) :
    jetBiArray r J u p = tensor J (fun s => Pi.single (u s,p s) 1) := by
  symm
  exact tensor_basis J (fun s => (u s,p s))

theorem jetBiArray_components (r : ℕ) (f : TensorCurvature.Form r)
    (u p : TensorCurvature.Slots r → SpinIndex) :
    jetBiArray r (components f) u p = f (fun s => Pi.single (u s,p s) 1) := by
  rw [jetBiArray_basis,tensor_components]

/-- Genuine ALL-slot Jet naturality on ALL independent original basis components. -/
theorem jetBiArray_pullback (g : Spin) (r : ℕ) (J : HighestCurvature.Jet r) :
    jetBiArray r (jetPullback g r J) =
      biPullback (g.1 : SpinMatrix) (g.2 : SpinMatrix) (jetBiArray r J) := by
  funext u p
  rw [jetPullback_apply,jetBiArray_components,
    FiniteSpinNativeTensorAction.changedFrame_apply,multilinear_vector_basis,
    sum_paired_assignments]
  simp only [vectorMatrix,Finset.prod_mul_distrib,← jetBiArray_basis,biPullback_apply]

theorem plusArray_tail (r : ℕ) (J : HighestCurvature.Jet r) :
    HighestCurvature.plusArray J = tailContraction (jetBiArray r J) := by
  funext u p
  exact readPlus_as_contraction (J (fun i => (u (.inl i),p i))) (fun k => u (.inr k))

theorem minusArray_tail (r : ℕ) (J : HighestCurvature.Jet r) :
    HighestCurvature.minusArray J = tailContraction (fun u p => jetBiArray r J p u) := by
  funext u p
  exact readMinus_as_contraction (J (fun i => (p i,u (.inl i)))) (fun k => u (.inr k))

theorem plusArray_pullback (g : Spin) (r : ℕ) (J : HighestCurvature.Jet r) :
    HighestCurvature.plusArray (jetPullback g r J) =
      biPullback (g.1 : SpinMatrix) (g.2 : SpinMatrix) (HighestCurvature.plusArray J) := by
  rw [plusArray_tail,jetBiArray_pullback,
    tailContraction_biPullback (g.1 : SpinMatrix) g.2,← plusArray_tail]

theorem minusArray_pullback (g : Spin) (r : ℕ) (J : HighestCurvature.Jet r) :
    HighestCurvature.minusArray (jetPullback g r J) =
      biPullback (g.2 : SpinMatrix) (g.1 : SpinMatrix) (HighestCurvature.minusArray J) := by
  rw [minusArray_tail,jetBiArray_pullback,← biPullback_flip,
    tailContraction_biPullback (g.2 : SpinMatrix) g.1,← minusArray_tail]

/-- The ORIGINAL normalized positive input projection,for EVERY Jet and ALL ranks. -/
theorem plusInput_pullback (g : Spin) (r : ℕ) (J : HighestCurvature.Jet r) :
    HighestCurvature.plusInput (jetPullback g r J) =
      FiniteSpinCovariantAction.changedFrame g (r+4) r (HighestCurvature.plusInput J) := by
  rw [HighestCurvature.plusInput,plusArray_pullback,plusProjection_changedFrame]
  rfl

/-- The ORIGINAL negative factor order and normalization,without any Jet compatibility premise. -/
theorem minusInput_pullback (g : Spin) (r : ℕ) (J : HighestCurvature.Jet r) :
    HighestCurvature.minusInput (jetPullback g r J) =
      FiniteSpinCovariantAction.changedFrame g r (r+4) (HighestCurvature.minusInput J) := by
  rw [HighestCurvature.minusInput,minusArray_pullback,minusProjection_changedFrame]
  rfl

theorem plusInput_active (g : Spin) (r : ℕ) (J : HighestCurvature.Jet r) :
    HighestCurvature.plusInput (jetPullback g⁻¹ r J) =
      FiniteSpinCovariantAction.active g (r+4) r (HighestCurvature.plusInput J) := by
  simpa only [FiniteSpinCovariantAction.active] using plusInput_pullback g⁻¹ r J

theorem minusInput_active (g : Spin) (r : ℕ) (J : HighestCurvature.Jet r) :
    HighestCurvature.minusInput (jetPullback g⁻¹ r J) =
      FiniteSpinCovariantAction.active g r (r+4) (HighestCurvature.minusInput J) := by
  simpa only [FiniteSpinCovariantAction.active] using minusInput_pullback g⁻¹ r J

end ProjectiveTwistorEinsteinGerms.FiniteSpinAllJetProjection
