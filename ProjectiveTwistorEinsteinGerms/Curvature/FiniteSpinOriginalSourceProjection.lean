module

public import ProjectiveTwistorEinsteinGerms.Curvature.FiniteSpinAllJetProjection
public import ProjectiveTwistorEinsteinGerms.Curvature.ActualCovariantMetricJets

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.FiniteSpinOriginalSourceProjection

open FixedTangent PlaneWaves Spinor FullSpinGroup TensorCurvature HighestCurvature FiniteCurvature
open FiniteSpinAllJetProjection FiniteSpinArbitraryCurvatureReadout
open scoped BigOperators

theorem vectorAction_basis_entry (g : Spin) (a i : Index) :
    vectorAction g (Pi.single a (1 : ℂ)) i = vectorMatrix g i a := by
  simp [vectorAction_apply,vectorMatrix,Pi.single_apply]

theorem frameMatrix_vectorAction (g : Spin) :
    ActualPointMarkedContraction.frameMatrix (vectorAction g) = vectorMatrix g := by
  ext i a
  change vectorAction g (Pi.single a (1 : ℂ)) i = vectorMatrix g i a
  exact vectorAction_basis_entry g a i

/-- The genuine complex Spin Gram equation,literal transpose,NO unitarity assumption. -/
theorem vectorAction_gram (g : Spin) :
    (ActualPointMarkedContraction.frameMatrix (vectorAction g)).transpose * metric *
      ActualPointMarkedContraction.frameMatrix (vectorAction g) = metric := by
  rw [frameMatrix_vectorAction]
  ext a b
  calc
    _ = ∑ i : Index,∑ j : Index,vectorMatrix g i a * vectorMatrix g j b * metric i j := by
      simp only [Matrix.mul_apply,Matrix.transpose_apply,Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _hi
      apply Finset.sum_congr rfl
      intro j _hj
      ring
    _ = _ := metric_columns_preserved g a b

/-- SAME original numerical Lambda and scalarJet,including nonzero-Lambda rankzero. -/
theorem jetPullback_scalarJet (g : Spin) (r : ℕ) (Λ : ℂ) :
    jetPullback g r (scalarJet r Λ) = scalarJet r Λ := by
  cases r with
  | zero =>
    rw [jetPullback_apply]
    funext v a b c d
    rw [components,FiniteSpinNativeTensorAction.changedFrame_apply,multilinear_vector_basis]
    simp only [tensor_basis]
    have h := ActualPointMarkedScalarProjection.framed_einstein_scalar
      (fun _ : Point => metric) (0 : Point) Λ (vectorAction g) (vectorAction_gram g)
      (joint v a b c d)
    simpa [FrameContraction.transform,vectorAction_basis_entry,
      ActualEinsteinWeylDecomposition.einsteinScalarField,scalarJet,
      OrderZeroCurvature.scalarPart,joint,Sum.elim_inr] using h
  | succ n =>
    change jetPullback g (n+1) 0 = 0
    exact (jetPullback g (n+1)).map_zero

theorem atOrder_rawFamily (r : ℕ) (Φ : TensorCurvature.Family) :
    atOrderJet r (rawOfFamily Φ) = components (Φ r) := by
  funext v
  exact rawOfFamily_ofFn Φ v

theorem atOrder_familyAction (g : Spin) (r : ℕ) (Φ : TensorCurvature.Family) :
    atOrderJet r (rawOfFamily (FiniteSpinNativeTensorAction.familyAction g Φ)) =
      jetPullback g⁻¹ r (atOrderJet r (rawOfFamily Φ)) := by
  simp only [atOrder_rawFamily,jetPullback_apply,tensor_components,
    FiniteSpinNativeTensorAction.familyAction_apply,FiniteSpinNativeTensorAction.active]

/-- Actual sourceProjection of ANY full ordered Family,with the ORIGINAL scalar subtraction. -/
theorem sourceProjection_active (g : Spin) (r : ℕ) (Λ : ℂ) (Φ : TensorCurvature.Family) :
    sourceProjection r Λ (rawOfFamily (FiniteSpinNativeTensorAction.familyAction g Φ)) =
      (FiniteSpinCovariantAction.active g (r+4) r (sourceProjection r Λ (rawOfFamily Φ)).1,
        FiniteSpinCovariantAction.active g r (r+4) (sourceProjection r Λ (rawOfFamily Φ)).2) := by
  simp only [sourceProjection,atOrder_familyAction]
  have hsub : jetPullback g⁻¹ r (atOrderJet r (rawOfFamily Φ) - scalarJet r Λ) =
      jetPullback g⁻¹ r (atOrderJet r (rawOfFamily Φ)) - scalarJet r Λ := by
    rw [(jetPullback g⁻¹ r).map_sub,jetPullback_scalarJet]
  rw [← hsub,plusInput_active,minusInput_active]

theorem sourceProjection_active_raw (g : Spin) (r : ℕ) (Λ : ℂ) (F : OrderedCurvature.RawFamily) :
    sourceProjection r Λ
        (rawOfFamily (FiniteSpinNativeTensorAction.familyAction g (familyOfRaw F))) =
      (FiniteSpinCovariantAction.active g (r+4) r (sourceProjection r Λ F).1,
        FiniteSpinCovariantAction.active g r (r+4) (sourceProjection r Λ F).2) := by
  simpa only [rawOfFamily_familyOfRaw] using sourceProjection_active g r Λ (familyOfRaw F)

/-- Changed-frame retains g;the actual native active Family uses the inverse label. -/
theorem sourceProjection_changedFrame (g : Spin) (r : ℕ) (Λ : ℂ) (Φ : TensorCurvature.Family) :
    sourceProjection r Λ (rawOfFamily (FiniteSpinNativeTensorAction.familyAction g⁻¹ Φ)) =
      (FiniteSpinCovariantAction.changedFrame g (r+4) r (sourceProjection r Λ (rawOfFamily Φ)).1,
        FiniteSpinCovariantAction.changedFrame g r (r+4) (sourceProjection r Λ (rawOfFamily Φ)).2) := by
  simpa only [FiniteSpinCovariantAction.active,inv_inv] using sourceProjection_active g⁻¹ r Λ Φ

end ProjectiveTwistorEinsteinGerms.FiniteSpinOriginalSourceProjection
