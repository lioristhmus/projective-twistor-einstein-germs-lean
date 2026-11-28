module

public import ProjectiveTwistorEinsteinGerms.Curvature.FiniteSpinOriginalSourceProjection

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.ActualMarkedFrameSpinNaturality

open FixedTangent PlaneWaves CoordinateFields TensorCurvature HighestCurvature FullSpinGroup
open FiniteCurvature
open ActualPointMarkedNativeCommutator ActualPointMarkedContraction
open FiniteSpinOriginalSourceProjection
open scoped BigOperators

theorem vector_basis_expansion (v : TensorCurvature.Vector) :
    v = ∑ i : Index, v i • (Pi.single i (1 : ℂ)) := by
  ext j
  simp [Pi.single_apply]

/-- All independent ordered slots,with no tensor symmetry or metric premise. -/
theorem multilinear_basis {σ : Type*} [Fintype σ] [DecidableEq σ]
    (f : MultilinearMap ℂ (fun _ : σ => TensorCurvature.Vector) ℂ)
    (v : σ → TensorCurvature.Vector) :
    f v = ∑ q : σ → Index, (∏ s : σ, v s (q s)) *
      f (fun s => Pi.single (q s) 1) := by
  have hv : v = fun s => ∑ i : Index, v s i • (Pi.single i (1 : ℂ)) := by
    funext s
    exact vector_basis_expansion (v s)
  calc
    f v = f (fun s => ∑ i : Index, v s i • (Pi.single i (1 : ℂ))) :=
      congrArg f hv
    _ = _ := by
      rw [f.map_sum]
      simp_rw [f.map_smul_univ,smul_eq_mul]

theorem joint_coordinates (r : ℕ) (q : TensorCurvature.Slots r → Index) :
    joint (fun i => q (.inl i)) (q (.inr 0)) (q (.inr 1))
      (q (.inr 2)) (q (.inr 3)) = q := by
  funext s
  cases s with
  | inl i => rfl
  | inr i => fin_cases i <;> rfl

/-- Merely curry the SAME ordered component array;no averaging or projection. -/
def orderedJet (r : ℕ) (T : (TensorCurvature.Slots r → Index) → ℂ) : Jet r :=
  fun v a b c d => T (joint v a b c d)

theorem orderedJet_basis (r : ℕ) (T : (TensorCurvature.Slots r → Index) → ℂ)
    (q : TensorCurvature.Slots r → Index) :
    tensor (orderedJet r T) (fun s => Pi.single (q s) 1) = T q := by
  rw [tensor_basis]
  change T (joint (fun i => q (.inl i)) (q (.inr 0)) (q (.inr 1))
    (q (.inr 2)) (q (.inr 3))) = T q
  rw [joint_coordinates]

/-- The original ALL-slot finite frame contraction is the actual marked tensor. -/
theorem tensor_frame_transform (r : ℕ) (E : Point ≃ₗ[ℂ] Point)
    (T : (TensorCurvature.Slots r → Index) → ℂ) :
    tensor (fun v a b c d =>
      FrameContraction.transform (fun i => E (Pi.single i (1 : ℂ))) T
        (joint v a b c d)) = markedTensor E (orderedJet r T) := by
  apply components_injective r
  funext v a b c d
  rw [components_tensor]
  change FrameContraction.transform (fun i => E (Pi.single i (1 : ℂ))) T
    (joint v a b c d) =
      tensor (orderedJet r T) (fun s => E (Pi.single (joint v a b c d s) 1))
  rw [multilinear_basis]
  simp only [orderedJet_basis,FrameContraction.transform]

/-- E' is E composed with the inverse Spin vector action,as in the original active label. -/
theorem markedTensor_reframe (g : Spin) (r : ℕ) (E : Point ≃ₗ[ℂ] Point) (J : Jet r) :
    markedTensor ((vectorAction g⁻¹).trans E) J =
      FiniteSpinNativeTensorAction.active g r (markedTensor E J) := by
  ext v
  rfl

theorem actualFamily_markedTensor (μ : MetricField) (x : Point)
    (E : Point ≃ₗ[ℂ] Point) (r : ℕ) :
    actualFamily μ x E r =
      markedTensor E (orderedJet r (ActualFullRiemannJets.riemannJet μ r x)) :=
  tensor_frame_transform r E (ActualFullRiemannJets.riemannJet μ r x)

/-- SAME metric,point and actual Riemann jets at EVERY rank. -/
theorem actualFamily_reframe (g : Spin) (μ : MetricField) (x : Point)
    (E : Point ≃ₗ[ℂ] Point) :
    actualFamily μ x ((vectorAction g⁻¹).trans E) =
      FiniteSpinNativeTensorAction.familyAction g (actualFamily μ x E) := by
  funext r
  change actualFamily μ x ((vectorAction g⁻¹).trans E) r =
    FiniteSpinNativeTensorAction.active g r (actualFamily μ x E r)
  simp only [actualFamily_markedTensor,markedTensor_reframe]

theorem frameMatrix_trans (E F : Point ≃ₗ[ℂ] Point) :
    frameMatrix (F.trans E) = frameMatrix E * frameMatrix F := by
  change LinearMap.toMatrix' (E.toLinearMap.comp F.toLinearMap) =
    LinearMap.toMatrix' E.toLinearMap * LinearMap.toMatrix' F.toLinearMap
  exact LinearMap.toMatrix'_comp _ _

/-- Literal transpose Gram preservation over complex Spin;no conjugation or realness. -/
theorem reframe_gram (g : Spin) (E : Point ≃ₗ[ℂ] Point) (G : Matrix Index Index ℂ)
    (h : (frameMatrix E).transpose * G * frameMatrix E = metric) :
    (frameMatrix ((vectorAction g⁻¹).trans E)).transpose * G *
      frameMatrix ((vectorAction g⁻¹).trans E) = metric := by
  rw [frameMatrix_trans,Matrix.transpose_mul]
  calc
    _ = (frameMatrix (vectorAction g⁻¹)).transpose *
        ((frameMatrix E).transpose * G * frameMatrix E) *
          frameMatrix (vectorAction g⁻¹) := by simp only [Matrix.mul_assoc]
    _ = (frameMatrix (vectorAction g⁻¹)).transpose * metric *
        frameMatrix (vectorAction g⁻¹) := by rw [h]
    _ = metric := vectorAction_gram g⁻¹

/-- The original SAME-Lambda scalar-sensitive source readout of that actual reframed metric. -/
theorem sourceProjection_reframe (g : Spin) (μ : MetricField) (x : Point)
    (E : Point ≃ₗ[ℂ] Point) (r : ℕ) (Λ : ℂ) :
    sourceProjection r Λ (rawOfFamily (actualFamily μ x ((vectorAction g⁻¹).trans E))) =
      (FiniteSpinCovariantAction.active g (r+4) r
          (sourceProjection r Λ (rawOfFamily (actualFamily μ x E))).1,
        FiniteSpinCovariantAction.active g r (r+4)
          (sourceProjection r Λ (rawOfFamily (actualFamily μ x E))).2) := by
  rw [actualFamily_reframe]
  exact sourceProjection_active g r Λ (actualFamily μ x E)

end ProjectiveTwistorEinsteinGerms.ActualMarkedFrameSpinNaturality
