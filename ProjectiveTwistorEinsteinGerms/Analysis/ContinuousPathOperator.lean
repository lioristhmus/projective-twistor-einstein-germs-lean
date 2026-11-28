module

public import ProjectiveTwistorEinsteinGerms.Analysis.AnalyticRadialLift
public import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps

/-!
# Actual pointwise application of a continuous operator field on paths

The coefficient acts on the same normed vector space. Its endomorphisms use
the existing operator norm. No matrix-ring norm or replacement norm on the
original spinors or tensors is installed.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.ContinuousPathOperator

open AnalyticRadialLift

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]

def applyPath (A : C(Segment, F →L[ℂ] F)) (f : C(Segment, F)) : C(Segment, F) :=
  ⟨fun s => A s (f s), A.continuous.clm_apply f.continuous⟩

theorem applyPath_apply (A : C(Segment, F →L[ℂ] F)) (f : C(Segment, F)) (s : Segment) :
    applyPath A f s = A s (f s) := rfl

theorem norm_applyPath_le (A : C(Segment, F →L[ℂ] F)) (f : C(Segment, F)) :
    ‖applyPath A f‖ ≤ ‖A‖ * ‖f‖ := by
  refine (ContinuousMap.norm_le (applyPath A f)
    (mul_nonneg (norm_nonneg A) (norm_nonneg f))).mpr ?_
  intro s
  exact ((A s).le_opNorm (f s)).trans
    (mul_le_mul (A.norm_coe_le_norm s) (f.norm_coe_le_norm s) (norm_nonneg _) (norm_nonneg _))

def pathLinear (A : C(Segment, F →L[ℂ] F)) : C(Segment, F) →ₗ[ℂ] C(Segment, F) where
  toFun := applyPath A
  map_add' f g := by
    ext s
    exact (A s).map_add (f s) (g s)
  map_smul' c f := by
    ext s
    exact (A s).map_smul c (f s)

def pathOperator (A : C(Segment, F →L[ℂ] F)) : C(Segment, F) →L[ℂ] C(Segment, F) :=
  (pathLinear A).mkContinuous ‖A‖ (norm_applyPath_le A)

theorem pathOperator_apply (A : C(Segment, F →L[ℂ] F)) (f : C(Segment, F)) (s : Segment) :
    pathOperator A f s = A s (f s) := rfl

theorem norm_pathOperator_le (A : C(Segment, F →L[ℂ] F)) : ‖pathOperator A‖ ≤ ‖A‖ := by
  refine ContinuousLinearMap.opNorm_le_bound (pathOperator A) (norm_nonneg A) ?_
  exact norm_applyPath_le A

def coefficientLinear : C(Segment, F →L[ℂ] F) →ₗ[ℂ] (C(Segment, F) →L[ℂ] C(Segment, F)) where
  toFun := pathOperator
  map_add' A B := by
    ext f s
    rfl
  map_smul' c A := by
    ext f s
    rfl

def coefficientCLM : C(Segment, F →L[ℂ] F) →L[ℂ] (C(Segment, F) →L[ℂ] C(Segment, F)) := by
  let L : C(Segment, F →L[ℂ] F) →ₗ[ℂ] (C(Segment, F) →L[ℂ] C(Segment, F)) :=
    coefficientLinear
  have hL : ∀ A : C(Segment, F →L[ℂ] F), ‖L A‖ ≤ 1 * ‖A‖ := by
    intro A
    simpa only [one_mul] using! norm_pathOperator_le A
  exact LinearMap.mkContinuous (𝕜 := ℂ) (𝕜₂ := ℂ)
    (E := C(Segment, F →L[ℂ] F)) (F := C(Segment, F) →L[ℂ] C(Segment, F))
    (σ := RingHom.id ℂ) L 1 hL

theorem coefficientCLM_apply (A : C(Segment, F →L[ℂ] F)) : coefficientCLM A = pathOperator A := rfl

end ProjectiveTwistorEinsteinGerms.ContinuousPathOperator
