module

public import ProjectiveTwistorEinsteinGerms.Analysis.OriginalCoefficientOperatorNorms
public import ProjectiveTwistorEinsteinGerms.Analysis.FiniteSeriesNormCalculus

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.OriginalFiniteSeriesInputs

open FixedTangent Spinor NormalizedQGroupedInput ActualGroupedAnalyticRecordSpace
open ActualGroupedCoefficientAnalytic OriginalCoefficientOperatorNorms FiniteSeriesNormCalculus
open scoped BigOperators

/-- Exactly the existing joint initial Record/direction/complex-time parameter space. -/
abbrev Parameter (R : ℝ) := (Record R × EuclideanSpace ℂ Index) × ℂ

def initialProjection (R M : ℝ) (r : ℕ) : NormedOperator (Parameter R) (Fiber r) :=
  (M : ℂ) • (fiberCoordinate R r).comp
    ((ContinuousLinearMap.fst ℂ (Record R) (EuclideanSpace ℂ Index)).comp
      (ContinuousLinearMap.fst ℂ (Record R × EuclideanSpace ℂ Index) ℂ))

def directionProjection (R A : ℝ) : NormedOperator (Parameter R) (EuclideanSpace ℂ Index) :=
  (A : ℂ) • (ContinuousLinearMap.snd ℂ (Record R) (EuclideanSpace ℂ Index)).comp
    (ContinuousLinearMap.fst ℂ (Record R × EuclideanSpace ℂ Index) ℂ)

def timeProjection (R S : ℝ) : NormedOperator (Parameter R) ℂ :=
  (S : ℂ) • ContinuousLinearMap.snd ℂ (Record R × EuclideanSpace ℂ Index) ℂ

theorem initialProjection_apply (R M : ℝ) (r : ℕ) (p : Parameter R) :
    initialProjection R M r p = (M : ℂ) • fiberCoordinate R r p.1.1 := rfl

theorem directionProjection_apply (R A : ℝ) (p : Parameter R) :
    directionProjection R A p = (A : ℂ) • p.1.2 := rfl

theorem timeProjection_apply (R S : ℝ) (p : Parameter R) :
    timeProjection R S p = (S : ℂ) • p.2 := rfl

theorem initialProjection_toFamily (R M : ℝ) (r : ℕ) (p : Parameter R) :
    initialProjection R M r p = fiberEquiv r (toFamily R ((M : ℂ) • p.1.1) r) := by
  rw [toFamily_smul,Pi.smul_apply,map_smul,initialProjection_apply]
  rw [← fiberCoordinate_decode R r p.1.1,LinearEquiv.apply_symm_apply]

theorem initialProjection_norm_le (R M : ℝ) (hR : 0 < R) (hM : 0 ≤ M) (r : ℕ) :
    ‖initialProjection R M r‖ ≤ M*((r.factorial : ℝ)/R^r) := by
  have hfactor : 0 ≤ (r.factorial : ℝ)/R^r := div_nonneg (Nat.cast_nonneg _) (pow_nonneg hR.le r)
  refine (initialProjection R M r).opNorm_le_bound (mul_nonneg hM hfactor) ?_
  intro p
  rw [initialProjection_apply,norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hM]
  have hcoord : ‖fiberCoordinate R r p.1.1‖ ≤ ((r.factorial : ℝ)/R^r)*‖p‖ :=
    ((fiberCoordinate R r).le_opNorm _).trans
      (mul_le_mul (initial_coordinate_norm_le_factorial R hR r)
        ((norm_fst_le p.1).trans (norm_fst_le p)) (norm_nonneg p.1.1) hfactor)
  calc
    _ ≤ M*(((r.factorial : ℝ)/R^r)*‖p‖) := mul_le_mul_of_nonneg_left hcoord hM
    _ = _ := by rw [mul_assoc]

theorem directionProjection_norm_le (R A : ℝ) (hA : 0 ≤ A) : ‖directionProjection R A‖ ≤ A := by
  refine (directionProjection R A).opNorm_le_bound hA ?_
  intro p
  rw [directionProjection_apply,norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hA]
  exact mul_le_mul_of_nonneg_left ((norm_snd_le p.1).trans (norm_fst_le p)) hA

theorem timeProjection_norm_le (R S : ℝ) (hS : 0 ≤ S) : ‖timeProjection R S‖ ≤ S := by
  refine (timeProjection R S).opNorm_le_bound hS ?_
  intro p
  rw [timeProjection_apply,norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hS]
  exact mul_le_mul_of_nonneg_left (norm_snd_le p) hS

/-- Construct the actual original scaled initial coefficients,not an assumed analytic witness. -/
theorem initial_hasBound (R M : ℝ) (hR : 0 < R) (hM : 0 ≤ M) (r : ℕ) :
    HasBound (𝕜 := ℂ) (fun p : Parameter R => fiberEquiv r (toFamily R ((M : ℂ) • p.1.1) r))
      (M*((r.factorial : ℝ)/R^r)) := by
  have h := hasBound_mono (hasBound_linear (initialProjection R M r))
    (initialProjection_norm_le R M hR hM r)
  have he : (initialProjection R M r : Parameter R → Fiber r) =
      fun p => fiberEquiv r (toFamily R ((M : ℂ) • p.1.1) r) :=
    funext (initialProjection_toFamily R M r)
  rw [he] at h
  exact h

theorem direction_hasBound (R A : ℝ) (hA : 0 ≤ A) :
    HasBound (𝕜 := ℂ) (fun p : Parameter R => (A : ℂ) • p.1.2) A := by
  exact hasBound_mono (hasBound_linear (directionProjection R A)) (directionProjection_norm_le R A hA)

theorem time_hasBound (R S : ℝ) (hS : 0 ≤ S) :
    HasBound (𝕜 := ℂ) (fun p : Parameter R => (S : ℂ) • p.2) S := by
  exact hasBound_mono (hasBound_linear (timeProjection R S)) (timeProjection_norm_le R S hS)

/-- A typed direction slot is uncurried isometrically,without a product-space mass estimate. -/
theorem curried_hasBound {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] {n : ℕ} {V : Fin (n+1) → Type*}
    [∀ i, NormedAddCommGroup (V i)] [∀ i, NormedSpace ℂ (V i)] (j : Fin (n+1))
    (D : NormedOperator (V j) (ContinuousMultilinearMap ℂ (fun i => V (j.succAbove i)) F))
    (f : ∀ i, E → V i) (B : Fin (n+1) → ℝ)
    (hf : ∀ i, HasBound (𝕜 := ℂ) (f i) (B i)) :
    HasBound (𝕜 := ℂ) (fun x => D (f j x) (fun i => f (j.succAbove i) x)) (‖D‖*∏ i, B i) := by
  have h := hasBound_multilinear (D.uncurryMid j) f B hf
  simpa only [ContinuousLinearMap.norm_uncurryMid,ContinuousLinearMap.uncurryMid_apply] using! h

end ProjectiveTwistorEinsteinGerms.OriginalFiniteSeriesInputs
