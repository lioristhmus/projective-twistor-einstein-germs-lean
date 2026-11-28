module

public import ProjectiveTwistorEinsteinGerms.Curvature.ActualScalarConstraintNormal

/-!
# Actual conformal spatial LC transformation: the connection-level bridge

Both inverse matrices are ordinary inverses of the actual supplied metrics.
The derivative is the original spatialPartial in the Gaussian chart.
This unit derives the conformal inverse and connection difference. It does
not assume or conclude the scalar-curvature/divergence transformation or
an analytic constraint/Einstein solution.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.ActualConformalConstraintTransform

open FixedTangent PlaneWaves CoordinateFields CKConstraintNormal
open GaussianCoordinateResidual GaussianCoordinateConnection GaussianSpatialEvolution
open ActualConstraintPrincipal
open scoped BigOperators Topology

private theorem spatial_line_derivative {f : Point → ℂ} {x : Point}
    (hf : AnalyticAt ℂ f x) (a : SpatialIndex) :
    HasDerivAt (fun t : ℂ => f (shift x (chartIndex a.succ) t))
      (spatialPartial a f x) 0 := by
  have hf' : AnalyticAt ℂ f (shift x (chartIndex a.succ) 0) := by
    simpa only [shift_zero] using hf
  exact (hf'.comp (FiniteWaveGeometry.analyticAt_shift x (chartIndex a.succ))).differentiableAt.hasDerivAt

private theorem spatial_first_conformal (barGamma : SpatialField) (phi : Point → ℂ)
    (x : Point) (hg : ∀ i j, AnalyticAt ℂ (fun y => barGamma y i j) x)
    (hphi : AnalyticAt ℂ phi x) (a i j : SpatialIndex) :
    spatialPartial a (fun y => phi y ^ 4 * barGamma y i j) x =
      4 * phi x ^ 3 * spatialPartial a phi x * barGamma x i j +
        phi x ^ 4 * spatialPartial a (fun y => barGamma y i j) x := by
  have hp := spatial_line_derivative hphi a
  have hd := ((hp.fun_mul hp).fun_mul (hp.fun_mul hp)).fun_mul
    (spatial_line_derivative (hg i j) a)
  have hd' : HasDerivAt
      (fun t : ℂ => phi (shift x (chartIndex a.succ) t) ^ 4 *
        barGamma (shift x (chartIndex a.succ) t) i j)
      (4 * phi x ^ 3 * spatialPartial a phi x * barGamma x i j +
        phi x ^ 4 * spatialPartial a (fun y => barGamma y i j) x) 0 := by
    convert hd using 1
    · ext t
      ring
    · simp only [shift_zero]
      ring
  exact hd'.deriv

private theorem inverse_conformal (M : SpatialMatrix) (c : ℂ)
    (hdet : M.det ≠ 0) (hc : c ≠ 0) :
    (show SpatialMatrix from fun i j => c * M i j)⁻¹ =
      (show SpatialMatrix from fun i j => c⁻¹ * M⁻¹ i j) := by
  apply Matrix.inv_eq_right_inv
  ext i j
  change (∑ l : SpatialIndex, (c * M i l) * (c⁻¹ * M⁻¹ l j)) =
    (1 : SpatialMatrix) i j
  calc
    _ = ∑ l : SpatialIndex, M i l * M⁻¹ l j := by
      apply Finset.sum_congr rfl
      intro l _
      field_simp [hc]
    _ = (1 : SpatialMatrix) i j := by
      simpa only [Matrix.mul_apply] using
        congrArg (fun A : SpatialMatrix => A i j)
          (Matrix.mul_nonsing_inv M (isUnit_iff_ne_zero.mpr hdet))

/-- The conformal spatial metric has its actual ordinary inverse and the
original LC connection difference, with no replacement connection witness. -/
theorem actual_conformal_connection_transform (barGamma : SpatialField) (phi : Point → ℂ)
    (x : Point) (hg : ∀ i j, AnalyticAt ℂ (fun y => barGamma y i j) x)
    (hphi : AnalyticAt ℂ phi x) (hdet : (barGamma x).det ≠ 0)
    (hphi0 : phi x ≠ 0) (hsym : ∀ i j, barGamma x i j = barGamma x j i) :
    let gamma : SpatialField := fun y i j => phi y ^ 4 * barGamma y i j;
    (gamma x)⁻¹ = (show SpatialMatrix from fun i j =>
      (phi x ^ 4)⁻¹ * (barGamma x)⁻¹ i j) ∧
    ∀ i j k : SpatialIndex, connection3 gamma x i j k = connection3 barGamma x i j k +
      2 * (phi x)⁻¹ *
        ((if k = i then 1 else 0) * spatialPartial j phi x +
          (if k = j then 1 else 0) * spatialPartial i phi x -
          barGamma x i j * ∑ l : SpatialIndex, (barGamma x)⁻¹ k l * spatialPartial l phi x) := by
  let gamma : SpatialField := fun y i j => phi y ^ 4 * barGamma y i j
  have hInv : (gamma x)⁻¹ = (show SpatialMatrix from fun i j =>
      (phi x ^ 4)⁻¹ * (barGamma x)⁻¹ i j) :=
    inverse_conformal (barGamma x) (phi x ^ 4) hdet (pow_ne_zero 4 hphi0)
  refine ⟨hInv, ?_⟩
  intro i j k
  have hlower (l : SpatialIndex) : spatialLowerConnection gamma x i j l =
      phi x ^ 4 * spatialLowerConnection barGamma x i j l +
        2 * phi x ^ 3 *
          (spatialPartial i phi x * barGamma x j l +
            spatialPartial j phi x * barGamma x i l -
            spatialPartial l phi x * barGamma x i j) := by
    change (spatialPartial i (fun y => phi y ^ 4 * barGamma y j l) x +
      spatialPartial j (fun y => phi y ^ 4 * barGamma y i l) x -
      spatialPartial l (fun y => phi y ^ 4 * barGamma y i j) x) / 2 =
      phi x ^ 4 *
        ((spatialPartial i (fun y => barGamma y j l) x +
          spatialPartial j (fun y => barGamma y i l) x -
          spatialPartial l (fun y => barGamma y i j) x) / 2) + _
    rw [spatial_first_conformal barGamma phi x hg hphi i j l,
      spatial_first_conformal barGamma phi x hg hphi j i l,
      spatial_first_conformal barGamma phi x hg hphi l i j]
    ring
  have hcontract (a b : SpatialIndex) :
      (∑ l : SpatialIndex, (barGamma x)⁻¹ a l * barGamma x b l) =
        (if a = b then 1 else 0) := by
    calc
      _ = ∑ l : SpatialIndex, (barGamma x)⁻¹ a l * barGamma x l b := by
        apply Finset.sum_congr rfl
        intro l _
        rw [hsym b l]
      _ = _ := by
        simpa only [Matrix.mul_apply, Matrix.one_apply] using
          congrArg (fun A : SpatialMatrix => A a b)
            (Matrix.nonsing_inv_mul (barGamma x) (isUnit_iff_ne_zero.mpr hdet))
  have hsum :
      (∑ l : SpatialIndex, (barGamma x)⁻¹ k l *
        (spatialPartial i phi x * barGamma x j l +
          spatialPartial j phi x * barGamma x i l -
          spatialPartial l phi x * barGamma x i j)) =
      spatialPartial i phi x * (∑ l : SpatialIndex, (barGamma x)⁻¹ k l * barGamma x j l) +
        spatialPartial j phi x * (∑ l : SpatialIndex, (barGamma x)⁻¹ k l * barGamma x i l) -
        barGamma x i j * (∑ l : SpatialIndex, (barGamma x)⁻¹ k l * spatialPartial l phi x) := by
    calc
      _ = ∑ l : SpatialIndex,
          (spatialPartial i phi x * ((barGamma x)⁻¹ k l * barGamma x j l) +
            spatialPartial j phi x * ((barGamma x)⁻¹ k l * barGamma x i l) -
            barGamma x i j * ((barGamma x)⁻¹ k l * spatialPartial l phi x)) := by
        apply Finset.sum_congr rfl
        intro l _
        ring
      _ = _ := by
        simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.mul_sum]
  change spatialConnection gamma x i j k = spatialConnection barGamma x i j k + _
  calc
    _ = ∑ l : SpatialIndex, (gamma x)⁻¹ k l * spatialLowerConnection gamma x i j l :=
      spatialConnection_formula gamma x i j k
    _ = ∑ l : SpatialIndex,
        ((barGamma x)⁻¹ k l * spatialLowerConnection barGamma x i j l +
          (2 * (phi x)⁻¹) * ((barGamma x)⁻¹ k l *
            (spatialPartial i phi x * barGamma x j l +
              spatialPartial j phi x * barGamma x i l -
              spatialPartial l phi x * barGamma x i j))) := by
      apply Finset.sum_congr rfl
      intro l _
      rw [hInv, hlower l]
      change (phi x ^ 4)⁻¹ * (barGamma x)⁻¹ k l * _ = _
      field_simp [hphi0]
    _ = (∑ l : SpatialIndex, (barGamma x)⁻¹ k l * spatialLowerConnection barGamma x i j l) +
        (2 * (phi x)⁻¹) *
          (∑ l : SpatialIndex, (barGamma x)⁻¹ k l *
            (spatialPartial i phi x * barGamma x j l +
              spatialPartial j phi x * barGamma x i l -
              spatialPartial l phi x * barGamma x i j)) := by
      simp only [Finset.sum_add_distrib, Finset.mul_sum]
    _ = _ := by
      rw [← spatialConnection_formula barGamma x i j k, hsum, hcontract k j, hcontract k i]
      ring

end ProjectiveTwistorEinsteinGerms.ActualConformalConstraintTransform
