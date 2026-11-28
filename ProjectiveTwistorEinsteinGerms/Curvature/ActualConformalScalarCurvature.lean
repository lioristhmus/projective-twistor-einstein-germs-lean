module

public import ProjectiveTwistorEinsteinGerms.Curvature.ActualConformalConstraintTransform

set_option autoImplicit false

/-!
# Actual conformal scalar curvature: inverse, compatibility and Ricci reduction

This unit derives the ordinary inverse derivative and metric compatibility,
and differentiates the actual LC difference as an equality of local germs.
Its public endpoint is the exact actual scalar-curvature reduction.  The
remaining finite contraction to -8 phi^-1 Delta phi is not proved here.
In particular the final conformal scalar-curvature law is not asserted.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.ActualConformalScalarCurvature

open FixedTangent PlaneWaves CoordinateFields CKConstraintNormal
open GaussianCoordinateResidual GaussianCoordinateConnection GaussianSpatialEvolution
open ActualConstraintPrincipal ActualScalarConstraintNormal
open ActualConformalConstraintTransform
open scoped BigOperators Topology
open Filter

private theorem inverse_symmetric_at (M : SpatialMatrix)
    (hs : ∀ i j, M i j = M j i) (i j : SpatialIndex) : M⁻¹ i j = M⁻¹ j i := by
  have ht : M.transpose = M := by
    ext a b
    exact hs b a
  have hi : (M⁻¹).transpose = M⁻¹ := by rw [Matrix.transpose_nonsing_inv, ht]
  exact congrArg (fun B : SpatialMatrix => B j i) hi

private theorem spatial_inverse_derivative (M : SpatialField) (x : Point)
    (hM : ∀ i j, AnalyticAt ℂ (fun y => M y i j) x)
    (hdet : (M x).det ≠ 0) (a i j : SpatialIndex) :
    spatialPartial a (fun y => (M y)⁻¹ i j) x =
      -(∑ k : SpatialIndex, ∑ l : SpatialIndex,
        (M x)⁻¹ i k * spatialPartial a (fun y => M y k l) x * (M x)⁻¹ l j) := by
  let G : SpatialMatrix := (M x)⁻¹
  let D : SpatialMatrix := fun b c => spatialPartial a (fun y => (M y)⁻¹ b c) x
  let H : SpatialMatrix := fun b c => spatialPartial a (fun y => M y b c) x
  have hG (b c : SpatialIndex) : AnalyticAt ℂ (fun y => (M y)⁻¹ b c) x :=
    AnalyticMatrixInverse.analyticAt_inverse_component M hM hdet b c
  have hdetN : ∀ᶠ y in 𝓝 x, (M y).det ≠ 0 :=
    (AnalyticMatrixInverse.analyticAt_det M hM).continuousAt.eventually_ne hdet
  have hprod (b c : SpatialIndex) :
      (fun y => ∑ k : SpatialIndex, (M y)⁻¹ b k * M y k c) =ᶠ[𝓝 x]
        (fun _ => if b = c then (1 : ℂ) else 0) := by
    filter_upwards [hdetN] with y hy
    simpa only [Matrix.mul_apply, Matrix.one_apply] using
      congrArg (fun B : SpatialMatrix => B b c)
        (Matrix.nonsing_inv_mul (M y) (isUnit_iff_ne_zero.mpr hy))
  have hdiff (b c : SpatialIndex) :
      (∑ k : SpatialIndex,
        (D b k * M x k c + G b k * H k c)) = 0 := by
    have hz : spatialPartial a
        (fun y => ∑ k : SpatialIndex, (M y)⁻¹ b k * M y k c) x = 0 := by
      rw [partial_congr (hprod b c) a]
      simp [spatialPartial, chartPartial, coordPartial]
    rw [partial_sum (fun k => (hG b k).fun_mul (hM k c)) a] at hz
    have ht (k : SpatialIndex) :
        spatialPartial a (fun y => (M y)⁻¹ b k * M y k c) x =
          D b k * M x k c + G b k * H k c := partial_mul (hG b k) (hM k c) a
    simpa only [ht] using hz
  have hmat : D * M x + G * H = 0 := by
    ext b c
    change (∑ k : SpatialIndex, D b k * M x k c) +
        (∑ k : SpatialIndex, G b k * H k c) = 0
    rw [← Finset.sum_add_distrib]
    exact hdiff b c
  have hMG : M x * G = 1 := Matrix.mul_nonsing_inv (M x) (isUnit_iff_ne_zero.mpr hdet)
  have ht : (D * M x + G * H) * G = D + (G * H) * G := by
    rw [add_mul, Matrix.mul_assoc, hMG, mul_one]
  have hz : D + (G * H) * G = 0 := by rw [← ht, hmat, zero_mul]
  have hterm : ((G * H) * G) i j =
      ∑ k : SpatialIndex, ∑ l : SpatialIndex, G i k * H k l * G l j := by
    simp only [Matrix.mul_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
  have hz' := congrArg (fun B : SpatialMatrix => B i j) hz
  change D i j + ((G * H) * G) i j = 0 at hz'
  rw [hterm] at hz'
  change D i j = -(∑ k : SpatialIndex, ∑ l : SpatialIndex, G i k * H k l * G l j)
  linear_combination hz'

private theorem lowered_connection (M : SpatialField) (x : Point)
    (hdet : (M x).det ≠ 0) (hs : ∀ i j, M x i j = M x j i)
    (a i j : SpatialIndex) :
    (∑ k : SpatialIndex, connection3 M x a i k * M x k j) =
      spatialLowerConnection M x a i j := by
  have hpair (l : SpatialIndex) :
      (∑ k : SpatialIndex, (M x)⁻¹ k l * M x k j) = if l = j then 1 else 0 := by
    calc
      _ = ∑ k : SpatialIndex, (M x)⁻¹ l k * M x k j := by
        apply Finset.sum_congr rfl
        intro k _
        rw [inverse_symmetric_at (M x) hs k l]
      _ = _ := by
        simpa only [Matrix.mul_apply, Matrix.one_apply] using
          congrArg (fun B : SpatialMatrix => B l j)
            (Matrix.nonsing_inv_mul (M x) (isUnit_iff_ne_zero.mpr hdet))
  calc
    _ = ∑ l : SpatialIndex, spatialLowerConnection M x a i l *
        (∑ k : SpatialIndex, (M x)⁻¹ k l * M x k j) := by
      simp only [connection3, chartConnection_spatial_spatial_spatial]
      change (∑ k : SpatialIndex,
        (∑ l : SpatialIndex, (M x)⁻¹ k l * spatialLowerConnection M x a i l) * M x k j) = _
      simp only [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro l _
      apply Finset.sum_congr rfl
      intro k _
      ring
    _ = _ := by simp_rw [hpair]; simp [mul_ite]

private theorem spatial_metric_compatibility (M : SpatialField) (x : Point)
    (hdet : (M x).det ≠ 0)
    (hs : ∀ᶠ y in 𝓝 x, ∀ i j, M y i j = M y j i) (a i j : SpatialIndex) :
    spatialPartial a (fun y => M y i j) x =
      (∑ k : SpatialIndex, connection3 M x a i k * M x k j) +
        (∑ k : SpatialIndex, connection3 M x a j k * M x i k) := by
  have hs0 (b c : SpatialIndex) : M x b c = M x c b := by
    have he : (fun y => M y b c) =ᶠ[𝓝 x] (fun y => M y c b) :=
      hs.mono (fun _ hy => hy b c)
    exact he.eq_of_nhds
  have hd : spatialPartial a (fun y => M y j i) x = spatialPartial a (fun y => M y i j) x :=
    partial_congr (hs.mono (fun _ hy => hy j i)) a
  have hlast : (∑ k : SpatialIndex, connection3 M x a j k * M x i k) =
      spatialLowerConnection M x a j i := by
    calc
      _ = ∑ k : SpatialIndex, connection3 M x a j k * M x k i := by
        apply Finset.sum_congr rfl
        intro k _
        rw [hs0 i k]
      _ = _ := lowered_connection M x hdet hs0 a j i
  rw [lowered_connection M x hdet hs0 a i j, hlast]
  change spatialPartial a (fun y => M y i j) x =
    (spatialPartial a (fun y => M y i j) x + spatialPartial i (fun y => M y a j) x -
      spatialPartial j (fun y => M y a i) x) / 2 +
    (spatialPartial a (fun y => M y j i) x + spatialPartial j (fun y => M y a i) x -
      spatialPartial i (fun y => M y a j) x) / 2
  rw [hd]
  ring

/-- A reduction for the same actual scalar curvature.  Its correction Q is
computed from the actual conformal LC difference and its coordinate partials.
No curvature transformation is assumed.  The final trace contraction of Q
to -8 phi^-1 Delta phi remains a separate, unproved step here. -/
theorem actual_conformal_scalar_curvature_reduction
    (M : SpatialField) (phi : Point → ℂ) (x : Point)
    (hM : ∀ i j, AnalyticAt ℂ (fun y => M y i j) x)
    (hphi : AnalyticAt ℂ phi x) (hdet : (M x).det ≠ 0) (hphi0 : phi x ≠ 0)
    (hs : ∀ᶠ y in 𝓝 x, ∀ i j, M y i j = M y j i) :
    let gamma : SpatialField := fun y i j => phi y ^ 4 * M y i j;
    let C : Point → SpatialIndex → SpatialIndex → SpatialIndex → ℂ := fun y i j k =>
      2 * (phi y)⁻¹ *
        ((if k = i then 1 else 0) * spatialPartial j phi y +
          (if k = j then 1 else 0) * spatialPartial i phi y -
          M y i j * (∑ l : SpatialIndex, (M y)⁻¹ k l * spatialPartial l phi y));
    let Q : SpatialMatrix := fun i j =>
      (∑ a : SpatialIndex,
        (spatialPartial a (fun y => C y i j a) x - spatialPartial i (fun y => C y a j a) x)) +
      (∑ a : SpatialIndex, ∑ n : SpatialIndex,
        (connection3 M x a n a * C x i j n + C x a n a * connection3 M x i j n -
          connection3 M x i n a * C x a j n - C x i n a * connection3 M x a j n)) +
      (∑ a : SpatialIndex, ∑ n : SpatialIndex,
        (C x a n a * C x i j n - C x i n a * C x a j n));
    (∀ a i j : SpatialIndex, spatialPartial a (fun y => (M y)⁻¹ i j) x =
      -(∑ k : SpatialIndex, ∑ l : SpatialIndex,
        (M x)⁻¹ i k * spatialPartial a (fun y => M y k l) x * (M x)⁻¹ l j)) ∧
    (∀ a i j : SpatialIndex, spatialPartial a (fun y => M y i j) x =
      (∑ k : SpatialIndex, connection3 M x a i k * M x k j) +
        (∑ k : SpatialIndex, connection3 M x a j k * M x i k)) ∧
    spatialScalar gamma x = (phi x ^ 4)⁻¹ *
      (spatialScalar M x + ∑ i : SpatialIndex, ∑ j : SpatialIndex, (M x)⁻¹ i j * Q i j) := by
  classical
  let gamma : SpatialField := fun y i j => phi y ^ 4 * M y i j
  let C : Point → SpatialIndex → SpatialIndex → SpatialIndex → ℂ := fun y i j k =>
    2 * (phi y)⁻¹ *
      ((if k = i then 1 else 0) * spatialPartial j phi y +
        (if k = j then 1 else 0) * spatialPartial i phi y -
        M y i j * (∑ l : SpatialIndex, (M y)⁻¹ k l * spatialPartial l phi y))
  let Q : SpatialMatrix := fun i j =>
    (∑ a : SpatialIndex,
      (spatialPartial a (fun y => C y i j a) x - spatialPartial i (fun y => C y a j a) x)) +
    (∑ a : SpatialIndex, ∑ n : SpatialIndex,
      (connection3 M x a n a * C x i j n + C x a n a * connection3 M x i j n -
        connection3 M x i n a * C x a j n - C x i n a * connection3 M x a j n)) +
    (∑ a : SpatialIndex, ∑ n : SpatialIndex,
      (C x a n a * C x i j n - C x i n a * C x a j n))
  have hs0 (i j : SpatialIndex) : M x i j = M x j i := by
    have he : (fun y => M y i j) =ᶠ[𝓝 x] (fun y => M y j i) :=
      hs.mono (fun _ hy => hy i j)
    exact he.eq_of_nhds
  have hnear : ∀ᶠ y in 𝓝 x,
      (∀ i j, AnalyticAt ℂ (fun z => M z i j) y) ∧ AnalyticAt ℂ phi y ∧
        (M y).det ≠ 0 ∧ phi y ≠ 0 ∧ (∀ i j, M y i j = M y j i) := by
    filter_upwards [eventually_all.2 (fun i => eventually_all.2
      (fun j => (hM i j).eventually_analyticAt)), hphi.eventually_analyticAt,
      (AnalyticMatrixInverse.analyticAt_det M hM).continuousAt.eventually_ne hdet,
      hphi.continuousAt.eventually_ne hphi0, hs] with y hMy hpy hdy hny hsy
    exact ⟨hMy, hpy, hdy, hny, hsy⟩
  have hLC (i j k : SpatialIndex) :
      (fun y => connection3 gamma y i j k) =ᶠ[𝓝 x]
        (fun y => connection3 M y i j k + C y i j k) := by
    filter_upwards [hnear] with y hy
    exact (actual_conformal_connection_transform M phi y hy.1 hy.2.1
      hy.2.2.1 hy.2.2.2.1 hy.2.2.2.2).2 i j k
  have hLC0 (i j k : SpatialIndex) : connection3 gamma x i j k =
      connection3 M x i j k + C x i j k := (hLC i j k).eq_of_nhds
  have hC (i j k : SpatialIndex) : AnalyticAt ℂ (fun y => C y i j k) x := by
    have hu : AnalyticAt ℂ (fun y => ∑ l : SpatialIndex, (M y)⁻¹ k l * spatialPartial l phi y) x := by
      apply Finset.analyticAt_fun_sum
      intro l _
      exact (AnalyticMatrixInverse.analyticAt_inverse_component M hM hdet k l).fun_mul
        (analytic_partial hphi l)
    exact (analyticAt_const.fun_mul (hphi.fun_inv hphi0)).fun_mul
      (((analyticAt_const.fun_mul (analytic_partial hphi j)).fun_add
        (analyticAt_const.fun_mul (analytic_partial hphi i))).fun_sub ((hM i j).fun_mul hu))
  have hD (a i j k : SpatialIndex) :
      spatialPartial a (fun y => connection3 gamma y i j k) x =
        spatialPartial a (fun y => connection3 M y i j k) x +
          spatialPartial a (fun y => C y i j k) x :=
    (partial_congr (hLC i j k) a).trans
      (partial_add (analytic_connection3 M hM hdet i j k) (hC i j k) a)
  have hCurv (a b c d : SpatialIndex) : spatialRaisedCurvature gamma x a b c d =
      spatialRaisedCurvature M x a b c d +
      (spatialPartial a (fun y => C y b c d) x - spatialPartial b (fun y => C y a c d) x) +
      (∑ n : SpatialIndex,
        (connection3 M x a n d * C x b c n + C x a n d * connection3 M x b c n -
          connection3 M x b n d * C x a c n - C x b n d * connection3 M x a c n)) +
      (∑ n : SpatialIndex, (C x a n d * C x b c n - C x b n d * C x a c n)) := by
    have hquad :
        (∑ n : SpatialIndex,
          ((connection3 M x a n d + C x a n d) * (connection3 M x b c n + C x b c n) -
            (connection3 M x b n d + C x b n d) * (connection3 M x a c n + C x a c n))) =
        (∑ n : SpatialIndex, (connection3 M x a n d * connection3 M x b c n -
          connection3 M x b n d * connection3 M x a c n)) +
        (∑ n : SpatialIndex,
          (connection3 M x a n d * C x b c n + C x a n d * connection3 M x b c n -
            connection3 M x b n d * C x a c n - C x b n d * connection3 M x a c n)) +
        (∑ n : SpatialIndex, (C x a n d * C x b c n - C x b n d * C x a c n)) := by
      simp only [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro n _
      ring
    unfold spatialRaisedCurvature spatialConnection
    change spatialPartial a (fun y => connection3 gamma y b c d) x -
        spatialPartial b (fun y => connection3 gamma y a c d) x +
        (∑ n : SpatialIndex, (connection3 gamma x a n d * connection3 gamma x b c n -
          connection3 gamma x b n d * connection3 gamma x a c n)) = _
    rw [hD, hD]
    simp_rw [hLC0]
    rw [hquad]
    change _ = (spatialPartial a (fun y => connection3 M y b c d) x -
      spatialPartial b (fun y => connection3 M y a c d) x +
      (∑ n : SpatialIndex, (connection3 M x a n d * connection3 M x b c n -
        connection3 M x b n d * connection3 M x a c n))) + _ + _ + _
    ring
  have hRic (i j : SpatialIndex) : spatialRic gamma x i j = spatialRic M x i j + Q i j := by
    unfold spatialRic
    simp_rw [hCurv]
    simp only [Finset.sum_add_distrib]
    change _ = (∑ a : SpatialIndex, spatialRaisedCurvature M x a i j a) + _
    dsimp only [Q]
    ring
  have hInv : (gamma x)⁻¹ =
      (show SpatialMatrix from fun i j => (phi x ^ 4)⁻¹ * (M x)⁻¹ i j) :=
    (actual_conformal_connection_transform M phi x hM hphi hdet hphi0 hs0).1
  refine ⟨spatial_inverse_derivative M x hM hdet, spatial_metric_compatibility M x hdet hs, ?_⟩
  change spatialScalar gamma x = (phi x ^ 4)⁻¹ *
    (spatialScalar M x + (∑ i : SpatialIndex, ∑ j : SpatialIndex, (M x)⁻¹ i j * Q i j))
  calc
    spatialScalar gamma x = (phi x ^ 4)⁻¹ *
        (∑ i : SpatialIndex, ∑ j : SpatialIndex,
          (M x)⁻¹ i j * (spatialRic M x i j + Q i j)) := by
      unfold spatialScalar
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      rw [hInv, hRic]
      change ((phi x ^ 4)⁻¹ * (M x)⁻¹ i j) * _ = _
      ring
    _ = _ := by
      simp only [mul_add, Finset.sum_add_distrib, spatialScalar]

end ProjectiveTwistorEinsteinGerms.ActualConformalScalarCurvature
