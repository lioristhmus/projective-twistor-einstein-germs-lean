module

public import ProjectiveTwistorEinsteinGerms.Curvature.ActualConformalConstraintTransform

/-!
# The actual conformal raised divergence, including its trace correction

The inverse, spatial connection and tensor divergence are the existing
ordinary metric constructions.  Symmetry and the trace condition on A are
point conditions.  No derivative of the trace, momentum solution, scalar
curvature transformation or constraint existence is asserted here.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.ActualConformalDivergence

open FixedTangent PlaneWaves CoordinateFields CKConstraintNormal
open GaussianCoordinateResidual GaussianCoordinateConnection
open ActualConstraintPrincipal ActualConstraintJets
open ActualConformalConstraintTransform
open scoped BigOperators Topology
open Filter

private theorem spatial_inverse_square {phi : Point → ℂ} {x : Point}
    (hphi : AnalyticAt ℂ phi x) (hphi0 : phi x ≠ 0) (b : SpatialIndex) :
    spatialPartial b (fun y => (phi y ^ 2)⁻¹) x =
      -2 * (phi x ^ 3)⁻¹ * spatialPartial b phi x := by
  have hpsi : AnalyticAt ℂ (fun y => (phi y ^ 2)⁻¹) x :=
    (hphi.pow 2).fun_inv (pow_ne_zero 2 hphi0)
  have hphi2 : AnalyticAt ℂ (fun y => phi y ^ 2) x := hphi.pow 2
  have hp2 : spatialPartial b (fun y => phi y ^ 2) x =
      2 * phi x * spatialPartial b phi x := by
    calc
      _ = spatialPartial b (fun y => phi y * phi y) x := by simp only [pow_two]
      _ = _ := by rw [partial_mul hphi hphi b]; ring
  have he : (fun y => phi y ^ 2 * (phi y ^ 2)⁻¹) =ᶠ[𝓝 x] (fun _ => (1 : ℂ)) :=
    (hphi.continuousAt.eventually_ne hphi0).mono
      (fun y hy => mul_inv_cancel₀ (pow_ne_zero 2 hy))
  have hz : spatialPartial b (fun y => phi y ^ 2 * (phi y ^ 2)⁻¹) x = 0 := by
    rw [partial_congr he b]
    simp [spatialPartial, chartPartial, coordPartial]
  rw [partial_mul hphi2 hpsi b, hp2] at hz
  have hz' : phi x ^ 2 * spatialPartial b (fun y => (phi y ^ 2)⁻¹) x =
      -(2 * phi x * spatialPartial b phi x) * (phi x ^ 2)⁻¹ := by
    linear_combination hz
  apply mul_left_cancel₀ (pow_ne_zero 2 hphi0)
  rw [hz']
  field_simp [hphi0]

private def shiftTensor (M G : SpatialMatrix) (p : SpatialVector)
    (b c k : SpatialIndex) : ℂ :=
  (if k = b then 1 else 0) * p c + (if k = c then 1 else 0) * p b -
    M b c * (∑ l : SpatialIndex, G k l * p l)

private theorem shift_trace (M G : SpatialMatrix) (p : SpatialVector)
    (hGs : ∀ i j, G i j = G j i)
    (hpair : ∀ c a, (∑ b : SpatialIndex, G b c * M b a) =
      if c = a then 1 else 0) (k : SpatialIndex) :
    (∑ b : SpatialIndex, ∑ c : SpatialIndex, G b c * shiftTensor M G p b c k) =
      -(∑ l : SpatialIndex, G k l * p l) := by
  classical
  have htr : (∑ b : SpatialIndex, ∑ c : SpatialIndex, G b c * M b c) = 3 := by
    rw [Finset.sum_comm]
    simp_rw [hpair]
    norm_num [Fin.sum_univ_three]
  have h1 : (∑ b : SpatialIndex, ∑ c : SpatialIndex,
      G b c * ((if k = b then 1 else 0) * p c)) = ∑ l : SpatialIndex, G k l * p l := by
    calc
      _ = ∑ b : SpatialIndex, if k = b then (∑ c : SpatialIndex, G k c * p c) else 0 := by
        apply Finset.sum_congr rfl
        intro b _
        by_cases hb : k = b
        · subst b
          simp
        · simp [hb]
      _ = _ := by simp
  have h2 : (∑ b : SpatialIndex, ∑ c : SpatialIndex,
      G b c * ((if k = c then 1 else 0) * p b)) = ∑ l : SpatialIndex, G k l * p l := by
    simp only [mul_ite, ite_mul, one_mul, zero_mul, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    apply Finset.sum_congr rfl
    intro b _
    rw [hGs b k]
  have h3 : (∑ b : SpatialIndex, ∑ c : SpatialIndex,
      G b c * (M b c * (∑ l : SpatialIndex, G k l * p l))) =
      3 * (∑ l : SpatialIndex, G k l * p l) := by
    calc
      _ = (∑ b : SpatialIndex, ∑ c : SpatialIndex, G b c * M b c) *
          (∑ l : SpatialIndex, G k l * p l) := by
        simp only [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro b _
        apply Finset.sum_congr rfl
        intro c _
        ring
      _ = _ := by rw [htr]
  calc
    _ = (∑ b : SpatialIndex, ∑ c : SpatialIndex,
          G b c * ((if k = b then 1 else 0) * p c)) +
        (∑ b : SpatialIndex, ∑ c : SpatialIndex,
          G b c * ((if k = c then 1 else 0) * p b)) -
        (∑ b : SpatialIndex, ∑ c : SpatialIndex,
          G b c * (M b c * (∑ l : SpatialIndex, G k l * p l))) := by
      simp only [shiftTensor, mul_sub, mul_add, Finset.sum_sub_distrib,
        Finset.sum_add_distrib]
    _ = _ := by rw [h1, h2, h3]; ring

private theorem correction_contraction (M G A : SpatialMatrix) (p : SpatialVector)
    (hGs : ∀ i j, G i j = G j i)
    (hpair : ∀ c a, (∑ b : SpatialIndex, G b c * M b a) =
      if c = a then 1 else 0)
    (hAs : ∀ i j, A i j = A j i) (a : SpatialIndex) :
    (∑ b : SpatialIndex, ∑ c : SpatialIndex, G b c *
      (p b * A c a +
        (∑ k : SpatialIndex, shiftTensor M G p b c k * A k a) +
        (∑ k : SpatialIndex, shiftTensor M G p b a k * A c k))) =
      p a * (∑ b : SpatialIndex, ∑ c : SpatialIndex, G b c * A b c) := by
  classical
  let u : SpatialVector := fun k => ∑ l : SpatialIndex, G k l * p l
  have hfirst : (∑ b : SpatialIndex, ∑ c : SpatialIndex, G b c * (p b * A c a)) =
      ∑ k : SpatialIndex, u k * A k a := by
    rw [Finset.sum_comm]
    simp only [u, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro c _
    apply Finset.sum_congr rfl
    intro b _
    rw [hGs b c]
    ring
  have hsecond : (∑ b : SpatialIndex, ∑ c : SpatialIndex,
      G b c * (∑ k : SpatialIndex, shiftTensor M G p b c k * A k a)) =
      -(∑ k : SpatialIndex, u k * A k a) := by
    calc
      _ = ∑ b : SpatialIndex, ∑ k : SpatialIndex, ∑ c : SpatialIndex,
          G b c * (shiftTensor M G p b c k * A k a) := by
        simp only [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro b _
        rw [Finset.sum_comm]
      _ = ∑ k : SpatialIndex, ∑ b : SpatialIndex, ∑ c : SpatialIndex,
          G b c * (shiftTensor M G p b c k * A k a) := by rw [Finset.sum_comm]
      _ = ∑ k : SpatialIndex,
          (∑ b : SpatialIndex, ∑ c : SpatialIndex, G b c * shiftTensor M G p b c k) * A k a := by
        simp only [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro k _
        apply Finset.sum_congr rfl
        intro b _
        apply Finset.sum_congr rfl
        intro c _
        ring
      _ = _ := by
        simp_rw [shift_trace M G p hGs hpair]
        simp only [u, neg_mul, Finset.sum_neg_distrib]
  have h31 : (∑ b : SpatialIndex, ∑ c : SpatialIndex, G b c *
      (∑ k : SpatialIndex, (if k = b then 1 else 0) * p a * A c k)) =
      p a * (∑ b : SpatialIndex, ∑ c : SpatialIndex, G b c * A b c) := by
    simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b _
    apply Finset.sum_congr rfl
    intro c _
    rw [hAs c b]
    ring
  have h32 : (∑ b : SpatialIndex, ∑ c : SpatialIndex, G b c *
      (∑ k : SpatialIndex, (if k = a then 1 else 0) * p b * A c k)) =
      ∑ k : SpatialIndex, u k * A k a := by
    simpa only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true] using hfirst
  have h33 : (∑ b : SpatialIndex, ∑ c : SpatialIndex, G b c *
      (∑ k : SpatialIndex, M b a * u k * A c k)) =
      ∑ k : SpatialIndex, u k * A a k := by
    calc
      _ = ∑ c : SpatialIndex, (∑ k : SpatialIndex, u k * A c k) *
          (∑ b : SpatialIndex, G b c * M b a) := by
        rw [Finset.sum_comm]
        simp only [Finset.mul_sum, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro c _
        apply Finset.sum_congr rfl
        intro b _
        apply Finset.sum_congr rfl
        intro k _
        ring
      _ = _ := by simp_rw [hpair]; simp [mul_ite]
  have hthird : (∑ b : SpatialIndex, ∑ c : SpatialIndex,
      G b c * (∑ k : SpatialIndex, shiftTensor M G p b a k * A c k)) =
      p a * (∑ b : SpatialIndex, ∑ c : SpatialIndex, G b c * A b c) := by
    calc
      _ = (∑ b : SpatialIndex, ∑ c : SpatialIndex, G b c *
            (∑ k : SpatialIndex, (if k = b then 1 else 0) * p a * A c k)) +
          (∑ b : SpatialIndex, ∑ c : SpatialIndex, G b c *
            (∑ k : SpatialIndex, (if k = a then 1 else 0) * p b * A c k)) -
          (∑ b : SpatialIndex, ∑ c : SpatialIndex, G b c *
            (∑ k : SpatialIndex, M b a * u k * A c k)) := by
        simp only [shiftTensor, u, sub_mul, add_mul, mul_sub, mul_add,
          Finset.sum_sub_distrib, Finset.sum_add_distrib]
      _ = _ := by
        rw [h31, h32, h33]
        have hs : (∑ k : SpatialIndex, u k * A a k) = ∑ k : SpatialIndex, u k * A k a := by
          apply Finset.sum_congr rfl
          intro k _
          rw [hAs a k]
        rw [hs]
        ring
  calc
    _ = (∑ b : SpatialIndex, ∑ c : SpatialIndex, G b c * (p b * A c a)) +
        (∑ b : SpatialIndex, ∑ c : SpatialIndex,
          G b c * (∑ k : SpatialIndex, shiftTensor M G p b c k * A k a)) +
        (∑ b : SpatialIndex, ∑ c : SpatialIndex,
          G b c * (∑ k : SpatialIndex, shiftTensor M G p b a k * A c k)) := by
      simp only [mul_add, Finset.sum_add_distrib]
    _ = _ := by rw [hfirst, hsecond, hthird]; ring

/-- The original raised tensor divergence under gamma = phi^4 barGamma,
with its actual trace correction.  The final specialization requires only
the original tensor's trace at this point, not a nearby trace assumption. -/
theorem actual_conformal_raised_divergence
    (barGamma : SpatialField) (phi : Point → ℂ) (A : Point → SpatialMatrix) (x : Point)
    (hg : ∀ i j, AnalyticAt ℂ (fun y => barGamma y i j) x)
    (hphi : AnalyticAt ℂ phi x)
    (hA : ∀ i j, AnalyticAt ℂ (fun y => A y i j) x)
    (hdet : (barGamma x).det ≠ 0) (hphi0 : phi x ≠ 0)
    (hgs : ∀ i j, barGamma x i j = barGamma x j i)
    (hAs : ∀ i j, A x i j = A x j i) :
    let gamma : SpatialField := fun y i j => phi y ^ 4 * barGamma y i j;
    let K : Point → SpatialMatrix := fun y i j => (phi y ^ 2)⁻¹ * A y i j;
    (∀ i : SpatialIndex, raisedDivTensor gamma K x i =
      (phi x ^ 10)⁻¹ * raisedDivTensor barGamma A x i -
        2 * (phi x ^ 11)⁻¹ *
          (∑ a : SpatialIndex, (barGamma x)⁻¹ i a * spatialPartial a phi x) *
          (∑ b : SpatialIndex, ∑ c : SpatialIndex, (barGamma x)⁻¹ b c * A x b c)) ∧
    ((∑ b : SpatialIndex, ∑ c : SpatialIndex, (barGamma x)⁻¹ b c * A x b c) = 0 →
      ∀ i : SpatialIndex, raisedDivTensor gamma K x i =
        (phi x ^ 10)⁻¹ * raisedDivTensor barGamma A x i) := by
  classical
  let gamma : SpatialField := fun y i j => phi y ^ 4 * barGamma y i j
  let K : Point → SpatialMatrix := fun y i j => (phi y ^ 2)⁻¹ * A y i j
  let G : SpatialMatrix := (barGamma x)⁻¹
  let p : SpatialVector := fun b => spatialPartial b phi x
  have hbase := actual_conformal_connection_transform barGamma phi x hg hphi hdet hphi0 hgs
  have hInv : (gamma x)⁻¹ =
      (show SpatialMatrix from fun i j => (phi x ^ 4)⁻¹ * G i j) := hbase.1
  have hConn (b c k : SpatialIndex) : connection3 gamma x b c k =
      connection3 barGamma x b c k +
        2 * (phi x)⁻¹ * shiftTensor (barGamma x) G p b c k := hbase.2 b c k
  have hGs (i j : SpatialIndex) : G i j = G j i := by
    have ht : (barGamma x).transpose = barGamma x := by
      ext a b
      exact hgs b a
    have hi : ((barGamma x)⁻¹).transpose = (barGamma x)⁻¹ := by
      rw [Matrix.transpose_nonsing_inv, ht]
    exact congrArg (fun B : SpatialMatrix => B j i) hi
  have hpair (c a : SpatialIndex) : (∑ b : SpatialIndex, G b c * barGamma x b a) =
      if c = a then 1 else 0 := by
    calc
      _ = ∑ b : SpatialIndex, G c b * barGamma x b a := by
        apply Finset.sum_congr rfl
        intro b _
        rw [hGs b c]
      _ = _ := by
        simpa only [G, Matrix.mul_apply, Matrix.one_apply] using
          congrArg (fun B : SpatialMatrix => B c a)
            (Matrix.nonsing_inv_mul (barGamma x) (isUnit_iff_ne_zero.mpr hdet))
  have hPartial (b c a : SpatialIndex) : spatialPartial b (fun y => K y c a) x =
      -2 * (phi x ^ 3)⁻¹ * p b * A x c a +
        (phi x ^ 2)⁻¹ * spatialPartial b (fun y => A y c a) x := by
    have hpsi : AnalyticAt ℂ (fun y => (phi y ^ 2)⁻¹) x :=
      (hphi.pow 2).fun_inv (pow_ne_zero 2 hphi0)
    exact (partial_mul hpsi (hA c a) b).trans
      (by rw [spatial_inverse_square hphi hphi0 b])
  have hSlot (b c a : SpatialIndex) :
      (∑ k : SpatialIndex, connection3 gamma x b c k * K x k a) =
      (phi x ^ 2)⁻¹ * (∑ k : SpatialIndex, connection3 barGamma x b c k * A x k a) +
        2 * (phi x ^ 3)⁻¹ * (∑ k : SpatialIndex, shiftTensor (barGamma x) G p b c k * A x k a) := by
    calc
      _ = ∑ k : SpatialIndex,
          ((phi x ^ 2)⁻¹ * (connection3 barGamma x b c k * A x k a) +
            (2 * (phi x ^ 3)⁻¹) * (shiftTensor (barGamma x) G p b c k * A x k a)) := by
        apply Finset.sum_congr rfl
        intro k _
        rw [hConn]
        change (_ + 2 * (phi x)⁻¹ * _) * ((phi x ^ 2)⁻¹ * A x k a) = _
        field_simp [hphi0]
      _ = _ := by simp only [Finset.sum_add_distrib, Finset.mul_sum]
  have hSlot' (b c a : SpatialIndex) :
      (∑ k : SpatialIndex, connection3 gamma x b a k * K x c k) =
      (phi x ^ 2)⁻¹ * (∑ k : SpatialIndex, connection3 barGamma x b a k * A x c k) +
        2 * (phi x ^ 3)⁻¹ * (∑ k : SpatialIndex, shiftTensor (barGamma x) G p b a k * A x c k) := by
    calc
      _ = ∑ k : SpatialIndex,
          ((phi x ^ 2)⁻¹ * (connection3 barGamma x b a k * A x c k) +
            (2 * (phi x ^ 3)⁻¹) * (shiftTensor (barGamma x) G p b a k * A x c k)) := by
        apply Finset.sum_congr rfl
        intro k _
        rw [hConn]
        change (_ + 2 * (phi x)⁻¹ * _) * ((phi x ^ 2)⁻¹ * A x c k) = _
        field_simp [hphi0]
      _ = _ := by simp only [Finset.sum_add_distrib, Finset.mul_sum]
  have hCov (b c a : SpatialIndex) : covariantTwo gamma K x b c a =
      (phi x ^ 2)⁻¹ * covariantTwo barGamma A x b c a -
        2 * (phi x ^ 3)⁻¹ * (p b * A x c a +
          (∑ k : SpatialIndex, shiftTensor (barGamma x) G p b c k * A x k a) +
          (∑ k : SpatialIndex, shiftTensor (barGamma x) G p b a k * A x c k)) := by
    unfold covariantTwo
    rw [hPartial, hSlot, hSlot']
    ring
  have hLow (a : SpatialIndex) :
      (∑ b : SpatialIndex, ∑ c : SpatialIndex, G b c * covariantTwo gamma K x b c a) =
      (phi x ^ 2)⁻¹ * (∑ b : SpatialIndex, ∑ c : SpatialIndex,
        G b c * covariantTwo barGamma A x b c a) -
      2 * (phi x ^ 3)⁻¹ * p a * (∑ b : SpatialIndex, ∑ c : SpatialIndex, G b c * A x b c) := by
    simp_rw [hCov]
    calc
      _ = (phi x ^ 2)⁻¹ * (∑ b : SpatialIndex, ∑ c : SpatialIndex,
            G b c * covariantTwo barGamma A x b c a) -
          (2 * (phi x ^ 3)⁻¹) * (∑ b : SpatialIndex, ∑ c : SpatialIndex, G b c *
            (p b * A x c a +
              (∑ k : SpatialIndex, shiftTensor (barGamma x) G p b c k * A x k a) +
              (∑ k : SpatialIndex, shiftTensor (barGamma x) G p b a k * A x c k))) := by
        simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro b _
        apply Finset.sum_congr rfl
        intro c _
        ring
      _ = _ := by rw [correction_contraction (barGamma x) G (A x) p hGs hpair hAs a]; ring
  have hraise (i : SpatialIndex) :
      (∑ a : SpatialIndex, G i a * (∑ b : SpatialIndex, ∑ c : SpatialIndex,
        G b c * covariantTwo barGamma A x b c a)) = raisedDivTensor barGamma A x i := by
    simp only [raisedDivTensor, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    apply Finset.sum_congr rfl
    intro c _
    change G i a * (G b c * _) = G i a * G b c * _
    ring
  have hresult (i : SpatialIndex) : raisedDivTensor gamma K x i =
      (phi x ^ 10)⁻¹ * raisedDivTensor barGamma A x i -
        2 * (phi x ^ 11)⁻¹ * (∑ a : SpatialIndex, G i a * p a) *
          (∑ b : SpatialIndex, ∑ c : SpatialIndex, G b c * A x b c) := by
    calc
      _ = ∑ a : SpatialIndex, (phi x ^ 8)⁻¹ * G i a *
          (∑ b : SpatialIndex, ∑ c : SpatialIndex, G b c * covariantTwo gamma K x b c a) := by
        simp only [raisedDivTensor, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro a _
        apply Finset.sum_congr rfl
        intro b _
        apply Finset.sum_congr rfl
        intro c _
        simp only [hInv]
        field_simp [hphi0]
      _ = ∑ a : SpatialIndex,
          ((phi x ^ 10)⁻¹ * (G i a * (∑ b : SpatialIndex, ∑ c : SpatialIndex,
              G b c * covariantTwo barGamma A x b c a)) -
            2 * (phi x ^ 11)⁻¹ * (G i a * p a) *
              (∑ b : SpatialIndex, ∑ c : SpatialIndex, G b c * A x b c)) := by
        apply Finset.sum_congr rfl
        intro a _
        rw [hLow]
        field_simp [hphi0]
      _ = _ := by
        rw [Finset.sum_sub_distrib]
        rw [← Finset.mul_sum, hraise]
        congr 1
        rw [← Finset.sum_mul, ← Finset.mul_sum]
  refine ⟨hresult, ?_⟩
  intro htr i
  rw [hresult i]
  have htr' : (∑ b : SpatialIndex, ∑ c : SpatialIndex, G b c * A x b c) = 0 := htr
  rw [htr', mul_zero, sub_zero]

end ProjectiveTwistorEinsteinGerms.ActualConformalDivergence
