module

public import ProjectiveTwistorEinsteinGerms.Analysis.ActualCoordinateCalculus
public import ProjectiveTwistorEinsteinGerms.Curvature.ActualCovariantMetricJets

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.ActualLCTransformation

open FixedTangent PlaneWaves CoordinateFields ActualNonlinearMetricPullback
open ActualCoordinateCalculus ActualMetricCovariantSlotCommutator Filter
open scoped BigOperators Topology

def jacobianFirst (χ : Point → Point) (x : Point) (a : Index) : Matrix Index Index ℂ :=
  fun p b => coordPartial a (fun y => jacobian χ y p b) x

def pulledConnection (χ : Point → Point) (g : MetricField) (x : Point) (a : Index) :
    Matrix Index Index ℂ := fun p r =>
  ∑ q : Index, connection g (ordinaryMetricInverse g) (χ x) q r p * jacobian χ x q a

def metricChain (χ : Point → Point) (g : MetricField) (x : Point) (a : Index) :
    Matrix Index Index ℂ := fun p q =>
  ∑ s : Index, coordPartial s (fun y => g y p q) (χ x) * jacobian χ x s a

def pullbackFirst (χ : Point → Point) (g : MetricField) (x : Point) (a : Index) :
    Matrix Index Index ℂ := fun b c => coordPartial a (fun y => pullback χ g y b c) x

def connectionNumerator (χ : Point → Point) (g : MetricField) (x : Point) (a : Index) :
    Matrix Index Index ℂ := jacobianFirst χ x a + pulledConnection χ g x a * jacobian χ x

def transformedMatrix (χ : Point → Point) (g : MetricField) (x : Point) (a : Index) :
    Matrix Index Index ℂ := (jacobian χ x)⁻¹ * connectionNumerator χ g x a

def transformedConnection (χ : Point → Point) (g : MetricField) (x : Point)
    (a b m : Index) : ℂ := transformedMatrix χ g x a m b

theorem connectionNumerator_apply (χ : Point → Point) (g : MetricField) (x : Point)
    (a p b : Index) :
    connectionNumerator χ g x a p b = coordPartial a (fun y => jacobian χ y p b) x +
      ∑ r : Index, ∑ q : Index,
        connection g (ordinaryMetricInverse g) (χ x) q r p * jacobian χ x q a * jacobian χ x r b := by
  simp only [connectionNumerator, jacobianFirst, pulledConnection, Matrix.add_apply,
    Matrix.mul_apply, Finset.sum_mul]

theorem pullback_first_matrix (χ : Point → Point) (g : MetricField) (x : Point)
    (hχ : AnalyticAt ℂ χ x) (hg : ∀ p q, AnalyticAt ℂ (fun y => g y p q) (χ x))
    (a : Index) :
    pullbackFirst χ g x a =
      (jacobianFirst χ x a).transpose * g (χ x) * jacobian χ x +
        (jacobian χ x).transpose * metricChain χ g x a * jacobian χ x +
        (jacobian χ x).transpose * g (χ x) * jacobianFirst χ x a := by
  ext b c
  change coordPartial a (fun y => pullback χ g y b c) x = _
  rw [ActualCoordinateCalculus.pullback_first χ g x hχ hg a b c]
  simp only [jacobianFirst, metricChain, Matrix.add_apply, Matrix.mul_apply,
    Matrix.transpose_apply, Finset.sum_add_distrib, Finset.sum_mul]

theorem metricChain_compatible (χ : Point → Point) (g : MetricField) (x : Point)
    (hd : (g (χ x)).det ≠ 0)
    (hs : ∀ᶠ y in 𝓝 (χ x), ∀ p q, g y p q = g y q p) (a : Index) :
    metricChain χ g x a = (pulledConnection χ g x a).transpose * g (χ x) +
      g (χ x) * pulledConnection χ g x a := by
  ext p q
  let Γ := fun s b m => connection g (ordinaryMetricInverse g) (χ x) s b m
  let M := g (χ x)
  let J := jacobian χ x
  have hF (s : Index) : coordPartial s (fun y => g y p q) (χ x) =
      (∑ m : Index, Γ s p m * M m q) + ∑ m : Index, M p m * Γ s q m :=
    ActualMetricCompatibility.actual_metric_compatible g (χ x) hd hs s p q
  have h1 : (∑ s : Index, ∑ m : Index, Γ s p m * M m q * J s a) =
      ∑ m : Index, (∑ s : Index, Γ s p m * J s a) * M m q := by
    rw [Finset.sum_comm]
    simp only [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro m _
    apply Finset.sum_congr rfl
    intro s _
    ring
  have h2 : (∑ s : Index, ∑ m : Index, M p m * Γ s q m * J s a) =
      ∑ m : Index, M p m * (∑ s : Index, Γ s q m * J s a) := by
    rw [Finset.sum_comm]
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro m _
    apply Finset.sum_congr rfl
    intro s _
    ring
  change (∑ s : Index, coordPartial s (fun y => g y p q) (χ x) * J s a) =
    (∑ m : Index, (∑ s : Index, Γ s p m * J s a) * M m q) +
      ∑ m : Index, M p m * (∑ s : Index, Γ s q m * J s a)
  calc
    _ = (∑ s : Index, ∑ m : Index, Γ s p m * M m q * J s a) +
        ∑ s : Index, ∑ m : Index, M p m * Γ s q m * J s a := by
      simp only [hF, add_mul, Finset.sum_mul, Finset.sum_add_distrib]
    _ = _ := congrArg₂ HAdd.hAdd h1 h2

/-- Matrix compatibility uses only the actual right inverse and preserves product order. -/
theorem matrix_connection_compatible (J G A B D : Matrix Index Index ℂ)
    (hG : G.transpose = G) (hD : D = B.transpose * G + G * B) (hJ : J * J⁻¹ = 1) :
    (((J.transpose * G * J) * (J⁻¹ * (A + B * J))).transpose +
        (J.transpose * G * J) * (J⁻¹ * (A + B * J))) =
      A.transpose * G * J + J.transpose * D * J + J.transpose * G * A := by
  have hc : (J.transpose * G * J) * (J⁻¹ * (A + B * J)) =
      J.transpose * G * (A + B * J) := by
    calc
      _ = (J.transpose * G) * (J * J⁻¹) * (A + B * J) := by
        simp only [Matrix.mul_assoc]
      _ = _ := by rw [hJ, Matrix.mul_one]
  simp only [hc]
  simp only [Matrix.transpose_mul, Matrix.transpose_add, Matrix.transpose_transpose,
    hG, hD, Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc]
  abel

theorem numerator_torsion_free (χ : Point → Point) (g : MetricField) (x : Point)
    (hχ : AnalyticAt ℂ χ x)
    (hs : ∀ᶠ y in 𝓝 (χ x), ∀ p q, g y p q = g y q p) (p a b : Index) :
    connectionNumerator χ g x a p b = connectionNumerator χ g x b p a := by
  rw [connectionNumerator_apply, connectionNumerator_apply,
    jacobian_partial_symmetry χ x hχ p a b]
  congr 1
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro r _
  apply Finset.sum_congr rfl
  intro q _
  rw [connection_torsion_free g (χ x) hs r q p]
  ring

theorem transformed_torsion_free (χ : Point → Point) (g : MetricField) (x : Point)
    (hχ : AnalyticAt ℂ χ x)
    (hs : ∀ᶠ y in 𝓝 (χ x), ∀ p q, g y p q = g y q p) (a b m : Index) :
    transformedConnection χ g x a b m = transformedConnection χ g x b a m := by
  change (∑ p : Index, (jacobian χ x)⁻¹ m p * connectionNumerator χ g x a p b) =
    ∑ p : Index, (jacobian χ x)⁻¹ m p * connectionNumerator χ g x b p a
  apply Finset.sum_congr rfl
  intro p _
  rw [numerator_torsion_free χ g x hχ hs p a b]

theorem pullback_det_factors (χ : Point → Point) (g : MetricField) (x : Point)
    (hd : (pullback χ g x).det ≠ 0) :
    (jacobian χ x).det ≠ 0 ∧ (g (χ x)).det ≠ 0 := by
  have hp : ((jacobian χ x).det * (g (χ x)).det) * (jacobian χ x).det ≠ 0 := by
    simpa only [pullback, Matrix.det_mul, Matrix.det_transpose] using hd
  exact ⟨(mul_ne_zero_iff.mp hp).2, (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hp).1).2⟩

theorem transformed_metric_compatible (χ : Point → Point) (g : MetricField) (x : Point)
    (hχ : AnalyticAt ℂ χ x) (hg : ∀ p q, AnalyticAt ℂ (fun y => g y p q) (χ x))
    (hs : ∀ᶠ y in 𝓝 (χ x), ∀ p q, g y p q = g y q p)
    (hd : (pullback χ g x).det ≠ 0) (a b c : Index) :
    (∑ m : Index, pullback χ g x c m * transformedConnection χ g x a b m) +
      (∑ m : Index, pullback χ g x b m * transformedConnection χ g x a c m) =
        metricFirst (pullback χ g) x a b c := by
  obtain ⟨hdJ, hdg⟩ := pullback_det_factors χ g x hd
  have hG : (g (χ x)).transpose = g (χ x) := by
    ext p q
    exact hs.self_of_nhds q p
  have hJ : jacobian χ x * (jacobian χ x)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdJ)
  have hm : (pullback χ g x * transformedMatrix χ g x a).transpose +
      pullback χ g x * transformedMatrix χ g x a = pullbackFirst χ g x a :=
    (matrix_connection_compatible (jacobian χ x) (g (χ x)) (jacobianFirst χ x a)
      (pulledConnection χ g x a) (metricChain χ g x a) hG
      (metricChain_compatible χ g x hdg hs a) hJ).trans
        (pullback_first_matrix χ g x hχ hg a).symm
  exact congrArg (fun M : Matrix Index Index ℂ => M b c) hm

/-- The candidate is identified with the SAME actual ordinary-inverse LC. -/
theorem transformedConnection_eq_actual (χ : Point → Point) (g : MetricField) (x : Point)
    (hχ : AnalyticAt ℂ χ x) (hg : ∀ p q, AnalyticAt ℂ (fun y => g y p q) (χ x))
    (hs : ∀ᶠ y in 𝓝 (χ x), ∀ p q, g y p q = g y q p)
    (hd : (pullback χ g x).det ≠ 0) (a b m : Index) :
    transformedConnection χ g x a b m =
      connection (pullback χ g) (fun y => (pullback χ g y)⁻¹) x a b m :=
  actual_connection_unique (pullback χ g) x hd (transformedConnection χ g x)
    (transformed_torsion_free χ g x hχ hs)
    (transformed_metric_compatible χ g x hχ hg hs hd) a b m

theorem connection_coordinate_law (χ : Point → Point) (g : MetricField) (x : Point)
    (hχ : AnalyticAt ℂ χ x) (hg : ∀ p q, AnalyticAt ℂ (fun y => g y p q) (χ x))
    (hs : ∀ᶠ y in 𝓝 (χ x), ∀ p q, g y p q = g y q p)
    (hd : (pullback χ g x).det ≠ 0) (a p b : Index) :
    (∑ m : Index, jacobian χ x p m *
      connection (pullback χ g) (fun y => (pullback χ g y)⁻¹) x a b m) =
      connectionNumerator χ g x a p b := by
  have hJ : jacobian χ x * (jacobian χ x)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (pullback_det_factors χ g x hd).1)
  have hp : jacobian χ x * transformedMatrix χ g x a = connectionNumerator χ g x a := by
    change jacobian χ x * ((jacobian χ x)⁻¹ * connectionNumerator χ g x a) = _
    rw [← Matrix.mul_assoc, hJ, Matrix.one_mul]
  have he := congrArg (fun M : Matrix Index Index ℂ => M p b) hp
  change (∑ m : Index, jacobian χ x p m * transformedConnection χ g x a b m) =
    connectionNumerator χ g x a p b at he
  calc
    _ = ∑ m : Index, jacobian χ x p m * transformedConnection χ g x a b m := by
      apply Finset.sum_congr rfl
      intro m _
      exact congrArg (fun z => jacobian χ x p m * z)
        (transformedConnection_eq_actual χ g x hχ hg hs hd a b m).symm
    _ = _ := he

/-- Actual nonlinear coordinate LC law, including the genuine Hessian term. -/
theorem LC_coordinate_formula (χ : Point → Point) (g : MetricField) (x : Point)
    (hχ : AnalyticAt ℂ χ x) (hg : ∀ p q, AnalyticAt ℂ (fun y => g y p q) (χ x))
    (hs : ∀ᶠ y in 𝓝 (χ x), ∀ p q, g y p q = g y q p)
    (hd : (pullback χ g x).det ≠ 0) (a p b : Index) :
    (∑ m : Index, jacobian χ x p m *
      connection (pullback χ g) (fun y => (pullback χ g y)⁻¹) x a b m) =
      coordPartial a (fun y => jacobian χ y p b) x +
        ∑ r : Index, ∑ q : Index,
          connection g (ordinaryMetricInverse g) (χ x) q r p * jacobian χ x q a * jacobian χ x r b :=
  (connection_coordinate_law χ g x hχ hg hs hd a p b).trans (connectionNumerator_apply χ g x a p b)

end ProjectiveTwistorEinsteinGerms.ActualLCTransformation
