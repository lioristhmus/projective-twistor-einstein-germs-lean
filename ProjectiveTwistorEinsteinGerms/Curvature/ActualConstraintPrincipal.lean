module

public import ProjectiveTwistorEinsteinGerms.Curvature.GaussianCoordinateConnection
public import ProjectiveTwistorEinsteinGerms.Curvature.MultiParameterNativeJets

/-!
# The actual normal principal of the A.1 vector constraint

The test field is an ordinary quadratic polynomial in spatial y1, whose
Gaussian chart label is 1.  Gaussian time label 0 is different.  Both
covariant negative insertions, the original trace factor 2/3, the actual
lowering metric and the actual raised divergence are retained.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.ActualConstraintPrincipal

open FixedTangent PlaneWaves CoordinateFields CKConstraintNormal
open GaussianCoordinateResidual GaussianCoordinateConnection
open scoped BigOperators Topology
open Filter

abbrev SpatialVector := SpatialIndex → ℂ
abbrev VectorField := Point → SpatialVector

def spatialPartial (i : SpatialIndex) (f : Point → ℂ) (x : Point) : ℂ := chartPartial i.succ f x

abbrev connection3 (gamma : SpatialField) (x : Point) (i j k : SpatialIndex) : ℂ :=
  chartConnection gamma x i.succ j.succ k.succ

theorem analytic_partial {f : Point → ℂ} {x : Point}
    (hf : AnalyticAt ℂ f x) (i : SpatialIndex) : AnalyticAt ℂ (spatialPartial i f) x := by
  have h := MultiParameterNativeJets.analyticAt_coordinatePartial
    (P := ℂ) (F := fun u : ℂ × Point => f u.2) (u := (0, x))
      (hf.comp analyticAt_snd) (chartIndex i.succ)
  simpa only [MultiParameterNativeJets.coordinatePartial, spatialPartial, chartPartial] using!
    h.comp (f := fun y : Point => ((0 : ℂ), y)) (analyticAt_const.prod analyticAt_id)

private theorem line_derivative {f : Point → ℂ} {x : Point}
    (hf : AnalyticAt ℂ f x) (i : SpatialIndex) :
    HasDerivAt (fun t : ℂ => f (shift x (chartIndex i.succ) t)) (spatialPartial i f x) 0 := by
  have hf' : AnalyticAt ℂ f (shift x (chartIndex i.succ) 0) := by
    simpa only [shift_zero] using hf
  exact (hf'.comp (FiniteWaveGeometry.analyticAt_shift x (chartIndex i.succ))).differentiableAt.hasDerivAt

theorem partial_congr {f g : Point → ℂ} {x : Point} (h : f =ᶠ[𝓝 x] g)
    (i : SpatialIndex) : spatialPartial i f x = spatialPartial i g x := by
  have ht : Tendsto (shift x (chartIndex i.succ)) (𝓝 0) (𝓝 x) := by
    simpa only [shift_zero] using
      ((continuous_shift x (chartIndex i.succ)).continuousAt (x := (0 : ℂ))).tendsto
  have he : (fun t => f (shift x (chartIndex i.succ) t)) =ᶠ[𝓝 (0 : ℂ)]
      (fun t => g (shift x (chartIndex i.succ) t)) := ht.eventually h
  exact he.deriv_eq

theorem partial_add {f g : Point → ℂ} {x : Point}
    (hf : AnalyticAt ℂ f x) (hg : AnalyticAt ℂ g x) (i : SpatialIndex) :
    spatialPartial i (fun y => f y + g y) x = spatialPartial i f x + spatialPartial i g x :=
  ((line_derivative hf i).fun_add (line_derivative hg i)).deriv

private theorem partial_sub {f g : Point → ℂ} {x : Point}
    (hf : AnalyticAt ℂ f x) (hg : AnalyticAt ℂ g x) (i : SpatialIndex) :
    spatialPartial i (fun y => f y - g y) x = spatialPartial i f x - spatialPartial i g x :=
  ((line_derivative hf i).fun_sub (line_derivative hg i)).deriv

theorem partial_mul {f g : Point → ℂ} {x : Point}
    (hf : AnalyticAt ℂ f x) (hg : AnalyticAt ℂ g x) (i : SpatialIndex) :
    spatialPartial i (fun y => f y * g y) x = spatialPartial i f x * g x + f x * spatialPartial i g x := by
  simpa only [shift_zero] using! ((line_derivative hf i).fun_mul (line_derivative hg i)).deriv

theorem partial_sum {F : SpatialIndex → Point → ℂ} {x : Point}
    (hF : ∀ k, AnalyticAt ℂ (F k) x) (i : SpatialIndex) :
    spatialPartial i (fun y => ∑ k, F k y) x = ∑ k, spatialPartial i (F k) x :=
  (HasDerivAt.fun_sum (u := Finset.univ) (fun k _ => line_derivative (hF k) i)).deriv

private theorem partial_partial_sum {F : SpatialIndex → Point → ℂ} {x : Point}
    (hF : ∀ k, AnalyticAt ℂ (F k) x) (a b : SpatialIndex) :
    spatialPartial a (fun y => spatialPartial b (fun z => ∑ k, F k z) y) x =
      ∑ k, spatialPartial a (spatialPartial b (F k)) x := by
  have he : (fun y => spatialPartial b (fun z => ∑ k, F k z) y) =ᶠ[𝓝 x]
      (fun y => ∑ k, spatialPartial b (F k) y) :=
    (eventually_all.2 (fun k => (hF k).eventually_analyticAt)).mono
      (fun y hy => partial_sum hy b)
  rw [partial_congr he a, partial_sum (fun k => analytic_partial (hF k) b) a]

private theorem partial_partial_mul_zero {f g : Point → ℂ} {x : Point}
    (hf : AnalyticAt ℂ f x) (hg : AnalyticAt ℂ g x)
    (hg0 : g x = 0) (hgd : ∀ i, spatialPartial i g x = 0) (a b : SpatialIndex) :
    spatialPartial a (spatialPartial b (fun y => f y * g y)) x =
      f x * spatialPartial a (spatialPartial b g) x := by
  have he : spatialPartial b (fun y => f y * g y) =ᶠ[𝓝 x]
      (fun y => spatialPartial b f y * g y + f y * spatialPartial b g y) :=
    (hf.eventually_analyticAt.and hg.eventually_analyticAt).mono
      (fun y hy => partial_mul hy.1 hy.2 b)
  rw [partial_congr he a,
    partial_add ((analytic_partial hf b).fun_mul hg) (hf.fun_mul (analytic_partial hg b)) a,
    partial_mul (analytic_partial hf b) hg a, partial_mul hf (analytic_partial hg b) a]
  simp only [hg0, hgd, mul_zero, zero_add, add_zero]

def lowerField (gamma : SpatialField) (X : VectorField) (x : Point) (j : SpatialIndex) : ℂ :=
  ∑ k, gamma x j k * X x k

def covariantLower (gamma : SpatialField) (Z : VectorField) (x : Point) (i j : SpatialIndex) : ℂ :=
  spatialPartial i (fun y => Z y j) x - ∑ k, connection3 gamma x i j k * Z x k

def divergenceUpper (gamma : SpatialField) (X : VectorField) (x : Point) : ℂ :=
  ∑ i, (spatialPartial i (fun y => X y i) x + ∑ k, connection3 gamma x i k i * X x k)

def conformalKilling (gamma : SpatialField) (X : VectorField) (x : Point)
    (i j : SpatialIndex) : ℂ :=
  covariantLower gamma (lowerField gamma X) x i j +
    covariantLower gamma (lowerField gamma X) x j i -
      (2 / 3 : ℂ) * gamma x i j * divergenceUpper gamma X x

def covariantTwo (gamma : SpatialField) (T : Point → SpatialMatrix) (x : Point)
    (b c a : SpatialIndex) : ℂ :=
  spatialPartial b (fun y => T y c a) x -
    ∑ k, connection3 gamma x b c k * T x k a -
      ∑ k, connection3 gamma x b a k * T x c k

def raisedDivL (gamma : SpatialField) (X : VectorField) (x : Point) : SpatialVector := fun i =>
  ∑ a, ∑ b, ∑ c, (gamma x)⁻¹ i a * (gamma x)⁻¹ b c *
    covariantTwo gamma (conformalKilling gamma X) x b c a

def normalCoordinate : Index := chartIndex (0 : SpatialIndex).succ
def normalDisplacement (x y : Point) : ℂ := y normalCoordinate - x normalCoordinate
def normalQuadratic (x : Point) (v : SpatialVector) : VectorField := fun y k =>
  (1 / 2 : ℂ) * normalDisplacement x y ^ 2 * v k

theorem analyticAt_normalDisplacement (x y : Point) : AnalyticAt ℂ (normalDisplacement x) y :=
  ((ContinuousLinearMap.proj normalCoordinate : Point →L[ℂ] ℂ).analyticAt y).fun_sub analyticAt_const

theorem analyticAt_normalQuadratic (x : Point) (v : SpatialVector) (y : Point) (k : SpatialIndex) :
    AnalyticAt ℂ (fun z => normalQuadratic x v z k) y :=
  (analyticAt_const.fun_mul ((analyticAt_normalDisplacement x y).pow 2)).fun_mul analyticAt_const

theorem normalDisplacement_shift (x y : Point) (i : SpatialIndex) (t : ℂ) :
    normalDisplacement x (shift y (chartIndex i.succ) t) =
      normalDisplacement x y + (if i = 0 then t else 0) := by
  unfold normalDisplacement shift normalCoordinate
  by_cases hi : i = 0
  · subst i
    simp
    ring
  · have hc : chartIndex (0 : SpatialIndex).succ ≠ chartIndex i.succ := by
      intro h
      exact hi ((Fin.succ_inj.mp (chartIndex.injective h)).symm)
    change (y (chartIndex (0 : SpatialIndex).succ) +
      (if chartIndex (0 : SpatialIndex).succ = chartIndex i.succ then t else 0)) -
        x (chartIndex (0 : SpatialIndex).succ) =
          y (chartIndex (0 : SpatialIndex).succ) - x (chartIndex (0 : SpatialIndex).succ) +
            (if i = 0 then t else 0)
    simp only [hc, hi, ite_false, add_zero]

theorem normalQuadratic_zero (x : Point) (v : SpatialVector) (k : SpatialIndex) :
    normalQuadratic x v x k = 0 := by simp [normalQuadratic, normalDisplacement]

theorem normalQuadratic_first (x y : Point) (v : SpatialVector) (i k : SpatialIndex) :
    spatialPartial i (fun z => normalQuadratic x v z k) y =
      normalDisplacement x y * (if i = 0 then 1 else 0) * v k := by
  unfold spatialPartial chartPartial coordPartial
  simp only [normalQuadratic, normalDisplacement_shift]
  by_cases hi : i = 0
  · simp only [hi, ite_true]
    have hadd := (hasDerivAt_id (0 : ℂ)).const_add (normalDisplacement x y)
    have h := ((hadd.fun_mul hadd).const_mul (1 / 2 : ℂ)).mul_const (v k)
    convert h.deriv using 1 <;> simp [pow_two]; ring_nf; simp
  · simp [hi]

theorem normalQuadratic_first_zero (x : Point) (v : SpatialVector) (i k : SpatialIndex) :
    spatialPartial i (fun y => normalQuadratic x v y k) x = 0 := by
  rw [normalQuadratic_first]
  simp [normalDisplacement]

theorem normalQuadratic_second (x y : Point) (v : SpatialVector) (a b k : SpatialIndex) :
    spatialPartial a (fun z => spatialPartial b (fun w => normalQuadratic x v w k) z) y =
      (if a = 0 then 1 else 0) * (if b = 0 then 1 else 0) * v k := by
  simp_rw [normalQuadratic_first]
  unfold spatialPartial chartPartial coordPartial
  simp only [normalDisplacement_shift]
  by_cases ha : a = 0
  · simp only [ha, ite_true]
    simpa only [one_mul, id_eq] using!
      ((((hasDerivAt_id (0 : ℂ)).const_add (normalDisplacement x y)).mul_const
        (if b = 0 then 1 else 0)).mul_const (v k)).deriv
  · simp [ha]

theorem analytic_connection3 (gamma : SpatialField) {x : Point}
    (hgamma : ∀ i j, AnalyticAt ℂ (fun y => gamma y i j) x) (hdet : (gamma x).det ≠ 0)
    (i j k : SpatialIndex) : AnalyticAt ℂ (fun y => connection3 gamma y i j k) x := by
  simp_rw [connection3, chartConnection_spatial_spatial_spatial]
  apply Finset.analyticAt_fun_sum
  intro l _
  apply (AnalyticMatrixInverse.analyticAt_inverse_component gamma hgamma hdet k l).fun_mul
  exact (((analytic_partial (hgamma j l) i).fun_add (analytic_partial (hgamma i l) j)).fun_sub
    (analytic_partial (hgamma i j) l)).div_const

private theorem analytic_lower (gamma : SpatialField) (X : VectorField) {x : Point}
    (hgamma : ∀ i j, AnalyticAt ℂ (fun y => gamma y i j) x)
    (hX : ∀ k, AnalyticAt ℂ (fun y => X y k) x) (j : SpatialIndex) :
    AnalyticAt ℂ (fun y => lowerField gamma X y j) x := by
  unfold lowerField
  apply Finset.analyticAt_fun_sum
  intro k _
  exact (hgamma j k).fun_mul (hX k)

theorem lower_normalQuadratic_zero (gamma : SpatialField) (x : Point) (v : SpatialVector)
    (j : SpatialIndex) : lowerField gamma (normalQuadratic x v) x j = 0 := by
  simp [lowerField, normalQuadratic_zero]

theorem lower_normalQuadratic_first_zero (gamma : SpatialField) (x : Point) (v : SpatialVector)
    (hgamma : ∀ i j, AnalyticAt ℂ (fun y => gamma y i j) x) (a j : SpatialIndex) :
    spatialPartial a (fun y => lowerField gamma (normalQuadratic x v) y j) x = 0 := by
  unfold lowerField
  rw [partial_sum (fun k => (hgamma j k).fun_mul (analyticAt_normalQuadratic x v x k)) a]
  apply Finset.sum_eq_zero
  intro k _
  rw [partial_mul (hgamma j k) (analyticAt_normalQuadratic x v x k) a,
    normalQuadratic_zero, normalQuadratic_first_zero]
  ring

theorem lower_normalQuadratic_second (gamma : SpatialField) (x : Point) (v : SpatialVector)
    (hgamma : ∀ i j, AnalyticAt ℂ (fun y => gamma y i j) x) (a b j : SpatialIndex) :
    spatialPartial a (fun y => spatialPartial b
      (fun z => lowerField gamma (normalQuadratic x v) z j) y) x =
      (if a = 0 then 1 else 0) * (if b = 0 then 1 else 0) *
        ∑ k, gamma x j k * v k := by
  unfold lowerField
  rw [partial_partial_sum (fun k => (hgamma j k).fun_mul (analyticAt_normalQuadratic x v x k))]
  calc
    _ = ∑ k, gamma x j k * ((if a = 0 then 1 else 0) * (if b = 0 then 1 else 0) * v k) := by
      apply Finset.sum_congr rfl
      intro k _
      rw [partial_partial_mul_zero (hgamma j k) (analyticAt_normalQuadratic x v x k)
        (normalQuadratic_zero x v k) (fun i => normalQuadratic_first_zero x v i k),
        normalQuadratic_second]
    _ = _ := by
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      ring

private theorem analytic_covariantLower (gamma : SpatialField) (Z : VectorField) {x : Point}
    (hgamma : ∀ i j, AnalyticAt ℂ (fun y => gamma y i j) x) (hdet : (gamma x).det ≠ 0)
    (hZ : ∀ k, AnalyticAt ℂ (fun y => Z y k) x) (i j : SpatialIndex) :
    AnalyticAt ℂ (fun y => covariantLower gamma Z y i j) x := by
  apply (analytic_partial (hZ j) i).fun_sub
  apply Finset.analyticAt_fun_sum
  intro k _
  exact (analytic_connection3 gamma hgamma hdet i j k).fun_mul (hZ k)

private theorem analytic_divergence (gamma : SpatialField) (X : VectorField) {x : Point}
    (hgamma : ∀ i j, AnalyticAt ℂ (fun y => gamma y i j) x) (hdet : (gamma x).det ≠ 0)
    (hX : ∀ k, AnalyticAt ℂ (fun y => X y k) x) :
    AnalyticAt ℂ (divergenceUpper gamma X) x := by
  unfold divergenceUpper
  apply Finset.analyticAt_fun_sum
  intro i _
  apply (analytic_partial (hX i) i).fun_add
  apply Finset.analyticAt_fun_sum
  intro k _
  exact (analytic_connection3 gamma hgamma hdet i k i).fun_mul (hX k)

theorem covariant_normalQuadratic_zero (gamma : SpatialField) (x : Point) (v : SpatialVector)
    (hgamma : ∀ i j, AnalyticAt ℂ (fun y => gamma y i j) x) (i j : SpatialIndex) :
    covariantLower gamma (lowerField gamma (normalQuadratic x v)) x i j = 0 := by
  unfold covariantLower
  rw [lower_normalQuadratic_first_zero gamma x v hgamma]
  simp [lower_normalQuadratic_zero]

private theorem connection_times_zero_jet (gamma : SpatialField) (Z : VectorField) (x : Point)
    (hgamma : ∀ i j, AnalyticAt ℂ (fun y => gamma y i j) x) (hdet : (gamma x).det ≠ 0)
    (hZ : ∀ k, AnalyticAt ℂ (fun y => Z y k) x)
    (hz : ∀ k, Z x k = 0) (hd : ∀ a k, spatialPartial a (fun y => Z y k) x = 0)
    (a i j : SpatialIndex) :
    spatialPartial a (fun y => ∑ k, connection3 gamma y i j k * Z y k) x = 0 := by
  rw [partial_sum (fun k => (analytic_connection3 gamma hgamma hdet i j k).fun_mul (hZ k)) a]
  apply Finset.sum_eq_zero
  intro k _
  rw [partial_mul (analytic_connection3 gamma hgamma hdet i j k) (hZ k) a, hz, hd]
  ring

theorem covariant_normalQuadratic_partial (gamma : SpatialField) (x : Point) (v : SpatialVector)
    (hgamma : ∀ i j, AnalyticAt ℂ (fun y => gamma y i j) x) (hdet : (gamma x).det ≠ 0)
    (a i j : SpatialIndex) :
    spatialPartial a (fun y => covariantLower gamma (lowerField gamma (normalQuadratic x v)) y i j) x =
      (if a = 0 then 1 else 0) * (if i = 0 then 1 else 0) * ∑ k, gamma x j k * v k := by
  have hZ := analytic_lower gamma (normalQuadratic x v) hgamma (analyticAt_normalQuadratic x v x)
  have hsum : AnalyticAt ℂ (fun y => ∑ k, connection3 gamma y i j k *
      lowerField gamma (normalQuadratic x v) y k) x :=
    Finset.analyticAt_fun_sum Finset.univ (fun k _ =>
      (analytic_connection3 gamma hgamma hdet i j k).fun_mul (hZ k))
  unfold covariantLower
  rw [partial_sub (analytic_partial (hZ j) i) hsum a,
    connection_times_zero_jet gamma (lowerField gamma (normalQuadratic x v)) x hgamma hdet hZ
      (lower_normalQuadratic_zero gamma x v) (lower_normalQuadratic_first_zero gamma x v hgamma),
    sub_zero, lower_normalQuadratic_second gamma x v hgamma]

theorem divergence_normalQuadratic_zero (gamma : SpatialField) (x : Point) (v : SpatialVector) :
    divergenceUpper gamma (normalQuadratic x v) x = 0 := by
  simp [divergenceUpper, normalQuadratic_first_zero, normalQuadratic_zero]

theorem divergence_normalQuadratic_partial (gamma : SpatialField) (x : Point) (v : SpatialVector)
    (hgamma : ∀ i j, AnalyticAt ℂ (fun y => gamma y i j) x) (hdet : (gamma x).det ≠ 0)
    (a : SpatialIndex) :
    spatialPartial a (divergenceUpper gamma (normalQuadratic x v)) x =
      (if a = 0 then 1 else 0) * v 0 := by
  have hX := analyticAt_normalQuadratic x v x
  have hsum (i : SpatialIndex) : AnalyticAt ℂ
      (fun y => ∑ k, connection3 gamma y i k i * normalQuadratic x v y k) x :=
    Finset.analyticAt_fun_sum Finset.univ
      (fun k _ => (analytic_connection3 gamma hgamma hdet i k i).fun_mul (hX k))
  unfold divergenceUpper
  rw [partial_sum (fun i => (analytic_partial (hX i) i).fun_add (hsum i)) a]
  have hz (i : SpatialIndex) :
      spatialPartial a (fun y => ∑ k, connection3 gamma y i k i * normalQuadratic x v y k) x = 0 := by
    rw [partial_sum (fun k => (analytic_connection3 gamma hgamma hdet i k i).fun_mul (hX k)) a]
    apply Finset.sum_eq_zero
    intro k _
    rw [partial_mul (analytic_connection3 gamma hgamma hdet i k i) (hX k) a,
      normalQuadratic_zero, normalQuadratic_first_zero]
    ring
  calc
    _ = ∑ i : SpatialIndex, (if a = 0 then 1 else 0) * (if i = 0 then 1 else 0) * v i := by
      apply Finset.sum_congr rfl
      intro i _
      rw [partial_add (analytic_partial (hX i) i) (hsum i) a, hz, add_zero,
        normalQuadratic_second]
    _ = _ := by
      by_cases ha : a = 0 <;> simp [ha, mul_ite, ite_mul]

theorem conformal_normalQuadratic_zero (gamma : SpatialField) (x : Point) (v : SpatialVector)
    (hgamma : ∀ i j, AnalyticAt ℂ (fun y => gamma y i j) x) (i j : SpatialIndex) :
    conformalKilling gamma (normalQuadratic x v) x i j = 0 := by
  simp [conformalKilling, covariant_normalQuadratic_zero gamma x v hgamma,
    divergence_normalQuadratic_zero]

theorem conformal_normalQuadratic_partial (gamma : SpatialField) (x : Point) (v : SpatialVector)
    (hgamma : ∀ i j, AnalyticAt ℂ (fun y => gamma y i j) x) (hdet : (gamma x).det ≠ 0)
    (a i j : SpatialIndex) :
    spatialPartial a (fun y => conformalKilling gamma (normalQuadratic x v) y i j) x =
      (if a = 0 then 1 else 0) * (if i = 0 then 1 else 0) * (∑ k, gamma x j k * v k) +
      (if a = 0 then 1 else 0) * (if j = 0 then 1 else 0) * (∑ k, gamma x i k * v k) -
      (2 / 3 : ℂ) * gamma x i j * ((if a = 0 then 1 else 0) * v 0) := by
  have hX := analyticAt_normalQuadratic x v x
  have hZ := analytic_lower gamma (normalQuadratic x v) hgamma hX
  have hD := analytic_divergence gamma (normalQuadratic x v) hgamma hdet hX
  have hA := analytic_covariantLower gamma (lowerField gamma (normalQuadratic x v)) hgamma hdet hZ
  unfold conformalKilling
  rw [partial_sub ((hA i j).fun_add (hA j i))
    ((analyticAt_const.fun_mul (hgamma i j)).fun_mul hD) a,
    partial_add (hA i j) (hA j i) a,
    covariant_normalQuadratic_partial gamma x v hgamma hdet,
    covariant_normalQuadratic_partial gamma x v hgamma hdet,
    partial_mul (analyticAt_const.fun_mul (hgamma i j)) hD a,
    divergence_normalQuadratic_zero, divergence_normalQuadratic_partial gamma x v hgamma hdet]
  ring

theorem covariantTwo_normalQuadratic (gamma : SpatialField) (x : Point) (v : SpatialVector)
    (hgamma : ∀ i j, AnalyticAt ℂ (fun y => gamma y i j) x) (hdet : (gamma x).det ≠ 0)
    (b c a : SpatialIndex) :
    covariantTwo gamma (conformalKilling gamma (normalQuadratic x v)) x b c a =
      (if b = 0 then 1 else 0) * (if c = 0 then 1 else 0) * (∑ k, gamma x a k * v k) +
      (if b = 0 then 1 else 0) * (if a = 0 then 1 else 0) * (∑ k, gamma x c k * v k) -
      (2 / 3 : ℂ) * gamma x c a * ((if b = 0 then 1 else 0) * v 0) := by
  unfold covariantTwo
  simp only [conformal_normalQuadratic_zero gamma x v hgamma, mul_zero,
    Finset.sum_const_zero, sub_zero]
  exact conformal_normalQuadratic_partial gamma x v hgamma hdet b c a

theorem vectorNormal_mulVec (G : SpatialMatrix) (v : SpatialVector) (i : SpatialIndex) :
    (vectorNormal G).mulVec v i = G 0 0 * v i + (1 / 3 : ℂ) * G i 0 * v 0 := by
  fin_cases i <;>
    norm_num [vectorNormal, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> ring

private theorem normal_contraction (M G : SpatialMatrix) (v : SpatialVector)
    (hi : G * M = 1) (i : SpatialIndex) :
    (∑ a, ∑ b, ∑ c, G i a * G b c *
      ((if b = 0 then 1 else 0) * (if c = 0 then 1 else 0) * (∑ k, M a k * v k) +
       (if b = 0 then 1 else 0) * (if a = 0 then 1 else 0) * (∑ k, M c k * v k) -
       (2 / 3 : ℂ) * M c a * ((if b = 0 then 1 else 0) * v 0))) =
      G 0 0 * v i + (1 / 3 : ℂ) * G i 0 * v 0 := by
  let d : SpatialIndex → ℂ := fun a => if a = 0 then 1 else 0
  let low : SpatialVector := fun a => ∑ k, M a k * v k
  let F : SpatialMatrix := fun c a => d c * low a + d a * low c - (2 / 3 : ℂ) * M c a * v 0
  have hpair (p : SpatialIndex) : (∑ a, G p a * low a) = v p := by
    change (G.mulVec (M.mulVec v)) p = v p
    rw [Matrix.mulVec_mulVec, hi, Matrix.one_mulVec]
  have hprod (p q : SpatialIndex) : (∑ k, G p k * M k q) = if p = q then 1 else 0 := by
    simpa only [Matrix.mul_apply, Matrix.one_apply] using congrArg (fun A : SpatialMatrix => A p q) hi
  have hbc (a : SpatialIndex) :
      (∑ b, ∑ c, G i a * G b c * (d b * F c a)) = ∑ c, G i a * G 0 c * F c a := by
    calc
      _ = ∑ b : SpatialIndex, if b = 0 then (∑ c, G i a * G 0 c * F c a) else 0 := by
        apply Finset.sum_congr rfl
        intro b _
        by_cases hb : b = 0
        · subst b
          simp [d]
        · simp [d, hb]
      _ = _ := by simp
  have h1 : (∑ a, ∑ c, G i a * G 0 c * (d c * low a)) = G 0 0 * v i := by
    calc
      _ = G 0 0 * (∑ a, G i a * low a) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro a _
        simp [d, mul_ite, ite_mul]
        ring
      _ = _ := by rw [hpair]
  have h2 : (∑ a, ∑ c, G i a * G 0 c * (d a * low c)) = G i 0 * v 0 := by
    calc
      _ = G i 0 * (∑ c, G 0 c * low c) := by
        rw [Finset.sum_comm, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro c _
        simp [d, mul_ite, ite_mul]
        ring
      _ = _ := by rw [hpair]
  have h3 : (∑ a, ∑ c, G i a * G 0 c * ((2 / 3 : ℂ) * M c a * v 0)) =
      (2 / 3 : ℂ) * G i 0 * v 0 := by
    calc
      _ = (2 / 3 : ℂ) * v 0 * (∑ a, G i a * (∑ c, G 0 c * M c a)) := by
        simp only [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro a _
        apply Finset.sum_congr rfl
        intro c _
        ring
      _ = _ := by
        simp_rw [hprod]
        simp [mul_ite]
        ring
  calc
    _ = ∑ a, ∑ b, ∑ c, G i a * G b c * (d b * F c a) := by
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro b _
      apply Finset.sum_congr rfl
      intro c _
      dsimp [F, d, low]
      ring
    _ = ∑ a, ∑ c, G i a * G 0 c * F c a := by
      apply Finset.sum_congr rfl
      intro a _
      exact hbc a
    _ = (∑ a, ∑ c, G i a * G 0 c * (d c * low a)) +
        (∑ a, ∑ c, G i a * G 0 c * (d a * low c)) -
        (∑ a, ∑ c, G i a * G 0 c * ((2 / 3 : ℂ) * M c a * v 0)) := by
      dsimp [F]
      simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    _ = _ := by rw [h1, h2, h3]; ring

theorem actual_vector_constraint_normal (gamma : SpatialField) (x : Point) (v : SpatialVector)
    (hgamma : ∀ i j, AnalyticAt ℂ (fun y => gamma y i j) x) (hdet : (gamma x).det ≠ 0)
    (_hsym : ∀ y i j, gamma y i j = gamma y j i) :
    raisedDivL gamma (normalQuadratic x v) x = (vectorNormal ((gamma x)⁻¹)).mulVec v := by
  funext i
  unfold raisedDivL
  simp_rw [covariantTwo_normalQuadratic gamma x v hgamma hdet]
  rw [normal_contraction (gamma x) ((gamma x)⁻¹) v
    (Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet)) i]
  exact (vectorNormal_mulVec ((gamma x)⁻¹) v i).symm

end ProjectiveTwistorEinsteinGerms.ActualConstraintPrincipal
