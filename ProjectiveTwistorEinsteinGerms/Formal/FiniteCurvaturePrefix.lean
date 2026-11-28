module

public import ProjectiveTwistorEinsteinGerms.Formal.FiniteMetricPrefix
public import ProjectiveTwistorEinsteinGerms.Formal.FiniteCurvatureComparison

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.FormalFiniteCurvaturePrefix

open FixedTangent Spinor FormalNormalMetric FormalMetricCurvature
open FormalOrderedTensorSlots FormalOrderedCovariantJets
open FormalOriginalCompletedCurvature FormalPrescribedMetric
open FormalFiniteMetricPrefix FormalFiniteCurvatureComparison
open scoped BigOperators

variable {R : Type*} [CommRing R] [Algebra ℂ R]

theorem christoffelLower_agree (g h : Metric R) (N : ℕ)
    (hgh : MetricAgree (N + 1) g h) (i j k : Index) :
    CoeffAgree N (christoffelLower g i j k) (christoffelLower h i j k) := by
  unfold christoffelLower
  exact agree_mul (agree_refl N half)
    (agree_sub (agree_add (agree_pderiv (hgh i k) j) (agree_pderiv (hgh i j) k))
      (agree_pderiv (hgh j k) i))

theorem christoffel_agree (g h : Metric R)
    (hg : (MvPowerSeries.constantCoeff : Series R →+* R).mapMatrix g = metricOver R)
    (hh : (MvPowerSeries.constantCoeff : Series R →+* R).mapMatrix h = metricOver R)
    (N : ℕ) (hgh : MetricAgree (N + 1) g h) (i j k : Index) :
    CoeffAgree N (christoffel g i j k) (christoffel h i j k) := by
  unfold christoffel
  apply agree_sum
  intro a
  exact agree_mul (inverse_agree g h hg hh N (metric_agree_mono hgh (by omega)) i a)
    (christoffelLower_agree g h N hgh a j k)

/-- Actual positive-sign LC curvature uses two additional metric degrees. -/
theorem curvature_agree (g h : Metric R)
    (hg : (MvPowerSeries.constantCoeff : Series R →+* R).mapMatrix g = metricOver R)
    (hh : (MvPowerSeries.constantCoeff : Series R →+* R).mapMatrix h = metricOver R)
    (N : ℕ) (hgh : MetricAgree (N + 2) g h) (a b c e : Index) :
    CoeffAgree N (curvature g a b c e) (curvature h a b c e) := by
  have hc := christoffel_agree g h hg hh (N + 1)
    (metric_agree_mono hgh (by omega))
  unfold curvature
  apply agree_add (agree_sub (agree_pderiv (hc e b c) a) (agree_pderiv (hc e a c) b))
  apply agree_sum
  intro m
  exact agree_sub
    (agree_mul (agree_mono (hc e a m) (by omega)) (agree_mono (hc m b c) (by omega)))
    (agree_mul (agree_mono (hc e b m) (by omega)) (agree_mono (hc m a c) (by omega)))

theorem fullCurvature_agree (g h : Metric R)
    (hg : (MvPowerSeries.constantCoeff : Series R →+* R).mapMatrix g = metricOver R)
    (hh : (MvPowerSeries.constantCoeff : Series R →+* R).mapMatrix h = metricOver R)
    (N : ℕ) (hgh : MetricAgree (N + 2) g h) (v : Slots 0 → Index) :
    CoeffAgree N (fullCurvature g v) (fullCurvature h v) := by
  unfold fullCurvature
  apply agree_sum
  intro e
  exact agree_mul (metric_agree_mono hgh (by omega) (v (Sum.inr 3)) e)
    (curvature_agree g h hg hh N hgh
      (v (Sum.inr 0)) (v (Sum.inr 1)) (v (Sum.inr 2)) e)

/-- The original ordered step differentiates once and corrects EVERY old slot. -/
theorem ordered_step_agree (g h : Metric R)
    (hg : (MvPowerSeries.constantCoeff : Series R →+* R).mapMatrix g = metricOver R)
    (hh : (MvPowerSeries.constantCoeff : Series R →+* R).mapMatrix h = metricOver R)
    (r N : ℕ) (hgh : MetricAgree (N + 1) g h)
    (F G : FormalOrderedCovariantJets.Tensor R r)
    (hFG : ∀ v, CoeffAgree (N + 1) (F v) (G v)) (v : Slots (r + 1) → Index) :
    CoeffAgree N (step g F v) (step h G v) := by
  rw [step_apply,step_apply]
  apply agree_sub (agree_pderiv (hFG (tail v)) (v (Sum.inl 0)))
  apply agree_sum
  intro s
  apply agree_sum
  intro m
  exact agree_mul (christoffel_agree g h hg hh N hgh m (v (Sum.inl 0)) (tail v s))
    (agree_mono (hFG (Function.update (tail v) s m)) (by omega))

/-- No truncated subtraction: actual r-fold ordered curvature jets need N+r+2. -/
theorem curvatureJet_agree (g h : Metric R)
    (hg : (MvPowerSeries.constantCoeff : Series R →+* R).mapMatrix g = metricOver R)
    (hh : (MvPowerSeries.constantCoeff : Series R →+* R).mapMatrix h = metricOver R)
    (N r : ℕ) (hgh : MetricAgree (N + r + 2) g h) :
    ∀ v, CoeffAgree N (curvatureJet g r v) (curvatureJet h r v) := by
  induction r generalizing N with
  | zero =>
      exact fullCurvature_agree g h hg hh N (metric_agree_mono hgh (by omega))
  | succ r ih =>
      intro v
      rw [curvatureJet_succ,curvatureJet_succ]
      exact ordered_step_agree g h hg hh r N (metric_agree_mono hgh (by omega))
        (curvatureJet g r) (curvatureJet h r)
        (ih (N + 1) (metric_agree_mono hgh (by omega))) v

theorem curvatureJet_origin_agree (g h : Metric R)
    (hg : (MvPowerSeries.constantCoeff : Series R →+* R).mapMatrix g = metricOver R)
    (hh : (MvPowerSeries.constantCoeff : Series R →+* R).mapMatrix h = metricOver R)
    (r : ℕ) (hgh : MetricAgree (r + 2) g h) (v : Slots r → Index) :
    MvPowerSeries.constantCoeff (curvatureJet g r v) =
      MvPowerSeries.constantCoeff (curvatureJet h r v) := by
  have he := curvatureJet_agree g h hg hh 0 r
    (metric_agree_mono hgh (by omega)) v (0 : Index →₀ ℕ) (by simp)
  simpa only [MvPowerSeries.coeff_zero_eq_constantCoeff_apply] using he

theorem normal_residual_agree (g h : Metric R)
    (hg : (MvPowerSeries.constantCoeff : Series R →+* R).mapMatrix g = metricOver R)
    (hh : (MvPowerSeries.constantCoeff : Series R →+* R).mapMatrix h = metricOver R)
    (N : ℕ) (hgh : MetricAgree (N + 1) g h) (i : Index) :
    CoeffAgree N (quadraticContract (christoffel g i))
      (quadraticContract (christoffel h i)) := by
  unfold quadraticContract
  apply agree_sum
  intro j
  apply agree_sum
  intro k
  exact agree_mul
    (agree_mul (christoffel_agree g h hg hh N hgh i j k) (agree_refl N (MvPowerSeries.X j)))
    (agree_refl N (MvPowerSeries.X k))

/-- The already constructed candidate, compared using only a sufficiently long FINITE witness. -/
theorem candidate_curvatureJet_coefficient_eq_finite_realization
    (g : Metric R) (hg : IsMarkedMetric g) (hGeo : GeodesicNormal g)
    (U : FreeLists R) (Λ : R) (N r : ℕ)
    (hC : ∀ q ≤ N + r + 2, ∀ v : Slots q → Index,
      MvPowerSeries.constantCoeff (curvatureJet g q v) = completedC U Λ q v)
    (d : Index →₀ ℕ) (hd : d.degree ≤ N) (v : Slots r → Index) :
    MvPowerSeries.coeff d (curvatureJet (candidateMetric U Λ) r v) =
      MvPowerSeries.coeff d (curvatureJet g r v) := by
  apply curvatureJet_agree (candidateMetric U Λ) g (candidate_isMarkedMetric U Λ).2 hg.2 N r
    (fun i j e he => candidate_coefficient_eq_finite_realization g hg hGeo U Λ
      (N + r + 2) hC e he i j) v d hd

theorem candidate_curvatureJet_origin_eq_finite_realization
    (g : Metric R) (hg : IsMarkedMetric g) (hGeo : GeodesicNormal g)
    (U : FreeLists R) (Λ : R) (r : ℕ)
    (hC : ∀ q ≤ r + 2, ∀ v : Slots q → Index,
      MvPowerSeries.constantCoeff (curvatureJet g q v) = completedC U Λ q v)
    (v : Slots r → Index) :
    MvPowerSeries.constantCoeff (curvatureJet (candidateMetric U Λ) r v) = completedC U Λ r v := by
  have he := candidate_curvatureJet_coefficient_eq_finite_realization g hg hGeo U Λ 0 r
    (fun q hq => hC q (by omega)) (0 : Index →₀ ℕ) (by simp) v
  rw [MvPowerSeries.coeff_zero_eq_constantCoeff_apply,
    MvPowerSeries.coeff_zero_eq_constantCoeff_apply] at he
  exact he.trans (hC r (by omega) v)

/-- Conditional finite-witness normal residual vanishing; no candidate normality premise. -/
theorem candidate_normal_coefficient_eq_zero_of_finite_realization
    (g : Metric R) (hg : IsMarkedMetric g) (hGeo : GeodesicNormal g)
    (U : FreeLists R) (Λ : R) (N : ℕ)
    (hC : ∀ q ≤ N + 1, ∀ v : Slots q → Index,
      MvPowerSeries.constantCoeff (curvatureJet g q v) = completedC U Λ q v)
    (d : Index →₀ ℕ) (hd : d.degree ≤ N) (i : Index) :
    MvPowerSeries.coeff d (quadraticContract (christoffel (candidateMetric U Λ) i)) = 0 := by
  have he := normal_residual_agree (candidateMetric U Λ) g
    (candidate_isMarkedMetric U Λ).2 hg.2 N
    (fun a b e he => candidate_coefficient_eq_finite_realization g hg hGeo U Λ
      (N + 1) hC e he a b) i d hd
  rw [hGeo i,map_zero] at he
  exact he

end ProjectiveTwistorEinsteinGerms.FormalFiniteCurvaturePrefix
