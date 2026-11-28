module

public import ProjectiveTwistorEinsteinGerms.Formal.OrderedCovariantJets

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.FormalMetricNaturality

open FixedTangent FormalNormalMetric FormalMetricCurvature
open FormalOrderedTensorSlots FormalOrderedCovariantJets
open scoped BigOperators

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra ℂ R] [Algebra ℂ S]

abbrev mapSeries (φ : R →ₐ[ℂ] S) : Series R →+* Series S :=
  MvPowerSeries.map φ.toRingHom

abbrev mapMetric (φ : R →ₐ[ℂ] S) : Metric R →+* Metric S :=
  (mapSeries φ).mapMatrix

theorem mapMetric_apply (φ : R →ₐ[ℂ] S) (g : Metric R) (i j : Index) :
    mapMetric φ g i j = mapSeries φ (g i j) := rfl

theorem mapSeries_C (φ : R →ₐ[ℂ] S) (a : R) :
    mapSeries φ (MvPowerSeries.C a) = MvPowerSeries.C (φ a) :=
  MvPowerSeries.map_C φ.toRingHom a

theorem mapSeries_X (φ : R →ₐ[ℂ] S) (i : Index) :
    mapSeries φ (MvPowerSeries.X i) = MvPowerSeries.X i :=
  MvPowerSeries.map_X φ.toRingHom i

theorem mapMetric_initial (φ : R →ₐ[ℂ] S) (g : Metric R)
    (h0 : (MvPowerSeries.constantCoeff : Series R →+* R).mapMatrix g = metricOver R) :
    (MvPowerSeries.constantCoeff : Series S →+* S).mapMatrix (mapMetric φ g) = metricOver S := by
  funext i j
  change φ (MvPowerSeries.constantCoeff (g i j)) = metricOver S i j
  have he := congrArg (fun M : Matrix Index Index R => M i j) h0
  change MvPowerSeries.constantCoeff (g i j) = metricOver R i j at he
  rw [he]
  change φ (algebraMap ℂ R (metric i j)) = algebraMap ℂ S (metric i j)
  exact φ.commutes (metric i j)

theorem mapMetric_isMarked (φ : R →ₐ[ℂ] S) (g : Metric R) (hg : IsMarkedMetric g) :
    IsMarkedMetric (mapMetric φ g) :=
  ⟨fun i j => congrArg (mapSeries φ) (hg.1 i j),mapMetric_initial φ g hg.2⟩

/-- SAME actual inverse, identified by the mapped inverse law; no inverse witness field. -/
theorem mapMetric_inverse (φ : R →ₐ[ℂ] S) (g : Metric R)
    (h0 : (MvPowerSeries.constantCoeff : Series R →+* R).mapMatrix g = metricOver R) :
    mapMetric φ (inverse g) = inverse (mapMetric φ g) := by
  apply inverse_unique (mapMetric φ g) (mapMetric φ (inverse g)) (mapMetric_initial φ g h0)
  have he := congrArg (mapMetric φ) (inverse_mul_metric g h0)
  simpa only [map_mul,map_one] using he

theorem mapSeries_pderiv (φ : R →ₐ[ℂ] S) (i : Index) (f : Series R) :
    mapSeries φ (MvPowerSeries.pderiv i f) = MvPowerSeries.pderiv i (mapSeries φ f) := by
  apply MvPowerSeries.ext
  intro d
  simp only [mapSeries,MvPowerSeries.coeff_map,MvPowerSeries.coeff_pderiv,
    map_mul,map_add,map_natCast,map_one]

theorem mapSeries_half (φ : R →ₐ[ℂ] S) : mapSeries φ (half (R := R)) = half (R := S) := by
  unfold half
  rw [mapSeries_C]
  exact congrArg MvPowerSeries.C (φ.commutes (1 / 2))

theorem mapSeries_christoffelLower (φ : R →ₐ[ℂ] S) (g : Metric R) (i j k : Index) :
    mapSeries φ (christoffelLower g i j k) = christoffelLower (mapMetric φ g) i j k := by
  simp only [christoffelLower,map_mul,map_add,map_sub,mapSeries_pderiv,mapSeries_half,
    mapMetric_apply]

theorem mapSeries_christoffel (φ : R →ₐ[ℂ] S) (g : Metric R)
    (h0 : (MvPowerSeries.constantCoeff : Series R →+* R).mapMatrix g = metricOver R)
    (i j k : Index) :
    mapSeries φ (christoffel g i j k) = christoffel (mapMetric φ g) i j k := by
  simp only [christoffel,map_sum,map_mul,mapSeries_christoffelLower]
  apply Finset.sum_congr rfl
  intro a _
  have he := congrArg (fun M : Metric S => M i a) (mapMetric_inverse φ g h0)
  change mapSeries φ (inverse g i a) = inverse (mapMetric φ g) i a at he
  rw [he]

theorem mapSeries_curvature (φ : R →ₐ[ℂ] S) (g : Metric R)
    (h0 : (MvPowerSeries.constantCoeff : Series R →+* R).mapMatrix g = metricOver R)
    (a b c e : Index) :
    mapSeries φ (curvature g a b c e) = curvature (mapMetric φ g) a b c e := by
  simp only [curvature,map_sub,map_add,map_sum,map_mul,mapSeries_pderiv,
    mapSeries_christoffel φ g h0]

theorem mapSeries_fullCurvature (φ : R →ₐ[ℂ] S) (g : Metric R)
    (h0 : (MvPowerSeries.constantCoeff : Series R →+* R).mapMatrix g = metricOver R)
    (v : Slots 0 → Index) :
    mapSeries φ (fullCurvature g v) = fullCurvature (mapMetric φ g) v := by
  simp only [fullCurvature,map_sum,map_mul,mapSeries_curvature φ g h0,mapMetric_apply]

theorem mapSeries_ordered_step (φ : R →ₐ[ℂ] S) (g : Metric R)
    (h0 : (MvPowerSeries.constantCoeff : Series R →+* R).mapMatrix g = metricOver R)
    {r : ℕ} (F : FormalOrderedCovariantJets.Tensor R r) (v : Slots (r + 1) → Index) :
    mapSeries φ (step g F v) = step (mapMetric φ g) (fun w => mapSeries φ (F w)) v := by
  simp only [step_apply,map_sub,map_sum,map_mul,mapSeries_pderiv,
    mapSeries_christoffel φ g h0]

theorem mapSeries_jet (φ : R →ₐ[ℂ] S) (g : Metric R)
    (h0 : (MvPowerSeries.constantCoeff : Series R →+* R).mapMatrix g = metricOver R)
    (T : FormalOrderedCovariantJets.Tensor R 0) (r : ℕ) :
    ∀ v, mapSeries φ (jet g T r v) = jet (mapMetric φ g) (fun w => mapSeries φ (T w)) r v := by
  induction r with
  | zero => intro v; rfl
  | succ r ih =>
      intro v
      rw [jet_succ,jet_succ,mapSeries_ordered_step φ g h0]
      rw [show (fun w => mapSeries φ (jet g T r w)) =
        jet (mapMetric φ g) (fun w => mapSeries φ (T w)) r from funext ih]

theorem mapSeries_curvatureJet (φ : R →ₐ[ℂ] S) (g : Metric R)
    (h0 : (MvPowerSeries.constantCoeff : Series R →+* R).mapMatrix g = metricOver R)
    (r : ℕ) (v : Slots r → Index) :
    mapSeries φ (curvatureJet g r v) = curvatureJet (mapMetric φ g) r v := by
  have he := mapSeries_jet φ g h0 (fullCurvature g) r v
  have ht : (fun w => mapSeries φ (fullCurvature g w)) = fullCurvature (mapMetric φ g) :=
    funext (mapSeries_fullCurvature φ g h0)
  rw [ht] at he
  exact he

theorem mapSeries_normal_residual (φ : R →ₐ[ℂ] S) (g : Metric R)
    (h0 : (MvPowerSeries.constantCoeff : Series R →+* R).mapMatrix g = metricOver R)
    (i : Index) :
    mapSeries φ (quadraticContract (christoffel g i)) =
      quadraticContract (christoffel (mapMetric φ g) i) := by
  simp only [quadraticContract,map_sum,map_mul,mapSeries_christoffel φ g h0,mapSeries_X]

end ProjectiveTwistorEinsteinGerms.FormalMetricNaturality
