module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_actual_connection_jets_eq_of_spatial_taylor
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_actual_matrix_inverse_jets_eq
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_amp_coeff_coordinate_partial
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_amplitude_metric_entry_germ_eq_of_taylor
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_analytic_at_amplitude_slice
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_jet_trunc_finset_sum
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_spatial_slice_analytic
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_amp_coeff_spatial_deriv
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_coeff_trunc_formula
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_jet_coeff_basic
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_trunc_ring_hom
public import ProjectiveTwistorEinsteinGerms.Curvature.MultiParameterNativeJets
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields CoordinateCurvature Amplitude Filter

open MultiParameterNativeJets (coordinatePartial analyticAt_coordinatePartial)

open GenericAnalyticGeodesic (inverseField)

open scoped Topology

private theorem jetTrunc_subtract (hRing : T_6_jet_trunc_ring_hom) (N : ℕ)
    (f g : ℂ → ℂ) (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) :
    jetTrunc N (fun ε => f ε - g ε) = jetTrunc N f - jetTrunc N g := by
  have he := (hRing N (fun ε => f ε - g ε) g (hf.sub hg) hg).1
  have eqn : (fun ε => f ε - g ε + g ε) = f := funext fun ε => sub_add_cancel _ _
  rw [eqn] at he
  exact eq_sub_iff_add_eq.mpr he.symm

private def matrixAmplitudeJet {ι : Type} (N : ℕ) (f : ℂ → Matrix ι ι ℂ) :
    Matrix ι ι (JetAlgebra N) := fun i j => jetTrunc N (fun ε => f ε i j)

private theorem matrixAmplitudeJet_inverse_eq (actualMatrixInverseJets_eq : T_6_jet_trunc_ring_hom → T_6_3_actual_matrix_inverse_jets_eq) (analyticAt_amplitude_slice : T_6_3_analytic_at_amplitude_slice) (hRing : T_6_jet_trunc_ring_hom)
    (N : ℕ) (g h : ℂ → MetricField) (x : Point)
    (hg : ∀ i j, AnalyticAt ℂ (fun u : ℂ × Point => g u.1 u.2 i j) (0, x))
    (hh : ∀ i j, AnalyticAt ℂ (fun u : ℂ × Point => h u.1 u.2 i j) (0, x))
    (hgd : (g 0 x).det ≠ 0) (hhd : (h 0 x).det ≠ 0)
    (same : matrixAmplitudeJet N (fun ε => g ε x) = matrixAmplitudeJet N (fun ε => h ε x)) :
    matrixAmplitudeJet N (fun ε => inverseField g ε x) =
      matrixAmplitudeJet N (fun ε => inverseField h ε x) := by
  ext i j
  exact actualMatrixInverseJets_eq hRing N (fun ε => g ε x) (fun ε => h ε x)
    (fun i j => analyticAt_amplitude_slice (hg i j)) (fun i j => analyticAt_amplitude_slice (hh i j))
    hgd hhd (fun i j => congrArg (fun M : Matrix Index Index (JetAlgebra N) => M i j) same) i j

private theorem metricFirstJet_eq (amplitudeCoeff_coordinatePartial : T_6_amp_coeff_spatial_deriv → T_6_3_amp_coeff_coordinate_partial) (d : T_6_amp_coeff_spatial_deriv)
    (reads : T_6_jet_coeff_trunc_formula) (basic : T_5_jet_coeff_basic)
    (N : ℕ) (g h : ℂ → MetricField) {U : Set Point} {r : ℝ}
    (hU : IsOpen U) (hr : 0 < r)
    (hg : ∀ i j, AnalyticOnNhd ℂ (fun u : ℂ × Point => g u.1 u.2 i j)
      (Metric.ball 0 r ×ˢ U))
    (hh : ∀ i j, AnalyticOnNhd ℂ (fun u : ℂ × Point => h u.1 u.2 i j)
      (Metric.ball 0 r ×ˢ U))
    {x : Point} (hx : x ∈ U) (a i j : Index)
    (same : (fun y => jetTrunc N (fun ε => g ε y i j)) =ᶠ[𝓝 x]
      (fun y => jetTrunc N (fun ε => h ε y i j))) :
    jetTrunc N (fun ε => metricFirst (g ε) x a i j) =
      jetTrunc N (fun ε => metricFirst (h ε) x a i j) := by
  apply (basic N).2.2.2.2.2
  intro k hk
  have sameCoeff : (fun y => ampTaylorCoeff (fun ε => g ε y i j) k) =ᶠ[𝓝 x]
      (fun y => ampTaylorCoeff (fun ε => h ε y i j) k) := by
    filter_upwards [same] with y hy
    have e := congrArg (fun z => jetCoeff N z k) hy
    rwa [reads, reads, ite_eq_left hk, ite_eq_left hk] at e
  have hd := ActualCoordinateCalculus.coordPartial_congr sameCoeff a
  rw [amplitudeCoeff_coordinatePartial d _ hU hr (hg i j) k a hx,
    amplitudeCoeff_coordinatePartial d _ hU hr (hh i j) k a hx] at hd
  rw [reads, reads, ite_eq_left hk, ite_eq_left hk]
  exact hd

private theorem firstComponent_analyticAt
    (g : ℂ → MetricField) {u : ℂ × Point} (a i j : Index)
    (hg : AnalyticAt ℂ (fun z : ℂ × Point => g z.1 z.2 i j) u) :
    AnalyticAt ℂ (fun z : ℂ × Point => metricFirst (g z.1) z.2 a i j) u :=
  analyticAt_coordinatePartial hg a

/-- Equality of the metric Taylor data gives equality of the actual raised
Christoffel coefficients as amplitude jets on a common open neighborhood. -/
private theorem actualConnectionJets_eq_of_spatialTaylor (actualMatrixInverseJets_eq : T_6_jet_trunc_ring_hom → T_6_3_actual_matrix_inverse_jets_eq) (amplitudeCoeff_coordinatePartial : T_6_amp_coeff_spatial_deriv → T_6_3_amp_coeff_coordinate_partial) (actualAmplitudeMetricEntryGerm_eq_of_taylor : T_6_amp_coeff_spatial_deriv → T_6_jet_coeff_trunc_formula → T_5_jet_coeff_basic → T_6_3_amplitude_metric_entry_germ_eq_of_taylor) (analyticAt_amplitude_slice : T_6_3_analytic_at_amplitude_slice) (jetTrunc_finset_sum : T_6_jet_trunc_ring_hom → T_6_3_jet_trunc_finset_sum) (analyticAt_spatial_slice : T_6_3_spatial_slice_analytic)
    (d : T_6_amp_coeff_spatial_deriv) (reads : T_6_jet_coeff_trunc_formula)
    (basic : T_5_jet_coeff_basic) (hRing : T_6_jet_trunc_ring_hom)
    (N : ℕ) (g h : ℂ → MetricField) {U : Set Point} {r : ℝ}
    (hU : IsOpen U) (h0 : (0 : Point) ∈ U) (hr : 0 < r)
    (hg : ∀ i j, AnalyticOnNhd ℂ (fun u : ℂ × Point => g u.1 u.2 i j)
      (Metric.ball 0 r ×ˢ U))
    (hh : ∀ i j, AnalyticOnNhd ℂ (fun u : ℂ × Point => h u.1 u.2 i j)
      (Metric.ball 0 r ×ˢ U))
    (hgd : (g 0 0).det ≠ 0) (hhd : (h 0 0).det ≠ 0)
    (same : ∀ (i j : Index) (b : Index →₀ ℕ),
      jetTrunc N (fun ε => MvPowerSeries.coeff b
        (spatialTaylorSlice (fun u => g u.1 u.2 i j) ε)) =
      jetTrunc N (fun ε => MvPowerSeries.coeff b
        (spatialTaylorSlice (fun u => h u.1 u.2 i j) ε))) :
    ∀ᶠ x in 𝓝 (0 : Point), ∀ a b m : Index,
      jetTrunc N (fun ε => connection (g ε) (inverseField g ε) x a b m) =
      jetTrunc N (fun ε => connection (h ε) (inverseField h ε) x a b m) := by
  have entries (i j : Index) := actualAmplitudeMetricEntryGerm_eq_of_taylor d reads basic N
    hU h0 hr _ _ (hg i j) (hh i j) (same i j)
  have allEntries := Filter.eventually_all.mpr (fun i : Index =>
    Filter.eventually_all.mpr (entries i))
  have detG : ∀ᶠ x in 𝓝 (0 : Point), (g 0 x).det ≠ 0 :=
    (AnalyticMatrixInverse.analyticAt_det _ (fun i j =>
      analyticAt_spatial_slice (hg i j (0, 0) ⟨Metric.mem_ball_self hr, h0⟩))).continuousAt.eventually_ne hgd
  have detH : ∀ᶠ x in 𝓝 (0 : Point), (h 0 x).det ≠ 0 :=
    (AnalyticMatrixInverse.analyticAt_det _ (fun i j =>
      analyticAt_spatial_slice (hh i j (0, 0) ⟨Metric.mem_ball_self hr, h0⟩))).continuousAt.eventually_ne hhd
  filter_upwards [hU.mem_nhds h0, allEntries, allEntries.eventually_nhds, detG, detH]
    with x hx hxEq hxGerm hxg hxh
  intro a b m
  have gA (i j : Index) := hg i j (0, x) ⟨Metric.mem_ball_self hr, hx⟩
  have hA (i j : Index) := hh i j (0, x) ⟨Metric.mem_ball_self hr, hx⟩
  have eqM : matrixAmplitudeJet N (fun ε => g ε x) =
      matrixAmplitudeJet N (fun ε => h ε x) := Matrix.ext hxEq
  have invEq := (matrixAmplitudeJet_inverse_eq actualMatrixInverseJets_eq analyticAt_amplitude_slice) hRing N g h x gA hA hxg hxh eqM
  have gInv (i j : Index) := analyticAt_amplitude_slice
    (GenericAnalyticGeodesic.analyticAt_inverse_component g gA hxg i j)
  have hInv (i j : Index) := analyticAt_amplitude_slice
    (GenericAnalyticGeodesic.analyticAt_inverse_component h hA hxh i j)
  have ga (i j k : Index) := analyticAt_amplitude_slice (firstComponent_analyticAt g i j k (gA j k))
  have ha (i j k : Index) := analyticAt_amplitude_slice (firstComponent_analyticAt h i j k (hA j k))
  have firstEq (i j k : Index) := (metricFirstJet_eq amplitudeCoeff_coordinatePartial) d reads basic N g h hU hr hg hh hx i j k
    (hxGerm.mono fun y hy => hy j k)
  let lower (f : ℂ → MetricField) (i : Index) (ε : ℂ) :=
    lowerConnection (metricFirst (f ε) x) a b i
  have lowerA (f : ℂ → MetricField)
      (hf : ∀ i j k, AnalyticAt ℂ (fun ε => metricFirst (f ε) x i j k) 0)
      (i : Index) : AnalyticAt ℂ (lower f i) 0 :=
    (((hf a b i).fun_add (hf b a i)).fun_sub (hf i a b)).div_const
  have lowerT (f : ℂ → MetricField)
      (hf : ∀ i j k, AnalyticAt ℂ (fun ε => metricFirst (f ε) x i j k) 0)
      (i : Index) :
      jetTrunc N (lower f i) =
        (jetTrunc N (fun ε => metricFirst (f ε) x a b i) +
          jetTrunc N (fun ε => metricFirst (f ε) x b a i) -
          jetTrunc N (fun ε => metricFirst (f ε) x i a b)) *
        algebraMap ℂ (JetAlgebra N) (2 : ℂ)⁻¹ := by
    let F := fun ε => metricFirst (f ε) x a b i
    let G := fun ε => metricFirst (f ε) x b a i
    let H := fun ε => metricFirst (f ε) x i a b
    change jetTrunc N (fun ε => (F ε + G ε - H ε) / 2) = _
    simp only [div_eq_mul_inv]
    rw [(hRing N (fun ε => F ε + G ε - H ε) _ (((hf a b i).fun_add (hf b a i)).fun_sub
      (hf i a b)) analyticAt_const).2.1,
      jetTrunc_subtract hRing N _ H ((hf a b i).fun_add (hf b a i)) (hf i a b),
      (hRing N F G (hf a b i) (hf b a i)).1,
      (hRing N F G (hf a b i) (hf b a i)).2.2]
  change jetTrunc N (fun ε => ∑ i, inverseField g ε x m i * lower g i ε) =
    jetTrunc N (fun ε => ∑ i, inverseField h ε x m i * lower h i ε)
  rw [jetTrunc_finset_sum hRing N Finset.univ _ (fun i _ => (gInv m i).fun_mul (lowerA g ga i)),
    jetTrunc_finset_sum hRing N Finset.univ _ (fun i _ => (hInv m i).fun_mul (lowerA h ha i))]
  apply Finset.sum_congr rfl
  intro i _
  rw [(hRing N _ _ (gInv m i) (lowerA g ga i)).2.1,
    (hRing N _ _ (hInv m i) (lowerA h ha i)).2.1,
    show jetTrunc N (fun ε => inverseField g ε x m i) =
      jetTrunc N (fun ε => inverseField h ε x m i) from congrArg (fun A => A m i) invEq,
    lowerT g ga i, lowerT h ha i, firstEq a b i, firstEq b a i, firstEq i a b]

/-- The card `T_6_3_actual_connection_jets_eq_of_spatial_taylor`. -/
theorem S_6_3_actual_connection_jets_eq_of_spatial_taylor_v1
    (h1 : T_6_3_actual_matrix_inverse_jets_eq)
    (h2 : T_6_3_amp_coeff_coordinate_partial)
    (h3 : T_6_3_amplitude_metric_entry_germ_eq_of_taylor)
    (h4 : T_6_3_analytic_at_amplitude_slice)
    (h5 : T_6_3_jet_trunc_finset_sum)
    (h6 : T_6_3_spatial_slice_analytic)
    (h7 : T_6_amp_coeff_spatial_deriv)
    (h8 : T_6_jet_coeff_trunc_formula)
    (h9 : T_5_jet_coeff_basic)
    (h10 : T_6_jet_trunc_ring_hom) :
    T_6_3_actual_connection_jets_eq_of_spatial_taylor := by
  unfold T_6_3_actual_connection_jets_eq_of_spatial_taylor
  intro N g h U r hU h0 hr hg hh hgd hhd same
  exact @actualConnectionJets_eq_of_spatialTaylor (fun _ => h1) (fun _ => h2) (fun _ _ _ => h3) h4 (fun _ => h5) h6 h7 h8 h9 h10 N g h U r hU h0 hr hg hh hgd hhd same

end ProjectiveTwistorEinsteinGerms.Cards
