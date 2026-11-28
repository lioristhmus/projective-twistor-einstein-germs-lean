module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_ft3_trial_schouten_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_trunc_residue
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_trunc_ring_hom
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_trunc_truncate
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_trunc_eq_iff_congruent
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_2_jet_vanishing_factor
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_5_marked_stored_weight_correction
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_5_marked_metric_weight_readout
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_5_marked_family_schouten_stage
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_5_marked_trunc_germ
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_5_marked_space_coeff_analytic
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_5_marked_represents_native_schouten
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_5_intrinsic_metric_weight_symm
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_5_intrinsic_flat_trace_weight
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_marked_schouten_bianchi_v1
public import ProjectiveTwistorEinsteinGerms.Curvature.GenericAnalyticGeodesic

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

section

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric

private theorem ft3_trial_metric_of_source_readout (resJet : T_6_jet_trunc_residue)
    {N : ℕ} (C : GenerationStage N) (T : SourceStageReadout)
    (source : IsSourceStageReadout C T) (x : MPt) (hx : x ∈ ball (0 : MPt) T.pointRadius) :
    (∀ i j, AnalyticAt ℂ (fun z : ℂ × MPt => T.lift.rawMetric z.1 z.2 i j) (0, x)) ∧
    (T.lift.rawMetric 0 x).det ≠ 0 := by
  have inc := source.2.2.1
  have unit := (inc.2.1 x hx).1
  have mat : T.lift.auxMetric 0 x = (T.lift.density 0 x)^2 • T.lift.rawMetric 0 x := by
    ext i j
    have h := congrArg (residue N) ((inc.2.2.2.1 x hx).2 i j)
    exact (resJet N (fun e => T.lift.auxMetric e x i j)).symm.trans
      (h.trans (resJet N (fun e => T.lift.density e x ^ 2 * T.lift.rawMetric e x i j)))
  refine ⟨(source.2.2.2.1 x hx).2, ?_⟩
  intro zero
  exact unit (by rw [mat, Matrix.det_smul, zero, mul_zero])

end

section

open FixedTangent PlaneWaves CoordinateFields CoordinateCovariantJets
  ActualMetricCovariantSlotCommutator ActualFullRiemannJets MultiParameterNativeJets ActualSpinTaylor

private theorem ft3_raised_joint {P : Type*} [NormedAddCommGroup P] [NormedSpace ℂ P]
    (g : P → MetricField) (u : P × Point)
    (reg : ∀ a b, AnalyticAt ℂ (fun y : P × Point => g y.1 y.2 a b) u) (det : (g u.1 u.2).det ≠ 0)
    (a b c m : Index) :
    AnalyticAt ℂ (fun y : P × Point =>
      raisedCurvature (g y.1) (ordinaryMetricInverse (g y.1)) y.2 a b c m) u := by
  have conn := GenericAnalyticGeodesic.analyticAt_connection_joint g reg det
  unfold raisedCurvature
  apply ((analyticAt_coordinatePartial (conn b c m) a).fun_sub
    (analyticAt_coordinatePartial (conn a c m) b)).fun_add
  apply Finset.analyticAt_fun_sum
  intro k _
  exact ((conn a k m).fun_mul (conn b c k)).fun_sub ((conn b k m).fun_mul (conn a c k))

private theorem ft3_joint_riemann {P : Type*} [NormedAddCommGroup P] [NormedSpace ℂ P]
    (g : P → MetricField) (u : P × Point)
    (reg : ∀ a b, AnalyticAt ℂ (fun y : P × Point => g y.1 y.2 a b) u) (det : (g u.1 u.2).det ≠ 0)
    (r : ℕ) (v : Slots r → Index) :
    AnalyticAt ℂ (fun y : P × Point => riemannJet (g y.1) r y.2 v) u := by
  induction r with
  | zero =>
    exact Finset.analyticAt_fun_sum Finset.univ
      (fun m _ => (reg _ m).fun_mul (ft3_raised_joint g u reg det _ _ _ m))
  | succ r ih =>
    exact MultiParameterNativeJets.analyticAt_step g (fun e => ordinaryMetricInverse (g e))
      (fun e => riemannJet (g e) r) ih (GenericAnalyticGeodesic.analyticAt_connection_joint g reg det) v

private theorem ft3_joint_ricci {P : Type*} [NormedAddCommGroup P] [NormedSpace ℂ P]
    (g : P → MetricField) (u : P × Point)
    (reg : ∀ a b, AnalyticAt ℂ (fun y : P × Point => g y.1 y.2 a b) u) (det : (g u.1 u.2).det ≠ 0)
    (a b : Index) :
    AnalyticAt ℂ (fun y : P × Point => generationRicci (g y.1) y.2 a b) u := by
  unfold generationRicci WaveMetricGeometry.ricci
  apply Finset.analyticAt_fun_sum
  intro i _
  apply Finset.analyticAt_fun_sum
  intro j _
  apply (GenericAnalyticGeodesic.analyticAt_inverse_component g reg det i j).fun_mul
  exact ft3_joint_riemann g u reg det 0 (Sum.elim Fin.elim0 ![i, a, b, j])

private theorem ft3_joint_trace {P : Type*} [NormedAddCommGroup P] [NormedSpace ℂ P]
    (g : P → MetricField) (u : P × Point)
    (reg : ∀ a b, AnalyticAt ℂ (fun y : P × Point => g y.1 y.2 a b) u) (det : (g u.1 u.2).det ≠ 0) :
    AnalyticAt ℂ (fun y : P × Point => generationEinsteinTrace (g y.1) y.2) u := by
  apply AnalyticAt.div_const
  apply Finset.analyticAt_fun_sum
  intro a _
  apply Finset.analyticAt_fun_sum
  intro b _
  apply (GenericAnalyticGeodesic.analyticAt_inverse_component g reg det a b).fun_mul
  exact ft3_joint_ricci g u reg det a b

private theorem ft3_joint_schouten (g : ℂ → MetricField)
    (reg : ∀ i j, AnalyticAt ℂ (fun z : ℂ × Point => g z.1 z.2 i j) (0, 0)) (det : (g 0 0).det ≠ 0)
    (a b : Index) :
    AnalyticAt ℂ (fun z : ℂ × Point => generationTraceFreeSchouten (g z.1) z.2 a b) (0, 0) := by
  unfold generationTraceFreeSchouten
  exact ((ft3_joint_ricci g (0, 0) reg det a b).fun_sub
    ((ft3_joint_trace g (0, 0) reg det).fun_mul (reg a b))).div_const

end

section

open FixedTangent PlaneWaves ActualSpinTaylor ActualMarkedMetricTaylor CoordinateFields
  ActualMetricCovariantSlotCommutator Amplitude MvPowerSeries Filter MarkedTrial
open scoped Topology BigOperators

private theorem ft3_spaceSeries_eq (F : Family) (e : ℂ)
    (h : AnalyticAt ℂ (fun x : Point => F (e, x)) 0) :
    spaceSeries F e = taylor (fun x : Point => F (e, x)) h := by
  simp [spaceSeries, h]

private theorem ft3_slice_near {F : Family} (h : Joint F) :
    ∀ᶠ e : ℂ in 𝓝 0, AnalyticAt ℂ (fun x : Point => F (e, x)) 0 := by
  have near : ∀ᶠ e : ℂ in 𝓝 0, AnalyticAt ℂ F (e, 0) :=
    (continuousAt_id.prodMk continuousAt_const).tendsto.eventually h.eventually_analyticAt
  filter_upwards [near] with e he
  exact he.comp_of_eq (analyticAt_const.prod analyticAt_id) rfl

private theorem ft3_nested_near {Q : ℂ × Point → Prop} (h : ∀ᶠ p in 𝓝 (0, 0), Q p) :
    ∀ᶠ e : ℂ in 𝓝 0, ∀ᶠ x : Point in 𝓝 0, Q (e, x) := by
  obtain ⟨r, hr, near⟩ := Metric.mem_nhds_iff.mp h
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hr] with e he
  filter_upwards [Metric.ball_mem_nhds (0 : Point) hr] with x hx
  exact near (show (e, x) ∈ Metric.ball (0, 0) r by
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    exact ⟨he, hx⟩)

private theorem ft3_trunc_sum (ringJet : T_6_jet_trunc_ring_hom)
    {ι : Type*} (s : Finset ι) (f : ι → ℂ → ℂ)
    (h : ∀ i ∈ s, AnalyticAt ℂ (f i) 0) (N : ℕ) :
    jetTrunc N (fun e => ∑ i ∈ s, f i e) = ∑ i ∈ s, jetTrunc N (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using (ringJet N _ _ (analyticAt_const (v := (0 : ℂ)))
      (analyticAt_const (v := (0 : ℂ)))).2.2 0
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    rw [(ringJet N _ _ (h i (Finset.mem_insert_self _ _))
      (Finset.analyticAt_fun_sum _ fun j hj => h j (Finset.mem_insert_of_mem hj))).1,
      ih (fun j hj => h j (Finset.mem_insert_of_mem hj))]

private def ft3_toStage (ringJet : T_6_jet_trunc_ring_hom) (N : ℕ) :
    analyticSeries →+* MarkedTrial.Field N where
  toFun F := assemble N F.val
  map_zero' := by
    apply MvPowerSeries.ext
    intro α
    change jetTrunc (N + 1) (fun _ => coeff α (0 : SSeries)) = _
    simpa using (ringJet (N + 1) _ _ (analyticAt_const (v := (0 : ℂ)))
      (analyticAt_const (v := (0 : ℂ)))).2.2 0
  map_one' := by
    apply MvPowerSeries.ext
    intro α
    change jetTrunc (N + 1) (fun _ => coeff α (1 : SSeries)) = _
    rw [(ringJet (N + 1) _ _ (analyticAt_const (v := (0 : ℂ)))
      (analyticAt_const (v := (0 : ℂ)))).2.2]
    simp [coeff_one]
  map_add' F G := by
    apply MvPowerSeries.ext
    intro α
    change jetTrunc (N + 1) (fun e => coeff α (F.val e + G.val e)) = _
    simp only [map_add]
    exact (ringJet _ _ _ (F.property α) (G.property α)).1
  map_mul' F G := by
    apply MvPowerSeries.ext
    intro α
    change jetTrunc (N + 1) (fun e => coeff α (F.val e * G.val e)) = _
    simp only [coeff_mul]
    rw [ft3_trunc_sum ringJet _ _ (fun ij _ => (F.property ij.1).fun_mul (G.property ij.2))]
    apply Finset.sum_congr rfl
    intro ij _
    exact (ringJet _ _ _ (F.property ij.1) (G.property ij.2)).2.1

private theorem ft3_toStage_germ (ringJet : T_6_jet_trunc_ring_hom)
    (truncGerm : T_5_5_marked_trunc_germ) {F G : analyticSeries} (N : ℕ)
    (h : F.val =ᶠ[𝓝 0] G.val) :
    ft3_toStage ringJet N F = ft3_toStage ringJet N G := by
  apply MvPowerSeries.ext
  intro α
  exact truncGerm (h.mono fun e he => congrArg (coeff α) he)

private def ft3_spaceGerm (spaceCoeff : T_5_5_marked_space_coeff_analytic)
    (F : Family) (h : Joint F) : analyticSeries :=
  ⟨spaceSeries F, spaceCoeff h⟩

private def ft3_metricFamilySeries (spaceCoeff : T_5_5_marked_space_coeff_analytic)
    (M : MetricFamily) (h : JointMetric M) : AMatrix :=
  fun i j => ft3_spaceGerm spaceCoeff (fun p => M p i j) (h i j)

private def ft3_inverseFamilySeries (spaceCoeff : T_5_5_marked_space_coeff_analytic)
    (M : MetricFamily) (h : JointMetric M) (hd : (M (0, 0)).det ≠ 0) : AMatrix :=
  fun i j => ft3_spaceGerm spaceCoeff (fun p => (M p)⁻¹ i j)
    (AnalyticMatrixInverse.analyticAt_inverse_component M h hd i j)

private theorem ft3_map_familyRicci {K : Type*} [CommRing K] [Algebra ℂ K]
    (φ : analyticSeries →+* MvPowerSeries Index K)
    (hc : ∀ c, φ (seriesConst c) = C (algebraMap ℂ K c))
    (hp : ∀ i f, φ (seriesPartial i f) = pderiv i (φ f))
    (G I : AMatrix) (hi : φ.mapMatrix I = (φ.mapMatrix G)⁻¹) (a b : Index) :
    φ (familyRicci G I a b) = ∑ i, FormalMetricCurvature.curvature (φ.mapMatrix G) i a b i := by
  have hConn : ∀ i j k, φ (familyConnection G I i j k) =
      FormalNormalMetric.christoffel (φ.mapMatrix G) i j k := fun i j k => by
    have eq a b : φ (I a b) = FormalNormalMetric.inverse (φ.mapMatrix G) a b :=
      congrArg (fun M : Matrix Index Index (MvPowerSeries Index K) => M a b) hi
    simp only [familyConnection, map_sum, map_mul, map_add, map_sub, hc, hp, eq,
      FormalNormalMetric.christoffel, FormalNormalMetric.christoffelLower, FormalNormalMetric.half]
    rfl
  have hCurv : ∀ a' b' c' i, φ (familyCurvature G I a' b' c' i) =
      FormalMetricCurvature.curvature (φ.mapMatrix G) a' b' c' i := fun a' b' c' i => by
    simp only [familyCurvature, map_add, map_sub, map_sum, map_mul, hp, hConn,
      FormalMetricCurvature.curvature]
  simp only [familyRicci, map_sum, hCurv]

private theorem ft3_atAmplitude_represents_metric
    (repNative : T_5_5_marked_represents_native_schouten)
    (G I : AMatrix) (e : ℂ) (g : CoordinateFields.MetricField)
    (he : ∀ i j, AnalyticAt ℂ (fun x => g x i j) 0) (de : (g 0).det ≠ 0)
    (se : ∀ᶠ x in 𝓝 (0 : Point), ∀ i j, g x i j = g x j i)
    (eg : (atAmplitude e).mapMatrix G = matrixTaylor g he)
    (ei : (atAmplitude e).mapMatrix I = ((atAmplitude e).mapMatrix G)⁻¹) (a b : Index) :
    Represents (nativeP g a b) (atAmplitude e (familyP G I a b)) := by
  have evc (c : ℂ) : atAmplitude e (seriesConst c) = C (algebraMap ℂ ℂ c) := rfl
  have evp (i : Index) (f : analyticSeries) :
      atAmplitude e (seriesPartial i f) = pderiv i (atAmplitude e f) := rfl
  have er := ft3_map_familyRicci (atAmplitude e) evc evp G I ei
  have entry i j : atAmplitude e (I i j) = (matrixTaylor g he)⁻¹ i j :=
    congrArg (fun m : Matrix Index Index SSeries => m i j) (ei.trans (congrArg Inv.inv eg))
  have gentry i j : atAmplitude e (G i j) = matrixTaylor g he i j :=
    congrArg (fun m : Matrix Index Index SSeries => m i j) eg
  simp only [familyP, familyTrace, map_mul, map_sub, map_sum, evc, er, entry, gentry, eg]
  exact repNative g he de se a b

private theorem ft3_metric_slice_matrix
    (spaceCoeff : T_5_5_marked_space_coeff_analytic)
    (M : MetricFamily) (h : JointMetric M) (e : ℂ)
    (he : ∀ i j, AnalyticAt ℂ (fun x : Point => M (e, x) i j) 0) :
    (atAmplitude e).mapMatrix (ft3_metricFamilySeries spaceCoeff M h) =
      matrixTaylor (fun x => M (e, x)) he := by
  ext i j : 1
  exact ft3_spaceSeries_eq (fun p => M p i j) e (he i j)

private theorem ft3_inverse_slice_matrix
    (spaceCoeff : T_5_5_marked_space_coeff_analytic)
    (M : MetricFamily) (h : JointMetric M) (hd : (M (0, 0)).det ≠ 0)
    (e : ℂ) (he : ∀ i j, AnalyticAt ℂ (fun x : Point => M (e, x) i j) 0)
    (de : (M (e, 0)).det ≠ 0) :
    (atAmplitude e).mapMatrix (ft3_inverseFamilySeries spaceCoeff M h hd) =
      (matrixTaylor (fun x => M (e, x)) he)⁻¹ := by
  let g : CoordinateFields.MetricField := fun x => M (e, x)
  ext i j : 1
  have ai := AnalyticMatrixInverse.analyticAt_inverse_component g he de i j
  exact (ft3_spaceSeries_eq (fun p => (M p)⁻¹ i j) e ai).trans
    (ActualMetricTaylorCurvature.taylor_inverse_entry g he de i j)

private theorem ft3_regular_near (M : MetricFamily) (h : JointMetric M)
    (hd : (M (0, 0)).det ≠ 0)
    (hs : ∀ᶠ p in 𝓝 (0, 0), ∀ i j, M p i j = M p j i) : ∀ᶠ e : ℂ in 𝓝 0, SliceRegular M e := by
  have hEntries : ∀ᶠ e : ℂ in 𝓝 0, ∀ i j, AnalyticAt ℂ (fun x : Point => M (e, x) i j) 0 :=
    eventually_all.mpr fun i => eventually_all.mpr fun j => ft3_slice_near (h i j)
  have localDet : ∀ᶠ p in 𝓝 (0, 0), (M p).det ≠ 0 :=
    (AnalyticMatrixInverse.analyticAt_det M h).continuousAt.eventually_ne hd
  have hdet : ∀ᶠ e : ℂ in 𝓝 0, (M (e, 0)).det ≠ 0 :=
    (continuousAt_id.prodMk continuousAt_const).tendsto.eventually localDet
  exact hEntries.and (hdet.and (ft3_nested_near hs))

private theorem ft3_data_of_slice
    (repNative : T_5_5_marked_represents_native_schouten)
    (M : MetricFamily) (e : ℂ) (hr : SliceRegular M e) (G I : AMatrix)
    (eg : (atAmplitude e).mapMatrix G = matrixTaylor (fun x => M (e, x)) hr.1)
    (ei : (atAmplitude e).mapMatrix I = (matrixTaylor (fun x => M (e, x)) hr.1)⁻¹) :
    SliceData G I (actualP M) e := by
  let g : CoordinateFields.MetricField := fun x => M (e, x)
  have hi := ei.trans (congrArg Inv.inv eg.symm)
  have unit := matrixTaylor_det_isUnit g hr.1 hr.2.1
  exact ⟨(congrArg (fun m : Matrix Index Index SSeries => IsUnit m.det) eg).mpr unit,
    hi, ft3_atAmplitude_represents_metric repNative G I e g hr.1 hr.2.1 hr.2.2 eg hi⟩

private theorem ft3_metric_slices (spaceCoeff : T_5_5_marked_space_coeff_analytic)
    (repNative : T_5_5_marked_represents_native_schouten)
    (M : MetricFamily) (h : JointMetric M) (hd : (M (0, 0)).det ≠ 0)
    (hs : ∀ᶠ p in 𝓝 (0, 0), ∀ i j, M p i j = M p j i) :
    ∀ᶠ e : ℂ in 𝓝 0, SliceData (ft3_metricFamilySeries spaceCoeff M h)
      (ft3_inverseFamilySeries spaceCoeff M h hd) (actualP M) e :=
  (ft3_regular_near M h hd hs).mono fun e hr =>
    ft3_data_of_slice repNative M e hr (ft3_metricFamilySeries spaceCoeff M h)
      (ft3_inverseFamilySeries spaceCoeff M h hd)
      (ft3_metric_slice_matrix spaceCoeff M h e hr.1)
      (ft3_inverse_slice_matrix spaceCoeff M h hd e hr.1 hr.2.1)

private theorem ft3_stage_inverse (ringJet : T_6_jet_trunc_ring_hom)
    (truncGerm : T_5_5_marked_trunc_germ) {G I : AMatrix} (N : ℕ)
    (h : ∀ᶠ e : ℂ in 𝓝 0, IsUnit ((atAmplitude e).mapMatrix G).det ∧
      (atAmplitude e).mapMatrix I = ((atAmplitude e).mapMatrix G)⁻¹) :
    IsUnit ((ft3_toStage ringJet N).mapMatrix G).det ∧
      (ft3_toStage ringJet N).mapMatrix I = ((ft3_toStage ringJet N).mapMatrix G)⁻¹ := by
  have eq : (ft3_toStage ringJet N).mapMatrix (G * I) = 1 := by
    ext i j : 1
    have he : ((G * I) i j).val =ᶠ[𝓝 0] ((1 : AMatrix) i j).val := by
      filter_upwards [h] with e ⟨unit, hi⟩
      have ok : (atAmplitude e).mapMatrix (G * I) = (atAmplitude e).mapMatrix (1 : AMatrix) := by
        rw [map_mul, hi, Matrix.mul_nonsing_inv _ unit, map_one]
      exact congrArg (fun m : Matrix Index Index SSeries => m i j) ok
    have hh := ft3_toStage_germ ringJet truncGerm N he
    change ft3_toStage ringJet N ((G * I) i j) = (1 : MarkedTrial.Metric N) i j
    simpa only [show (ft3_toStage ringJet N) ((1 : AMatrix) i j) = (1 : MarkedTrial.Metric N) i j
      from congrArg (fun m : MarkedTrial.Metric N => m i j)
        (map_one (ft3_toStage ringJet N).mapMatrix)] using hh
  rw [map_mul] at eq
  have u := Matrix.isUnit_det_of_right_inverse eq
  exact ⟨u, (left_inv_eq_right_inv (Matrix.nonsing_inv_mul _ u) eq).symm⟩

private theorem ft3_stage_symm (truncGerm : T_5_5_marked_trunc_germ)
    (N : ℕ) (M : MetricFamily) (hM : JointMetric M)
    (hs : ∀ᶠ p in 𝓝 (0, 0), ∀ i j, M p i j = M p j i) (i j : Index) :
    finiteTaylor N (fun p => M p i j) = finiteTaylor N (fun p => M p j i) := by
  have germ : spaceSeries (fun p => M p i j) =ᶠ[𝓝 0] spaceSeries (fun p => M p j i) := by
    filter_upwards [ft3_nested_near hs, ft3_slice_near (hM i j), ft3_slice_near (hM j i)] with
      e he hij hji
    rw [ft3_spaceSeries_eq (fun p => M p i j) e hij, ft3_spaceSeries_eq (fun p => M p j i) e hji]
    exact taylor_germ_eq _ _ hij hji (he.mono fun x hx => hx i j)
  apply MvPowerSeries.ext
  intro α
  exact truncGerm (germ.mono fun _ h => congrArg (MvPowerSeries.coeff α) h)

private theorem ft3_flat_residue (resJet : T_6_jet_trunc_residue)
    (N : ℕ) (M : MetricFamily) (hM : JointMetric M)
    (hflat : ∀ᶠ x in 𝓝 (0 : Point), M (0, x) = FixedTangent.metric) :
    HasFlatResidue (Matrix.of fun i j => finiteTaylor N (fun p => M p i j) :
      MarkedTrial.Metric N) := by
  unfold HasFlatResidue
  ext i j : 1
  apply MvPowerSeries.ext
  intro α
  have h0 : AnalyticAt ℂ (fun x => M (0, x) i j) 0 := (ft3_slice_near (hM i j)).self_of_nhds
  have hs0 : spaceSeries (fun p => M p i j) 0 = MvPowerSeries.C (FixedTangent.metric i j) := by
    rw [ft3_spaceSeries_eq (fun p => M p i j) 0 h0,
      taylor_germ_eq _ (fun _ => FixedTangent.metric i j) h0 analyticAt_const
        (hflat.mono fun x hx => congrFun (congrFun hx i) j), taylor_constant]
  change residue (N + 1) (jetTrunc (N + 1)
      (fun e => MvPowerSeries.coeff α (spaceSeries (fun p => M p i j) e))) =
    MvPowerSeries.coeff α (MvPowerSeries.C (FixedTangent.metric i j))
  refine (resJet (N + 1) _).trans ?_
  show MvPowerSeries.coeff α (spaceSeries (fun p => M p i j) 0) = _
  rw [hs0]

private theorem ft3_lower_P_zero
    (ringJet : T_6_jet_trunc_ring_hom)
    (truncJet : T_6_jet_trunc_truncate)
    (congrJet : T_6_jet_trunc_eq_iff_congruent)
    (famStage : T_5_5_marked_family_schouten_stage)
    (truncGerm : T_5_5_marked_trunc_germ)
    (spaceCoeff : T_5_5_marked_space_coeff_analytic)
    (repNative : T_5_5_marked_represents_native_schouten)
    (N : ℕ) (M : MetricFamily) (hM : JointMetric M)
    (hd : (M (0, 0)).det ≠ 0) (hs : ∀ᶠ p in 𝓝 (0, 0), ∀ i j, M p i j = M p j i)
    (hE : ∀ a b, ∃ Q : Family, Joint Q ∧
      ∀ᶠ p in 𝓝 (0, 0), actualP M a b p = p.1 ^ (N + 1) * Q p)
    (a b : Index) :
    red N (trialP (Matrix.of fun i j => finiteTaylor N (fun p => M p i j) :
      MarkedTrial.Metric N) a b) = 0 := by
  let G := ft3_metricFamilySeries spaceCoeff M hM
  let I := ft3_inverseFamilySeries spaceCoeff M hM hd
  have slices : ∀ᶠ e : ℂ in 𝓝 0, SliceData G I (actualP M) e :=
    ft3_metric_slices spaceCoeff repNative M hM hd hs
  obtain ⟨-, inv⟩ := ft3_stage_inverse ringJet truncGerm (G := G) (I := I) N
    (slices.mono fun _ he => ⟨he.1, he.2.1⟩)
  have hP : trialP (Matrix.of fun i j => finiteTaylor N (fun p => M p i j) :
      MarkedTrial.Metric N) a b = stage N (familyP G I a b) :=
    (famStage N G I inv a b).symm
  obtain ⟨Q, hQ, hEq⟩ := hE a b
  have hh (α : Index →₀ ℕ) :
      AnalyticAt ℂ (fun e => MvPowerSeries.coeff α (spaceSeries Q e)) 0 :=
    spaceCoeff hQ α
  have germ (α : Index →₀ ℕ) :
      (fun e => MvPowerSeries.coeff α ((familyP G I a b).val e)) =ᶠ[𝓝 0]
        fun e => e ^ (N + 1) * MvPowerSeries.coeff α (spaceSeries Q e) := by
    filter_upwards [slices, ft3_slice_near hQ, ft3_nested_near hEq] with e hsl hq hn
    obtain ⟨hf, hrep⟩ := hsl.2.2 a b
    have e1 : taylor (fun x => actualP M a b (e, x)) hf =
        taylor ((fun _ : Point => e ^ (N + 1)) * fun x => Q (e, x)) (analyticAt_const.mul hq) :=
      taylor_germ_eq _ _ hf _ (hn.mono fun x hx => hx)
    change MvPowerSeries.coeff α (atAmplitude e (familyP G I a b)) = _
    rw [← hrep, e1, taylor_mul _ _ analyticAt_const hq, taylor_constant, MvPowerSeries.coeff_C_mul,
      ft3_spaceSeries_eq Q e hq]
  apply MvPowerSeries.ext
  intro α
  rw [hP, MarkedTrial.red, MvPowerSeries.coeff_map, map_zero]
  change truncate (Nat.le_succ N)
    (jetTrunc (N + 1) (fun e => MvPowerSeries.coeff α ((familyP G I a b).val e))) = 0
  have hf0 : AnalyticAt ℂ (fun e : ℂ => e ^ (N + 1) * MvPowerSeries.coeff α (spaceSeries Q e)) 0 :=
    (analyticAt_id.fun_pow (N + 1)).fun_mul (hh α)
  have hz : jetTrunc N (fun e : ℂ => e ^ (N + 1) * MvPowerSeries.coeff α (spaceSeries Q e)) =
      jetTrunc N (fun _ => (0 : ℂ)) :=
    (congrJet N _ _ hf0 analyticAt_const).mpr
      ⟨_, hh α, Filter.Eventually.of_forall fun e => by simp⟩
  rw [truncJet N (N + 1) (Nat.le_succ N), truncGerm (germ α), hz,
    (ringJet N (fun _ => (0 : ℂ)) (fun _ => (0 : ℂ)) analyticAt_const analyticAt_const).2.2 0,
    map_zero]

private theorem ft3_sc_two_half (N : ℕ) : MarkedTrial.sc N 2 * MarkedTrial.sc N (1/2) = 1 := by
  have h : ∀ c : ℂ, MarkedTrial.sc N c =
      ((MvPowerSeries.C : JetAlgebra (N + 1) →+* MarkedTrial.Field N).comp
        (algebraMap ℂ (JetAlgebra (N + 1)))) c := fun _ => rfl
  rw [h, h, ← map_mul]
  norm_num

private theorem ft3_lower_einstein {N : ℕ} (g : MarkedTrial.Metric N)
    (h0 : ∀ a b, red N (trialP g a b) = 0) (a b : Index) :
    red N (trialRicci g a b) =
      red N (sc N (1/4) * traceIn g (trialRicci g)) * red N (g a b) := by
  have h := h0 a b
  rw [trialP, map_mul, map_sub, map_mul] at h
  have hu : red N (sc N 2) * red N (sc N (1/2)) = 1 := by
    rw [← map_mul, ft3_sc_two_half, map_one]
  linear_combination red N (sc N 2) * h -
    (red N (trialRicci g a b) -
      red N (sc N (1/4) * traceIn g (trialRicci g)) * red N (g a b)) * hu

private theorem ft3_coeff_weight {N : ℕ} (d : ℕ) (F : MarkedTrial.Field N) (α : Index →₀ ℕ) :
    (weight d F).coeff α = if α.degree = d then highest N (coeff α F) else 0 := by
  rw [weight, coeff_truncTotal_eq_ite, coeff_homogeneousComponent]
  by_cases h : α.degree = d
  · simp [h, coeff_apply, spatialTop]
  · simp [h]

private theorem ft3_weight_mem {N : ℕ} (d : ℕ) (F : MarkedTrial.Field N) :
    MarkedTrial.weight d F ∈ d5Hom d := by
  rw [d5Hom, MvPolynomial.mem_homogeneousSubmodule]
  intro α hα
  rw [ft3_coeff_weight] at hα
  by_cases h : α.degree = d
  · rw [← h]
    exact (DFunLike.congr_fun (Finsupp.degree_eq_weight_one (σ := Index) (R := ℕ)) α).symm
  · exact (hα (by simp [h])).elim

private theorem ft3_mem_symTF (k : ℕ) (X : D5Tensor) :
    X ∈ d5SymTF k ↔ (∀ a b, X a b ∈ d5Hom k) ∧ (∀ a b, X a b = X b a) ∧ d5Trace X = 0 := by
  simp only [d5SymTF, Submodule.mem_inf, Submodule.mem_iInf, Submodule.mem_comap,
    LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero, and_assoc]
  exact Iff.rfl

end

open FixedTangent Amplitude Metric
open scoped Topology

theorem S_5_ft3_trial_schouten_v1_v1
    (resJet : T_6_jet_trunc_residue)
    (ringJet : T_6_jet_trunc_ring_hom)
    (truncJet : T_6_jet_trunc_truncate)
    (congrJet : T_6_jet_trunc_eq_iff_congruent)
    (vanishFac : T_6_2_jet_vanishing_factor)
    (storedCorr : T_5_5_marked_stored_weight_correction)
    (weightRead : T_5_5_marked_metric_weight_readout)
    (famStage : T_5_5_marked_family_schouten_stage)
    (truncGerm : T_5_5_marked_trunc_germ)
    (spaceCoeff : T_5_5_marked_space_coeff_analytic)
    (repNative : T_5_5_marked_represents_native_schouten)
    (weightSymm : T_5_5_intrinsic_metric_weight_symm)
    (flatTrace : T_5_5_intrinsic_flat_trace_weight)
    (bianchi : T_5_marked_schouten_bianchi_v1) :
    T_5_ft3_trial_schouten_v1 := by
  intro N C T source hjet hsym hflat m hm
  obtain ⟨r, rfl⟩ : ∃ r, m = r + 2 := ⟨m - 2, by omega⟩
  obtain ⟨reg, det⟩ := ft3_trial_metric_of_source_readout resJet C T source 0 (mem_ball_self source.1)
  let g := T.lift.rawMetric
  let M : MarkedTrial.MetricFamily := fun z => g z.1 z.2
  have hM : MarkedTrial.JointMetric M := fun i j => reg i j
  have hd : (M (0, 0)).det ≠ 0 := det
  have hE : ∀ a₁ b₁ : Index, ∃ Q : MarkedTrial.Family, MarkedTrial.Joint Q ∧
      ∀ᶠ q in 𝓝 (0, 0), MarkedTrial.actualP M a₁ b₁ q = q.1 ^ (N + 1) * Q q := by
    intro a₁ b₁
    exact vanishFac N
      (fun q : ℂ × MPt => generationTraceFreeSchouten (g q.1) q.2 a₁ b₁)
      (ft3_joint_schouten g reg det a₁ b₁) (hjet.mono fun x hx => hx a₁ b₁)
  let G : MarkedTrial.Metric N :=
    Matrix.of fun i j => MarkedTrial.finiteTaylor N (fun p => M p i j)
  have hunit : IsUnit G.det := (weightRead N 0 M hM hd hsym).1
  have hsymG : ∀ i j, G i j = G j i := fun i j => ft3_stage_symm truncGerm N M hM hsym i j
  have hflatG : MarkedTrial.HasFlatResidue G := ft3_flat_residue resJet N M hM hflat
  have hEG := ft3_lower_einstein G
    (ft3_lower_P_zero ringJet truncJet congrJet famStage truncGerm spaceCoeff repNative N M hM hd hsym hE)
  have hBG : MarkedTrial.SchoutenBianchi G := bianchi G hsymG hunit
  have hmem : MarkedTrial.trialWeight (r + 2 - 2) G ∈ d5SymTF (r + 2 - 2) :=
    (ft3_mem_symTF _ _).mpr
      ⟨fun _ _ => ft3_weight_mem _ _,
       fun a b => weightSymm N (r + 2 - 2) M hM hd hsym a b,
       flatTrace G hunit hflatG _ hEG (r + 2 - 2)⟩
  have hex : ∃ A : d5SymTF (r + 2 - 2), ft3TrialSchoutenReadout N g (r + 2) A :=
    ⟨⟨_, hmem⟩, fun a b v => (weightRead N (r + 2 - 2) M hM hd hsym).2 a b v⟩
  have hspec : ft3TrialSchoutenReadout N g (r + 2) (ft3TrialSchoutenOf N g (r + 2)) :=
    Classical.epsilon_spec hex
  have hEval : ∀ i j v, MvPolynomial.eval v ((ft3TrialSchoutenOf N g (r + 2)).val i j) =
      MvPolynomial.eval v (MarkedTrial.trialWeight r G i j) := fun i j v =>
    (hspec i j v).trans ((weightRead N r M hM hd hsym).2 i j v).symm
  exact ⟨hspec, (storedCorr G hunit hflatG _ hEG hBG r (ft3TrialSchoutenOf N g (r + 2)) hEval 0 0).1⟩

end ProjectiveTwistorEinsteinGerms.Cards
