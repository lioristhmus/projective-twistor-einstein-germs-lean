module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_5_marked_metric_weight_readout
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_5_marked_trunc_germ
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_5_marked_space_coeff_analytic
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_5_marked_eval_weight_of_slices
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_5_marked_family_schouten_stage
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_5_marked_represents_native_schouten
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_trunc_ring_hom

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

section
open FixedTangent PlaneWaves ActualSpinTaylor Amplitude MvPowerSeries Filter Set MarkedTrial
open scoped Topology BigOperators

theorem S_5_5_marked_metric_weight_readout_v1.spaceSeries_eq (F : Family) (e : ℂ)
    (h : AnalyticAt ℂ (fun x : Point => F (e,x)) 0) :
    spaceSeries F e = taylor (fun x : Point => F (e,x)) h := by simp [spaceSeries,h]

theorem S_5_5_marked_metric_weight_readout_v1.slice_near {F : Family} (h : Joint F) :
    ∀ᶠ e : ℂ in 𝓝 0, AnalyticAt ℂ (fun x : Point => F (e,x)) 0 := by
  have near : ∀ᶠ e : ℂ in 𝓝 0, AnalyticAt ℂ F (e,0) :=
    (continuousAt_id.prodMk continuousAt_const).tendsto.eventually h.eventually_analyticAt
  filter_upwards [near] with e he
  exact he.comp_of_eq (analyticAt_const.prod analyticAt_id) rfl

end

section
open FixedTangent PlaneWaves Amplitude MvPowerSeries Set Filter MarkedTrial
open scoped BigOperators Topology

theorem S_5_5_marked_metric_weight_readout_v1.trunc_sum
    (C_6_jet_trunc_ring_hom : T_6_jet_trunc_ring_hom)
    {ι : Type*} (s : Finset ι) (f : ι → ℂ → ℂ)
    (h : ∀ i ∈ s, AnalyticAt ℂ (f i) 0) (N : ℕ) :
    jetTrunc N (fun e => ∑ i ∈ s, f i e) = ∑ i ∈ s, jetTrunc N (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using (C_6_jet_trunc_ring_hom N _ _ (analyticAt_const (v := (0:ℂ)))
      (analyticAt_const (v := (0:ℂ)))).2.2 0
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    rw [(C_6_jet_trunc_ring_hom N _ _ (h i (Finset.mem_insert_self _ _))
      (Finset.analyticAt_fun_sum _ fun j hj => h j (Finset.mem_insert_of_mem hj))).1,
      ih (fun j hj => h j (Finset.mem_insert_of_mem hj))]

theorem S_5_5_marked_metric_weight_readout_v1.coeff_assemble (N : ℕ) (F : ℂ → SSeries)
    (α : Index →₀ ℕ) :
    coeff α (assemble N F) = jetTrunc (N+1) (fun e => coeff α (F e)) := rfl

/-- Amplitude truncation of analytic series families as a ring homomorphism. -/
def S_5_5_marked_metric_weight_readout_v1.toStage (C_6_jet_trunc_ring_hom : T_6_jet_trunc_ring_hom)
    (N : ℕ) : analyticSeries →+* MarkedTrial.Field N where
  toFun F := assemble N F.val
  map_zero' := by
    apply MvPowerSeries.ext
    intro α
    change jetTrunc (N+1) (fun _ => coeff α (0 : SSeries)) = _
    simpa using (C_6_jet_trunc_ring_hom (N+1) _ _ (analyticAt_const (v := (0:ℂ)))
      (analyticAt_const (v := (0:ℂ)))).2.2 0
  map_one' := by
    apply MvPowerSeries.ext
    intro α
    change jetTrunc (N+1) (fun _ => coeff α (1 : SSeries)) = _
    rw [(C_6_jet_trunc_ring_hom (N+1) _ _ (analyticAt_const (v := (0:ℂ)))
      (analyticAt_const (v := (0:ℂ)))).2.2]
    simp [coeff_one]
  map_add' F G := by
    apply MvPowerSeries.ext
    intro α
    change jetTrunc (N+1) (fun e => coeff α (F.val e + G.val e)) = _
    simp only [map_add]
    exact (C_6_jet_trunc_ring_hom _ _ _ (F.property α) (G.property α)).1
  map_mul' F G := by
    apply MvPowerSeries.ext
    intro α
    change jetTrunc (N+1) (fun e => coeff α (F.val e * G.val e)) = _
    simp only [coeff_mul, coeff_assemble]
    rw [trunc_sum C_6_jet_trunc_ring_hom _ _ (fun ij _ => (F.property ij.1).fun_mul (G.property ij.2))]
    apply Finset.sum_congr rfl
    intro ij _
    exact (C_6_jet_trunc_ring_hom _ _ _ (F.property ij.1) (G.property ij.2)).2.1

theorem S_5_5_marked_metric_weight_readout_v1.toStage_germ
    (C_6_jet_trunc_ring_hom : T_6_jet_trunc_ring_hom) (trunc_germ : T_5_5_marked_trunc_germ)
    {F G : analyticSeries} (N : ℕ) (h : F.val =ᶠ[𝓝 0] G.val) :
    toStage C_6_jet_trunc_ring_hom N F = toStage C_6_jet_trunc_ring_hom N G := by
  apply MvPowerSeries.ext
  intro α
  exact trunc_germ (h.mono fun e he => congrArg (coeff α) he)

def S_5_5_marked_metric_weight_readout_v1.spaceGerm
    (space_coeff_analytic : T_5_5_marked_space_coeff_analytic)
    (F : Family) (h : Joint F) : analyticSeries := ⟨spaceSeries F, space_coeff_analytic h⟩

end

section
open FixedTangent Amplitude MvPowerSeries MarkedTrial
open scoped BigOperators

variable {K : Type*} [CommRing K] [Algebra ℂ K]
variable (φ : analyticSeries →+* MvPowerSeries Index K)
variable (hc : ∀ c, φ (seriesConst c) = C (algebraMap ℂ K c))
variable (hp : ∀ i f, φ (seriesPartial i f) = pderiv i (φ f))
variable (G I : AMatrix)
variable (hi : φ.mapMatrix I = (φ.mapMatrix G)⁻¹)

include hc hp hi

theorem S_5_5_marked_metric_weight_readout_v1.map_familyConnection (i j k : Index) :
    φ (familyConnection G I i j k) = FormalNormalMetric.christoffel (φ.mapMatrix G) i j k := by
  have eq a b : φ (I a b) = FormalNormalMetric.inverse (φ.mapMatrix G) a b :=
    congrArg (fun M : Matrix Index Index (MvPowerSeries Index K) => M a b) hi
  simp only [familyConnection, map_sum, map_mul, map_add, map_sub, hc, hp, eq,
    FormalNormalMetric.christoffel, FormalNormalMetric.christoffelLower, FormalNormalMetric.half]
  rfl

theorem S_5_5_marked_metric_weight_readout_v1.map_familyCurvature (a b c i : Index) :
    φ (familyCurvature G I a b c i) = FormalMetricCurvature.curvature (φ.mapMatrix G) a b c i := by
  simp only [familyCurvature, map_add, map_sub, map_sum, map_mul, hp,
    map_familyConnection φ hc hp G I hi, FormalMetricCurvature.curvature]

theorem S_5_5_marked_metric_weight_readout_v1.map_familyRicci (a b : Index) :
    φ (familyRicci G I a b) = ∑ i, FormalMetricCurvature.curvature (φ.mapMatrix G) i a b i := by
  simp only [familyRicci, map_sum, map_familyCurvature φ hc hp G I hi]

end

section
open FixedTangent PlaneWaves ActualSpinTaylor ActualMarkedMetricTaylor
open CoordinateFields ActualMetricCovariantSlotCommutator Amplitude MvPowerSeries Filter MarkedTrial
open scoped BigOperators Topology

def S_5_5_marked_metric_weight_readout_v1.metricFamilySeries
    (space_coeff_analytic : T_5_5_marked_space_coeff_analytic)
    (M : MetricFamily) (h : JointMetric M) : AMatrix :=
  fun i j => spaceGerm space_coeff_analytic (fun p => M p i j) (h i j)

def S_5_5_marked_metric_weight_readout_v1.inverseFamilySeries
    (space_coeff_analytic : T_5_5_marked_space_coeff_analytic)
    (M : MetricFamily) (h : JointMetric M) (hd : (M (0,0)).det ≠ 0) : AMatrix :=
  fun i j => spaceGerm space_coeff_analytic (fun p => (M p)⁻¹ i j)
    (AnalyticMatrixInverse.analyticAt_inverse_component M h hd i j)

theorem S_5_5_marked_metric_weight_readout_v1.nested_near {Q : ℂ × Point → Prop}
    (h : ∀ᶠ p in 𝓝 (0,0), Q p) :
    ∀ᶠ e : ℂ in 𝓝 0, ∀ᶠ x : Point in 𝓝 0, Q (e,x) := by
  obtain ⟨r, hr, near⟩ := Metric.mem_nhds_iff.mp h
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hr] with e he
  filter_upwards [Metric.ball_mem_nhds (0 : Point) hr] with x hx
  exact near (show (e,x) ∈ Metric.ball (0,0) r by
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    exact ⟨he,hx⟩)

theorem S_5_5_marked_metric_weight_readout_v1.atAmplitude_represents_metric
    (represents_nativeP : T_5_5_marked_represents_native_schouten)
    (G I : AMatrix) (e : ℂ) (g : CoordinateFields.MetricField)
    (he : ∀ i j, AnalyticAt ℂ (fun x => g x i j) 0) (de : (g 0).det ≠ 0)
    (se : ∀ᶠ x in 𝓝 (0 : Point), ∀ i j, g x i j = g x j i)
    (eg : (atAmplitude e).mapMatrix G = matrixTaylor g he)
    (ei : (atAmplitude e).mapMatrix I = ((atAmplitude e).mapMatrix G)⁻¹) (a b : Index) :
    Represents (nativeP g a b) (atAmplitude e (familyP G I a b)) := by
  have evc (c : ℂ) : atAmplitude e (seriesConst c) = C (algebraMap ℂ ℂ c) := rfl
  have evp (i : Index) (f : analyticSeries) :
      atAmplitude e (seriesPartial i f) = pderiv i (atAmplitude e f) := rfl
  have er := map_familyRicci (atAmplitude e) evc evp G I ei
  have entry i j : atAmplitude e (I i j) = (matrixTaylor g he)⁻¹ i j := by
    exact congrArg (fun m : Matrix Index Index SSeries => m i j) (ei.trans (congrArg Inv.inv eg))
  have gentry i j : atAmplitude e (G i j) = matrixTaylor g he i j :=
    congrArg (fun m : Matrix Index Index SSeries => m i j) eg
  simp only [familyP, familyTrace, map_mul, map_sub, map_sum, evc, er, entry, gentry, eg]
  exact represents_nativeP g he de se a b

theorem S_5_5_marked_metric_weight_readout_v1.metric_slice_matrix
    (space_coeff_analytic : T_5_5_marked_space_coeff_analytic)
    (M : MetricFamily) (h : JointMetric M) (e : ℂ)
    (he : ∀ i j, AnalyticAt ℂ (fun x : Point => M (e,x) i j) 0) :
    (atAmplitude e).mapMatrix (metricFamilySeries space_coeff_analytic M h) =
      matrixTaylor (fun x => M (e,x)) he := by
  ext i j : 1
  exact spaceSeries_eq (fun p => M p i j) e (he i j)

theorem S_5_5_marked_metric_weight_readout_v1.inverse_slice_matrix
    (space_coeff_analytic : T_5_5_marked_space_coeff_analytic)
    (M : MetricFamily) (h : JointMetric M) (hd : (M (0,0)).det ≠ 0)
    (e : ℂ) (he : ∀ i j, AnalyticAt ℂ (fun x : Point => M (e,x) i j) 0)
    (de : (M (e,0)).det ≠ 0) :
    (atAmplitude e).mapMatrix (inverseFamilySeries space_coeff_analytic M h hd) =
      (matrixTaylor (fun x => M (e,x)) he)⁻¹ := by
  let g : CoordinateFields.MetricField := fun x => M (e,x)
  ext i j : 1
  have ai := AnalyticMatrixInverse.analyticAt_inverse_component g he de i j
  exact (spaceSeries_eq (fun p => (M p)⁻¹ i j) e ai).trans
    (ActualMetricTaylorCurvature.taylor_inverse_entry g he de i j)

theorem S_5_5_marked_metric_weight_readout_v1.regular_near (M : MetricFamily) (h : JointMetric M)
    (hd : (M (0,0)).det ≠ 0)
    (hs : ∀ᶠ p in 𝓝 (0,0), ∀ i j, M p i j = M p j i) : ∀ᶠ e : ℂ in 𝓝 0, SliceRegular M e := by
  have hEntries : ∀ᶠ e : ℂ in 𝓝 0, ∀ i j, AnalyticAt ℂ (fun x : Point => M (e,x) i j) 0 :=
    eventually_all.mpr (fun i => eventually_all.mpr (fun j => slice_near (h i j)))
  have localDet : ∀ᶠ p in 𝓝 (0,0), (M p).det ≠ 0 :=
    (AnalyticMatrixInverse.analyticAt_det M h).continuousAt.eventually_ne hd
  have hdet : ∀ᶠ e : ℂ in 𝓝 0, (M (e,0)).det ≠ 0 :=
    (continuousAt_id.prodMk continuousAt_const).tendsto.eventually localDet
  exact hEntries.and (hdet.and (nested_near hs))

theorem S_5_5_marked_metric_weight_readout_v1.data_of_slice
    (represents_nativeP : T_5_5_marked_represents_native_schouten)
    (M : MetricFamily) (e : ℂ) (hr : SliceRegular M e)
    (G I : AMatrix)
    (eg : (atAmplitude e).mapMatrix G = matrixTaylor (fun x => M (e,x)) hr.1)
    (ei : (atAmplitude e).mapMatrix I = (matrixTaylor (fun x => M (e,x)) hr.1)⁻¹) :
    SliceData G I (actualP M) e := by
  let g : CoordinateFields.MetricField := fun x => M (e,x)
  have hi := ei.trans (congrArg Inv.inv eg.symm)
  have unit := matrixTaylor_det_isUnit g hr.1 hr.2.1
  exact ⟨(congrArg (fun m : Matrix Index Index SSeries => IsUnit m.det) eg).mpr unit,
    hi, atAmplitude_represents_metric represents_nativeP G I e g hr.1 hr.2.1 hr.2.2 eg hi⟩

theorem S_5_5_marked_metric_weight_readout_v1.metric_slices
    (space_coeff_analytic : T_5_5_marked_space_coeff_analytic)
    (represents_nativeP : T_5_5_marked_represents_native_schouten)
    (M : MetricFamily) (h : JointMetric M) (hd : (M (0,0)).det ≠ 0)
    (hs : ∀ᶠ p in 𝓝 (0,0), ∀ i j, M p i j = M p j i) :
    ∀ᶠ e : ℂ in 𝓝 0, SliceData (metricFamilySeries space_coeff_analytic M h)
      (inverseFamilySeries space_coeff_analytic M h hd) (actualP M) e :=
  (regular_near M h hd hs).mono fun e hr =>
    data_of_slice represents_nativeP M e hr (metricFamilySeries space_coeff_analytic M h)
      (inverseFamilySeries space_coeff_analytic M h hd)
      (metric_slice_matrix space_coeff_analytic M h e hr.1)
      (inverse_slice_matrix space_coeff_analytic M h hd e hr.1 hr.2.1)

theorem S_5_5_marked_metric_weight_readout_v1.stage_inverse
    (C_6_jet_trunc_ring_hom : T_6_jet_trunc_ring_hom) (trunc_germ : T_5_5_marked_trunc_germ)
    {G I : AMatrix} (N : ℕ)
    (h : ∀ᶠ e : ℂ in 𝓝 0, IsUnit ((atAmplitude e).mapMatrix G).det ∧
      (atAmplitude e).mapMatrix I = ((atAmplitude e).mapMatrix G)⁻¹) :
    IsUnit ((toStage C_6_jet_trunc_ring_hom N).mapMatrix G).det ∧
      (toStage C_6_jet_trunc_ring_hom N).mapMatrix I =
        ((toStage C_6_jet_trunc_ring_hom N).mapMatrix G)⁻¹ := by
  have eq : (toStage C_6_jet_trunc_ring_hom N).mapMatrix (G*I) = 1 := by
    ext i j : 1
    have he : ((G*I) i j).val =ᶠ[𝓝 0] ((1 : AMatrix) i j).val := by
      filter_upwards [h] with e ⟨unit, hi⟩
      have ok : (atAmplitude e).mapMatrix (G*I) = (atAmplitude e).mapMatrix (1 : AMatrix) := by
        rw [map_mul, hi, Matrix.mul_nonsing_inv _ unit, map_one]
      exact congrArg (fun m : Matrix Index Index SSeries => m i j) ok
    have hh := toStage_germ C_6_jet_trunc_ring_hom trunc_germ N he
    change toStage C_6_jet_trunc_ring_hom N ((G*I) i j) = (1 : MarkedTrial.Metric N) i j
    simpa only [show (toStage C_6_jet_trunc_ring_hom N) ((1 : AMatrix) i j) =
        (1 : MarkedTrial.Metric N) i j from
      congrArg (fun m : MarkedTrial.Metric N => m i j)
        (map_one (toStage C_6_jet_trunc_ring_hom N).mapMatrix)] using hh
  rw [map_mul] at eq
  have u := Matrix.isUnit_det_of_right_inverse eq
  exact ⟨u, (left_inv_eq_right_inv (Matrix.nonsing_inv_mul _ u) eq).symm⟩

theorem S_5_5_marked_metric_weight_readout_v1.represented_radial
    (C_6_jet_trunc_ring_hom : T_6_jet_trunc_ring_hom) (trunc_germ : T_5_5_marked_trunc_germ)
    (eval_weight_of_slices : T_5_5_marked_eval_weight_of_slices)
    (N d : ℕ) (F : Family) (S : analyticSeries)
    (hr : ∀ᶠ e in 𝓝 (0 : ℂ), Represents (fun x => F (e,x)) (S.val e)) (v : Point) :
    MvPolynomial.eval v (weight d (toStage C_6_jet_trunc_ring_hom N S)) =
      ampTaylorCoeff (fun e => ampTaylorCoeff (fun t : ℂ => F (e,t • v)) d) (N+1) := by
  have near := hr.mono fun _ he => he.choose
  have eq : spaceSeries F =ᶠ[𝓝 0] S.val := by
    filter_upwards [hr] with e he
    exact (spaceSeries_eq F e he.choose).trans he.choose_spec
  have hol α : AnalyticAt ℂ (fun e => coeff α (spaceSeries F e)) 0 := by
    have same : (fun e => coeff α (S.val e)) =ᶠ[𝓝 0] fun e => coeff α (spaceSeries F e) :=
      eq.symm.mono fun _ => congrArg (coeff α)
    exact (S.property α).congr same
  have stage : finiteTaylor N F = toStage C_6_jet_trunc_ring_hom N S := by
    apply MvPowerSeries.ext
    intro α
    exact trunc_germ (eq.mono fun _ => congrArg (coeff α))
  rw [← stage]
  exact eval_weight_of_slices N d F near hol v

theorem S_5_5_marked_metric_weight_readout_v1.represented_metric_radial
    (C_6_jet_trunc_ring_hom : T_6_jet_trunc_ring_hom) (trunc_germ : T_5_5_marked_trunc_germ)
    (eval_weight_of_slices : T_5_5_marked_eval_weight_of_slices)
    (toStage_familyP : T_5_5_marked_family_schouten_stage)
    (N d : ℕ) (G I : AMatrix) (F : Index → Index → Family)
    (slices : ∀ᶠ e : ℂ in 𝓝 0, SliceData G I F e) :
    IsUnit ((toStage C_6_jet_trunc_ring_hom N).mapMatrix G).det ∧ ∀ a b v,
      MvPolynomial.eval v (weight d (trialP ((toStage C_6_jet_trunc_ring_hom N).mapMatrix G) a b)) =
        ampTaylorCoeff (fun e => ampTaylorCoeff (fun t : ℂ => F a b (e,t • v)) d) (N+1) := by
  obtain ⟨unit, inv⟩ := stage_inverse C_6_jet_trunc_ring_hom trunc_germ (G := G) (I := I) N
    (slices.mono fun _ he => ⟨he.1,he.2.1⟩)
  refine ⟨unit, ?_⟩
  intro a b v
  rw [show trialP ((toStage C_6_jet_trunc_ring_hom N).mapMatrix G) a b =
      toStage C_6_jet_trunc_ring_hom N (familyP G I a b) from
    (toStage_familyP N G I inv a b).symm]
  exact represented_radial C_6_jet_trunc_ring_hom trunc_germ eval_weight_of_slices N d (F a b)
    (familyP G I a b) (slices.mono fun _ he => he.2.2 a b) v

/-- The actual joint metric determines its own finite stage. Evaluation gives
the nested directional and amplitude coefficient used in the Section 5 store. -/
theorem S_5_5_marked_metric_weight_readout_v1.metric_weight_readout
    (C_6_jet_trunc_ring_hom : T_6_jet_trunc_ring_hom) (trunc_germ : T_5_5_marked_trunc_germ)
    (space_coeff_analytic : T_5_5_marked_space_coeff_analytic)
    (eval_weight_of_slices : T_5_5_marked_eval_weight_of_slices)
    (toStage_familyP : T_5_5_marked_family_schouten_stage)
    (represents_nativeP : T_5_5_marked_represents_native_schouten)
    (N d : ℕ) (M : MetricFamily) (h : JointMetric M)
    (hd : (M (0,0)).det ≠ 0) (hs : ∀ᶠ p in 𝓝 (0,0), ∀ i j, M p i j = M p j i) :
    let g := (toStage C_6_jet_trunc_ring_hom N).mapMatrix (metricFamilySeries space_coeff_analytic M h)
    IsUnit g.det ∧ ∀ a b v, MvPolynomial.eval v (weight d (trialP g a b)) =
      ampTaylorCoeff (fun e => ampTaylorCoeff (fun t : ℂ => actualP M a b (e,t • v)) d) (N+1) :=
  represented_metric_radial C_6_jet_trunc_ring_hom trunc_germ eval_weight_of_slices toStage_familyP
    N d (metricFamilySeries space_coeff_analytic M h) (inverseFamilySeries space_coeff_analytic M h hd)
    (actualP M) (metric_slices space_coeff_analytic represents_nativeP M h hd hs)

end

/-- Proof: the metric family and its inverse give analytic series families; at each amplitude
near zero their slices represent the actual metric, its inverse and its trace-free Schouten
rows. Truncation is a ring homomorphism, so the truncated inverse is the inverse of the finite
stage, and the finite stage Schouten tensor is the truncation of the family one; the slice
readout then gives the nested coefficient. -/
theorem S_5_5_marked_metric_weight_readout_v1 (h₁ : T_5_5_marked_trunc_germ)
    (h₂ : T_5_5_marked_space_coeff_analytic) (h₃ : T_5_5_marked_eval_weight_of_slices)
    (h₄ : T_5_5_marked_family_schouten_stage) (h₅ : T_5_5_marked_represents_native_schouten)
    (h₆ : T_6_jet_trunc_ring_hom) : T_5_5_marked_metric_weight_readout := by
  unfold T_5_5_marked_metric_weight_readout
  intro N d M h hd hs
  exact S_5_5_marked_metric_weight_readout_v1.metric_weight_readout h₆ h₁ h₂ h₃ h₄ h₅ N d M h hd hs

end ProjectiveTwistorEinsteinGerms.Cards
