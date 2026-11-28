module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_2_gf_normal_formal_metric
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_trunc_ring_hom
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_trunc_of_remainder
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_coeff_trunc_formula
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_jet_coeff_basic
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_a_3_coeff_records_complex
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_2_finite_marked_normal_development
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_2_jet_vanishing_factor
public import ProjectiveTwistorEinsteinGerms.Curvature.MultiParameterNativeJets
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import ProjectiveTwistorEinsteinGerms.Analysis.ActualRadialNormalBridge
public import ProjectiveTwistorEinsteinGerms.Formal.MetricNaturality
public import ProjectiveTwistorEinsteinGerms.Formal.NormalGaussEquivalence
public import Mathlib.Algebra.Algebra.Pi
public import ProjectiveTwistorEinsteinGerms.Formal.ParallelRicci
public import ProjectiveTwistorEinsteinGerms.Analysis.ActualMetricTaylorCurvature
public import ProjectiveTwistorEinsteinGerms.Curvature.GenericAnalyticGeodesic
public import ProjectiveTwistorEinsteinGerms.Analysis.ActualRicciCoordinateNaturality
public import ProjectiveTwistorEinsteinGerms.Analysis.ActualFullJetCoordinateNaturality
public import ProjectiveTwistorEinsteinGerms.Analysis.ActualCoordinateCalculus
public import Mathlib.Tactic.LinearCombination
public import ProjectiveTwistorEinsteinGerms.Analysis.ActualGeodesicNormality
public import ProjectiveTwistorEinsteinGerms.Formal.OriginalCoefficientAlgebra
public import ProjectiveTwistorEinsteinGerms.Analysis.ActualNonlinearMetricPullback
public import ProjectiveTwistorEinsteinGerms.Analysis.ActualMarkedMetricTaylor
public import ProjectiveTwistorEinsteinGerms.Analysis.ActualSpinTaylor
public import ProjectiveTwistorEinsteinGerms.Analysis.ActualTaylorGerm
public import ProjectiveTwistorEinsteinGerms.Curvature.FrameContraction
public import ProjectiveTwistorEinsteinGerms.Curvature.WaveMetricGeometry

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

section JetTruncHelpers

open FixedTangent PlaneWaves CoordinateFields Amplitude Filter
open scoped Topology

theorem S_6_2_gf_normal_formal_metric_v1.amplitudeCoeff_congr_germ (k : ℕ) {f g : ℂ → ℂ}
    (h : f =ᶠ[𝓝 (0 : ℂ)] g) : ampTaylorCoeff f k = ampTaylorCoeff g k := by
  unfold ampTaylorCoeff
  rw [h.iteratedDeriv_eq k]

theorem S_6_2_gf_normal_formal_metric_v1.jetTrunc_congr_germ (N : ℕ) {f g : ℂ → ℂ}
    (h : f =ᶠ[𝓝 (0 : ℂ)] g) : jetTrunc N f = jetTrunc N g := by
  unfold jetTrunc jetTruncPoly
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  rw [amplitudeCoeff_congr_germ k h]

theorem S_6_2_gf_normal_formal_metric_v1.analyticAt_spatial_slice {f : ℂ × Point → ℂ} {ε : ℂ} {x : Point}
    (h : AnalyticAt ℂ f (ε, x)) : AnalyticAt ℂ (fun y => f (ε, y)) x := by
  have hline : AnalyticAt ℂ (fun y : Point => (ε, y)) x :=
    analyticAt_const.prod analyticAt_id
  exact AnalyticAt.comp_of_eq (g := f) (f := fun y => (ε, y)) h hline rfl

theorem S_6_2_gf_normal_formal_metric_v1.spatialTaylorSlice_at_analytic {f : ℂ × Point → ℂ} {ε : ℂ}
    (h : AnalyticAt ℂ (fun x => f (ε, x)) 0) :
    spatialTaylorSlice f ε = ActualSpinTaylor.taylor (fun x => f (ε, x)) h := by
  simp only [spatialTaylorSlice, dite_eq_left h]

end JetTruncHelpers

section FiniteSpatialNormalTaylor

open FixedTangent PlaneWaves CoordinateFields Filter Amplitude
open ActualMetricCovariantSlotCommutator (ordinaryMetricInverse)
open FormalNormalMetric FormalMetricNaturality
open scoped Topology BigOperators

theorem S_6_2_gf_normal_formal_metric_v1.finiteSpatialMetricTaylor_coeff (N : ℕ) (g : ℂ → MetricField)
    (i j : Index) (d : Index →₀ ℕ) :
    MvPowerSeries.coeff d (finiteSpatialMetricTaylor N g i j) =
      jetTrunc N (fun e => MvPowerSeries.coeff d
        (spatialTaylorSlice (fun z => g z.1 z.2 i j) e)) := rfl

private theorem S_6_2_gf_normal_formal_metric_v1.analyticAt_parameter_slice {f : ℂ × Point → ℂ} {x : Point}
    (hf : AnalyticAt ℂ f (0, x)) : AnalyticAt ℂ (fun e => f (e, x)) 0 :=
  hf.comp_of_eq (analyticAt_id.prod analyticAt_const) rfl

/-- Every spatial Taylor coefficient of a jointly analytic representative
is itself an analytic function of the amplitude near zero. -/
theorem S_6_2_gf_normal_formal_metric_v1.spatialTaylorSlice_coeff_analytic (f : ℂ × Point → ℂ)
    (hf : AnalyticAt ℂ f (0, 0)) (d : Index →₀ ℕ) :
    AnalyticAt ℂ (fun e => MvPowerSeries.coeff d (spatialTaylorSlice f e)) 0 := by
  have aux : ∀ n : ℕ, ∀ (a : Index →₀ ℕ), a.degree = n →
      ∀ F : ℂ × Point → ℂ, AnalyticAt ℂ F (0, 0) →
        AnalyticAt ℂ (fun e => MvPowerSeries.coeff a (spatialTaylorSlice F e)) 0 := by
    intro n
    induction n with
    | zero =>
      intro a ha F hF
      obtain rfl := (Finsupp.degree_eq_zero_iff a).mp ha
      have near : Tendsto (fun e : ℂ => (e, (0 : Point))) (𝓝 0) (𝓝 (0, 0)) :=
        (continuous_id.prodMk continuous_const).continuousAt
      apply (analyticAt_parameter_slice hF).congr
      filter_upwards [near.eventually hF.eventually_analyticAt] with e he
      rw [spatialTaylorSlice_at_analytic (analyticAt_spatial_slice he),
        MvPowerSeries.coeff_zero_eq_constantCoeff_apply, ActualSpinTaylor.taylor_value]
    | succ n ih =>
      intro a ha F hF
      have aNonzero : a ≠ 0 := by
        intro eq
        subst a
        simp at ha
      obtain ⟨i, hi⟩ : ∃ i, a i ≠ 0 := by
        by_contra! h
        exact aNonzero (Finsupp.ext fun i => by simpa using h i)
      let b := a - Finsupp.single i 1
      have hb : b + Finsupp.single i 1 = a :=
        tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr hi))
      have hdeg : b.degree = n := by
        have he := congrArg (fun c : Index →₀ ℕ => c.degree) hb
        change (b + Finsupp.single i 1).degree = a.degree at he
        rw [map_add, Finsupp.degree_single, ha] at he
        exact Nat.add_right_cancel he
      let D := MultiParameterNativeJets.coordinatePartial i F
      have hD : AnalyticAt ℂ D (0, 0) := MultiParameterNativeJets.analyticAt_coordinatePartial hF i
      have aD := ih b hdeg D hD
      have nz : ((b i : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (b i)
      have near : Tendsto (fun e : ℂ => (e, (0 : Point))) (𝓝 0) (𝓝 (0, 0)) :=
        (continuous_id.prodMk continuous_const).continuousAt
      apply (aD.div_const (c := (b i : ℂ) + 1)).congr
      filter_upwards [near.eventually hF.eventually_analyticAt,
        near.eventually hD.eventually_analyticAt] with e he hd
      have hSlice := analyticAt_spatial_slice he
      rw [spatialTaylorSlice_at_analytic (analyticAt_spatial_slice hd),
        spatialTaylorSlice_at_analytic hSlice]
      change MvPowerSeries.coeff b (ActualSpinTaylor.taylor
        (coordPartial i (fun y => F (e, y))) _) / ((b i : ℂ) + 1) = _
      rw [ActualSpinTaylor.taylor_coordPartial _ hSlice i, MvPowerSeries.coeff_pderiv, hb,
        mul_div_cancel_right₀ _ nz]
  exact aux d.degree d rfl f hf


end FiniteSpatialNormalTaylor

section GFUnitNaturality

open FixedTangent FormalNormalMetric FormalMetricCurvature FormalMetricNaturality
open FormalOrderedTensorSlots FormalOrderedCovariantJets
open scoped BigOperators

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra ℂ R] [Algebra ℂ S]

/-- The mapped inverse is the inverse of the mapped metric when the determinant is a unit. -/
theorem S_6_2_gf_normal_formal_metric_v1.gfMapMetric_inverse (φ : R →ₐ[ℂ] S) (g : Metric R) (hu : IsUnit g.det) :
    mapMetric φ (FormalNormalMetric.inverse g) = FormalNormalMetric.inverse (mapMetric φ g) := by
  unfold FormalNormalMetric.inverse
  symm
  apply Matrix.inv_eq_left_inv
  rw [← map_mul, Matrix.nonsing_inv_mul g hu, map_one]

theorem S_6_2_gf_normal_formal_metric_v1.gfMapSeries_christoffel (φ : R →ₐ[ℂ] S) (g : Metric R) (hu : IsUnit g.det)
    (i j k : Index) :
    mapSeries φ (christoffel g i j k) = christoffel (mapMetric φ g) i j k := by
  simp only [christoffel, map_sum, map_mul, mapSeries_christoffelLower]
  apply Finset.sum_congr rfl
  intro a _
  have he := congrArg (fun M : Metric S => M i a) (gfMapMetric_inverse φ g hu)
  change mapSeries φ (FormalNormalMetric.inverse g i a) =
    FormalNormalMetric.inverse (mapMetric φ g) i a at he
  rw [he]

theorem S_6_2_gf_normal_formal_metric_v1.gfMapSeries_curvature (φ : R →ₐ[ℂ] S) (g : Metric R) (hu : IsUnit g.det)
    (a b c e : Index) :
    mapSeries φ (curvature g a b c e) = curvature (mapMetric φ g) a b c e := by
  simp only [curvature, map_sub, map_add, map_sum, map_mul, mapSeries_pderiv,
    gfMapSeries_christoffel φ g hu]

theorem S_6_2_gf_normal_formal_metric_v1.gfMapSeries_ricci (φ : R →ₐ[ℂ] S) (g : Metric R) (hu : IsUnit g.det) (b c : Index) :
    mapSeries φ (FormalParallelRicci.ricci g b c) =
      FormalParallelRicci.ricci (mapMetric φ g) b c := by
  simp only [FormalParallelRicci.ricci, map_sum, gfMapSeries_curvature φ g hu]

theorem S_6_2_gf_normal_formal_metric_v1.gfMapSeries_fullCurvature (φ : R →ₐ[ℂ] S) (g : Metric R) (hu : IsUnit g.det)
    (v : Slots 0 → Index) :
    mapSeries φ (fullCurvature g v) = fullCurvature (mapMetric φ g) v := by
  simp only [fullCurvature, map_sum, map_mul, gfMapSeries_curvature φ g hu, mapMetric_apply]

theorem S_6_2_gf_normal_formal_metric_v1.gfMapSeries_ordered_step (φ : R →ₐ[ℂ] S) (g : Metric R) (hu : IsUnit g.det)
    {r : ℕ} (F : FormalOrderedCovariantJets.Tensor R r) (v : Slots (r + 1) → Index) :
    mapSeries φ (step g F v) = step (mapMetric φ g) (fun w => mapSeries φ (F w)) v := by
  simp only [step_apply, map_sub, map_sum, map_mul, mapSeries_pderiv,
    gfMapSeries_christoffel φ g hu]

theorem S_6_2_gf_normal_formal_metric_v1.gfMapSeries_jet (φ : R →ₐ[ℂ] S) (g : Metric R) (hu : IsUnit g.det)
    (T : FormalOrderedCovariantJets.Tensor R 0) (r : ℕ) :
    ∀ v, mapSeries φ (jet g T r v) = jet (mapMetric φ g) (fun w => mapSeries φ (T w)) r v := by
  induction r with
  | zero => intro v; rfl
  | succ r ih =>
      intro v
      rw [jet_succ, jet_succ, gfMapSeries_ordered_step φ g hu]
      rw [show (fun w => mapSeries φ (jet g T r w)) =
        jet (mapMetric φ g) (fun w => mapSeries φ (T w)) r from funext ih]

theorem S_6_2_gf_normal_formal_metric_v1.gfMapSeries_curvatureJet (φ : R →ₐ[ℂ] S) (g : Metric R) (hu : IsUnit g.det)
    (r : ℕ) (v : Slots r → Index) :
    mapSeries φ (curvatureJet g r v) = curvatureJet (mapMetric φ g) r v := by
  have he := gfMapSeries_jet φ g hu (fullCurvature g) r v
  have ht : (fun w => mapSeries φ (fullCurvature g w)) = fullCurvature (mapMetric φ g) :=
    funext (gfMapSeries_fullCurvature φ g hu)
  rw [ht] at he
  exact he

/-- The free-record coordinates of Proposition A.3 commute with any algebra map. -/
theorem S_6_2_gf_normal_formal_metric_v1.gfRecordOver_map (φ : R →ₐ[ℂ] S) (g : Metric R) (hu : IsUnit g.det) (Λ : R)
    (r : ℕ) (p : FiniteCurvature.ProjectionRow r) :
    recordOver (mapMetric φ g) (φ Λ) r p = φ (recordOver g Λ r p) := by
  have hraw : originRawOver (mapMetric φ g) =
      fun w a b c d => φ (originRawOver g w a b c d) := by
    funext w a b c d
    unfold originRawOver
    rw [← gfMapSeries_curvatureJet φ g hu]
    exact MvPowerSeries.constantCoeff_map _ _
  unfold recordOver coefficientMapOver atOrderJetOver
  rw [hraw]
  simp only [map_sub, map_mul, map_sum, AlgHom.commutes]


end GFUnitNaturality

section GFAmplitudeFamily

open FixedTangent PlaneWaves CoordinateFields Filter Amplitude
open ActualMetricCovariantSlotCommutator (ordinaryMetricInverse)
open FormalMetricNaturality
open ActualMarkedMetricTaylor (matrixTaylor)
open MultiParameterNativeJets (coordinatePartial analyticAt_coordinatePartial)
open scoped Topology BigOperators

/-! ## The algebra of amplitude functions analytic at zero -/

def S_6_2_gf_normal_formal_metric_v1.gfAmp : Subalgebra ℂ (ℂ → ℂ) where
  carrier := {f | AnalyticAt ℂ f 0}
  add_mem' := fun hf hg => hf.add hg
  mul_mem' := fun hf hg => hf.mul hg
  algebraMap_mem' := fun _ => analyticAt_const

def S_6_2_gf_normal_formal_metric_v1.gfAmpValue (e : ℂ) : gfAmp →ₐ[ℂ] ℂ :=
  (Pi.evalAlgHom ℂ (fun _ : ℂ => ℂ) e).comp gfAmp.val

theorem S_6_2_gf_normal_formal_metric_v1.gfJetTrunc_const
    (C_6_jet_trunc_ring_hom : T_6_jet_trunc_ring_hom) (N : ℕ) (c : ℂ) :
    jetTrunc N (fun _ => c) = algebraMap ℂ (JetAlgebra N) c :=
  (C_6_jet_trunc_ring_hom N (fun _ => c) (fun _ => c) analyticAt_const analyticAt_const).2.2 c

def S_6_2_gf_normal_formal_metric_v1.gfAmpTrunc
    (C_6_jet_trunc_ring_hom : T_6_jet_trunc_ring_hom) (N : ℕ) : gfAmp →ₐ[ℂ] JetAlgebra N where
  toFun f := jetTrunc N f.val
  map_one' := by
    change jetTrunc N (fun _ => 1) = 1
    rw [(gfJetTrunc_const C_6_jet_trunc_ring_hom), map_one]
  map_zero' := by
    change jetTrunc N (fun _ => 0) = 0
    rw [(gfJetTrunc_const C_6_jet_trunc_ring_hom), map_zero]
  map_add' f g := (C_6_jet_trunc_ring_hom N f.val g.val f.property g.property).1
  map_mul' f g := (C_6_jet_trunc_ring_hom N f.val g.val f.property g.property).2.1
  commutes' c := (gfJetTrunc_const C_6_jet_trunc_ring_hom) N c

/-- The amplitude-scaled numerical label `ε Λ`. -/
def S_6_2_gf_normal_formal_metric_v1.gfAmpLinear (Λ : ℂ) : gfAmp := ⟨fun e => e * Λ, analyticAt_id.fun_mul analyticAt_const⟩

theorem S_6_2_gf_normal_formal_metric_v1.gfAmpTrunc_linear
    (C_6_jet_trunc_ring_hom : T_6_jet_trunc_ring_hom)
    (C_6_jet_trunc_of_remainder : T_6_jet_trunc_of_remainder) (N : ℕ) (Λ : ℂ) :
    (gfAmpTrunc C_6_jet_trunc_ring_hom) N (gfAmpLinear Λ) = generationFormalLambda N Λ := by
  change jetTrunc N (fun e : ℂ => e * Λ) = _
  have key : jetTrunc N (fun e : ℂ => e * Λ) =
      Polynomial.aeval (parameter N) (Polynomial.X * Polynomial.C Λ) := by
    change _ = Polynomial.aeval (AdjoinRoot.root (vanishingPolynomial N)) _
    rw [AdjoinRoot.aeval_eq]
    apply C_6_jet_trunc_of_remainder N _ (fun _ => 0) _ analyticAt_const
    filter_upwards with e
    simp only [Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C, mul_zero, add_zero]
  rw [key, map_mul, Polynomial.aeval_X, Polynomial.aeval_C]
  rfl

theorem S_6_2_gf_normal_formal_metric_v1.gfJetTrunc_sub
    (C_6_jet_trunc_ring_hom : T_6_jet_trunc_ring_hom) (N : ℕ) {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) :
    jetTrunc N (fun e => f e - g e) = jetTrunc N f - jetTrunc N g :=
  map_sub ((gfAmpTrunc C_6_jet_trunc_ring_hom) N) (⟨f, hf⟩ : gfAmp) ⟨g, hg⟩

theorem S_6_2_gf_normal_formal_metric_v1.gfAmp_isUnit (f : gfAmp) (h : ∀ e, f.val e ≠ 0) : IsUnit f := by
  have hf : AnalyticAt ℂ f.val 0 := f.property
  let u : gfAmp := ⟨fun e => (f.val e)⁻¹, hf.inv (h 0)⟩
  refine ⟨⟨f, u, ?_, ?_⟩, rfl⟩
  · apply Subtype.ext
    funext e
    exact mul_inv_cancel₀ (h e)
  · apply Subtype.ext
    funext e
    exact inv_mul_cancel₀ (h e)

/-- The value at zero of a function is read from its amplitude jet. -/
theorem S_6_2_gf_normal_formal_metric_v1.gfValue_of_jetTrunc
    (C_6_jet_coeff_trunc_formula : T_6_jet_coeff_trunc_formula)
    (C_5_jet_coeff_basic : T_5_jet_coeff_basic) (N : ℕ) (f : ℂ → ℂ) (c : ℂ)
    (h : jetTrunc N f = algebraMap ℂ (JetAlgebra N) c) : f 0 = c := by
  have h1 := C_6_jet_coeff_trunc_formula N f 0
  have h2 := (C_5_jet_coeff_basic N).2.2.2.1 c 0
  rw [h] at h1
  rw [h1] at h2
  simpa [ampTaylorCoeff] using h2

theorem S_6_2_gf_normal_formal_metric_v1.gfParameterSlice {f : ℂ × Point → ℂ} {x : Point} (hf : AnalyticAt ℂ f (0, x)) :
    AnalyticAt ℂ (fun e => f (e, x)) 0 :=
  hf.comp_of_eq (analyticAt_id.prod analyticAt_const) rfl

/-! ## Joint analyticity and spatial Taylor series of the actual Ricci tensor -/

theorem S_6_2_gf_normal_formal_metric_v1.gfJointRicci (g : ℂ → MetricField) (u : ℂ × Point)
    (reg : ∀ a b, AnalyticAt ℂ (fun y : ℂ × Point => g y.1 y.2 a b) u)
    (det : (g u.1 u.2).det ≠ 0) (b c : Index) :
    AnalyticAt ℂ (fun y : ℂ × Point => generationRicci (g y.1) y.2 b c) u := by
  have conn := GenericAnalyticGeodesic.analyticAt_connection_joint g reg det
  have raised : ∀ a c' m, AnalyticAt ℂ (fun y : ℂ × Point =>
      raisedCurvature (g y.1) (ordinaryMetricInverse (g y.1)) y.2 a b c' m) u := by
    intro a c' m
    unfold raisedCurvature
    apply ((analyticAt_coordinatePartial (conn b c' m) a).fun_sub
      (analyticAt_coordinatePartial (conn a c' m) b)).fun_add
    apply Finset.analyticAt_fun_sum
    intro n _
    exact ((conn a n m).fun_mul (conn b c' n)).fun_sub ((conn b n m).fun_mul (conn a c' n))
  unfold generationRicci WaveMetricGeometry.ricci
  apply Finset.analyticAt_fun_sum
  intro a _
  apply Finset.analyticAt_fun_sum
  intro d _
  apply (GenericAnalyticGeodesic.analyticAt_inverse_component g reg det a d).fun_mul
  unfold CoordinateFields.curvature
  apply Finset.analyticAt_fun_sum
  intro m _
  exact (reg d m).fun_mul (raised a c m)

/-- The spatial Taylor series of the actual Ricci tensor is the formal Ricci
tensor of the Taylor matrix. -/
theorem S_6_2_gf_normal_formal_metric_v1.gfTaylor_ricci (g : MetricField) (hg : ∀ i j, AnalyticAt ℂ (fun x => g x i j) 0)
    (hd : (g 0).det ≠ 0) (hs : ∀ᶠ x in 𝓝 (0 : Point), ∀ i j, g x i j = g x j i) (b c : Index)
    (ha : AnalyticAt ℂ (fun x => generationRicci g x b c) 0) :
    ActualSpinTaylor.taylor (fun x => generationRicci g x b c) ha =
      FormalParallelRicci.ricci (matrixTaylor g hg) b c := by
  have hinv : ∀ a d, AnalyticAt ℂ (fun x => ordinaryMetricInverse g x a d) 0 :=
    fun a d => AnalyticMatrixInverse.analyticAt_inverse_component g hg hd a d
  have hcur : ∀ a d, AnalyticAt ℂ
      (fun x => CoordinateFields.curvature g (ordinaryMetricInverse g) x a b c d) 0 :=
    fun a d => ActualFullRiemannJets.analyticAt_curvature g 0 hg hd a b c d
  have hterm : ∀ a d, AnalyticAt ℂ (fun x => ordinaryMetricInverse g x a d *
      CoordinateFields.curvature g (ordinaryMetricInverse g) x a b c d) 0 :=
    fun a d => (hinv a d).fun_mul (hcur a d)
  have hrow : ∀ a, AnalyticAt ℂ (fun x => ∑ d : Index, ordinaryMetricInverse g x a d *
      CoordinateFields.curvature g (ordinaryMetricInverse g) x a b c d) 0 :=
    fun a => Finset.univ.analyticAt_fun_sum fun d _ => hterm a d
  have hIT : FormalNormalMetric.inverse (matrixTaylor g hg) * matrixTaylor g hg = 1 :=
    Matrix.nonsing_inv_mul _ (ActualMarkedMetricTaylor.matrixTaylor_det_isUnit g hg hd)
  calc ActualSpinTaylor.taylor (fun x => generationRicci g x b c) ha
      = ∑ a : Index, ActualSpinTaylor.taylor (fun x => ∑ d : Index,
          ordinaryMetricInverse g x a d *
            CoordinateFields.curvature g (ordinaryMetricInverse g) x a b c d) (hrow a) :=
        ActualSpinTaylor.taylor_finset_sum Finset.univ _ hrow
    _ = ∑ a : Index, ∑ d : Index, FormalNormalMetric.inverse (matrixTaylor g hg) a d *
          ∑ m : Index, matrixTaylor g hg d m *
            FormalMetricCurvature.curvature (matrixTaylor g hg) a b c m := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [ActualSpinTaylor.taylor_finset_sum Finset.univ _ (hterm a)]
        refine Finset.sum_congr rfl fun d _ => ?_
        rw [← ActualMetricTaylorCurvature.taylor_inverse_entry g hg hd a d,
          ← ActualMetricTaylorCurvature.taylor_curvature g hg hd hs a b c d]
        exact ActualSpinTaylor.taylor_mul _ _ (hinv a d) (hcur a d)
    _ = ∑ a : Index, FormalMetricCurvature.curvature (matrixTaylor g hg) a b c a := by
        refine Finset.sum_congr rfl fun a _ => ?_
        calc ∑ d : Index, FormalNormalMetric.inverse (matrixTaylor g hg) a d *
              ∑ m : Index, matrixTaylor g hg d m *
                FormalMetricCurvature.curvature (matrixTaylor g hg) a b c m
            = ∑ m : Index, (FormalNormalMetric.inverse (matrixTaylor g hg) * matrixTaylor g hg) a m *
                FormalMetricCurvature.curvature (matrixTaylor g hg) a b c m := by
              simp only [Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul, mul_assoc]
              exact Finset.sum_comm
          _ = FormalMetricCurvature.curvature (matrixTaylor g hg) a b c a := by
              rw [hIT, Finset.sum_eq_single a]
              · rw [Matrix.one_apply_eq, one_mul]
              · intro m _ hm
                rw [Matrix.one_apply_ne' hm, zero_mul]
              · intro h
                exact absurd (Finset.mem_univ a) h
    _ = FormalParallelRicci.ricci (matrixTaylor g hg) b c := rfl

/-! ## The cut-off formal family over amplitude functions -/

open Classical in
/-- The actual spatial Taylor matrices on a disc, and the flat marked series outside it. -/
def S_6_2_gf_normal_formal_metric_v1.gfCutTaylor (g : ℂ → MetricField) (ρ : ℝ) (e : ℂ) : FormalNormalMetric.Metric ℂ :=
  fun i j => if e ∈ Metric.ball (0 : ℂ) ρ then spatialTaylorSlice (fun z => g z.1 z.2 i j) e
    else MvPowerSeries.C (metric i j)

theorem S_6_2_gf_normal_formal_metric_v1.gfCutTaylor_in (g : ℂ → MetricField) {ρ : ℝ} {e : ℂ} (he : e ∈ Metric.ball (0 : ℂ) ρ)
    (i j : Index) :
    gfCutTaylor g ρ e i j = spatialTaylorSlice (fun z => g z.1 z.2 i j) e :=
  ite_eq_left he

theorem S_6_2_gf_normal_formal_metric_v1.gfCutTaylor_matrix (g : ℂ → MetricField) {ρ : ℝ} {e : ℂ}
    (he : e ∈ Metric.ball (0 : ℂ) ρ) (ha : ∀ i j, AnalyticAt ℂ (fun x => g e x i j) 0) :
    gfCutTaylor g ρ e = matrixTaylor (g e) ha := by
  funext i j
  rw [gfCutTaylor_in g he]
  exact spatialTaylorSlice_at_analytic (ha i j)

theorem S_6_2_gf_normal_formal_metric_v1.gfCutTaylor_coeff_analytic (g : ℂ → MetricField) {ρ : ℝ} (hρ : 0 < ρ)
    (hol : ∀ i j, AnalyticAt ℂ (fun z : ℂ × Point => g z.1 z.2 i j) (0, 0))
    (i j : Index) (d : Index →₀ ℕ) :
    AnalyticAt ℂ (fun e => MvPowerSeries.coeff d (gfCutTaylor g ρ e i j)) 0 := by
  apply (spatialTaylorSlice_coeff_analytic _ (hol i j) d).congr
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hρ] with e he
  rw [gfCutTaylor_in g he]

def S_6_2_gf_normal_formal_metric_v1.gfFamily (g : ℂ → MetricField) {ρ : ℝ} (hρ : 0 < ρ)
    (hol : ∀ i j, AnalyticAt ℂ (fun z : ℂ × Point => g z.1 z.2 i j) (0, 0)) :
    FormalNormalMetric.Metric gfAmp :=
  fun i j d => ⟨fun e => MvPowerSeries.coeff d (gfCutTaylor g ρ e i j),
    gfCutTaylor_coeff_analytic g hρ hol i j d⟩

theorem S_6_2_gf_normal_formal_metric_v1.gfFamily_value (g : ℂ → MetricField) {ρ : ℝ} (hρ : 0 < ρ)
    (hol : ∀ i j, AnalyticAt ℂ (fun z : ℂ × Point => g z.1 z.2 i j) (0, 0)) (e : ℂ) :
    mapMetric (gfAmpValue e) (gfFamily g hρ hol) = gfCutTaylor g ρ e := by
  funext i j
  apply MvPowerSeries.ext
  intro d
  rw [mapMetric_apply, MvPowerSeries.coeff_map]
  rfl

theorem S_6_2_gf_normal_formal_metric_v1.gfFamily_trunc
    (C_6_jet_trunc_ring_hom : T_6_jet_trunc_ring_hom) (N : ℕ) (g : ℂ → MetricField) {ρ : ℝ} (hρ : 0 < ρ)
    (hol : ∀ i j, AnalyticAt ℂ (fun z : ℂ × Point => g z.1 z.2 i j) (0, 0)) :
    mapMetric ((gfAmpTrunc C_6_jet_trunc_ring_hom) N) (gfFamily g hρ hol) = finiteSpatialMetricTaylor N g := by
  funext i j
  apply MvPowerSeries.ext
  intro d
  rw [mapMetric_apply, MvPowerSeries.coeff_map, finiteSpatialMetricTaylor_coeff]
  change jetTrunc N (fun e => MvPowerSeries.coeff d (gfCutTaylor g ρ e i j)) = _
  apply jetTrunc_congr_germ N
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hρ] with e he
  rw [gfCutTaylor_in g he]

theorem S_6_2_gf_normal_formal_metric_v1.gfFamily_det_isUnit (g : ℂ → MetricField) {ρ : ℝ} (hρ : 0 < ρ)
    (hol : ∀ i j, AnalyticAt ℂ (fun z : ℂ × Point => g z.1 z.2 i j) (0, 0))
    (good : ∀ e ∈ Metric.ball (0 : ℂ) ρ,
      (∀ i j, AnalyticAt ℂ (fun x => g e x i j) 0) ∧ (g e 0).det ≠ 0) :
    IsUnit (gfFamily g hρ hol).det := by
  apply MvPowerSeries.isUnit_iff_constantCoeff.mpr
  rw [RingHom.map_det]
  apply gfAmp_isUnit
  intro e
  have key := RingHom.map_det (gfAmpValue e : gfAmp →+* ℂ)
    ((MvPowerSeries.constantCoeff : MvPowerSeries Index gfAmp →+* gfAmp).mapMatrix
      (gfFamily g hρ hol))
  have hm : (gfAmpValue e : gfAmp →+* ℂ).mapMatrix
      ((MvPowerSeries.constantCoeff : MvPowerSeries Index gfAmp →+* gfAmp).mapMatrix
        (gfFamily g hρ hol)) =
      (MvPowerSeries.constantCoeff : MvPowerSeries Index ℂ →+* ℂ).mapMatrix (gfCutTaylor g ρ e) := by
    rw [← gfFamily_value g hρ hol e]
    ext i j
    exact (MvPowerSeries.constantCoeff_map (gfAmpValue e).toRingHom (gfFamily g hρ hol i j)).symm
  change (gfAmpValue e : gfAmp →+* ℂ)
    ((MvPowerSeries.constantCoeff : MvPowerSeries Index gfAmp →+* gfAmp).mapMatrix
      (gfFamily g hρ hol)).det ≠ 0
  rw [key, hm]
  by_cases he : e ∈ Metric.ball (0 : ℂ) ρ
  · rw [gfCutTaylor_matrix g he (good e he).1, ActualMarkedMetricTaylor.matrixTaylor_value]
    exact (good e he).2
  · have hflat : (MvPowerSeries.constantCoeff : MvPowerSeries Index ℂ →+* ℂ).mapMatrix
        (gfCutTaylor g ρ e) = metric := by
      ext i j
      change MvPowerSeries.constantCoeff (gfCutTaylor g ρ e i j) = metric i j
      rw [show gfCutTaylor g ρ e i j = MvPowerSeries.C (metric i j) from ite_eq_right he,
        MvPowerSeries.constantCoeff_C]
    rw [hflat]
    exact isUnit_iff_ne_zero.mp (Matrix.isUnit_det_of_right_inverse metric_mul_self)

/-- A disc of amplitudes on which every slice is analytic, nondegenerate and symmetric
at the mark, and has an analytic Ricci tensor. -/
theorem S_6_2_gf_normal_formal_metric_v1.gfGoodBall (g : ℂ → MetricField)
    (hol : ∀ i j, AnalyticAt ℂ (fun z : ℂ × Point => g z.1 z.2 i j) (0, 0))
    (symm : ∀ᶠ z in 𝓝 ((0 : ℂ), (0 : Point)), ∀ i j, g z.1 z.2 i j = g z.1 z.2 j i)
    (unit : (g 0 0).det ≠ 0) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ e ∈ Metric.ball (0 : ℂ) ρ,
      (∀ i j, AnalyticAt ℂ (fun x => g e x i j) 0) ∧ (g e 0).det ≠ 0 ∧
      (∀ᶠ x in 𝓝 (0 : Point), ∀ i j, g e x i j = g e x j i) ∧
      ∀ b c, AnalyticAt ℂ (fun x => generationRicci (g e) x b c) 0 := by
  have live : ∀ᶠ z in 𝓝 ((0 : ℂ), (0 : Point)),
      ∀ i j, AnalyticAt ℂ (fun u : ℂ × Point => g u.1 u.2 i j) z :=
    Filter.eventually_all.mpr fun i => Filter.eventually_all.mpr fun j =>
      (hol i j).eventually_analyticAt
  have nearUnit : ∀ᶠ z in 𝓝 ((0 : ℂ), (0 : Point)), (g z.1 z.2).det ≠ 0 :=
    (AnalyticMatrixInverse.analyticAt_det (fun z : ℂ × Point => g z.1 z.2) hol).continuousAt.eventually_ne
      unit
  obtain ⟨r, hr, box⟩ := Metric.eventually_nhds_iff.mp (live.and (symm.and nearUnit))
  have good (e : ℂ) (he : e ∈ Metric.ball (0 : ℂ) r) (x : Point)
      (hx : x ∈ Metric.ball (0 : Point) r) :=
    box (y := (e, x)) (by
      rw [Prod.dist_eq]
      exact max_lt he hx)
  refine ⟨r, hr, fun e he => ?_⟩
  have z0 := good e he 0 (Metric.mem_ball_self hr)
  refine ⟨fun i j => analyticAt_spatial_slice (z0.1 i j), z0.2.2, ?_,
    fun b c => analyticAt_spatial_slice (gfJointRicci g (e, 0) z0.1 z0.2.2 b c)⟩
  filter_upwards [Metric.ball_mem_nhds (0 : Point) hr] with x hx
  exact (good e he x hx).2.1

/-- If `φ = ε^{N+1} Q` near the origin with `Q` jointly analytic, every spatial
Taylor coefficient of `φ` has vanishing amplitude jet. -/
theorem S_6_2_gf_normal_formal_metric_v1.gfJetTrunc_slice_factor
    (C_6_jet_trunc_of_remainder : T_6_jet_trunc_of_remainder) (N : ℕ) (φ Q : ℂ × Point → ℂ) (hQ : AnalyticAt ℂ Q (0, 0))
    (hφ : ∀ᶠ u in 𝓝 ((0 : ℂ), (0 : Point)), φ u = u.1 ^ (N + 1) * Q u) (d : Index →₀ ℕ) :
    jetTrunc N (fun e => MvPowerSeries.coeff d (spatialTaylorSlice φ e)) = 0 := by
  obtain ⟨r, hr, box⟩ := Metric.eventually_nhds_iff.mp (hφ.and hQ.eventually_analyticAt)
  have good (e : ℂ) (he : e ∈ Metric.ball (0 : ℂ) r) (x : Point)
      (hx : x ∈ Metric.ball (0 : Point) r) :=
    box (y := (e, x)) (by
      rw [Prod.dist_eq]
      exact max_lt he hx)
  have slice : ∀ᶠ e in 𝓝 (0 : ℂ), MvPowerSeries.coeff d (spatialTaylorSlice φ e) =
      Polynomial.eval e 0 + e ^ (N + 1) * MvPowerSeries.coeff d (spatialTaylorSlice Q e) := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hr] with e he
    have near : ∀ᶠ x in 𝓝 (0 : Point), x ∈ Metric.ball (0 : Point) r :=
      Metric.ball_mem_nhds 0 hr
    have aQ : AnalyticAt ℂ (fun x => Q (e, x)) 0 :=
      analyticAt_spatial_slice (good e he 0 (Metric.mem_ball_self hr)).2
    have eqφ : (fun x => φ (e, x)) =ᶠ[𝓝 (0 : Point)] fun x => e ^ (N + 1) * Q (e, x) :=
      near.mono fun x hx => (good e he x hx).1
    have aP : AnalyticAt ℂ (fun x => e ^ (N + 1) * Q (e, x)) 0 := analyticAt_const.fun_mul aQ
    have aφ : AnalyticAt ℂ (fun x => φ (e, x)) 0 := aP.congr eqφ.symm
    have hm := ActualSpinTaylor.taylor_mul (fun _ : Point => e ^ (N + 1)) (fun x => Q (e, x))
      analyticAt_const aQ
    rw [ActualSpinTaylor.taylor_constant] at hm
    rw [spatialTaylorSlice_at_analytic aφ, spatialTaylorSlice_at_analytic aQ,
      ActualSpinTaylor.taylor_germ_eq _ _ aφ aP eqφ, Polynomial.eval_zero, zero_add]
    change MvPowerSeries.coeff d (ActualSpinTaylor.taylor
      ((fun _ : Point => e ^ (N + 1)) * fun x => Q (e, x)) (analyticAt_const.mul aQ)) = _
    rw [hm, MvPowerSeries.coeff_C_mul]
  have key := C_6_jet_trunc_of_remainder N (fun e => MvPowerSeries.coeff d (spatialTaylorSlice φ e))
    (fun e => MvPowerSeries.coeff d (spatialTaylorSlice Q e)) 0
    (spatialTaylorSlice_coeff_analytic Q hQ d) slice
  rw [key, map_zero]

/-- The formal Einstein equation over `A_N` from an amplitude factor of the actual residual. -/
theorem S_6_2_gf_normal_formal_metric_v1.gfFormalEinstein
    (C_6_jet_trunc_ring_hom : T_6_jet_trunc_ring_hom)
    (C_6_jet_trunc_of_remainder : T_6_jet_trunc_of_remainder) (N : ℕ) (Λ : ℂ) (g : ℂ → MetricField)
    (hol : ∀ i j, AnalyticAt ℂ (fun z : ℂ × Point => g z.1 z.2 i j) (0, 0))
    (symm : ∀ᶠ z in 𝓝 ((0 : ℂ), (0 : Point)), ∀ i j, g z.1 z.2 i j = g z.1 z.2 j i)
    (unit : (g 0 0).det ≠ 0)
    (factor : ∀ b c, ∃ Q : ℂ × Point → ℂ, AnalyticAt ℂ Q (0, 0) ∧
      ∀ᶠ u in 𝓝 ((0 : ℂ), (0 : Point)),
        generationRicci (g u.1) u.2 b c - (u.1 * Λ) * g u.1 u.2 b c = u.1 ^ (N + 1) * Q u)
    (b c : Index) :
    FormalParallelRicci.ricci (finiteSpatialMetricTaylor N g) b c =
      MvPowerSeries.C (generationFormalLambda N Λ) * finiteSpatialMetricTaylor N g b c := by
  obtain ⟨ρ, hρ, good⟩ := gfGoodBall g hol symm unit
  have hu : IsUnit (gfFamily g hρ hol).det :=
    gfFamily_det_isUnit g hρ hol fun e he => ⟨(good e he).1, (good e he).2.1⟩
  obtain ⟨Q, hQ, hφ⟩ := factor b c
  have zero : mapSeries ((gfAmpTrunc C_6_jet_trunc_ring_hom) N)
      (FormalParallelRicci.ricci (gfFamily g hρ hol) b c -
        MvPowerSeries.C (gfAmpLinear Λ) * gfFamily g hρ hol b c) = 0 := by
    apply MvPowerSeries.ext
    intro d
    rw [MvPowerSeries.coeff_map, MvPowerSeries.coeff_zero]
    change jetTrunc N (MvPowerSeries.coeff d (FormalParallelRicci.ricci (gfFamily g hρ hol) b c -
      MvPowerSeries.C (gfAmpLinear Λ) * gfFamily g hρ hol b c)).val = 0
    have hgerm : (MvPowerSeries.coeff d (FormalParallelRicci.ricci (gfFamily g hρ hol) b c -
        MvPowerSeries.C (gfAmpLinear Λ) * gfFamily g hρ hol b c)).val =ᶠ[𝓝 (0 : ℂ)]
        fun e => MvPowerSeries.coeff d (spatialTaylorSlice
          (fun u : ℂ × Point => generationRicci (g u.1) u.2 b c - (u.1 * Λ) * g u.1 u.2 b c) e) := by
      filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hρ] with e he
      obtain ⟨ha, hd, hs, hr⟩ := good e he
      have hv : mapMetric (gfAmpValue e) (gfFamily g hρ hol) = gfCutTaylor g ρ e :=
        gfFamily_value g hρ hol e
      have hLe : gfAmpValue e (gfAmpLinear Λ) = e * Λ := rfl
      have hmap : mapSeries (gfAmpValue e) (FormalParallelRicci.ricci (gfFamily g hρ hol) b c -
          MvPowerSeries.C (gfAmpLinear Λ) * gfFamily g hρ hol b c) =
          FormalParallelRicci.ricci (gfCutTaylor g ρ e) b c -
            MvPowerSeries.C (e * Λ) * gfCutTaylor g ρ e b c := by
        rw [map_sub, map_mul, mapSeries_C, gfMapSeries_ricci _ _ hu,
          ← mapMetric_apply (gfAmpValue e) (gfFamily g hρ hol) b c, hv, hLe]
      have aφ : AnalyticAt ℂ (fun x => generationRicci (g e) x b c - (e * Λ) * g e x b c) 0 :=
        (hr b c).fun_sub (analyticAt_const.fun_mul (ha b c))
      have hslice : spatialTaylorSlice
          (fun u : ℂ × Point => generationRicci (g u.1) u.2 b c - (u.1 * Λ) * g u.1 u.2 b c) e =
          ActualSpinTaylor.taylor (fun x => generationRicci (g e) x b c - (e * Λ) * g e x b c) aφ :=
        spatialTaylorSlice_at_analytic aφ
      have e1 := ActualSpinTaylor.taylor_sub (fun x => generationRicci (g e) x b c)
        (fun x => (e * Λ) * g e x b c) (hr b c) (analyticAt_const.fun_mul (ha b c))
      have e2 := ActualSpinTaylor.taylor_mul (fun _ : Point => e * Λ) (fun x => g e x b c)
        analyticAt_const (ha b c)
      rw [ActualSpinTaylor.taylor_constant] at e2
      have e3 : ActualSpinTaylor.taylor (fun x => generationRicci (g e) x b c - (e * Λ) * g e x b c) aφ =
          ActualSpinTaylor.taylor (fun x => generationRicci (g e) x b c) (hr b c) -
            MvPowerSeries.C (e * Λ) * ActualSpinTaylor.taylor (fun x => g e x b c) (ha b c) := by
        rw [← e2]
        exact e1
      have hc : (gfAmpValue e).toRingHom (MvPowerSeries.coeff d
          (FormalParallelRicci.ricci (gfFamily g hρ hol) b c -
            MvPowerSeries.C (gfAmpLinear Λ) * gfFamily g hρ hol b c)) =
          MvPowerSeries.coeff d (mapSeries (gfAmpValue e)
            (FormalParallelRicci.ricci (gfFamily g hρ hol) b c -
              MvPowerSeries.C (gfAmpLinear Λ) * gfFamily g hρ hol b c)) := by
        rw [MvPowerSeries.coeff_map]
      change (gfAmpValue e).toRingHom (MvPowerSeries.coeff d
        (FormalParallelRicci.ricci (gfFamily g hρ hol) b c -
          MvPowerSeries.C (gfAmpLinear Λ) * gfFamily g hρ hol b c)) = _
      rw [hc, hmap, hslice, e3, gfCutTaylor_matrix g he ha,
        gfTaylor_ricci (g e) ha hd hs b c (hr b c)]
      rfl
    rw [jetTrunc_congr_germ N hgerm]
    exact (gfJetTrunc_slice_factor C_6_jet_trunc_of_remainder) N _ Q hQ hφ d
  rw [← (gfFamily_trunc C_6_jet_trunc_ring_hom) N g hρ hol, ← (gfAmpTrunc_linear C_6_jet_trunc_ring_hom C_6_jet_trunc_of_remainder) N Λ, ← gfMapSeries_ricci _ _ hu,
    ← mapSeries_C, mapMetric_apply, ← map_mul]
  rw [map_sub] at zero
  exact sub_eq_zero.mp zero

/-- The formal free record over `A_N` is the amplitude jet of the literal germ record. -/
theorem S_6_2_gf_normal_formal_metric_v1.gfActualTaylorGermRecords
    (C_a_3_coeff_records_complex : T_a_3_coeff_records_complex) (g : MetricField) (hg : ∀ i j, AnalyticAt ℂ (fun x => g x i j) 0)
    (det : (g 0).det ≠ 0) (symm : ∀ᶠ x in 𝓝 (0 : Point), ∀ i j, g x i j = g x j i) (Λ : ℂ) :
    FreeRecordsOver (matrixTaylor g hg) Λ (fun r => germRecordPair Λ g r) := by
  apply (C_a_3_coeff_records_complex _ Λ _).2
  intro r
  unfold germRecordPair ActualPointMarkedScalarProjection.framedFamily
  apply congrArg (FiniteCurvature.sourceProjection r Λ)
  apply congrArg TensorCurvature.rawOfFamily
  funext s
  apply congrArg (TensorCurvature.tensor (r := s))
  funext v a b c d
  rw [← ActualMetricTaylorCurvature.taylor_riemannJet g hg det symm, ActualSpinTaylor.taylor_value]
  simp [FrameContraction.transform_identity]

theorem S_6_2_gf_normal_formal_metric_v1.gfFormalRecords
    (C_6_jet_trunc_ring_hom : T_6_jet_trunc_ring_hom)
    (C_6_jet_trunc_of_remainder : T_6_jet_trunc_of_remainder)
    (C_a_3_coeff_records_complex : T_a_3_coeff_records_complex) (N : ℕ) (Λ : ℂ) (g : ℂ → MetricField)
    (hol : ∀ i j, AnalyticAt ℂ (fun z : ℂ × Point => g z.1 z.2 i j) (0, 0))
    (symm : ∀ᶠ z in 𝓝 ((0 : ℂ), (0 : Point)), ∀ i j, g z.1 z.2 i j = g z.1 z.2 j i)
    (unit : (g 0 0).det ≠ 0) (r : ℕ) (u : FiniteCurvature.ProjectionRow r) :
    recordOver (finiteSpatialMetricTaylor N g) (generationFormalLambda N Λ) r u =
      jetTrunc N (fun e => FormalOriginalCompletedCurvature.originalAssignment
        (fun j => germRecordPair (e * Λ) (g e) j) (e * Λ) (.inr ⟨r, u⟩)) := by
  obtain ⟨ρ, hρ, good⟩ := gfGoodBall g hol symm unit
  have hu : IsUnit (gfFamily g hρ hol).det :=
    gfFamily_det_isUnit g hρ hol fun e he => ⟨(good e he).1, (good e he).2.1⟩
  rw [← (gfFamily_trunc C_6_jet_trunc_ring_hom) N g hρ hol, ← (gfAmpTrunc_linear C_6_jet_trunc_ring_hom C_6_jet_trunc_of_remainder) N Λ, gfRecordOver_map _ _ hu]
  change jetTrunc N (recordOver (gfFamily g hρ hol) (gfAmpLinear Λ) r u).val = _
  apply jetTrunc_congr_germ N
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hρ] with e he
  obtain ⟨ha, hd, hs, -⟩ := good e he
  change gfAmpValue e (recordOver (gfFamily g hρ hol) (gfAmpLinear Λ) r u) = _
  rw [← gfRecordOver_map _ _ hu, gfFamily_value, gfCutTaylor_matrix g he ha]
  exact (gfActualTaylorGermRecords C_a_3_coeff_records_complex) (g e) ha hd hs (e * Λ) r u


end GFAmplitudeFamily

section GFNormalFormalMetric

open FixedTangent PlaneWaves CoordinateFields Filter Amplitude
open ActualMetricCovariantSlotCommutator (ordinaryMetricInverse)
open ActualNonlinearMetricPullback (jacobian pullback)
open ActualMarkedMetricTaylor (matrixTaylor)
open MultiParameterNativeJets (coordinatePartial analyticAt_coordinatePartial)
open scoped Topology BigOperators

/-- The raw metric developed by the coordinate map `χ` at each amplitude. -/
def S_6_2_gf_normal_formal_metric_v1.gfDevelopedMetric (g : ℂ → MetricField) (χ : ℂ × Point → Point) : ℂ → MetricField :=
  fun e => pullback (fun x => χ (e, x)) (g e)

/-- The amplitude-factor of the developed Ricci residual. -/
def S_6_2_gf_normal_formal_metric_v1.gfRicciFactor (χ : ℂ × Point → Point) (Q : Index → Index → ℂ × Point → ℂ) (b c : Index) :
    ℂ × Point → ℂ :=
  fun u => ∑ j : Index, ∑ k : Index,
    (coordinatePartial b (fun z : ℂ × Point => χ z j) u *
      coordinatePartial c (fun z : ℂ × Point => χ z k) u) * Q j k (u.1, χ u)

theorem S_6_2_gf_normal_formal_metric_v1.gfGermRecordPair_congr (Λ : ℂ) (g h : MetricField)
    (hj : ∀ r, ActualFullRiemannJets.riemannJet g r 0 = ActualFullRiemannJets.riemannJet h r 0)
    (r : ℕ) : germRecordPair Λ g r = germRecordPair Λ h r := by
  unfold germRecordPair ActualPointMarkedScalarProjection.framedFamily
  simp only [hj]

theorem S_6_2_gf_normal_formal_metric_v1.gfAssign_plus (V : Spinor.FreeLists ℂ) (Λ : ℂ) (r : ℕ) (k : Fin (r + 4 + 1) × Fin (r + 1)) :
    FormalOriginalCompletedCurvature.originalAssignment V Λ (.inr ⟨r, 0, k⟩) =
      residuePlusComp r (V r).1 k.1 k.2 := by
  unfold residuePlusComp
  rw [dite_eq_left ⟨k.1.is_le, k.2.is_le⟩]
  rfl

theorem S_6_2_gf_normal_formal_metric_v1.gfAssign_minus (V : Spinor.FreeLists ℂ) (Λ : ℂ) (r : ℕ) (k : Fin (r + 4 + 1) × Fin (r + 1)) :
    FormalOriginalCompletedCurvature.originalAssignment V Λ (.inr ⟨r, 1, k⟩) =
      residueMinusComp r (V r).2 k.2 k.1 := by
  unfold residueMinusComp
  rw [dite_eq_left ⟨k.2.is_le, k.1.is_le⟩]
  rfl

/-- The finite marked normal formal metric of a finite raw metric. Its mark,
geodesic normality, Einstein equation and both free records over `A_N` are
derived from the raw data; its coefficients are the amplitude jets of the
actual spatial Taylor matrices of the developed metric. -/
theorem S_6_2_gf_normal_formal_metric_v1.gfNormalFormalMetric
    (C_6_jet_trunc_ring_hom : T_6_jet_trunc_ring_hom)
    (C_6_jet_trunc_of_remainder : T_6_jet_trunc_of_remainder)
    (C_6_jet_coeff_trunc_formula : T_6_jet_coeff_trunc_formula)
    (C_5_jet_coeff_basic : T_5_jet_coeff_basic)
    (C_a_3_coeff_records_complex : T_a_3_coeff_records_complex)
    (finiteMarkedNormalDevelopment : T_6_2_finite_marked_normal_development)
    (jet_vanishing_factor : T_6_2_jet_vanishing_factor) (N : ℕ) (Λ : ℂ) (U : OriginalInputRep) (g : ℂ → MetricField)
    (hol : ∀ i j, AnalyticAt ℂ (fun z : ℂ × Point => g z.1 z.2 i j) (0, 0))
    (symm : ∀ᶠ z in 𝓝 ((0 : ℂ), (0 : Point)), ∀ i j, g z.1 z.2 i j = g z.1 z.2 j i)
    (mark : ∀ i j, jetTrunc N (fun e => g e 0 i j) = metricOver (JetAlgebra N) i j)
    (ein : ∀ᶠ y in 𝓝 (0 : Point), ∀ b c : Index,
      jetTrunc N (fun e => generationRicci (g e) y b c) =
        jetTrunc N (fun e => (e * Λ) * g e y b c))
    (plus : ∀ r a₁ j : ℕ,
      jetTrunc N (fun e => residuePlusComp r (germPlusRecord (e * Λ) (g e) r) a₁ j) =
        parameter N * algebraMap ℂ _ (residuePlusComp r (generationPlus U r) a₁ j))
    (minus : ∀ r a₁ j : ℕ,
      jetTrunc N (fun e => residueMinusComp r (germMinusRecord (e * Λ) (g e) r) a₁ j) =
        parameter N * algebraMap ℂ _ (residueMinusComp r (generationMinus U r) a₁ j)) :
    ∃ χ ψ : ℂ × Point → Point,
      AnalyticAt ℂ χ (0, 0) ∧ AnalyticAt ℂ ψ (0, 0) ∧
      (∀ᶠ e in 𝓝 (0 : ℂ), χ (e, 0) = 0 ∧ ψ (e, 0) = 0 ∧
        HasFDerivAt (fun x => χ (e, x)) (ContinuousLinearMap.id ℂ Point) 0 ∧
        HasFDerivAt (fun x => ψ (e, x)) (ContinuousLinearMap.id ℂ Point) 0) ∧
      (∀ᶠ z in 𝓝 ((0 : ℂ), (0 : Point)), ψ (z.1, χ z) = z.2 ∧ χ (z.1, ψ z) = z.2) ∧
      (∀ᶠ z in 𝓝 ((0 : ℂ), (0 : Point)),
        let γ := fun t : ℂ => χ (z.1, t • z.2)
        HasDerivAt (deriv γ) (fun m => -(∑ a : Index, ∑ b : Index,
          connection (g z.1) (ordinaryMetricInverse (g z.1)) (χ z) a b m *
            deriv γ 1 a * deriv γ 1 b)) 1) ∧
      let G := fun e => pullback (fun x => χ (e, x)) (g e)
      IsFiniteGenerationMetric N Λ U (finiteSpatialMetricTaylor N G) ∧
      ∀ i j d, ∃ H : ℂ → FormalNormalMetric.Metric ℂ,
        (∀ᶠ e in 𝓝 (0 : ℂ), ∃ h, H e = ActualMarkedMetricTaylor.matrixTaylor (G e) h) ∧
        MvPowerSeries.coeff d (finiteSpatialMetricTaylor N G i j) =
          jetTrunc N (fun e => MvPowerSeries.coeff d (H e i j)) := by
  -- the raw metric is the flat marked metric at amplitude zero
  have unit : (g 0 0).det ≠ 0 := by
    have h0 : g 0 0 = metric := by
      ext i j
      exact (gfValue_of_jetTrunc C_6_jet_coeff_trunc_formula C_5_jet_coeff_basic) N (fun e => g e 0 i j) (metric i j) (mark i j)
    rw [h0]
    exact isUnit_iff_ne_zero.mp (Matrix.isUnit_det_of_right_inverse metric_mul_self)
  obtain ⟨χ, ψ, aχ, aψ, init, inverse, radial, holG, markedG, normalG⟩ :=
    finiteMarkedNormalDevelopment N g hol symm unit mark
  have c0 : χ (0, 0) = 0 := init.self_of_nhds.1
  have sourceT : Tendsto (fun z : ℂ × Point => (z.1, χ z)) (𝓝 ((0 : ℂ), (0 : Point)))
      (𝓝 ((0 : ℂ), (0 : Point))) := by
    simpa only [c0] using (analyticAt_fst.prod aχ).continuousAt.tendsto
  have live : ∀ᶠ z in 𝓝 ((0 : ℂ), (0 : Point)),
      ∀ i j, AnalyticAt ℂ (fun u : ℂ × Point => g u.1 u.2 i j) z :=
    Filter.eventually_all.mpr fun i => Filter.eventually_all.mpr fun j =>
      (hol i j).eventually_analyticAt
  -- the developed metric: symmetry and its value at the mark
  have symmG : ∀ᶠ z in 𝓝 ((0 : ℂ), (0 : Point)),
      ∀ i j, gfDevelopedMetric g χ z.1 z.2 i j = gfDevelopedMetric g χ z.1 z.2 j i :=
    (sourceT.eventually symm).mono fun z hz =>
      ActualNonlinearMetricPullback.pullback_symmetric_at (fun x => χ (z.1, x)) (g z.1) z.2 hz
  have gram0 : gfDevelopedMetric g χ 0 0 = g 0 0 := by
    have hJ : jacobian (fun x => χ (0, x)) 0 = 1 := by
      unfold jacobian
      rw [init.self_of_nhds.2.2.1.fderiv]
      exact LinearMap.toMatrix'_id
    simp only [gfDevelopedMetric, pullback, hJ, c0, Matrix.transpose_one, Matrix.one_mul,
      Matrix.mul_one]
  have unitG : (gfDevelopedMetric g χ 0 0).det ≠ 0 := by
    rw [gram0]
    exact unit
  have holG' : ∀ i j, AnalyticAt ℂ (fun z : ℂ × Point => gfDevelopedMetric g χ z.1 z.2 i j) (0, 0) :=
    holG
  have detG : ∀ᶠ z in 𝓝 ((0 : ℂ), (0 : Point)), (gfDevelopedMetric g χ z.1 z.2).det ≠ 0 :=
    (AnalyticMatrixInverse.analyticAt_det (fun z : ℂ × Point => gfDevelopedMetric g χ z.1 z.2)
      holG').continuousAt.eventually_ne unitG
  -- the raw Ricci residual carries the factor ε^{N+1}
  have hcg : ∀ j k, AnalyticAt ℂ (fun u : ℂ × Point => (u.1 * Λ) * g u.1 u.2 j k) (0, 0) :=
    fun j k => (analyticAt_fst.fun_mul analyticAt_const).fun_mul (hol j k)
  have hψ : ∀ j k, AnalyticAt ℂ (fun u : ℂ × Point =>
      generationRicci (g u.1) u.2 j k - (u.1 * Λ) * g u.1 u.2 j k) (0, 0) := fun j k =>
    (gfJointRicci g (0, 0) hol unit j k).fun_sub (hcg j k)
  have line : Tendsto (fun y : Point => ((0 : ℂ), y)) (𝓝 0) (𝓝 ((0 : ℂ), (0 : Point))) :=
    (continuousAt_const.prodMk continuousAt_id).tendsto
  have jetZero : ∀ j k, ∀ᶠ y in 𝓝 (0 : Point),
      jetTrunc N (fun e => generationRicci (g e) y j k - (e * Λ) * g e y j k) = 0 := by
    intro j k
    filter_upwards [ein,
      line.eventually (gfJointRicci g (0, 0) hol unit j k).eventually_analyticAt,
      line.eventually (hcg j k).eventually_analyticAt] with y hy hr hc
    have h1 : AnalyticAt ℂ (fun e => generationRicci (g e) y j k) 0 := gfParameterSlice hr
    have h2 : AnalyticAt ℂ (fun e => (e * Λ) * g e y j k) 0 := gfParameterSlice hc
    rw [(gfJetTrunc_sub C_6_jet_trunc_ring_hom) N h1 h2, hy j k, sub_self]
  have fac : ∀ j k, ∃ Q : ℂ × Point → ℂ, AnalyticAt ℂ Q (0, 0) ∧
      ∀ᶠ q in 𝓝 ((0 : ℂ), (0 : Point)),
        generationRicci (g q.1) q.2 j k - (q.1 * Λ) * g q.1 q.2 j k = q.1 ^ (N + 1) * Q q :=
    fun j k => jet_vanishing_factor N _ (hψ j k) (jetZero j k)
  choose Q hQ hQe using fac
  -- the developed Ricci residual carries the same factor
  have Jc : ∀ p a : Index, AnalyticAt ℂ (coordinatePartial a (fun z : ℂ × Point => χ z p)) (0, 0) :=
    fun p a => analyticAt_coordinatePartial (analyticAt_pi_iff.mp aχ p) a
  have hQc : ∀ j k, AnalyticAt ℂ (fun u : ℂ × Point => Q j k (u.1, χ u)) (0, 0) := fun j k =>
    (hQ j k).comp_of_eq (analyticAt_fst.prod aχ) (Prod.ext rfl c0)
  have hQp : ∀ b c, AnalyticAt ℂ (gfRicciFactor χ Q b c) (0, 0) := by
    intro b c
    unfold gfRicciFactor
    apply Finset.analyticAt_fun_sum
    intro j _
    apply Finset.analyticAt_fun_sum
    intro k _
    exact ((Jc j b).fun_mul (Jc k c)).fun_mul (hQc j k)
  have facG : ∀ b c, ∀ᶠ u in 𝓝 ((0 : ℂ), (0 : Point)),
      generationRicci (gfDevelopedMetric g χ u.1) u.2 b c -
          (u.1 * Λ) * gfDevelopedMetric g χ u.1 u.2 b c =
        u.1 ^ (N + 1) * gfRicciFactor χ Q b c u := by
    intro b c
    filter_upwards [aχ.eventually_analyticAt, sourceT.eventually live,
      sourceT.eventually symm.eventually_nhds, detG,
      sourceT.eventually (Filter.eventually_all.mpr fun j =>
        Filter.eventually_all.mpr fun k => hQe j k)] with u hχu hgu hsu hdu hfu
    obtain ⟨e, x⟩ := u
    have hχx : AnalyticAt ℂ (fun x' => χ (e, x')) x :=
      AnalyticAt.comp (g := χ) (f := fun x' : Point => (e, x')) hχu
        (analyticAt_const.prod analyticAt_id)
    have hgx : ∀ p q, AnalyticAt ℂ (fun y => g e y p q) (χ (e, x)) :=
      fun p q => analyticAt_spatial_slice (hgu p q)
    have hsx : ∀ᶠ y in 𝓝 (χ (e, x)), ∀ p q, g e y p q = g e y q p := by
      have t : Tendsto (fun y : Point => (e, y)) (𝓝 (χ (e, x))) (𝓝 (e, χ (e, x))) :=
        (continuousAt_const.prodMk continuousAt_id).tendsto
      exact t.eventually hsu
    have hdx : (pullback (fun x' => χ (e, x')) (g e) x).det ≠ 0 := hdu
    have hR := ActualRicciCoordinateNaturality.ricci_pullback (fun x' => χ (e, x')) (g e) x
      hχx hgx hsx hdx b c
    have hE := ActualRicciCoordinateNaturality.pullback_entry (fun x' => χ (e, x')) (g e) x b c
    have hJ : ∀ p a, jacobian (fun x' => χ (e, x')) x p a =
        coordinatePartial a (fun z : ℂ × Point => χ z p) (e, x) :=
      fun p a => ActualCoordinateCalculus.jacobian_eq_partial _ _ hχx.differentiableAt p a
    have hF : ∀ j k, WaveMetricGeometry.ricci (g e) (ordinaryMetricInverse (g e)) (χ (e, x)) j k -
        (e * Λ) * g e (χ (e, x)) j k = e ^ (N + 1) * Q j k (e, χ (e, x)) := hfu
    change WaveMetricGeometry.ricci (pullback (fun x' => χ (e, x')) (g e))
        (ordinaryMetricInverse (pullback (fun x' => χ (e, x')) (g e))) x b c -
          (e * Λ) * pullback (fun x' => χ (e, x')) (g e) x b c =
        e ^ (N + 1) * gfRicciFactor χ Q b c (e, x)
    rw [hR, hE]
    dsimp only [gfRicciFactor]
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hJ j b, hJ k c]
    linear_combination (coordinatePartial b (fun z : ℂ × Point => χ z j) (e, x) *
      coordinatePartial c (fun z : ℂ × Point => χ z k) (e, x)) * hF j k
  have einG : ∀ b c, FormalParallelRicci.ricci (finiteSpatialMetricTaylor N (gfDevelopedMetric g χ)) b c =
      MvPowerSeries.C (generationFormalLambda N Λ) *
        finiteSpatialMetricTaylor N (gfDevelopedMetric g χ) b c :=
    (gfFormalEinstein C_6_jet_trunc_ring_hom C_6_jet_trunc_of_remainder) N Λ (gfDevelopedMetric g χ) holG' symmG unitG
      (fun b c => ⟨gfRicciFactor χ Q b c, hQp b c, facG b c⟩)
  -- the ordered covariant jets at the mark, hence both free records, are unchanged
  have lineE : Tendsto (fun e : ℂ => (e, (0 : Point))) (𝓝 0) (𝓝 ((0 : ℂ), (0 : Point))) :=
    (continuousAt_id.prodMk continuousAt_const).tendsto
  have jetSame : ∀ᶠ e in 𝓝 (0 : ℂ), ∀ r,
      ActualFullRiemannJets.riemannJet (gfDevelopedMetric g χ e) r 0 =
        ActualFullRiemannJets.riemannJet (g e) r 0 := by
    filter_upwards [init, lineE.eventually live, lineE.eventually symm.eventually_nhds,
      lineE.eventually detG, lineE.eventually aχ.eventually_analyticAt] with e he hl hs hd ha
    intro r
    funext v
    have hχe : AnalyticAt ℂ (fun x => χ (e, x)) 0 :=
      AnalyticAt.comp (g := χ) (f := fun x : Point => (e, x)) ha
        (analyticAt_const.prod analyticAt_id)
    have hs0 : ∀ᶠ y in 𝓝 (0 : Point), ∀ p q, g e y p q = g e y q p := by
      have t : Tendsto (fun y : Point => (e, y)) (𝓝 0) (𝓝 (e, (0 : Point))) :=
        (continuousAt_const.prodMk continuousAt_id).tendsto
      exact t.eventually hs
    have hD : HasFDerivAt (fun x => χ (e, x))
        (LinearEquiv.refl ℂ Point).toContinuousLinearEquiv.toContinuousLinearMap 0 :=
      he.2.2.1.congr_fderiv (ContinuousLinearMap.ext fun _ => rfl)
    exact (ActualFullJetCoordinateNaturality.riemannJet_marked_origin (fun x => χ (e, x)) (g e) 0
      hχe he.1 (fun p q => analyticAt_spatial_slice (hl p q)) hs0 hd
      (LinearEquiv.refl ℂ Point) hD r v).trans (FrameContraction.transform_identity _ v)
  have recG : ∀ (r : ℕ) (u : FiniteCurvature.ProjectionRow r),
      recordOver (finiteSpatialMetricTaylor N (gfDevelopedMetric g χ)) (generationFormalLambda N Λ) r u =
        parameter N * algebraMap ℂ _ (FormalOriginalCompletedCurvature.originalAssignment
          (fun d => (generationPlus U d, generationMinus U d)) Λ (.inr ⟨r, u⟩)) := by
    intro r u
    rw [(gfFormalRecords C_6_jet_trunc_ring_hom C_6_jet_trunc_of_remainder C_a_3_coeff_records_complex) N Λ (gfDevelopedMetric g χ) holG' symmG unitG r u]
    have hcong : (fun e => FormalOriginalCompletedCurvature.originalAssignment
        (fun j => germRecordPair (e * Λ) (gfDevelopedMetric g χ e) j) (e * Λ) (.inr ⟨r, u⟩)) =ᶠ[𝓝 (0 : ℂ)]
        fun e => FormalOriginalCompletedCurvature.originalAssignment
          (fun j => germRecordPair (e * Λ) (g e) j) (e * Λ) (.inr ⟨r, u⟩) := by
      filter_upwards [jetSame] with e he
      simp only [gfGermRecordPair_congr (e * Λ) _ _ he]
    rw [jetTrunc_congr_germ N hcong]
    obtain ⟨t, k⟩ := u
    match t with
    | 0 =>
      simp only [gfAssign_plus]
      exact plus r k.1 k.2
    | 1 =>
      simp only [gfAssign_minus]
      exact minus r k.2 k.1
  -- the coefficients are the amplitude jets of the actual Taylor matrices
  have taylorClause : ∀ i j d, ∃ H : ℂ → FormalNormalMetric.Metric ℂ,
      (∀ᶠ e in 𝓝 (0 : ℂ), ∃ h,
        H e = ActualMarkedMetricTaylor.matrixTaylor (gfDevelopedMetric g χ e) h) ∧
      MvPowerSeries.coeff d (finiteSpatialMetricTaylor N (gfDevelopedMetric g χ) i j) =
        jetTrunc N (fun e => MvPowerSeries.coeff d (H e i j)) := by
    obtain ⟨ρ, hρ, good⟩ := gfGoodBall _ holG' symmG unitG
    intro i j d
    refine ⟨fun e i' j' => spatialTaylorSlice
      (fun z : ℂ × Point => gfDevelopedMetric g χ z.1 z.2 i' j') e, ?_,
      finiteSpatialMetricTaylor_coeff N _ i j d⟩
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hρ] with e he
    refine ⟨(good e he).1, ?_⟩
    funext i' j'
    exact spatialTaylorSlice_at_analytic ((good e he).1 i' j')
  exact ⟨χ, ψ, aχ, aψ, init, inverse, radial, ⟨markedG, normalG, einG, recG⟩, taylorClause⟩


end GFNormalFormalMetric

/-- The finite marked normal formal metric of a corrected stage (`gfNormalFormalMetric`). -/
theorem S_6_2_gf_normal_formal_metric_v1
    (C_6_jet_trunc_ring_hom : T_6_jet_trunc_ring_hom)
    (C_6_jet_trunc_of_remainder : T_6_jet_trunc_of_remainder)
    (C_6_jet_coeff_trunc_formula : T_6_jet_coeff_trunc_formula)
    (C_5_jet_coeff_basic : T_5_jet_coeff_basic)
    (C_a_3_coeff_records_complex : T_a_3_coeff_records_complex)
    (finiteMarkedNormalDevelopment : T_6_2_finite_marked_normal_development)
    (jet_vanishing_factor : T_6_2_jet_vanishing_factor) :
    T_6_2_gf_normal_formal_metric :=
  S_6_2_gf_normal_formal_metric_v1.gfNormalFormalMetric C_6_jet_trunc_ring_hom C_6_jet_trunc_of_remainder C_6_jet_coeff_trunc_formula C_5_jet_coeff_basic C_a_3_coeff_records_complex finiteMarkedNormalDevelopment jet_vanishing_factor

end ProjectiveTwistorEinsteinGerms.Cards
