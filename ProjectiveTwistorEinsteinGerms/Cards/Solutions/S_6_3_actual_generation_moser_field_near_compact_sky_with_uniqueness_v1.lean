module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_actual_generation_moser_field_near_compact_sky_with_uniqueness
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_actual_hilbert_gap_first_jet_on_compact_sky
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_analytic_at_actual_hilbert_gap_joint
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_analytic_at_generation_flat_model_form
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_construct_analytic_field
public import ProjectiveTwistorEinsteinGerms.Analysis.ActualNormalMetricFirstJet
public import ProjectiveTwistorEinsteinGerms.Analysis.ActualRadialNormalBridge
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM
public import ProjectiveTwistorEinsteinGerms.Analysis.AnalyticMatrixInverse

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter PrescribedMoserField

open scoped Topology BigOperators

local notation "ChartCovector" => (P9Pt →L[ℂ] ℂ)

private theorem flatRowsUnit (r s : ℂ) : (flatRows r s).det ≠ 0 := by
  let B : Matrix Basis5 Basis5 ℂ :=
    ![![1,0,r,s,0], ![0,0,-1,0,0], ![0,1,0,0,0], ![0,0,0,0,1], ![0,0,0,-1,0]]
  have inv : flatRows r s * B = 1 := by
    ext i j
    rw [Matrix.mul_apply]
    fin_cases i <;> fin_cases j <;> simp [flatRows, B, Fin.sum_univ_succ]
  have h := congrArg Matrix.det inv
  rw [Matrix.det_mul, Matrix.det_one] at h
  exact left_ne_zero_of_mul_eq_one h

private theorem systemOnMarkedSky (α : P9Pt → P9Pt →L[ℂ] ℂ) (x : P9Pt)
    (value : α x = k5AlphaCLM x)
    (derivative : fderiv ℂ α x = fderiv ℂ k5AlphaCLM x) :
    system (fun i => α x (basis i)) (fun j i => formDeriv α x (basis j) (basis i)) =
      flatRows (x 2) (x 3) := by
  have hd : HasFDerivAt k5AlphaCLM
      (((0 : P9Pt →L[ℂ] (P9Pt →L[ℂ] ℂ)) +
        (ContinuousLinearMap.proj 2 : P9Pt →L[ℂ] ℂ).smulRight
          (ContinuousLinearMap.proj 1 : P9Pt →L[ℂ] ℂ)) +
        (ContinuousLinearMap.proj 3 : P9Pt →L[ℂ] ℂ).smulRight
          (ContinuousLinearMap.proj 4 : P9Pt →L[ℂ] ℂ)) x :=
    ((hasFDerivAt_const (ContinuousLinearMap.proj 0 : P9Pt →L[ℂ] ℂ) x).fun_add
      ((hasFDerivAt_apply (𝕜 := ℂ) (2 : Fin 5) x).smul_const
        (ContinuousLinearMap.proj 1 : P9Pt →L[ℂ] ℂ))).fun_add
      ((hasFDerivAt_apply (𝕜 := ℂ) (3 : Fin 5) x).smul_const
        (ContinuousLinearMap.proj 4 : P9Pt →L[ℂ] ℂ))
  have eval (v w : P9Pt) : formDeriv α x v w =
      (v 2 * w 1 + v 3 * w 4) - (w 2 * v 1 + w 3 * v 4) := by
    unfold formDeriv
    rw [derivative, hd.fderiv]
    change (0 + v 2 * w 1 + v 3 * w 4) - (0 + w 2 * v 1 + w 3 * v 4) = _
    simp
  ext i j
  refine Fin.cases ?_ (fun r => ?_) i
  · fin_cases j <;> norm_num [system, flatRows, value, k5AlphaCLM, basis, Pi.single_apply]
  · simp only [system, Fin.cases_succ]
    fin_cases r <;> fin_cases j <;> norm_num [flatRows, value, k5AlphaCLM, eval, basis, Pi.single_apply]

private theorem analyticAt_pathForm (analyticAt_generationFlatModelForm : T_6_3_analytic_at_generation_flat_model_form) {γ : P9Pt → ChartCovector} {z : P9Pt}
    (hγ : AnalyticAt ℂ γ z) (t : ℂ) :
    AnalyticAt ℂ (generationMoserPathForm γ t) z :=
  (analyticAt_generationFlatModelForm z).fun_add (hγ.fun_const_smul (c := t))

private theorem fderiv_pathForm (analyticAt_generationFlatModelForm : T_6_3_analytic_at_generation_flat_model_form) {γ : P9Pt → ChartCovector} {z : P9Pt}
    (hγ : DifferentiableAt ℂ γ z) (t : ℂ) :
    fderiv ℂ (generationMoserPathForm γ t) z =
      fderiv ℂ k5AlphaCLM z + t • fderiv ℂ γ z :=
  (((analyticAt_generationFlatModelForm z).differentiableAt.hasFDerivAt).fun_add
    (hγ.hasFDerivAt.fun_const_smul (c := t))).fderiv

private def evaluateDerivative (u v : P9Pt) : (P9Pt →L[ℂ] ChartCovector) →L[ℂ] ℂ :=
  (ContinuousLinearMap.apply ℂ ℂ v).comp (ContinuousLinearMap.apply ℂ ChartCovector u)

private theorem scalar_mul_hasFDerivAt_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {z : E} {f b : E → ℂ} (hf : DifferentiableAt ℂ f z) (hb : HasFDerivAt b (0 : E →L[ℂ] ℂ) z)
    (hb0 : b z = 0) : HasFDerivAt (fun w => f w * b w) (0 : E →L[ℂ] ℂ) z := by
  have h := hf.hasFDerivAt.fun_mul hb
  have he : f z • (0 : E →L[ℂ] ℂ) + b z • fderiv ℂ f z = 0 := by
    apply ContinuousLinearMap.ext
    intro v
    simp [hb0]
  rwa [he] at h

/-- The spatial one-jet of the exact inverse-matrix solution follows from
the vanishing one-jet of the forcing by the product rule. -/
private theorem prescribedMoserField_zero_firstJet (analyticAt_generationFlatModelForm : T_6_3_analytic_at_generation_flat_model_form) {γ : P9Pt → ChartCovector} (z : P9Pt) (t : ℂ)
    (hγA : AnalyticAt ℂ γ z) (hγ0 : γ z = 0)
    (hγD : HasFDerivAt γ (0 : P9Pt →L[ℂ] ChartCovector) z) :
    let Y := fun w => canonicalField (generationMoserPathForm γ t) (γ w) w
    Y z = 0 ∧ HasFDerivAt Y (0 : P9Pt →L[ℂ] P9Pt) z := by
  let α := generationMoserPathForm γ t
  let a := fun w j => α w (basis j)
  let A : P9Pt → Matrix Basis5 Basis5 ℂ := fun w => system (a w)
    (fun j i => formDeriv α w (basis j) (basis i))
  let b := fun w => rhs (a w) (fun j => γ w (basis j))
  have hα : AnalyticAt ℂ α z := (analyticAt_pathForm analyticAt_generationFlatModelForm) hγA t
  have hα0 : α z = k5AlphaCLM z := by
    change k5AlphaCLM z + t • γ z = _
    rw [hγ0]
    ext v
    simp
  have hαD : fderiv ℂ α z = fderiv ℂ k5AlphaCLM z := by
    rw [show fderiv ℂ α z = _ from (fderiv_pathForm analyticAt_generationFlatModelForm) hγA.differentiableAt t, hγD.fderiv]
    ext v w
    simp
  have hAflat : A z = flatRows (z 2) (z 3) := systemOnMarkedSky α z hα0 hαD
  have hdet : (A z).det ≠ 0 := hAflat ▸ flatRowsUnit _ _
  have ha (j : Basis5) : AnalyticAt ℂ (fun w => a w j) z :=
    ((ContinuousLinearMap.apply ℂ ℂ (basis j)).analyticAt _).comp hα
  have hw (j i : Basis5) : AnalyticAt ℂ (fun w => formDeriv α w (basis j) (basis i)) z :=
    (((evaluateDerivative (basis j) (basis i)).analyticAt _).comp hα.fderiv).fun_sub
      (((evaluateDerivative (basis i) (basis j)).analyticAt _).comp hα.fderiv)
  have hA (i j : Basis5) : AnalyticAt ℂ (fun w => A w i j) z := by
    refine Fin.cases (ha j) (fun r => ?_) i
    exact ((ha 0).fun_mul (hw j r.succ)).fun_sub ((ha r.succ).fun_mul (hw j 0))
  have hg (j : Basis5) : HasFDerivAt (fun w => γ w (basis j)) (0 : P9Pt →L[ℂ] ℂ) z := by
    simpa only [ContinuousLinearMap.comp_zero, ContinuousLinearMap.apply_apply, Function.comp_def] using
      ((ContinuousLinearMap.apply ℂ ℂ (basis j)).hasFDerivAt).comp z hγD
  have hg0 (j : Basis5) : γ z (basis j) = 0 := by simp [hγ0]
  have hb0 : b z = 0 := by
    funext j
    refine Fin.cases ?_ (fun r => ?_) j
    · rfl
    · simp [b, rhs, hg0]
  have hb (j : Basis5) : HasFDerivAt (fun w => b w j) (0 : P9Pt →L[ℂ] ℂ) z := by
    refine Fin.cases (hasFDerivAt_const (0 : ℂ) z) (fun r => ?_) j
    have h1 := scalar_mul_hasFDerivAt_zero (ha 0).differentiableAt (hg r.succ) (hg0 r.succ)
    have h2 := scalar_mul_hasFDerivAt_zero (ha r.succ).differentiableAt (hg 0) (hg0 0)
    change HasFDerivAt (fun w => -(a w 0 * γ w (basis r.succ) -
      a w r.succ * γ w (basis 0))) (0 : P9Pt →L[ℂ] ℂ) z
    simpa only [sub_self, neg_zero] using (h1.fun_sub h2).fun_neg
  change (A z)⁻¹.mulVec (b z) = 0 ∧ HasFDerivAt
    (fun w => (A w)⁻¹.mulVec (b w)) (0 : P9Pt →L[ℂ] P9Pt) z
  refine ⟨by rw [hb0, Matrix.mulVec_zero], ?_⟩
  apply hasFDerivAt_pi''
  intro i
  change HasFDerivAt (fun w => ∑ j : Basis5, (A w)⁻¹ i j * b w j) (0 : P9Pt →L[ℂ] ℂ) z
  simpa only [Finset.sum_const_zero] using
    (HasFDerivAt.fun_sum (u := Finset.univ) (fun j _ =>
      scalar_mul_hasFDerivAt_zero
        (AnalyticMatrixInverse.analyticAt_inverse_component A hA hdet i j).differentiableAt
        (hb j) (congrFun hb0 j)))

private theorem fderiv_spatialSlice {U : Type*} [NormedAddCommGroup U] [NormedSpace ℂ U]
    {γ : U × P9Pt → ChartCovector} (q : U × P9Pt) (hγ : DifferentiableAt ℂ γ q) :
    fderiv ℂ (fun w => γ (q.1,w)) q.2 =
      (fderiv ℂ γ q).comp (ContinuousLinearMap.inr ℂ U P9Pt) := by
  have hSlice :=
    (hasFDerivAt_const q.1 q.2).prodMk (hasFDerivAt_id (𝕜 := ℂ) q.2)
  have h := (hγ.hasFDerivAt.comp q.2 hSlice).fderiv
  have hinr : (0 : P9Pt →L[ℂ] U).prod (ContinuousLinearMap.id ℂ P9Pt) =
      ContinuousLinearMap.inr ℂ U P9Pt := by
    apply ContinuousLinearMap.ext
    intro v
    rfl
  simpa only [Function.comp_def, id_eq, hinr] using h

/-- Actual Hilbert data give the prescribed field, jointly holomorphic with
the input parameters, complexified homotopy time and chart point. Its spatial
first jet vanishes at the compact central sky for every path time. -/
private theorem actualGenerationMoserField_near_compactSky_with_uniqueness (actualHilbertGap_firstJet_on_compactSky : T_6_3_actual_hilbert_gap_first_jet_on_compact_sky) (analyticAt_actualHilbertGap_joint : T_6_3_analytic_at_actual_hilbert_gap_joint) (analyticAt_generationFlatModelForm : T_6_3_analytic_at_generation_flat_model_form) (PrescribedMoserField_constructAnalyticField : T_6_3_construct_analytic_field)
    {U : Type} [NormedAddCommGroup U] [NormedSpace ℂ U]
    (P : GenerationPresentation) (hP : IsGenerationPresentation P) (i : K5Chart)
    (g : U → MetricField) (F : U → Point → Matrix Index Index ℂ)
    (p : U) (t : ℂ) (z : P9Pt) (hz : CompactModelSky z)
    {Λ : ℂ} {ρ R : ℝ}
    (hNormal : IsMarkedNormalEinsteinOn Λ (g p) ρ) (hR : 0 < R)
    (hRadial : IsRadialFrameOn (g p) R (F p))
    (hG : ∀ a b, AnalyticAt ℂ (fun q : U × Point => g q.1 q.2 a b) (p, 0))
    (hF : ∀ a b, AnalyticAt ℂ (fun q : U × Point => F q.1 q.2 a b) (p, 0)) :
    (AnalyticAt ℂ (actualGenerationMoserField P i g F) (p,t,z) ∧
      (∀ᶠ v in 𝓝 (p,t,z), let gap := actualHilbertGap P (g v.1) (F v.1) i
        let form := generationMoserPathForm gap v.2.1
        let y := actualGenerationMoserField P i g F v
        form v.2.2 y = 0 ∧ ∀ w, form v.2.2 w = 0 →
          formDeriv form v.2.2 y w = -gap v.2.2 w) ∧
      actualGenerationMoserField P i g F (p,t,z) = 0 ∧
      HasFDerivAt (fun w => actualGenerationMoserField P i g F (p,t,w)) (0 : P9Pt →L[ℂ] P9Pt) z) ∧
      ∀ᶠ v in 𝓝 (p,t,z), ∀ y,
        y = actualGenerationMoserField P i g F v ↔ actualMoserHorizontal P i g F v y := by
  have hPresentation := hP
  have hcompact := hz
  obtain ⟨_, _, _, _, hto, _, δ, D, hδ, hD, hcharts⟩ := hPresentation
  obtain ⟨⟨hz0, hz1, hz3⟩, hz2, hz4⟩ := hcompact
  have htube : z ∈ k5Tube δ D :=
    ⟨by simpa [hz0] using hδ, by simpa [hz1] using hδ, by simpa [hz3] using hδ,
      hz2.trans_lt hD, hz4.trans_lt hD⟩
  have hbase : hitBase (P.physicalChart i) (P.toPhysical i z) = 0 := by
    rw [hto]
    funext b
    unfold hitBase
    split_ifs <;> simp [generationFlatToPhysical, hz0, hz1, hz3]
  let γ := fun q : U × P9Pt => actualHilbertGap P (g q.1) (F q.1) i q.2
  have hγA : AnalyticAt ℂ γ (p,z) :=
    analyticAt_actualHilbertGap_joint P i g F (p,z) ((hcharts i).1 z htube)
      (fun a b => by simpa only [hbase] using hG a b)
      (fun a b => by simpa only [hbase] using hF a b)
  have hγSlice : AnalyticAt ℂ (fun w => γ (p,w)) z :=
    hγA.comp (f := fun w => (p,w)) (analyticAt_const.prod analyticAt_id)
  have ⟨hγVal, hγDer⟩ := actualHilbertGap_firstJet_on_compactSky hP hNormal hR hRadial i z hz
  let cut := fun v : U × ℂ × P9Pt => (v.1,v.2.2)
  let space := fun v : U × ℂ × P9Pt => v.2.2
  let theta := fun v : U × ℂ × P9Pt => v.2.1
  let form := fun v : U × ℂ × P9Pt => generationMoserPathForm (fun w => γ (v.1,w)) v.2.1
  have hSpace : AnalyticAt ℂ space (p,t,z) := analyticAt_snd.comp analyticAt_snd
  have hTheta : AnalyticAt ℂ theta (p,t,z) := analyticAt_fst.comp analyticAt_snd
  have hCut : AnalyticAt ℂ cut (p,t,z) := analyticAt_fst.prod hSpace
  have hGap : AnalyticAt ℂ (fun v => γ (cut v)) (p,t,z) := hγA.comp (f := cut) (x := (p,t,z)) hCut
  have hFlat : AnalyticAt ℂ (fun v => k5AlphaCLM (space v)) (p,t,z) :=
    (analyticAt_generationFlatModelForm z).comp (f := space) (x := (p,t,z)) hSpace
  have hAform : AnalyticAt ℂ (fun v => form v (space v)) (p,t,z) :=
    hFlat.fun_add (hTheta.fun_smul hGap)
  have hDflat : AnalyticAt ℂ (fun v => fderiv ℂ k5AlphaCLM (space v)) (p,t,z) :=
    (analyticAt_generationFlatModelForm z).fderiv.comp (f := space) (x := (p,t,z)) hSpace
  have hDgap : AnalyticAt ℂ (fun v => fderiv ℂ γ (cut v)) (p,t,z) :=
    hγA.fderiv.comp (f := cut) (x := (p,t,z)) hCut
  have hAnear : ∀ᶠ v in 𝓝 (p,t,z), AnalyticAt ℂ γ (cut v) :=
    hCut.continuousAt.tendsto.eventually hγA.eventually_analyticAt
  have hJac (u w : P9Pt) :
      AnalyticAt ℂ (fun v => fderiv ℂ (form v) (space v) u w) (p,t,z) := by
    let evalGap := (ContinuousLinearMap.apply ℂ ℂ w).comp
      (ContinuousLinearMap.apply ℂ ChartCovector ((0 : U),u))
    have hAnalytic := (((evaluateDerivative u w).analyticAt _).comp hDflat).fun_add
      (hTheta.fun_mul ((evalGap.analyticAt _).comp hDgap))
    apply hAnalytic.congr
    filter_upwards [hAnear] with v hv
    have hSlice : AnalyticAt ℂ (fun w : P9Pt => γ (v.1,w)) (space v) :=
      hv.comp (f := fun w : P9Pt => (v.1,w)) (x := space v)
        (analyticAt_const.prod analyticAt_id)
    have h := (fderiv_pathForm analyticAt_generationFlatModelForm) hSlice.differentiableAt v.2.1
    have hSliceD : fderiv ℂ (fun w : P9Pt => γ (v.1,w)) (space v) =
        (fderiv ℂ γ (cut v)).comp (ContinuousLinearMap.inr ℂ U P9Pt) :=
      fderiv_spatialSlice (cut v) hv.differentiableAt
    change _ = fderiv ℂ (generationMoserPathForm (fun w => γ (v.1,w)) v.2.1) (space v) u w
    rw [h, hSliceD]
    simp only [evaluateDerivative, evalGap, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.apply_apply, ContinuousLinearMap.inr_apply, _root_.add_apply,
      _root_.smul_apply, smul_eq_mul, theta, Function.comp_def]
  have hFormDeriv (j l : Basis5) :
      AnalyticAt ℂ (fun v => formDeriv (form v) (space v) (basis j) (basis l)) (p,t,z) :=
    (hJac (basis j) (basis l)).fun_sub (hJac (basis l) (basis j))
  have hValue : form (p,t,z) z = k5AlphaCLM z := by
    change k5AlphaCLM z + t • actualHilbertGap P (g p) (F p) i z = _
    rw [hγVal]
    ext v
    simp
  have hDeriv : fderiv ℂ (form (p,t,z)) z = fderiv ℂ k5AlphaCLM z := by
    change fderiv ℂ (generationMoserPathForm (fun w => γ (p,w)) t) z = _
    rw [(fderiv_pathForm analyticAt_generationFlatModelForm) hγSlice.differentiableAt t]
    change _ + t • fderiv ℂ (actualHilbertGap P (g p) (F p) i) z = _
    rw [hγDer.fderiv]
    ext v w
    simp
  have hAcomp (j : Basis5) : AnalyticAt ℂ (fun v => form v (space v) (basis j)) (p,t,z) :=
    ((ContinuousLinearMap.apply ℂ ℂ (basis j)).analyticAt _).comp hAform
  have hGcomp (j : Basis5) : AnalyticAt ℂ (fun v => γ (cut v) (basis j)) (p,t,z) :=
    ((ContinuousLinearMap.apply ℂ ℂ (basis j)).analyticAt _).comp hGap
  unfold T_6_3_construct_analytic_field at PrescribedMoserField_constructAnalyticField
  obtain ⟨hField, hUnique⟩ :=
    PrescribedMoserField_constructAnalyticField (E := U × ℂ × P9Pt)
      (α := form) (γ := fun v => γ (cut v)) (x := space) (p := (p,t,z))
      hAcomp hGcomp hFormDeriv hValue hDeriv
  refine ⟨⟨hField, ?_, (prescribedMoserField_zero_firstJet analyticAt_generationFlatModelForm) z t hγSlice hγVal hγDer⟩,hUnique⟩
  filter_upwards [hUnique] with v hv
  exact (hv _).mp rfl

/-- The card `T_6_3_actual_generation_moser_field_near_compact_sky_with_uniqueness`. -/
theorem S_6_3_actual_generation_moser_field_near_compact_sky_with_uniqueness_v1
    (card_h1 : T_6_3_actual_hilbert_gap_first_jet_on_compact_sky)
    (card_h2 : T_6_3_analytic_at_actual_hilbert_gap_joint)
    (card_h3 : T_6_3_analytic_at_generation_flat_model_form)
    (card_h4 : T_6_3_construct_analytic_field) :
    T_6_3_actual_generation_moser_field_near_compact_sky_with_uniqueness := by
  unfold T_6_3_actual_generation_moser_field_near_compact_sky_with_uniqueness
  intro U x_2 x_3 P hP i g F p t z hz Λ ρ R hNormal hR hRadial hG hF
  exact @actualGenerationMoserField_near_compactSky_with_uniqueness card_h1 card_h2 card_h3 card_h4 U x_2 x_3 P hP i g F p t z hz Λ ρ R hNormal hR hRadial hG hF

end ProjectiveTwistorEinsteinGerms.Cards
