module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_5_counit_whole_auxiliary_section_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_analytic_six_component_comparison_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_4_normal_tractor_prolongation_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_ft14_step_jet_calculus_v1
public import ProjectiveTwistorEinsteinGerms.Analysis.AnalyticMatrixInverse
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Analytic.Linear
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Tactic.FinCases

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Set Filter
open ActualMetricCovariantSlotCommutator (ordinaryMetricInverse)
open ActualNonlinearMetricPullback (jacobian pullback)
open scoped Topology BigOperators

/- The target is the identity-chart case of the checked point proof in
S_6_3_analytic_six_component_comparison_v1_v1. The private algebra and
prolongation steps are used locally here on the independently recovered metric. -/

private theorem asc_trMu_trVec (σ : ℂ) (μ : Point) (ρ : ℂ) : trMu (trVec σ μ ρ) = μ := by
  funext ⟨a, b⟩
  fin_cases a <;> fin_cases b <;> simp [trMu, trVec, trIdx, trUnIdx]

private theorem asc_trMu_smul (c : ℂ) (v : Fin 6 → ℂ) : trMu (c • v) = c • trMu v := by
  funext ⟨a, b⟩
  fin_cases a <;> fin_cases b <;> simp [trMu, trIdx]

private theorem asc_trFormAt_trX (m : Matrix Index Index ℂ) (σ : ℂ) (μ : Point) (ρ : ℂ) :
    trFormAt m (trVec σ μ ρ) trX = σ := by
  have hμX : trMu trX = 0 := asc_trMu_trVec 0 0 1
  unfold trFormAt
  rw [hμX]
  simp [trX, trVec, metricPair]

private theorem asc_trFormAt_smul_right (m : Matrix Index Index ℂ) (u v : Fin 6 → ℂ) (c : ℂ) :
    trFormAt m u (c • v) = c * trFormAt m u v := by
  unfold trFormAt
  rw [asc_trMu_smul]
  have hmp : metricPair m (trMu u) (c • trMu v) = c * metricPair m (trMu u) (trMu v) := by
    unfold metricPair
    simp only [Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]
  rw [hmp]
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

private theorem asc_smul_matrix_inv {c : ℂ} (hc : c ≠ 0) {M : Matrix Index Index ℂ}
    (hM : M.det ≠ 0) : (c • M)⁻¹ = c⁻¹ • M⁻¹ := by
  apply Matrix.inv_eq_right_inv
  rw [Matrix.mul_smul, Matrix.smul_mul, smul_smul, inv_mul_cancel₀ hc, one_smul,
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hM)]

private theorem asc_transportedPhysicalPosition (χ : Point → Point) (g : MetricField)
    (ω : Point → ℂ) (x : Point) :
    transportedPhysicalPosition χ g ω x = (ω x)⁻¹ • trX := by
  have hμX : trMu trX = 0 := asc_trMu_trVec 0 0 1
  have hcoordX : normalTractorCoordinatePullback χ x trX = trX := by
    unfold normalTractorCoordinatePullback
    rw [hμX, Matrix.mulVec_zero]
    rfl
  unfold transportedPhysicalPosition
  rw [hcoordX]
  unfold normalTractorScaleChange
  have h0 : trX 0 = 0 := rfl
  have h5 : trX 5 = 1 := rfl
  rw [hμX, h0, h5]
  have hmp : metricPair (pullback χ g x) (normalScaleUpsilon (pullback χ g) ω x) 0 = 0 := by
    simp [metricPair]
  dsimp only
  rw [hmp]
  funext q
  fin_cases q <;> simp [trVec, trX]

private theorem asc_selected_vs_prolongation (χ : Point → Point) (g : MetricField) (σ : Point → ℂ)
    (Λ : ℂ) (x : Point) (hσ : σ x ≠ 0) (hdh : (pullback χ g x).det ≠ 0) :
    let g_aux : MetricField := normalRescaledMetric (pullback χ g) σ
    (∀ q : Fin 6, q ≠ 5 → selectedAuxiliaryTractor χ g σ Λ x q = normalProlongationI g_aux σ x q) ∧
    selectedAuxiliaryTractor χ g σ Λ x 5 - normalProlongationI g_aux σ x 5 =
      (normalProlongationLambda g_aux σ x - Λ) / (6 * σ x) := by
  intro g_aux
  let h : MetricField := pullback χ g
  have hσ2 : σ x ^ 2 ≠ 0 := pow_ne_zero 2 hσ
  have hinv_aux : (g_aux x)⁻¹ = (σ x ^ 2)⁻¹ • (h x)⁻¹ := asc_smul_matrix_inv hσ2 hdh
  have hcoordI : normalTractorCoordinatePullback χ x (trI Λ) = trI Λ := by
    unfold normalTractorCoordinatePullback trI
    rw [asc_trMu_trVec, Matrix.mulVec_zero]
    rfl
  have hU_eq : normalScaleUpsilon h σ x = σ x • normalGradient g_aux σ x := by
    unfold normalScaleUpsilon normalGradient
    rw [hinv_aux, Matrix.smul_mulVec, smul_smul]
    congr 1; field_simp [hσ]
  have hgrad_eq : (σ x)⁻¹ • ((0 : Point) + (1 : ℂ) • normalScaleUpsilon h σ x) =
      normalGradient g_aux σ x := by
    rw [zero_add, one_smul, hU_eq, smul_smul, inv_mul_cancel₀ hσ, one_smul]
  have hpair_eq : metricPair (h x) (normalScaleUpsilon h σ x) (normalScaleUpsilon h σ x) =
      metricPair (g_aux x) (normalGradient g_aux σ x) (normalGradient g_aux σ x) := by
    rw [hU_eq]; unfold metricPair g_aux normalRescaledMetric
    simp only [Matrix.smul_mulVec, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]
    ring
  have hsel : selectedAuxiliaryTractor χ g σ Λ x =
      trVec (σ x) (normalGradient g_aux σ x)
        ((σ x)⁻¹ * (-Λ / 6 - (1 / 2 : ℂ) *
          metricPair (g_aux x) (normalGradient g_aux σ x) (normalGradient g_aux σ x))) := by
    unfold selectedAuxiliaryTractor; rw [hcoordI]; unfold normalTractorScaleChange trI
    dsimp only; rw [asc_trMu_trVec]
    have h0 : (trVec (1 : ℂ) 0 (-Λ / 6)) 0 = 1 := rfl
    have h5 : (trVec (1 : ℂ) 0 (-Λ / 6)) 5 = -Λ / 6 := rfl
    change trVec (σ x * (trVec (1 : ℂ) 0 (-Λ / 6)) 0)
        ((σ x)⁻¹ • ((0 : Point) + (trVec (1 : ℂ) 0 (-Λ / 6)) 0 • normalScaleUpsilon h σ x))
        ((σ x)⁻¹ * ((trVec (1 : ℂ) 0 (-Λ / 6)) 5 - metricPair (h x) (normalScaleUpsilon h σ x) 0 -
          ((trVec (1 : ℂ) 0 (-Λ / 6)) 0 / 2) *
            metricPair (h x) (normalScaleUpsilon h σ x) (normalScaleUpsilon h σ x))) = _
    rw [h0, h5, mul_one, hgrad_eq, hpair_eq]
    have hzero : metricPair (h x) (normalScaleUpsilon h σ x) 0 = 0 := by simp [metricPair]
    rw [hzero, sub_zero]
  constructor
  · intro q hq5; rw [hsel]; unfold normalProlongationI
    fin_cases q
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · exact absurd rfl hq5
  · rw [hsel]; unfold normalProlongationI normalProlongationLambda
    have h5a : trVec (σ x) (normalGradient g_aux σ x)
        ((σ x)⁻¹ * (-Λ / 6 - (1 / 2 : ℂ) *
          metricPair (g_aux x) (normalGradient g_aux σ x) (normalGradient g_aux σ x))) 5 =
        (σ x)⁻¹ * (-Λ / 6 - (1 / 2 : ℂ) *
          metricPair (g_aux x) (normalGradient g_aux σ x) (normalGradient g_aux σ x)) := rfl
    have h5b : trVec (σ x) (normalGradient g_aux σ x) (normalProlongationRho g_aux σ x) 5 =
        normalProlongationRho g_aux σ x := rfl
    rw [h5a, h5b]; field_simp [hσ]; ring

private theorem asc_normalTractorD_congr {g : MetricField} {s₁ s₂ : Point → Fin 6 → ℂ}
    {x v : Point} (h : s₁ =ᶠ[𝓝 x] s₂) :
    normalTractorD g s₁ x v = normalTractorD g s₂ x v := by
  have hx : s₁ x = s₂ x := h.self_of_nhds
  have h0 : fderiv ℂ (fun y => s₁ y 0) x = fderiv ℂ (fun y => s₂ y 0) x :=
    Filter.EventuallyEq.fderiv_eq (h.mono fun y hy => congrFun hy 0)
  have h5 : fderiv ℂ (fun y => s₁ y 5) x = fderiv ℂ (fun y => s₂ y 5) x :=
    Filter.EventuallyEq.fderiv_eq (h.mono fun y hy => congrFun hy 5)
  have hμ : fderiv ℂ (fun y => trMu (s₁ y)) x = fderiv ℂ (fun y => trMu (s₂ y)) x :=
    Filter.EventuallyEq.fderiv_eq (h.mono fun y hy => congrArg trMu hy)
  unfold normalTractorD normalCovariantDerivative
  dsimp only
  rw [hx, h0, h5, hμ]

private theorem asc_det_rescaled_ne_zero {g : MetricField} {σ : Point → ℂ} {x : Point}
    (hσ : σ x ≠ 0) (hg : (g x).det ≠ 0) :
    (normalRescaledMetric g σ x).det ≠ 0 := by
  unfold normalRescaledMetric
  rw [Matrix.det_smul]
  exact mul_ne_zero (pow_ne_zero _ (pow_ne_zero 2 hσ)) hg

private theorem h5_pullback_id (g : MetricField) : pullback (id : Point → Point) g = g := by
  funext x; ext a b
  unfold pullback jacobian
  have hJ : LinearMap.toMatrix' (fderiv ℂ (id : Point → Point) x).toLinearMap = 1 := by
    rw [fderiv_id]; ext i j; simp [LinearMap.toMatrix'_apply, Matrix.one_apply, Pi.single_apply]
  rw [hJ, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]; rfl

private theorem h5_coord_physical_tractor (χ : Point → Point) (x : Point) (Λ : ℂ) :
    normalTractorCoordinatePullback χ x (trI Λ) = trI Λ := by
  unfold normalTractorCoordinatePullback trI
  rw [asc_trMu_trVec, Matrix.mulVec_zero]
  rfl

private theorem h5_target_whole_section
    (hProp54 : T_5_4_normal_tractor_prolongation_v1)
    (hJetCalc : T_5_ft14_step_jet_calculus_v1)
    {g_phys : MetricField} {σ : Point → ℂ} {Λ : ℂ}
    (hEin : IsMarkedEinsteinGerm Λ g_phys)
    (hσ : AnalyticAt ℂ σ 0) (hσ0 : σ 0 ≠ 0) :
    let g_aux := normalRescaledMetric g_phys σ
    let I := normalProlongationI g_aux σ
    ∀ᶠ x in 𝓝 (0 : Point),
      HasSameAuxiliaryWholeSectionAt (id : Point → Point) g_phys σ Λ x ∧
      normalProlongationLambda g_aux σ x = Λ ∧
      normalTractorScaleChange g_aux (fun y => (σ y)⁻¹) x (I x) = trI Λ := by
  intro g_aux I
  let χ := (id : Point → Point)
  obtain ⟨hAn, hSym, hCenter, hRic⟩ := hEin
  have hDet0 : (g_phys 0).det ≠ 0 := by
    rw [hCenter]
    exact FiniteWaveFamily.det_metric_ne_zero
  have hdet_ev : ∀ᶠ y in 𝓝 (0 : Point), (g_phys y).det ≠ 0 :=
    (AnalyticMatrixInverse.analyticAt_det g_phys hAn).continuousAt.eventually_ne hDet0
  have hgaux_an_ev : ∀ᶠ y in 𝓝 (0 : Point), ∀ a b,
      AnalyticAt ℂ (fun z => g_aux z a b) y :=
    Filter.eventually_all.mpr fun a => Filter.eventually_all.mpr fun b =>
      ((hσ.pow 2).fun_mul (hAn a b)).eventually_analyticAt
  have hgood_ev : ∀ᶠ y in 𝓝 (0 : Point),
      AnalyticAt ℂ σ y ∧ σ y ≠ 0 ∧ (g_phys y).det ≠ 0 ∧
      (∀ a b, g_phys y a b = g_phys y b a) ∧
      (∀ a b, generationRicci g_phys y a b = Λ * g_phys y a b) ∧
      (∀ a b, AnalyticAt ℂ (fun z => g_aux z a b) y) := by
    filter_upwards [hσ.eventually_analyticAt, hσ.continuousAt.eventually_ne hσ0, hdet_ev, hSym,
      hRic, hgaux_an_ev] with y h1 h2 h3 h4 h5 h6
    exact ⟨h1,h2,h3,h4,h5,h6⟩
  have hnear_props : ∀ᶠ y in 𝓝 (0 : Point),
      (g_phys y).det ≠ 0 ∧ (g_aux y).det ≠ 0 ∧
      (∀ a b, g_phys y a b = g_phys y b a) ∧
      (∀ a b, g_aux y a b = g_aux y b a) ∧
      (∀ a b, generationRicci g_phys y a b = Λ * g_phys y a b) ∧
      (∀ a b, normalTraceFreeHessianSchouten g_aux σ y a b = 0) ∧
      normalProlongationLambda g_aux σ y = Λ ∧
      selectedAuxiliaryTractor χ g_phys σ Λ y = I y := by
    filter_upwards [hgood_ev.eventually_nhds] with y hy_nhds
    obtain ⟨hσy,hσyne,hpb_det,hpb_sym,hric_pb,hgaux_y⟩ := hy_nhds.self_of_nhds
    have hgaux_det : (g_aux y).det ≠ 0 := asc_det_rescaled_ne_zero hσyne hpb_det
    have hgaux_sym : ∀ a b, g_aux y a b = g_aux y b a := fun a b => by
      change σ y ^ 2 * g_phys y a b = σ y ^ 2 * g_phys y b a; rw [hpb_sym a b]
    have htr_pb : generationEinsteinTrace g_phys y = Λ := by
      have hmul1 : (g_phys y)⁻¹ * g_phys y = 1 :=
        Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hpb_det)
      have htr4 : (∑ i : Index, ∑ j : Index, (g_phys y)⁻¹ i j * g_phys y i j) = 4 := by
        have hrow : ∀ i : Index, (∑ j : Index, (g_phys y)⁻¹ i j * g_phys y i j) = 1 := fun i => by
          have h1 := congrFun (congrFun hmul1 i) i
          rw [Matrix.mul_apply, Matrix.one_apply_eq] at h1
          rw [← h1]
          exact Finset.sum_congr rfl fun j _ => by rw [hpb_sym i j]
        simp [hrow]
      unfold generationEinsteinTrace
      change (∑ i : Index, ∑ j : Index, (g_phys y)⁻¹ i j * generationRicci g_phys y i j) / 4 = Λ
      have hsum : (∑ i : Index, ∑ j : Index, (g_phys y)⁻¹ i j * generationRicci g_phys y i j) = Λ * 4 := by
        calc (∑ i : Index, ∑ j : Index, (g_phys y)⁻¹ i j * generationRicci g_phys y i j)
            = ∑ i : Index, ∑ j : Index, (g_phys y)⁻¹ i j * (Λ * g_phys y i j) :=
              Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hric_pb i j]
          _ = Λ * ∑ i : Index, ∑ j : Index, (g_phys y)⁻¹ i j * g_phys y i j := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun _ _ => ?_
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun _ _ => by ring
          _ = Λ * 4 := by rw [htr4]
      rw [hsum]; norm_num
    have hTFS_pb : ∀ a b, generationTraceFreeSchouten g_phys y a b = 0 := fun a b => by
      unfold generationTraceFreeSchouten
      rw [hric_pb a b, htr_pb, sub_self, zero_div]
    have hres_eq : normalRescaledMetric g_aux (fun z => (σ z)⁻¹) =ᶠ[𝓝 y] g_phys := by
      filter_upwards [hy_nhds] with z hz
      have hσz : σ z ≠ 0 := hz.2.1
      ext a b
      change (σ z)⁻¹ ^ 2 * (σ z ^ 2 * g_phys z a b) = g_phys z a b
      field_simp [hσz]
    have hgaux_sym_nhds : ∀ᶠ z in 𝓝 y, ∀ a b, g_aux z a b = g_aux z b a := by
      filter_upwards [hy_nhds] with z hz a b
      change σ z ^ 2 * g_phys z a b = σ z ^ 2 * g_phys z b a
      rw [hz.2.2.2.1 a b]
    have hTFHS : ∀ a b, normalTraceFreeHessianSchouten g_aux σ y a b = 0 := fun a b => by
      have h4 := hProp54.2.2.2.1 g_aux σ y hgaux_y hgaux_det hgaux_sym_nhds hσy hσyne a b
      have hcongr : generationTraceFreeSchouten (normalRescaledMetric g_aux (fun z => (σ z)⁻¹)) y a b =
          generationTraceFreeSchouten g_phys y a b := by
        unfold generationTraceFreeSchouten generationEinsteinTrace
        have hrc : ∀ i j, generationRicci (normalRescaledMetric g_aux (fun z => (σ z)⁻¹)) y i j =
            generationRicci g_phys y i j := fun i j => hJetCalc.2.2.2.2.2.2.2.2.2.1 hres_eq i j
        have hy_eq : normalRescaledMetric g_aux (fun z => (σ z)⁻¹) y = g_phys y := hres_eq.self_of_nhds
        simp only [hrc, ordinaryMetricInverse, hy_eq]
      rw [hcongr, hTFS_pb a b] at h4
      have hmul0 : (σ y)⁻¹ * normalTraceFreeHessianSchouten g_aux σ y a b = 0 := h4.symm
      exact (mul_eq_zero.mp hmul0).resolve_left (inv_ne_zero hσyne)
    have hlam : normalProlongationLambda g_aux σ y = Λ := by
      have h5 := hProp54.2.2.2.2.1 g_aux σ y hgaux_y hgaux_det hgaux_sym_nhds hσy hσyne hTFHS
      have hnz : ∃ a b : Index, g_phys y a b ≠ 0 := by
        by_contra h
        push Not at h
        have hzero : g_phys y = 0 := by ext a b; exact h a b
        rw [hzero, Matrix.det_zero] at hpb_det
        exact hpb_det rfl
      obtain ⟨a, b, hab⟩ := hnz
      have hric5 := (h5 a b).2
      rw [hJetCalc.2.2.2.2.2.2.2.2.2.1 hres_eq a b, hres_eq.self_of_nhds, hric_pb a b] at hric5
      exact mul_right_cancel₀ hab hric5.symm
    have hsel_eq : selectedAuxiliaryTractor χ g_phys σ Λ y = I y := by
      have hpb : pullback χ g_phys = g_phys := h5_pullback_id g_phys
      have hsp := asc_selected_vs_prolongation χ g_phys σ Λ y hσyne (by rw [hpb]; exact hpb_det)
      dsimp only at hsp
      rw [hpb] at hsp
      funext q
      by_cases hq5 : q = 5
      · subst hq5
        have hdiff := hsp.2
        rw [hlam, sub_self, zero_div] at hdiff
        exact sub_eq_zero.mp hdiff
      · exact hsp.1 q hq5
    exact ⟨hpb_det, hgaux_det, hpb_sym, hgaux_sym, hric_pb, hTFHS, hlam, hsel_eq⟩
  filter_upwards [hgood_ev, hnear_props.eventually_nhds] with x hx hNear
  obtain ⟨hσ_an,hσ_ne,_,_,_,hgaux_an⟩ := hx
  obtain ⟨_, hgaux_det, _, _, _, hTFHS_x, hlam_x, hsel_x⟩ := hNear.self_of_nhds
  have hgaux_sym_nhds : ∀ᶠ y in 𝓝 x, ∀ a b, g_aux y a b = g_aux y b a :=
    hNear.mono fun _ hy => hy.2.2.2.1
  have hTFHS_nhds : ∀ᶠ y in 𝓝 x, ∀ a b, normalTraceFreeHessianSchouten g_aux σ y a b = 0 :=
    hNear.mono fun _ hy => hy.2.2.2.2.2.1
  have hsel_nhds : selectedAuxiliaryTractor χ g_phys σ Λ =ᶠ[𝓝 x] I :=
    hNear.mono fun _ hy => hy.2.2.2.2.2.2.2
  have hpar_I : ∀ v, normalTractorD g_aux I x v = 0 :=
    (hProp54.1 g_aux σ x hgaux_an hgaux_det hgaux_sym_nhds hσ_an hTFHS_nhds).1
  have hnorm_I : trFormAt (g_aux x) (I x) (I x) = -Λ / 3 := by
    rw [hProp54.2.1 g_aux σ x, hlam_x]
  have hscale_I : normalTractorScaleChange g_aux (fun y => (σ y)⁻¹) x (I x) = trI Λ := by
    rw [hProp54.2.2.1 g_aux σ x hσ_an.differentiableAt hσ_ne, hlam_x]
  have hpos : transportedPhysicalPosition χ g_phys σ x = (σ x)⁻¹ • trX :=
    asc_transportedPhysicalPosition χ g_phys σ x
  have hposPair : trFormAt (g_aux x) (I x) trX = σ x :=
    asc_trFormAt_trX (g_aux x) (σ x) (normalGradient g_aux σ x) (normalProlongationRho g_aux σ x)
  have hphysPair : trFormAt (g_aux x) (I x) (transportedPhysicalPosition χ g_phys σ x) = 1 := by
    rw [hpos, asc_trFormAt_smul_right, hposPair, inv_mul_cancel₀ hσ_ne]
  have hpb : pullback χ g_phys = g_phys := h5_pullback_id g_phys
  have hwhole : HasSameAuxiliaryWholeSectionAt χ g_phys σ Λ x := by
    refine ⟨?_, ?_, ?_, hpos, ?_, ?_⟩
    · rw [hpb]
      simpa only [I, normalProlongationI, normalProlongationRho, g_aux] using hsel_x
    · intro v
      rw [hpb]
      exact (asc_normalTractorD_congr hsel_nhds).trans (hpar_I v)
    · rw [hpb, hsel_x]
      exact hnorm_I
    · rw [hpb, hsel_x]
      exact hposPair
    · rw [hpb, hsel_x]
      exact hphysPair
  exact ⟨hwhole, hlam_x, hscale_I⟩

private theorem stored_density_at_mark {k : ℕ} (P : GenerationPresentation) (a : GenerationInput k)
    (W : CartanGenerationWitness k) (B : AnalyticGenerationNormalization k)
    (hB : IsLaunchAnalyticNormalization P a W B)
    (p : GenerationParam k) (hp : p ∈ B.nearby) (ε : ℂ)
    (hε : ε ∈ Metric.closedBall (0 : ℂ) B.Tc) :
    AnalyticAt ℂ (fun x : MPt => B.Y p ε (.density false) x) 0 := by
  obtain ⟨_,hBuf,_,_,_,hAna,_⟩ := hB
  obtain ⟨hr,_,_,_,_,_,_,hBall,_,_,hPar⟩ := hBuf
  have hCore : (0 : MPt) ∈ B.D.core (.density false) := (hBall 0 (Metric.mem_ball_self hr)).2.1 false
  have hParent : (0 : MPt) ∈ B.D.parent (.density false) := (hPar _).2.2.1 hCore
  have hJoint : AnalyticAt ℂ (fun v : GenerationParam k × ℂ × MPt =>
      B.Y v.1 v.2.1 (.density false) v.2.2) (p,ε,0) := hAna (.density false) _ ⟨hp,hε,hParent⟩
  have hIns : AnalyticAt ℂ (fun x : MPt => (p,ε,x)) 0 :=
    analyticAt_const.prod (analyticAt_const.prod analyticAt_id)
  exact hJoint.comp_of_eq hIns rfl

/-- Uses the same-ray uniqueness to identify the AN49 auxiliary metric and evaluates
the actual target tractor after inverse target scale, coordinate pullback and source scale. -/
theorem S_h_5_counit_whole_auxiliary_section_v1_v1
    (hAnalytic : T_6_3_analytic_six_component_comparison_v1)
    (hProp54 : T_5_4_normal_tractor_prolongation_v1)
    (hJetCalc : T_5_ft14_step_jet_calculus_v1) :
    T_h_5_counit_whole_auxiliary_section_v1 := by
  intro k n ι P a W B hP ha hW hB p hp hGen D gC gD h hInv hRec hEin hIso χB σB gB Λ hRoot β' e' hβ' he'
  let ρ : MPt → ℂ := fun y => D.e0 * σB (hInv.base y)
  obtain ⟨r, hr, hr0, _, _, hσ', hσ'0, hSq⟩ := hRoot.2 β' e' hβ' he'
  let σ' : MPt → ℂ := fun y => r y * ρ y
  let gDaux := normalRescaledMetric gD σ'
  let ID := normalProlongationI gDaux σ'
  let IB := normalProlongationI gB σB
  have he'_ne : e' ≠ 0 := by
    intro he0
    simp [he0] at he'
  have hσ'_ne : σ' 0 ≠ 0 := by
    change r 0 * (D.e0 * σB (hInv.base 0)) ≠ 0
    rw [show r 0 * (D.e0 * σB (hInv.base 0)) = e' from hσ'0]
    exact he'_ne
  obtain ⟨_, _, _, g0, _, hUnique, _, _, hChart, hAux, _⟩ := hGen
  have hC0 := hUnique gC hRec
  have hChartC : pullback χB (W.metric p 1) =ᶠ[𝓝 (0 : MPt)] gC :=
    hChart.2.2.2.trans hC0.symm
  have hAuxC : gB =ᶠ[𝓝 (0 : MPt)] normalRescaledMetric gC σB := by
    refine hAux.trans ?_
    filter_upwards [hC0] with x hx
    unfold normalRescaledMetric
    rw [hx]
  have hOne : (1 : ℂ) ∈ Metric.closedBall 0 B.Tc := by
    rw [Metric.mem_closedBall, dist_zero_right, norm_one]
    exact hB.2.2.1.le
  obtain ⟨rB, hrB, _, hActual, _⟩ := (hAnalytic.1 hP ha hW hB).1 p hp
  obtain ⟨hB0, hBAt, _⟩ := hActual 1 hOne
  have hBAnalytic : AnalyticAt ℂ σB 0 :=
    stored_density_at_mark P a W B hB p hp 1 hOne
  have hBNe : ∀ᶠ x in 𝓝 (0 : MPt), σB x ≠ 0 :=
    hBAnalytic.continuousAt.eventually_ne (by rw [show σB 0 = 1 from hB0]; exact one_ne_zero)
  have hScaled : pullback h.base gDaux =ᶠ[𝓝 (0 : MPt)]
      normalRescaledMetric gB (fun x => σ' (h.base x) / σB x) := by
    filter_upwards [hIso.2.2.2, hAuxC, hBNe] with x hx hb hn
    calc
      pullback h.base gDaux x = (σ' (h.base x)) ^ 2 • pullback h.base gD x := by
        unfold gDaux pullback normalRescaledMetric
        rw [Matrix.mul_smul, Matrix.smul_mul]
      _ = normalRescaledMetric gB (fun x => σ' (h.base x) / σB x) x := by
        rw [hx]
        unfold normalRescaledMetric
        rw [hb]
        unfold normalRescaledMetric
        rw [smul_smul, div_pow, div_mul_cancel₀ _ (pow_ne_zero 2 hn)]
  have hDLift : ∀ᶠ y in 𝓝 (0 : MPt),
      HasSameAuxiliaryWholeSectionAt (id : MPt → MPt) gD σ' Λ y ∧
      normalProlongationLambda gDaux σ' y = Λ ∧
      normalTractorScaleChange gDaux (fun z => (σ' z)⁻¹) y (ID y) = trI Λ :=
    h5_target_whole_section hProp54 hJetCalc hEin hσ' hσ'_ne
  have hH : Tendsto h.base (𝓝 (0 : MPt)) (𝓝 (0 : MPt)) := by
    have ht : Tendsto h.base (𝓝 (0 : MPt)) (𝓝 (h.base 0)) := hIso.1.continuousAt
    simpa only [hIso.2.1] using ht
  refine ⟨r, hr, hr0, hσ', hσ'0, hSq.mono (fun _ hy => hy.1),
    hChartC, hAuxC, hScaled, ?_⟩
  filter_upwards [hH.eventually hDLift, hChartC, isOpen_ball.mem_nhds (mem_ball_self hrB)]
    with x hxD hxC hxB
  obtain ⟨hWholeD, hNumD, hDPhysical⟩ := hxD
  have hb := hBAt x hxB
  rw [one_mul] at hb
  refine ⟨hWholeD, hb.1, hNumD, hb.2.2.2.2.1, hDPhysical, ?_⟩
  rw [hDPhysical, h5_coord_physical_tractor]
  have hLast : normalTractorScaleChange gC σB x (trI Λ) =
      normalTractorScaleChange (pullback χB (W.metric p 1)) σB x (trI Λ) := by
    unfold normalTractorScaleChange normalScaleUpsilon normalGradient
    rw [hxC]
  rw [hLast]
  have hSel : selectedAuxiliaryTractor χB (W.metric p 1) σB Λ x = IB x :=
    funext hb.2.1
  unfold selectedAuxiliaryTractor at hSel
  rw [h5_coord_physical_tractor] at hSel
  exact hSel

end ProjectiveTwistorEinsteinGerms.Cards

end
