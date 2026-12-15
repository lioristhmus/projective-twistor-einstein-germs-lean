module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_5_trial_one_weight_d9_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_5_trial_one_weight_graph_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_ft14_light_stage_readout_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_ft13_eikonal_linearize_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_ft13_contact_to_metric_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_ft13_linearized_curvature_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_ft14_step_jet_calculus_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_ft3_trial_schouten_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_5_actual_defect_to_schouten_class_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_5_d9_executed_finite_trial_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_poly_pderiv_hom
public import ProjectiveTwistorEinsteinGerms.Curvature.GenericAnalyticGeodesic
public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields CoordinateCurvature Amplitude Metric Matrix Set Filter
open ActualSpinTaylor MultiParameterNativeJets ActualMetricCovariantSlotCommutator
open scoped NNReal Topology BigOperators

private theorem weightD9_ampTaylorCoeff_const_mul (c : ℂ) (f : ℂ → ℂ) (k : ℕ) :
    ampTaylorCoeff (fun ε => c * f ε) k = c * ampTaylorCoeff f k := by
  simp only [ampTaylorCoeff, smul_eq_mul, iteratedDeriv_const_mul_field]
  ring

private theorem weightD9_ampTaylorCoeff_sub {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0)
    (hg : AnalyticAt ℂ g 0) (k : ℕ) :
    ampTaylorCoeff (fun ε => f ε - g ε) k = ampTaylorCoeff f k - ampTaylorCoeff g k := by
  simp only [ampTaylorCoeff, iteratedDeriv_fun_sub hf.contDiffAt hg.contDiffAt, smul_sub]

private theorem weightD9_ampTaylorCoeff_comm (jet : T_5_ft14_step_jet_calculus_v1)
    {H : ℂ × ℂ → ℂ} (hH : AnalyticAt ℂ H (0, 0)) (k n : ℕ) :
    ampTaylorCoeff (fun t => ampTaylorCoeff (fun ε => H (ε, t)) k) n =
      ampTaylorCoeff (fun ε => ampTaylorCoeff (fun t => H (ε, t)) n) k := by
  have hiter : ∀ m : ℕ, ∀ {F : ℂ × ℂ → ℂ}, AnalyticAt ℂ F (0, 0) →
      iteratedDeriv m (fun t => ampTaylorCoeff (fun ε => F (ε, t)) k) 0 =
        ampTaylorCoeff (fun ε => iteratedDeriv m (fun t => F (ε, t)) 0) k := by
    intro m
    induction m with
    | zero =>
      intro F _
      simp [iteratedDeriv_zero]
    | succ m ih =>
      intro F hF
      let F' : ℂ × ℂ → ℂ := fun p => deriv (fun s => F (p.1, s)) p.2
      have hF' : AnalyticAt ℂ F' (0, 0) := jet.2.1.2.1 hF
      have hev : deriv (fun t => ampTaylorCoeff (fun ε => F (ε, t)) k) =ᶠ[𝓝 (0 : ℂ)]
          fun t => ampTaylorCoeff (fun ε => F' (ε, t)) k := by
        have hcont : ContinuousAt (fun t : ℂ => ((0 : ℂ), t)) 0 :=
          continuousAt_const.prodMk continuousAt_id
        exact (hcont.eventually hF.eventually_analyticAt).mono fun t ht =>
          (jet.2.1.2.2.1 ht k).2
      rw [iteratedDeriv_succ', hev.iteratedDeriv_eq m, ih hF']
      have hev2 : (fun ε => iteratedDeriv m (fun t => F' (ε, t)) 0) =
          fun ε => iteratedDeriv (m + 1) (fun t => F (ε, t)) 0 :=
        funext fun ε => by rw [iteratedDeriv_succ']
      rw [hev2]
  calc ampTaylorCoeff (fun t => ampTaylorCoeff (fun ε => H (ε, t)) k) n
      = (n.factorial : ℂ)⁻¹ * iteratedDeriv n (fun t => ampTaylorCoeff (fun ε => H (ε, t)) k) 0 := by
          simp only [ampTaylorCoeff, smul_eq_mul]
    _ = (n.factorial : ℂ)⁻¹ * ampTaylorCoeff (fun ε => iteratedDeriv n (fun t => H (ε, t)) 0) k := by
          rw [hiter n hH]
    _ = ampTaylorCoeff (fun ε => (n.factorial : ℂ)⁻¹ * iteratedDeriv n (fun t => H (ε, t)) 0) k :=
          (weightD9_ampTaylorCoeff_const_mul _ _ k).symm
    _ = ampTaylorCoeff (fun ε => ampTaylorCoeff (fun t => H (ε, t)) n) k := by
          simp only [ampTaylorCoeff, smul_eq_mul]

private theorem weightD9_ricci_joint_analyticAt (g : ℂ → MetricField) (y : MPt)
    (hg : ∀ a b, AnalyticAt ℂ (fun p : ℂ × MPt => g p.1 p.2 a b) (0, y))
    (hdet : (g 0 y).det ≠ 0) (b c : Index) :
    AnalyticAt ℂ (fun p : ℂ × MPt => generationRicci (g p.1) p.2 b c) (0, y) := by
  have hraised : ∀ a p q m : Index, AnalyticAt ℂ (fun u : ℂ × MPt =>
      raisedCurvature (g u.1) (ordinaryMetricInverse (g u.1)) u.2 a p q m) (0, y) :=
    fun a p q m => by
      have conn := GenericAnalyticGeodesic.analyticAt_connection_joint g hg hdet
      unfold raisedCurvature
      exact ((analyticAt_coordinatePartial (conn p q m) a).fun_sub
        (analyticAt_coordinatePartial (conn a q m) p)).fun_add
        (Finset.analyticAt_fun_sum Finset.univ fun n _ =>
          ((conn a n m).fun_mul (conn p q n)).fun_sub ((conn p n m).fun_mul (conn a q n)))
  unfold generationRicci WaveMetricGeometry.ricci curvature
  exact Finset.analyticAt_fun_sum Finset.univ fun a _ =>
    Finset.analyticAt_fun_sum Finset.univ fun e _ =>
      (GenericAnalyticGeodesic.analyticAt_inverse_component g hg hdet a e).fun_mul
        (Finset.analyticAt_fun_sum Finset.univ fun m _ =>
          (hg e m).fun_mul (hraised a b c m))

private theorem weightD9_schouten_joint_analyticAt (g : ℂ → MetricField) (y : MPt)
    (hg : ∀ a b, AnalyticAt ℂ (fun p : ℂ × MPt => g p.1 p.2 a b) (0, y))
    (hdet : (g 0 y).det ≠ 0) (b c : Index) :
    AnalyticAt ℂ (fun p : ℂ × MPt => generationTraceFreeSchouten (g p.1) p.2 b c) (0, y) := by
  have htr : AnalyticAt ℂ (fun p : ℂ × MPt => generationEinsteinTrace (g p.1) p.2) (0, y) := by
    unfold generationEinsteinTrace
    exact (Finset.analyticAt_fun_sum Finset.univ fun a _ =>
      Finset.analyticAt_fun_sum Finset.univ fun d _ =>
        (GenericAnalyticGeodesic.analyticAt_inverse_component g hg hdet a d).fun_mul
          (weightD9_ricci_joint_analyticAt g y hg hdet a d)).div_const
  unfold generationTraceFreeSchouten
  exact ((weightD9_ricci_joint_analyticAt g y hg hdet b c).fun_sub (htr.fun_mul (hg b c))).div_const

private theorem weightD9_auxAnalytic {N : ℕ} {C : GenerationStage (N+1)}
    {rPt rDir ρ : ℝ} {d : ℂ → MPt → ℂ} {T : SourceStageReadout}
    (hd : FT14LightStageDensityHyp C rPt d)
    (hcan : FT14CanonicalReadoutData C rPt rDir ρ d ft14LightConstBundle T)
    (x : MPt) (hx : x ∈ ball (0 : MPt) rPt) (i j : Index) :
    AnalyticAt ℂ (fun z : ℂ × MPt =>
      trialMetricOfGraph (fun e => ft4GraphLift C.graph e (false,false)) z.1 z.2 i j) (0,x) := by
  let A := trialMetricOfGraph (fun e => ft4GraphLift C.graph e (false,false))
  have hraw : T.lift.rawMetric = ft5RawOfAux (fun e => ft4GraphLift C.graph e (false,false)) d :=
    hcan.2.2.2.2.2.2.1
  have ha := (hd x hx).1
  have hg := (hcan.2.2.2.2.2.2.2.2.2.1.2.2.2.1 x (by rw [hcan.1]; exact hx)).2 i j
  have hn : ∀ᶠ z : ℂ × MPt in 𝓝 (0,x), d z.1 z.2 ≠ 0 :=
    ha.continuousAt.eventually_ne ((hd x hx).2.1)
  apply ((ha.fun_pow 2).fun_mul hg).congr
  filter_upwards [hn] with z hz
  rw [hraw]
  change d z.1 z.2 ^ 2 * ((d z.1 z.2 ^ 2)⁻¹ * A z.1 z.2 i j) = A z.1 z.2 i j
  rw [← mul_assoc,mul_inv_cancel₀ (pow_ne_zero _ hz),one_mul]

private theorem weightD9_auxFlat {N : ℕ} {C : GenerationStage (N+1)}
    {rPt rDir ρ : ℝ} {d : ℂ → MPt → ℂ} {T : SourceStageReadout}
    (hcan : FT14CanonicalReadoutData C rPt rDir ρ d ft14LightConstBundle T)
    (x : MPt) (hx : x ∈ ball (0 : MPt) rPt) (hd : d 0 x = 1) :
    trialMetricOfGraph (fun e => ft4GraphLift C.graph e (false,false)) 0 x = FixedTangent.metric := by
  have h := hcan.2.2.2.2.2.2.2.2.2.2.2.2.1 x hx (by simp [hd])
  rw [hcan.2.2.2.2.2.2.1] at h
  simpa [ft5RawOfAux,hd] using h

private theorem weightD9_constBundle {M : ℕ} (C : GenerationStage M) :
    FT14LightBundleAnalytic C ft14LightConstBundle :=
  ⟨fun _ _ _ _ => ⟨analyticAt_const, fun _ _ => analyticAt_const⟩,
   fun _ _ _ _ => ⟨fun _ => analyticAt_const, analyticAt_const, analyticAt_const, analyticAt_const⟩⟩

private theorem weightD9_oneTerm {P : GenerationPresentation} (hP : IsP59RepairPresentation P)
    (m : ℕ) (v : D5C (m+2)) (i j : K5Chart) (z : P9Pt) :
    HasSum (fun n : ℕ =>
      P.liftCorrection (n+2) (if h : n = m then h.symm ▸ v else 0) i j z)
      (P.liftCorrection (m+2) v i j z) := by
  let f := fun n : ℕ =>
    P.liftCorrection (n+2) (if h : n = m then h.symm ▸ v else 0) i j z
  have hv : f m = P.liftCorrection (m+2) v i j z := by simp [f]
  rw [← hv]
  apply hasSum_single m
  intro n hn
  simp [hn, hP.2.2.2.2.1 (n+2) (by omega)]

private theorem weightD9_radial_analytic (jet : T_5_ft14_step_jet_calculus_v1)
    {F : ℂ × ℂ → ℂ} (hF : AnalyticAt ℂ F (0,0)) (n : ℕ) :
    AnalyticAt ℂ (fun t : ℂ => ampTaylorCoeff (fun ε => F (ε,t)) n) 0 :=
  (jet.2.1.2.2.1 hF n).1

private theorem weightD9_radialSchouten
    (jet : T_5_ft14_step_jet_calculus_v1) (curve : T_5_ft13_linearized_curvature_v1)
    {N m : ℕ} {g₀ g₁ : ℂ → MetricField} {β : ℝ} (hβ : 0 < β)
    (hg₀ : ∀ x ∈ ball (0 : MPt) β, ∀ a b,
      AnalyticAt ℂ (fun z : ℂ × MPt => g₀ z.1 z.2 a b) (0,x))
    (hg₁ : ∀ x ∈ ball (0 : MPt) β, ∀ a b,
      AnalyticAt ℂ (fun z : ℂ × MPt => g₁ z.1 z.2 a b) (0,x))
    (g₀flat : ∀ x ∈ ball (0 : MPt) β, g₀ 0 x = FixedTangent.metric)
    (g₁flat : g₁ 0 0 = FixedTangent.metric)
    (hLow : ∀ x ∈ ball (0 : MPt) β, ∀ a b,
      jetTrunc N (fun e => g₁ e x a b) = jetTrunc N (fun e => g₀ e x a b))
    (A₀ A₁ : d5SymTF m)
    (hRead₀ : ft3TrialSchoutenReadout N g₀ (m+2) A₀)
    (hRead₁ : ft3TrialSchoutenReadout N g₁ (m+2) A₁)
    (h_poly : D5Tensor)
    (hEval : ∀ i j x, MvPolynomial.eval x (h_poly i j) =
      ampTaylorCoeff (fun t : ℂ =>
        ampTaylorCoeff (fun ε => g₁ ε (t • x) i j - g₀ ε (t • x) i j) (N+1)) (m+2)) :
    A₁.1 - A₀.1 = d5SchoutenTF h_poly := by
  have h0 : (0 : MPt) ∈ ball (0 : MPt) β := mem_ball_self hβ
  have hdet : FixedTangent.metric.det ≠ 0 := by
    have h := congrArg Matrix.det FixedTangent.metric_mul_self
    rw [Matrix.det_mul,Matrix.det_one] at h
    intro hd; rw [hd,zero_mul] at h; exact zero_ne_one h
  have lin := curve.1 isOpen_ball hg₀ hg₁ g₀flat hLow
  funext i j
  apply MvPolynomial.funext
  intro x
  change MvPolynomial.eval x (A₁.1 i j - A₀.1 i j) = _
  rw [map_sub,hRead₁ i j x,hRead₀ i j x]
  simp only [Nat.add_sub_cancel]
  let F₀ := fun z : ℂ × ℂ => generationTraceFreeSchouten (g₀ z.1) (z.2 • x) i j
  let F₁ := fun z : ℂ × ℂ => generationTraceFreeSchouten (g₁ z.1) (z.2 • x) i j
  have radial (g : ℂ → MetricField)
      (hg : AnalyticAt ℂ (fun z : ℂ × MPt => generationTraceFreeSchouten (g z.1) z.2 i j) (0,0)) :
      AnalyticAt ℂ (fun z : ℂ × ℂ => generationTraceFreeSchouten (g z.1) (z.2 • x) i j) (0,0) :=
    AnalyticAt.comp
      (g := fun z : ℂ × MPt => generationTraceFreeSchouten (g z.1) z.2 i j)
      (f := fun z : ℂ × ℂ => (z.1,z.2 • x)) (x := ((0 : ℂ), (0 : ℂ)))
      (by simpa only [zero_smul] using hg)
      (analyticAt_fst.prod (analyticAt_snd.smul analyticAt_const))
  have hP₀ : AnalyticAt ℂ F₀ (0,0) := radial g₀
    (weightD9_schouten_joint_analyticAt g₀ 0 (hg₀ 0 h0) (by rw [g₀flat 0 h0]; exact hdet) i j)
  have hP₁ : AnalyticAt ℂ F₁ (0,0) := radial g₁
    (weightD9_schouten_joint_analyticAt g₁ 0 (hg₁ 0 h0) (by rw [g₁flat]; exact hdet) i j)
  change ampTaylorCoeff (fun ε => ampTaylorCoeff (fun t => F₁ (ε,t)) m) (N+1) -
      ampTaylorCoeff (fun ε => ampTaylorCoeff (fun t => F₀ (ε,t)) m) (N+1) = _
  rw [← weightD9_ampTaylorCoeff_comm jet hP₁, ← weightD9_ampTaylorCoeff_comm jet hP₀,
    ← weightD9_ampTaylorCoeff_sub (weightD9_radial_analytic jet hP₁ _) (weightD9_radial_analytic jet hP₀ _) _]
  let h := fun y i j => ampTaylorCoeff (fun ε => g₁ ε y i j - g₀ ε y i j) (N+1)
  have hc : ContinuousAt (fun t : ℂ => t • x) (0 : ℂ) :=
    continuousAt_id.smul continuousAt_const
  have hnear : ∀ᶠ t : ℂ in 𝓝 0, t • x ∈ ball (0 : MPt) β := hc.eventually (by
    change ∀ᶠ y in 𝓝 ((0 : ℂ) • x), y ∈ ball (0 : MPt) β
    rw [zero_smul]
    exact isOpen_ball.mem_nhds h0)
  have hev :
      (fun t => ampTaylorCoeff (fun ε => F₁ (ε,t)) (N+1) -
        ampTaylorCoeff (fun ε => F₀ (ε,t)) (N+1)) =ᶠ[𝓝 (0 : ℂ)]
      fun t => ft13LinSchoutenTF h (t • x) i j := by
    have near₀ := (continuousAt_const.prodMk continuousAt_id : ContinuousAt
      (fun t : ℂ => ((0 : ℂ), t)) 0).eventually hP₀.eventually_analyticAt
    have near₁ := (continuousAt_const.prodMk continuousAt_id : ContinuousAt
      (fun t : ℂ => ((0 : ℂ), t)) 0).eventually hP₁.eventually_analyticAt
    filter_upwards [hnear,near₀,near₁] with t ht ht₀ ht₁
    have an₀ : AnalyticAt ℂ (fun ε => F₀ (ε,t)) 0 :=
      ht₀.comp (f := fun ε : ℂ => (ε,t)) (analyticAt_id.prod analyticAt_const)
    have an₁ : AnalyticAt ℂ (fun ε => F₁ (ε,t)) 0 :=
      ht₁.comp (f := fun ε : ℂ => (ε,t)) (analyticAt_id.prod analyticAt_const)
    rw [← weightD9_ampTaylorCoeff_sub an₁ an₀]
    exact (lin.2.2.2.2.1 (t • x) ht i j).2
  have eqTop : ampTaylorCoeff (fun t => ampTaylorCoeff (fun ε => F₁ (ε,t)) (N+1) -
        ampTaylorCoeff (fun ε => F₀ (ε,t)) (N+1)) m =
      ampTaylorCoeff (fun t => ft13LinSchoutenTF h (t • x) i j) m := by
    change ((m.factorial : ℂ))⁻¹ • iteratedDeriv m
        (fun t => ampTaylorCoeff (fun ε => F₁ (ε,t)) (N+1) -
          ampTaylorCoeff (fun ε => F₀ (ε,t)) (N+1)) 0 =
      ((m.factorial : ℂ))⁻¹ • iteratedDeriv m (fun t => ft13LinSchoutenTF h (t • x) i j) 0
    rw [hev.iteratedDeriv_eq m]
  rw [eqTop]
  exact lin.2.2.2.2.2 h0 m h_poly hEval i j x

/-- Jointly analytic curvature followed by the actual two finite spin projections. -/
private theorem weightD9_coordPartial_eq_fderiv {f : MPt → ℂ} {x : MPt}
    (hf : DifferentiableAt ℂ f x) (a : Index) :
    coordPartial a f x = fderiv ℂ f x (Pi.single a 1) := by
  have he : (fun t : ℂ => shift x a t) = fun t => x + t • Pi.single a (1 : ℂ) := by
    funext t j; by_cases hj : j = a
    · subst hj; simp [shift]
    · simp [shift, hj]
  have h0 : x + (0 : ℂ) • Pi.single a (1 : ℂ) = x := by simp
  have h1 := hf.hasFDerivAt
  rw [← h0] at h1
  have hcomp := h1.comp_hasDerivAt 0
    (((hasDerivAt_id (0 : ℂ)).smul_const (Pi.single a (1 : ℂ) : MPt)).const_add x)
  simpa only [coordPartial, he, Function.comp_def, id_eq, h0, one_smul] using hcomp.deriv

private theorem weightD9_joint_coordPartial_analyticAt {F : ℂ × MPt → ℂ} {x : MPt}
    (hF : AnalyticAt ℂ F (0, x)) (a : Index) :
    AnalyticAt ℂ (fun p : ℂ × MPt => coordPartial a (fun y => F (p.1, y)) p.2) (0, x) := by
  let ev : ((ℂ × MPt) →L[ℂ] ℂ) →L[ℂ] ℂ :=
    ContinuousLinearMap.apply ℂ ℂ ((0 : ℂ), (Pi.single a (1 : ℂ) : MPt))
  have hdir : AnalyticAt ℂ (fun p : ℂ × MPt => fderiv ℂ F p (0, Pi.single a 1)) (0, x) :=
    (ev.analyticAt _).comp hF.fderiv
  refine hdir.congr ?_
  exact hF.eventually_analyticAt.mono fun p hp => by
    dsimp only
    have hcomp : HasFDerivAt (fun y : MPt => F (p.1, y))
        (fderiv ℂ F p ∘L ContinuousLinearMap.prod 0 (ContinuousLinearMap.id ℂ MPt)) p.2 :=
      hp.differentiableAt.hasFDerivAt.comp p.2
        ((hasFDerivAt_const (𝕜 := ℂ) p.1 p.2).prodMk (hasFDerivAt_id p.2))
    rw [weightD9_coordPartial_eq_fderiv hcomp.differentiableAt a, hcomp.fderiv]; rfl

private theorem weightD9_ricci_trace_joint_analyticAt {g : ℂ → MetricField} {x : MPt}
    (hg : ∀ a b, AnalyticAt ℂ (fun p : ℂ × MPt => g p.1 p.2 a b) (0, x))
    (hdet : (g 0 x).det ≠ 0) :
    (∀ b c, AnalyticAt ℂ (fun p : ℂ × MPt => generationRicci (g p.1) p.2 b c) (0, x)) ∧
    AnalyticAt ℂ (fun p : ℂ × MPt => generationEinsteinTrace (g p.1) p.2) (0, x) := by
  have hinv : ∀ a b, AnalyticAt ℂ (fun p : ℂ × MPt => ordinaryMetricInverse (g p.1) p.2 a b) (0, x) :=
    fun a b => AnalyticMatrixInverse.analyticAt_inverse_component (fun p : ℂ × MPt => g p.1 p.2) hg hdet a b
  have hdiv_c : ∀ {F : ℂ × MPt → ℂ}, AnalyticAt ℂ F (0, x) → ∀ c : ℂ,
      AnalyticAt ℂ (fun p : ℂ × MPt => F p / c) (0, x) := fun hFa c => by
    simpa only [div_eq_mul_inv] using hFa.fun_mul analyticAt_const
  have hconn : ∀ p₁ q₁ m₁, AnalyticAt ℂ (fun p : ℂ × MPt =>
      connection (g p.1) (ordinaryMetricInverse (g p.1)) p.2 p₁ q₁ m₁) (0, x) := fun p₁ q₁ m₁ => by
    simp only [connection, Matrix.mulVec, dotProduct, lowerConnection, metricFirst]
    exact Finset.analyticAt_fun_sum Finset.univ fun n _ =>
      (hinv m₁ n).fun_mul (hdiv_c (((weightD9_joint_coordPartial_analyticAt (hg q₁ n) p₁).fun_add
        (weightD9_joint_coordPartial_analyticAt (hg p₁ n) q₁)).fun_sub
        (weightD9_joint_coordPartial_analyticAt (hg p₁ q₁) n)) 2)
  have hRic : ∀ b c, AnalyticAt ℂ (fun p : ℂ × MPt => generationRicci (g p.1) p.2 b c) (0, x) := fun b c => by
    unfold generationRicci WaveMetricGeometry.ricci curvature raisedCurvature
    exact Finset.analyticAt_fun_sum Finset.univ fun a₁ _ =>
      Finset.analyticAt_fun_sum Finset.univ fun d₁ _ =>
        (hinv a₁ d₁).fun_mul (Finset.analyticAt_fun_sum Finset.univ fun e₁ _ =>
          (hg d₁ e₁).fun_mul (((weightD9_joint_coordPartial_analyticAt (hconn b c e₁) a₁).fun_sub
            (weightD9_joint_coordPartial_analyticAt (hconn a₁ c e₁) b)).fun_add
            (Finset.analyticAt_fun_sum Finset.univ fun n _ =>
              ((hconn a₁ n e₁).fun_mul (hconn b c n)).fun_sub
                ((hconn b n e₁).fun_mul (hconn a₁ c n)))))
  refine ⟨hRic, ?_⟩
  unfold generationEinsteinTrace
  exact hdiv_c (Finset.analyticAt_fun_sum Finset.univ fun i _ =>
    Finset.analyticAt_fun_sum Finset.univ fun j _ => (hinv i j).fun_mul (hRic i j)) 4

private theorem weightD9_riemannJet_joint_analyticAt {g : ℂ → MetricField} {x : MPt}
    (hg : ∀ a b, AnalyticAt ℂ (fun p : ℂ × MPt => g p.1 p.2 a b) (0, x))
    (hdet : (g 0 x).det ≠ 0) (r : ℕ) (v : CoordinateCovariantJets.Slots r → Index) :
    AnalyticAt ℂ (fun p : ℂ × MPt => ActualFullRiemannJets.riemannJet (g p.1) r p.2 v) (0, x) := by
  have hinv : ∀ a b, AnalyticAt ℂ (fun p : ℂ × MPt => ordinaryMetricInverse (g p.1) p.2 a b) (0, x) :=
    fun a b => AnalyticMatrixInverse.analyticAt_inverse_component (fun p : ℂ × MPt => g p.1 p.2) hg hdet a b
  have hdiv_c : ∀ {F : ℂ × MPt → ℂ}, AnalyticAt ℂ F (0, x) → ∀ c : ℂ,
      AnalyticAt ℂ (fun p : ℂ × MPt => F p / c) (0, x) := fun hFa c => by
    simpa only [div_eq_mul_inv] using hFa.fun_mul analyticAt_const
  have hconn : ∀ p₁ q₁ m₁, AnalyticAt ℂ (fun p : ℂ × MPt =>
      connection (g p.1) (ordinaryMetricInverse (g p.1)) p.2 p₁ q₁ m₁) (0, x) := fun p₁ q₁ m₁ => by
    simp only [connection, Matrix.mulVec, dotProduct, lowerConnection, metricFirst]
    exact Finset.analyticAt_fun_sum Finset.univ fun n _ =>
      (hinv m₁ n).fun_mul (hdiv_c (((weightD9_joint_coordPartial_analyticAt (hg q₁ n) p₁).fun_add
        (weightD9_joint_coordPartial_analyticAt (hg p₁ n) q₁)).fun_sub
        (weightD9_joint_coordPartial_analyticAt (hg p₁ q₁) n)) 2)
  have hcurv : ∀ a b c d, AnalyticAt ℂ (fun p : ℂ × MPt =>
      curvature (g p.1) (ordinaryMetricInverse (g p.1)) p.2 a b c d) (0, x) := fun a b c d => by
    unfold curvature raisedCurvature
    exact Finset.analyticAt_fun_sum Finset.univ fun e₁ _ =>
      (hg d e₁).fun_mul (((weightD9_joint_coordPartial_analyticAt (hconn b c e₁) a).fun_sub
        (weightD9_joint_coordPartial_analyticAt (hconn a c e₁) b)).fun_add
        (Finset.analyticAt_fun_sum Finset.univ fun n _ =>
          ((hconn a n e₁).fun_mul (hconn b c n)).fun_sub
            ((hconn b n e₁).fun_mul (hconn a c n))))
  induction r with
  | zero =>
      exact hcurv (v (.inr 0)) (v (.inr 1)) (v (.inr 2)) (v (.inr 3))
  | succ r ih =>
      change AnalyticAt ℂ (fun p : ℂ × MPt =>
        coordPartial (v (.inl 0)) (fun y => ActualFullRiemannJets.riemannJet (g p.1) r y
          (CoordinateCovariantJets.tail v)) p.2 -
          ∑ s : CoordinateCovariantJets.Slots r, ∑ m : Index,
            connection (g p.1) (ordinaryMetricInverse (g p.1)) p.2
              (v (.inl 0)) (CoordinateCovariantJets.tail v s) m *
              ActualFullRiemannJets.riemannJet (g p.1) r p.2
                (Function.update (CoordinateCovariantJets.tail v) s m)) (0, x)
      apply (weightD9_joint_coordPartial_analyticAt (ih (CoordinateCovariantJets.tail v)) (v (.inl 0))).fun_sub
      exact Finset.analyticAt_fun_sum Finset.univ fun s _ =>
        Finset.analyticAt_fun_sum Finset.univ fun m _ =>
          (hconn _ _ m).fun_mul (ih _)

private theorem weightD9_germRecordComp_analyticAt {g : ℂ → MetricField} {Λ : ℂ → ℂ}
    (hg : ∀ a b, AnalyticAt ℂ (fun p : ℂ × MPt => g p.1 p.2 a b) (0, 0))
    (hdet : (g 0 0).det ≠ 0) (hΛ : AnalyticAt ℂ Λ 0) (r a₁ j : ℕ) :
    AnalyticAt ℂ (fun ε => residuePlusComp r (germPlusRecord (Λ ε) (g ε) r) a₁ j) 0 ∧
    AnalyticAt ℂ (fun ε => residueMinusComp r (germMinusRecord (Λ ε) (g ε) r) a₁ j) 0 := by
  let J : ℂ → HighestCurvature.Jet r := fun ε =>
    FiniteCurvature.atOrderJet r
      (ActualPointMarkedScalarProjection.framedFamily (LinearEquiv.refl ℂ Point)
        (ActualFullRiemannJets.riemannJet (g ε)) 0) -
    FiniteCurvature.scalarJet r (Λ ε)
  have hJ : ∀ v a b c d, AnalyticAt ℂ (fun ε => J ε v a b c d) 0 := fun v a b c d => by
    have h1 : (fun ε => FiniteCurvature.atOrderJet r
        (ActualPointMarkedScalarProjection.framedFamily (LinearEquiv.refl ℂ Point)
          (ActualFullRiemannJets.riemannJet (g ε)) 0) v a b c d) =
        fun ε => ActualFullRiemannJets.riemannJet (g ε) r 0 (Sum.elim v ![a, b, c, d]) := by
      funext ε
      simp only [FiniteCurvature.atOrderJet, ActualPointMarkedScalarProjection.framedFamily,
        TensorCurvature.rawOfFamily_ofFn, TensorCurvature.components_tensor]
      have hrefl : (fun i : Index => (LinearEquiv.refl ℂ Point) (Pi.single i (1 : ℂ))) =
          fun i => Pi.single i (1 : ℂ) := rfl
      rw [hrefl, FrameContraction.transform_identity]
    have hA1 : AnalyticAt ℂ (fun ε => ActualFullRiemannJets.riemannJet (g ε) r 0 (Sum.elim v ![a, b, c, d])) 0 :=
      AnalyticAt.comp
        (g := fun p : ℂ × MPt => ActualFullRiemannJets.riemannJet (g p.1) r p.2 (Sum.elim v ![a, b, c, d]))
        (f := fun ε => (ε, (0 : MPt))) (weightD9_riemannJet_joint_analyticAt hg hdet r _) (analyticAt_id.prod analyticAt_const)
    have hA2 : AnalyticAt ℂ (fun ε => FiniteCurvature.scalarJet r (Λ ε) v a b c d) 0 := by
      cases r with
      | zero =>
        change AnalyticAt ℂ (fun ε => (Λ ε / 3) * (FixedTangent.metric a d * FixedTangent.metric b c -
          FixedTangent.metric b d * FixedTangent.metric a c)) 0
        have hdiv : AnalyticAt ℂ (fun ε => Λ ε / 3) 0 := by
          simpa only [div_eq_mul_inv] using hΛ.fun_mul (analyticAt_const (v := (3 : ℂ)⁻¹))
        exact hdiv.fun_mul analyticAt_const
      | succ _ => exact analyticAt_const
    have hA1' : AnalyticAt ℂ (fun ε => FiniteCurvature.atOrderJet r
        (ActualPointMarkedScalarProjection.framedFamily (LinearEquiv.refl ℂ Point)
          (ActualFullRiemannJets.riemannJet (g ε)) 0) v a b c d) 0 := by
      rw [h1]; exact hA1
    show AnalyticAt ℂ (fun ε => FiniteCurvature.atOrderJet r
        (ActualPointMarkedScalarProjection.framedFamily (LinearEquiv.refl ℂ Point)
          (ActualFullRiemannJets.riemannJet (g ε)) 0) v a b c d -
        FiniteCurvature.scalarJet r (Λ ε) v a b c d) 0
    exact hA1'.fun_sub hA2
  have hproj : ∀ (neg : Bool) (k : Fin ((r + 4) + 1) × Fin (r + 1)),
      AnalyticAt ℂ (fun ε => FiniteCurvature.projectionCoordinate neg k (J ε)) 0 := fun neg k => by
    unfold FiniteCurvature.projectionCoordinate
    simp only [LinearMap.smul_apply, LinearMap.sum_apply, smul_eq_mul]
    refine analyticAt_const.fun_mul (Finset.analyticAt_fun_sum Finset.univ fun σ _ =>
      Finset.analyticAt_fun_sum Finset.univ fun τ _ => ?_)
    cases neg
    · simp only [FiniteCurvature.chiralCoordinate, FiniteCurvature.coordinate, Bool.false_eq_true,
        ↓reduceIte, LinearMap.smul_apply, LinearMap.sum_apply, LinearMap.coe_mk, AddHom.coe_mk, smul_eq_mul]
      exact analyticAt_const.fun_mul (Finset.analyticAt_fun_sum Finset.univ fun a' _ =>
        Finset.analyticAt_fun_sum Finset.univ fun b' _ =>
          Finset.analyticAt_fun_sum Finset.univ fun c' _ =>
            Finset.analyticAt_fun_sum Finset.univ fun d' _ =>
              analyticAt_const.fun_mul (hJ _ _ _ _ _))
    · simp only [FiniteCurvature.chiralCoordinate, FiniteCurvature.coordinate, ↓reduceIte,
        LinearMap.smul_apply, LinearMap.sum_apply, LinearMap.coe_mk, AddHom.coe_mk, smul_eq_mul]
      exact analyticAt_const.fun_mul (Finset.analyticAt_fun_sum Finset.univ fun a' _ =>
        Finset.analyticAt_fun_sum Finset.univ fun b' _ =>
          Finset.analyticAt_fun_sum Finset.univ fun c' _ =>
            Finset.analyticAt_fun_sum Finset.univ fun d' _ =>
              analyticAt_const.fun_mul (hJ _ _ _ _ _))
  constructor
  · by_cases h : a₁ ≤ r + 4 ∧ j ≤ r
    · let k : Fin ((r + 4) + 1) × Fin (r + 1) := (⟨a₁, Nat.lt_succ_of_le h.1⟩, ⟨j, Nat.lt_succ_of_le h.2⟩)
      have heq : (fun ε => residuePlusComp r (germPlusRecord (Λ ε) (g ε) r) a₁ j) =
          fun ε => FiniteCurvature.projectionCoordinate false k (J ε) := funext fun ε => by
        unfold residuePlusComp germPlusRecord germRecordPair FiniteCurvature.sourceProjection
        simp only [h, and_self, ↓reduceDIte]
        have hc := (FiniteCurvature.coefficientMap_projection_plus (J ε) k).symm
        change Spinor.mixedComponent ℂ (r + 4) r k.1 k.2 _ = _
        rw [hc]; rfl
      rw [heq]; exact hproj false k
    · have heq : (fun ε => residuePlusComp r (germPlusRecord (Λ ε) (g ε) r) a₁ j) = fun _ => 0 :=
        funext fun ε => by simp [residuePlusComp, h]
      rw [heq]; exact analyticAt_const
  · by_cases h : a₁ ≤ r ∧ j ≤ r + 4
    · let k : Fin ((r + 4) + 1) × Fin (r + 1) := (⟨j, Nat.lt_succ_of_le h.2⟩, ⟨a₁, Nat.lt_succ_of_le h.1⟩)
      have heq : (fun ε => residueMinusComp r (germMinusRecord (Λ ε) (g ε) r) a₁ j) =
          fun ε => FiniteCurvature.projectionCoordinate true k (J ε) := funext fun ε => by
        unfold residueMinusComp germMinusRecord germRecordPair FiniteCurvature.sourceProjection
        simp only [h, and_self, ↓reduceDIte]
        have hc := (FiniteCurvature.coefficientMap_projection_minus (J ε) k).symm
        change Spinor.mixedComponent ℂ r (r + 4) k.2 k.1 _ = _
        rw [hc]; rfl
      rw [heq]; exact hproj true k
    · have heq : (fun ε => residueMinusComp r (germMinusRecord (Λ ε) (g ε) r) a₁ j) = fun _ => 0 :=
        funext fun ε => by simp [residueMinusComp, h]
      rw [heq]; exact analyticAt_const

private theorem weightD9_record (curve : T_5_ft13_linearized_curvature_v1)
    {N m : ℕ} {g₀ g₁ : ℂ → MetricField} {β : ℝ} (hβ : 0 < β)
    (hg₀ : ∀ x ∈ ball (0 : MPt) β, ∀ a b,
      AnalyticAt ℂ (fun z : ℂ × MPt => g₀ z.1 z.2 a b) (0,x))
    (hg₁ : ∀ x ∈ ball (0 : MPt) β, ∀ a b,
      AnalyticAt ℂ (fun z : ℂ × MPt => g₁ z.1 z.2 a b) (0,x))
    (g₀flat : ∀ x ∈ ball (0 : MPt) β, g₀ 0 x = FixedTangent.metric)
    (g₁flat : g₁ 0 0 = FixedTangent.metric)
    (hLow : ∀ x ∈ ball (0 : MPt) β, ∀ a b,
      jetTrunc N (fun e => g₁ e x a b) = jetTrunc N (fun e => g₀ e x a b))
    (h_poly : D5Tensor)
    (hEval : ∀ i j x, MvPolynomial.eval x (h_poly i j) =
      ampTaylorCoeff (fun t : ℂ =>
        ampTaylorCoeff (fun ε => g₁ ε (t • x) i j - g₀ ε (t • x) i j) (N+1)) (m+2))
    (hZero : d5RecordFun m h_poly = 0) :
    trialCoefficientRecord g₁ (N+1) m = trialCoefficientRecord g₀ (N+1) m := by
  have h0 : (0 : MPt) ∈ ball (0 : MPt) β := mem_ball_self hβ
  have hdet : FixedTangent.metric.det ≠ 0 := by
    have h := congrArg Matrix.det FixedTangent.metric_mul_self
    rw [Matrix.det_mul,Matrix.det_one] at h
    intro hd; rw [hd,zero_mul] at h; exact zero_ne_one h
  have hd₀ : (g₀ 0 0).det ≠ 0 := by rw [g₀flat 0 h0]; exact hdet
  have hd₁ : (g₁ 0 0).det ≠ 0 := by rw [g₁flat]; exact hdet
  let Λ₀ : ℂ → ℂ := fun ε => generationEinsteinTrace (g₀ ε) 0
  let Λ₁ : ℂ → ℂ := fun ε => generationEinsteinTrace (g₁ ε) 0
  have hAn₀ : AnalyticAt ℂ Λ₀ 0 :=
    AnalyticAt.comp (f := fun ε : ℂ => (ε,(0 : MPt)))
      (weightD9_ricci_trace_joint_analyticAt (hg₀ 0 h0) hd₀).2 (analyticAt_id.prod analyticAt_const)
  have hAn₁ : AnalyticAt ℂ Λ₁ 0 :=
    AnalyticAt.comp (f := fun ε : ℂ => (ε,(0 : MPt)))
      (weightD9_ricci_trace_joint_analyticAt (hg₁ 0 h0) hd₁).2 (analyticAt_id.prod analyticAt_const)
  have hRec := curve.2.2.2.2.2.1 isOpen_ball h0 hg₀ hg₁ g₀flat hLow Λ₀ Λ₁ m h_poly hEval
  have plus (i j : ℕ) : trialPlusCoefficient g₁ (N+1) m i j =
      trialPlusCoefficient g₀ (N+1) m i j := by
    have hInf₀ := (weightD9_germRecordComp_analyticAt (hg₀ 0 h0) hd₀ hAn₀ m i j).1
    have hInf₁ := (weightD9_germRecordComp_analyticAt (hg₁ 0 h0) hd₁ hAn₁ m i j).1
    have hr := (hRec i j).1.2
    rw [weightD9_ampTaylorCoeff_sub hInf₁ hInf₀,hZero] at hr
    have hz : residuePlusComp m (0 : Spinor.FreePlus ℂ m) i j = 0 := by
      unfold residuePlusComp
      split_ifs <;> simp
    exact sub_eq_zero.mp (hr.trans hz)
  have minus (i j : ℕ) : trialMinusCoefficient g₁ (N+1) m i j =
      trialMinusCoefficient g₀ (N+1) m i j := by
    have hInf₀ := (weightD9_germRecordComp_analyticAt (hg₀ 0 h0) hd₀ hAn₀ m i j).2
    have hInf₁ := (weightD9_germRecordComp_analyticAt (hg₁ 0 h0) hd₁ hAn₁ m i j).2
    have hr := (hRec i j).2.2
    rw [weightD9_ampTaylorCoeff_sub hInf₁ hInf₀,hZero] at hr
    have hz : residueMinusComp m (0 : Spinor.FreeMinus ℂ m) i j = 0 := by
      unfold residueMinusComp
      split_ifs <;> simp
    exact sub_eq_zero.mp (hr.trans hz)
  exact Prod.ext
    (congrArg (Spinor.mixedRecordLinearEquiv ℂ (m+4) m).symm
      (funext fun ij => plus ij.1 ij.2))
    (congrArg (Spinor.mixedRecordLinearEquiv ℂ m (m+4)).symm
      (funext fun ij => minus ij.1 ij.2))

private theorem weightD9_trialRecord_read (g : ℂ → MetricField) (n r i j : ℕ) :
    residuePlusComp r (trialCoefficientRecord g n r).1 i j = trialPlusCoefficient g n r i j ∧
    residueMinusComp r (trialCoefficientRecord g n r).2 i j = trialMinusCoefficient g n r i j := by
  constructor
  · by_cases h : i ≤ r + 4 ∧ j ≤ r
    · simpa only [residuePlusComp, h, and_self, ↓reduceDIte, trialCoefficientRecord] using
        Spinor.mixedComponent_inverse ℂ (r + 4) r (fun ij => trialPlusCoefficient g n r ij.1 ij.2)
          ⟨i, Nat.lt_succ_of_le h.1⟩ ⟨j, Nat.lt_succ_of_le h.2⟩
    · simp [residuePlusComp, trialPlusCoefficient, h, ampTaylorCoeff]
  · by_cases h : i ≤ r ∧ j ≤ r + 4
    · simpa only [residueMinusComp, h, and_self, ↓reduceDIte, trialCoefficientRecord] using
        Spinor.mixedComponent_inverse ℂ r (r + 4) (fun ij => trialMinusCoefficient g n r ij.1 ij.2)
          ⟨i, Nat.lt_succ_of_le h.1⟩ ⟨j, Nat.lt_succ_of_le h.2⟩
    · simp [residueMinusComp, trialMinusCoefficient, h, ampTaylorCoeff]

private theorem weightD9_storedRecord {g : ℂ → MetricField} {N m : ℕ} {U : D5W (m+2)}
    (hU : ∀ i j : ℕ, residuePlusComp m U.1 i j = trialPlusCoefficient g (N+1) m i j ∧
      residueMinusComp m U.2 i j = trialMinusCoefficient g (N+1) m i j) :
    trialCoefficientRecord g (N+1) m = U := by
  apply Prod.ext
  · apply Spinor.mixedComponent_ext
    intro i j
    have hle : i.val ≤ m+4 ∧ j.val ≤ m := ⟨Nat.le_of_lt_succ i.isLt,Nat.le_of_lt_succ j.isLt⟩
    have h := (weightD9_trialRecord_read g (N+1) m i.val j.val).1.trans (hU i.val j.val).1.symm
    simpa [residuePlusComp,hle] using h
  · apply Spinor.mixedComponent_ext
    intro i j
    have hle : i.val ≤ m ∧ j.val ≤ m+4 := ⟨Nat.le_of_lt_succ i.isLt,Nat.le_of_lt_succ j.isLt⟩
    have h := (weightD9_trialRecord_read g (N+1) m i.val j.val).2.trans (hU i.val j.val).2.symm
    simpa [residueMinusComp,hle] using h

private theorem weightD9_coboundary_sub (A B : D5Tensor) (s t : P1P1Chart) (z : ℂ × ℂ) :
    wDelta (wTrialPrimitive A) s t z - wDelta (wTrialPrimitive B) s t z =
      wDelta (wTrialPrimitive (A-B)) s t z := by
  simp only [wDelta,wTrialPrimitive,wRayI2,wTensorValue,Pi.sub_apply,smul_sub,Finset.sum_sub_distrib,map_sub]
  abel

private theorem weightD9_overlap_mono {s r : ℝ} (hs : 0 < s) (hr : s ≤ r)
    {σ τ : P1P1Chart} {p : ℂ × ℂ} (hp : p ∈ p1p1Overlap s σ τ) :
    p ∈ p1p1Overlap r σ τ :=
  ⟨⟨hp.1.1.trans_le hr, fun h => (inv_anti₀ hs hr).trans_lt (hp.1.2 h)⟩,
   ⟨hp.2.1.trans_le hr, fun h => (inv_anti₀ hs hr).trans_lt (hp.2.2 h)⟩⟩

set_option maxHeartbeats 1000000 in
theorem S_h_5_trial_one_weight_d9_v1_v1
    (graph : T_h_5_trial_one_weight_graph_v1)
    (readout : T_5_ft14_light_stage_readout_v1)
    (eikonal : T_5_ft13_eikonal_linearize_v1)
    (ctm : T_5_ft13_contact_to_metric_v1)
    (curve : T_5_ft13_linearized_curvature_v1)
    (jet : T_5_ft14_step_jet_calculus_v1)
    (schouten : T_5_ft3_trial_schouten_v1)
    (actual : T_5_5_actual_defect_to_schouten_class_v1)
    (d9 : T_h_5_d9_executed_finite_trial_v1)
    (partials : T_5_poly_pderiv_hom) :
    T_h_5_trial_one_weight_d9_v1 := by
  classical
  intro k P a E N p V δprev Rprev rPt rDir η hP hFixed hPrev hp hNC m v hv C T₀ g₀ A₀ W
  obtain ⟨δ,r,δ',r',rb,rd,ρ,β,A,G,hδ,hr,hr3,hδ',hδle,hr',hrle,hβ,hβlo,hrb,hA,hAlo,hAold,
    hG,hOv,hLower,hZero,hVar⟩ := graph hP hFixed hPrev hp hNC m v
  let H := fun u : GenerationParam 1 => P.liftCorrection (m+2) ((u 0) • v)
  let S := fun u : GenerationParam 1 =>
    let B := addOpticalContactClass N P C (H u) δ r
    { B with
      chart := fun _ => k5Tube δ' r'
      overlap := supplementTubeOverlap δ' r'
      graph := G u }
  obtain ⟨rp₀,rd₀,ρ₀,R₀,d,h55,_,storedOptics,_⟩ := hNC
  have h55₀ : HasSec5StageTrialTheorem55Hyp P C T₀ rp₀ rd₀ ρ₀ R₀ d := h55
  obtain ⟨hp0,hG₀,hCu₀,hDen₀,hd₀,hCan₀,hSch₀,hR₀,hTube₀⟩ := h55₀
  have rb₀ : rb ≤ rp₀ := by rwa [hCan₀.1] at hrb
  let R := min R₀ r'
  have hR : 1 < R := lt_min hR₀ hr'
  have hTube₀' : ∃ e : ℝ, 0 < e ∧ ∀ i, k5Tube e R ⊆ C.chart i := by
    obtain ⟨e,he,h⟩ := hTube₀
    refine ⟨e,he, fun i z hz => h i ?_⟩
    exact ⟨hz.1,hz.2.1,hz.2.2.1,hz.2.2.2.1.trans_le (min_le_left _ _),
      hz.2.2.2.2.trans_le (min_le_left _ _)⟩
  have hTube (u : GenerationParam 1) : ∃ e : ℝ, 0 < e ∧ ∀ i, k5Tube e R ⊆ (S u).chart i := by
    refine ⟨δ',hδ',fun i z hz => ?_⟩
    exact ⟨hz.1,hz.2.1,hz.2.2.1,hz.2.2.2.1.trans_le (min_le_right _ _),
      hz.2.2.2.2.trans_le (min_le_right _ _)⟩
  have oldAtR : HasSec5StageTrialTheorem55Hyp P C T₀ rp₀ rd₀ ρ₀ R d :=
    ⟨hp0,hG₀,hCu₀,hDen₀,hd₀,hCan₀,hSch₀,hR,hTube₀'⟩
  have read₀ := d9.2.2.1 oldAtR (m+2)
  have a55₀ := (actual.1 C d T₀ hp0 hG₀ hCu₀ hDen₀ hd₀ hCan₀ hSch₀ hR hTube₀').2 m
  obtain ⟨coch₀,hr₀,I,hI,conn₀,c₀Eq,_,corr₀,_⟩ := a55₀
  let r₀ := h5D9Cochain C T₀ R (m+2)
  have hr₀' : WKernelZ1 R (m+2) r₀ := by
    dsimp only [r₀]
    rw [read₀]
    exact hr₀
  let c₀ : D5Q (m+2) := I (Submodule.Quotient.mk (⟨r₀,hr₀'⟩ : wKernelCocycles R (m+2)))
  have hc₀ : c₀ = Submodule.Quotient.mk A₀ := by
    unfold c₀ r₀
    exact congrArg (fun z : wKernelCocycles R (m+2) => I (Submodule.Quotient.mk z))
      (Subtype.ext read₀) |>.trans c₀Eq
  have hStore : c₀ = (E.stage (N+1) p).opticalClass (m+2) := by
    obtain ⟨_,_hRorig,J,hJ,_,eJ,_,_,_⟩ :=
      (actual.1 C d T₀ hp0 hG₀ hCu₀ hDen₀ hd₀ hCan₀ hSch₀ hR₀ hTube₀).2 m
    obtain ⟨_hr,eh⟩ := storedOptics m
    exact hc₀.trans (eJ.symm.trans (eh J hJ).1)
  have hBase : p ∈ a.base := hPrev.2.1 hp
  have hExec : HasSec5ExecutionTranscript P a E := hFixed.1.1
  have exec := hExec.2 p hBase N
  have originalRec := exec.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hStoredRec : trialCoefficientRecord g₀ (N+1) m = (E.stage (N+1) p).trialRecord (m+2) :=
    weightD9_storedRecord (fun i j => originalRec m i j)
  refine ⟨δ,r,δ',r',rb,rd,ρ,R,d,G,hR,hG,hr₀',I,hc₀,hStore,hI,?_⟩
  intro u hu
  have hG₁ : FT14LightStageGraphHyp P (S u) rb rd ρ := hG.2.2.2.2.1 u hu
  have hCu₁ := hG.1.2.2.2.2.2.1 u hu
  have hd₁ : ∀ x ∈ ball (0 : MPt) rb, d 0 x = 1 :=
    fun x hx => hd₀ x (ball_subset_ball rb₀ hx)
  have hDen₁ : FT14LightStageDensityHyp (S u) rb d :=
    fun x hx => hDen₀ x (ball_subset_ball rb₀ hx)
  obtain ⟨T,hCan₁⟩ := readout.1 (S u) d ft14LightConstBundle hp0 hG₁ hDen₁
    (weightD9_constBundle _)
  let g₁ := T.lift.rawMetric
  let U := ball (0 : MPt) β
  have hU : ∀ x ∈ U, x ∈ ball (0 : MPt) rb := fun _ hx => ball_subset_ball hβlo hx
  have hU₀ : ∀ x ∈ U, x ∈ ball (0 : MPt) rp₀ := fun _ hx => ball_subset_ball rb₀ (hU _ hx)
  have h0 : 0 ∈ U := mem_ball_self hβ
  have hBall : ∀ᶠ x in 𝓝 (0 : MPt), x ∈ U := isOpen_ball.mem_nhds h0
  have hA₀' : A ≤ rd₀ := by rwa [hCan₀.2.1] at hAold
  have hA₀inc : ball (0 : K5Dir) A ⊆ ball (0 : K5Dir) rd₀ := ball_subset_ball hA₀'
  have hA₁inc : ball (0 : K5Dir) A ⊆ ball (0 : K5Dir) rd := ball_subset_ball hAlo
  have hg₀h := hG₀.2.2.2.2.2.2.1
  have hg₁h := hG₁.2.2.2.2.2.2.1
  have hgr₀ := hG₀.2.2.2.2.2.2.2.1
  have hgr₁ := hG₁.2.2.2.2.2.2.2.1
  have heik₀ := hG₀.2.2.2.2.2.2.2.2.1
  have heik₁ := hG₁.2.2.2.2.2.2.2.2.1
  have hHol₀ : ∀ i, JetHolomorphicOn (N+1) (fun z : MPt × K5Dir => C.graph i z.1 z.2)
      (U ×ˢ ball (0 : K5Dir) A) := fun i n =>
    (hg₀h i n).mono (fun z hz => ⟨hU₀ z.1 hz.1,hA₀inc hz.2⟩)
  have hHol₁ : ∀ i, JetHolomorphicOn (N+1) (fun z : MPt × K5Dir => (S u).graph i z.1 z.2)
      (U ×ˢ ball (0 : K5Dir) A) := fun i n =>
    (hg₁h i n).mono (fun z hz => ⟨hU z.1 hz.1,hA₁inc hz.2⟩)
  have hLowG : ∀ x ∈ U, ∀ i q, q ∈ ball (0 : K5Dir) A →
      restriction N ((S u).graph i x q) = restriction N (C.graph i x q) := by
    intro x hx i q hq
    rw [← hZero x hx i q hq]
    exact (hLower u hu x (hU x hx) i q (hA₁inc hq)).trans
      (hLower 0 (mem_ball_self one_pos) x (hU x hx) i q (hA₁inc hq)).symm
  have hEik := eikonal.2 C (S u) hβ hA hHol₀ hHol₁
    (fun x hx => hgr₀ (false,false) x (hU₀ x hx)) (fun x hx => hgr₁ (false,false) x (hU x hx))
    (fun x hx q hq => hLowG x hx (false,false) q hq)
    (fun x hx q hq => heik₀ (false,false) x (hU₀ x hx) q (hA₀inc hq))
    (fun x hx q hq => heik₁ (false,false) x (hU x hx) q (hA₁inc hq))
  let aux₀ := trialMetricOfGraph (fun e => ft4GraphLift C.graph e (false,false))
  let aux₁ := trialMetricOfGraph (fun e => ft4GraphLift (S u).graph e (false,false))
  have auxAn₀ := fun x hx => weightD9_auxAnalytic hDen₀ hCan₀ x (hU₀ x hx)
  have auxAn₁ := fun x hx => weightD9_auxAnalytic hDen₁ hCan₁ x (hU x hx)
  have auxLow : ∀ x ∈ U, ∀ i j,
      jetTrunc N (fun e => aux₁ e x i j) = jetTrunc N (fun e => aux₀ e x i j) := by
    intro x hx i j
    have low : jetTrunc N (fun e => aux₁ e x i j - aux₀ e x i j) = 0 := hEik.1 x hx i j
    have a₁ : AnalyticAt ℂ (fun e => aux₁ e x i j) 0 :=
      (auxAn₁ x hx i j).comp (f := fun e : ℂ => (e,x)) (analyticAt_id.prod analyticAt_const)
    have a₀ : AnalyticAt ℂ (fun e => aux₀ e x i j) 0 :=
      (auxAn₀ x hx i j).comp (f := fun e : ℂ => (e,x)) (analyticAt_id.prod analyticAt_const)
    exact sub_eq_zero.mp ((jet.1.2.2.2.2.2.2.2.2.1 N a₁ a₀).symm.trans low)
  have conf := curve.2.1 (U := U) (N := N) (d₁ := d) (d₂ := d) (A₁ := aux₀) (A₂ := aux₁)
    (fun x hx => (hDen₀ x (hU₀ x hx)).1) (fun x hx => (hDen₀ x (hU₀ x hx)).1)
    auxAn₀ auxAn₁ (fun x hx => hd₀ x (hU₀ x hx))
    (fun x hx => weightD9_auxFlat hCan₀ x (hU₀ x hx) (hd₀ x (hU₀ x hx)))
    (fun _ _ => rfl) auxLow
  have gEq₀ : g₀ = fun e x => (d e x ^ 2)⁻¹ • aux₀ e x := hCan₀.2.2.2.2.2.2.1
  have gEq₁ : g₁ = fun e x => (d e x ^ 2)⁻¹ • aux₁ e x := hCan₁.2.2.2.2.2.2.1
  rw [← gEq₀, ← gEq₁] at conf
  obtain ⟨gAn₀,gAn₁,gFlat₀,gLow,gHighest⟩ := conf
  have gFlat₁ : g₁ 0 0 = FixedTangent.metric :=
    hCan₁.2.2.2.2.2.2.2.2.2.2.2.2.1 0 (hU 0 h0) (by simp [hd₁ 0 (hU 0 h0)])
  have lin := curve.1 isOpen_ball gAn₀ gAn₁ gFlat₀ gLow
  have hSch₁ : ∀ᶠ x in 𝓝 (0 : MPt), ∀ i j : Index,
      jetTrunc N (fun e => generationTraceFreeSchouten (g₁ e) x i j) = 0 := by
    filter_upwards [hBall,hSch₀] with x hx hSch i j
    exact ((lin.2.2.2.2.1 x hx i j).1).trans (hSch i j)
  have newAtR : HasSec5StageTrialTheorem55Hyp P (S u) T rb rd ρ R d :=
    ⟨hp0,hG₁,hCu₁,hDen₁,hd₁,hCan₁,hSch₁,hR,hTube u⟩
  have hA₀read := (schouten N _ T₀ hCan₀.2.2.2.2.2.2.2.2.2.1 hSch₀
    (Filter.Eventually.of_forall fun z i j => hCan₀.2.2.2.2.2.2.2.2.2.2.2.1 z.1 z.2 i j)
    (by filter_upwards [hBall] with x hx using gFlat₀ x hx) (m+2) (by omega)).1
  have hA₁read := (schouten N _ T hCan₁.2.2.2.2.2.2.2.2.2.1 hSch₁
    (Filter.Eventually.of_forall fun z i j => hCan₁.2.2.2.2.2.2.2.2.2.2.2.1 z.1 z.2 i j)
    (by
      filter_upwards [hBall] with x hx
      exact hCan₁.2.2.2.2.2.2.2.2.2.2.2.2.1 x (hU x hx) (by simp [hd₁ x (hU x hx)]))
     (m+2) (by omega)).1
  let v' : D5C (m+2) := (u 0) • v
  have hsum : ∀ i j, P.independent i j → ∀ z ∈ (S u).overlap j i,
      HasSum (fun n : ℕ =>
        P.liftCorrection (n+2) (if h : n = m then h.symm ▸ v' else 0) i j z) (H u i j z) :=
    fun i j _ z _ => weightD9_oneTerm hP m v' i j z
  have oldPoly0 := (jet.2.2.2.1 C hp0 hG₀.1 hG₀.2.1 hG₀.2.2.2.1 hG₀.2.2.2.2.2.1).2
  have oldFlatPoint : ∀ i j z, z ∈ C.overlap i j →
      (fun q => residue (N+1) (C.point i j z q)) = k5Transition i j z := by
    intro i j z hz
    rw [← oldPoly0 i j z hz]
    exact funext fun q => (jet.1.1 (N+1) (C.point i j z q)).symm
  have hCtm := ctm.2.2.1 P hp0 3 partials (hP.2.2.2.1 partials)
    C (S u) (H u) (fun n => if h : n = m then h.symm ▸ v' else 0)
    hδ' hr' (hrle.trans_lt hr3) hβ hA (fun _ _ => rfl) hG₀.1 hG₁.1
    (fun x hx s t z hz => hG₀.2.2.2.2.1 x (hU₀ x hx) s t z
      (weightD9_overlap_mono (lt_trans zero_lt_one hA) hA₀' hz))
    (fun x hx s t z hz => hG₁.2.2.2.2.1 x (hU x hx) s t z
      (weightD9_overlap_mono (lt_trans zero_lt_one hA) hAlo hz))
    hHol₀ hHol₁ (fun i x hx => hgr₀ i x (hU₀ x hx)) (fun i x hx => hgr₁ i x (hU x hx))
    hLowG oldFlatPoint hOv (hVar u hu).2 (hVar u hu).1 hsum
    (fun x hx q hq => heik₀ (false,false) x (hU₀ x hx) q (hA₀inc hq))
    (fun x hx q hq => heik₁ (false,false) x (hU x hx) q (hA₁inc hq)) m
  let δA : MetricField := fun x i j =>
    ampTaylorCoeff (fun e => aux₁ e x i j - aux₀ e x i j) (N+1)
  let M : D5Tensor := fun i j => ctmHomTaylorPoly (fun x => δA x i j) (m+2)
  obtain ⟨hmM,hM⟩ := hCtm
  change (Submodule.Quotient.mk (⟨M,hmM⟩ : d5SymTF (m+2)) : D5C (m+2)) = _ at hM
  have hClass : (Submodule.Quotient.mk (⟨M,hmM⟩ : d5SymTF (m+2)) : D5C (m+2)) = v' := by
    simpa using hM
  have hMetric : ∀ i j x, MvPolynomial.eval x (M i j) =
      ampTaylorCoeff (fun t : ℂ =>
        ampTaylorCoeff (fun ε => g₁ ε (t • x) i j - g₀ ε (t • x) i j) (N+1)) (m+2) := by
    intro i j x
    change MvPolynomial.eval x (ctmHomTaylorPoly (fun x => δA x i j) (m+2)) = _
    rw [(ctm.1 (hEik.2.1 i j 0 h0) (m+2)).2.1 x]
    have ev :
        (fun t : ℂ => δA (t • x) i j) =ᶠ[𝓝 (0 : ℂ)]
        fun t : ℂ => ampTaylorCoeff (fun e => g₁ e (t • x) i j - g₀ e (t • x) i j) (N+1) := by
      have continuousRadial : ContinuousAt (fun t : ℂ => t • x) (0 : ℂ) :=
        continuousAt_id.smul continuousAt_const
      have near : ∀ᶠ t : ℂ in 𝓝 0, t • x ∈ U :=
        continuousRadial.eventually (by simpa only [zero_smul] using hBall)
      filter_upwards [near] with t ht
      have sh := gHighest (t • x) ht i j
      have hZeroCoeff : ampTaylorCoeff (fun _ : ℂ => (0 : ℂ)) (N+1) = 0 := by simp [ampTaylorCoeff]
      simpa only [δA,sub_self,hZeroCoeff,mul_zero,zero_mul,sub_zero] using sh.symm
    change (((m+2).factorial : ℂ))⁻¹ • iteratedDeriv (m+2) (fun t => δA (t • x) i j) 0 =
      (((m+2).factorial : ℂ))⁻¹ • iteratedDeriv (m+2)
        (fun t => ampTaylorCoeff (fun e => g₁ e (t • x) i j - g₀ e (t • x) i j) (N+1)) 0
    rw [ev.iteratedDeriv_eq (m+2)]
  let A₁ : d5SymTF m := ft3TrialSchoutenOf N g₁ (m+2)
  have hRep : A₁.1 - A₀.1 = d5SchoutenTF M :=
    weightD9_radialSchouten jet curve hβ gAn₀ gAn₁ gFlat₀ gFlat₁ gLow A₀ A₁ hA₀read hA₁read M hMetric
  have hVRecord : d5Record (m+2) v' = 0 := by simp [v',hv]
  have rawRecord : d5RecordFun m M = 0 :=
    (ctm.2.2.2.2 hmM hClass).trans hVRecord
  have sameRecord := weightD9_record curve hβ gAn₀ gAn₁ gFlat₀ gFlat₁ gLow M hMetric rawRecord
  obtain ⟨hmSch,obs⟩ := ctm.2.2.2.1 (⟨M,hmM⟩ : d5SymTF (m+2)) hClass rfl
  have hQ : (Submodule.Quotient.mk A₁ : D5Q (m+2)) - Submodule.Quotient.mk A₀ =
      d5Obstruction (m+2) v' := by
    let π : d5SymTF m →ₗ[ℂ] D5Q (m+2) := Submodule.mkQ _
    change π A₁ - π A₀ = _
    rw [← map_sub]
    have hsub : A₁ - A₀ = (⟨d5SchoutenTF M,hmSch⟩ : d5SymTF m) :=
      Subtype.ext hRep
    rw [hsub]
    exact obs
  have read₁ := d9.2.2.1 newAtR (m+2)
  have a55₁ := (actual.1 (S u) d T hp0 hG₁ hCu₁ hDen₁ hd₁ hCan₁ hSch₁ hR (hTube u)).2 m
  obtain ⟨coch₁,hr₁,_I₁,_hI₁,conn₁,_c₁Eq,_,_,_⟩ := a55₁
  let r₁ := h5D9Cochain (S u) T R (m+2)
  have hr₁' : WKernelZ1 R (m+2) r₁ := by
    dsimp only [r₁]
    rw [read₁]
    exact hr₁
  let c₁ : D5Q (m+2) := I (Submodule.Quotient.mk (⟨r₁,hr₁'⟩ : wKernelCocycles R (m+2)))
  have hc₁ : c₁ = Submodule.Quotient.mk A₁ := by
    unfold c₁ r₁
    exact congrArg (fun z : wKernelCocycles R (m+2) => I (Submodule.Quotient.mk z))
      (Subtype.ext read₁) |>.trans (hI ⟨_,hr₁⟩ A₁ (wTrialPrimitive A₁.1) conn₁)
  have hDiff : c₁ = c₀ + d5Obstruction (m+2) v' := by rw [hc₁,hc₀]; exact (sub_eq_iff_eq_add'.mp hQ)
  refine ⟨T,newAtR,?_,sameRecord.trans hStoredRec,hr₁',?_,?_⟩
  · intro s t z hz
    change r₁ s t z - r₀ s t z = _
    rw [show r₁ = _ from read₁, show r₀ = _ from read₀,coch₁ s t z hz,coch₀ s t z hz]
    exact weightD9_coboundary_sub A₁.1 A₀.1 s t z
  · simpa only [v',map_smul] using hDiff
  · intro Z
    change -d5L (m+2) c₁ + d5Iota (m+2) Z = (-d5L (m+2) c₀ + d5Iota (m+2) Z) - v'
    have h := (corr₀ Z).2.2.2 v'
    have eqOld : c₀ = I (Submodule.Quotient.mk
        (⟨trialActualDefectCochain N (strictTrialRebundle C T₀) (m+2),hr₀⟩ :
          wKernelCocycles R (m+2))) := hc₀.trans c₀Eq.symm
    rw [← eqOld] at h
    rw [hDiff]
    have hZ : Z - d5Record (m+2) v' = Z := by
      rw [hVRecord]
      exact sub_zero Z
    rwa [hZ] at h

end ProjectiveTwistorEinsteinGerms.Cards

end
