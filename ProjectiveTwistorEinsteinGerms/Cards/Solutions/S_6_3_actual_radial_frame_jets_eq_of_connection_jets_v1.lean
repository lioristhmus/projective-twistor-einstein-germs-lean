module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_actual_radial_frame_jets_eq_of_connection_jets
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_actual_buffered_time_jet_eq_of_launch_germ
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_actual_christoffel_action_jets_eq_of_connection_jets
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_analytic_at_amplitude_slice
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_analytic_ode_jets_eq_near_launch
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_equal_phase_coeff_of_scalar_jets
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_jet_trunc_negate
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_phase_readout_jets_eq_of_coeff_difference
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_radial_frame_column_has_deriv_at
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_amp_coeff_spatial_deriv
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_coeff_trunc_formula
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_jet_coeff_basic
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_trunc_ring_hom
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_coeff_clm_comp
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_ode_congruent
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_taylor_coeff_bound
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_taylor_hasSum
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_geometric_tail
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_series_fderiv
public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Analysis.Convex.PathConnected
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import ProjectiveTwistorEinsteinGerms.Analysis.ActualCoordinateCalculus
public import Mathlib.Analysis.ODE.Gronwall
public import ProjectiveTwistorEinsteinGerms.Curvature.MultiParameterNativeJets

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Amplitude

open GenericAnalyticGeodesic (State inverseField)

open scoped Topology

private def radialPhase (E : ℂ → Point → Matrix Index Index ℂ) (x : Point) (j : Index)
    (z : ℂ × ℂ) : State :=
  (z.2 • x, radialFrameColumn (E z.1) x j z.2)

private def radialVectorField (g : ℂ → MetricField) (x : Point) (u : ℂ × State) : State :=
  (x, -christoffelAction (g u.1) u.2.1 x u.2.2)

private theorem radialPhase_analyticAt_launch
    (E : ℂ → Point → Matrix Index Index ℂ) (x : Point) (j : Index)
    (joint : ∀ a b, AnalyticAt ℂ (fun z : ℂ × Point => E z.1 z.2 a b) (0, 0)) :
    AnalyticAt ℂ (radialPhase E x j) (0, 0) := by
  have ray : AnalyticAt ℂ (fun z : ℂ × ℂ => z.2 • x) (0, 0) :=
    analyticAt_snd.smul analyticAt_const
  refine ray.prod (AnalyticAt.pi ?_)
  intro m
  exact AnalyticAt.comp_of_eq (g := fun z : ℂ × Point => E z.1 z.2 m j)
    (f := fun z : ℂ × ℂ => (z.1, z.2 • x))
    (joint m j) (analyticAt_fst.prod ray) (by simp)

private theorem radialField_analytic
    (g : ℂ → MetricField) (x : Point) (u : ℂ × State)
    (joint : ∀ i j, AnalyticAt ℂ (fun v : ℂ × Point => g v.1 v.2 i j) (u.1, u.2.1))
    (det : (g u.1 u.2.1).det ≠ 0) :
    AnalyticAt ℂ (radialVectorField g x) u := by
  refine analyticAt_const.prod ?_
  apply AnalyticAt.pi
  intro m
  change AnalyticAt ℂ (fun z : ℂ × State =>
    -(∑ a, ∑ b, connection (g z.1) (inverseField g z.1) z.2.1 a b m * x a * z.2.2 b)) u
  have pos : AnalyticAt ℂ (fun z : ℂ × State => (z.1, z.2.1)) u :=
    analyticAt_fst.prod (analyticAt_fst.comp analyticAt_snd)
  have entry (b : Index) : AnalyticAt ℂ (fun z : ℂ × State => z.2.2 b) u :=
    ((ContinuousLinearMap.proj b : Point →L[ℂ] ℂ).analyticAt u.2.2).comp
      (f := fun z : ℂ × State => z.2.2) (analyticAt_snd.comp analyticAt_snd)
  apply AnalyticAt.neg
  apply Finset.analyticAt_fun_sum
  intro a _
  apply Finset.analyticAt_fun_sum
  intro b _
  exact (((GenericAnalyticGeodesic.analyticAt_connection_joint g joint det a b m).comp
    (f := fun z : ℂ × State => (z.1,z.2.1)) pos).fun_mul analyticAt_const).fun_mul (entry b)

private theorem radialPhase_initial
    {g : ℂ → MetricField} {E : ℂ → Point → Matrix Index Index ℂ}
    {γ : ℂ → Point → Point → ℂ → Point} {ρ R K T : ℝ}
    (data : ∀ᶠ ε in 𝓝 (0 : ℂ), IsHitFlowData (g ε) (E ε) (γ ε) ρ R K T)
    (x : Point) (j : Index) :
    ∀ᶠ ε in 𝓝 (0 : ℂ), radialPhase E x j (ε, 0) = (0, Pi.single j (1 : ℂ)) := by
  filter_upwards [data] with ε h
  obtain ⟨_, _, _, _, _, frame, _⟩ := h
  apply Prod.ext
  · exact zero_smul ℂ x
  · change (fun m => E ε ((0 : ℂ) • x) m j) = _
    rw [zero_smul, frame.1]
    funext m
    by_cases same : m = j
    · subst m
      simp
    · simp [same]

private theorem radialPhase_law (radialFrameColumn_hasDerivAt : T_6_3_radial_frame_column_has_deriv_at)
    {g : ℂ → MetricField} {E : ℂ → Point → Matrix Index Index ℂ}
    {γ : ℂ → Point → Point → ℂ → Point} {ρ R K T : ℝ}
    (data : ∀ᶠ ε in 𝓝 (0 : ℂ), IsHitFlowData (g ε) (E ε) (γ ε) ρ R K T)
    (x : Point) (j : Index) :
    ∀ᶠ p : ℂ × ℂ in 𝓝 (0, 0),
      HasDerivAt (fun t => radialPhase E x j (p.1, t))
        (radialVectorField g x (p.1, radialPhase E x j p)) p.2 := by
  have ph : Tendsto (fun p : ℂ × ℂ => p.1) (𝓝 (0, 0)) (𝓝 (0 : ℂ)) :=
    continuous_fst.continuousAt
  have phy : Tendsto (fun p : ℂ × ℂ => p.2 • x) (𝓝 (0, 0)) (𝓝 (0 : Point)) := by
    have cont : Continuous (fun p : ℂ × ℂ => p.2 • x) := continuous_snd.smul continuous_const
    have h := (cont.continuousAt (x := ((0 : ℂ), (0 : ℂ)))).tendsto
    simpa only [zero_smul] using h
  filter_upwards [ph.eventually data, phy.eventually (Metric.ball_mem_nhds (0 : Point) data.self_of_nhds.1)]
    with p d y
  obtain ⟨_, _, Rρ, _, metric, frame, _⟩ := d
  have metricR (z : Point) (hz : ‖z‖ < R) :
      (∀ i j, AnalyticAt ℂ (fun s => g p.1 s i j) z) ∧ (g p.1 z).det ≠ 0 :=
    let h := metric z (hz.trans Rρ)
    ⟨h.1, h.2.2⟩
  have dcol := radialFrameColumn_hasDerivAt frame metricR x j p.2 (mem_ball_zero_iff.mp y)
  have dpoint : HasDerivAt (fun t : ℂ => t • x) x p.2 := by
    simpa only [id_eq, one_smul] using (hasDerivAt_id p.2).smul_const x
  have hd := dpoint.hasFDerivAt.prodMk dcol.hasFDerivAt
  simpa only [radialPhase, radialVectorField, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.toSpanSingleton_apply, one_smul] using! hd.hasDerivAt

private theorem radialEntries_timeSlice
    {g : ℂ → MetricField} {E : ℂ → Point → Matrix Index Index ℂ}
    {γ : ℂ → Point → Point → ℂ → Point} {ρ R K T : ℝ}
    (data : ∀ᶠ ε in 𝓝 (0 : ℂ), IsHitFlowData (g ε) (E ε) (γ ε) ρ R K T)
    (x : Point) (hx : ‖x‖ < R / 2) (i j : Index) :
    ∀ᶠ ε in 𝓝 (0 : ℂ),
      DifferentiableOn ℂ (fun t : ℂ => E ε (t • x) i j) (Metric.ball (0 : ℂ) 2) ∧
      ∀ t ∈ Metric.ball (0 : ℂ) 2, ‖E ε (t • x) i j‖ ≤ (2 : ℝ) := by
  filter_upwards [data] with ε d
  obtain ⟨_, _, _, _, _, frame, _, _, _, _, frameBound, _⟩ := d
  have inside (t : ℂ) (ht : t ∈ Metric.ball (0 : ℂ) 2) : ‖t • x‖ < R := by
    rw [norm_smul]
    exact (mul_le_mul_of_nonneg_right (mem_ball_zero_iff.mp ht).le (norm_nonneg x)).trans_lt
      (by linarith)
  refine ⟨?_, ?_⟩
  · intro t ht
    have e := (frame.2 (t • x) (mem_ball_zero_iff.mpr (inside t ht))).1 i j
    exact (e.comp (f := fun u : ℂ => u • x) (analyticAt_id.smul analyticAt_const)).differentiableAt.differentiableWithinAt
  · intro t ht
    have b := (frameBound (t • x) (inside t ht) i j).1
    have oneB : ‖(1 : Matrix Index Index ℂ) i j‖ ≤ 1 := by
      by_cases h : i = j
      · subst j
        simp
      · simp [h]
    calc
      ‖E ε (t • x) i j‖ ≤ ‖E ε (t • x) i j - (1 : Matrix Index Index ℂ) i j‖ +
          ‖(1 : Matrix Index Index ℂ) i j‖ := by
        simpa only [sub_add_cancel] using norm_add_le
          (E ε (t • x) i j - (1 : Matrix Index Index ℂ) i j) ((1 : Matrix Index Index ℂ) i j)
      _ ≤ 2 := by linarith

/-- The prescribed radial frames have the same amplitude jets at every
sufficiently small fixed spatial point. Each column starts at the actual
marked identity. Parallel transport solves the linear radial equation for
the actual Christoffel coefficients before taking the amplitude jets. -/
private theorem actualRadialFrameJets_eq_of_connectionJets (actualBufferedTimeJet_eq_of_launchGerm : T_6_amp_coeff_spatial_deriv → T_6_3_taylor_coeff_bound → T_6_3_taylor_hasSum → T_holo_series_fderiv → T_6_jet_coeff_trunc_formula → T_5_jet_coeff_basic → T_6_3_actual_buffered_time_jet_eq_of_launch_germ) (actualChristoffelActionJets_eq_of_connectionJets : T_6_jet_trunc_ring_hom → T_6_3_actual_christoffel_action_jets_eq_of_connection_jets) (analyticAt_amplitude_slice : T_6_3_analytic_at_amplitude_slice) (analyticODEJets_eq_near_launch : T_6_jet_ode_congruent → T_6_3_taylor_coeff_bound → T_6_3_taylor_hasSum → T_6_3_geometric_tail → T_6_3_analytic_ode_jets_eq_near_launch) (equalPhaseCoeff_of_scalarJets : T_6_jet_coeff_clm_comp → T_6_jet_coeff_trunc_formula → T_6_3_equal_phase_coeff_of_scalar_jets) (jetTrunc_negate : T_6_jet_trunc_ring_hom → T_6_3_jet_trunc_negate) (phaseReadoutJets_eq_of_coeffDifference : T_6_jet_coeff_clm_comp → T_6_jet_coeff_trunc_formula → T_5_jet_coeff_basic → T_6_3_phase_readout_jets_eq_of_coeff_difference) (radialFrameColumn_hasDerivAt : T_6_3_radial_frame_column_has_deriv_at)
    (commute : T_6_amp_coeff_spatial_deriv) (reads : T_6_jet_coeff_trunc_formula)
    (basic : T_5_jet_coeff_basic) (ringHom : T_6_jet_trunc_ring_hom)
    (clm : T_6_jet_coeff_clm_comp) (ode : T_6_jet_ode_congruent)
    (coeff : T_6_3_taylor_coeff_bound) (series : T_6_3_taylor_hasSum)
    (tail : T_6_3_geometric_tail) (holoderiv : T_holo_series_fderiv)
    (N : ℕ) (g h : ℂ → MetricField) (E F : ℂ → Point → Matrix Index Index ℂ)
    (γ η : ℂ → Point → Point → ℂ → Point) {ρ σ R S K L T V : ℝ}
    (gData : ∀ᶠ ε in 𝓝 (0 : ℂ), IsHitFlowData (g ε) (E ε) (γ ε) ρ R K T)
    (hData : ∀ᶠ ε in 𝓝 (0 : ℂ), IsHitFlowData (h ε) (F ε) (η ε) σ S L V)
    (jg : ∀ i j, AnalyticAt ℂ (fun z : ℂ × Point => g z.1 z.2 i j) (0, 0))
    (jh : ∀ i j, AnalyticAt ℂ (fun z : ℂ × Point => h z.1 z.2 i j) (0, 0))
    (jE : ∀ i j, AnalyticAt ℂ (fun z : ℂ × Point => E z.1 z.2 i j) (0, 0))
    (jF : ∀ i j, AnalyticAt ℂ (fun z : ℂ × Point => F z.1 z.2 i j) (0, 0))
    (same : ∀ᶠ y in 𝓝 (0 : Point), ∀ a b m : Index,
      jetTrunc N (fun ε => connection (g ε) (inverseField g ε) y a b m) =
      jetTrunc N (fun ε => connection (h ε) (inverseField h ε) y a b m))
    (x : Point) (hx : ‖x‖ < min (R / 2) (S / 2)) :
    ∀ i j, jetTrunc N (fun ε => E ε x i j) = jetTrunc N (fun ε => F ε x i j) := by
  obtain ⟨Rx, Sx⟩ := lt_min_iff.mp hx
  intro i j
  let e : Point := Pi.single j (1 : ℂ)
  let U := radialPhase E x j
  let W := radialPhase F x j
  have jaU := radialPhase_analyticAt_launch E x j jE
  have jaW := radialPhase_analyticAt_launch F x j jF
  have g0 := gData.self_of_nhds
  have h0 := hData.self_of_nhds
  have rρ := g0.1.trans g0.2.2.1
  have sσ := h0.1.trans h0.2.2.1
  have gdet := (g0.2.2.2.2.1 0 (by simpa only [norm_zero] using rρ)).2.2
  have hdet := (h0.2.2.2.2.1 0 (by simpa only [norm_zero] using sσ)).2.2
  have vaG := radialField_analytic g x (0, (0, e)) jg gdet
  have vaH := radialField_analytic h x (0, (0, e)) jh hdet
  have gOpen := Filter.eventually_all.mpr fun i : Index =>
    Filter.eventually_all.mpr fun j : Index => (jg i j).eventually_analyticAt
  have hOpen := Filter.eventually_all.mpr fun i : Index =>
    Filter.eventually_all.mpr fun j : Index => (jh i j).eventually_analyticAt
  let pr : State → Point := Prod.fst
  have proj : Tendsto pr (𝓝 (0, e)) (𝓝 (0 : Point)) := continuous_fst.continuousAt
  have center : Tendsto (fun y : State => ((0 : ℂ), y.1)) (𝓝 (0, e)) (𝓝 (0, 0)) :=
    (continuous_const.prodMk continuous_fst).continuousAt
  have compare : ∀ᶠ y : State in 𝓝 (0, e), ∀ n ≤ N,
      ampTaylorCoeff (fun ε => radialVectorField g x (ε, y) - radialVectorField h x (ε, y)) n = 0 := by
    filter_upwards [proj.eventually same, center.eventually gOpen, center.eventually hOpen,
      proj.eventually (Metric.ball_mem_nhds (0 : Point) rρ),
      proj.eventually (Metric.ball_mem_nhds (0 : Point) sσ)] with y eq hg hh bg bh
    intro n hn
    have dg := (g0.2.2.2.2.1 y.1 (mem_ball_zero_iff.mp bg)).2.2
    have dh := (h0.2.2.2.2.1 y.1 (mem_ball_zero_iff.mp bh)).2.2
    have ag := analyticAt_amplitude_slice (radialField_analytic g x (0,y) hg dg)
    have ah := analyticAt_amplitude_slice (radialField_analytic h x (0,y) hh dh)
    apply equalPhaseCoeff_of_scalarJets clm reads N n hn _ _ ag ah
    · intro k
      rfl
    · intro m
      let A := fun ε => christoffelAction (g ε) y.1 x y.2 m
      let C := fun ε => christoffelAction (h ε) y.1 x y.2 m
      let proj : State →L[ℂ] ℂ :=
        (ContinuousLinearMap.proj m).comp (ContinuousLinearMap.snd ℂ Point Point)
      have aA : AnalyticAt ℂ A 0 := by
        have d := (proj.analyticAt _).comp (f := fun ε : ℂ => radialVectorField g x (ε, y)) ag
        have d' : AnalyticAt ℂ (fun ε => -(-A ε)) 0 := d.neg
        simpa only [neg_neg] using d'
      have aC : AnalyticAt ℂ C 0 := by
        have d := (proj.analyticAt _).comp (f := fun ε : ℂ => radialVectorField h x (ε, y)) ah
        have d' : AnalyticAt ℂ (fun ε => -(-C ε)) 0 := d.neg
        simpa only [neg_neg] using d'
      change jetTrunc N (fun ε => -A ε) = jetTrunc N (fun ε => -C ε)
      rw [jetTrunc_negate ringHom N A aA, jetTrunc_negate ringHom N C aC,
        show jetTrunc N A = jetTrunc N C from
          actualChristoffelActionJets_eq_of_connectionJets ringHom N g h y.1 x y.2 hg hh dg dh eq m]
  have difference := analyticODEJets_eq_near_launch ode coeff series tail N
    (radialVectorField g x) (radialVectorField h x) U W (0,e) vaG vaH jaU jaW
    ((radialPhase_initial gData x j).and (radialPhase_initial hData x j))
    (((radialPhase_law radialFrameColumn_hasDerivAt) gData x j).and ((radialPhase_law radialFrameColumn_hasDerivAt) hData x j)) compare
  let read : State →L[ℂ] ℂ :=
    (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.snd ℂ Point Point)
  have tg : Tendsto (fun t : ℂ => ((0 : ℂ), t)) (𝓝 (0 : ℂ)) (𝓝 (0, 0)) :=
    (continuous_const.prodMk continuous_id).continuousAt
  have near : (fun t : ℂ => jetTrunc N (fun ε => E ε (t • x) i j)) =ᶠ[𝓝 (0 : ℂ)]
      fun t => jetTrunc N (fun ε => F ε (t • x) i j) := by
    filter_upwards [difference, tg.eventually jaU.eventually_analyticAt,
      tg.eventually jaW.eventually_analyticAt] with t vanish hu hw
    exact phaseReadoutJets_eq_of_coeffDifference clm reads basic N
      (fun ε => U (ε,t)) (fun ε => W (ε,t))
      (analyticAt_amplitude_slice hu) (analyticAt_amplitude_slice hw) vanish read
  have comp := actualBufferedTimeJet_eq_of_launchGerm commute coeff series holoderiv reads basic N
    (fun z => E z.1 (z.2 • x) i j) (fun z => F z.1 (z.2 • x) i j)
    ((read.analyticAt (U (0,0))).comp (f := U) jaU)
    ((read.analyticAt (W (0,0))).comp (f := W) jaW)
    (radialEntries_timeSlice gData x Rx i j) (radialEntries_timeSlice hData x Sx i j) near
  have time : (1 : ℂ) ∈ Metric.ball (0 : ℂ) 2 := mem_ball_zero_iff.mpr (by simp)
  simpa only [one_smul] using comp time

/-- The card `T_6_3_actual_radial_frame_jets_eq_of_connection_jets`. -/
theorem S_6_3_actual_radial_frame_jets_eq_of_connection_jets_v1
    (h1 : T_6_3_actual_buffered_time_jet_eq_of_launch_germ)
    (h2 : T_6_3_actual_christoffel_action_jets_eq_of_connection_jets)
    (h3 : T_6_3_analytic_at_amplitude_slice)
    (h4 : T_6_3_analytic_ode_jets_eq_near_launch)
    (h5 : T_6_3_equal_phase_coeff_of_scalar_jets)
    (h6 : T_6_3_jet_trunc_negate)
    (h7 : T_6_3_phase_readout_jets_eq_of_coeff_difference)
    (h8 : T_6_3_radial_frame_column_has_deriv_at)
    (h9 : T_6_amp_coeff_spatial_deriv)
    (h10 : T_6_jet_coeff_trunc_formula)
    (h11 : T_5_jet_coeff_basic)
    (h12 : T_6_jet_trunc_ring_hom)
    (h13 : T_6_jet_coeff_clm_comp)
    (h14 : T_6_jet_ode_congruent)
    (h15 : T_6_3_taylor_coeff_bound)
    (h16 : T_6_3_taylor_hasSum)
    (h17 : T_6_3_geometric_tail)
    (h18 : T_holo_series_fderiv) :
    T_6_3_actual_radial_frame_jets_eq_of_connection_jets := by
  unfold T_6_3_actual_radial_frame_jets_eq_of_connection_jets
  intro N g h E F γ η ρ σ R S K L T V gData hData jg jh jE jF same x hx
  exact @actualRadialFrameJets_eq_of_connectionJets (fun _ _ _ _ _ _ => h1) (fun _ => h2) h3 (fun _ _ _ _ => h4) (fun _ _ => h5) (fun _ => h6) (fun _ _ _ => h7) h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 N g h E F γ η ρ σ R S K L T V gData hData jg jh jE jF same x hx

end ProjectiveTwistorEinsteinGerms.Cards
