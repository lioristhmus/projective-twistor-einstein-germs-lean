module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_actual_moving_geodesic_jets_eq_of_connection_jets
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_actual_christoffel_action_jets_eq_of_connection_jets
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_analytic_at_amplitude_slice
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_analytic_odejets_eq_near_launch_of_initial_jets
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_equal_phase_coeff_of_scalar_jets
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_jet_trunc_congr_germ
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_jet_trunc_negate
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_phase_readout_jets_eq_of_coeff_difference
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_physical_moving_geodesic_phase_analytic_at_launch
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_physical_moving_geodesic_phase_initial
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_physical_moving_geodesic_phase_law
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_geodesic_unique
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_trunc_residue
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_coeff_trunc_formula
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_jet_coeff_basic
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_trunc_ring_hom
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_coeff_clm_comp
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_ode_congruent
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_taylor_coeff_bound
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_taylor_hasSum
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_geometric_tail
public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Analysis.Convex.PathConnected
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import ProjectiveTwistorEinsteinGerms.Curvature.MultiParameterNativeJets

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Filter

open GenericAnalyticGeodesic (State inverseField vectorField)

open scoped Topology

private def positionComponent (i : Index) : State →L[ℂ] ℂ :=
  (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.fst ℂ Point Point)

private def velocityComponent (i : Index) : State →L[ℂ] ℂ :=
  (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.snd ℂ Point Point)

/-- The phase comparison applies to the actual physical paths from a
possibly nonzero fixed point and two analytic moving coordinate velocities.
Their initial jets are the inputs needed from the two radial frames. -/
private theorem actualMovingGeodesicJets_eq_of_connectionJets (actualChristoffelActionJets_eq_of_connectionJets : T_6_jet_trunc_ring_hom → T_6_3_actual_christoffel_action_jets_eq_of_connection_jets) (analyticAt_amplitude_slice : T_6_3_analytic_at_amplitude_slice) (analyticODEJets_eq_near_launch_of_initialJets : T_6_jet_ode_congruent → T_6_3_taylor_coeff_bound → T_6_3_taylor_hasSum → T_6_3_geometric_tail → T_6_3_analytic_odejets_eq_near_launch_of_initial_jets) (equalPhaseCoeff_of_scalarJets : T_6_jet_coeff_clm_comp → T_6_jet_coeff_trunc_formula → T_6_3_equal_phase_coeff_of_scalar_jets) (jetTrunc_congr_germ : T_6_3_jet_trunc_congr_germ) (jetTrunc_negate : T_6_jet_trunc_ring_hom → T_6_3_jet_trunc_negate) (phaseReadoutJets_eq_of_coeffDifference : T_6_jet_coeff_clm_comp → T_6_jet_coeff_trunc_formula → T_5_jet_coeff_basic → T_6_3_phase_readout_jets_eq_of_coeff_difference) (physicalMovingGeodesicPhase_analyticAt_launch : T_4_2_geodesic_unique → T_6_3_physical_moving_geodesic_phase_analytic_at_launch) (physicalMovingGeodesicPhase_initial : T_6_3_physical_moving_geodesic_phase_initial) (physicalMovingGeodesicPhase_law : T_6_3_physical_moving_geodesic_phase_law)
    (unique : T_4_2_geodesic_unique) (res : T_6_jet_trunc_residue)
    (reads : T_6_jet_coeff_trunc_formula) (basic : T_5_jet_coeff_basic)
    (ringHom : T_6_jet_trunc_ring_hom) (clm : T_6_jet_coeff_clm_comp)
    (ode : T_6_jet_ode_congruent) (coeff : T_6_3_taylor_coeff_bound)
    (series : T_6_3_taylor_hasSum) (tail : T_6_3_geometric_tail)
    (N : ℕ) (g h : ℂ → MetricField) (B E : ℂ → Point → Matrix Index Index ℂ)
    (γ η : ℂ → Point → Point → ℂ → Point) {ρ σ R S K L T V : ℝ}
    (gData : ∀ᶠ ε in 𝓝 (0 : ℂ), IsHitFlowData (g ε) (B ε) (γ ε) ρ R K T)
    (hData : ∀ᶠ ε in 𝓝 (0 : ℂ), IsHitFlowData (h ε) (E ε) (η ε) σ S L V)
    (x : Point) (v w : ℂ → Point) (hx : ‖x‖ < min R S)
    (bounds : ∀ᶠ ε in 𝓝 (0 : ℂ), ‖v ε‖ < K ∧ ‖w ε‖ < L)
    (av : AnalyticAt ℂ v 0) (aw : AnalyticAt ℂ w 0)
    (hg : ∀ i j, AnalyticAt ℂ (fun z : ℂ × Point => g z.1 z.2 i j) (0, x))
    (hh : ∀ i j, AnalyticAt ℂ (fun z : ℂ × Point => h z.1 z.2 i j) (0, x))
    (sameConnection : ∀ᶠ y in 𝓝 x, ∀ a b m : Index,
      jetTrunc N (fun ε => connection (g ε) (inverseField g ε) y a b m) =
      jetTrunc N (fun ε => connection (h ε) (inverseField h ε) y a b m))
    (initial : jetTruncVec N v = jetTruncVec N w) :
    let f := physicalMovingGeodesicPhase γ x v
    let u := physicalMovingGeodesicPhase η x w
    AnalyticAt ℂ f (0, 0) ∧ AnalyticAt ℂ u (0, 0) ∧
    ∀ᶠ t in 𝓝 (0 : ℂ), ∀ i : Index,
      jetTrunc N (fun ε => (f (ε, t)).1 i) = jetTrunc N (fun ε => (u (ε, t)).1 i) ∧
      jetTrunc N (fun ε => (f (ε, t)).2 i) = jetTrunc N (fun ε => (u (ε, t)).2 i) := by
  dsimp only
  let f := physicalMovingGeodesicPhase γ x v
  let u := physicalMovingGeodesicPhase η x w
  obtain ⟨hxg, hxh⟩ := lt_min_iff.mp hx
  have bv := bounds.mono fun ε he => he.1
  have bw := bounds.mono fun ε he => he.2
  have symmetry : v 0 = w 0 := by
    funext i
    calc
      _ = residue N (jetTrunc N (fun ε => v ε i)) := (res N _).symm
      _ = residue N (jetTrunc N (fun ε => w ε i)) := congrArg (residue N) (congrFun initial i)
      _ = _ := res N _
  have g0 := gData.self_of_nhds
  have h0 := hData.self_of_nhds
  have xρ := hxg.trans g0.2.2.1
  have xσ := hxh.trans h0.2.2.1
  have detG := (g0.2.2.2.2.1 x xρ).2.2
  have detH := (h0.2.2.2.2.1 x xσ).2.2
  have haF := physicalMovingGeodesicPhase_analyticAt_launch unique g B γ gData x v hxg bv av hg
  have haU := physicalMovingGeodesicPhase_analyticAt_launch unique h E η hData x w hxh bw aw hh
  have vaG := GenericAnalyticGeodesic.analyticAt_vectorField g (0, (x, v 0)) hg detG
  have vaH := GenericAnalyticGeodesic.analyticAt_vectorField h (0, (x, v 0)) hh detH
  have hgOpen := Filter.eventually_all.mpr fun i : Index =>
    Filter.eventually_all.mpr fun j : Index => (hg i j).eventually_analyticAt
  have hhOpen := Filter.eventually_all.mpr fun i : Index =>
    Filter.eventually_all.mpr fun j : Index => (hh i j).eventually_analyticAt
  have proj : Tendsto (fun y : State => y.1) (𝓝 (x, v 0)) (𝓝 x) :=
    continuous_fst.continuousAt
  have centered : Tendsto (fun y : State => ((0 : ℂ), y.1)) (𝓝 (x, v 0)) (𝓝 (0, x)) :=
    (continuous_const.prodMk continuous_fst).continuousAt
  have fieldJet : ∀ᶠ y : State in 𝓝 (x, v 0), ∀ n ≤ N,
      ampTaylorCoeff (fun ε => vectorField g (ε, y) - vectorField h (ε, y)) n = 0 := by
    filter_upwards [proj.eventually sameConnection, centered.eventually hgOpen, centered.eventually hhOpen,
      proj.eventually (Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr xρ)),
      proj.eventually (Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr xσ))]
      with y eq hyG hyH bg bh
    intro n hn
    have dg := (g0.2.2.2.2.1 y.1 (mem_ball_zero_iff.mp bg)).2.2
    have dh := (h0.2.2.2.2.1 y.1 (mem_ball_zero_iff.mp bh)).2.2
    have aG := GenericAnalyticGeodesic.analyticAt_vectorField g (0, y) hyG dg
    have aH := GenericAnalyticGeodesic.analyticAt_vectorField h (0, y) hyH dh
    apply equalPhaseCoeff_of_scalarJets clm reads N n hn _ _
      (analyticAt_amplitude_slice aG) (analyticAt_amplitude_slice aH)
    · intro i
      rfl
    · intro i
      have equal := actualChristoffelActionJets_eq_of_connectionJets ringHom N g h
        y.1 y.2 y.2 hyG hyH dg dh eq i
      let AG := fun ε => christoffelAction (g ε) y.1 y.2 y.2 i
      let AH := fun ε => christoffelAction (h ε) y.1 y.2 y.2 i
      have ag : AnalyticAt ℂ AG 0 := by
        have z := ((velocityComponent i).analyticAt (vectorField g (0,y))).comp (f := vectorField g) aG
        have zz : AnalyticAt ℂ (fun ε => -(-AG ε)) 0 := (analyticAt_amplitude_slice z).neg
        simpa only [neg_neg] using zz
      have ah : AnalyticAt ℂ AH 0 := by
        have z := ((velocityComponent i).analyticAt (vectorField h (0,y))).comp (f := vectorField h) aH
        have zz : AnalyticAt ℂ (fun ε => -(-AH ε)) 0 := (analyticAt_amplitude_slice z).neg
        simpa only [neg_neg] using zz
      change jetTrunc N (fun ε => -AG ε) = jetTrunc N (fun ε => -AH ε)
      rw [jetTrunc_negate ringHom N AG ag, jetTrunc_negate ringHom N AH ah,
        show jetTrunc N AG = jetTrunc N AH from equal]
  have fi := physicalMovingGeodesicPhase_initial (v := v) gData hxg bv
  have ui := physicalMovingGeodesicPhase_initial (v := w) hData hxh bw
  have centers : f (0, 0) = (x, v 0) ∧ u (0, 0) = (x, v 0) :=
    ⟨fi.self_of_nhds, ui.self_of_nhds.trans (congrArg (fun z : Point => (x,z)) symmetry.symm)⟩
  have injectFirst (F : ℂ × ℂ → State) (aF : AnalyticAt ℂ F (0, 0)) :
      AnalyticAt ℂ (fun ε => F (ε, 0)) 0 := analyticAt_amplitude_slice aF
  have firstJet (n : ℕ) (hn : n ≤ N) :
      ampTaylorCoeff (fun ε => f (ε, 0) - u (ε, 0)) n = 0 := by
    apply equalPhaseCoeff_of_scalarJets clm reads N n hn _ _
      (injectFirst f haF) (injectFirst u haU)
    · intro i
      have a := jetTrunc_congr_germ N (fi.mono fun ε he =>
        congrArg (fun p : State => p.1 i) he)
      have b := jetTrunc_congr_germ N (ui.mono fun ε he =>
        congrArg (fun p : State => p.1 i) he)
      exact a.trans b.symm
    · intro i
      have a := jetTrunc_congr_germ N (fi.mono fun ε he =>
        congrArg (fun p : State => p.2 i) he)
      have b := jetTrunc_congr_germ N (ui.mono fun ε he =>
        congrArg (fun p : State => p.2 i) he)
      exact a.trans ((congrFun initial i).trans b.symm)
  have zero := analyticODEJets_eq_near_launch_of_initialJets ode coeff series tail N
    (vectorField g) (vectorField h) f u (x, v 0) vaG vaH haF haU centers firstJet
    ((physicalMovingGeodesicPhase_law (v := v) gData hxg bv).and
      (physicalMovingGeodesicPhase_law (v := w) hData hxh bw))
    fieldJet
  refine ⟨haF, haU, ?_⟩
  have time : Tendsto (fun t : ℂ => ((0 : ℂ), t)) (𝓝 (0 : ℂ)) (𝓝 (0, 0)) :=
    (continuous_const.prodMk continuous_id).continuousAt
  filter_upwards [zero, time.eventually haF.eventually_analyticAt,
    time.eventually haU.eventually_analyticAt] with t hz hf hu
  intro i
  have both := phaseReadoutJets_eq_of_coeffDifference clm reads basic N
    (fun ε => f (ε, t)) (fun ε => u (ε, t))
    (analyticAt_amplitude_slice hf) (analyticAt_amplitude_slice hu) hz
  exact ⟨both (positionComponent i), both (velocityComponent i)⟩

/-- The card `T_6_3_actual_moving_geodesic_jets_eq_of_connection_jets`. -/
theorem S_6_3_actual_moving_geodesic_jets_eq_of_connection_jets_v1
    (h1 : T_6_3_actual_christoffel_action_jets_eq_of_connection_jets)
    (h2 : T_6_3_analytic_at_amplitude_slice)
    (h3 : T_6_3_analytic_odejets_eq_near_launch_of_initial_jets)
    (h4 : T_6_3_equal_phase_coeff_of_scalar_jets)
    (h5 : T_6_3_jet_trunc_congr_germ)
    (h6 : T_6_3_jet_trunc_negate)
    (h7 : T_6_3_phase_readout_jets_eq_of_coeff_difference)
    (h8 : T_6_3_physical_moving_geodesic_phase_analytic_at_launch)
    (h9 : T_6_3_physical_moving_geodesic_phase_initial)
    (h10 : T_6_3_physical_moving_geodesic_phase_law)
    (h11 : T_4_2_geodesic_unique)
    (h12 : T_6_jet_trunc_residue)
    (h13 : T_6_jet_coeff_trunc_formula)
    (h14 : T_5_jet_coeff_basic)
    (h15 : T_6_jet_trunc_ring_hom)
    (h16 : T_6_jet_coeff_clm_comp)
    (h17 : T_6_jet_ode_congruent)
    (h18 : T_6_3_taylor_coeff_bound)
    (h19 : T_6_3_taylor_hasSum)
    (h20 : T_6_3_geometric_tail) :
    T_6_3_actual_moving_geodesic_jets_eq_of_connection_jets := by
  unfold T_6_3_actual_moving_geodesic_jets_eq_of_connection_jets
  intro N g h B E γ η ρ σ R S K L T V gData hData x v w hx bounds av aw hg hh sameConnection initial
  exact @actualMovingGeodesicJets_eq_of_connectionJets (fun _ => h1) h2 (fun _ _ _ _ => h3) (fun _ _ => h4) h5 (fun _ => h6) (fun _ _ _ => h7) (fun _ => h8) h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 N g h B E γ η ρ σ R S K L T V gData hData x v w hx bounds av aw hg hh sameConnection initial

end ProjectiveTwistorEinsteinGerms.Cards
