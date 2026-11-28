module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_to8_launch_cauchy_slope_slices
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_central_stored_angle_on_direction_ball
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_launch_label_at_mark_of_central_direction
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_launch_seed_of_central_direction
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_to7_launch_cauchy_slope_finite
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_to8_aux_metric_analytic_at
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_to8_aux_metric_jets
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_to8_cauchy_slope_jets_local
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_to8_launch_cauchy_slope_analytic
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_sky_basic
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_hit_atlas_core
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_sky_branch
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_hit_estimates
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_multivariate_comp_congruent
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_multivariate_comp_vec
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_trunc_ring_hom
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_amp_coeff_spatial_deriv
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_coeff_trunc_formula
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_launch_joint_finite_metric_from_storage
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Analytic.Linear
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
public import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import ProjectiveTwistorEinsteinGerms.Analysis.AnalyticMatrixInverse
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Analysis.Convex.PathConnected

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Filter Metric

open scoped Topology

private theorem to8AnalyticAt_hitBase (c : Bool × Bool) (v : P9Pt) :
    AnalyticAt ℂ (fun w : P9Pt => hitBase c w) v := by
  refine AnalyticAt.pi (f := fun q (w : P9Pt) => hitBase c w q) fun q => ?_
  simp only [hitBase]
  split_ifs
  · exact analyticAt_const
  · exact (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 5 => ℂ) (0 : Fin 5)).analyticAt v
  · exact (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 5 => ℂ) (1 : Fin 5)).analyticAt v
  · exact (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 5 => ℂ) (2 : Fin 5)).analyticAt v

private theorem to8Slice {k : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {base : Set (GenerationParam k)} {Tc : ℝ} {parent : Set E}
    {Yc : GenerationParam k → ℂ → E → ℂ}
    (h : componentAnalyticOn base Tc parent Yc) {p : GenerationParam k}
    (hp : p ∈ base) (hTc : 0 ≤ Tc) {x : E} (hx : x ∈ parent) :
    AnalyticAt ℂ (fun e : ℂ × E => Yc p e.1 e.2) (0, x) := by
  have h1 : AnalyticAt ℂ (fun v : GenerationParam k × ℂ × E => Yc v.1 v.2.1 v.2.2)
      (p, (0 : ℂ), x) :=
    h (p, (0 : ℂ), x) (Set.mk_mem_prod hp (Set.mk_mem_prod (Metric.mem_closedBall_self hTc) hx))
  exact AnalyticAt.comp (g := fun v : GenerationParam k × ℂ × E => Yc v.1 v.2.1 v.2.2)
    (f := fun e : ℂ × E => (p, e)) h1 (analyticAt_const.prod analyticAt_id)

private theorem to8CompactSky_facts {D : GenerationDomains} (dom : HasCommonSkyBuffer D)
    (i : K5Chart) {z₀ : P9Pt} (hz₀ : CompactModelSky z₀) :
    z₀ ∈ D.chart i ∧ ModelSkyIn D z₀ ∧ ‖launchRayAngle z₀‖ ≤ 1 ∧
      ‖launchRayAngle z₀‖ < D.directionRadius := by
  obtain ⟨-, hR, -, -, ⟨δ, hδ, htube⟩, -⟩ := dom
  obtain ⟨⟨h0, h1, h3⟩, h2, h4⟩ := hz₀
  have hmem : z₀ ∈ k5Tube δ D.directionRadius := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [h0, norm_zero]
      exact hδ
    · rw [h1, norm_zero]
      exact hδ
    · rw [h3, norm_zero]
      exact hδ
    · linarith
    · linarith
  have hle : ‖launchRayAngle z₀‖ ≤ 1 := by
    refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun k => ?_
    fin_cases k
    · show ‖z₀ 2‖ ≤ 1
      exact h2
    · show ‖z₀ 4‖ ≤ 1
      exact h4
  exact ⟨htube i hmem, ⟨⟨h0, h1, h3⟩, by linarith, by linarith⟩, hle, by linarith⟩

/-- The ray start `E(L(M(ε, y)))` of both sides: analytic in the amplitude and with the same
jets near `x`, and tending to the mark at amplitude zero. -/
private theorem to8StartJets (compv : T_6_jet_multivariate_comp_vec) (N : ℕ)
    (mF mB : ℂ × P9Pt → Fin 5 → ℂ) (eF eB : ℂ × MPt → MPt)
    (L : P9Pt → MPt) (hLc : Continuous L) (hLa : ∀ v, AnalyticAt ℂ L v)
    (x : P9Pt) (hLF : L (mF (0, x)) = 0) (hLB : L (mB (0, x)) = 0) (heF0 : eF (0, 0) = 0)
    (hmF : AnalyticAt ℂ mF (0, x)) (hmB : AnalyticAt ℂ mB (0, x))
    (heF : AnalyticAt ℂ eF (0, 0)) (heB : AnalyticAt ℂ eB (0, 0))
    (hm : ∀ᶠ y in 𝓝 x, jetTruncVec N (fun ε => mF (ε, y)) = jetTruncVec N (fun ε => mB (ε, y)))
    (he : ∀ᶠ w in 𝓝 (0 : MPt),
      jetTruncVec N (fun ε => eF (ε, w)) = jetTruncVec N (fun ε => eB (ε, w))) :
    (∀ᶠ y in 𝓝 x, AnalyticAt ℂ (fun ε => eF (ε, L (mF (ε, y)))) 0 ∧
      AnalyticAt ℂ (fun ε => eB (ε, L (mB (ε, y)))) 0 ∧
      jetTruncVec N (fun ε => eF (ε, L (mF (ε, y)))) =
        jetTruncVec N (fun ε => eB (ε, L (mB (ε, y))))) ∧
    Tendsto (fun y => eF (0, L (mF (0, y)))) (𝓝 x) (𝓝 0) := by
  have tM : Tendsto (fun w : MPt => ((0 : ℂ), w)) (𝓝 0) (𝓝 ((0 : ℂ), (0 : MPt))) :=
    (continuous_const.prodMk continuous_id).tendsto 0
  have tP : Tendsto (fun y : P9Pt => ((0 : ℂ), y)) (𝓝 x) (𝓝 ((0 : ℂ), x)) :=
    (continuous_const.prodMk continuous_id).tendsto x
  have Pe : ∀ᶠ w in 𝓝 (0 : MPt), ∀ᶠ w' in 𝓝 w, AnalyticAt ℂ eF (0, w') ∧
      AnalyticAt ℂ eB (0, w') ∧
      jetTruncVec N (fun ε => eF (ε, w')) = jetTruncVec N (fun ε => eB (ε, w')) :=
    ((tM.eventually heF.eventually_analyticAt).and
      ((tM.eventually heB.eventually_analyticAt).and he)).eventually_nhds
  have Pm : ∀ᶠ y in 𝓝 x, AnalyticAt ℂ mF (0, y) ∧ AnalyticAt ℂ mB (0, y) :=
    (tP.eventually hmF.eventually_analyticAt).and (tP.eventually hmB.eventually_analyticAt)
  have cF : ContinuousAt (fun y : P9Pt => L (mF (0, y))) x :=
    hLc.continuousAt.comp (hmF.continuousAt.comp tP)
  have cB : ContinuousAt (fun y : P9Pt => L (mB (0, y))) x :=
    hLc.continuousAt.comp (hmB.continuousAt.comp tP)
  have tF : Tendsto (fun y : P9Pt => L (mF (0, y))) (𝓝 x) (𝓝 (L (mF (0, x)))) := cF
  have tB : Tendsto (fun y : P9Pt => L (mB (0, y))) (𝓝 x) (𝓝 (L (mB (0, x)))) := cB
  rw [hLF] at tF
  rw [hLB] at tB
  have tE : Tendsto (fun y : P9Pt => eF (0, L (mF (0, y)))) (𝓝 x) (𝓝 (eF (0, 0))) :=
    heF.continuousAt.tendsto.comp (tendsto_const_nhds.prodMk_nhds tF)
  rw [heF0] at tE
  refine ⟨?_, tE⟩
  filter_upwards [Pm, hm, tF.eventually Pe, tB.eventually Pe] with y hmy hjm hPeF hPeB
  have aY : AnalyticAt ℂ (fun ε : ℂ => mF (ε, y)) 0 :=
    AnalyticAt.comp (g := mF) (f := fun ε : ℂ => (ε, y)) hmy.1 (analyticAt_id.prod analyticAt_const)
  have aZ : AnalyticAt ℂ (fun ε : ℂ => mB (ε, y)) 0 :=
    AnalyticAt.comp (g := mB) (f := fun ε : ℂ => (ε, y)) hmy.2 (analyticAt_id.prod analyticAt_const)
  have aFv : AnalyticAt ℂ (fun v : ℂ × P9Pt => eF (v.1, L v.2)) (0, mF (0, y)) :=
    AnalyticAt.comp (g := eF) (f := fun v : ℂ × P9Pt => (v.1, L v.2)) hPeF.self_of_nhds.1
      (analyticAt_fst.prod (AnalyticAt.comp (g := L) (f := fun v : ℂ × P9Pt => v.2)
        (hLa _) analyticAt_snd))
  have aGv : AnalyticAt ℂ (fun v : ℂ × P9Pt => eB (v.1, L v.2)) (0, mF (0, y)) :=
    AnalyticAt.comp (g := eB) (f := fun v : ℂ × P9Pt => (v.1, L v.2)) hPeF.self_of_nhds.2.1
      (analyticAt_fst.prod (AnalyticAt.comp (g := L) (f := fun v : ℂ × P9Pt => v.2)
        (hLa _) analyticAt_snd))
  have aGvB : AnalyticAt ℂ (fun v : ℂ × P9Pt => eB (v.1, L v.2)) (0, mB (0, y)) :=
    AnalyticAt.comp (g := eB) (f := fun v : ℂ × P9Pt => (v.1, L v.2)) hPeB.self_of_nhds.2.1
      (analyticAt_fst.prod (AnalyticAt.comp (g := L) (f := fun v : ℂ × P9Pt => v.2)
        (hLa _) analyticAt_snd))
  have hv1 : ∀ᶠ v in 𝓝 (mF (0, y)),
      jetTruncVec N (fun ε => eF (ε, L v)) = jetTruncVec N (fun ε => eB (ε, L v)) :=
    ((hLc.tendsto (mF (0, y))).eventually hPeF).mono fun _ hv => hv.2.2
  have hE := compv (Fin 5) Index N (fun v => eF (v.1, L v.2)) (fun v => eB (v.1, L v.2))
    (fun ε => mF (ε, y)) (fun ε => mB (ε, y)) aY aZ aFv aGv hv1 hjm
  refine ⟨?_, ?_, hE⟩
  · exact AnalyticAt.comp (g := fun v : ℂ × P9Pt => eF (v.1, L v.2))
      (f := fun ε : ℂ => (ε, mF (ε, y))) aFv (analyticAt_id.prod aY)
  · exact AnalyticAt.comp (g := fun v : ℂ × P9Pt => eB (v.1, L v.2))
      (f := fun ε : ℂ => (ε, mB (ε, y))) aGvB (analyticAt_id.prod aZ)

/-- **The `hSlices` germ of `.cauchy i 1`** on the successor definition v009. Hypotheses: the
closed physical and jet cards (statements), the presentation, the joint regularity of the finite
metric from its storage (`LaunchJointFiniteMetricFromItsStorage`), the germs of groups 1
(`.moser i false`), 3 (`.graph i`, `.evaluation`) and 4 (`.density`), and the comparison of the
physical metrics `metric` (as in `launchDensitySlices`). -/
private theorem to8_launchCauchySlopeSlices (centralStoredAngle_on_direction_ball : (open FixedTangent PlaneWaves CoordinateFields Filter Metric in open scoped Topology in ∀ {k : ℕ}, ∀ (base : Set (GenerationParam k)), ∀ (p : GenerationParam k), (p ∈ base) → ∀ (Tc : ℝ), (0 ≤ Tc) → (T_4_2_sky_branch) → (T_4_2_hit_estimates) → ∀ (P : GenerationPresentation), ∀ (D : GenerationDomains), ∀ (Y : GenerationParam k → ℂ → StoredRayTuple ℂ), ∀ (S : RayTuple K5Chart), ∀ (Λ : ℂ), ∀ (g : MetricField), ∀ (F : Point → Matrix Index Index ℂ), ∀ (γ : Point → Point → ℂ → Point), ∀ (A : Point → Point → ℂ → Matrix (Fin 6) (Fin 6) ℂ), ∀ (ρ : ℝ), ∀ (R : ℝ), ∀ (K : ℝ), ∀ (T : ℝ), (IsHitFlowData g F γ ρ R K T) → (IsHitTransition F γ T R P.physicalChart (hitTransition F γ T R P.physicalChart)) → (HasCommonSkyBuffer D) → (IsLaunchChartNormalization P D (Y p 0) (generationRayTupleWithFrame P Λ g F γ A R T) S) → (IsActualCentralStorage D (Y p 0) S) → (IsStoredRayGeometry D (Y p 0) S) → (∀ s, StoredRayAnalyticOn base Tc D Y s) → ∀ (i : K5Chart), (∃ q : K5Dir, ‖q‖ < D.directionRadius ∧ ‖centralStoredAngle (Y p 0) i q‖ < D.directionRadius) → ∀ q : K5Dir, ‖q‖ < D.directionRadius → centralStoredAngle (Y p 0) i q = -q ∧
      centralStoredPhysicalHit P (Y p 0) F γ R T i q ∈ storedMoser (Y p 0) i false '' D.chart i)) (launchLabelAtMark_of_centralDirection : T_4_2_sky_branch → T_4_2_hit_estimates → T_6_3_launch_label_at_mark_of_central_direction) (launchSeedOfCentralDirection : T_6_3_launch_seed_of_central_direction) (to7_launchCauchySlope_finite : T_4_2_sky_basic → T_4_2_hit_atlas_core → T_6_3_to7_launch_cauchy_slope_finite) (to8_auxMetric_analyticAt : T_6_3_to8_aux_metric_analytic_at) (to8_auxMetricJets : T_6_jet_multivariate_comp_vec → T_6_amp_coeff_spatial_deriv → T_6_jet_coeff_trunc_formula → T_6_jet_trunc_ring_hom → T_6_3_to8_aux_metric_jets) (to8_cauchySlopeJets_local : T_6_jet_multivariate_comp_congruent → T_6_jet_trunc_ring_hom → T_6_amp_coeff_spatial_deriv → T_6_jet_coeff_trunc_formula → T_6_3_to8_cauchy_slope_jets_local) (to8_launchCauchySlope_analytic : T_4_2_sky_basic → T_4_2_hit_atlas_core → T_6_3_to8_launch_cauchy_slope_analytic) (basic : T_4_2_sky_basic) (atlas : T_4_2_hit_atlas_core)
    (branch : T_4_2_sky_branch) (est : T_4_2_hit_estimates)
    (comp : T_6_jet_multivariate_comp_congruent) (compv : T_6_jet_multivariate_comp_vec)
    (ring : T_6_jet_trunc_ring_hom) (commute : T_6_amp_coeff_spatial_deriv)
    (reads : T_6_jet_coeff_trunc_formula)
    {k : ℕ} {P : GenerationPresentation} {a : GenerationInput k}
    {E : Sec5ExecutionTranscript k} {F : FiniteGenerationNormalization k}
    {W : CartanGenerationWitness k} {B : AnalyticGenerationNormalization k}
    (present : IsGenerationPresentation P)
    (jointFromStorage : LaunchJointFiniteMetricFromItsStorage)
    (hF : IsLaunchFiniteSourceNormalization P a E F) (hWit : IsCartanGenerationWitness P a W)
    (hB : IsLaunchAnalyticNormalization P a W B)
    (N : ℕ) (p : GenerationParam k) (hp : p ∈ storedJetComparisonBase F B)
    (hMoser : ∀ (i : K5Chart) (j : Fin 5) (x : P9Pt), x ∈ StoredSkyCore (.moser i false j) →
      F.X N p (.moser i false j) =ᶠ[𝓝 x]
        fun y => jetTrunc N (fun ε => B.Y p ε (.moser i false j) y))
    (hGraph : ∀ (i : K5Chart) (x : MPt × K5Dir), x ∈ StoredSkyCore (.graph i) →
      F.X N p (.graph i) =ᶠ[𝓝 x] fun y => jetTrunc N (fun ε => B.Y p ε (.graph i) y))
    (hEval : ∀ (inv : Bool) (j : Index) (x : MPt), x ∈ StoredSkyCore (.evaluation inv j) →
      F.X N p (.evaluation inv j) =ᶠ[𝓝 x]
        fun y => jetTrunc N (fun ε => B.Y p ε (.evaluation inv j) y))
    (hDens : ∀ (inv : Bool) (x : MPt), x ∈ StoredSkyCore (.density inv) →
      F.X N p (.density inv) =ᶠ[𝓝 x] fun y => jetTrunc N (fun ε => B.Y p ε (.density inv) y))
    (metric : ∀ (L : FiniteSourceMetricLift) (A : FinitePhysicalRayFlow),
      IsLaunchFiniteMetricTransport N P (a.label p) (F.domain N p) L A →
      (∀ i j d, ∃ H : ℂ → FormalNormalMetric.Metric ℂ,
        (∀ᶠ ε in 𝓝 (0 : ℂ), ∃ h, H ε = ActualMarkedMetricTaylor.matrixTaylor (L.metric ε) h) ∧
        MvPowerSeries.coeff d (F.formalMetric N p i j) =
          jetTrunc N (fun ε => MvPowerSeries.coeff d (H ε i j))) →
      (∀ i j, AnalyticAt ℂ (fun u : ℂ × PlaneWaves.Point => L.metric u.1 u.2 i j) (0, 0)) →
      ∃ r : ℝ, 0 < r ∧
        (∀ i j, AnalyticOnNhd ℂ (fun u : ℂ × PlaneWaves.Point => L.metric u.1 u.2 i j)
            (ball 0 r ×ˢ ball 0 r) ∧
          AnalyticOnNhd ℂ (fun u : ℂ × PlaneWaves.Point => W.metric p u.1 u.2 i j)
            (ball 0 r ×ˢ ball 0 r)) ∧
        ∀ x ∈ ball (0 : PlaneWaves.Point) r, ∀ i j,
          jetTrunc N (fun ε => L.metric ε x i j) = jetTrunc N (fun ε => W.metric p ε x i j))
    (i : K5Chart) (x : P9Pt) (hx : x ∈ StoredSkyCore (.cauchy i 1)) :
    F.X N p (.cauchy i 1) =ᶠ[𝓝 x] fun y => jetTrunc N (fun ε => B.Y p ε (.cauchy i 1) y) := by
  have hxS : CompactModelSky x := hx
  have hpF : p ∈ F.nearby := hp.1
  have hpB : p ∈ B.nearby := hp.2
  have hzero : (0 : MPt) ∈ ({x | x = 0} : Set MPt) := rfl
  have hJoint := hF.2.1
  -- the finite witness
  obtain ⟨dF, _, L, A, Q, Y, witness⟩ := hF.2.2 N p hpF
  dsimp only at witness
  obtain ⟨_, _, _, tF, cF, rF, sF, coF, readF⟩ := witness
  have joint := jointFromStorage P present Y Q dF tF cF rF
    (sF.mono fun _ h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1,
      h.2.2.2.2.2.2.1⟩)
  obtain ⟨r, hr, an, gj⟩ := metric L A tF coF joint
  obtain ⟨-, hN0, hAux0, hG0, -, -, -, -, hCD0, -⟩ := sF.self_of_nhds
  have hT0 := tF.1.self_of_nhds
  have atMarkF : ∀ q : K5Dir, ‖q‖ < (F.domain N p).directionRadius →
      generationLaunchLabel (Y 0) i 0 q = (q 0, q 1) := fun q hq =>
    launchLabelAtMark_of_centralDirection branch est P _ Y _ _ _ _ _ _ _ _ _ _ hT0.1 hT0.2.2 dF
      hN0 cF hG0 rF hCD0 i q hq
  have formF := to7_launchCauchySlope_finite basic atlas tF dF cF hG0 rF sF i atMarkF hxS
  -- the analytic witness
  have hB' := hB
  obtain ⟨⟨-, -, hnb⟩, dB, hTc, hTcb, -, hreg, -, -, hamp⟩ := hB'
  have hTc0 : (0 : ℝ) ≤ B.Tc := by linarith
  obtain ⟨-, -, hNB0, hAuxB0, hGB0, -, hCB0, -, -, -, -, hCDB0, -⟩ :=
    hamp p hpB 0 (Metric.mem_closedBall_self hTc0)
  have hWit' := hWit
  obtain ⟨-, -, -, -, -, hWp⟩ := hWit'
  have hsub0 : (0 : ℂ) ∈ closedBall (0 : ℂ) W.Tb := mem_closedBall_self (by linarith)
  obtain ⟨-, -, -, hD0, -, htr0, hray0, -⟩ := hWp p (hnb hpB) 0 hsub0
  rw [hray0] at hNB0
  have atMarkB : ∀ q : K5Dir, ‖q‖ < B.D.directionRadius →
      generationLaunchLabel (B.Y p 0) i 0 q = (q 0, q 1) := by
    intro q hq
    have hball := centralStoredAngle_on_direction_ball B.nearby p hpB B.Tc hTc0 branch est P B.D
      B.Y (B.ray p 0) _ _ _ _ _ _ _ _ _ hD0 htr0 dB hNB0 hCB0 hGB0 hreg i
      (launchSeedOfCentralDirection dB hCDB0 i) q hq
    have e0 : B.Y p 0 (.graphDirectionInverse i 0) (0, q) = -q 0 := congrFun hball.1 0
    have e1 : B.Y p 0 (.graphDirectionInverse i 1) (0, q) = -q 1 := congrFun hball.1 1
    simp only [generationLaunchLabel, e0, e1, neg_neg]
  have formB := to8_launchCauchySlope_analytic basic atlas hWit hB hpB i atMarkB hxS
  -- central values at amplitude zero
  obtain ⟨hxF, hxMF, hθ1, hθF⟩ := to8CompactSky_facts dF i hxS
  obtain ⟨hxB, hxMB, -, hθB⟩ := to8CompactSky_facts dB i hxS
  have cF' := cF
  have gF' := hG0
  rcases hQ0 : Q 0 with ⟨U, O, φ, α, c, Qs, G1, G2, G3, G4, G5⟩
  rw [hQ0] at cF' gF'
  obtain ⟨hEfF0, hEtF0, -, -, -, hcenF, -⟩ := cF'
  have hMF0 : storedMoser (Y 0) i false x = generationFlatToPhysical x := by
    have hU : U = (F.domain N p).chart := gF'.1
    have hzU : x ∈ U i := by
      rw [hU]
      exact hxF
    exact (hcenF i x hzU hxMF).1
  have cB' := hCB0
  have gB' := hGB0
  rcases hS0 : B.ray p 0 with ⟨UB, OB, φB, αB, cB, QB, H1, H2, H3, H4, H5⟩
  rw [hS0] at cB' gB'
  obtain ⟨hEfB0, hEtB0, -, -, -, hcenB, -⟩ := cB'
  have hMB0 : storedMoser (B.Y p 0) i false x = generationFlatToPhysical x := by
    have hU : UB = B.D.chart := gB'.1
    have hzU : x ∈ UB i := by
      rw [hU]
      exact hxB
    exact (hcenB i x hzU hxMB).1
  have hHB0 : hitBase (P.physicalChart i) (generationFlatToPhysical x) = 0 := by
    have hxS' := hxS
    obtain ⟨⟨hx0, hx1, hx3⟩, -, -⟩ := hxS'
    funext q
    simp [hitBase, generationFlatToPhysical, hx0, hx1, hx3]
  -- buffers
  have dF' := dF
  obtain ⟨hprF, -, -, -, -, hchMF, -, hballF, _, -, hmF⟩ := dF'
  have dB' := dB
  obtain ⟨hprB, -, -, -, -, hchMB, -, hballB, _, -, hmB⟩ := dB'
  have h0F : (0 : MPt) ∈ ball (0 : MPt) (F.domain N p).pointRadius := mem_ball_self hprF
  have h0B : (0 : MPt) ∈ ball (0 : MPt) B.D.pointRadius := mem_ball_self hprB
  -- joint analyticity at amplitude zero
  have aσF : AnalyticAt ℂ (fun u : ℂ × MPt => Y u.1 (.density false) u.2) (0, 0) :=
    to8Slice (E := MPt) (base := Set.univ) (Tc := 0)
      (parent := (F.domain N p).parent (.density false)) (Yc := fun _ ε => Y ε (.density false))
      (rF (.density false)) (p := 0) (Set.mem_univ _) le_rfl
      ((hmF (.density false)).2.2.1 ((hballF 0 h0F).2.1 false))
  have aσB : AnalyticAt ℂ (fun u : ℂ × MPt => B.Y p u.1 (.density false) u.2) (0, 0) :=
    to8Slice (E := MPt) (base := B.nearby) (Tc := B.Tc)
      (parent := B.D.parent (.density false)) (Yc := fun p' ε => B.Y p' ε (.density false))
      (hreg (.density false)) hpB hTc0 ((hmB (.density false)).2.2.1 ((hballB 0 h0B).2.1 false))
  have aEF : ∀ inv : Bool, AnalyticAt ℂ (fun u : ℂ × MPt => storedEval (Y u.1) inv u.2) (0, 0) :=
    fun inv => AnalyticAt.pi (f := fun s (e : ℂ × MPt) => Y e.1 (.evaluation inv s) e.2) fun s =>
      to8Slice (E := MPt) (base := Set.univ) (Tc := 0)
        (parent := (F.domain N p).parent (.evaluation inv s))
        (Yc := fun _ ε => Y ε (.evaluation inv s)) (rF (.evaluation inv s)) (p := 0)
        (Set.mem_univ _) le_rfl ((hmF (.evaluation inv s)).2.2.1 ((hballF 0 h0F).1 inv s))
  have aEB : ∀ inv : Bool,
      AnalyticAt ℂ (fun u : ℂ × MPt => storedEval (B.Y p u.1) inv u.2) (0, 0) :=
    fun inv => AnalyticAt.pi (f := fun s (e : ℂ × MPt) => B.Y p e.1 (.evaluation inv s) e.2)
      fun s => to8Slice (E := MPt) (base := B.nearby) (Tc := B.Tc)
        (parent := B.D.parent (.evaluation inv s))
        (Yc := fun p' ε => B.Y p' ε (.evaluation inv s)) (hreg (.evaluation inv s)) hpB hTc0
        ((hmB (.evaluation inv s)).2.2.1 ((hballB 0 h0B).1 inv s))
  have aMF : AnalyticAt ℂ (fun u : ℂ × P9Pt => storedMoser (Y u.1) i false u.2) (0, x) :=
    AnalyticAt.pi (f := fun s (e : ℂ × P9Pt) => Y e.1 (.moser i false s) e.2) fun s =>
      to8Slice (E := P9Pt) (base := Set.univ) (Tc := 0)
        (parent := (F.domain N p).parent (.moser i false s))
        (Yc := fun _ ε => Y ε (.moser i false s)) (rF (.moser i false s)) (p := 0)
        (Set.mem_univ _) le_rfl ((hmF (.moser i false s)).2.2.1 (hchMF i s hxF))
  have aMB : AnalyticAt ℂ (fun u : ℂ × P9Pt => storedMoser (B.Y p u.1) i false u.2) (0, x) :=
    AnalyticAt.pi (f := fun s (e : ℂ × P9Pt) => B.Y p e.1 (.moser i false s) e.2) fun s =>
      to8Slice (E := P9Pt) (base := B.nearby) (Tc := B.Tc)
        (parent := B.D.parent (.moser i false s))
        (Yc := fun p' ε => B.Y p' ε (.moser i false s)) (hreg (.moser i false s)) hpB hTc0
        ((hmB (.moser i false s)).2.2.1 (hchMB i s hxB))
  have aGF : AnalyticAt ℂ (fun w : ℂ × (MPt × K5Dir) => Y w.1 (.graph i) w.2)
      (0, ((0 : MPt), launchRayAngle x)) :=
    to8Slice (E := MPt × K5Dir) (base := Set.univ) (Tc := 0)
      (parent := (F.domain N p).parent (.graph i)) (Yc := fun _ ε => Y ε (.graph i))
      (rF (.graph i)) (p := 0) (Set.mem_univ _) le_rfl
      ((hmF (.graph i)).2.2.1 ((hballF 0 h0F).2.2 i _ hθF).1)
  have aGB : AnalyticAt ℂ (fun w : ℂ × (MPt × K5Dir) => B.Y p w.1 (.graph i) w.2)
      (0, ((0 : MPt), launchRayAngle x)) :=
    to8Slice (E := MPt × K5Dir) (base := B.nearby) (Tc := B.Tc)
      (parent := B.D.parent (.graph i)) (Yc := fun p' ε => B.Y p' ε (.graph i))
      (hreg (.graph i)) hpB hTc0 ((hmB (.graph i)).2.2.1 ((hballB 0 h0B).2.2 i _ hθB).1)
  -- the jets of the inner components
  have hmJ : ∀ᶠ y in 𝓝 x, jetTruncVec N (fun ε => storedMoser (Y ε) i false y) =
      jetTruncVec N (fun ε => storedMoser (B.Y p ε) i false y) := by
    have hs : ∀ s : Fin 5, ∀ᶠ y in 𝓝 x,
        jetTrunc N (fun ε => Y ε (.moser i false s) y) =
          jetTrunc N (fun ε => B.Y p ε (.moser i false s) y) := by
      intro s
      filter_upwards [hMoser i s x hxS, ((hmF (.moser i false s)).2.1).mem_nhds (hchMF i s hxF)]
        with y h1 h2
      exact (readF (.moser i false s) y h2).symm.trans h1
    filter_upwards [Filter.eventually_all.2 hs] with y hy
    funext s
    exact hy s
  have heJ : ∀ inv : Bool, ∀ᶠ w in 𝓝 (0 : MPt),
      jetTruncVec N (fun ε => storedEval (Y ε) inv w) =
        jetTruncVec N (fun ε => storedEval (B.Y p ε) inv w) := by
    intro inv
    have hs : ∀ s : Index, ∀ᶠ w in 𝓝 (0 : MPt),
        jetTrunc N (fun ε => Y ε (.evaluation inv s) w) =
          jetTrunc N (fun ε => B.Y p ε (.evaluation inv s) w) := by
      intro s
      filter_upwards [hEval inv s 0 hzero,
        ((hmF (.evaluation inv s)).2.1).mem_nhds ((hballF 0 h0F).1 inv s)] with w h1 h2
      exact (readF (.evaluation inv s) w h2).symm.trans h1
    filter_upwards [Filter.eventually_all.2 hs] with w hw
    funext s
    exact hw s
  have hdJ : ∀ᶠ w in 𝓝 (0 : MPt), jetTrunc N (fun ε => Y ε (.density false) w) =
      jetTrunc N (fun ε => B.Y p ε (.density false) w) := by
    filter_upwards [hDens false 0 hzero,
      ((hmF (.density false)).2.1).mem_nhds ((hballF 0 h0F).2.1 false)] with w h1 h2
    exact (readF (.density false) w h2).symm.trans h1
  have hgJ : ∀ᶠ w in 𝓝 ((0 : MPt), launchRayAngle x),
      jetTrunc N (fun ε => Y ε (.graph i) w) = jetTrunc N (fun ε => B.Y p ε (.graph i) w) := by
    filter_upwards [hGraph i ((0 : MPt), launchRayAngle x) ⟨rfl, hθ1⟩,
      ((hmF (.graph i)).2.1).mem_nhds ((hballF 0 h0F).2.2 i _ hθF).1] with w h1 h2
    exact (readF (.graph i) w h2).symm.trans h1
  -- the auxiliary metric
  have aAF : ∀ a b, AnalyticAt ℂ
      (fun u : ℂ × MPt => generationAuxMetric (Y u.1) (L.metric u.1) u.2 a b) (0, 0) :=
    fun a b => to8_auxMetric_analyticAt (fun u : ℂ × MPt => storedEval (Y u.1) true u.2)
      (aEF true) hEtF0 (fun u : ℂ × MPt => Y u.1 (.density false) u.2) aσF L.metric hr
      (fun a b => (an a b).1) a b
  have aAB : ∀ a b, AnalyticAt ℂ
      (fun u : ℂ × MPt => generationAuxMetric (B.Y p u.1) (W.metric p u.1) u.2 a b) (0, 0) :=
    fun a b => to8_auxMetric_analyticAt (fun u : ℂ × MPt => storedEval (B.Y p u.1) true u.2)
      (aEB true) hEtB0 (fun u : ℂ × MPt => B.Y p u.1 (.density false) u.2) aσB (W.metric p) hr
      (fun a b => (an a b).2) a b
  have jA := to8_auxMetricJets compv commute reads ring N
    (fun u : ℂ × MPt => storedEval (Y u.1) true u.2)
    (fun u : ℂ × MPt => storedEval (B.Y p u.1) true u.2) (aEF true) (aEB true) hEtF0 hEtB0
    (heJ true) (fun u : ℂ × MPt => Y u.1 (.density false) u.2)
    (fun u : ℂ × MPt => B.Y p u.1 (.density false) u.2) aσF aσB hdJ L.metric (W.metric p) r hr
    (fun a b => (an a b).1) (fun a b => (an a b).2) gj
  have detF : ∀ᶠ y in 𝓝 (0 : MPt),
      (generationAuxMetric (Y 0) (L.metric 0) y).det ≠ 0 :=
    Filter.mem_of_superset (ball_mem_nhds (0 : MPt) hprF) fun y hy => (hAux0 y hy).1
  have detB : ∀ᶠ y in 𝓝 (0 : MPt),
      (generationAuxMetric (B.Y p 0) (W.metric p 0) y).det ≠ 0 :=
    Filter.mem_of_superset (ball_mem_nhds (0 : MPt) hprB) fun y hy => (hAuxB0 y hy).1
  -- the ray start
  have hLa : ∀ v, AnalyticAt ℂ (hitBase (P.physicalChart i)) v := fun v =>
    to8AnalyticAt_hitBase (P.physicalChart i) v
  have hLc : Continuous (hitBase (P.physicalChart i)) :=
    continuous_iff_continuousAt.2 fun v => (hLa v).continuousAt
  have hLF : hitBase (P.physicalChart i) (storedMoser (Y 0) i false x) = 0 := by
    rw [hMF0]
    exact hHB0
  have hLB : hitBase (P.physicalChart i) (storedMoser (B.Y p 0) i false x) = 0 := by
    rw [hMB0]
    exact hHB0
  obtain ⟨hs, hs0⟩ := to8StartJets compv N
    (fun u : ℂ × P9Pt => storedMoser (Y u.1) i false u.2)
    (fun u : ℂ × P9Pt => storedMoser (B.Y p u.1) i false u.2)
    (fun u : ℂ × MPt => storedEval (Y u.1) false u.2)
    (fun u : ℂ × MPt => storedEval (B.Y p u.1) false u.2)
    (hitBase (P.physicalChart i)) hLc hLa x hLF hLB hEfF0 aMF aMB (aEF false) (aEB false)
    hmJ (heJ false)
  -- the angle
  have hAngC : Continuous launchRayAngle := by
    refine continuous_pi fun k => ?_
    fin_cases k
    · exact continuous_apply 2
    · exact continuous_apply 4
  -- the formulas, swapped to `∀ᶠ z, ∀ᶠ ε`
  have hc : ∀ᶠ z in 𝓝 x,
      (∀ᶠ ε in 𝓝 (0 : ℂ), Y ε (.cauchy i 1) z =
        to7SlopeOuter (fun u : ℂ × MPt => Y u.1 (.density false) u.2)
          (fun q => Y q.1 (.graph i) (q.2, launchRayAngle z))
          (fun u : ℂ × MPt => generationAuxMetric (Y u.1) (L.metric u.1) u.2)
          (ε, launchRayStart P (Y ε) i z)) ∧
      ∀ᶠ ε in 𝓝 (0 : ℂ), B.Y p ε (.cauchy i 1) z =
        to7SlopeOuter (fun u : ℂ × MPt => B.Y p u.1 (.density false) u.2)
          (fun q => B.Y p q.1 (.graph i) (q.2, launchRayAngle z))
          (fun u : ℂ × MPt => generationAuxMetric (B.Y p u.1) (W.metric p u.1) u.2)
          (ε, launchRayStart P (B.Y p ε) i z) := by
    have hsw : Tendsto (fun w : P9Pt × ℂ => (w.2, w.1)) (𝓝 (x, (0 : ℂ))) (𝓝 ((0 : ℂ), x)) :=
      continuous_swap.tendsto (x, (0 : ℂ))
    have h' := hsw.eventually (formF.and formB)
    rw [nhds_prod_eq] at h'
    filter_upwards [h'.curry] with z hz
    exact ⟨hz.mono fun _ h => h.1, hz.mono fun _ h => h.2⟩
  have hjet := to8_cauchySlopeJets_local comp ring commute reads N (z₀ := x)
    (σF := fun u : ℂ × MPt => Y u.1 (.density false) u.2)
    (σB := fun u : ℂ × MPt => B.Y p u.1 (.density false) u.2)
    (GF := fun w : ℂ × (MPt × K5Dir) => Y w.1 (.graph i) w.2)
    (GB := fun w : ℂ × (MPt × K5Dir) => B.Y p w.1 (.graph i) w.2)
    (AF := fun u : ℂ × MPt => generationAuxMetric (Y u.1) (L.metric u.1) u.2)
    (AB := fun u : ℂ × MPt => generationAuxMetric (B.Y p u.1) (W.metric p u.1) u.2)
    (θ := launchRayAngle) (θ₀ := launchRayAngle x)
    (sF := fun z ε => launchRayStart P (Y ε) i z) (sB := fun z ε => launchRayStart P (B.Y p ε) i z)
    (cF := fun z ε => Y ε (.cauchy i 1) z) (cB := fun z ε => B.Y p ε (.cauchy i 1) z)
    aσF aσB aAF aAB aGF aGB detF detB hdJ jA hgJ (hAngC.tendsto x) hs hs0 hc
  have hxcoreC : x ∈ (F.domain N p).core (.cauchy i 1) :=
    ((hJoint N (.cauchy i 1)).2.2 (p, x) ((hJoint N (.cauchy i 1)).2.1
      (Set.mk_mem_prod hpF hx))).2
  filter_upwards [((hmF (.cauchy i 1)).2.1).mem_nhds hxcoreC, hjet] with y h1 h2
  exact (readF (.cauchy i 1) y h1).trans h2

/-- The card `T_6_3_to8_launch_cauchy_slope_slices`. -/
theorem S_6_3_to8_launch_cauchy_slope_slices_v1
    (h1 : T_6_3_central_stored_angle_on_direction_ball)
    (h2 : T_6_3_launch_label_at_mark_of_central_direction)
    (h3 : T_6_3_launch_seed_of_central_direction)
    (h4 : T_6_3_to7_launch_cauchy_slope_finite)
    (h5 : T_6_3_to8_aux_metric_analytic_at)
    (h6 : T_6_3_to8_aux_metric_jets)
    (h7 : T_6_3_to8_cauchy_slope_jets_local)
    (h8 : T_6_3_to8_launch_cauchy_slope_analytic)
    (h9 : T_4_2_sky_basic)
    (h10 : T_4_2_hit_atlas_core)
    (h11 : T_4_2_sky_branch)
    (h12 : T_4_2_hit_estimates)
    (h13 : T_6_jet_multivariate_comp_congruent)
    (h14 : T_6_jet_multivariate_comp_vec)
    (h15 : T_6_jet_trunc_ring_hom)
    (h16 : T_6_amp_coeff_spatial_deriv)
    (h17 : T_6_jet_coeff_trunc_formula)
    (h18 : T_6_3_launch_joint_finite_metric_from_storage) :
    T_6_3_to8_launch_cauchy_slope_slices := by
  unfold T_6_3_to8_launch_cauchy_slope_slices
  intro k P a E F W B present hF hWit hB N p hp hMoser hGraph hEval hDens metric i x hx
  exact @to8_launchCauchySlopeSlices (by unfold T_6_3_central_stored_angle_on_direction_ball at h1; intro a1 a2 a3 a4 a5 a6 _c7 _c8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27 a28 a29 a30; exact @h1 a1 a2 a3 a4 a5 a6 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27 a28 a29 a30) (fun _ _ => h2) h3 (fun _ _ => h4) h5 (fun _ _ _ _ => h6) (fun _ _ _ _ => h7) (fun _ _ => h8) h9 h10 h11 h12 h13 h14 h15 h16 h17 k P a E F W B present h18 hF hWit hB N p hp hMoser hGraph hEval hDens metric i x hx

end ProjectiveTwistorEinsteinGerms.Cards
