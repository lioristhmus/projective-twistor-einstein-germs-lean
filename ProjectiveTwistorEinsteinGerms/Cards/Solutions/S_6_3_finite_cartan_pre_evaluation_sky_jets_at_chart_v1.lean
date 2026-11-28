module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_finite_cartan_pre_evaluation_sky_jets_at_chart
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_actual_stored_sky_readback_at_retained
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_inverse_jets_from_left_germs
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_joint_readout_jets_after_composition
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_stored_pre_eval_sky_rows_from_model_jets
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_launch_material_position
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_multivariate_comp_vec
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_trunc_residue
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_trunc_ring_hom
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_sky_branch
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_hit_estimates
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_sky_glue
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Analysis.Convex.PathConnected

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Filter Metric

open scoped Topology

private theorem actualCartanPhysicalSlice
    {k : ℕ} {P : GenerationPresentation} {a : GenerationInput k} {W : CartanGenerationWitness k}
    (hW : IsCartanGenerationWitness P a W) (p : GenerationParam k) (hp : p ∈ a.base) :
    ∀ᶠ ε in 𝓝 (0 : ℂ), IsHitFlowData (W.metric p ε) (W.frame p ε) (W.geodesic p ε)
      W.radius W.chartRadius W.velocityBound W.timeRadius ∧
      IsHitTransition (W.frame p ε) (W.geodesic p ε) W.timeRadius W.chartRadius P.physicalChart
        (hitTransition (W.frame p ε) (W.geodesic p ε) W.timeRadius W.chartRadius P.physicalChart) ∧
      W.ray p ε = generationRayTupleWithFrame P (ε * a.label p) (W.metric p ε) (W.frame p ε)
        (W.geodesic p ε) (W.parallelTractor p ε) W.chartRadius W.timeRadius := by
  have pos := zero_lt_one.trans hW.1
  filter_upwards [closedBall_mem_nhds (0 : ℂ) pos] with ε hε
  have f := hW.2.2.2.2.2 p hp ε hε
  exact ⟨f.2.2.2.1,f.2.2.2.2.2.1,f.2.2.2.2.2.2.1⟩

private theorem storedSkyHit_from_selectors
    {k : ℕ} {P : GenerationPresentation} {W : CartanGenerationWitness k}
    (p : GenerationParam k) (A : FinitePhysicalRayFlow)
    (N : ℕ) (i : K5Chart) (q : K5Dir) (hq : ‖q‖ ≤ 1)
    (α r : ℝ) (hα : 0 < α) (hr : 0 < r) :
    let f := fun t : ℂ × (Point × (ℂ × ℂ)) =>
      skyBranch (A.frame t.1) (A.geodesic t.1) A.timeRadius A.chartRadius t.2.1 (P.physicalChart i) t.2.2
    let c := fun t : ℂ × (Point × (ℂ × ℂ)) =>
      skyBranch (W.frame p t.1) (W.geodesic p t.1) W.timeRadius W.chartRadius t.2.1 (P.physicalChart i) t.2.2
    let V := {t : ℂ × (Point × (ℂ × ℂ)) | t.1 ∈ ball (0 : ℂ) α ∧ ‖t.2.1‖ < r/5 ∧
      ‖t.2.2.1‖ < 5/4 ∧ ‖t.2.2.2‖ < 5/4}
    let Hf := storedSkyOldAngleHit P i A.frame A.geodesic A.chartRadius A.timeRadius
    let Hc := storedSkyOldAngleHit P i (W.frame p) (W.geodesic p) W.chartRadius W.timeRadius
    AnalyticOnNhd ℂ f V → AnalyticOnNhd ℂ c V →
    (∀ (x : Point) (u : ℂ × ℂ), ‖x‖ < r/5 → ‖u.1‖ < 5/4 → ‖u.2‖ < 5/4 →
      jetTruncVec N (fun ε => (f (ε,x,u)).1) = jetTruncVec N (fun ε => (c (ε,x,u)).1)) →
    AnalyticAt ℂ Hf (0,0,-q) ∧ AnalyticAt ℂ Hc (0,0,-q) ∧
      ∀ᶠ t : Point × K5Dir in 𝓝 (0,-q),
        jetTruncVec N (fun ε => Hf (ε,t)) = jetTruncVec N (fun ε => Hc (ε,t)) := by
  intro f c V Hf Hc af ac compare
  let b := ((0 : ℂ),(0 : Point),-q)
  let s := ((0 : Point),-q)
  let select := fun t : ℂ × (Point × K5Dir) => (t.1,t.2.1,(t.2.2 0,t.2.2 1))
  have pos : 0 < r/5 := div_pos hr (by norm_num)
  have negq : ‖-q‖ ≤ 1 := by simpa only [norm_neg] using hq
  have small (j : Fin 2) : ‖(-q) j‖ < (5 : ℝ) / 4 :=
    ((norm_le_pi_norm (-q) j).trans negq).trans_lt (by norm_num)
  have smallX : ‖(select b).2.1‖ < r/5 := by
    change ‖(0 : Point)‖ < r/5
    simpa only [norm_zero] using pos
  have hb : select b ∈ V := ⟨mem_ball_self hα,smallX,small 0,small 1⟩
  have arg : AnalyticAt ℂ select b := by
    have ax : AnalyticAt ℂ (fun t : ℂ × (Point × K5Dir) => t.2.1) b :=
      analyticAt_fst.comp (f := Prod.snd) analyticAt_snd
    have ad : AnalyticAt ℂ (fun t : ℂ × (Point × K5Dir) => t.2.2) b :=
      analyticAt_snd.comp (f := Prod.snd) analyticAt_snd
    refine analyticAt_fst.prod (ax.prod ?_)
    exact (analyticAt_pi_iff.mp ad 0).prod (analyticAt_pi_iff.mp ad 1)
  refine ⟨(analyticAt_fst.comp (af _ hb)).comp (f := select) arg,
    (analyticAt_fst.comp (ac _ hb)).comp (f := select) arg,?_⟩
  have hx := (continuous_fst.continuousAt (x := s)).norm.eventually_lt continuousAt_const
    (show ‖(0 : Point)‖ < r/5 by simpa only [norm_zero] using pos)
  have hu (j : Fin 2) : ∀ᶠ t : Point × K5Dir in 𝓝 s, ‖t.2 j‖ < (5 : ℝ)/4 := by
    have h : ContinuousAt (fun t : Point × K5Dir => t.2 j) s :=
      (continuous_apply j).continuousAt.comp continuous_snd.continuousAt
    exact h.norm.eventually_lt continuousAt_const (small j)
  filter_upwards [hx,hu 0,hu 1] with t xt u₀ u₁
  exact compare t.1 (t.2 0,t.2 1) xt u₀ u₁

/-- The graph before four-evaluation and its actual selected old direction
agree for the finite and Cartan stores on the retained sky germs. The
two old directions are supplied by the central branch seeds of those
same stores. -/
private theorem finiteCartanPreEvaluationSkyJetsAtChart (actualStoredSkyReadback_at_retained : (open FixedTangent PlaneWaves CoordinateFields Filter Metric in open scoped Topology in ∀ {k : ℕ}, ∀ (base : Set (GenerationParam k)), ∀ (p : GenerationParam k), (p ∈ base) → ∀ (r : ℝ), (0 ≤ r) → ∀ (Y : GenerationParam k → ℂ → StoredRayTuple ℂ), (T_4_2_sky_branch) → (T_4_2_hit_estimates) → (T_4_2_sky_glue) → ∀ (P : GenerationPresentation), ∀ (D : GenerationDomains), ∀ (label : ℂ → ℂ), ∀ (g : ℂ → MetricField), ∀ (F : ℂ → Point → Matrix Index Index ℂ), ∀ (γ : ℂ → Point → Point → ℂ → Point), ∀ (A : ℂ → Point → Point → ℂ → Matrix (Fin 6) (Fin 6) ℂ), ∀ (ρ : ℝ), ∀ (R : ℝ), ∀ (K : ℝ), ∀ (T : ℝ), ∀ (S : ℂ → RayTuple K5Chart), (HasCommonSkyBuffer D) → (∀ s, StoredRayAnalyticOn base r D Y s) → (IsActualCentralStorage D (Y p 0) (S 0)) → (IsStoredRayGeometry D (Y p 0) (S 0)) → (∀ᶠ ε in 𝓝 (0 : ℂ), IsHitFlowData (g ε) (F ε) (γ ε) ρ R K T ∧
      IsHitTransition (F ε) (γ ε) T R P.physicalChart
        (hitTransition (F ε) (γ ε) T R P.physicalChart)) → (∀ᶠ ε in 𝓝 (0 : ℂ), IsLaunchChartNormalization P D (Y p ε)
      (generationRayTupleWithFrame P (label ε) (g ε) (F ε) (γ ε) (A ε) R T) (S ε)) → (∀ᶠ ε in 𝓝 (0 : ℂ), IsPrescribedMoser P
      (generationRayForms (generationRayTupleWithFrame P (label ε) (g ε) (F ε) (γ ε) (A ε) R T)) D (Y p ε)) → ∀ (i : K5Chart), ∀ (q : K5Dir), (‖q‖ ≤ 1) → (∃ s : K5Dir, ‖s‖ < D.directionRadius ∧ ‖centralStoredAngle (Y p 0) i s‖ < D.directionRadius) → (let z : P9Pt := ![0,0,q 0,0,q 1]
    let w := generationFlatToPhysical z
    let M := moserAtAmplitude (Y p) i false
    let J := moserAtAmplitude (Y p) i true
    let H := storedSkyOldAngleHit P i F γ R T
    let U := fun t : ℂ × (Point × K5Dir) => preEvaluationOldAngle (Y p t.1) i t.2.1 t.2.2
    let b := ((0 : ℂ),(0 : Point),q)
    H (0,0,-q) = w ∧
    (M (0,z) = w ∧ AnalyticAt ℂ M (0,z) ∧ AnalyticAt ℂ J (0,w) ∧
      ∀ᶠ t in 𝓝 ((0 : ℂ),z), J (t.1,M t) = t.2) ∧
    AnalyticAt ℂ U b ∧ U b = -q ∧ ∀ᶠ t in 𝓝 b,
      let v := J (t.1,H (t.1,t.2.1,U t))
      v 2 = t.2.2 0 ∧ v 4 = t.2.2 1 ∧ Y p t.1 (.graphBeforeEvaluation i) t.2 = k5GraphU v))) (inverseJetsFromLeftGerms : T_6_jet_multivariate_comp_vec → T_6_3_inverse_jets_from_left_germs) (jointReadoutJets_after_composition : (open Filter Amplitude in open scoped Topology in ∀ {X : Type}, ∀ {ι : Type}, ∀ {κ : Type}, ∀ [NormedAddCommGroup X], ∀ [NormedSpace ℂ X], ∀ [Fintype ι], ∀ [Fintype κ], (T_6_jet_multivariate_comp_vec) → (T_6_jet_trunc_residue) → ∀ (N : ℕ), ∀ (F : ℂ × X → ι → ℂ), ∀ (G : ℂ × X → ι → ℂ), ∀ (J : ℂ × (ι → ℂ) → κ → ℂ), ∀ (I : ℂ × (ι → ℂ) → κ → ℂ), ∀ (x : X), ∀ (w : ι → ℂ), (F (0,x) = w) → (AnalyticAt ℂ F (0,x)) → (AnalyticAt ℂ G (0,x)) → (AnalyticAt ℂ J (0,w)) → (AnalyticAt ℂ I (0,w)) → (∀ᶠ p in 𝓝 x, jetTruncVec N (fun ε => F (ε,p)) = jetTruncVec N (fun ε => G (ε,p))) → (∀ᶠ y in 𝓝 w, jetTruncVec N (fun ε => J (ε,y)) = jetTruncVec N (fun ε => I (ε,y))) → AnalyticAt ℂ (fun z : ℂ × X => J (z.1,F z)) (0,x) ∧
    AnalyticAt ℂ (fun z : ℂ × X => I (z.1,G z)) (0,x) ∧
    ∀ᶠ p in 𝓝 x, jetTruncVec N (fun ε => J (ε,F (ε,p))) =
      jetTruncVec N (fun ε => I (ε,G (ε,p))))) (storedPreEvalSkyRows_from_modelJets : T_6_jet_multivariate_comp_vec → T_6_jet_trunc_residue → T_6_jet_trunc_ring_hom → T_6_3_stored_pre_eval_sky_rows_from_model_jets)
    (material : MaterialPositionFromSelectedMetric)
    (comp : T_6_jet_multivariate_comp_vec) (res : T_6_jet_trunc_residue)
    (ringJet : T_6_jet_trunc_ring_hom) (branch : T_4_2_sky_branch)
    (est : T_4_2_hit_estimates) (glue : T_4_2_sky_glue)
    {k N : ℕ} {P : GenerationPresentation} {a : GenerationInput k}
    {W : CartanGenerationWitness k} {J : CartanMetricJets k} {B : AnalyticGenerationNormalization k}
    {D : GenerationDomains} {L : FiniteSourceMetricLift}
    {A : FinitePhysicalRayFlow}
    (p : GenerationParam k) (hp : p ∈ B.nearby)
    (hW : IsCartanGenerationWitness P a W) (hJ : IsCartanMetricJets a W J)
    (hB : IsLaunchAnalyticNormalization P a W B)
    (transport : IsLaunchFiniteMetricTransport N P (a.label p) D L A)
    (Y : ℂ → StoredRayTuple ℂ) (S : ℂ → RayTuple K5Chart)
    (dom : HasCommonSkyBuffer D)
    (center : IsActualCentralStorage D (Y 0) (S 0))
    (reg : ∀ s, StoredRayAnalyticOn (Set.univ : Set (GenerationParam 0)) 0 D (fun _ => Y) s)
    (st : ∀ᶠ ε in 𝓝 (0 : ℂ), IsPrescribedMoser P
      (generationRayForms (generationPhysicalRay P (a.label p) L A ε)) D (Y ε) ∧
      IsLaunchChartNormalization P D (Y ε) (generationPhysicalRay P (a.label p) L A ε) (S ε) ∧
      IsStoredRayGeometry D (Y ε) (S ε))
    (H : FormalNormalMetric.Metric (JetAlgebra N)) (finite : IsFiniteGenerationMetric N (a.label p) (a.input p) H)
    (finiteRead : ∀ i j d, ∃ G : ℂ → FormalNormalMetric.Metric ℂ,
      (∀ᶠ ε in 𝓝 (0 : ℂ), ∃ h, G ε = ActualMarkedMetricTaylor.matrixTaylor (L.metric ε) h) ∧
      MvPowerSeries.coeff d (H i j) = jetTrunc N (fun ε => MvPowerSeries.coeff d (G ε i j)))
    (analyticL : ∀ i j, AnalyticAt ℂ (fun z : ℂ × Point => L.metric z.1 z.2 i j) (0,0))
    (i : K5Chart)
    (seedF : ∃ q : K5Dir, ‖q‖ < D.directionRadius ∧ ‖centralStoredAngle (Y 0) i q‖ < D.directionRadius)
    (seedC : ∃ q : K5Dir, ‖q‖ < B.D.directionRadius ∧
      ‖centralStoredAngle (B.Y p 0) i q‖ < B.D.directionRadius)
    (forward : ∀ z, CompactModelSky z → ∀ᶠ v in 𝓝 z,
      jetTruncVec N (fun ε => moserAtAmplitude Y i false (ε,v)) =
        jetTruncVec N (fun ε => moserAtAmplitude (B.Y p) i false (ε,v))) :
    ∀ (q : K5Dir), ‖q‖ ≤ 1 →
      let Uf := fun t : ℂ × (Point × K5Dir) => preEvaluationOldAngle (Y t.1) i t.2.1 t.2.2
      let Uc := fun t : ℂ × (Point × K5Dir) => preEvaluationOldAngle (B.Y p t.1) i t.2.1 t.2.2
      AnalyticAt ℂ Uf (0,0,q) ∧ AnalyticAt ℂ Uc (0,0,q) ∧
      ∀ᶠ v : Point × K5Dir in 𝓝 (0,q),
        jetTruncVec N (fun ε => Uf (ε,v)) = jetTruncVec N (fun ε => Uc (ε,v)) ∧
        jetTrunc N (fun ε => Y ε (.graphBeforeEvaluation i) v) =
          jetTrunc N (fun ε => B.Y p ε (.graphBeforeEvaluation i) v) := by
  have hpA : p ∈ a.base := hB.1.2.2 hp
  obtain ⟨α,r,hα,hr,hitJet⟩ := material p hpA hW hJ transport H finite finiteRead analyticL
  obtain ⟨_,domC,tc,_,_,regC,_,_,allC⟩ := hB
  have posC := zero_lt_one.trans tc
  have origC := allC p hp 0 (mem_closedBall_self posC.le)
  have nearC : ∀ᶠ ε in 𝓝 (0 : ℂ), ε ∈ closedBall 0 B.Tc := closedBall_mem_nhds 0 posC
  have storedC := nearC.mono fun ε hε => allC p hp ε hε
  have dataC := actualCartanPhysicalSlice hW p hpA
  let label := fun ε => ε * a.label p
  let physC := fun ε => generationRayTupleWithFrame P (label ε) (W.metric p ε) (W.frame p ε)
    (W.geodesic p ε) (W.parallelTractor p ε) W.chartRadius W.timeRadius
  have chartC : ∀ᶠ ε in 𝓝 (0 : ℂ), IsLaunchChartNormalization P B.D (B.Y p ε) (physC ε) (B.ray p ε) := by
    filter_upwards [storedC,dataC] with ε s d
    rw [← show W.ray p ε = physC ε from d.2.2]
    exact s.2.2.1
  have moserC : ∀ᶠ ε in 𝓝 (0 : ℂ), IsPrescribedMoser P (generationRayForms (physC ε)) B.D (B.Y p ε) := by
    filter_upwards [storedC,dataC] with ε s d
    rw [← show W.ray p ε = physC ε from d.2.2]
    exact s.2.1
  have dataF := transport.1.mono fun _ h => And.intro h.1 h.2.2
  intro q hq Uf Uc
  let z : P9Pt := ![0,0,q 0,0,q 1]
  let w := generationFlatToPhysical z
  have hz : CompactModelSky z :=
    ⟨⟨rfl,rfl,rfl⟩,(norm_le_pi_norm q 0).trans hq,(norm_le_pi_norm q 1).trans hq⟩
  have f := actualStoredSkyReadback_at_retained (Set.univ : Set (GenerationParam 0)) 0 (Set.mem_univ _)
    0 le_rfl (fun _ => Y) branch est glue P D label L.metric A.frame A.geodesic A.parallelTractor
    A.ambientRadius A.chartRadius A.velocityBound A.timeRadius S dom reg center st.self_of_nhds.2.2
    dataF (st.mono fun _ s => s.2.1) (st.mono fun _ s => s.1) i q hq seedF
  have c := actualStoredSkyReadback_at_retained B.nearby p hp B.Tc posC.le B.Y branch est glue P B.D label
    (W.metric p) (W.frame p) (W.geodesic p) (W.parallelTractor p)
    W.radius W.chartRadius W.velocityBound W.timeRadius (B.ray p) domC regC
    origC.2.2.2.2.2.2.1 origC.2.2.2.2.1
    (dataC.mono fun _ h => ⟨h.1,h.2.1⟩) chartC moserC i q hq seedC
  obtain ⟨hf,⟨fm,afm,afj,lf⟩,auF,eqF,readF⟩ := f
  obtain ⟨_,⟨cm,acm,acj,lc⟩,auC,eqC,readC⟩ := c
  have inverse := inverseJetsFromLeftGerms comp (Fin 5) N (moserAtAmplitude Y i false)
    (moserAtAmplitude (B.Y p) i false) (moserAtAmplitude Y i true) (moserAtAmplitude (B.Y p) i true)
    z w fm cm afm acm afj acj lf lc (forward z hz)
  obtain ⟨ahf,ahc,hits⟩ := storedSkyHit_from_selectors (P := P) (W := W) p A N i q hq α r hα hr
    (hitJet i).1 (hitJet i).2.1 (fun x u hx u₁ u₂ => (hitJet i).2.2 x u hx u₁ u₂)
  let Hf := storedSkyOldAngleHit P i A.frame A.geodesic A.chartRadius A.timeRadius
  let Hc := storedSkyOldAngleHit P i (W.frame p) (W.geodesic p) W.chartRadius W.timeRadius
  let Jf := moserAtAmplitude Y i true
  let Jc := moserAtAmplitude (B.Y p) i true
  obtain ⟨azf,azc,model⟩ := jointReadoutJets_after_composition comp res N Hf Hc Jf Jc
    ((0 : Point),-q) w hf ahf ahc afj acj hits inverse
  exact ⟨auF,auC,storedPreEvalSkyRows_from_modelJets comp res ringJet N i q Y (B.Y p)
    (fun t => Jf (t.1,Hf t)) (fun t => Jc (t.1,Hc t)) azf azc auF auC eqF eqC model readF readC⟩

/-- The card `T_6_3_finite_cartan_pre_evaluation_sky_jets_at_chart`. -/
theorem S_6_3_finite_cartan_pre_evaluation_sky_jets_at_chart_v1
    (h1 : T_6_3_actual_stored_sky_readback_at_retained)
    (h2 : T_6_3_inverse_jets_from_left_germs)
    (h3 : T_6_3_joint_readout_jets_after_composition)
    (h4 : T_6_3_stored_pre_eval_sky_rows_from_model_jets)
    (h5 : T_6_3_launch_material_position)
    (h6 : T_6_jet_multivariate_comp_vec)
    (h7 : T_6_jet_trunc_residue)
    (h8 : T_6_jet_trunc_ring_hom)
    (h9 : T_4_2_sky_branch)
    (h10 : T_4_2_hit_estimates)
    (h11 : T_4_2_sky_glue) :
    T_6_3_finite_cartan_pre_evaluation_sky_jets_at_chart := by
  unfold T_6_3_finite_cartan_pre_evaluation_sky_jets_at_chart
  intro k N P a W J B D L A p hp hW hJ hB transport Y S dom center reg st H finite finiteRead analyticL i seedF seedC forward
  exact @finiteCartanPreEvaluationSkyJetsAtChart (by unfold T_6_3_actual_stored_sky_readback_at_retained at h1; intro a1 a2 a3 a4 a5 a6 a7 _c8 _c9 _c10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27 a28 a29 a30 a31 a32 a33; exact @h1 a1 a2 a3 a4 a5 a6 a7 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27 a28 a29 a30 a31 a32 a33) (fun _ => h2) (by unfold T_6_3_joint_readout_jets_after_composition at h3; intro a1 a2 a3 a4 a5 a6 a7 _c8 _c9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23; exact @h3 a1 a2 a3 a4 a5 a6 a7 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23) (fun _ _ _ => h4) h5 h6 h7 h8 h9 h10 h11 k N P a W J B D L A p hp hW hJ hB transport Y S dom center reg st H finite finiteRead analyticL i seedF seedC forward

end ProjectiveTwistorEinsteinGerms.Cards
