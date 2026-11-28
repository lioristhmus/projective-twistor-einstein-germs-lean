module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_2_launch_finite_source_normalization

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

section FNCCartanAssembly

open FixedTangent PlaneWaves CoordinateFields Amplitude
open scoped Topology

/-- The domains `D` with the point radius cut to `min D.pointRadius r` and the direction radius
cut to `min D.directionRadius d`. All other fields are those of `D`. -/
def S_6_2_launch_finite_source_normalization_v1.fncShrink (D : GenerationDomains) (r d : ℝ) : GenerationDomains :=
  { D with pointRadius := min D.pointRadius r, directionRadius := min D.directionRadius d }

theorem S_6_2_launch_finite_source_normalization_v1.fnc_ball {D : GenerationDomains} {r d : ℝ} {x : MPt}
    (hx : x ∈ Metric.ball (0 : MPt) (fncShrink D r d).pointRadius) :
    x ∈ Metric.ball (0 : MPt) D.pointRadius :=
  Metric.ball_subset_ball (min_le_left _ _) hx

theorem S_6_2_launch_finite_source_normalization_v1.fnc_dir {D : GenerationDomains} {r d t : ℝ}
    (h : t < (fncShrink D r d).directionRadius) : t < D.directionRadius :=
  lt_of_lt_of_le h (min_le_left _ _)

theorem S_6_2_launch_finite_source_normalization_v1.fnc_k5Tube_mono {δ R R' : ℝ} (h : R' ≤ R) : k5Tube δ R' ⊆ k5Tube δ R := by
  intro x hx
  exact ⟨hx.1, hx.2.1, hx.2.2.1, lt_of_lt_of_le hx.2.2.2.1 h, lt_of_lt_of_le hx.2.2.2.2 h⟩

theorem S_6_2_launch_finite_source_normalization_v1.fnc_modelSkyIn {D : GenerationDomains} {r d : ℝ} {z : P9Pt}
    (h : ModelSkyIn (fncShrink D r d) z) : ModelSkyIn D z :=
  ⟨h.1, fnc_dir h.2.1, fnc_dir h.2.2⟩

theorem S_6_2_launch_finite_source_normalization_v1.fnc_modelSkyOverlap {D : GenerationDomains} {r d : ℝ} {i j : K5Chart} {z : P9Pt}
    (h : ModelSkyOverlap (fncShrink D r d) i j z) : ModelSkyOverlap D i j z :=
  ⟨fnc_modelSkyIn h.1, h.2.1, fnc_modelSkyIn h.2.2⟩

theorem S_6_2_launch_finite_source_normalization_v1.fnc_commonSkyBuffer_shrink {D : GenerationDomains} {r d : ℝ}
    (h : HasCommonSkyBuffer D) (hr : 0 < r) (hd : 1 < d) :
    HasCommonSkyBuffer (fncShrink D r d) := by
  obtain ⟨h0, h1, h2, h3, ⟨δ, hδ, htube⟩, h5, h6, h7, h8⟩ := h
  refine ⟨lt_min h0 hr, lt_min h1 hd, h2, h3, ⟨δ, hδ, fun i => ?_⟩, h5, h6, ?_, h8⟩
  · exact (fnc_k5Tube_mono (min_le_left _ _)).trans (htube i)
  · intro x hx
    obtain ⟨e1, e2, e3⟩ := h7 x (fnc_ball hx)
    exact ⟨e1, e2, fun i q hq => e3 i q (fnc_dir hq)⟩

theorem S_6_2_launch_finite_source_normalization_v1.fnc_moser_shrink {P : GenerationPresentation} {α : K5Chart → P9Pt → (P9Pt →L[ℂ] ℂ)}
    {D : GenerationDomains} {Y : StoredRayTuple ℂ} {r d : ℝ}
    (h : IsPrescribedMoser P α D Y) : IsPrescribedMoser P α (fncShrink D r d) Y := h

theorem S_6_2_launch_finite_source_normalization_v1.fnc_geometry_shrink {D : GenerationDomains} {Y : StoredRayTuple ℂ}
    {S : RayTuple K5Chart} {r d : ℝ}
    (h : IsStoredRayGeometry D Y S) : IsStoredRayGeometry (fncShrink D r d) Y S := h

theorem S_6_2_launch_finite_source_normalization_v1.fnc_conjugate_shrink {D : GenerationDomains} {Y : StoredRayTuple ℂ}
    {physical normalized : RayTuple K5Chart} {r d : ℝ}
    (h : IsConjugateNormalizedOverlaps D Y physical normalized) :
    IsConjugateNormalizedOverlaps (fncShrink D r d) Y physical normalized := h

theorem S_6_2_launch_finite_source_normalization_v1.fnc_aux_shrink {D : GenerationDomains} {Y : StoredRayTuple ℂ} {g : MetricField}
    {r d : ℝ} (h : IsPrescribedAuxiliaryMetric D Y g) :
    IsPrescribedAuxiliaryMetric (fncShrink D r d) Y g :=
  fun x hx => h x (fnc_ball hx)

theorem S_6_2_launch_finite_source_normalization_v1.fnc_chart_shrink {P : GenerationPresentation} {D : GenerationDomains}
    {Y : StoredRayTuple ℂ} {physical normalized : RayTuple K5Chart} {r d : ℝ}
    (h : IsLaunchChartNormalization P D Y physical normalized) :
    IsLaunchChartNormalization P (fncShrink D r d) Y physical normalized := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _⟩ := physical
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _⟩ := normalized
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨h1, h2, fun x hx => ?_⟩
  obtain ⟨e1, e2, e3, e4, e5⟩ := h3 x (fnc_ball hx)
  exact ⟨e1, e2, e3, e4, fun i q hq => e5 i q (fnc_dir hq)⟩

theorem S_6_2_launch_finite_source_normalization_v1.fnc_pushed_shrink {D : GenerationDomains} {Y : StoredRayTuple ℂ}
    {physical normalized : RayTuple K5Chart} {r d : ℝ}
    (h : IsPushedForwardSkies D Y physical normalized) :
    IsPushedForwardSkies (fncShrink D r d) Y physical normalized := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _⟩ := physical
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _⟩ := normalized
  exact fun x hx => h x (fnc_ball hx)

theorem S_6_2_launch_finite_source_normalization_v1.fnc_central_shrink {D : GenerationDomains} {Y : StoredRayTuple ℂ}
    {S : RayTuple K5Chart} {r d : ℝ}
    (h : IsActualCentralStorage D Y S) : IsActualCentralStorage (fncShrink D r d) Y S := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _⟩ := S
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  exact ⟨h1, h2, h3, h4, fun i q hq => h5 i q (fnc_dir hq),
    fun i z hz hm => h6 i z hz (fnc_modelSkyIn hm),
    fun i j z hz => h7 i j z (fnc_modelSkyOverlap hz)⟩

theorem S_6_2_launch_finite_source_normalization_v1.fnc_hitTime_shrink {D : GenerationDomains} {Y : StoredRayTuple ℂ} {r d : ℝ}
    (h : CentralHitTimeStorage D Y) : CentralHitTimeStorage (fncShrink D r d) Y :=
  fun i j z hz => h i j z (fnc_modelSkyOverlap hz)

theorem S_6_2_launch_finite_source_normalization_v1.fnc_componentAnalyticOn {k : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {base : Set (GenerationParam k)} {Tc : ℝ} {parent : Set E}
    {Y : GenerationParam k → ℂ → E → ℂ} {p : GenerationParam k}
    (h : componentAnalyticOn base Tc parent Y) (hp : p ∈ base) (hT : 0 ≤ Tc) :
    componentAnalyticOn (Set.univ : Set (GenerationParam 0)) 0 parent (fun _ => Y p) := by
  intro v hv
  have hmem : ((p, v.2) : GenerationParam k × ℂ × E) ∈
      base ×ˢ (Metric.closedBall (0 : ℂ) Tc ×ˢ parent) :=
    ⟨hp, Metric.closedBall_subset_closedBall hT hv.2.1, hv.2.2⟩
  have hf : AnalyticAt ℂ (fun w : GenerationParam k × ℂ × E => Y w.1 w.2.1 w.2.2)
      ((fun u : GenerationParam 0 × ℂ × E => ((p, u.2) : GenerationParam k × ℂ × E)) v) :=
    h _ hmem
  have hg : AnalyticAt ℂ
      (fun u : GenerationParam 0 × ℂ × E => ((p, u.2) : GenerationParam k × ℂ × E)) v :=
    analyticAt_const.prod analyticAt_snd
  exact AnalyticAt.comp_of_eq hf hg rfl

/-- The regularity clause of the finite predicate from that of the analytic one. -/
theorem S_6_2_launch_finite_source_normalization_v1.fnc_storedRayAnalyticOn {k : ℕ} {base : Set (GenerationParam k)} {Tc : ℝ}
    {D : GenerationDomains} {Y : GenerationParam k → ℂ → StoredRayTuple ℂ}
    {p : GenerationParam k} (hp : p ∈ base) (hT : 0 ≤ Tc) (r d : ℝ) (s : StoredRayComponent)
    (h : StoredRayAnalyticOn base Tc D Y s) :
    StoredRayAnalyticOn (Set.univ : Set (GenerationParam 0)) 0 (fncShrink D r d)
      (fun _ => Y p) s := by
  cases s <;> (unfold StoredRayAnalyticOn at h ⊢; exact fnc_componentAnalyticOn h hp hT)

/-- The physical flow data of the Cartan witness at `p`. -/
def S_6_2_launch_finite_source_normalization_v1.fncFlow {k : ℕ} (W : CartanGenerationWitness k) (p : GenerationParam k) :
    FinitePhysicalRayFlow where
  ambientRadius := W.radius
  chartRadius := W.chartRadius
  velocityBound := W.velocityBound
  timeRadius := W.timeRadius
  frame := W.frame p
  geodesic := W.geodesic p
  parallelTractor := W.parallelTractor p

/-- With `L.metric = W.metric p` and the witness flow, the physical tuple of the finite predicate
is the witness tuple. -/
theorem S_6_2_launch_finite_source_normalization_v1.fnc_physicalRay {k : ℕ} {P : GenerationPresentation} {a : GenerationInput k}
    {W : CartanGenerationWitness k} (hW : IsCartanGenerationWitness P a W)
    {p : GenerationParam k} (hp : p ∈ a.base) {L : FiniteSourceMetricLift}
    (hL : L.metric = W.metric p) {ε : ℂ} (hε : ε ∈ Metric.closedBall (0 : ℂ) W.Tb) :
    generationPhysicalRay P (a.label p) L (fncFlow W p) ε = W.ray p ε := by
  obtain ⟨-, -, -, -, -, hfib⟩ := hW
  obtain ⟨-, -, -, -, -, -, hray, -⟩ := hfib p hp ε hε
  show generationRayTupleWithFrame P (ε * a.label p) (L.metric ε) (W.frame p ε)
    (W.geodesic p ε) (W.parallelTractor p ε) W.chartRadius W.timeRadius = W.ray p ε
  rw [hL]
  exact hray.symm




/-- The metric transport for the Cartan metric and the witness flow, from (b)(c). -/
theorem S_6_2_launch_finite_source_normalization_v1.fnc_metricTransport {k : ℕ} {P : GenerationPresentation} {a : GenerationInput k}
    {W : CartanGenerationWitness k} (hW : IsCartanGenerationWitness P a W)
    {p : GenerationParam k} (hp : p ∈ a.base) {N : ℕ} {r : ℝ} {L : FiniteSourceMetricLift}
    (hL : L.metric = W.metric p) (hbc : FNCRawDevelopment N r L) {D : GenerationDomains}
    (hD : D.pointRadius ≤ r) :
    IsLaunchFiniteMetricTransport N P (a.label p) D L (fncFlow W p) := by
  obtain ⟨hb, hc⟩ := hbc D.pointRadius hD
  refine ⟨?_, hb, hc⟩
  obtain ⟨hTb, -, -, -, -, hfib⟩ := hW
  filter_upwards [Metric.closedBall_mem_nhds (0 : ℂ) (zero_lt_one.trans hTb)] with ε hε
  obtain ⟨-, -, -, h4, h5, h6, -⟩ := hfib p hp ε hε
  rw [hL]
  exact ⟨h4, h5, h6⟩

/-- The finite normalization built from the analytic normalization `B` and the Cartan jets `J`,
with point radii `ρ` and direction radii `d`. -/
def S_6_2_launch_finite_source_normalization_v1.fncNormalization {k : ℕ} (B : AnalyticGenerationNormalization k) (J : CartanMetricJets k)
    (ρ d : ℕ → GenerationParam k → ℝ) : FiniteGenerationNormalization k where
  nearby := B.nearby
  domain N p := fncShrink B.D (ρ N p) (d N p)
  jointCore _ s := B.nearby ×ˢ B.D.core s
  X N p s x := jetTrunc N (fun ε => B.Y p ε s x)
  formalMetric := J

/-- **Existence of the finite normalization** (successor v010), with the Cartan metric as
representative. Hypotheses: the execution transcript `E`, the Cartan witness `W`, the analytic
normalization `B`, the Cartan jets `J`, and two interfaces: the fresh optics of `B` on smaller
point radii (`FNCFreshOpticsShrinkable`) and parts (b)(c) of the metric transport
(`FNCTransportBCSupply`). -/
theorem S_6_2_launch_finite_source_normalization_v1.fnc_launchFiniteSourceNormalization {k : ℕ} {P : GenerationPresentation}
    {a : GenerationInput k} {E : Sec5ExecutionTranscript k} {W : CartanGenerationWitness k}
    {B : AnalyticGenerationNormalization k} {J : CartanMetricJets k}
    (hE : HasSec5ExecutionTranscript P a E) (hW : IsCartanGenerationWitness P a W)
    (hB : IsLaunchAnalyticNormalization P a W B) (hJ : IsCartanMetricJets a W J)
    (hOpt : FNCFreshOpticsShrinkable P W B) (hBC : FNCTransportBCSupply a E W) :
    ∃ F : FiniteGenerationNormalization k, IsLaunchFiniteSourceNormalization P a E F := by
  have hBC' : ∀ N p, ∃ r : ℝ, 0 < r ∧ (p ∈ a.base → ∃ L : FiniteSourceMetricLift,
      L.toRawSourceOpticalLift = (E.readout N p).lift ∧ L.metric = W.metric p ∧
      FNCRawDevelopment N r L) := by
    intro N p
    by_cases hp : p ∈ a.base
    · obtain ⟨r, hr, hL⟩ := hBC N p hp
      exact ⟨r, hr, fun _ => hL⟩
    · exact ⟨1, one_pos, fun h => absurd h hp⟩
  choose r hr hL using hBC'
  have hTb : (0 : ℝ) < W.Tb := zero_lt_one.trans hW.1
  obtain ⟨hnear, hbuf, hTc1, -, hcore, hana, -, -, hamp⟩ := hB
  have hTc : (0 : ℝ) < B.Tc := zero_lt_one.trans hTc1
  obtain ⟨_m, -, hmargin⟩ := hbuf.2.2.2.2.2.2.2.2
  refine ⟨fncNormalization B J (fun N p => min (E.readout N p).pointRadius (r N p))
    (fun N p => (E.readout N p).directionRadius), hnear, ?_, ?_⟩
  · intro _ s
    exact ⟨hnear.1.prod (hmargin s).2.1, Set.prod_mono subset_rfl (hcore s), fun _ hz => hz⟩
  · intro N p hp
    have hpbase : p ∈ a.base := hnear.2.2 hp
    have hR : IsSourceStageReadout (E.stage N p) (E.readout N p) := (hE.2 p hpbase N).1.1
    obtain ⟨L, hLraw, hLmet, hLbc⟩ := hL N p hpbase
    have hpos : 0 < min B.D.pointRadius (min (E.readout N p).pointRadius (r N p)) :=
      lt_min hbuf.1 (lt_min hR.1 (hr N p))
    have hler : min B.D.pointRadius (min (E.readout N p).pointRadius (r N p)) ≤ r N p :=
      (min_le_right _ _).trans (min_le_right _ _)
    refine ⟨fnc_commonSkyBuffer_shrink hbuf (lt_min hR.1 (hr N p)) hR.2.1, (hJ N p hpbase).1,
      L, fncFlow W p, B.ray p, B.Y p, ?_⟩
    intro physical
    refine ⟨hLraw, (min_le_right _ _).trans (min_le_left _ _), min_le_right _ _,
      fnc_metricTransport hW hpbase hLmet hLbc hler, ?_, fun s => ?_, ?_, ?_,
      fun s x _ => rfl⟩
    · exact fnc_central_shrink (hamp p hp 0 (Metric.mem_closedBall_self hTc.le)).2.2.2.2.2.2.1
    · exact fnc_storedRayAnalyticOn hp hTc.le _ _ s (hana s)
    · filter_upwards [Metric.closedBall_mem_nhds (0 : ℂ) hTc,
        Metric.closedBall_mem_nhds (0 : ℂ) hTb] with ε hε hεb
      obtain ⟨-, h2, h3, h4, h5, -, h7, -, -, -, -, h12, h13, h14, h15⟩ := hamp p hp ε hε
      have hphys : physical ε = W.ray p ε := fnc_physicalRay hW hpbase hLmet hεb
      rw [hphys, hLmet]
      exact ⟨fnc_moser_shrink h2, fnc_chart_shrink h3, fnc_aux_shrink h4, fnc_geometry_shrink h5,
        hOpt p hp ε hε (fncShrink B.D (min (E.readout N p).pointRadius (r N p))
          (E.readout N p).directionRadius) rfl hpos (min_le_left _ _), fnc_central_shrink h7,
        fnc_pushed_shrink h14, fnc_conjugate_shrink h15, h12, fnc_hitTime_shrink h13⟩
    · intro i j d
      obtain ⟨H, hH, hc⟩ := (hJ N p hpbase).2
      exact ⟨H, by rw [hLmet]; exact hH, hc i j d⟩


end FNCCartanAssembly

/-- Existence of the finite normalization with the Cartan metric as representative (`fnc_launchFiniteSourceNormalization`). -/
theorem S_6_2_launch_finite_source_normalization_v1
 :
    T_6_2_launch_finite_source_normalization :=
  S_6_2_launch_finite_source_normalization_v1.fnc_launchFiniteSourceNormalization 

end ProjectiveTwistorEinsteinGerms.Cards
