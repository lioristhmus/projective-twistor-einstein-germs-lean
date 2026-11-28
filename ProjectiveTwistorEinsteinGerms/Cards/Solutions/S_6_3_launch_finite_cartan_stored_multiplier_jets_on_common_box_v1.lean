module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_launch_finite_cartan_stored_multiplier_jets_on_common_box
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_hit_base_analytic_at
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_stored_moser_multiplier_jets_of_metric_frame_and_forward
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_trunc_ring_hom
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_trunc_inv
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_trunc_residue
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_multivariate_comp_vec
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_amp_coeff_spatial_deriv
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_coeff_trunc_formula
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_jet_coeff_basic
public import ProjectiveTwistorEinsteinGerms.Analysis.ActualNormalMetricFirstJet
public import ProjectiveTwistorEinsteinGerms.Analysis.ActualRadialNormalBridge
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM
public import ProjectiveTwistorEinsteinGerms.Analysis.AnalyticMatrixInverse
public import ProjectiveTwistorEinsteinGerms.Curvature.MultiParameterNativeJets
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Filter Metric

open scoped Topology

private theorem compactCenter_in_chart {D : GenerationDomains} (buffer : HasCommonSkyBuffer D)
    (i : K5Chart) (z : P9Pt) (hz : CompactModelSky z) :
    z ∈ D.chart i ∧ ModelSkyIn D z := by
  obtain ⟨δ,hδ,tube⟩ := buffer.2.2.2.2.1
  obtain ⟨⟨hz0,hz1,hz3⟩,hz2,hz4⟩ := hz
  exact ⟨tube i ⟨by simpa only [hz0,norm_zero] using hδ,by simpa only [hz1,norm_zero] using hδ,
    by simpa only [hz3,norm_zero] using hδ,hz2.trans_lt buffer.2.1,hz4.trans_lt buffer.2.1⟩,
    ⟨⟨hz0,hz1,hz3⟩,hz2.trans_lt buffer.2.1,hz4.trans_lt buffer.2.1⟩⟩

private theorem storedMarkedForwardValue {D : GenerationDomains} {Y : StoredRayTuple ℂ}
    {S : RayTuple K5Chart} (geometry : IsStoredRayGeometry D Y S)
    (central : IsActualCentralStorage D Y S)
    (i : K5Chart) (z : P9Pt) (hz : z ∈ D.chart i) (model : ModelSkyIn D z) :
    storedMoser Y i false z = generationFlatToPhysical z := by
  rcases S with ⟨U,O,φ,α,c,Q,X,A,g,H,B⟩
  exact (central.2.2.2.2.2.1 i z (geometry.1 ▸ hz) model).1

private theorem storedForwardAnalyticAt_of_parent
    {k : ℕ} {base : Set (GenerationParam k)} {Tc : ℝ} {D : GenerationDomains}
    {Y : GenerationParam k → ℂ → StoredRayTuple ℂ}
    (regularity : ∀ s, StoredRayAnalyticOn base Tc D Y s)
    (p : GenerationParam k) (hp : p ∈ base) (hTc : 0 ≤ Tc)
    (i : K5Chart) (w : P9Pt) (parent : ∀ j, w ∈ D.parent (.moser i false j)) :
    AnalyticAt ℂ (fun q : ℂ × P9Pt => storedMoser (Y p q.1) i false q.2) (0,w) := by
  apply AnalyticAt.pi
  intro j
  have h := (regularity (.moser i false j)) (p,0,w)
    ⟨hp,mem_closedBall_self hTc,parent j⟩
  have ins : AnalyticAt ℂ (fun q : ℂ × P9Pt => (p,q)) (0,w) :=
    analyticAt_const.prod analyticAt_id
  exact h.comp (f := fun q : ℂ × P9Pt => (p,q)) (x := ((0:ℂ),w)) ins

private theorem flatHitBase_at_markedCenter (c : Bool × Bool) {z : P9Pt} (hz : z ∈ k5Sky) :
    hitBase c (generationFlatToPhysical z) = 0 := by
  obtain ⟨hz0,hz1,hz3⟩ := hz
  funext b
  unfold hitBase
  split_ifs <;> simp [generationFlatToPhysical,hz0,hz1,hz3]

private theorem flatHitChart_at_markedCenter (c : Bool × Bool) {r : ℝ} (hr : 0 < r)
    {z : P9Pt} (hz : CompactModelSky z) :
    generationFlatToPhysical z ∈ canonChart r c := by
  refine ⟨by simpa only [flatHitBase_at_markedCenter c hz.1,norm_zero] using hr,?_,?_⟩
  · simpa [generationFlatToPhysical] using hz.2.1.trans_lt (by norm_num : (1:ℝ) < 2)
  · simpa [generationFlatToPhysical] using hz.2.2.trans_lt (by norm_num : (1:ℝ) < 2)

private theorem physicalHitChart_isOpen (hitBase_analyticAt : T_6_3_hit_base_analytic_at) (r : ℝ) (c : Bool × Bool) : IsOpen (canonChart r c) := by
  have hBase : Continuous (hitBase c) :=
    continuous_iff_continuousAt.mpr (fun w => (hitBase_analyticAt c w).continuousAt)
  unfold canonChart
  exact (isOpen_lt hBase.norm continuous_const).inter
    ((isOpen_lt (continuous_apply 3).norm continuous_const).inter
      (isOpen_lt (continuous_apply 4).norm continuous_const))

set_option maxHeartbeats 1200000 in
/-- Successor copy (block TC) of `finiteCartanStoredMultiplierJets_on_commonBox`
(moser-field/stage-moser-multiplier-v002): only the normalization predicates are
replaced; the proof text is unchanged.
The already stored finite components have the same forward and inverse
Moser multiplier jets as the Cartan normalization. The common metric/frame
box belongs to the very finite lift and chart flow used in this prescription.
The stored forward map is read on its own buffered parent on both sides. -/
private theorem launchFiniteCartanStoredMultiplierJets_on_commonBox (hitBase_analyticAt : T_6_3_hit_base_analytic_at) (storedMoserMultiplierJets_of_metric_frame_and_forward : T_6_jet_trunc_ring_hom → T_6_jet_trunc_inv → T_6_jet_trunc_residue → T_6_jet_multivariate_comp_vec → T_6_amp_coeff_spatial_deriv → T_6_jet_coeff_trunc_formula → T_5_jet_coeff_basic → T_6_3_stored_moser_multiplier_jets_of_metric_frame_and_forward)
    (ringJet : T_6_jet_trunc_ring_hom) (invJet : T_6_jet_trunc_inv)
    (residueJet : T_6_jet_trunc_residue) (comp : T_6_jet_multivariate_comp_vec)
    (commute : T_6_amp_coeff_spatial_deriv) (reads : T_6_jet_coeff_trunc_formula)
    (basic : T_5_jet_coeff_basic)
    {k N : ℕ} {P : GenerationPresentation} {a : GenerationInput k}
    {W : CartanGenerationWitness k}
    (p : GenerationParam k) (hp : p ∈ a.base) (hW : IsCartanGenerationWitness P a W)
    (B : AnalyticGenerationNormalization k) (hB : IsLaunchAnalyticNormalization P a W B)
    (nearby : p ∈ B.nearby)
    (D : GenerationDomains) (L : FiniteSourceMetricLift) (A : FinitePhysicalRayFlow)
    (normalized : ℂ → RayTuple K5Chart) (Y : ℂ → StoredRayTuple ℂ)
    (dom : HasCommonSkyBuffer D)
    (transport : IsLaunchFiniteMetricTransport N P (a.label p) D L A)
    (center : IsActualCentralStorage D (Y 0) (normalized 0))
    (regularity : ∀ s, StoredRayAnalyticOn (Set.univ : Set (GenerationParam 0)) 0 D (fun _ => Y) s)
    (stored : ∀ᶠ ε in 𝓝 (0 : ℂ),
      IsPrescribedMoser P (generationRayForms (generationPhysicalRay P (a.label p) L A ε)) D (Y ε) ∧
      IsLaunchChartNormalization P D (Y ε) (generationPhysicalRay P (a.label p) L A ε) (normalized ε) ∧
      IsPrescribedAuxiliaryMetric D (Y ε) (L.metric ε) ∧
      IsStoredRayGeometry D (Y ε) (normalized ε) ∧
      IsLaunchFreshStoredOptics P D (Y ε) (normalized ε) (L.metric ε) ∧
      IsActualCentralStorage D (Y ε) (normalized ε) ∧
      IsPushedForwardSkies D (Y ε) (generationPhysicalRay P (a.label p) L A ε) (normalized ε))
    (X : StoredRayTuple (JetAlgebra N))
    (read : ∀ s x, x ∈ D.core s → X s x = jetTrunc N (fun ε => Y ε s x))
    (sameForward : ∀ (i : K5Chart) (j : Fin 5) (z : P9Pt), CompactModelSky z →
      X (.moser i false j) =ᶠ[𝓝 z] fun x => jetTrunc N (fun ε => B.Y p ε (.moser i false j) x))
    (r : ℝ) (hr : 0 < r)
    (entryAnalytic : ∀ a b,
      let U := ball (0 : ℂ) r ×ˢ ball (0 : Point) r
      AnalyticOnNhd ℂ (fun t : ℂ × Point => L.metric t.1 t.2 a b) U ∧
      AnalyticOnNhd ℂ (fun t : ℂ × Point => W.metric p t.1 t.2 a b) U ∧
      AnalyticOnNhd ℂ (fun t : ℂ × Point => A.frame t.1 t.2 a b) U ∧
      AnalyticOnNhd ℂ (fun t : ℂ × Point => W.frame p t.1 t.2 a b) U)
    (entryJets : ∀ x ∈ ball (0 : Point) r, ∀ a b,
      jetTrunc N (fun ε => L.metric ε x a b) = jetTrunc N (fun ε => W.metric p ε x a b) ∧
      jetTrunc N (fun ε => A.frame ε x a b) = jetTrunc N (fun ε => W.frame p ε x a b)) :
    ∀ (i : K5Chart) (inv : Bool) (z : P9Pt), CompactModelSky z →
      X (.moserMultiplier i inv) =ᶠ[𝓝 z] fun x => jetTrunc N (fun ε => B.Y p ε (.moserMultiplier i inv) x) := by
  have hCartan := hB
  obtain ⟨_,bufB,hTc,hTb,_,regB,_,_,cartan⟩ := hCartan
  have boundsD := dom
  have boundsB := bufB
  obtain ⟨_,_,_,openD,_,fwD,mD,_,⟨_,_,parentD⟩⟩ := boundsD
  obtain ⟨_,_,_,openB,_,fwB,_,_,⟨_,_,parentB⟩⟩ := boundsB
  have hAmp : closedBall (0 : ℂ) B.Tc ∈ 𝓝 0 := closedBall_mem_nhds _ (zero_lt_one.trans hTc)
  have finitePrescribed : ∀ᶠ ε in 𝓝 (0 : ℂ),
      IsPrescribedMoser P (hilbertForm (L.metric ε) (A.frame ε) P.physicalChart) D (Y ε) :=
    stored.mono fun _ h => h.1
  have CartanPrescribed : ∀ᶠ ε in 𝓝 (0 : ℂ),
      IsPrescribedMoser P (hilbertForm (W.metric p ε) (W.frame p ε) P.physicalChart) B.D (B.Y p ε) := by
    filter_upwards [hAmp] with ε hε
    have laws := (cartan p nearby ε hε).2.1
    have wray := (hW.2.2.2.2.2 p hp ε (closedBall_subset_closedBall hTb.le hε)).2.2.2.2.2.2.1
    rw [wray] at laws
    exact laws
  have rFinite : 0 < A.chartRadius := (transport.1.self_of_nhds).1.1
  have zeroInCartanDisk : (0 : ℂ) ∈ closedBall 0 W.Tb :=
    mem_closedBall_self (zero_lt_one.trans hW.1).le
  have rCartan : 0 < W.chartRadius :=
    (hW.2.2.2.2.2 p hp 0 zeroInCartanDisk).2.2.2.1.1
  let t := min r (min A.chartRadius W.chartRadius)
  have ht : 0 < t := lt_min hr (lt_min rFinite rCartan)
  intro i inv z hz
  let MF := fun q : ℂ × P9Pt => storedMoser (Y q.1) i false q.2
  let MB := fun q : ℂ × P9Pt => storedMoser (B.Y p q.1) i false q.2
  have ⟨zD,modelD⟩ := compactCenter_in_chart dom i z hz
  have ⟨zB,_⟩ := compactCenter_in_chart bufB i z hz
  have h0 : MF (0,z) = generationFlatToPhysical z :=
    storedMarkedForwardValue stored.self_of_nhds.2.2.2.1 center i z zD modelD
  have aF (w : P9Pt) (hw : w ∈ D.chart i) : AnalyticAt ℂ MF (0,w) :=
    storedForwardAnalyticAt_of_parent regularity 0 (Set.mem_univ _) le_rfl i w
      (fun j => (parentD (.moser i false j)).2.2.1 (fwD i j hw))
  have aB (w : P9Pt) (hw : w ∈ B.D.chart i) : AnalyticAt ℂ MB (0,w) :=
    storedForwardAnalyticAt_of_parent regB p nearby (zero_lt_one.trans hTc).le i w
      (fun j => (parentB (.moser i false j)).2.2.1 (fwB i j hw))
  let phys := canonChart t (P.physicalChart i)
  have hPhysZ : MF (0,z) ∈ phys := h0.symm ▸ flatHitChart_at_markedCenter (P.physicalChart i) ht hz
  have acenter : AnalyticAt ℂ (fun w : P9Pt => MF (0,w)) z :=
    (aF z zD).comp (f := fun w : P9Pt => ((0 : ℂ),w)) (x := z)
      (analyticAt_const.prod analyticAt_id)
  have hSmall : ∀ᶠ w in 𝓝 z, MF (0,w) ∈ phys :=
    acenter.continuousAt (((physicalHitChart_isOpen hitBase_analyticAt) t (P.physicalChart i)).mem_nhds hPhysZ)
  have eqForward : ∀ᶠ w in 𝓝 z,
      jetTruncVec N (fun ε => MF (ε,w)) = jetTruncVec N (fun ε => MB (ε,w)) := by
    have eqs : ∀ᶠ w in 𝓝 z, ∀ j,
        X (.moser i false j) w = jetTrunc N (fun ε => B.Y p ε (.moser i false j) w) :=
      eventually_all.mpr fun j => sameForward i j z hz
    have nearD : ∀ᶠ w in 𝓝 z, w ∈ D.chart i := (openD i).mem_nhds zD
    filter_upwards [nearD,eqs] with w hw h
    funext j
    exact (read (.moser i false j) w (fwD i j hw)).symm.trans (h j)
  have nearD : ∀ᶠ w in 𝓝 z, w ∈ D.chart i := (openD i).mem_nhds zD
  have nearB : ∀ᶠ w in 𝓝 z, w ∈ B.D.chart i := (openB i).mem_nhds zB
  filter_upwards [nearD,nearB,hSmall,eqForward.eventually_nhds] with w hwD hwB wHit eq
  let x := hitBase (P.physicalChart i) (MF (0,w))
  have xNear : x ∈ ball (0 : Point) r := mem_ball_zero_iff.mpr
    ((show ‖x‖ < t from wHit.1).trans_le (min_le_left _ _))
  have inBox : ((0 : ℂ),x) ∈ ball (0 : ℂ) r ×ˢ ball (0 : Point) r := ⟨mem_ball_self hr,xNear⟩
  have hEntries (a b : Index) :
      AnalyticAt ℂ (fun u : ℂ × Point => L.metric u.1 u.2 a b) (0,x) ∧
      AnalyticAt ℂ (fun u : ℂ × Point => W.metric p u.1 u.2 a b) (0,x) ∧
      AnalyticAt ℂ (fun u : ℂ × Point => A.frame u.1 u.2 a b) (0,x) ∧
      AnalyticAt ℂ (fun u : ℂ × Point => W.frame p u.1 u.2 a b) (0,x) := by
    have hh := entryAnalytic a b
    exact ⟨hh.1 _ inBox,hh.2.1 _ inBox,hh.2.2.1 _ inBox,hh.2.2.2 _ inBox⟩
  have nearX : ∀ᶠ y in 𝓝 x, y ∈ ball (0 : Point) r := Metric.isOpen_ball.mem_nhds xNear
  have nearJet := nearX.mono fun y hy => entryJets y hy
  have compare := storedMoserMultiplierJets_of_metric_frame_and_forward ringJet invJet residueJet
    comp commute reads basic N P i L.metric (W.metric p) A.frame (W.frame p)
    D B.D Y (B.Y p) w hwD hwB finitePrescribed CartanPrescribed
    (aF w hwD) (aB w hwB) eq hEntries nearJet inv
  exact (read (.moserMultiplier i inv) w (mD i inv hwD)).trans compare

/-- The card `T_6_3_launch_finite_cartan_stored_multiplier_jets_on_common_box`. -/
theorem S_6_3_launch_finite_cartan_stored_multiplier_jets_on_common_box_v1
    (h1 : T_6_3_hit_base_analytic_at)
    (h2 : T_6_3_stored_moser_multiplier_jets_of_metric_frame_and_forward)
    (h3 : T_6_jet_trunc_ring_hom)
    (h4 : T_6_jet_trunc_inv)
    (h5 : T_6_jet_trunc_residue)
    (h6 : T_6_jet_multivariate_comp_vec)
    (h7 : T_6_amp_coeff_spatial_deriv)
    (h8 : T_6_jet_coeff_trunc_formula)
    (h9 : T_5_jet_coeff_basic) :
    T_6_3_launch_finite_cartan_stored_multiplier_jets_on_common_box := by
  unfold T_6_3_launch_finite_cartan_stored_multiplier_jets_on_common_box
  intro k N P a W p hp hW B hB nearby D L A normalized Y dom transport center regularity stored X read sameForward r hr entryAnalytic entryJets
  exact @launchFiniteCartanStoredMultiplierJets_on_commonBox h1 (fun _ _ _ _ _ _ _ => h2) h3 h4 h5 h6 h7 h8 h9 k N P a W p hp hW B hB nearby D L A normalized Y dom transport center regularity stored X read sameForward r hr entryAnalytic entryJets

end ProjectiveTwistorEinsteinGerms.Cards
