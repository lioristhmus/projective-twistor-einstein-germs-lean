module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_isometry_via
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_1_normal_frames
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_generation_interfaces_v2
public import ProjectiveTwistorEinsteinGerms.Analysis.OriginalAnalyticFormalRealization
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_7_1_selected_normal_frame_germ_v4
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_1_family_exponential_joint
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_1_family_radial_frame
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_8_2_curved_alpha_submersion_core_v1

public import ProjectiveTwistorEinsteinGerms.Analysis.ActualRadialNormalBridge
public import ProjectiveTwistorEinsteinGerms.Analysis.ActualNormalMapRigidity
public import ProjectiveTwistorEinsteinGerms.Analysis.ActualNormalMetricFirstJet
public import ProjectiveTwistorEinsteinGerms.Analysis.AnalyticMatrixInverse
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Metric Filter Set
open scoped Topology BigOperators Matrix


open ActualNonlinearMetricPullback ActualMetricCovariantSlotCommutator
open ActualFullRiemannJets ActualPointMarkedScalarProjection
set_option maxHeartbeats 1200000
set_option maxRecDepth 2300
set_option backward.isDefEq.respectTransparency false
open ActualIsometryGeodesicLaw

private theorem nfMarkedTaylor (g : MetricField)
    (hg : ∀ i j, AnalyticAt ℂ (fun x => g x i j) 0)
    (hs : ∀ᶠ x in 𝓝 (0 : Point), ∀ i j, g x i j = g x j i)
    (h0 : g 0 = FixedTangent.metric) :
    FormalNormalMetric.IsMarkedMetric (ActualMarkedMetricTaylor.matrixTaylor g hg) := by
  refine ⟨ActualMarkedMetricTaylor.matrixTaylor_symmetric g hg hs, ?_⟩
  rw [ActualMarkedMetricTaylor.matrixTaylor_value, h0]
  rfl
private abbrev NFPoint (k : ℕ) := GenerationParam k × MPt

private theorem nfrefl_id :
    (LinearEquiv.refl ℂ Point).toContinuousLinearEquiv.toContinuousLinearMap =
      ContinuousLinearMap.id ℂ Point := by
  apply ContinuousLinearMap.ext
  intro v
  change ((LinearEquiv.refl ℂ Point).toContinuousLinearEquiv : Point → Point) v = v
  rw [LinearEquiv.coe_toContinuousLinearEquiv']
  rfl

/-- A chart fixing the mark with identity derivative pulls a marked metric back to `η`. -/
private theorem nfmark (χ : Point → Point) (g : MetricField)
    (hχ0 : χ 0 = 0) (hD : HasFDerivAt χ (ContinuousLinearMap.id ℂ Point) 0)
    (hg : g 0 = metric) : pullback χ g 0 = metric := by
  have hGram : (ActualMarkedMetricTaylor.frameMatrix (LinearEquiv.refl ℂ Point)).transpose *
      g 0 * ActualMarkedMetricTaylor.frameMatrix (LinearEquiv.refl ℂ Point) = metric := by
    rw [OriginalHorizontalNormalCoordinates.identity_frameMatrix, Matrix.transpose_one,
      Matrix.one_mul, Matrix.mul_one, hg]
  have hD' : HasFDerivAt χ
      (LinearEquiv.refl ℂ Point).toContinuousLinearEquiv.toContinuousLinearMap 0 := by
    rw [nfrefl_id]
    exact hD
  exact ActualNonlinearMetricPullback.pullback_origin χ g 0 (LinearEquiv.refl ℂ Point) hχ0 hD'
    hGram


private theorem nfrom (h₁ : T_4_1_family_exponential_joint)
    (h₂ : T_4_1_family_radial_frame) :

  ∀ ρ₀ K : ℝ, 0 < ρ₀ → ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ ρ₀ ∧
    ∀ (Q : Type) [NormedAddCommGroup Q] [NormedSpace ℂ Q] [CompleteSpace Q]
      (U : Set Q) (g : Q × Point → Matrix Index Index ℂ),
      IsOpen U →
      (∀ a b, AnalyticOnNhd ℂ (fun p => g p a b) (U ×ˢ Metric.ball (0 : Point) ρ₀)) →
      (∀ p ∈ U ×ˢ Metric.ball (0 : Point) ρ₀,
        (∀ a b, g p a b = g p b a) ∧ (g p).det ≠ 0 ∧
        ∀ a b, ‖g p a b‖ ≤ K ∧ ‖(g p)⁻¹ a b‖ ≤ K) →
      ∃ (χ : Q × Point → Point) (F : Q × Point → Matrix Index Index ℂ),
        AnalyticOnNhd ℂ χ (U ×ˢ Metric.ball (0 : Point) ρ) ∧
        (∀ i j, AnalyticOnNhd ℂ
          (fun p => ActualNonlinearMetricPullback.pullback (fun z => χ (p.1, z))
            (fun z => g (p.1, z)) p.2 i j) (U ×ˢ Metric.ball (0 : Point) ρ)) ∧
        (∀ i k, AnalyticOnNhd ℂ (fun p => F p i k) (U ×ˢ Metric.ball (0 : Point) ρ)) ∧
        ∀ q ∈ U,
          χ (q, 0) = 0 ∧
          HasFDerivAt (fun z => χ (q, z)) (ContinuousLinearMap.id ℂ Point) 0 ∧
          (∀ x ∈ Metric.ball (0 : Point) ρ,
            AnalyticAt ℂ (fun z => χ (q, z)) x ∧
            χ (q, x) ∈ Metric.ball (0 : Point) ρ₀ ∧
            (ActualNonlinearMetricPullback.pullback (fun z => χ (q, z))
              (fun z => g (q, z)) x).det ≠ 0 ∧
            ∀ m : Index, (∑ a : Index, ∑ b : Index,
              connection
                (ActualNonlinearMetricPullback.pullback (fun z => χ (q, z)) (fun z => g (q, z)))
                (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse
                  (ActualNonlinearMetricPullback.pullback (fun z => χ (q, z))
                    (fun z => g (q, z)))) x a b m * x a * x b) = 0) ∧
          (g (q, 0) = metric →
            IsRadialFrameOn
              (ActualNonlinearMetricPullback.pullback (fun z => χ (q, z)) (fun z => g (q, z)))
              ρ (fun x => F (q, x))) := by
  intro ρ₀ K hρ₀
  have hE := h₁
  unfold T_4_1_family_exponential_joint at hE
  have hR := h₂
  unfold T_4_1_family_radial_frame at hR
  obtain ⟨ρ₁, K₁, hρ₁, hρ₁₀, hexp⟩ := hE ρ₀ K hρ₀
  obtain ⟨ρ', hρ', hρ'₁, hfr⟩ := hR ρ₁ K₁ hρ₁
  refine ⟨ρ', hρ', hρ'₁.trans hρ₁₀, ?_⟩
  intro Q _ _ _ U g hU hA hB
  obtain ⟨χ, hχ, hPA, hpt⟩ := hexp Q U g hU hA hB
  have hhB : ∀ p ∈ U ×ˢ Metric.ball (0 : Point) ρ₁,
      (∀ a b, pullback (fun z => χ (p.1, z)) (fun z => g (p.1, z)) p.2 a b =
        pullback (fun z => χ (p.1, z)) (fun z => g (p.1, z)) p.2 b a) ∧
      (pullback (fun z => χ (p.1, z)) (fun z => g (p.1, z)) p.2).det ≠ 0 ∧
      ∀ a b, ‖pullback (fun z => χ (p.1, z)) (fun z => g (p.1, z)) p.2 a b‖ ≤ K₁ ∧
        ‖(pullback (fun z => χ (p.1, z)) (fun z => g (p.1, z)) p.2)⁻¹ a b‖ ≤ K₁ := by
    intro p hp
    obtain ⟨_, hmem, hdet, hbd, _⟩ := (hpt p.1 hp.1).2.2 p.2 hp.2
    exact ⟨ActualNonlinearMetricPullback.pullback_symmetric_at (fun z => χ (p.1, z))
      (fun z => g (p.1, z)) p.2 (hB (p.1, χ (p.1, p.2)) ⟨hp.1, hmem⟩).1, hdet, hbd⟩
  obtain ⟨F, hFA, hFr⟩ := hfr Q U
    (fun p => pullback (fun z => χ (p.1, z)) (fun z => g (p.1, z)) p.2) hU hPA hhB
  refine ⟨χ, F, hχ.mono (Set.prod_mono subset_rfl (Metric.ball_subset_ball hρ'₁)), fun i j => (hPA i j).mono
    (Set.prod_mono subset_rfl (Metric.ball_subset_ball hρ'₁)), hFA, ?_⟩
  intro q hq
  obtain ⟨h0, hD, hx⟩ := hpt q hq
  refine ⟨h0, hD, fun x hx' => ?_, fun hmark => hFr q hq
    (nfmark (fun z => χ (q, z)) (fun z => g (q, z)) h0 hD
      hmark)⟩
  obtain ⟨ha, hm, hd, _, hr⟩ := hx x (Metric.ball_subset_ball hρ'₁ hx')
  exact ⟨ha, hm, hd, hr⟩

private theorem ojApply {X E F : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F]
    {x : X} {L : X → (E →L[ℂ] F)} {u : X → E}
    (hl : AnalyticAt ℂ L x) (hu : AnalyticAt ℂ u x) :
    AnalyticAt ℂ (fun t => L t (u t)) x :=
  ((ContinuousLinearMap.id ℂ (E →L[ℂ] F)).analyticAt_bilinear (L x,u x)).comp
    (f := fun t => (L t, u t)) (hl.prod hu)

variable {k : ℕ}

private theorem inverse (p : GenerationParam k) (g : NFPoint k → MPt)
    (ha : AnalyticAt ℂ g (p,0))
    (h : ∀ᶠ q in 𝓝 p, g (q,0) = 0 ∧
      HasFDerivAt (fun x => g (q,x)) (ContinuousLinearMap.id ℂ MPt) 0) :
    ∃ r : NFPoint k → MPt, AnalyticAt ℂ r (p,0) ∧
      ∀ᶠ q in 𝓝 p, r (q,0) = 0 ∧ AnalyticAt ℂ (fun x => r (q,x)) 0 ∧
        (fun x => g (q,r (q,x))) =ᶠ[𝓝 (0 : MPt)] (fun x => x) := by
  let o : NFPoint k := (p,0)
  let D := fderiv ℂ g o
  have hori : HasFDerivAt (fun q => g (q,0)) (0 : GenerationParam k →L[ℂ] MPt) p :=
    (hasFDerivAt_const (𝕜 := ℂ) (0 : MPt) p).congr_of_eventuallyEq (h.mono fun _ hh => hh.1)
  have e : D = ContinuousLinearMap.snd ℂ (GenerationParam k) MPt := by
    have hL := (ha.differentiableAt.hasFDerivAt.comp p
      (f := fun q : GenerationParam k => (q,(0 : MPt))) (hasFDerivAt_prodMk_left p 0)).unique hori
    have hR := (ha.differentiableAt.hasFDerivAt.comp 0
      (f := fun x : MPt => (p,x)) (hasFDerivAt_prodMk_right p 0)).unique h.self_of_nhds.2
    apply ContinuousLinearMap.ext
    rintro ⟨a,b⟩
    have e1 : D (a,0) = 0 :=
      congrArg (fun H : GenerationParam k →L[ℂ] MPt => H a) hL
    have e2 : D (0,b) = b := congrArg (fun H : MPt →L[ℂ] MPt => H b) hR
    change D (a,b) = b
    calc
      D (a,b) = D ((a,0) + (0,b)) := by simp
      _ = b := by rw [map_add,e1,e2,zero_add]
  let A (t : NFPoint k) := (t.1,g t)
  have aa : AnalyticAt ℂ A o := analyticAt_fst.prod ha
  let E := ContinuousLinearEquiv.refl ℂ (NFPoint k)
  have hd : HasFDerivAt A E.toContinuousLinearMap o := by
    have et : E.toContinuousLinearMap = (ContinuousLinearMap.fst ℂ (GenerationParam k) MPt).prod D :=
      by rw [e]; exact ContinuousLinearMap.ext fun _ => rfl
    rw [et]
    exact hasFDerivAt_fst.prodMk ha.differentiableAt.hasFDerivAt
  have sd : HasStrictFDerivAt A E.toContinuousLinearMap o :=
    hd.fderiv ▸ aa.hasStrictFDerivAt
  let u := sd.toOpenPartialHomeomorph A
  have h0 : o ∈ u.source := sd.mem_toOpenPartialHomeomorph_source
  have hg : AnalyticAt ℂ u.symm (A o) := u.analyticAt_symm' h0 aa hd.fderiv
  have hzero : A o = o := Prod.ext rfl h.self_of_nhds.1
  have ht : o ∈ u.target := hzero ▸ (show A o ∈ u.target from u.map_source h0)
  rw [hzero] at hg
  let r (t : NFPoint k) := (u.symm t).2
  have hr : AnalyticAt ℂ r o := analyticAt_snd.comp hg
  refine ⟨r,hr,?_⟩
  have co : Tendsto (fun q => (q,(0 : MPt))) (𝓝 p) (𝓝 o) :=
    continuousAt_id.prodMk continuousAt_const
  filter_upwards [h,co.eventually (u.open_source.mem_nhds h0),
    co.eventually (u.open_target.mem_nhds ht),co.eventually hr.eventually_analyticAt] with q hq hs ht' hqa
  have fq : u (q,0) = (q,0) := Prod.ext rfl hq.1
  have rq := u.left_inv hs
  rw [fq] at rq
  refine ⟨congrArg Prod.snd rq,hqa.comp_of_eq (analyticAt_const.prod analyticAt_id) rfl,?_⟩
  have c : Tendsto (fun x => (q,x)) (𝓝 (0 : MPt)) (𝓝 (q,0)) :=
    continuousAt_const.prodMk continuousAt_id
  filter_upwards [c.eventually (u.open_target.mem_nhds ht')] with x hx
  have ur : A (u.symm (q,x)) = (q,x) := u.right_inv hx
  have e : (u.symm (q,x)).1 = q := congrArg Prod.fst ur
  have w : (q,r (q,x)) = u.symm (q,x) := Prod.ext e.symm rfl
  rw [w]
  exact congrArg Prod.snd ur

private theorem box (p : GenerationParam k) (g : GenerationParam k → MetricField)
    (ha : ∀ i j, AnalyticAt ℂ (fun t : NFPoint k => g t.1 t.2 i j) (p,0))
    (hb : ∀ᶠ t : NFPoint k in 𝓝 (p,0), (g t.1 t.2).det ≠ 0 ∧
      (∀ i j, g t.1 t.2 i j = g t.1 t.2 j i)) :
    ∃ r M : ℝ, 0 < r ∧
      (∀ i j, AnalyticOnNhd ℂ (fun y : NFPoint k => g y.1 y.2 i j)
        (ball p r ×ˢ ball (0 : MPt) r)) ∧
      ∀ y ∈ ball p r ×ˢ ball (0 : MPt) r,
        (∀ i j, g y.1 y.2 i j = g y.1 y.2 j i) ∧ (g y.1 y.2).det ≠ 0 ∧
        ∀ i j, ‖g y.1 y.2 i j‖ ≤ M ∧ ‖(g y.1 y.2)⁻¹ i j‖ ≤ M := by
  let v (i : FixedTangent.Index × FixedTangent.Index) :=
    max ‖g p 0 i.1 i.2‖ ‖(g p 0)⁻¹ i.1 i.2‖ + 1
  obtain ⟨M,hM⟩ := (Set.finite_range v).bddAbove
  have hh : ∀ᶠ t : NFPoint k in 𝓝 (p,0), ∀ i j, AnalyticAt ℂ
      (fun y : NFPoint k => g y.1 y.2 i j) t ∧
        ‖g t.1 t.2 i j‖ ≤ M ∧ ‖(g t.1 t.2)⁻¹ i j‖ ≤ M := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    have hm : max ‖g p 0 i j‖ ‖(g p 0)⁻¹ i j‖ < M :=
      lt_of_lt_of_le (lt_add_one _) (hM (mem_range_self (f := v) (i,j)))
    have hg : AnalyticAt ℂ (fun y : NFPoint k => (g y.1 y.2)⁻¹ i j) (p,0) :=
      AnalyticMatrixInverse.analyticAt_inverse_component (fun t : NFPoint k => g t.1 t.2) ha hb.self_of_nhds.1 i j
    filter_upwards [(ha i j).eventually_analyticAt,
      (ha i j).continuousAt.norm.eventually (gt_mem_nhds (max_lt_iff.mp hm).1),
      hg.continuousAt.norm.eventually (gt_mem_nhds (max_lt_iff.mp hm).2)] with t h a b
    exact ⟨h,le_of_lt a,le_of_lt b⟩
  obtain ⟨r,hr,sub⟩ := Metric.mem_nhds_iff.mp (hb.and hh)
  have box' : ball p r ×ˢ ball (0 : MPt) r ⊆ ball (p,(0 : MPt)) r := by
    intro t ht
    exact (show dist t (p,0) < r from by
      rw [Prod.dist_eq]; exact max_lt ht.1 ht.2)
  refine ⟨r,M,hr,fun i j y hy => ((sub (box' hy)).2 i j).1,?_⟩
  intro y hy
  have h := sub (box' hy)
  exact ⟨h.1.2,h.1.1,fun i j => (h.2 i j).2⟩

private theorem back (g : MetricField) (χ ψ : Point → Point)
    (hχ : AnalyticAt ℂ χ 0) (hψ : AnalyticAt ℂ ψ 0)
    (hψ0 : ψ 0 = 0)
    (hD : HasFDerivAt χ (ContinuousLinearMap.id ℂ Point) 0)
    (hRight : (fun x => χ (ψ x)) =ᶠ[𝓝 (0 : Point)] (fun x => x)) :
    IsFixedMarkIsometryVia ψ g (pullback χ g) := by
  have hDχ : HasFDerivAt χ (ContinuousLinearMap.id ℂ Point) (ψ 0) := by rwa [hψ0]
  have hf := (hDχ.comp 0 hψ.differentiableAt.hasFDerivAt).fderiv
  change fderiv ℂ (fun x => χ (ψ x)) 0 =
    (ContinuousLinearMap.id ℂ Point).comp (fderiv ℂ ψ 0) at hf
  have hId : fderiv ℂ (fun x : Point => x) 0 = ContinuousLinearMap.id ℂ Point :=
    (hasFDerivAt_id (0 : Point)).fderiv
  rw [ContinuousLinearMap.id_comp, hRight.fderiv_eq, hId] at hf
  have hDψ : HasFDerivAt ψ (ContinuousLinearMap.id ℂ Point) 0 := by
    rw [hf]
    exact hψ.differentiableAt.hasFDerivAt
  exact ⟨hψ, hψ0, hDψ,
    (OriginalAnalyticFormalRealization.pullback_comp_germ ψ χ g hψ hψ0 hχ).symm.trans
      (OriginalAnalyticFormalRealization.pullback_eventually_eq_of_id (fun x => χ (ψ x)) g hRight)⟩


private theorem nfCmp (g h : MetricField) (χ X Y : Point → Point)
    {Λ : ℂ} {ρ : ℝ} (hn : IsMarkedNormalEinsteinOn Λ h ρ)
    (c : IsFixedMarkIsometryVia χ h g)
    (ha : AnalyticAt ℂ X 0) (_h0 : X 0 = 0)
    (hd : HasFDerivAt X (ContinuousLinearMap.id ℂ Point) 0)
    (hb : ∀ i j, AnalyticAt ℂ (fun y => pullback X g y i j) 0)
    (hg : pullback X g 0 = metric)
    (hs : ∀ᶠ x in 𝓝 (0 : Point), ∀ i j, pullback X g x i j = pullback X g x j i)
    (hr : ∀ᶠ x in 𝓝 (0 : Point), ∀ m : Index, (∑ a : Index, ∑ b : Index,
        connection (pullback X g) (ordinaryMetricInverse (pullback X g)) x a b m * x a * x b) = 0)
    (hy : AnalyticAt ℂ Y 0) (hy0 : Y 0 = 0)
    (hi : (fun x => X (Y x)) =ᶠ[𝓝 (0 : Point)] (fun x => x)) :
    X =ᶠ[𝓝 (0 : Point)] χ ∧ pullback X g =ᶠ[𝓝 (0 : Point)] h := by
  obtain ⟨hc,hc0,hcd,hcp⟩ := c
  obtain ⟨-,-,hyd,hyp⟩ := back g X Y ha hy hy0 hd hi
  let F := fun x => Y (χ x)
  have hF : AnalyticAt ℂ F 0 := hy.comp_of_eq hc hc0
  have hF0 : F 0 = 0 := by simp only [F,hc0,hy0]
  have hD : HasFDerivAt F (ContinuousLinearMap.id ℂ Point) 0 := by
    have d : HasFDerivAt Y (ContinuousLinearMap.id ℂ Point) (χ 0) := by rw [hc0]; exact hyd
    have e := d.comp 0 hcd
    rw [ContinuousLinearMap.id_comp] at e
    exact e
  have peq : pullback F (pullback X g) =ᶠ[𝓝 (0 : Point)] h :=
    (OriginalAnalyticFormalRealization.pullback_comp_germ χ Y _ hc hc0 hy).trans
      ((OriginalAnalyticFormalRealization.pullback_congr_germ χ _ _ hc hc0 hyp).trans hcp)
  have hnh := hn.2.2 0 (mem_ball_self hn.1)
  have hs' : ∀ᶠ x in 𝓝 (0 : Point), ∀ i j, h x i j = h x j i :=
    eventually_of_mem (ball_mem_nhds _ hn.1) fun x hx => (hn.2.2 x hx).2.2.1
  have hr' : ∀ᶠ x in 𝓝 (0 : Point), ∀ m : Index, (∑ a : Index, ∑ b : Index,
        connection h (ordinaryMetricInverse h) x a b m * x a * x b) = 0 :=
    eventually_of_mem (ball_mem_nhds _ hn.1) fun x hx => (hn.2.2 x hx).2.2.2.2
  have det : (pullback X g 0).det ≠ 0 := by rw [hg,← hn.2.1]; exact hnh.2.1
  have eq := ActualNormalMapRigidity.normal_map_identity F h (pullback X g) hF hF0 hD
    hnh.1 hb hnh.2.1 det hs
    (ActualNormalMetricFirstJet.actual_connection_zero h hnh.1 hnh.2.1 hs'
      (nfMarkedTaylor h hnh.1 hs' hn.2.1)
      (ActualRadialNormalBridge.geodesicNormal_of_actual_radial h hnh.1 hnh.2.1 hs' hr'))
    (ActualNormalMetricFirstJet.actual_connection_zero _ hb det hs
      (nfMarkedTaylor _ hb hs hg)
      (ActualRadialNormalBridge.geodesicNormal_of_actual_radial _ hb det hs hr))
    (hr'.mono fun _ e => funext e) (hr.mono fun _ e => funext e) peq.symm
  have ht : Tendsto χ (𝓝 (0 : Point)) (𝓝 0) := by simpa [hc0] using hc.continuousAt.tendsto
  have hX : X =ᶠ[𝓝 (0 : Point)] χ := by
    filter_upwards [ht.eventually hi,eq] with x hx he
    exact (congrArg X he.symm).trans hx
  refine ⟨hX,?_⟩
  filter_upwards [hX.eventuallyEq_nhds,hcp] with x hx he
  have hJ : jacobian X x = jacobian χ x := by unfold jacobian; rw [hx.fderiv_eq]
  unfold pullback at he ⊢
  rw [hJ,hx.self_of_nhds]
  exact he

private theorem nfRad (hu : T_8_2_curved_alpha_submersion_core_v1)
    (Λ : ℂ) (g h : MetricField) (s r : ℝ) (F E : Point → Matrix Index Index ℂ)
    (hn : IsMarkedNormalEinsteinOn Λ h r) (hE : IsRadialFrameOn h r E)
    (hg : g =ᶠ[𝓝 (0 : Point)] h) (hs : 0 < s) (hF : IsRadialFrameOn g s F) :
    F =ᶠ[𝓝 (0 : Point)] E := by
  obtain ⟨d,hd,sub⟩ := Metric.eventually_nhds_iff_ball.mp hg
  have hF' : IsRadialFrameOn h (min d s) F := by
    refine ⟨hF.1, fun x hx => ?_⟩
    have hx' := hF.2 x (ball_subset_ball (min_le_right _ _) hx)
    have loc : g =ᶠ[𝓝 x] h := eventually_of_mem
      (isOpen_ball.mem_nhds (ball_subset_ball (min_le_left _ _) hx)) sub
    refine ⟨hx'.1,by rw [← loc.self_of_nhds]; exact hx'.2.1, fun m k' => ?_⟩
    simp_rw [connection_eq_of_metric_germ h g x loc.symm]
    exact hx'.2.2 m k'
  filter_upwards [ball_mem_nhds (0 : Point) (lt_min hn.1 (lt_min hd hs))] with x hx
  exact (hu.1 Λ h r _ E F hn (lt_min hd hs) hE hF' x hx).symm

theorem S_7_1_selected_normal_frame_germ_v4_v1
    (chart : T_4_1_family_exponential_joint) (fr : T_4_1_family_radial_frame)
    (uni : T_8_2_curved_alpha_submersion_core_v1) :
    T_7_1_selected_normal_frame_germ_v4 := by
  intro k p g h l ρ E χ ha hb hf
  obtain ⟨r,M,hr,a,b⟩ := box p g ha hb
  obtain ⟨s,hs,-,ch⟩ := nfrom chart fr r M hr
  obtain ⟨X,F,hX,hA,hF,hc⟩ := ch (GenerationParam k) (ball p r)
    (fun t => g t.1 t.2) isOpen_ball a b
  have hx := hX (p,0) ⟨mem_ball_self hr,mem_ball_self hs⟩
  obtain ⟨Y,-,hy⟩ := inverse p X hx (eventually_of_mem (ball_mem_nhds p hr) fun q hq => ⟨(hc q hq).1,(hc q hq).2.1⟩)
  let J := fun t : NFPoint k => jacobian (fun x => X (t.1,x)) t.2
  refine ⟨X,fun t => J t * F t,hx,?_,?_⟩
  · have aj (i j : Index) : AnalyticAt ℂ (fun t => J t i j) (p,0) := by
      let v : NFPoint k := (0,Pi.single j 1)
      have hv := ojApply hx.fderiv (analyticAt_const (v := v))
      have hp := ojApply (analyticAt_const (v := (ContinuousLinearMap.proj i : Point →L[ℂ] ℂ))) hv
      apply hp.congr
      filter_upwards [hx.eventually_analyticAt] with y hy
      have e := (hy.differentiableAt.hasFDerivAt.comp y.2 (hasFDerivAt_prodMk_right (𝕜 := ℂ) y.1 y.2)).fderiv
      rw [show J y i j = _ from jacobian_apply _ _ i j]
      exact (congrArg (fun T : Point →L[ℂ] Point => T (Pi.single j 1) i) e).symm
    intro i j
    simp only [Matrix.mul_apply]
    exact Finset.analyticAt_fun_sum _ fun m _ =>
      (aj i m).mul (hF m j (p,0) ⟨mem_ball_self hr,mem_ball_self hs⟩)
  filter_upwards [ball_mem_nhds p hr,hf,hy] with q hq hh hY
  obtain ⟨h0,hN,hR,hI⟩ := hh
  obtain ⟨z,d,w,rad⟩ := hc q hq
  let X' := fun x => X (q,x)
  have eq := nfCmp (g q) (h q) (χ q) X' (fun x => Y (q,x)) hN hI
    (w 0 (mem_ball_self hs)).1 z d
    (fun i j => (hA i j (q,0) ⟨hq,mem_ball_self hs⟩).comp
      (f := fun x => (q,x)) (analyticAt_const.prod analyticAt_id))
    (nfmark X' (g q) z d h0)
    (eventually_of_mem (ball_mem_nhds _ hs) fun x hxx =>
      pullback_symmetric_at X' (g q) x (b (q, X' x) ⟨hq,(w x hxx).2.1⟩).1)
    (eventually_of_mem (ball_mem_nhds _ hs) fun x hxx => (w x hxx).2.2.2)
    hY.2.1 hY.1 hY.2.2
  have er := nfRad uni (l q) (pullback X' (g q)) (h q) s (ρ q)
    (fun x => F (q,x)) (E q) hN hR eq.2 hs (rad h0)
  filter_upwards [eq.1.eventuallyEq_nhds,er] with x hx ef
  refine ⟨hx.self_of_nhds,?_⟩
  have hJ : J (q,x) = jacobian (χ q) x := by
    change jacobian X' x = _
    unfold jacobian
    rw [hx.fderiv_eq]
  change F (q,x) = E q x at ef
  rw [hJ,ef]

end ProjectiveTwistorEinsteinGerms.Cards
