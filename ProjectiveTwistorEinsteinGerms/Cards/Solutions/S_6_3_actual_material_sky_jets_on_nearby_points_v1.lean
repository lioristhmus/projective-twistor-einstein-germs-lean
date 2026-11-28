module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_actual_material_sky_jets_on_nearby_points
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_actual_geodesic_joint_on_small_box
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_actual_radial_frame_joint_of_metric_at_mark
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_2_joint_material_sky_branch
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_actual_material_sky_jets_on_common_box
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_actual_matrix_action_analytic
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_actual_matrix_action_jets_eq
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_actual_moving_geodesic_jets_eq_of_connection_jets
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_actual_radial_frame_jets_eq_of_connection_jets
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_analytic_at_amplitude_slice
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_is_open_material_sky_domain
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_jet_trunc_congr_germ
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_1_family_radial_frame
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_family_geodesic_flow
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_geodesic_unique
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_trunc_residue
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_amp_coeff_spatial_deriv
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_coeff_trunc_formula
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_jet_coeff_basic
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_trunc_ring_hom
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_trunc_inv
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_coeff_clm_comp
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_ode_congruent
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_taylor_coeff_bound
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_taylor_hasSum
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_geometric_tail
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_series_fderiv
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_hit_implicit
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_sky_branch_estimates
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_sky_branch
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_osgood
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_canonical_transverse_hit_jet
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_multivariate_comp_lift
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_multivariate_comp_vec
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

open FixedTangent PlaneWaves CoordinateFields Amplitude Filter Metric

open GenericAnalyticGeodesic (inverseField)

open scoped Topology

private theorem restrictActualHitFlow
    {g : MetricField} {F : Point → Matrix Index Index ℂ} {γ : Point → Point → ℂ → Point}
    {ρ R K T r t : ℝ} (data : IsHitFlowData g F γ ρ R K T)
    (hr : 0 < r) (hrR : r ≤ R) (ht : t ≤ T) (buffer : 3 * r ≤ t) :
    IsHitFlowData g F γ ρ r K t := by
  obtain ⟨_,_,large,hK,metric,frame,geo,v,stay,joint,close,speed,injective⟩ := data
  have small : flowDom r K t ⊆ flowDom R K T := fun q hq =>
    ⟨hq.1.trans_le hrR,hq.2.1,hq.2.2.trans_le ht⟩
  refine ⟨hr,buffer,hrR.trans_lt large,hK,metric,?_,?_,?_,?_,joint.mono small,?_,?_,?_⟩
  · exact ⟨frame.1,fun x hx => frame.2 x (ball_subset_ball hrR hx)⟩
  · refine ⟨geo.1.mono small,?_⟩
    intro x k hx hk
    obtain ⟨a,b,c⟩ := geo.2 x k (hx.trans_le hrR) hk
    exact ⟨a,b,fun s hs => c s (hs.trans_le ht)⟩
  · exact fun c x z hx a b => v c x z (hx.trans_le hrR) a b
  · exact fun x k s hx hk hs => stay x k s (hx.trans_le hrR) hk (hs.trans_le ht)
  · exact fun x hx => close x (hx.trans_le hrR)
  · exact fun x k s hx hk hs => speed x k s (hx.trans_le hrR) hk (hs.trans_le ht)
  · exact fun i x k hx hk hn s u hs hu =>
      injective i x k (hx.trans_le hrR) hk hn s u (hs.trans_le ht) (hu.trans_le ht)

/-- The branch found using a common smaller buffer is literally the branch
selected with the original buffer, for the same incoming material ray. -/
private theorem actualSkyBranch_eq_on_smaller_buffer (branch : T_4_2_sky_branch)
    {g : MetricField} {F : Point → Matrix Index Index ℂ} {γ : Point → Point → ℂ → Point}
    {ρ R K T r t : ℝ} (data : IsHitFlowData g F γ ρ R K T)
    (hr : 0 < r) (hrR : r ≤ R) (ht : t ≤ T) (buffer : 3 * r ≤ t)
    (c : Bool × Bool) (x : Point) (z : ℂ × ℂ)
    (hx : ‖x‖ < r / 5) (a : ‖z.1‖ < 5 / 4) (b : ‖z.2‖ < 5 / 4) :
    skyBranch F γ t r x c z = skyBranch F γ T R x c z := by
  let w := skyBranch F γ t r x c z
  have fromSmall : skyHits F γ t r x c z w.1 w.2.1 w.2.2 :=
    ((branch g F γ ρ R K T r t data hr hrR buffer ht).1 x c z hx a b).1
  have inLarge : skyHits F γ T R x c z w.1 w.2.1 w.2.2 :=
    ⟨⟨fromSmall.1.1.trans_le hrR,fromSmall.1.2⟩,fromSmall.2.1,
      fromSmall.2.2.1.trans_le ht,fromSmall.2.2.2⟩
  have xR : ‖x‖ < R / 5 := by linarith
  obtain ⟨eqW,eqS,eqT⟩ := ((branch g F γ ρ R K T R T data data.1 le_rfl data.2.1 le_rfl).1
    x c z xR a b).2 w.1 w.2.1 w.2.2 inLarge
  exact Prod.ext eqW (Prod.ext eqS eqT)

/-- Compare the complete original physical sky selectors on a common
neighborhood of the mark. The physical base point and old angle are fixed
in the amplitude truncations. The input is joint metric regularity at the
mark and the equality of the actual Christoffel jets near the mark. -/
private theorem actualMaterialSkyJets_on_nearbyPoints (actualGeodesic_jointOn_smallBox : T_4_2_family_geodesic_flow → T_4_2_geodesic_unique → T_4_2_actual_geodesic_joint_on_small_box) (actualRadialFrameJoint_of_metricAt_mark : T_4_1_family_radial_frame → T_4_2_actual_radial_frame_joint_of_metric_at_mark) (jointMaterialSkyBranch : (open FixedTangent PlaneWaves CoordinateFields Filter Metric in open scoped Topology BigOperators Matrix in ∀ {E : Type}, ∀ [NormedAddCommGroup E], ∀ [NormedSpace ℂ E], ∀ [FiniteDimensional ℂ E], (T_4_2_hit_implicit) → (T_4_2_sky_branch_estimates) → (T_4_2_sky_branch) → (T_holo_osgood) → ∀ {Ω : Set E}, (IsOpen Ω) → ∀ (g : E → MetricField), ∀ (F : E × Point → Matrix Index Index ℂ), ∀ (Γ : E × (Point × Point × ℂ) → Point), ∀ {ρ : ℝ}, ∀ {R : ℝ}, ∀ {K : ℝ}, ∀ {T : ℝ}, ∀ {r : ℝ}, ∀ {Tm : ℝ}, (∀ p ∈ Ω, IsHitFlowData (g p) (fun y => F (p,y)) (fun x k t => Γ (p,x,k,t)) ρ R K T) → (∀ i j, AnalyticOnNhd ℂ (fun py => F py i j) (Ω ×ˢ Metric.ball 0 R)) → (AnalyticOnNhd ℂ Γ (Ω ×ˢ flowDom R K T)) → (0 < r) → (r ≤ R) → (3 * r ≤ Tm) → (Tm ≤ T) → ∀ (c : Bool × Bool), AnalyticOnNhd ℂ (materialSkyBranch F Γ Tm r c) (materialSkyDomain Ω r))) (actualMaterialSkyJets_on_common_box : T_4_2_hit_implicit → T_4_2_sky_branch_estimates → T_4_2_sky_branch → T_holo_osgood → T_6_3_canonical_transverse_hit_jet → T_6_jet_multivariate_comp_lift → T_6_jet_multivariate_comp_vec → T_6_jet_trunc_residue → T_6_jet_trunc_ring_hom → T_6_jet_trunc_inv → T_6_amp_coeff_spatial_deriv → T_6_jet_coeff_trunc_formula → T_5_jet_coeff_basic → T_6_3_actual_material_sky_jets_on_common_box) (actualMatrixAction_analytic : T_6_3_actual_matrix_action_analytic) (actualMatrixActionJets_eq : T_6_jet_trunc_ring_hom → T_6_3_actual_matrix_action_jets_eq) (actualMovingGeodesicJets_eq_of_connectionJets : T_4_2_geodesic_unique → T_6_jet_trunc_residue → T_6_jet_coeff_trunc_formula → T_5_jet_coeff_basic → T_6_jet_trunc_ring_hom → T_6_jet_coeff_clm_comp → T_6_jet_ode_congruent → T_6_3_taylor_coeff_bound → T_6_3_taylor_hasSum → T_6_3_geometric_tail → T_6_3_actual_moving_geodesic_jets_eq_of_connection_jets) (actualRadialFrameJets_eq_of_connectionJets : T_6_amp_coeff_spatial_deriv → T_6_jet_coeff_trunc_formula → T_5_jet_coeff_basic → T_6_jet_trunc_ring_hom → T_6_jet_coeff_clm_comp → T_6_jet_ode_congruent → T_6_3_taylor_coeff_bound → T_6_3_taylor_hasSum → T_6_3_geometric_tail → T_holo_series_fderiv → T_6_3_actual_radial_frame_jets_eq_of_connection_jets) (analyticAt_amplitude_slice : T_6_3_analytic_at_amplitude_slice) (isOpen_materialSkyDomain : T_6_3_is_open_material_sky_domain) (jetTrunc_congr_germ : T_6_3_jet_trunc_congr_germ)
    (familyFrame : T_4_1_family_radial_frame) (familyFlow : T_4_2_family_geodesic_flow)
    (unique : T_4_2_geodesic_unique) (res : T_6_jet_trunc_residue)
    (commute : T_6_amp_coeff_spatial_deriv) (reads : T_6_jet_coeff_trunc_formula)
    (basic : T_5_jet_coeff_basic) (mul : T_6_jet_trunc_ring_hom) (inv : T_6_jet_trunc_inv)
    (clm : T_6_jet_coeff_clm_comp) (ode : T_6_jet_ode_congruent)
    (coeff : T_6_3_taylor_coeff_bound) (series : T_6_3_taylor_hasSum)
    (tail : T_6_3_geometric_tail) (holoderiv : T_holo_series_fderiv)
    (hitImplicit : T_4_2_hit_implicit) (estimates : T_4_2_sky_branch_estimates)
    (branch : T_4_2_sky_branch) (osgood : T_holo_osgood)
    (transverse : T_6_3_canonical_transverse_hit_jet)
    (compLift : T_6_jet_multivariate_comp_lift) (compVec : T_6_jet_multivariate_comp_vec)
    (N : ℕ) (g h : ℂ → MetricField) (E F : ℂ → Point → Matrix Index Index ℂ)
    (γ η : ℂ → Point → Point → ℂ → Point) {ρ σ R S K L T V : ℝ}
    (gData : ∀ᶠ ε in 𝓝 (0 : ℂ), IsHitFlowData (g ε) (E ε) (γ ε) ρ R K T)
    (hData : ∀ᶠ ε in 𝓝 (0 : ℂ), IsHitFlowData (h ε) (F ε) (η ε) σ S L V)
    (jg : ∀ i j, AnalyticAt ℂ (fun z : ℂ × Point => g z.1 z.2 i j) (0, 0))
    (jh : ∀ i j, AnalyticAt ℂ (fun z : ℂ × Point => h z.1 z.2 i j) (0, 0))
    (same : ∀ᶠ y in 𝓝 (0 : Point), ∀ a b m : Index,
      jetTrunc N (fun ε => connection (g ε) (inverseField g ε) y a b m) =
      jetTrunc N (fun ε => connection (h ε) (inverseField h ε) y a b m)) :
    ∃ a r : ℝ, 0 < a ∧ 0 < r ∧ ∀ c : Bool × Bool,
      let f := fun q : MaterialSkyParameter ℂ => skyBranch (E q.1) (γ q.1) T R q.2.1 c q.2.2
      let k := fun q : MaterialSkyParameter ℂ => skyBranch (F q.1) (η q.1) V S q.2.1 c q.2.2
      AnalyticOnNhd ℂ f (materialSkyDomain (ball 0 a) r) ∧
      AnalyticOnNhd ℂ k (materialSkyDomain (ball 0 a) r) ∧
      ∀ (x : Point) (z : ℂ × ℂ), ‖x‖ < r / 5 → ‖z.1‖ < 5 / 4 → ‖z.2‖ < 5 / 4 →
        jetTruncVec N (fun ε => (f (ε,x,z)).1) = jetTruncVec N (fun ε => (k (ε,x,z)).1) ∧
        jetTrunc N (fun ε => (f (ε,x,z)).2.1) = jetTrunc N (fun ε => (k (ε,x,z)).2.1) ∧
        jetTrunc N (fun ε => (f (ε,x,z)).2.2) = jetTrunc N (fun ε => (k (ε,x,z)).2.2) := by
  let EF := fun u : ℂ × Point => E u.1 u.2
  let FF := fun u : ℂ × Point => F u.1 u.2
  let Γ := fun u : ℂ × (Point × Point × ℂ) => γ u.1 u.2.1 u.2.2.1 u.2.2.2
  let Δ := fun u : ℂ × (Point × Point × ℂ) => η u.1 u.2.1 u.2.2.1 u.2.2.2
  obtain ⟨ag,bg,tg,agp,bgp,tgp,bgR,tgT,gFlow⟩ :=
    actualGeodesic_jointOn_smallBox familyFlow unique g E γ gData jg
  obtain ⟨ah,bh,th,ahp,bhp,thp,bhS,thV,hFlow⟩ :=
    actualGeodesic_jointOn_smallBox familyFlow unique h F η hData jh
  have jE := actualRadialFrameJoint_of_metricAt_mark familyFrame g E γ gData jg
  have jF := actualRadialFrameJoint_of_metricAt_mark familyFrame h F η hData jh
  have nearFrame (J : ℂ → Point → Matrix Index Index ℂ)
      (ja : ∀ i j, AnalyticAt ℂ (fun z : ℂ × Point => J z.1 z.2 i j) (0,0)) :
      ∀ᶠ z in 𝓝 ((0,0) : ℂ × Point), ∀ i j, AnalyticAt ℂ (fun u : ℂ × Point => J u.1 u.2 i j) z :=
    Filter.eventually_all.mpr fun i => Filter.eventually_all.mpr fun j => (ja i j).eventually_analyticAt
  obtain ⟨d,hd,regular⟩ := Metric.eventually_nhds_iff.mp
    ((nearFrame E jE).and ((nearFrame F jF).and ((nearFrame g jg).and (nearFrame h jh))))
  obtain ⟨u,hu,conn⟩ := Metric.eventually_nhds_iff.mp same.eventually_nhds
  obtain ⟨l,hl,slices⟩ := Metric.eventually_nhds_iff.mp (gData.and hData)
  let a₁ := min d l
  let a := min a₁ (min ag ah)
  have ap : 0 < a := lt_min (lt_min hd hl) (lt_min agp ahp)
  have ad : a ≤ d := (min_le_left _ _).trans (min_le_left _ _)
  have al : a ≤ l := (min_le_left _ _).trans (min_le_right _ _)
  have aG : a ≤ ag := (min_le_right _ _).trans (min_le_left _ _)
  have aH : a ≤ ah := (min_le_right _ _).trans (min_le_right _ _)
  let t := min tg th
  have tp : 0 < t := lt_min tgp thp
  have tG : t ≤ tg := min_le_left _ _
  have tH : t ≤ th := min_le_right _ _
  let r₁ := min (min d u) (min (R / 2) (S / 2))
  let r₂ := min (min bg bh) (t / 3)
  let r := min r₁ r₂
  have rp : 0 < r := lt_min (lt_min (lt_min hd hu)
    (lt_min (half_pos gData.self_of_nhds.1) (half_pos hData.self_of_nhds.1)))
    (lt_min (lt_min bgp bhp) (div_pos tp (by norm_num)))
  have rd : r ≤ d := ((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_left _ _)
  have ru : r ≤ u := ((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_right _ _)
  have rHalf : r ≤ min (R / 2) (S / 2) := (min_le_left _ _).trans (min_le_right _ _)
  have rG : r ≤ bg := ((min_le_right _ _).trans (min_le_left _ _)).trans (min_le_left _ _)
  have rH : r ≤ bh := ((min_le_right _ _).trans (min_le_left _ _)).trans (min_le_right _ _)
  have rt : r ≤ t / 3 := (min_le_right _ _).trans (min_le_right _ _)
  have three : 3 * r ≤ t := by linarith
  let Ω := ball (0 : ℂ) a
  have zero : (0 : ℂ) ∈ Ω := mem_ball_self ap
  have originals (ε : ℂ) (he : ε ∈ Ω) := slices (y := ε) (ball_subset_ball al he)
  have dataG (ε : ℂ) (he : ε ∈ Ω) :
      IsHitFlowData (g ε) (fun y => EF (ε,y)) (fun x v s => Γ (ε,x,v,s)) ρ r K t :=
    restrictActualHitFlow (originals ε he).1 rp (rG.trans bgR) (tG.trans tgT) three
  have dataH (ε : ℂ) (he : ε ∈ Ω) :
      IsHitFlowData (h ε) (fun y => FF (ε,y)) (fun x v s => Δ (ε,x,v,s)) σ r L t :=
    restrictActualHitFlow (originals ε he).2 rp (rH.trans bhS) (tH.trans thV) three
  have atPair (q : ℂ × Point) (hq : q ∈ Ω ×ˢ ball 0 r) := regular (y := q) (by
    rw [Prod.dist_eq]
    exact max_lt (ball_subset_ball ad hq.1) (ball_subset_ball rd hq.2))
  have framesG (i j : Index) : AnalyticOnNhd ℂ (fun q => EF q i j) (Ω ×ˢ ball 0 r) :=
    fun q hq => (atPair q hq).1 i j
  have framesH (i j : Index) : AnalyticOnNhd ℂ (fun q => FF q i j) (Ω ×ˢ ball 0 r) :=
    fun q hq => (atPair q hq).2.1 i j
  have flowG : AnalyticOnNhd ℂ Γ (Ω ×ˢ flowDom r K t) := by
    intro q hq
    exact gFlow q ⟨ball_subset_ball aG hq.1,hq.2.1.trans_le rG,hq.2.2.1,hq.2.2.2.trans_le tG⟩
  have flowH : AnalyticOnNhd ℂ Δ (Ω ×ˢ flowDom r L t) := by
    intro q hq
    exact hFlow q ⟨ball_subset_ball aH hq.1,hq.2.1.trans_le rH,hq.2.2.1,hq.2.2.2.trans_le tH⟩
  have sameFrame (y : Point) (hy : y ∈ ball (0 : Point) r) := actualRadialFrameJets_eq_of_connectionJets
    commute reads basic mul clm ode coeff series tail holoderiv N g h E F γ η gData hData
    jg jh jE jF same y ((mem_ball_zero_iff.mp hy).trans_le rHalf)
  refine ⟨a,r,ap,rp,?_⟩
  intro c
  let f := fun q : MaterialSkyParameter ℂ => skyBranch (E q.1) (γ q.1) T R q.2.1 c q.2.2
  let k := fun q : MaterialSkyParameter ℂ => skyBranch (F q.1) (η q.1) V S q.2.1 c q.2.2
  let A := materialSkyBranch EF Γ t r c
  let B := materialSkyBranch FF Δ t r c
  have readF (q : MaterialSkyParameter ℂ) (hq : q ∈ materialSkyDomain Ω r) : A q = f q :=
    actualSkyBranch_eq_on_smaller_buffer branch (originals q.1 hq.1).1 rp
      (rG.trans bgR) (tG.trans tgT) three c q.2.1 q.2.2 hq.2.1 hq.2.2.1 hq.2.2.2
  have readH (q : MaterialSkyParameter ℂ) (hq : q ∈ materialSkyDomain Ω r) : B q = k q :=
    actualSkyBranch_eq_on_smaller_buffer branch (originals q.1 hq.1).2 rp
      (rH.trans bhS) (tH.trans thV) three c q.2.1 q.2.2 hq.2.1 hq.2.2.1 hq.2.2.2
  have openD := isOpen_materialSkyDomain (isOpen_ball : IsOpen Ω) r
  have nearD (q : MaterialSkyParameter ℂ) (hq : q ∈ materialSkyDomain Ω r) :
      ∀ᶠ u in 𝓝 q, u ∈ materialSkyDomain Ω r := openD.mem_nhds hq
  have jA := jointMaterialSkyBranch hitImplicit estimates branch osgood isOpen_ball g EF Γ
    dataG framesG flowG rp le_rfl three le_rfl c
  have jB := jointMaterialSkyBranch hitImplicit estimates branch osgood isOpen_ball h FF Δ
    dataH framesH flowH rp le_rfl three le_rfl c
  refine ⟨fun q hq => (jA q hq).congr ((nearD q hq).mono readF),
    fun q hq => (jB q hq).congr ((nearD q hq).mono readH),?_⟩
  intro x z hx hz hz'
  have xr : ‖x‖ < r := by linarith
  have xR := xr.trans_le (rG.trans bgR)
  have xS := xr.trans_le (rH.trans bhS)
  have xB : x ∈ ball (0 : Point) r := mem_ball_zero_iff.mpr xr
  have xConn := conn (y := x) (ball_subset_ball ru xB)
  have xReg := atPair (0,x) ⟨zero,xB⟩
  let v := fun ε => materialSkyVelocity EF c (ε,x,z)
  let w := fun ε => materialSkyVelocity FF c (ε,x,z)
  have bounds : ∀ᶠ ε in 𝓝 (0 : ℂ), ‖v ε‖ < K ∧ ‖w ε‖ < L := by
    filter_upwards [gData, hData] with ε ge he
    exact ⟨ge.2.2.2.2.2.2.2.1 c x z xR (by linarith) (by linarith),
      he.2.2.2.2.2.2.2.1 c x z xS (by linarith) (by linarith)⟩
  have frameGε (i j : Index) := analyticAt_amplitude_slice (xReg.1 i j)
  have frameHε (i j : Index) := analyticAt_amplitude_slice (xReg.2.1 i j)
  have analyticV := actualMatrixAction_analytic (fun ε => E ε x) (fun _ => nullDir c z) frameGε analyticAt_const
  have analyticW := actualMatrixAction_analytic (fun ε => F ε x) (fun _ => nullDir c z) frameHε analyticAt_const
  have init : jetTruncVec N v = jetTruncVec N w :=
    actualMatrixActionJets_eq mul N (fun ε => E ε x) (fun ε => F ε x) (fun _ => nullDir c z) (fun _ => nullDir c z)
      frameGε frameHε analyticAt_const analyticAt_const (sameFrame x xB) rfl
  obtain ⟨_,_,launchEq⟩ := actualMovingGeodesicJets_eq_of_connectionJets unique res reads basic
    mul clm ode coeff series tail N g h E F γ η gData hData x v w (lt_min xR xS) bounds
    analyticV analyticW xReg.2.2.1 xReg.2.2.2 xConn init
  have launch : ∀ᶠ s in 𝓝 (0 : ℂ),
      jetTruncVec N (fun ε => fixedMaterialSkyPath EF Γ c x z (ε,s)) =
        jetTruncVec N (fun ε => fixedMaterialSkyPath FF Δ c x z (ε,s)) ∧
      jetTruncVec N (fun ε => fixedMaterialSkyVelocity EF Γ c x z (ε,s)) =
        jetTruncVec N (fun ε => fixedMaterialSkyVelocity FF Δ c x z (ε,s)) :=
    launchEq.mono fun _ hs => ⟨funext fun i => (hs i).1,funext fun i => (hs i).2⟩
  obtain ⟨all,speed,clock⟩ := actualMaterialSkyJets_on_common_box hitImplicit estimates branch osgood transverse
    compLift compVec res mul inv commute reads basic N isOpen_ball zero g h EF FF Γ Δ
    dataG dataH framesG framesH flowG flowH sameFrame c x z hx hz hz' launch
  have nearΩ : ∀ᶠ ε in 𝓝 (0 : ℂ), ε ∈ Ω := isOpen_ball.mem_nhds zero
  have fSame : ∀ᶠ ε in 𝓝 (0 : ℂ), A (ε,x,z) = f (ε,x,z) :=
    nearΩ.mono fun ε he => readF _ ⟨he,hx,hz,hz'⟩
  have kSame : ∀ᶠ ε in 𝓝 (0 : ℂ), B (ε,x,z) = k (ε,x,z) :=
    nearΩ.mono fun ε he => readH _ ⟨he,hx,hz,hz'⟩
  have move (read : (Fin 5 → ℂ) × ℂ × ℂ → ℂ)
      (eq : jetTrunc N (fun ε => read (A (ε,x,z))) = jetTrunc N (fun ε => read (B (ε,x,z)))) :
      jetTrunc N (fun ε => read (f (ε,x,z))) = jetTrunc N (fun ε => read (k (ε,x,z))) :=
    (jetTrunc_congr_germ N (fSame.mono fun _ he => congrArg read he.symm)).trans
      (eq.trans (jetTrunc_congr_germ N (kSame.mono fun _ he => congrArg read he)))
  exact ⟨funext fun i => move (fun p => p.1 i) (congrFun all i),
    move (fun p => p.2.1) speed,move (fun p => p.2.2) clock⟩

/-- The card `T_6_3_actual_material_sky_jets_on_nearby_points`. -/
theorem S_6_3_actual_material_sky_jets_on_nearby_points_v1
    (h1 : T_4_2_actual_geodesic_joint_on_small_box)
    (h2 : T_4_2_actual_radial_frame_joint_of_metric_at_mark)
    (h3 : T_6_2_joint_material_sky_branch)
    (h4 : T_6_3_actual_material_sky_jets_on_common_box)
    (h5 : T_6_3_actual_matrix_action_analytic)
    (h6 : T_6_3_actual_matrix_action_jets_eq)
    (h7 : T_6_3_actual_moving_geodesic_jets_eq_of_connection_jets)
    (h8 : T_6_3_actual_radial_frame_jets_eq_of_connection_jets)
    (h9 : T_6_3_analytic_at_amplitude_slice)
    (h10 : T_6_3_is_open_material_sky_domain)
    (h11 : T_6_3_jet_trunc_congr_germ)
    (h12 : T_4_1_family_radial_frame)
    (h13 : T_4_2_family_geodesic_flow)
    (h14 : T_4_2_geodesic_unique)
    (h15 : T_6_jet_trunc_residue)
    (h16 : T_6_amp_coeff_spatial_deriv)
    (h17 : T_6_jet_coeff_trunc_formula)
    (h18 : T_5_jet_coeff_basic)
    (h19 : T_6_jet_trunc_ring_hom)
    (h20 : T_6_jet_trunc_inv)
    (h21 : T_6_jet_coeff_clm_comp)
    (h22 : T_6_jet_ode_congruent)
    (h23 : T_6_3_taylor_coeff_bound)
    (h24 : T_6_3_taylor_hasSum)
    (h25 : T_6_3_geometric_tail)
    (h26 : T_holo_series_fderiv)
    (h27 : T_4_2_hit_implicit)
    (h28 : T_4_2_sky_branch_estimates)
    (h29 : T_4_2_sky_branch)
    (h30 : T_holo_osgood)
    (h31 : T_6_3_canonical_transverse_hit_jet)
    (h32 : T_6_jet_multivariate_comp_lift)
    (h33 : T_6_jet_multivariate_comp_vec) :
    T_6_3_actual_material_sky_jets_on_nearby_points := by
  unfold T_6_3_actual_material_sky_jets_on_nearby_points
  intro N g h E F γ η ρ σ R S K L T V gData hData jg jh same
  exact @actualMaterialSkyJets_on_nearbyPoints (fun _ _ => h1) (fun _ => h2) (by unfold T_6_2_joint_material_sky_branch at h3; intro a1 a2 a3 a4 _c5 _c6 _c7 _c8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27; exact @h3 a1 a2 a3 a4 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27) (fun _ _ _ _ _ _ _ _ _ _ _ _ _ => h4) h5 (fun _ => h6) (fun _ _ _ _ _ _ _ _ _ _ => h7) (fun _ _ _ _ _ _ _ _ _ _ => h8) h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27 h28 h29 h30 h31 h32 h33 N g h E F γ η ρ σ R S K L T V gData hData jg jh same

end ProjectiveTwistorEinsteinGerms.Cards
