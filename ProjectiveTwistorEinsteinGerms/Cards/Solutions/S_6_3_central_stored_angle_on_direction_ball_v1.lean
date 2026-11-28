module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_central_stored_angle_on_direction_ball
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_central_marked_sky_angle
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_sky_branch
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_hit_estimates
public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Analysis.Convex.PathConnected

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Metric

open scoped Topology

private theorem centralHit_coordinates {c : Bool × Bool} {w : P9Pt}
    (h : hitBase c w = 0) : w 0 = 0 ∧ w 1 = 0 ∧ w 2 = 0 := by
  obtain ⟨a,b⟩ := c
  have h₀ := congrFun h (p1Other a,p1Hat b)
  have h₁ := congrFun h (p1Hat a,p1Other b)
  have h₂ := congrFun h (p1Other a,p1Other b)
  cases a <;> cases b <;>
    simpa [hitBase,p1Hat,p1Other] using And.intro h₀ (And.intro h₁ h₂)

private theorem centralStoredAngle_of_old_in_tube (centralMarkedSkyAngle : T_4_2_sky_branch → T_4_2_hit_estimates → T_4_2_central_marked_sky_angle)
    (branch : T_4_2_sky_branch) (est : T_4_2_hit_estimates)
    (P : GenerationPresentation) (D : GenerationDomains) (Y : StoredRayTuple ℂ) (S : RayTuple K5Chart)
    (Λ : ℂ) (g : MetricField) (F : Point → Matrix Index Index ℂ) (γ : Point → Point → ℂ → Point)
    (A : Point → Point → ℂ → Matrix (Fin 6) (Fin 6) ℂ) (ρ R K T : ℝ)
    (data : IsHitFlowData g F γ ρ R K T)
    (tr : IsHitTransition F γ T R P.physicalChart (hitTransition F γ T R P.physicalChart))
    (dom : HasCommonSkyBuffer D)
    (stored : IsLaunchChartNormalization P D Y (generationRayTupleWithFrame P Λ g F γ A R T) S)
    (center : IsActualCentralStorage D Y S) (geom : IsStoredRayGeometry D Y S)
    (i : K5Chart) (q : K5Dir) (hq : ‖q‖ < D.directionRadius)
    (old : ‖centralStoredAngle Y i q‖ < D.directionRadius) :
    centralStoredAngle Y i q = -q ∧
      centralStoredPhysicalHit P Y F γ R T i q ∈ storedMoser Y i false '' D.chart i := by
  let c := P.physicalChart i
  let u := centralStoredAngle Y i q
  let w := centralStoredPhysicalHit P Y F γ R T i q
  let z : P9Pt := ![0,0,-u 0,0,-u 1]
  let φ := hitTransition F γ T R P.physicalChart
  have h₁ : ‖-u 0‖ < D.directionRadius := by
    simpa only [norm_neg] using (norm_le_pi_norm u 0).trans_lt old
  have h₂ : ‖-u 1‖ < D.directionRadius := by
    simpa only [norm_neg] using (norm_le_pi_norm u 1).trans_lt old
  have inSky : ModelSkyIn D z := ⟨⟨rfl,rfl,rfl⟩,h₁,h₂⟩
  have inChart : z ∈ D.chart i := by
    obtain ⟨δ,hδ,tube⟩ := dom.2.2.2.2.1
    exact tube i ⟨by simpa [z] using hδ,by simpa [z] using hδ,by simpa [z] using hδ,h₁,h₂⟩
  obtain ⟨U,O,ψ,α,μ,Q,G,H,I,V,B⟩ := S
  obtain ⟨_,X0,_,_,_,moser0,_⟩ := center
  obtain ⟨_,_,atPoint⟩ := stored
  obtain ⟨inside,_,_,_,_,_,normalize⟩ := (atPoint 0 (mem_ball_self dom.1)).2.2.2.2 i q hq
  rw [X0] at inside normalize
  have hit := centralMarkedSkyAngle branch est P.physicalChart i g F γ ρ R K T data φ tr (u 0,u 1) inside
  change hitBase c w = 0 ∧ (u 0,u 1) = hitDir w at hit
  obtain ⟨b₀,b₁,b₂⟩ := centralHit_coordinates hit.1
  have b₃ : u 0 = w 3 := congrArg Prod.fst hit.2
  have b₄ : u 1 = w 4 := congrArg Prod.snd hit.2
  have flat : w = generationFlatToPhysical z := by
    funext j
    fin_cases j <;> simp [generationFlatToPhysical,z,b₀,b₁,b₂,b₃.symm,b₄.symm]
  have model := moser0 i z (geom.1 ▸ inChart) inSky
  have jFlat : storedMoser Y i true w = z := by
    rw [flat]
    exact model.2.1
  have same := jFlat.symm.trans normalize
  have s2 : -u 0 = q 0 := by simpa [z, k5Jet1] using congrFun same 2
  have s4 : -u 1 = q 1 := by simpa [z, k5Jet1] using congrFun same 4
  refine ⟨?_,⟨z,inChart,model.1.trans flat.symm⟩⟩
  funext j
  fin_cases j
  · change u 0 = -q 0
    rw [← s2,neg_neg]
  · change u 1 = -q 1
    rw [← s4,neg_neg]

/-- A single old angle in the central tube determines the whole connected
direction chart. The hypotheses and conclusion allow any of the four charts,
and the open direction ball contains the full closed retained bidisc. -/
private theorem centralStoredAngle_on_direction_ball (centralMarkedSkyAngle : T_4_2_sky_branch → T_4_2_hit_estimates → T_4_2_central_marked_sky_angle)
    {k : ℕ} (base : Set (GenerationParam k)) (p : GenerationParam k) (hp : p ∈ base)
    (Tc : ℝ) (hTc : 0 ≤ Tc)
    (branch : T_4_2_sky_branch) (est : T_4_2_hit_estimates)
    (P : GenerationPresentation) (D : GenerationDomains) (Y : GenerationParam k → ℂ → StoredRayTuple ℂ)
    (S : RayTuple K5Chart)
    (Λ : ℂ) (g : MetricField) (F : Point → Matrix Index Index ℂ) (γ : Point → Point → ℂ → Point)
    (A : Point → Point → ℂ → Matrix (Fin 6) (Fin 6) ℂ) (ρ R K T : ℝ)
    (data : IsHitFlowData g F γ ρ R K T)
    (tr : IsHitTransition F γ T R P.physicalChart (hitTransition F γ T R P.physicalChart))
    (dom : HasCommonSkyBuffer D)
    (stored : IsLaunchChartNormalization P D (Y p 0) (generationRayTupleWithFrame P Λ g F γ A R T) S)
    (center : IsActualCentralStorage D (Y p 0) S) (geom : IsStoredRayGeometry D (Y p 0) S)
    (regularity : ∀ s, StoredRayAnalyticOn base Tc D Y s)
    (i : K5Chart)
    (seed : ∃ q : K5Dir, ‖q‖ < D.directionRadius ∧ ‖centralStoredAngle (Y p 0) i q‖ < D.directionRadius) :
    ∀ q : K5Dir, ‖q‖ < D.directionRadius → centralStoredAngle (Y p 0) i q = -q ∧
      centralStoredPhysicalHit P (Y p 0) F γ R T i q ∈ storedMoser (Y p 0) i false '' D.chart i := by
  let V := ball (0 : K5Dir) D.directionRadius
  let u := centralStoredAngle (Y p 0) i
  obtain ⟨q₀,hq₀,small⟩ := seed
  have inV : q₀ ∈ V := mem_ball_zero_iff.mpr hq₀
  have aU : AnalyticOnNhd ℂ u V := by
    obtain ⟨pos,_,_,_,_,_,_,core,_,_,parents⟩ := dom
    intro q hq
    apply analyticAt_pi_iff.mpr
    intro j
    let s := StoredRayComponent.graphDirectionInverse i j
    let ins := fun q : K5Dir => (p,(0 : ℂ),((0 : MPt),q))
    have mem : (0,q) ∈ D.parent s := (parents s).2.2.1
      (((core 0 (mem_ball_self pos)).2.2 i q (mem_ball_zero_iff.mp hq)).2.2 j)
    exact ((regularity s) (ins q) ⟨hp,mem_closedBall_self hTc,mem⟩).comp
      (f := ins) (analyticAt_const.prod (analyticAt_const.prod (analyticAt_const.prod analyticAt_id)))
  have locally : u =ᶠ[𝓝 q₀] fun q => -q := by
    have hs := (aU q₀ inV).continuousAt.norm.eventually_lt continuousAt_const small
    filter_upwards [isOpen_ball.mem_nhds inV,hs] with q hq hu
    exact ((centralStoredAngle_of_old_in_tube centralMarkedSkyAngle) branch est P D (Y p 0) S Λ g F γ A ρ R K T data tr
      dom stored center geom i q (mem_ball_zero_iff.mp hq) hu).1
  have aNeg : AnalyticOnNhd ℂ (fun q : K5Dir => -q) V := fun _ _ => analyticAt_id.neg
  have same := aU.eqOn_of_preconnected_of_eventuallyEq aNeg
    (convex_ball (0 : K5Dir) D.directionRadius).isPreconnected inV locally
  intro q hq
  have eq : centralStoredAngle (Y p 0) i q = -q := same (mem_ball_zero_iff.mpr hq)
  exact (centralStoredAngle_of_old_in_tube centralMarkedSkyAngle) branch est P D (Y p 0) S Λ g F γ A ρ R K T data tr
    dom stored center geom i q hq (by rwa [eq,norm_neg])

/-- The card `T_6_3_central_stored_angle_on_direction_ball`. -/
theorem S_6_3_central_stored_angle_on_direction_ball_v1
    (h1 : T_4_2_central_marked_sky_angle)
    (h2 : T_4_2_sky_branch)
    (h3 : T_4_2_hit_estimates) :
    T_6_3_central_stored_angle_on_direction_ball := by
  unfold T_6_3_central_stored_angle_on_direction_ball
  intro k base p hp Tc hTc P D Y S Λ g F γ A ρ R K T data tr dom stored center geom regularity i seed
  exact @centralStoredAngle_on_direction_ball (fun _ _ => h1) k base p hp Tc hTc h2 h3 P D Y S Λ g F γ A ρ R K T data tr dom stored center geom regularity i seed

end ProjectiveTwistorEinsteinGerms.Cards
