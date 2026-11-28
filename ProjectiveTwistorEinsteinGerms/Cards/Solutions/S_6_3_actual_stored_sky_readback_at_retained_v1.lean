module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_actual_stored_sky_readback_at_retained
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_central_sky_branch_value
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_actual_moser_inverse_data
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_actual_pre_evaluation_read_on_joint_neighborhood
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_central_stored_angle_on_direction_ball
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_sky_branch
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_hit_estimates
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_sky_glue
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Analysis.Convex.PathConnected

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Metric

open scoped Topology

/-- The same ordinary chart slice supplies the physical hit at the selected
central angle, its actual Moser inverse germ, and the stored sky readback.
The central inverse branch is fixed by one old angle in the central tube. -/
private theorem actualStoredSkyReadback_at_retained (centralSkyBranchValue : T_4_2_sky_branch → T_4_2_central_sky_branch_value) (actualMoserInverseData : T_6_3_actual_moser_inverse_data) (actualPreEvaluationReadOnJointNeighborhood : (open FixedTangent PlaneWaves CoordinateFields Amplitude Filter Set in open scoped Topology in ∀ {k : ℕ}, ∀ (base : Set (GenerationParam k)), ∀ (p : GenerationParam k), (p ∈ base) → ∀ (r : ℝ), (0 ≤ r) → ∀ (W : GenerationParam k → ℂ → StoredRayTuple ℂ), (T_4_2_sky_glue) → ∀ (P : GenerationPresentation), ∀ (label : ℂ → ℂ), ∀ (g : ℂ → MetricField), ∀ (F : ℂ → Point → Matrix Index Index ℂ), ∀ (γ : ℂ → Point → Point → ℂ → Point), ∀ (A : ℂ → Point → Point → ℂ → Matrix (Fin 6) (Fin 6) ℂ), ∀ (ρ : ℝ), ∀ (R : ℝ), ∀ (K : ℝ), ∀ (T : ℝ), ∀ (D : GenerationDomains), ∀ (S : ℂ → RayTuple K5Chart), (HasCommonSkyBuffer D) → (∀ c, StoredRayAnalyticOn base r D W c) → (IsActualCentralStorage D (W p 0) (S 0)) → (∀ᶠ s in 𝓝 (0:ℂ), IsHitFlowData (g s) (F s) (γ s) ρ R K T ∧
      IsHitTransition (F s) (γ s) T R P.physicalChart (hitTransition (F s) (γ s) T R P.physicalChart)) → (∀ᶠ s in 𝓝 (0:ℂ), IsLaunchChartNormalization P D (W p s)
      (generationRayTupleWithFrame P (label s) (g s) (F s) (γ s) (A s) R T) (S s)) → ∀ (i : K5Chart), ∀ (q : K5Dir), (‖q‖ ≤ 1) → (‖preEvaluationOldAngle (W p 0) i 0 q‖ < 5/4) → (let b := ((0:ℂ),(0:MPt),q)
    let u := fun t : ℂ × (MPt × K5Dir) => preEvaluationOldAngle (W p t.1) i t.2.1 t.2.2
    AnalyticAt ℂ u b ∧ ∀ᶠ t in 𝓝 b,
      let v := u t
      let H := (skyBranch (F t.1) (γ t.1) T R t.2.1 (P.physicalChart i) (v 0,v 1)).1
      let Z := storedMoser (W p t.1) i true H
      Z 2 = t.2.2 0 ∧ Z 4 = t.2.2 1 ∧ W p t.1 (.graphBeforeEvaluation i) t.2 = k5GraphU Z))) (centralStoredAngle_on_direction_ball : (open FixedTangent PlaneWaves CoordinateFields Filter Metric in open scoped Topology in ∀ {k : ℕ}, ∀ (base : Set (GenerationParam k)), ∀ (p : GenerationParam k), (p ∈ base) → ∀ (Tc : ℝ), (0 ≤ Tc) → (T_4_2_sky_branch) → (T_4_2_hit_estimates) → ∀ (P : GenerationPresentation), ∀ (D : GenerationDomains), ∀ (Y : GenerationParam k → ℂ → StoredRayTuple ℂ), ∀ (S : RayTuple K5Chart), ∀ (Λ : ℂ), ∀ (g : MetricField), ∀ (F : Point → Matrix Index Index ℂ), ∀ (γ : Point → Point → ℂ → Point), ∀ (A : Point → Point → ℂ → Matrix (Fin 6) (Fin 6) ℂ), ∀ (ρ : ℝ), ∀ (R : ℝ), ∀ (K : ℝ), ∀ (T : ℝ), (IsHitFlowData g F γ ρ R K T) → (IsHitTransition F γ T R P.physicalChart (hitTransition F γ T R P.physicalChart)) → (HasCommonSkyBuffer D) → (IsLaunchChartNormalization P D (Y p 0) (generationRayTupleWithFrame P Λ g F γ A R T) S) → (IsActualCentralStorage D (Y p 0) S) → (IsStoredRayGeometry D (Y p 0) S) → (∀ s, StoredRayAnalyticOn base Tc D Y s) → ∀ (i : K5Chart), (∃ q : K5Dir, ‖q‖ < D.directionRadius ∧ ‖centralStoredAngle (Y p 0) i q‖ < D.directionRadius) → ∀ q : K5Dir, ‖q‖ < D.directionRadius → centralStoredAngle (Y p 0) i q = -q ∧
      centralStoredPhysicalHit P (Y p 0) F γ R T i q ∈ storedMoser (Y p 0) i false '' D.chart i))
    {k : ℕ} (base : Set (GenerationParam k)) (p : GenerationParam k) (hp : p ∈ base)
    (r : ℝ) (hr : 0 ≤ r) (Y : GenerationParam k → ℂ → StoredRayTuple ℂ)
    (branch : T_4_2_sky_branch) (est : T_4_2_hit_estimates) (glue : T_4_2_sky_glue)
    (P : GenerationPresentation) (D : GenerationDomains)
    (label : ℂ → ℂ) (g : ℂ → MetricField) (F : ℂ → Point → Matrix Index Index ℂ)
    (γ : ℂ → Point → Point → ℂ → Point) (A : ℂ → Point → Point → ℂ → Matrix (Fin 6) (Fin 6) ℂ)
    (ρ R K T : ℝ) (S : ℂ → RayTuple K5Chart)
    (dom : HasCommonSkyBuffer D) (reg : ∀ s, StoredRayAnalyticOn base r D Y s)
    (center : IsActualCentralStorage D (Y p 0) (S 0))
    (geom : IsStoredRayGeometry D (Y p 0) (S 0))
    (data : ∀ᶠ ε in 𝓝 (0 : ℂ), IsHitFlowData (g ε) (F ε) (γ ε) ρ R K T ∧
      IsHitTransition (F ε) (γ ε) T R P.physicalChart
        (hitTransition (F ε) (γ ε) T R P.physicalChart))
    (charts : ∀ᶠ ε in 𝓝 (0 : ℂ), IsLaunchChartNormalization P D (Y p ε)
      (generationRayTupleWithFrame P (label ε) (g ε) (F ε) (γ ε) (A ε) R T) (S ε))
    (moser : ∀ᶠ ε in 𝓝 (0 : ℂ), IsPrescribedMoser P
      (generationRayForms (generationRayTupleWithFrame P (label ε) (g ε) (F ε) (γ ε) (A ε) R T)) D (Y p ε))
    (i : K5Chart) (q : K5Dir) (hq : ‖q‖ ≤ 1)
    (seed : ∃ s : K5Dir, ‖s‖ < D.directionRadius ∧ ‖centralStoredAngle (Y p 0) i s‖ < D.directionRadius) :
    let z : P9Pt := ![0,0,q 0,0,q 1]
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
      v 2 = t.2.2 0 ∧ v 4 = t.2.2 1 ∧ Y p t.1 (.graphBeforeEvaluation i) t.2 = k5GraphU v := by
  intro z w M J H U b
  have negq : ‖-q‖ ≤ 1 := by simpa only [norm_neg] using hq
  have h₁ : ‖(-q) 0‖ < (5 : ℝ) / 4 :=
    ((norm_le_pi_norm (-q) 0).trans negq).trans_lt (by norm_num)
  have h₂ : ‖(-q) 1‖ < (5 : ℝ) / 4 :=
    ((norm_le_pi_norm (-q) 1).trans negq).trans_lt (by norm_num)
  have hit : H (0,0,-q) = w := by
    change (skyBranch (F 0) (γ 0) T R 0 (P.physicalChart i) ((-q) 0,(-q) 1)).1 = w
    rw [centralSkyBranchValue branch (g 0) (F 0) (γ 0) ρ R K T data.self_of_nhds.1
      (P.physicalChart i) ((-q) 0,(-q) 1) h₁ h₂]
    funext j
    fin_cases j <;> simp [w,z,generationFlatToPhysical]
  have hz : CompactModelSky z :=
    ⟨⟨rfl,rfl,rfl⟩,(norm_le_pi_norm q 0).trans hq,(norm_le_pi_norm q 1).trans hq⟩
  have moserLaws := actualMoserInverseData base p hp r hr P D Y
    (fun ε => generationRayTupleWithFrame P (label ε) (g ε) (F ε) (γ ε) (A ε) R T)
    S dom reg center geom moser i z hz
  have centerEq := (centralStoredAngle_on_direction_ball base p hp r hr branch est P D Y (S 0)
    (label 0) (g 0) (F 0) (γ 0) (A 0) ρ R K T data.self_of_nhds.1 data.self_of_nhds.2
    dom charts.self_of_nhds center geom reg i seed q (hq.trans_lt dom.2.1)).1
  have e0 : storedEval (Y p 0) false 0 = 0 := by
    generalize S 0 = Q at center
    rcases Q with ⟨_,_,_,_,_,_,_,_,_,_,_⟩
    exact center.1
  have origin : U b = -q := by
    change (fun j => Y p 0 (.graphDirectionInverse i j) (storedEval (Y p 0) false 0,q)) = -q
    rw [e0]
    exact centerEq
  have small : ‖preEvaluationOldAngle (Y p 0) i 0 q‖ < (5 : ℝ) / 4 := by
    change ‖U b‖ < _
    rw [origin,norm_neg]
    exact hq.trans_lt (by norm_num)
  obtain ⟨au,read⟩ := actualPreEvaluationReadOnJointNeighborhood base p hp r hr Y glue P label
    g F γ A ρ R K T D S dom reg center data charts i q hq small
  exact ⟨hit,moserLaws,au,origin,read⟩

/-- The card `T_6_3_actual_stored_sky_readback_at_retained`. -/
theorem S_6_3_actual_stored_sky_readback_at_retained_v1
    (h1 : T_4_2_central_sky_branch_value)
    (h2 : T_6_3_actual_moser_inverse_data)
    (h3 : T_6_3_actual_pre_evaluation_read_on_joint_neighborhood)
    (h4 : T_6_3_central_stored_angle_on_direction_ball)
    (h5 : T_4_2_sky_branch)
    (h6 : T_4_2_hit_estimates)
    (h7 : T_4_2_sky_glue) :
    T_6_3_actual_stored_sky_readback_at_retained := by
  unfold T_6_3_actual_stored_sky_readback_at_retained
  intro k base p hp r hr Y P D label g F γ A ρ R K T S dom reg center geom data charts moser i q hq seed
  exact @actualStoredSkyReadback_at_retained (fun _ => h1) h2 (by unfold T_6_3_actual_pre_evaluation_read_on_joint_neighborhood at h3; intro a1 a2 a3 a4 a5 a6 a7 _c8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27 a28 a29; exact @h3 a1 a2 a3 a4 a5 a6 a7 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27 a28 a29) (by unfold T_6_3_central_stored_angle_on_direction_ball at h4; intro a1 a2 a3 a4 a5 a6 _c7 _c8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27 a28 a29 a30; exact @h4 a1 a2 a3 a4 a5 a6 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27 a28 a29 a30) k base p hp r hr Y h5 h6 h7 P D label g F γ A ρ R K T S dom reg center geom data charts moser i q hq seed

end ProjectiveTwistorEinsteinGerms.Cards
