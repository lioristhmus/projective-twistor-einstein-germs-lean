module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_stored_joint_overlap_contact_atlas_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_stored_normalized_overlap_contact_pullback_v1
public import Mathlib.Analysis.Calculus.FDeriv.Analytic

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Filter Metric

open scoped Topology

private theorem actualOverlapCore {D : GenerationDomains} {Y : StoredRayTuple ℂ} {S : RayTuple K5Chart}
    (geometry : IsStoredRayGeometry D Y S) (i j : K5Chart) (z : P9Pt) (hz : z ∈ S.2.1 i j) :
    (∀ q, z ∈ D.core (.contact i j q)) ∧ (∀ inv, z ∈ D.core (.multiplier i j inv)) ∧
    S.2.2.1 i j z = storedPoint Y i j z ∧ S.2.2.1 i j z ∈ D.chart j ∧
    Y (.multiplier i j false) z ≠ 0 := by
  rcases S with ⟨_,_,_,_,_,_,_,_,_,_,_⟩
  obtain ⟨eq,pt,_,mul,_,_,_,atlas,_,reads⟩ := geometry
  refine ⟨fun q => (pt i j q hz).1,fun inv => mul i j inv hz,(reads i j z hz).1,
    eq ▸ (atlas.2.1 j i).2 (atlas.2.2.2.2.1 i j hz), ?_⟩
  intro hzero
  have hunit : Y (.multiplier i j false) z * Y (.multiplier i j true) z = 1 :=
    (reads i j z hz).2.2.1
  rw [hzero, zero_mul] at hunit
  exact zero_ne_one hunit

private theorem spatialDiffAt {M : ℂ × P9Pt → P9Pt} {ε : ℂ} {z : P9Pt}
    (a : AnalyticAt ℂ M (ε,z)) : DifferentiableAt ℂ (fun w => M (ε,w)) z :=
  (a.comp (f := fun w : P9Pt => (ε,w)) (analyticAt_const.prod analyticAt_id)).differentiableAt

private theorem storedJointOverlapContactAtlas (hPull : T_9_7_stored_normalized_overlap_contact_pullback_v1)
    {k : ℕ} (base : Set (GenerationParam k)) (p : GenerationParam k) (hp : p ∈ base)
    (s : ℝ) (hs : 0 ≤ s) (P : GenerationPresentation) (Λ : ℂ → ℂ)
    (D : GenerationDomains) (Y : GenerationParam k → ℂ → StoredRayTuple ℂ)
    (S : ℂ → RayTuple K5Chart) (g : ℂ → MetricField) (F : ℂ → Point → Matrix Index Index ℂ)
    (γ : ℂ → Point → Point → ℂ → Point) (A : ℂ → Point → Point → ℂ → Matrix (Fin 6) (Fin 6) ℂ)
    (ρ R K T : ℝ) (dom : HasCommonSkyBuffer D) (reg : ∀ q, StoredRayAnalyticOn base s D Y q)
    (flow : ∀ᶠ ε in 𝓝 (0 : ℂ), IsHitFlowData (g ε) (F ε) (γ ε) ρ R K T ∧
      IsHitTransition (F ε) (γ ε) T R P.physicalChart
        (hitTransition (F ε) (γ ε) T R P.physicalChart)) :
    let physical := fun ε => generationRayTupleWithFrame P (Λ ε) (g ε) (F ε) (γ ε) (A ε) R T
    (∀ᶠ ε in 𝓝 (0 : ℂ), IsPrescribedMoser P (generationRayForms (physical ε)) D (Y p ε) ∧
      IsLaunchChartNormalization P D (Y p ε) (physical ε) (S ε) ∧ IsStoredRayGeometry D (Y p ε) (S ε)) →
    ∀ (i j : K5Chart) (z : P9Pt),
    (∀ᶠ u : ℂ × P9Pt in 𝓝 (0,z), u.2 ∈ (S u.1).2.1 i j ∧
      u.2 ∈ bufferedConjugatedOverlap D (Y p u.1) (physical u.1) i j) →
    AnalyticAt ℂ (fun u : ℂ × P9Pt => (physical u.1).2.2.1 i j u.2)
      (0,storedMoser (Y p 0) i false z) →
    let Q := fun u : ℂ × P9Pt => storedPoint (Y p u.1) i j u.2
    let c := fun u : ℂ × P9Pt => Y p u.1 (.multiplier i j false) u.2
    AnalyticAt ℂ Q (0,z) ∧ AnalyticAt ℂ c (0,z) ∧
      ∀ᶠ u : ℂ × P9Pt in 𝓝 (0,z),
        (S u.1).2.2.1 i j u.2 = Q u ∧ c u ≠ 0 ∧
        ∀ v : P9Pt,
          k5AlphaCLM (Q u) (fderiv ℂ (fun w => Q (u.1,w)) u.2 v) =
            c u * k5AlphaCLM u.2 v := by
  intro physical norm i j z near transition Q c
  let Mi := moserAtAmplitude (Y p) i false
  let Mj := moserAtAmplitude (Y p) j false
  have good := actualOverlapCore norm.self_of_nhds.2.2 i j z near.self_of_nhds.1
  have hdom := dom
  obtain ⟨_,_,_,_,_,forward,_,_,⟨_,_,parents⟩⟩ := hdom
  have ins (v : P9Pt) : AnalyticAt ℂ (fun u : ℂ × P9Pt => (p,u)) (0,v) :=
    analyticAt_const.prod analyticAt_id
  have aQ : AnalyticAt ℂ Q (0,z) := by
    apply AnalyticAt.pi
    intro q
    exact ((reg (.contact i j q)) (p,0,z) ⟨hp,mem_closedBall_self hs,
      (parents _).2.2.1 (good.1 q)⟩).comp (f := fun u : ℂ × P9Pt => (p,u)) (ins z)
  have ac : AnalyticAt ℂ c (0,z) :=
    ((reg (.multiplier i j false)) (p,0,z) ⟨hp,mem_closedBall_self hs,
      (parents _).2.2.1 (good.2.1 false)⟩).comp (f := fun u : ℂ × P9Pt => (p,u)) (ins z)
  have aForward (l : K5Chart) (v : P9Pt) (hv : v ∈ D.chart l) :
      AnalyticAt ℂ (moserAtAmplitude (Y p) l false) (0,v) := by
    apply AnalyticAt.pi
    intro q
    exact ((reg (.moser l false q)) (p,0,v) ⟨hp,mem_closedBall_self hs,
      (parents _).2.2.1 (forward l q hv)⟩).comp (f := fun u : ℂ × P9Pt => (p,u)) (ins v)
  have ai : AnalyticAt ℂ Mi (0,z) := aForward i z near.self_of_nhds.2.1
  have qChart : Q (0,z) ∈ D.chart j := by
    change storedPoint (Y p 0) i j z ∈ D.chart j
    rw [←good.2.2.1]
    exact good.2.2.2.1
  have aj : AnalyticAt ℂ Mj (0,Q (0,z)) := aForward j (Q (0,z)) qChart
  have mid := (analyticAt_fst.prod ai).continuousAt.tendsto.eventually transition.eventually_analyticAt
  have out := (analyticAt_fst.prod aQ).continuousAt.tendsto.eventually aj.eventually_analyticAt
  refine ⟨aQ, ac, ?_⟩
  filter_upwards [ai.eventually_analyticAt,mid,out,continuous_fst.continuousAt.tendsto.eventually norm,
    continuous_fst.continuousAt.tendsto.eventually flow,near.eventually_nhds] with u hi hm hj n f ou
  have loc := actualOverlapCore n.2.2 i j u.2 ou.self_of_nhds.1
  have vert : ContinuousAt (fun w : P9Pt => (u.1,w)) u.2 := continuousAt_const.prodMk continuousAt_id
  have target : DifferentiableAt ℂ (storedMoser (Y p u.1) j false) ((S u.1).2.2.1 i j u.2) :=
    loc.2.2.1.symm ▸ spatialDiffAt hj
  exact ⟨loc.2.2.1, loc.2.2.2.2, hPull P (Λ u.1) (g u.1) (F u.1)
    (γ u.1) (A u.1) f.1 f.2 D (Y p u.1) (S u.1) n.1 n.2.1 n.2.2 i j u.2
    (vert.tendsto.eventually ou) (spatialDiffAt hi) (spatialDiffAt hm) target⟩

theorem S_9_7_stored_joint_overlap_contact_atlas_v1_v1
    (hPull : T_9_7_stored_normalized_overlap_contact_pullback_v1) : T_9_7_stored_joint_overlap_contact_atlas_v1 := by
  intro k base p hp s hs P Λ D Y S g F γ A ρ R K T dom reg flow
  exact @storedJointOverlapContactAtlas hPull k base p hp s hs P Λ D Y S g F γ A ρ R K T dom reg flow

end ProjectiveTwistorEinsteinGerms.Cards
