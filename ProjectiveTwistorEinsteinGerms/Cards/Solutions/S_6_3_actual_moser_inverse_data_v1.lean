module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_actual_moser_inverse_data
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Filter Set

open scoped Topology

/-- Project the actual normalizer laws to a joint source neighborhood.
The marked source and target both belong to their correct chart domains. -/
private theorem actualMoserInverseData {k : ℕ} (base : Set (GenerationParam k))
    (p : GenerationParam k) (hp : p ∈ base) (r : ℝ) (hr : 0 ≤ r)
    (P : GenerationPresentation) (D : GenerationDomains) (W : GenerationParam k → ℂ → StoredRayTuple ℂ)
    (physical normalized : ℂ → RayTuple K5Chart) (dom : HasCommonSkyBuffer D)
    (reg : ∀ s, StoredRayAnalyticOn base r D W s)
    (center : IsActualCentralStorage D (W p 0) (normalized 0))
    (geom : IsStoredRayGeometry D (W p 0) (normalized 0))
    (path : ∀ᶠ s in 𝓝 (0:ℂ), IsPrescribedMoser P (generationRayForms (physical s)) D (W p s))
    (i : K5Chart) (z : P9Pt) (hz : CompactModelSky z) :
    let M := moserAtAmplitude (W p) i false
    let J := moserAtAmplitude (W p) i true
    let w := generationFlatToPhysical z
    M (0,z) = w ∧ AnalyticAt ℂ M (0,z) ∧ AnalyticAt ℂ J (0,w) ∧
    ∀ᶠ a in 𝓝 ((0:ℂ),z), J (a.1,M a) = a.2 := by
  intro M J w
  obtain ⟨_,hd,_,op,tube,inc,_,_,_,_,ranges⟩ := dom
  obtain ⟨δ,pos,tube⟩ := tube
  obtain ⟨⟨z0,z1,z3⟩,z2,z4⟩ := hz
  have inside : z ∈ D.chart i := tube i ⟨by simpa [z0] using pos, by simpa [z1] using pos,
    by simpa [z3] using pos,z2.trans_lt hd,z4.trans_lt hd⟩
  have sky : ModelSkyIn D z := ⟨⟨z0,z1,z3⟩,z2.trans_lt hd,z4.trans_lt hd⟩
  have mark : M (0,z) = w ∧ ∀ j, w ∈ D.core (.moser i true j) := by
    generalize normalized 0 = S at geom center
    rcases S with ⟨_,_,_,_,_,_,_,_,_,_,_⟩
    have a := center.2.2.2.2.2.1 i z (geom.1 ▸ inside) sky
    exact ⟨a.1,a.2.2.2⟩
  have analytic (inv : Bool) (v : P9Pt) (mem : ∀ j, v ∈ D.core (.moser i inv j)) :
      AnalyticAt ℂ (moserAtAmplitude (W p) i inv) (0,v) := by
    apply analyticAt_pi_iff.mpr
    intro j
    have h := (reg (.moser i inv j)) (p,0,v) ⟨hp,Metric.mem_closedBall_self hr,(ranges _).2.2.1 (mem j)⟩
    exact h.comp (f := fun a : ℂ × P9Pt => (p,a)) (analyticAt_const.prod analyticAt_id)
  refine ⟨mark.1,analytic false z (fun j => inc i j inside),analytic true w mark.2,?_⟩
  filter_upwards [(continuous_fst.continuousAt (x := ((0:ℂ),z))).tendsto.eventually path,
    (continuous_snd.continuousAt (x := ((0:ℂ),z))).tendsto.eventually ((op i).mem_nhds inside)] with a h ha
  obtain ⟨_,_,law⟩ := h
  exact (law i a.2 ha).2.2.1

/-- The card `T_6_3_actual_moser_inverse_data`. -/
theorem S_6_3_actual_moser_inverse_data_v1 :
    T_6_3_actual_moser_inverse_data := by
  unfold T_6_3_actual_moser_inverse_data
  intro k base p hp r hr P D W physical normalized dom reg center geom path i z hz
  exact @actualMoserInverseData k base p hp r hr P D W physical normalized dom reg center geom path i z hz

end ProjectiveTwistorEinsteinGerms.Cards
