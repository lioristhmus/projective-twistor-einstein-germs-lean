module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_actual_moser_buffered_target_germ
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_actual_moser_inverse_data
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_analytic_local_right_of_left
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Filter

open scoped Topology

private theorem compactSkyChartAndCore {D : GenerationDomains} {Y : StoredRayTuple ℂ}
    {S : RayTuple K5Chart} (dom : HasCommonSkyBuffer D)
    (geom : IsStoredRayGeometry D Y S) (center : IsActualCentralStorage D Y S)
    (i : K5Chart) (z : P9Pt) (hz : CompactModelSky z) :
    z ∈ D.chart i ∧ ∀ q, generationFlatToPhysical z ∈ D.core (.moser i true q) := by
  obtain ⟨δ,hδ,tube⟩ := dom.2.2.2.2.1
  obtain ⟨⟨hz0,hz1,hz3⟩,hz2,hz4⟩ := hz
  have inside : z ∈ D.chart i := tube i ⟨by simpa only [hz0,norm_zero] using hδ,
    by simpa only [hz1,norm_zero] using hδ,by simpa only [hz3,norm_zero] using hδ,
    hz2.trans_lt dom.2.1,hz4.trans_lt dom.2.1⟩
  have sky : ModelSkyIn D z := ⟨⟨hz0,hz1,hz3⟩,hz2.trans_lt dom.2.1,hz4.trans_lt dom.2.1⟩
  rcases S with ⟨_,_,_,_,_,_,_,_,_,_,_⟩
  exact ⟨inside,(center.2.2.2.2.2.1 i z (geom.1 ▸ inside) sky).2.2.2⟩

/-- At a target of the marked sky, the inverse of the actual stored Moser
map is defined on its buffered parents, lands in its source chart and is a
right inverse on a joint amplitude and physical-coordinate neighborhood. -/
private theorem actualMoserBufferedTargetGerm (actualMoserInverseData : T_6_3_actual_moser_inverse_data) (analyticLocalRightOfLeft : T_6_3_analytic_local_right_of_left) {k : ℕ} (base : Set (GenerationParam k))
    (p : GenerationParam k) (hp : p ∈ base) (r : ℝ) (hr : 0 ≤ r)
    (P : GenerationPresentation) (D : GenerationDomains) (Y : GenerationParam k → ℂ → StoredRayTuple ℂ)
    (physical normalized : ℂ → RayTuple K5Chart) (dom : HasCommonSkyBuffer D)
    (reg : ∀ s, StoredRayAnalyticOn base r D Y s)
    (center : IsActualCentralStorage D (Y p 0) (normalized 0))
    (geom : IsStoredRayGeometry D (Y p 0) (normalized 0))
    (path : ∀ᶠ ε in 𝓝 (0 : ℂ),
      IsPrescribedMoser P (generationRayForms (physical ε)) D (Y p ε))
    (i : K5Chart) (z : P9Pt) (hz : CompactModelSky z) :
    let M := moserAtAmplitude (Y p) i false
    let J := moserAtAmplitude (Y p) i true
    ∀ᶠ u : ℂ × P9Pt in 𝓝 ((0 : ℂ), generationFlatToPhysical z),
      (∀ q, u.2 ∈ D.core (.moser i true q)) ∧
      J u ∈ D.chart i ∧ M (u.1, J u) = u.2 := by
  intro M J
  let w := generationFlatToPhysical z
  obtain ⟨hflat, aM, aJ, left⟩ :=
    actualMoserInverseData base p hp r hr P D Y physical normalized dom reg center geom path i z hz
  have ⟨chart, core⟩ := compactSkyChartAndCore dom geom center i z hz
  let F := fun u : ℂ × P9Pt => (u.1, M u)
  let H := fun u : ℂ × P9Pt => (u.1, J u)
  have anchor : F (0,z) = (0,w) := Prod.ext rfl hflat
  have landing : J (0,w) ∈ D.chart i := by
    rw [← show M (0,z) = w from hflat, show J (0,M (0,z)) = z from left.self_of_nhds]
    exact chart
  have right := analyticLocalRightOfLeft F H (0,z) (analyticAt_fst.prod aM)
    (show AnalyticAt ℂ H (F (0,z)) by rw [anchor]; exact analyticAt_fst.prod aJ)
    (left.mono fun u hu => Prod.ext rfl hu)
  rw [anchor] at right
  have retained : ∀ᶠ u : ℂ × P9Pt in 𝓝 ((0 : ℂ),w),
      ∀ q, u.2 ∈ D.core (.moser i true q) := by
    apply eventually_all.mpr
    intro q
    obtain ⟨_,_,ranges⟩ := dom.2.2.2.2.2.2.2.2
    exact continuous_snd.continuousAt.tendsto.eventually ((ranges _).2.1.mem_nhds (core q))
  filter_upwards [retained, aJ.continuousAt ((dom.2.2.2.1 i).mem_nhds landing),right]
    with u hu hc hi
  exact ⟨hu,hc,congrArg Prod.snd hi⟩

/-- The card `T_6_3_actual_moser_buffered_target_germ`. -/
theorem S_6_3_actual_moser_buffered_target_germ_v1
    (h1 : T_6_3_actual_moser_inverse_data)
    (h2 : T_6_3_analytic_local_right_of_left) :
    T_6_3_actual_moser_buffered_target_germ := by
  unfold T_6_3_actual_moser_buffered_target_germ
  intro k base p hp r hr P D Y physical normalized dom reg center geom path i z hz
  exact @actualMoserBufferedTargetGerm h1 h2 k base p hp r hr P D Y physical normalized dom reg center geom path i z hz

end ProjectiveTwistorEinsteinGerms.Cards
