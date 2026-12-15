module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4_pull_relative_sky_v6

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Filter Metric Set
open scoped Topology BigOperators Matrix Classical

set_option maxHeartbeats 1600000
set_option maxRecDepth 2200

theorem S_h_4_pull_relative_sky_v6_v1 : T_h_4_pull_relative_sky_v6 := by
  intro D E ι _ _ _ _ U B P O X f C ou sub an eq S
  let z := fun p : H1SkyHomogeneousPtV1 D => ((f p.1.1,p.1.2),p.2)
  have ca (p : D × (Fin 5 → ℂ)) (m : p.1 ∈ U) :
      AnalyticAt ℂ (fun q : D × (Fin 5 → ℂ) => (f q.1,q.2)) p :=
    ((an _ m).comp analyticAt_fst).prod analyticAt_snd
  have ca' (p : H1SkyHomogeneousPtV1 D) (m : p.1.1 ∈ U) :
      AnalyticAt ℂ z p :=
    by
      have s₁ : AnalyticAt ℂ (fun q : H1SkyHomogeneousPtV1 D => q.1) p := analyticAt_fst
      have s₂ : AnalyticAt ℂ (fun q : H1SkyHomogeneousPtV1 D => q.1.1) p :=
        (show AnalyticAt ℂ (@Prod.fst D MPt) p.1 from analyticAt_fst).comp s₁
      have s₃ : AnalyticAt ℂ (fun q : H1SkyHomogeneousPtV1 D => q.1.2) p :=
        (show AnalyticAt ℂ (@Prod.snd D MPt) p.1 from analyticAt_snd).comp s₁
      exact (((an _ m).comp_of_eq s₂ rfl).prod s₃).prod analyticAt_snd
  constructor
  · apply isOpen_iff_mem_nhds.mpr
    intro p hp
    have a : AnalyticAt ℂ (fun q : D × MPt => (f q.1,q.2)) p :=
      ((an _ hp.1).comp analyticAt_fst).prod analyticAt_snd
    exact (continuousAt_fst.eventually (ou.eventually_mem hp.1)).and
      (a.continuousAt.eventually (S.open_base.eventually_mem hp.2))
  · exact fun _ hp => ⟨hp.1,mem_univ _⟩
  · intro p hp
    rw [eq _ hp.1]
    exact S.atlas _ hp.2
  · intro p hp
    rw [eq _ hp.1]
    exact S.sky _ hp.2
  · intro p hp
    rw [eq _ hp.1]
    exact S.torsor _ hp.2
  · intro i j
    apply isOpen_iff_mem_nhds.mpr
    intro p hp
    have hm : (f p.1,p.2) ∈ h1RelativeContactOverlapV1 B O i j :=
      ⟨sub hp.1,by rw [← eq _ hp.1]; exact hp.2⟩
    filter_upwards [continuousAt_fst.eventually (ou.eventually_mem hp.1),
      (ca p hp.1).continuousAt.eventually ((S.overlap_open i j).eventually_mem hm)] with q hq h
    exact ⟨hq,by rw [eq _ hq]; exact h.2⟩
  · intro i j p hp
    have hm : (f p.1,p.2) ∈ h1RelativeContactOverlapV1 B O i j :=
      ⟨sub hp.1,by rw [← eq _ hp.1]; exact hp.2⟩
    apply ((S.transition_an i j _ hm).comp_of_eq (ca p hp.1) rfl).congr
    filter_upwards [continuousAt_fst.eventually (ou.eventually_mem hp.1)] with q hq
    simp only [Function.comp_apply,eq _ hq]
  · intro i p hp
    have hm : (f p.1,p.2) ∈ h1RelativeContactChartV1 B O i :=
      ⟨sub hp.1,by rw [← eq _ hp.1]; exact hp.2⟩
    apply ((S.alpha_an i _ hm).comp_of_eq (ca p hp.1) rfl).congr
    filter_upwards [continuousAt_fst.eventually (ou.eventually_mem hp.1)] with q hq
    simp only [Function.comp_apply,eq _ hq]
  · intro i j p hp
    have hm : (f p.1,p.2) ∈ h1RelativeContactOverlapV1 B O i j :=
      ⟨sub hp.1,by rw [← eq _ hp.1]; exact hp.2⟩
    apply ((S.shift_an i j _ hm).comp_of_eq (ca p hp.1) rfl).congr
    filter_upwards [continuousAt_fst.eventually (ou.eventually_mem hp.1)] with q hq
    simp only [Function.comp_apply,eq _ hq]
  · intro p hp a b
    obtain ⟨i,hi,ha⟩ := S.homogeneous_read (z p) hp.2 a b
    have ev : ∀ᶠ q : H1SkyHomogeneousPtV1 D in 𝓝 p, q.1.1 ∈ U :=
      (continuousAt_fst.comp continuousAt_fst).eventually (ou.eventually_mem hp.1)
    refine ⟨i,?_,?_⟩
    · filter_upwards [ev,(ca' p hp.1).continuousAt.eventually hi] with q hq h
      rw [eq _ hq]
      exact h
    · apply (ha.comp (ca' p hp.1)).congr
      filter_upwards [ev] with q hq
      simp only [Function.comp_apply,eq _ hq,z]
  · intro p hp a b y
    rw [eq _ hp.1]
    exact S.same_sky _ hp.2 a b y

end ProjectiveTwistorEinsteinGerms.Cards

end
