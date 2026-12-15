module
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_spin_sky_compact_homeomorph
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_sky_open_presentation
@[expose] public section
namespace ProjectiveTwistorEinsteinGerms.Cards
open Set Metric

theorem S_4_2_spin_sky_compact_homeomorph_v1 (charts : T_4_2_sky_open_presentation) :
    T_4_2_spin_sky_compact_homeomorph := by
  classical
  obtain ⟨ident,continuousCharts,surj,_⟩ := charts
  have normalized (a : Bool) (w : ℂ) : ∃ b v, P1Same a w b v ∧ ‖v‖ ≤ 1 := by
    by_cases h : ‖w‖ ≤ 1
    · exact ⟨a,w,Or.inl ⟨rfl,rfl⟩,h⟩
    · refine ⟨!a,w⁻¹,Or.inr ⟨by cases a <;> decide,fun hz => h (by simp [hz]),rfl⟩,?_⟩
      rw [norm_inv]
      exact inv_le_one_of_one_le₀ (not_le.mp h).le
  let K := closedBall (0 : ℂ) 1 ×ˢ closedBall (0 : ℂ) 1
  have compactK : IsCompact K := (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  have union : (⋃ c : Bool × Bool, skySpinChart c.1 c.2 '' K) = univ := by
    apply eq_univ_of_forall
    intro q
    obtain ⟨a,b,z,rfl⟩ := surj q
    obtain ⟨a',v,ha,hv⟩ := normalized a z.1
    obtain ⟨b',w,hb,hw⟩ := normalized b z.2
    refine mem_iUnion.mpr ⟨(a',b'),(v,w),⟨?_,?_⟩,((ident _ _ _ _ _ _).mpr ⟨ha,hb⟩).symm⟩
    · simpa only [mem_closedBall,dist_zero_right] using hv
    · simpa only [mem_closedBall,dist_zero_right] using hw
  have compactSky : IsCompact (univ : Set SkySpinPoint) := union ▸
    isCompact_iUnion (fun c : Bool × Bool => compactK.image (continuousCharts c.1 c.2))
  refine ⟨compactSky,?_⟩
  intro Y topo haus f cont onto equivRel
  let : CompactSpace SkySpinPoint := ⟨compactSky⟩
  let g : SkySpinPoint → Y := Quotient.lift (fun p => f p.1.1 p.1.2 p.2)
    (fun _ _ h => (equivRel _ _ _ _ _ _).mpr h)
  have hg : Continuous g := continuous_def.mpr fun V hV a b => hV.preimage (cont a b)
  have inj : Function.Injective g := by
    intro q r h
    obtain ⟨a,b,z,rfl⟩ := surj q
    obtain ⟨a',b',z',rfl⟩ := surj r
    exact (ident _ _ _ _ _ _).mpr ((equivRel _ _ _ _ _ _).mp h)
  have sg : Function.Surjective g := by
    intro y
    obtain ⟨a,b,z,h⟩ := onto y
    exact ⟨skySpinChart a b z,h⟩
  exact ⟨(Equiv.ofBijective g ⟨inj,sg⟩).toHomeomorphOfContinuousClosed hg hg.isClosedMap,
    fun _ _ _ => rfl⟩
end ProjectiveTwistorEinsteinGerms.Cards
