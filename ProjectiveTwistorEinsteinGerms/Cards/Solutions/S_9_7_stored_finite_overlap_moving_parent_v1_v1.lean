module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_stored_finite_overlap_moving_parent_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_actual_moser_inverse_data
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_stored_overlap_germ_of_marked_seed

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology

private theorem markedSeed {D : GenerationDomains} {Y : ℂ → StoredRayTuple ℂ}
    {S : ℂ → RayTuple K5Chart} (dom : HasCommonSkyBuffer D)
    (center : ∀ᶠ ε in 𝓝 (0 : ℂ), IsActualCentralStorage D (Y ε) (S ε))
    (i j : K5Chart) (z : P9Pt) (hz : CompactModelSkyOverlap i j z) :
    ∀ᶠ ε in 𝓝 (0 : ℂ), z ∈ (S ε).2.1 i j := by
  have model : ModelSkyOverlap D i j z :=
    ⟨⟨hz.1.1, hz.1.2.1.trans_lt dom.2.1, hz.1.2.2.trans_lt dom.2.1⟩, hz.2.1,
      ⟨hz.2.2.1, hz.2.2.2.1.trans_lt dom.2.1, hz.2.2.2.2.trans_lt dom.2.1⟩⟩
  filter_upwards [center] with ε hc
  generalize S ε = T at hc ⊢
  rcases T with ⟨_,_,_,_,_,_,_,_,_,_,_⟩
  exact (hc.2.2.2.2.2.2 i j z model).1

theorem S_9_7_stored_finite_overlap_moving_parent_v1_v1
    (hMoser : T_6_3_actual_moser_inverse_data)
    (hSeed : T_6_3_stored_overlap_germ_of_marked_seed) :
    T_9_7_stored_finite_overlap_moving_parent_v1 := by
  intro P D Y R S i j z Z hD hReg hStored hz w v φ good hPhys hΦ0 hA hZ hZ0
  let base : Set (GenerationParam 0) := Set.univ
  let Yf : GenerationParam 0 → ℂ → StoredRayTuple ℂ := fun _ => Y
  have hGeoms := hStored.mono fun _ h => And.intro h.1 (And.intro h.2.1 h.2.2.1)
  have hCenter := hStored.mono fun _ h => h.2.2.2
  have hMos := hStored.mono fun _ h => h.1
  have hMdata (k : K5Chart) (x : P9Pt) (hx : CompactModelSky x) :=
    hMoser base 0 (Set.mem_univ _) 0 le_rfl P D Yf R S hD hReg
      hCenter.self_of_nhds hStored.self_of_nhds.2.2.1 hMos k x hx
  have hSrc := hMdata i z hz.1
  have hTgt := hMdata j (k5Transition i j z) hz.2.2
  let f := fun p : ℂ × P9Pt => (p.1, moserAtAmplitude Y i false p)
  have h0 : f (0, z) = (0, w) := Prod.ext rfl hSrc.1
  have hAf : AnalyticAt ℂ f (0, z) := analyticAt_fst.prod hSrc.2.1
  have hTf := hAf.continuousAt.tendsto
  rw [h0] at hTf
  have hAfφ := hA
  change AnalyticAt ℂ φ (0, w) at hAfφ
  rw [← h0] at hAfφ
  have hNear : ∀ᶠ p in 𝓝 (0, z), good p :=
    hSeed base 0 (Set.mem_univ _) 0 le_rfl P D Yf R S hD hReg hCenter.self_of_nhds
      hGeoms i j z hz (markedSeed hD hCenter i j z hz)
      (hTf.eventually hPhys) ((congrArg φ h0).trans hΦ0) (hAfφ.comp hAf)
  have hMove : Tendsto (fun p : ℂ × P9Pt => (p.1, Z p)) (𝓝 (0, z)) (𝓝 (0, z)) := by
    have hT : ContinuousAt (fun p : ℂ × P9Pt => (p.1, Z p)) (0, z) :=
      continuousAt_fst.prodMk hZ
    have hT' := hT.tendsto
    simpa only [hZ0] using hT'
  exact ⟨hTgt.2.2.1, hNear, hMove.eventually hNear⟩

end ProjectiveTwistorEinsteinGerms.Cards

end
