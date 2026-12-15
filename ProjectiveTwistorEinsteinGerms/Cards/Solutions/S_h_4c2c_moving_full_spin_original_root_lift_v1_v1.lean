module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_moving_full_spin_original_root_lift_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_moving_full_spin_finite_operator_lift_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_moving_retained_incidence_root_atlas_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2b_intrinsic_moving_quantized_sky_cover_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set

theorem S_h_4c2c_moving_full_spin_original_root_lift_v1_v1
    (hMoving : T_h_4c2c_moving_full_spin_finite_operator_lift_v1)
    (hAtlas : T_h_4c2c_moving_retained_incidence_root_atlas_v1)
    (hSky : T_h_4c2b_intrinsic_moving_quantized_sky_cover_v1) :
    T_h_4c2c_moving_full_spin_original_root_lift_v1 := by
  intro Lam ι κ α₀ β₀ α β fα fβ O1 O2 rho E phi psi h A hO1 hO2 C D hArrow hNearY hClockY
    oldS oldT parent1 U parent2 V hU hCovS hV hVU hCovT hCovY
  obtain ⟨m,n,p₁,p₂,c₁,c₂,r₁,r₂,R1,R2,H,k,hU1,hU2,hCov1,hCov2,hCov2Y,hBase,hPhysical,
    hQuant,hNear1,hNear2,hRef1,hRef2,hClock,T,hUnits,hCone,hGlue⟩ :=
    hMoving Lam ι κ α₀ β₀ O1 O2 rho E phi psi h A hO1 hO2 hArrow hNearY hClockY
      parent1 U parent2 V hU hCovS hV hVU hCovT hCovY
  let ref1 := parent1 ∘ p₁
  let ref2 := parent2 ∘ p₂
  have hSource := (hSky.1 O1 hO1).self_of_nhds
  obtain ⟨Cs,hiS,hVS,hXS,hFlatS,hFramesS,hStandardS,hReadS,hSmallS⟩ :=
    hAtlas ref1 (fun _ => (0 : MPt)) oldS.atlas rfl hO1 hSource oldS.standard
      oldS.rootAnalytic oldS.canonical oldS.canonicalBase
      (fun n q _ => oldS.cover (O1.modPatch (ref1 n)).1 (O1.modPatch (ref1 n)).2 (q 0,q 1))
  obtain ⟨Ct,hiT,hVT,hXT,hFlatT,hFramesT,hStandardT,hReadT,hSmallT⟩ :=
    hAtlas ref2 (fun _ => h.base 0) oldT.atlas rfl hO2 hNearY oldT.standard
      oldT.rootAnalytic oldT.canonical oldT.canonicalBase
      (fun n q _ => oldT.cover (O2.modPatch (ref2 n)).1 (O2.modPatch (ref2 n)).2 (q 0,q 1))
  have hAnchS : h4AnchoredEndpointRootV1 (C := oldS) ref1 Cs := by
    refine ⟨hiS,hVS,hXS,hFlatS,hFramesS,hStandardS,?_⟩
    intro n a s hs p q hp hq hx hχ v w he
    have hEta : (h1ProjectiveAngleV1 p 0,h1ProjectiveAngleV1 p 1) = p.1 := by
      rcases p with ⟨⟨u,v₀⟩,t⟩
      rfl
    simpa only [hEta] using hReadS n a s hs p q hp hq hx hχ v w he
  have hAnchT : h4AnchoredEndpointRootV1 (C := oldT) ref2 Ct := by
    refine ⟨hiT,hVT,hXT,hFlatT,hFramesT,hStandardT,?_⟩
    intro n a s hs p q hp hq hx hχ v w he
    have hEta : (h1ProjectiveAngleV1 p 0,h1ProjectiveAngleV1 p 1) = p.1 := by
      rcases p with ⟨⟨u,v₀⟩,t⟩
      rfl
    simpa only [hEta] using hReadT n a s hs p q hp hq hx hχ v w he
  refine ⟨m,n,p₁,p₂,c₁,c₂,r₁,r₂,R1,R2,H,k,hU1,hU2,hCov1,hCov2,hCov2Y,hBase,hPhysical,
    hQuant,hNear1,hNear2,hRef1,hRef2,hClock,T,hUnits,hCone,Cs,Ct,hAnchS,hAnchT,?_⟩
  apply hGlue (Fin m × α) (Fin n × β) (fun _ => 0) (fun _ => h.base 0) Cs Ct rfl rfl
  · intro a ha W hWo hW
    exact hSmallS a.1 a.2 0 ha W hWo hW
  · intro a ha W hWo hW
    exact hSmallT a.1 a.2 0 ha W hWo hW
  · intro a q hq
    exact ⟨⟨a,rfl⟩,hRef1.self_of_nhds.2.2.1 a hq⟩
  · intro a q hq
    exact ⟨⟨a,rfl⟩,hRef2.self_of_nhds.2.2.1 a hq⟩
  · rw [hFlatS]
    exact oldS.reference
  · rw [hFlatT]
    exact oldT.reference

end ProjectiveTwistorEinsteinGerms.Cards

end
