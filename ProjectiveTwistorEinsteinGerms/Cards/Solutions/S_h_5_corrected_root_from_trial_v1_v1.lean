module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_5_corrected_root_from_trial_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_9_to_launch_forgetful_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_analytic_six_component_comparison_v1

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Set Filter
open scoped Topology

theorem S_h_5_corrected_root_from_trial_v1_v1
    (hForget : T_5_9_to_launch_forgetful_v1)
    (hCompare : T_6_3_analytic_six_component_comparison_v1) :
    T_h_5_corrected_root_from_trial_v1 := by
  intro k P a E F W B hP hA hFixed hW hFull hSix hB hSame hExecuted p hp N M σB χB gB
  have hCore : HasFiniteSixComponentSectionProlongationCore P a E F := by
    intro n q hq
    obtain ⟨L,A,S,Y,hWit,_⟩ := hSix n q hq
    exact ⟨L,A,S,Y,hWit⟩
  obtain ⟨L,A,S,Y,hWitness,hPush⟩ := hSix M p hp.1
  refine ⟨hExecuted p hp.1 N,L,A,S,Y,hWitness,hPush,?_,?_⟩
  · intro s x hx
    obtain ⟨J,_,_,hAgree,_,_,_,_,_⟩ := hSame
    obtain ⟨V,_,hCover,hSub,hEqual⟩ := hAgree.1 M s
    have hV := hCover (show (p,x) ∈ storedJetComparisonBase F B ×ˢ StoredSkyCore s from ⟨hp,hx⟩)
    have hJoint := (hSub hV).1
    have hDom := ((hFull.2.1 M s).2.2 (p,x) hJoint).2
    exact ⟨hWitness.2.2.2.2.2.2.2.2.2.2.1 s x hDom,
      (hEqual hV).symm.trans (hAgree.2 M p hp s x (hSub hV).2.2)⟩
  · have hLaunch := hForget.1 P k a E hFixed
    obtain ⟨rF,hF,hFdom,hFB,hJet⟩ :=
      (hCompare.2 hP hA hLaunch hW hFull hCore hB hSame).1 p hp M L A S Y hWitness
    obtain ⟨rB,hBpos,_,hExact,_⟩ := (hCompare.1 hP hA hW hB).1 p hp.2
    let r := min rF rB
    refine ⟨r,lt_min hF hBpos,(min_le_left _ _).trans hFdom,(min_le_left _ _).trans hFB,
      fun ε hε => (hExact ε hε).1,?_⟩
    intro x hx σF gF
    have hxF := Metric.ball_subset_ball (show r ≤ rF from min_le_left _ _) hx
    have hxB := Metric.ball_subset_ball (show r ≤ rB from min_le_right _ _) hx
    obtain ⟨_,hWhole,hRoots,_,hSum⟩ := hJet x hxF
    refine ⟨hRoots.2.1,hRoots.1,fun q => (hWhole q).1,?_,fun q => (hSum q).1⟩
    intro ε hε
    have hSec := (hExact ε hε).2.1 x hxB
    exact ⟨hSec.1,hSec.2.2.2.2.1⟩

end ProjectiveTwistorEinsteinGerms.Cards
end
