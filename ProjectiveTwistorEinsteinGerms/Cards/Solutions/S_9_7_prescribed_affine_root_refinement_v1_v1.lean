module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_prescribed_affine_root_refinement_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c1a_cal_restrict_and_comp_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_prescribed_sky_frame_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology

theorem S_9_7_prescribed_affine_root_refinement_v1_v1
    (hRestrict : T_h_4c1a_cal_restrict_and_comp_v1) (hFrame : T_9_7_prescribed_sky_frame_v1) :
    T_9_7_prescribed_affine_root_refinement_v1 := by
  classical
  intro Lam C V hC hDarb hV hCov0
  let n := Fintype.card (K5Chart × P1P1Chart)
  let e : Fin n ≃ K5Chart × P1P1Chart := (Fintype.equivFin _).symm
  let ref : Fin n → K5Chart := fun a => (e a).1
  let modPatch : Fin n → P1P1Chart := fun a => (e a).2
  let U' := fun a : Fin n => V (ref a)
  have hLift (i : K5Chart) (σ : P1P1Chart) :
      ref (e.symm (i, σ)) = i ∧ modPatch (e.symm (i, σ)) = σ := by simp [ref, modPatch]
  have hCov' (b c : Bool) (q : ℂ × ℂ) :
      ∃ a : Fin n, AtlasInChart C.O (C.Q 0 b c q) (ref a) ∧
        atlasCoord C.phi (C.Q 0 b c q) (ref a) ∈ U' a := by
    obtain ⟨i, hi, hq⟩ := hCov0 b c q
    exact ⟨e.symm (i, (b, c)), by simpa only [(hLift i (b, c)).1] using hi,
      by simpa only [U', (hLift i (b, c)).1] using hq⟩
  obtain ⟨C', h_to, h_from, W, hC', hDarb', hU', hO', hPhi, hAlpha, hUnit, hShift, hTau,
    hRoot, hSquare, hWn, hWo, hCov, _, hToB, hFromB, _, _, _, hTo, hFrom, hCo1, hCo2⟩ :=
    hRestrict.1 Lam K5Chart (Fin n) C ref U' hC (fun a => (hV (ref a)).1) (fun a => (hV (ref a)).2) hCov'
  have hDarbC' := hDarb' hDarb
  have hPatchCov : ∀ x ∈ W, ∀ (b c : Bool) (q : ℂ × ℂ),
      ∃ a : Fin n, modPatch a = (b, c) ∧ AtlasInChart C'.O (C'.Q x b c q) a := by
    intro x hx b c q
    obtain ⟨a, ha, _⟩ := (hCov x hx b c q).1
    let a' := e.symm (ref a, (b, c))
    refine ⟨a', (hLift (ref a) (b, c)).2, ((hCov x hx b c q).2.2 a').2 ?_⟩
    exact (show AtlasInChart C.O (C.Q x b c q) (ref a') ∧
      atlasCoord C.phi (C.Q x b c q) (ref a') ∈ U' a' from by
        simpa only [U', a', (hLift (ref a) (b, c)).1] using ((hCov x hx b c q).2.2 a).1 ha)
  obtain ⟨skyFrame, W_sky, hSkyN, hSkyO, hSkyCover, hSkyAn, hSkyRoot⟩ :=
    hFrame Lam n C' hC' hDarbC' W hWo (mem_of_mem_nhds hWn) modPatch hPatchCov
  have hFin : h4IsCalibratedAffineFiniteRefinement C C' ref := by
    refine ⟨?_, ?_,
      fun a b y _ => ⟨congrFun (hPhi a b) y, congrFun (hUnit a b) y, congrFun (hShift a b) y⟩,
      fun a y _ => congrFun (hAlpha a) y, ?_, hRoot, hSquare⟩
    · intro a y hy
      rw [hU'] at hy
      exact (hV (ref a)).2 hy
    · intro a b y hy
      rw [hO' a b] at hy
      exact hy.1
    · filter_upwards [hWn] with x hx b c q
      exact ⟨(hCov x hx b c q).1, fun a ha => ⟨(hCov x hx b c q).2.1 a ha, hTau x b c q a⟩⟩
  exact ⟨n, C', ref, modPatch, skyFrame, W_sky, h_to, h_from, hC', hDarbC', hFin,
    fun a => congrFun hU' a, hO', hPhi, hUnit, hShift, hToB, hFromB, hTo, hFrom, hCo1, hCo2,
    hSkyN, hSkyO, hSkyCover, hSkyAn, hSkyRoot⟩

end ProjectiveTwistorEinsteinGerms.Cards

end
