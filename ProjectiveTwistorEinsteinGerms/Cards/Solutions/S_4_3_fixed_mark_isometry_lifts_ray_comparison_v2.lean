module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_fixed_mark_isometry_lifts_ray_comparison
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_ray_object_pullback
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_i_reconstruction
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_marked_einstein_germ_congr
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_b_ray_object_exists
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_ray_identification_onto
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_ray_common_target_comparison

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open ActualNonlinearMetricPullback Filter
open scoped Topology

theorem S_4_3_fixed_mark_isometry_lifts_ray_comparison_v2.rayRecovers_germ_congr {ι : Type} {S : RayTuple ι} {g g'}
    (hEq : g =ᶠ[𝓝 (0 : MPt)] g') (hRec : RayRecoversT S g') : RayRecoversT S g := by
  rcases S with ⟨_,O,φ,_,_,Q,G,H,I,Y,T⟩
  change RayRecovers O φ Q G H I Y T g' at hRec
  change RayRecovers O φ Q G H I Y T g
  obtain ⟨E,A,ιI,ξ,Hm,hF,hM⟩ := hRec
  exact ⟨E,A,ιI,ξ,Hm,hF,hEq.trans hM⟩

/-- Use a common canonical realization of `g`, comparing it with the source
and the reparametrized target. Unwinding the latter's base label gives the
original enriched comparison over `F`. -/
theorem S_4_3_fixed_mark_isometry_lifts_ray_comparison_v2
    (hRebase : T_4_3_ray_object_pullback) (hRecon : T_4_3_i_reconstruction)
    (hCongr : T_4_3_marked_einstein_germ_congr) (hCanonical : T_4_2_b_ray_object_exists)
    (hIdent : T_4_3_ray_identification_onto) (hJoin : T_4_3_ray_common_target_comparison) :
    T_4_3_fixed_mark_isometry_lifts_ray_comparison := by
  intro Λ ι hι S hS κ hκ S' hS' g g' hg hg' F hF
  obtain ⟨hFa,hF0,hFd,hIso⟩ := hF
  obtain ⟨hS'F,hRecF⟩ := hRebase Λ κ S' F hFa hF0 hFd hS'
  have hGF : RayRecoversT (rayBasePullback F S') g :=
    S_4_3_fixed_mark_isometry_lifts_ray_comparison_v2.rayRecovers_germ_congr hIso.symm (hRecF g' hg')
  obtain ⟨⟨g₀,hg₀,hE₀⟩,hUniq⟩ := hRecon Λ ι hι S hS
  have hE := hCongr Λ g g₀ (hUniq g g₀ hg hg₀) hE₀
  obtain ⟨ν,hν,R,hR,_,hCR⟩ := hCanonical Λ g hE
  obtain ⟨h₁,hC₁,hBase₁,hOnto₁⟩ := hIdent Λ ι hι S hS g hg ν hν R hR hCR
  obtain ⟨h₂,hC₂,hBase₂,hOnto₂⟩ :=
    hIdent Λ κ hκ (rayBasePullback F S') hS'F g hGF ν hν R hR hCR
  obtain ⟨h,hC,hBase⟩ := hJoin Λ ι κ ν S (rayBasePullback F S') R hS hS'F hR
    h₁ h₂ hC₁ hC₂ hBase₁ hBase₂ hOnto₁ hOnto₂
  rcases S with ⟨U,O,φ,α,c,Q,G,H,I,Y,T⟩
  rcases S' with ⟨U',O',φ',α',c',Q',G',H',I',Y',T'⟩
  rcases h with ⟨ψ,V,W,f,bk,B⟩
  change ψ =ᶠ[𝓝 (0 : MPt)] id at hBase
  change IsRayComparison U O φ α Q G H I Y T U' O' φ' α' (fun x => Q' (F x)) G' H' I' Y' T'
    ψ V W f bk B at hC
  obtain ⟨_,_,_,hV,hW,hf,hbk,hInv,hBack,hContact,hSky,hDiff,hTrans,hB⟩ := hC
  refine ⟨(F,V,W,f,bk,B),?_,EventuallyEq.rfl⟩
  change IsRayComparison U O φ α Q G H I Y T U' O' φ' α' Q' G' H' I' Y' T' F V W f bk B
  refine ⟨hFa,hF0,hFd,hV,(by simpa only [hF0] using hW),hf,hbk,hInv,hBack,hContact,?_,
    hDiff,hTrans,hB⟩
  filter_upwards [hSky,hBase] with x hx hb
  have hbx : ψ x = x := hb
  simpa only [hbx] using hx

end ProjectiveTwistorEinsteinGerms.Cards
