module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_ray_comparison_point_unique
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_ray_comparison_kodaira
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_projective_kodaira_injective
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_kodaira_line_section
public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Filter Set Metric
open scoped Topology

private theorem comparison_point_symm {ι : Type} {U O φ}
    (hA : IsHoloAtlas (ι := ι) 5 U O φ) {p q}
    (h : AtlasSame O φ p q) : AtlasSame O φ q p := by
  obtain ⟨hm,he⟩ := h
  exact ⟨he ▸ hA.2.2.2.2.1 _ _ hm,he ▸ hA.2.2.2.2.2.1 _ _ _ hm⟩

private theorem comparison_point_trans {ι : Type} {U O φ}
    (hA : IsHoloAtlas (ι := ι) 5 U O φ) {p q r}
    (h : AtlasSame O φ p q) (g : AtlasSame O φ q r) : AtlasSame O φ p r := by
  obtain ⟨hm,he⟩ := h
  obtain ⟨hg,hf⟩ := g
  obtain ⟨hmem,hco⟩ := hA.2.2.2.2.2.2.1 _ _ _ _ hm (by rwa [he])
  exact ⟨hmem,hco.symm.trans (by rwa [he])⟩

private theorem comparison_base_surj (ψ : MPt → MPt)
    (hA : AnalyticAt ℂ ψ 0) (hD : HasFDerivAt ψ (ContinuousLinearMap.id ℂ MPt) 0) :
    ∀ᶠ x in 𝓝 (0 : MPt), Function.Surjective (fderiv ℂ ψ x) := by
  have hc : ContDiffAt ℂ 1 ψ 0 := hA.contDiffAt
  have hd := hc.continuousAt_fderiv (by decide)
  have h0 : fderiv ℂ ψ (0 : MPt) ∈ ball (ContinuousLinearMap.id ℂ MPt) 1 := by
    rw [hD.fderiv]
    exact mem_ball_self zero_lt_one
  have hN : ∀ᶠ x in 𝓝 (0 : MPt), fderiv ℂ ψ x ∈ ball (ContinuousLinearMap.id ℂ MPt) 1 :=
    hd.tendsto.eventually (isOpen_ball.mem_nhds h0)
  filter_upwards [hN] with x hx
  let D := fderiv ℂ ψ x
  change Function.Surjective D.toLinearMap
  apply LinearMap.surjective_of_injective
  rw [injective_iff_map_eq_zero]
  intro v hv
  have hv₀ : D v = 0 := hv
  by_contra hne
  have hp : 0 < ‖v‖ := norm_pos_iff.mpr hne
  have hn : ‖D - ContinuousLinearMap.id ℂ MPt‖ < 1 := mem_ball_iff_norm.mp hx
  have hOp := (D - ContinuousLinearMap.id ℂ MPt).le_opNorm v
  change ‖D v - v‖ ≤ ‖D - ContinuousLinearMap.id ℂ MPt‖ * ‖v‖ at hOp
  rw [hv₀,zero_sub,norm_neg] at hOp
  exact (not_lt_of_ge hOp) (by simpa only [one_mul] using mul_lt_mul_of_pos_right hn hp)

theorem S_4_3_ray_comparison_point_unique_v1 (hKodaira : T_4_3_ray_comparison_kodaira)
    (hInj : T_4_3_projective_kodaira_injective) (hLine : T_4_3_kodaira_line_section) :
    T_4_3_ray_comparison_point_unique := by
  intro Λ ι κ S S' h₁ h₂ hS hS' hC₁ hC₂ hBase
  have hk₁ := hKodaira Λ ι κ S S' h₁ hS hS' hC₁
  have hk₂ := hKodaira Λ ι κ S S' h₂ hS hS' hC₂
  rcases S with ⟨U,O,φ,α,c,Q,G,H,I,Y,T⟩
  rcases S' with ⟨U',O',φ',α',c',Q',G',H',I',Y',T'⟩
  rcases h₁ with ⟨ψ₁,V₁,W₁,f₁,g₁,B₁⟩
  rcases h₂ with ⟨ψ₂,V₂,W₂,f₂,g₂,B₂⟩
  change IsRayObject Λ U O φ α c Q G H I Y T at hS
  change IsRayObject Λ U' O' φ' α' c' Q' G' H' I' Y' T' at hS'
  have hSrc := hS.1.1
  have hTgt := hS'.1.1
  have ha := hSrc.1
  have hb := hTgt.1
  change ψ₁ =ᶠ[𝓝 (0 : MPt)] ψ₂ at hBase
  rcases hC₁ with ⟨hA₁,h0₁,hD₁,_,_,hf₁,_,_,_,_,hMap₁,_,_,_⟩
  rcases hC₂ with ⟨_,_,_,_,_,hf₂,_,_,_,_,hMap₂,_,_,_⟩
  have hΨ : Tendsto ψ₁ (𝓝 (0 : MPt)) (𝓝 (0 : MPt)) := by
    simpa only [h0₁] using hA₁.continuousAt.tendsto
  have hT := hΨ.eventually hTgt.2.2.2
  filter_upwards [hk₁,hk₂,hBase.eventually_nhds,comparison_base_surj ψ₁ hA₁ hD₁,hT,
    hLine ι U O φ α c Q hSrc,hMap₁,hMap₂] with x hK₁ hK₂ hBx hSur hSky hL hm₁ hm₂ a b z
  change ψ₁ =ᶠ[𝓝 x] ψ₂ at hBx
  obtain ⟨r₁,s₁,hs₁⟩ := hm₁
  obtain ⟨r₂,s₂,hs₂⟩ := hm₂
  let t₁ := Q' (ψ₁ x) (r₁ a z.1).1 (s₁ b z.2).1 ((r₁ a z.1).2,(s₁ b z.2).2)
  let t₂ := Q' (ψ₂ x) (r₂ a z.1).1 (s₂ b z.2).1 ((r₂ a z.1).2,(s₂ b z.2).2)
  have hMaps₁ : AtlasMapsTo O φ O' φ' V₁ f₁ (Q x a b z) t₁ := hs₁ a b z
  have hMaps₂ : AtlasMapsTo O φ O' φ' V₂ f₂ (Q x a b z) t₂ := hs₂ a b z
  have hSome : ∃ q, AtlasMapsTo O φ O' φ' V₁ f₁ (Q x a b z) q := ⟨t₁,hMaps₁⟩
  obtain ⟨p₁,hR₁,hV₁,_⟩ := hMaps₁
  obtain ⟨p₂,hR₂,hV₂,_⟩ := hMaps₂
  have hCoord₁ : atlasCoord φ (Q x a b z) p₁.1 = p₁.2 := hR₁.2
  have hCoord₂ : atlasCoord φ (Q x a b z) p₂.1 = p₂.2 := hR₂.2
  obtain ⟨a₁,b₁,z₁,j₁,μ₁,hp₁,hj₁,hμ₁,he₁⟩ := hK₁ a b z p₁.1 hR₁.1
    (by rw [hCoord₁]; exact hV₁)
  obtain ⟨a₂,b₂,z₂,j₂,μ₂,hp₂,hj₂,_,he₂⟩ := hK₂ a b z p₂.1 hR₂.1
    (by rw [hCoord₂]; exact hV₂)
  have hE₁ : (p₁.1,atlasCoord φ (Q x a b z) p₁.1) = p₁ := Prod.ext rfl hCoord₁
  have hE₂ : (p₂.1,atlasCoord φ (Q x a b z) p₂.1) = p₂ := Prod.ext rfl hCoord₂
  rw [hE₁] at hp₁
  rw [hE₂,← hBx.self_of_nhds] at hp₂
  rw [← hBx.self_of_nhds] at hj₂
  rw [← hBx.fderiv_eq,← hBx.self_of_nhds] at he₂
  let τ := c p₁.1 p₂.1 (atlasCoord φ (Q x a b z) p₁.1)
  have hRel (v : MPt) : skyKod φ' α' Q' (ψ₁ x) v a₂ b₂ z₂ j₂ =
      ((μ₂ * τ) / μ₁) * skyKod φ' α' Q' (ψ₁ x) v a₁ b₁ z₁ j₁ := by
    obtain ⟨u,rfl⟩ := hSur v
    have hs : skyKod φ α Q x u a b z p₂.1 = τ * skyKod φ α Q x u a b z p₁.1 :=
      (hL u).2.1 a b z p₁.1 p₂.1 hR₁.1 hR₂.1
    rw [he₂,he₁,hs,← mul_assoc ((μ₂ * τ) / μ₁) μ₁,div_mul_cancel₀ _ hμ₁,mul_assoc]
  have hQeq := hInj κ O' φ' α' c' Q' (ψ₁ x) hSky a₂ b₂ z₂ a₁ b₁ z₁ j₂ j₁ hj₂ hj₁ _ hRel
  have hF : AtlasSame O' φ' (f₁ p₁) (f₂ p₂) := comparison_point_trans hb hp₁
    (comparison_point_trans hb (comparison_point_symm hb hQeq) (comparison_point_symm hb hp₂))
  refine ⟨hSome,fun q => ⟨?_,?_⟩⟩
  · rintro ⟨p,hp,hV,hq⟩
    have hp₀ := comparison_point_trans ha (comparison_point_symm ha hR₁) hp
    have hfp := hf₁.1 p₁ p hV₁ hV hp₀
    exact ⟨p₂,hR₂,hV₂,comparison_point_trans hb (comparison_point_symm hb hF)
      (comparison_point_trans hb hfp hq)⟩
  · rintro ⟨p,hp,hV,hq⟩
    have hp₀ := comparison_point_trans ha (comparison_point_symm ha hR₂) hp
    have hfp := hf₂.1 p₂ p hV₂ hV hp₀
    exact ⟨p₁,hR₁,hV₁,comparison_point_trans hb hF (comparison_point_trans hb hfp hq)⟩

end ProjectiveTwistorEinsteinGerms.Cards
