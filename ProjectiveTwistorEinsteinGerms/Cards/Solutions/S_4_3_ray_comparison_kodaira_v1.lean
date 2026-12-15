module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_ray_comparison_kodaira
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_incidence_angular_lift
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_compared_kodaira_chain
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_sky_coord_chart
public import Mathlib.Analysis.Calculus.FDeriv.Prod

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Filter Set
open scoped Topology

private theorem kodaira_comparison_symm {ι : Type} {U O φ}
    (ha : IsHoloAtlas (ι := ι) 5 U O φ) {p q}
    (h : AtlasSame O φ p q) : AtlasSame O φ q p := by
  obtain ⟨hm,he⟩ := h
  exact ⟨he ▸ ha.2.2.2.2.1 _ _ hm, he ▸ ha.2.2.2.2.2.1 _ _ _ hm⟩

private theorem kodaira_comparison_trans {ι : Type} {U O φ}
    (ha : IsHoloAtlas (ι := ι) 5 U O φ) {p q r}
    (h : AtlasSame O φ p q) (h' : AtlasSame O φ q r) : AtlasSame O φ p r := by
  obtain ⟨hm,he⟩ := h
  obtain ⟨hn,hf⟩ := h'
  obtain ⟨ho,hc⟩ := ha.2.2.2.2.2.2.1 _ _ _ _ hm (by rwa [he])
  exact ⟨ho,hc.symm.trans (by rwa [he])⟩

theorem S_4_3_ray_comparison_kodaira_v1 (hLift : T_4_3_incidence_angular_lift)
    (hChain : T_4_3_compared_kodaira_chain) (hChart : T_4_3_sky_coord_chart) :
    T_4_3_ray_comparison_kodaira := by
  intro Λ ι κ S S' h hS hS' hC
  rcases S with ⟨U,O,φ,α,c,Q,G,H,I,Y,T⟩
  rcases S' with ⟨U',O',φ',α',c',Q',G',H',I',Y',T'⟩
  rcases h with ⟨ψ,V,V',f,f',B⟩
  change IsRayObject Λ U O φ α c Q G H I Y T at hS
  change IsRayObject Λ U' O' φ' α' c' Q' G' H' I' Y' T' at hS'
  have hSrc := hS.1.1
  have hTgt := hS'.1.1
  rcases hC with ⟨hψ,hψ0,_,hV,_,hf,_,_,_,hContact,hMap,_,_,_⟩
  have hΨ : Tendsto ψ (𝓝 (0 : MPt)) (𝓝 (0 : MPt)) := by
    simpa only [hψ0] using hψ.continuousAt.tendsto
  have hT := hΨ.eventually ((hLift κ U' O' φ' α' c' Q' hTgt).and
    ((hChart κ U' O' φ' α' c' Q' hTgt).and hTgt.2.2.2))
  filter_upwards [hT,hψ.eventually_analyticAt,hChart ι U O φ α c Q hSrc,hMap.eventually_nhds]
    with x hx hψx hChartx hMapx a b z i hi hy
  let q := fun u : MPt => atlasCoord φ (Q u a b z) i
  let y := q x
  obtain ⟨j,hfJ⟩ := hf.2 (i,y) hy
  let F := fun u : Fin 5 → ℂ => atlasCoord φ' (f (i,u)) j
  let g := fun u : MPt => F (q u)
  have hfixZ : DifferentiableAt ℂ (fun u : MPt => (u,z)) x :=
    (hasFDerivAt_prodMk_left x z).differentiableAt
  have hfixZc := hfixZ.continuousAt.tendsto
  obtain ⟨hqChart,hqd⟩ := hChartx a b z i hi
  have hq : DifferentiableAt ℂ q x :=
    (hqd.differentiableAt (by decide)).fun_comp' x hfixZ
  have hqLocal := hfixZc.eventually hqChart
  have hVLocal : ∀ᶠ u in 𝓝 x, q u ∈ V i :=
    hq.continuousAt.tendsto.eventually ((hV.1 i).1.mem_nhds hy)
  have hFLocal := hq.continuousAt.tendsto.eventually hfJ.1
  have hExist : ∀ᶠ u in 𝓝 x, ∃ a' b' w, AtlasSame O' φ' (Q' (ψ u) a' b' w) (j,g u) := by
    filter_upwards [hMapx,hqLocal,hVLocal,hFLocal] with u hu hqi hvi hfj
    obtain ⟨r₁,r₂,hr⟩ := hu
    obtain ⟨p₀,h₀,hVp,hTarget⟩ := hr a b z
    let P := Q' (ψ u) (r₁ a z.1).1 (r₂ b z.2).1 ((r₁ a z.1).2,(r₂ b z.2).2)
    have hp : AtlasSame O φ (Q u a b z) (i,q u) := ⟨hqi,rfl⟩
    have hsp := kodaira_comparison_trans hSrc.1 (kodaira_comparison_symm hSrc.1 h₀) hp
    have hff := hf.1 p₀ (i,q u) hVp hvi hsp
    have ht : AtlasSame O' φ' (f (i,q u)) (j,g u) := ⟨hfj,rfl⟩
    have hP : AtlasSame O' φ' P (j,g u) := kodaira_comparison_trans hTgt.1
      (kodaira_comparison_symm hTgt.1 hTarget) (kodaira_comparison_trans hTgt.1 hff ht)
    exact ⟨_,_,_,hP⟩
  obtain ⟨a',b',w,hW⟩ := hExist.self_of_nhds
  obtain ⟨L,hL0,hLd,hLocalL⟩ := hx.1 a' b' w j hW.1
  have hwCoord : atlasCoord φ' (Q' (ψ x) a' b' w) j = g x := hW.2
  rw [hwCoord] at hL0 hLd hLocalL
  let Z := fun u : MPt => L (ψ u,g u)
  have hZ0 : Z x = w := hL0
  have hg : DifferentiableAt ℂ g x := hfJ.2.fun_comp' x hq
  have hPair := hψx.differentiableAt.prodMk hg
  have hZ : DifferentiableAt ℂ Z x := hLd.fun_comp' x hPair
  have hPairLocal := hPair.continuousAt.tendsto.eventually hLocalL
  let R := fun s : MPt × (ℂ × ℂ) => atlasCoord φ' (Q' s.1 a' b' s.2) j
  have hEq : (fun u => R (ψ u,Z u)) =ᶠ[𝓝 x] g := by
    filter_upwards [hExist,hPairLocal] with u hu hl
    exact (hl hu).2
  obtain ⟨μ,hμ,hc⟩ := hContact i y j hy hfJ.1.self_of_nhds
  have hFt : AtlasSame O' φ' (f (i,y)) (j,g x) := ⟨hfJ.1.self_of_nhds,rfl⟩
  have hIm : AtlasSame O' φ' (f (i,y)) (Q' (ψ x) a' b' w) :=
    kodaira_comparison_trans hTgt.1 hFt (kodaira_comparison_symm hTgt.1 hW)
  have hR : DifferentiableAt ℂ R (ψ x,Z x) := by
    rw [hZ0]
    exact (((hx.2.1 a' b' w j hW.1).2).differentiableAt (by decide))
  have hit : ∀ v, α' j (g x) (fderiv ℂ F (q x) v) = μ * α i (q x) v := hc
  have hLegendrian : ∀ v, α' j (g x) (fderiv ℂ (fun z' => R (ψ x,z')) (Z x) v) = 0 := by
    rw [hZ0,← hwCoord]
    exact hx.2.2.2.2.1 a' b' w j hW.1
  have hK := hChain q F R ψ Z x (α i (q x)) (α' j (g x)) μ hq hfJ.2 hR
    hψx.differentiableAt hZ hEq hit hLegendrian
  refine ⟨a',b',w,j,μ,hIm,hW.1,hμ,?_⟩
  rw [hZ0] at hK
  simpa only [skyKod,hwCoord,R,q] using hK

end ProjectiveTwistorEinsteinGerms.Cards
