module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_affine_plaque_source_lift
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_incidence_plaque_canonical_flow
public import Mathlib.Analysis.Calculus.FDeriv.Prod

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Topology Metric

theorem S_4_3_affine_plaque_source_lift_v1 (hPlaque : T_4_3_incidence_plaque_canonical_flow) :
    T_4_3_affine_plaque_source_lift := by
  intro Λ ι U O φ α c Q G H I Y T hObj g hRec F γ ρ R K Tm hR hρ hTm hF hFlow hG hk
    κ U' O' φ' α' Q' lab hU W hW P z₀ hp
  let a := P.sourceSpin.1
  let b := P.sourceSpin.2
  let i := P.sourceChart
  let j := P.targetChart
  let d := lab j
  let p := (p1Hat d.1,p1Hat d.2)
  let q := fun u : MPt × (ℂ × ℂ) => atlasCoord φ (Q u.1 a b u.2) i
  let y₀ := q (0,z₀)
  let f := fun y => γ (hitBase d (P.forward y)) (canonDir F d (P.forward y))
  let Ht := fun u : (Fin 5 → ℂ) × ℂ => f u.1 u.2 p
  let shiftTime := fun u : (Fin 5 → ℂ) × ℂ => (u.1,Ht u)
  let z := fun y t => (P.box.symm (y,f y t p)).2
  change ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ y in 𝓝 y₀,
    z y 0 = (P.box.symm (y,0)).2 ∧ ∀ t ∈ ball (0 : ℂ) δ,
      ‖t‖ < Tm ∧ f y t ∈ W ∧ DifferentiableAt ℂ (z y) t ∧
      AtlasSame O φ (Q (f y t) a b (z y t)) (i,y)
  obtain ⟨hs,he,_,hD,hinc,hcut,_⟩ := hp
  have he₀ : P.box (0,z₀) = (y₀,0) := he (0,z₀)
  have ht₀ : (y₀,0) ∈ P.box.target := he₀ ▸ P.box.map_source hs
  have hinv₀ : P.box.symm (y₀,0) = (0,z₀) := he₀ ▸ P.box.left_inv hs
  obtain ⟨hHt,hHt₀,_,hp⟩ := hPlaque Λ ι U O φ α c Q G H I Y T hObj g hRec
    F γ ρ R K Tm hR hρ hTm hF hFlow hG hk a b z₀ i d P.forward P.box hs he hD hinc
    (hcut.mono fun _ h => ⟨h.2.2.1,hU j ▸ h.2.2.2.2.1,h.2.2.2.2.2.1,h.2.2.2.2.2.2.2.1⟩)
  have hS : Tendsto shiftTime (𝓝 (y₀,(0 : ℂ))) (𝓝 (y₀,(0 : ℂ))) := by
    have h : ContDiffAt ℂ 1 Ht (y₀,0) := hHt
    have ht := ((continuous_fst.continuousAt (x := (y₀,(0 : ℂ)))).prodMk h.continuousAt).tendsto
    change Tendsto shiftTime (𝓝 (y₀,(0 : ℂ))) (𝓝 (y₀,Ht (y₀,0))) at ht
    rw [show Ht (y₀,0) = 0 from hHt₀] at ht
    exact ht
  have hSE : Tendsto (fun u => P.box.symm (shiftTime u)) (𝓝 (y₀,(0 : ℂ))) (𝓝 ((0 : MPt),z₀)) := by
    have h := hD.continuousAt.tendsto.comp hS
    rw [hinv₀] at h
    exact h
  have hSEW : Tendsto (fun u => (P.box.symm (shiftTime u)).1)
        (𝓝 (y₀,(0 : ℂ))) (𝓝 (0 : MPt)) :=
    continuous_fst.continuousAt.tendsto.comp hSE
  have hsmall : ∀ᶠ (u : (Fin 5 → ℂ) × ℂ) in 𝓝 (y₀,0),
      ‖u.2‖ < Tm ∧ f u.1 u.2 ∈ W ∧ DifferentiableAt ℂ (z u.1) u.2 ∧
      AtlasSame O φ (Q (f u.1 u.2) a b (z u.1 u.2)) (i,u.1) := by
    have hTime : ∀ᶠ (u : (Fin 5 → ℂ) × ℂ) in 𝓝 (y₀,0), ‖u.2‖ < Tm :=
      ((continuous_snd.continuousAt (x := (y₀,(0 : ℂ)))).tendsto.eventually
        (ball_mem_nhds _ hTm)).mono (fun _ huv => mem_ball_zero_iff.mp huv)
    filter_upwards [hTime, hp, hSEW.eventually hW, hSE.eventually hinc,
      hS.eventually (P.box.open_target.mem_nhds ht₀),
      hS.eventually (hD.eventually (by decide)),
      (show ContDiffAt ℂ 1 Ht (y₀,0) from hHt).eventually (by decide)]
      with u hu hEq hBW hChart htarget hBox hTimeD
    have hpos : f u.1 u.2 = (P.box.symm (shiftTime u)).1 := hEq.1
    have hi : AtlasInChart O (Q (f u.1 u.2) a b (z u.1 u.2)) i := by
      rw [hpos]
      exact hChart
    have hq : atlasCoord φ (Q (f u.1 u.2) a b (z u.1 u.2)) i = u.1 := by
      rw [hpos]
      exact congrArg Prod.fst ((he (P.box.symm (shiftTime u))).symm.trans (P.box.right_inv htarget))
    have htd : DifferentiableAt ℂ (fun t : ℂ => Ht (u.1,t)) u.2 :=
      DifferentiableAt.comp (g := Ht) (f := fun t : ℂ => (u.1,t)) u.2
        (hTimeD.differentiableAt (by decide))
        ((differentiableAt_const _).prodMk differentiableAt_id)
    have harg : DifferentiableAt ℂ (fun t : ℂ => (u.1,Ht (u.1,t))) u.2 :=
      (differentiableAt_const _).prodMk htd
    have hzd : DifferentiableAt ℂ (z u.1) u.2 :=
      DifferentiableAt.comp (g := fun v => (P.box.symm v).2)
        (f := fun t : ℂ => (u.1,Ht (u.1,t))) u.2
        (hBox.snd.differentiableAt (by decide)) harg
    have hW' : f u.1 u.2 ∈ W := by rw [hpos]; exact hBW
    exact ⟨hu,hW',hzd,hi,hq⟩
  obtain ⟨δ,hδ,hball⟩ := Metric.mem_nhds_iff.mp hsmall
  refine ⟨δ,hδ,?_⟩
  filter_upwards [ball_mem_nhds y₀ hδ,hcut] with y hy hCut
  have hchart : P.forward y ∈ canonChart R d := hU j ▸ hCut.2.2.2.2.1
  have hx : ‖hitBase d (P.forward y)‖ < R := hchart.1
  have hv : ‖canonDir F d (P.forward y)‖ < K :=
    hk d _ (hitDir (P.forward y)) hx hchart.2.1 hchart.2.2
  have hf₀ : f y 0 = hitBase d (P.forward y) := (hFlow.2 _ _ hx hv).1
  refine ⟨?_,?_⟩
  · have hzero : f y 0 p = 0 := by
      rw [hf₀]
      simp [hitBase,p]
    change (P.box.symm (y,f y 0 p)).2 = _
    rw [hzero]
  · intro t ht
    have hPair : (y,t) ∈ ball (y₀,(0 : ℂ)) δ := by
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
      exact ⟨hy,ht⟩
    exact hball hPair

end ProjectiveTwistorEinsteinGerms.Cards
