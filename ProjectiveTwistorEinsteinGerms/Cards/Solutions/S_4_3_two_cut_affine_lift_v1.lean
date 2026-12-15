module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_two_cut_affine_lift
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_affine_plaque_source_lift
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_incidence_plaque_canonical_flow
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_two_incidence_cuts
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_plaque_second_hit

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Topology Metric

private theorem atlas_swap_at_cut {ι : Type} {U O φ} (ha : IsHoloAtlas (ι := ι) 5 U O φ)
    {p q : ι × (Fin 5 → ℂ)} (h : AtlasSame O φ p q) : AtlasSame O φ q p := by
  obtain ⟨hp,he⟩ := h
  exact ⟨he ▸ ha.2.2.2.2.1 p.1 q.1 hp, he ▸ ha.2.2.2.2.2.1 p.1 q.1 p.2 hp⟩

private theorem atlas_join_at_cut {ι : Type} {U O φ} (ha : IsHoloAtlas (ι := ι) 5 U O φ)
    {p q r : ι × (Fin 5 → ℂ)} (h₁ : AtlasSame O φ p q) (h₂ : AtlasSame O φ q r) :
    AtlasSame O φ p r := by
  obtain ⟨hp,he⟩ := h₁
  obtain ⟨hq,hf⟩ := h₂
  obtain ⟨hm,hcomp⟩ := ha.2.2.2.2.2.2.1 p.1 q.1 r.1 p.2 hp (by rwa [he])
  exact ⟨hm,hcomp.symm.trans (by rwa [he])⟩

theorem S_4_3_two_cut_affine_lift_v1 (hLift : T_4_3_affine_plaque_source_lift)
    (hPlaque : T_4_3_incidence_plaque_canonical_flow) (hCuts : T_4_3_two_incidence_cuts)
    (hSecond : T_4_3_plaque_second_hit) : T_4_3_two_cut_affine_lift := by
  intro Λ ι U O φ α c Q G H I Y T hObj g hRec F γ ρ R K Tm hR hρ hTm hF hFlow hG hk
    κ U' O' φ' α' Q' lab hU hOver W hW P P' z₀ z₀' hP hP' a b a' b' i i' j j' d p y₀
    hSame f z
  let y₀' := atlasCoord φ (Q 0 a' b' z₀') i'
  let d' := lab j'
  let p' := (p1Hat d'.1,p1Hat d'.2)
  let X := fun (y : Fin 5 → ℂ) (t : ℂ) => (P.box.symm (y,t)).1
  let X' := fun (y : Fin 5 → ℂ) (t : ℂ) => (P'.box.symm (y,t)).1
  let s := fun y => X' y 0 p
  let Ht := fun u : (Fin 5 → ℂ) × ℂ => f u.1 u.2 p
  obtain ⟨δ,hδ,hLifted⟩ := hLift Λ ι U O φ α c Q G H I Y T hObj g hRec F γ ρ R K Tm
    hR hρ hTm hF hFlow hG hk κ U' O' φ' α' Q' lab hU W hW P z₀ hP
  obtain ⟨hs,he,_,hD,hinc,hcut,_⟩ := hP
  obtain ⟨hs',he',_,hD',hinc',hcut',_⟩ := hP'
  have ha := hObj.1.1.1
  have hq : AtlasSame O φ (Q 0 a b z₀) (i,y₀) := ⟨hinc.self_of_nhds,rfl⟩
  have hq' : AtlasSame O φ (Q 0 a' b' z₀') (i',y₀') := ⟨hinc'.self_of_nhds,rfl⟩
  have hc : AtlasSame O φ (i,y₀) (i',y₀') :=
    atlas_join_at_cut ha (atlas_swap_at_cut ha hq)
      (atlas_join_at_cut ha (atlas_swap_at_cut ha hSame) hq')
  have hn : ∀ᶠ y in 𝓝 y₀, y ∈ O i i' := (ha.2.1 i i').1.mem_nhds hc.1
  have dφ : DifferentiableAt ℂ (φ i i') y₀ := (ha.2.2.2.1 i i').differentiableAt hn
  have ht : Tendsto (φ i i') (𝓝 y₀) (𝓝 y₀') := by
    have eq : φ i i' y₀ = y₀' := hc.2
    simpa only [eq] using dφ.continuousAt.tendsto
  obtain ⟨hHt,hHt₀,hnorm,hflow⟩ := hPlaque Λ ι U O φ α c Q G H I Y T hObj g hRec
    F γ ρ R K Tm hR hρ hTm hF hFlow hG hk a b z₀ i d P.forward P.box hs he hD hinc
      (hcut.mono fun _ hh => ⟨hh.2.2.1,hU j ▸ hh.2.2.2.2.1,
        hh.2.2.2.2.2.1,hh.2.2.2.2.2.2.2.1⟩)
  obtain ⟨ds,sz,hMatch⟩ := hCuts ι U O φ α c Q hObj.1.1 a b a' b' z₀ z₀' i i' p p'
    P.box P'.box hSame hinc.self_of_nhds hinc' hs hs' he he' hD hD'
  have ds' : DifferentiableAt ℂ (fun y => s (φ i i' y)) y₀ := by
    have hh : DifferentiableAt ℂ s (φ i i' y₀) := by
      rw [show φ i i' y₀ = y₀' from hc.2]
      exact ds
    exact DifferentiableAt.comp (g := s) (f := φ i i') y₀ hh dφ
  have sz' : s (φ i i' y₀) = 0 := by
    rw [show φ i i' y₀ = y₀' from hc.2]
    exact sz
  have hv : ∀ᶠ y in 𝓝 y₀,
      X y (s (φ i i' y)) = hitBase d' (P'.forward (φ i i' y)) ∧
      ∃ b₀ : ℂ, deriv (X y) (s (φ i i' y)) = b₀ • canonDir F d' (P'.forward (φ i i' y)) := by
    filter_upwards [hn,ht.eventually hMatch,ht.eventually hcut'] with y hy hM hCut
    have inv := ha.2.2.2.2.2.1 i i' y hy
    change X (φ i' i (φ i i' y)) (s (φ i i' y)) = X' (φ i i' y) 0 ∧
      ∃ η : ℂ, η ≠ 0 ∧ deriv (X (φ i' i (φ i i' y))) (s (φ i i' y)) =
        η • deriv (X' (φ i i' y)) 0 at hM
    rw [inv] at hM
    obtain ⟨hPos,η,_,hVel⟩ := hM
    obtain ⟨s₀,_,hs₀⟩ := hCut.2.2.2.2.2.2.2.1
    refine ⟨hPos.trans hCut.2.2.2.2.2.1.symm,η*s₀,?_⟩
    change deriv (X' (φ i i' y)) 0 = s₀ • canonDir F d' (P'.forward (φ i i' y)) at hs₀
    rw [hVel,hs₀,smul_smul]
  obtain ⟨τ,hτ,hτ₀,hHits⟩ := hSecond F γ Tm d d' p y₀ P.forward (fun y => P'.forward (φ i i' y))
    X (fun y => s (φ i i' y)) hTm hHt hHt₀ hnorm ds' sz' hflow hv
  have hInside : ∀ᶠ y in 𝓝 y₀, τ y ∈ ball (0 : ℂ) δ := by
    apply hτ.continuousAt.tendsto.eventually
    rw [hτ₀]
    exact ball_mem_nhds _ hδ
  refine ⟨δ,τ,hδ,hτ,hτ₀,?_⟩
  filter_upwards [hn,hcut,ht.eventually hcut',hHits,hInside,hLifted] with y hy hC hC' hH hIn hL
  let y' := φ i i' y
  have hS : AtlasSame O φ (i,y) (i',y') := ⟨hy,rfl⟩
  have hHit : ∃ b₀ : ℂ,
      canonHitAt F γ Tm (hitBase d (P.forward y)) (canonDir F d (P.forward y)) d'
        (P'.forward y') b₀ (τ y) := hH
  have hS' : AtlasSame O' φ' (j,P.forward y) (j',P'.forward y') :=
    hOver j j' (P.forward y) (P'.forward y') hC.2.2.2.2.1 hC'.2.2.2.2.1
      ⟨_,_,hHit.choose_spec⟩
  have hx' : f y (τ y) = X' y' 0 :=
    hHit.choose_spec.2.1.trans hC'.2.2.2.2.2.1
  have hEnd : AtlasSame O φ (Q (f y (τ y)) a' b' (P'.box.symm (y',0)).2) (i',y') := by
    rw [hx']
    exact hC'.2.1
  exact ⟨hS,hS',hC.2.2.2.2.2.1,hx',hEnd,hHit,hIn,hL.1,hL.2⟩

end ProjectiveTwistorEinsteinGerms.Cards
