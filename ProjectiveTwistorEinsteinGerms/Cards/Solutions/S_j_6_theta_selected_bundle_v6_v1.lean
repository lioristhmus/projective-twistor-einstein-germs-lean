module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_6_theta_selected_bundle_v6
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_6_fixed_theta_sky_windows_v6
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_6_admitted_regular_transport_v6
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_hit_atlas_core

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Filter Metric Set
open scoped Topology BigOperators Matrix Classical


set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
theorem S_j_6_theta_selected_bundle_v6_v1
    (hWin : T_j_6_fixed_theta_sky_windows_v6)
    (hReg : T_j_6_admitted_regular_transport_v6)
    (hAt : T_4_2_hit_atlas_core) : T_j_6_theta_selected_bundle_v6 := by
  intro Λ ι α fi O root Can B M C θ hB hM C₁
  refine ⟨hB.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,hB.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,?_⟩
  have hD : J6SimultaneousOutputDiagram Λ O B.gE := hB.2.2.1
  have hω := hD.2.2.2.2.2.2.2.2.1
  obtain ⟨F,γ,ρ₀,r,K,Tm,P,hHit,hRad,htr,hDiff,hP,hCoc,hFlag,hSky⟩ :=
    hD.2.2.2.2.2.2.2.2.2.2.1
  let e := Equiv.refl (Bool × Bool)
  let φ := hitTransition F γ Tm r e
  let Oh := fun i j => hitOverlap F γ Tm r i j
  have ht := hAt B.gE F γ ρ₀ r K Tm r Tm _ e φ hHit hHit.1 le_rfl hHit.2.1 le_rfl htr
  refine ⟨F,γ,ρ₀,r,K,Tm,P,hHit,hRad,htr,hDiff,hP,hCoc,hFlag,hSky,?_⟩
  intro ω ha hz Φ
  have hf : ∀ᶠ x in 𝓝 (0 : Point), Φ x = i3InfinityCov (Λ/6) :=
    (hω ω ha hz).2.2.1.mono fun _ h => h.2.2.2.2
  obtain ⟨d,hd,hr,hode,hcomp⟩ :=
    hReg Λ B.gE ω B.hgE hf F γ ρ₀ r K Tm P hHit hRad htr hP
  obtain ⟨l,V,ho,hv,hpair⟩ := hWin Λ O root Can B hB hM F γ ρ₀ r K Tm hHit htr ht d hd
  refine ⟨d,hd,hr,hode,l,V,ho,hv,?_⟩
  intro A
  refine ⟨?_,?_,?_⟩
  · intro i j k m y w hy hw hs u v t
    have h := hpair i j k m y w hy hw hs
    have h1 : u ∈ Oh (l j) (l m) := h.1
    have he : φ (l j) (l m) u = v := h.2
    have hu : u ∈ canonChart d (l j) := ((ho i j).2.2.2 y hy).2
    have hw' : φ (l j) (l m) u ∈ canonChart d (l m) := by
      rw [he]
      exact ((ho k m).2.2.2 w hw).2
    have hp := hcomp (l j) (l m) u h1 hu hw'
    have hinv := hCoc.2.2.2.1 (l j) (l m) u h1 (ht.2.2.2.2.1 _ _ h1)
    change hitTransition F γ Tm r (Equiv.refl (Bool × Bool)) (l j) (l m) u = v at he
    rw [he] at hinv hp
    have hlines := (hFlag (l j) (l m) u h1).2
    rw [he] at hlines
    refine ⟨h,?_,hCoc.2.1 _ _ u h1,hinv,hp.1,hp.2.1,hp.2.2,hlines.1,hlines.2.1⟩
    intro a b
    have hc := (hCoc.1 (l j) (l m) a b u h1).differentiableAt
      ((ht.2.1 _ _).1.mem_nhds h1)
    exact hc.comp y (((ho i j).2.2.1 y hy).differentiableAt ((ho i j).1.mem_nhds hy))
  · intro i j y hy
    exact hCoc.2.2.1 (l j) _ (((ho i j).2.2.2 y hy).1)
  · intro i j k m n s y w z hy hw hz' hs hs'
    have h := hpair i j k m y w hy hw hs
    have g := hpair k m n s w z hw hz' hs'
    have he := h.2
    dsimp only at he
    have hm := ht.2.2.2.2.2.2.1 (l j) (l m) (l s) _ h.1 (Eq.mpr (congrArg (fun q => q ∈ Oh (l m) (l s)) he) g.1)
    have ht' := hCoc.2.2.2.2 (l j) (l m) (l s) _ h.1 (Eq.mpr (congrArg (fun q => q ∈ Oh (l m) (l s)) he) g.1) hm.1
    dsimp only at ht'
    rw [he] at ht'
    exact ht'

end ProjectiveTwistorEinsteinGerms.Cards

end
