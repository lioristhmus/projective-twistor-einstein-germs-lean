module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_charted_plaque_hit
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_plaque_second_hit

@[expose] public section
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Filter
open scoped Topology

theorem S_4_3_charted_plaque_hit_v1 (hsecond : T_4_3_plaque_second_hit) :
    T_4_3_charted_plaque_hit := by
  intro ι κ U O φ O' φ' U' lab F γ T i j k l p y₀ z₀ w w' X X' s f H
    ha hcenter hhit hT hD h0 hreg hpl hw ds hs hx hw'
  have hc : φ i j y₀ = z₀ := hcenter.2
  have hn : ∀ᶠ y in 𝓝 y₀, y ∈ O i j := (ha.2.1 i j).1.mem_nhds hcenter.1
  have dφ : DifferentiableAt ℂ (φ i j) y₀ := (ha.2.2.2.1 i j).differentiableAt hn
  have ht : Tendsto (φ i j) (𝓝 y₀) (𝓝 z₀) := by simpa only [hc] using dφ.continuousAt.tendsto
  have ds' : DifferentiableAt ℂ (fun y => s (φ i j y)) y₀ :=
    (show DifferentiableAt ℂ s (φ i j y₀) by rwa [hc]).comp y₀ dφ
  have hs' : s (φ i j y₀) = 0 := by rwa [hc]
  have hv : ∀ᶠ y in 𝓝 y₀, X y (s (φ i j y)) = hitBase (lab l) (w' (φ i j y)) ∧
      ∃ b : ℂ, deriv (X y) (s (φ i j y)) = b • canonDir F (lab l) (w' (φ i j y)) := by
    filter_upwards [hn,ht.eventually hx,ht.eventually hw'] with y hy hpy hcy
    have inv := ha.2.2.2.2.2.1 i j y hy
    rw [inv] at hpy
    obtain ⟨hpos,η,_,hη⟩ := hpy
    obtain ⟨_,hp,b,_,hb⟩ := hcy
    exact ⟨hpos.trans hp.symm,η*b,by rw [hη,hb,smul_smul]⟩
  obtain ⟨τ,_,_,hh⟩ := hsecond F γ T (lab k) (lab l) p y₀ w (fun y => w' (φ i j y))
    X (fun y => s (φ i j y)) hT hD h0 hreg ds' hs' hpl hv
  have he : ∀ᶠ y in 𝓝 y₀, AtlasSame O' φ' (k,w y) (l,w' (φ i j y)) := by
    filter_upwards [hw,ht.eventually hw',hh] with y ymem zmem h
    obtain ⟨b,hb⟩ := h
    exact hhit _ _ ymem zmem.1 ⟨b,τ y,hb⟩
  filter_upwards [(continuous_fst.continuousAt (x := (y₀,z₀))).tendsto.eventually he] with u hu
  intro h
  have eq : φ i j u.1 = u.2 := h.2
  simpa only [eq] using hu

end ProjectiveTwistorEinsteinGerms.Cards
