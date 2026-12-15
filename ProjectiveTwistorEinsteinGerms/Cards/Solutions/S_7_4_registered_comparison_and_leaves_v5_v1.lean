module
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_e_2_same_short_leaf_germs_v5

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_7_4_registered_comparison_and_leaves_v5
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_7_4_joint_ordinary_atlas_jets_v5
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_7_3_registered_filtration_v5
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_e_5_inverse_defect_jets_v5

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5300000
set_option maxRecDepth 6500
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Filter Metric Set
open scoped Topology BigOperators Matrix

private theorem shortJets {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] {f g : X → Y} {s : Set X}
    (ho : IsOpen s) (ha : AnalyticOnNhd ℂ f s) (he : EqOn f g s) :
    ∀ x ∈ s, f =ᶠ[𝓝 x] g ∧ ∀ k : ℕ, h5JetEq k x f g := by
  intro x hx
  have h : f =ᶠ[𝓝 x] g := by
    filter_upwards [ho.mem_nhds hx] with y hy
    exact he hy
  exact ⟨h, fun _ => ⟨ha x hx, (ha x hx).congr h,
    fun j _ => (h.iteratedFDeriv ℂ j).self_of_nhds⟩⟩

theorem S_7_4_registered_comparison_and_leaves_v5_v1
    (hC : T_e_2_same_short_leaf_germs_v5)
    (hT : T_7_4_joint_ordinary_atlas_jets_v5)
    (hE : T_7_3_registered_filtration_v5)
    (hD : T_e_5_inverse_defect_jets_v5) :
    T_7_4_registered_comparison_and_leaves_v5 := by
  classical
  intro P k ι Ω W₀ hw K hK he hs
  obtain ⟨a,r,s,g₀,ψ₀,ha,hb,hk,hcl,hcp,hr,hs₀,hl,hg,hψ,hp,hm,hrec,hobj,hinc,
    e,hb₀,hb₁,hsc,hcart,hout⟩ := hT P W₀ hw K hK he hs
  refine ⟨a,r,s,g₀,ψ₀,ha,hb,hk,hcl,hcp,hr,hs₀,hl,hg,hψ,hp,hm,hrec,hobj,hinc,
    e,hb₀,hb₁,hsc,hcart,?_⟩
  intro Wc hc Tc ht hT' W K' Λ g E ψ
  obtain ⟨hgen,hψg,hneg,Z,hZ,rest⟩ := hout Wc hc Tc ht hT'
  refine ⟨hgen,hψg,hneg,?_⟩
  intro Defect Filtered
  refine ⟨Z,hZ,?_,rest⟩
  obtain ⟨V, R, s', t', r', M, Ψ, H, Γ, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15,
    h16, h17, h18, h19, h20, h21, h22, h23, h24, I, ε, Ui, Oi, hKI, hIV, hε, hεr, fam, fil, hf, jt, facts⟩ :=
    hE _ _ _ _ _ _ _ _ hZ
  have delta := hD _ I Λ (fun q => g q 0) Wc.radius (fun q => E q 0) R (r'/2) ε _ _ Ui Oi _ H Γ fam
  refine ⟨V, R, s', t', r', M, Ψ, H, Γ, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15,
    h16, h17, h18, h19, h20, h21, h22, h23, h24, I, ε, Ui, Oi, hKI, hIV, hε, hεr, fam, delta, ?_, fil, hf, jt, facts⟩
  intro W₂ R₂ r₂ ε₂ U₂ O₂ φ₂ H₂ Γ₂ hf₂ L
  obtain ⟨_,_,_,_,_,fd,_,_,_,_,anφ,anH,anΓ⟩ := fam
  have meet := fun p (hp : p ∈ L) => hC (fd p hp.1).2.2.1 (hf₂ p hp.2)
  refine ⟨?_,?_,?_,?_⟩
  · intro p hp a ζ hζ
    have h := (meet p hp a).2.2.2.2
    exact ⟨h.1 ζ (by rw [mem_ball_zero_iff,hζ]; norm_num),h.2 ζ hζ⟩
  · intro a q hq f h
    refine shortJets (f := f) (g := h) isOpen_interior ?_ ?_ q hq
    · intro t ht
      have m := interior_subset ht
      exact anΓ a _ ⟨m.1.1,m.2.1.1,m.2.2.1⟩
    · intro t ht
      have m := interior_subset ht
      have hu := (fd t.1 m.1.1).2.2.2.1 a m.2.2.1
      exact ((meet t.1 m.1 a).2.1 t.2 ⟨m.2.1,hu,m.2.2.2⟩).1.self_of_nhds
  · intro a q hq f h
    refine shortJets (f := f) (g := h) isOpen_interior ?_ ?_ q hq
    · intro t ht
      have m := interior_subset ht
      exact anH a _ ⟨m.1.1,m.2.1.1,m.2.2⟩
    · intro t ht
      have m := interior_subset ht
      exact ((meet t.1 m.1 a).2.2.1 t.2 m.2).1.self_of_nhds
  · intro q hq f h
    refine shortJets (f := f) (g := h) isOpen_interior ?_ ?_ q hq
    · intro t ht
      have m := interior_subset ht
      exact anφ _ ⟨m.1.1,m.2.1⟩
    · intro t ht
      have m := interior_subset ht
      have ho := (fd t.1 m.1.1).2.2.2.2.1 m.2.1
      exact ((meet t.1 m.1 false).2.2.2.1 t.2 ⟨ho,m.2.2⟩).1.self_of_nhds

end ProjectiveTwistorEinsteinGerms.Cards
end
