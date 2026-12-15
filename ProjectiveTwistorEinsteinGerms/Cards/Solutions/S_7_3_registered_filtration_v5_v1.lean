module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_7_3_registered_filtration_v5
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_e_5_filtration_families
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_e_5_finite_parameter_reduction_v5

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Metric Filter Set
open scoped Topology Matrix

theorem S_7_3_registered_filtration_v5_v1 (fil : T_e_5_filtration_families)
    (jets : T_e_5_finite_parameter_reduction_v5) :
    T_7_3_registered_filtration_v5 := by
  intro P _ _ _ W K Λ g ρ E ψ Z hZ
  obtain ⟨V, R, s, t, r, M, Ψ, H, Γ, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24,
    I, ε, Uin, Oin, hKI, hIV, hε, he, fam, facts⟩ := hZ
  have jt := jets P I Λ g ρ E R (r/2) ε _ _ Uin Oin _ H Γ fam
  have hf := fil.2.1 P I Λ g ρ E R (r/2) ε _ _ Uin Oin _ H Γ fam
  refine ⟨V, R, s, t, r, M, Ψ, H, Γ, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24,
    I, ε, Uin, Oin, hKI, hIV, hε, he, fam, ?_, hf, jt, facts⟩
  intro u hu
  obtain ⟨hg, hE, hd, _⟩ := fam.2.2.2.2.2.1 u hu
  exact fil.1 _ _ _ _ _ _ _ _ _ _ _ _ hg hE fam.2.2.1 hd

end ProjectiveTwistorEinsteinGerms.Cards
end
