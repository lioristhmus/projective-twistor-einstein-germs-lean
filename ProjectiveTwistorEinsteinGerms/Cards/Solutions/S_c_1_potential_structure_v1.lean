module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_c_1_potential_structure
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_c_1_potential_linear
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_c_1_potential_homogeneous
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_c_1_potential_family
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_c_1_potential_real

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

theorem S_c_1_potential_structure_v1.mono (c c' R : ℝ) (hR : 0 < R) (h : c ≤ c') :
    c1Polydisc (c * R) ⊆ c1Polydisc (c' * R) :=
  Metric.ball_subset_ball (mul_le_mul_of_nonneg_right h hR.le)

theorem S_c_1_potential_structure_v1 (h₁ : T_c_1_potential_linear)
    (h₂ : T_c_1_potential_homogeneous) (h₃ : T_c_1_potential_family)
    (h₄ : T_c_1_potential_real) : T_c_1_potential_structure := by
  have hL := h₁
  unfold T_c_1_potential_linear at hL
  have hH := h₂
  unfold T_c_1_potential_homogeneous at hH
  have hF := h₃
  unfold T_c_1_potential_family at hF
  have hRe := h₄
  unfold T_c_1_potential_real at hRe
  unfold T_c_1_potential_structure
  intro ε hε
  obtain ⟨c1, hc1, hL'⟩ := hL ε hε
  obtain ⟨c3, hc3, hF'⟩ := hF ε hε
  obtain ⟨c4, hc4, hRe'⟩ := hRe
  have m1 : min c1 (min c3 c4) ≤ c1 := min_le_left _ _
  have m3 : min c1 (min c3 c4) ≤ c3 := (min_le_right _ _).trans (min_le_left _ _)
  have m4 : min c1 (min c3 c4) ≤ c4 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨min c1 (min c3 c4), lt_min hc1 (lt_min hc3 hc4), ?_, hH ε hε, ?_, ?_⟩
  · intro R S S' z z' hR hS hS' x hx
    exact hL' R S S' z z' hR hS hS' x (S_c_1_potential_structure_v1.mono _ _ R hR m1 hx)
  · intro k U R M S hU hR hd hs hb
    exact (hF' k U R M S hU hR hd hs hb).mono
      (Set.prod_mono le_rfl (S_c_1_potential_structure_v1.mono _ _ R hR m3))
  · intro hε' R S hR hS hre y hy a b
    subst hε'
    exact hRe' R S hR hS hre y (S_c_1_potential_structure_v1.mono _ _ R hR m4 hy) a b

end ProjectiveTwistorEinsteinGerms.Cards
